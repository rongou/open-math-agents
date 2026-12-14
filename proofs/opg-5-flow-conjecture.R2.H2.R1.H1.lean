import OMAReductions.R_opg_5_flow_conjecture_R2_H2_R1
import Mathlib

/-!
# Minimal counterexamples to the 5-flow conjecture are core graphs

Proves `OMA.R_opg_5_flow_conjecture_R2_H2_R1.H1`: if every bridgeless finite multigraph with a
smaller value of `|V| + |E|` has a nowhere-zero 5-flow, then a bridgeless multigraph `G` has one
too, unless `G` is loopless, has no parallel edges, is cubic, is 3-edge-connected and has no
cycle of length 3 to 7.

Attribution. Everything before `IsCore` is taken from open pull request
https://github.com/lefttosolve2/open-math-agents/pull/218643, file
`proofs/opg-5-flow-conjecture.R1.H1.R1.H1.lean` (Apache License 2.0), whose Section 1 in turn
adapts
`proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean` of this repository: Tutte lifting from
`ZMod 5`-flows to integer 5-flows, loops, 2-edge-cuts, digons, triangles and 4-cycles, vertex
separations, the Fleischner-Mader splitting at vertices of degree at least 4, and the boundary
flow-count certificates that make 5-, 6- and 7-cycles reducible. Its Moore-bound section is left
out. The induction step `flow_of_not_core` is that file's `exists_nzMod5Flow_of_card_le_29`
with the bound `|V| ≤ 29` removed: the flows of smaller multigraphs come from the hypothesis
instead of the induction, and the last case, where that file derives a contradiction from the
Moore bound, is exactly the core case excluded here.
-/

namespace OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1

open OMA.S_opg_5_flow_conjecture

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- Section 1: Net flows, `ZMod 5`-flows, and short-cycle extension

private def netFlow {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) : M :=
  ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))

private lemma netFlow_eq_zero_iff {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) (v : V) :
    netFlow tail head f v = 0 ↔
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  unfold netFlow
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.sum_filter]

private lemma sum_netFlow {V E M : Type} [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f : E → M) :
    (∑ v : V, netFlow tail head f v) = 0 := by
  unfold netFlow
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

private lemma netFlow_add {V E M : Type} [Fintype E] [DecidableEq V] [AddCommGroup M]
    (tail head : E → V) (f g : E → M) (v : V) :
    netFlow tail head (fun e => f e + g e) v = netFlow tail head f v + netFlow tail head g v := by
  unfold netFlow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [hh, ht]; try abel)

private lemma netFlow_mul_left {V E R : Type} [Fintype E] [DecidableEq V] [Ring R]
    (tail head : E → V) (c : R) (f : E → R) (v : V) :
    netFlow tail head (fun e => c * f e) v = c * netFlow tail head f v := by
  unfold netFlow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

private lemma netFlow_cast_zmod5 {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) :
    ((netFlow tail head f v : ℤ) : ZMod 5) =
      netFlow tail head (fun e => (f e : ZMod 5)) v := by
  unfold netFlow
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

private def IsNZMod5Flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 5) : Prop :=
  (∀ e : E, g e ≠ 0) ∧ ∀ v : V, netFlow tail head g v = 0

private def edgeDir {V E : Type} [DecidableEq V] (tail head : E → V) (e : E) (a b : V) : ZMod 5 :=
  if tail e = a ∧ head e = b then 1 else -1

private def edgeFlow {V E : Type} [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e : E) (a b : V) : E → ZMod 5 :=
  fun e' => if e' = e then edgeDir tail head e a b else 0

private lemma edgeDir_ne_zero {V E : Type} [DecidableEq V]
    (tail head : E → V) (e : E) (a b : V) : edgeDir tail head e a b ≠ 0 := by
  unfold edgeDir
  split_ifs <;> decide

private lemma netFlow_edgeFlow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) {e : E} {a b : V}
    (he : (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)) (v : V) :
    netFlow tail head (edgeFlow tail head e a b) v =
      (if v = b then (1 : ZMod 5) else 0) - (if v = a then (1 : ZMod 5) else 0) := by
  unfold netFlow edgeFlow
  rw [Finset.sum_eq_single e]
  · simp only [ite_true]
    rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hd : edgeDir tail head e a b = 1 := if_pos ⟨ht, hh⟩
      rw [hd, ht, hh]
      by_cases hvb : v = b <;> by_cases hva : v = a
      · rw [if_pos hvb.symm, if_pos hva.symm, if_pos hvb, if_pos hva]
      · rw [if_pos hvb.symm, if_neg (Ne.symm hva), if_pos hvb, if_neg hva]
      · rw [if_neg (Ne.symm hvb), if_pos hva.symm, if_neg hvb, if_pos hva]
      · rw [if_neg (Ne.symm hvb), if_neg (Ne.symm hva), if_neg hvb, if_neg hva]
    · by_cases hab : a = b
      · subst hab
        have hd : edgeDir tail head e a a = 1 := if_pos ⟨ht, hh⟩
        rw [hd, ht, hh]
        simp
      · have hnot : ¬ (tail e = a ∧ head e = b) := by
          intro h; exact hab (h.1.symm.trans ht)
        have hd : edgeDir tail head e a b = -1 := if_neg hnot
        rw [hd, ht, hh]
        by_cases hvb : v = b <;> by_cases hva : v = a
        · exact absurd (hva.symm.trans hvb) hab
        · rw [if_neg (Ne.symm hva), if_pos hvb.symm, if_pos hvb, if_neg hva]; ring
        · rw [if_pos hva.symm, if_neg (Ne.symm hvb), if_neg hvb, if_pos hva]; ring
        · rw [if_neg (Ne.symm hva), if_neg (Ne.symm hvb), if_neg hvb, if_neg hva]
  · intro e' _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ e) h

private lemma extend_flow_by_short_cycle {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (e₀ : E) (g₀ h : E → ZMod 5)
    (hg₀_cons : ∀ v : V, netFlow tail head g₀ v = 0)
    (hg₀_e0 : g₀ e₀ = 0)
    (hg₀_nz : ∀ e : E, e ≠ e₀ → g₀ e ≠ 0)
    (hh_cons : ∀ v : V, netFlow tail head h v = 0)
    (hh_e0 : h e₀ ≠ 0)
    (hh_supp : (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card ≤ 3) :
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  let S : Finset E := Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)
  let Bad : Finset (ZMod 5) := insert 0 (S.image (fun e => -(g₀ e) * (h e)⁻¹))
  have hBad_card : Bad.card ≤ 4 := by
    calc Bad.card
        ≤ (S.image (fun e => -(g₀ e) * (h e)⁻¹)).card + 1 := Finset.card_insert_le _ _
      _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 4 := by dsimp only [S]; omega
  have hlt : Bad.card < (Finset.univ : Finset (ZMod 5)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc0 : c ≠ 0 := fun h0 => hc_not (by rw [h0]; exact Finset.mem_insert_self _ _)
  refine ⟨fun e => g₀ e + c * h e, ?_, ?_⟩
  · intro e
    dsimp only
    by_cases he0 : e = e₀
    · subst he0
      rw [hg₀_e0, zero_add]
      exact mul_ne_zero hc0 hh_e0
    · by_cases hhe : h e = 0
      · rw [hhe, mul_zero, add_zero]
        exact hg₀_nz e he0
      · intro hsum
        have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he0, hhe⟩
        have hc_eq : c = -(g₀ e) * (h e)⁻¹ := by
          have h1 : c * h e = -(g₀ e) := eq_neg_of_add_eq_zero_right hsum
          calc c = c * h e * (h e)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hhe, mul_one]
            _ = -(g₀ e) * (h e)⁻¹ := by rw [h1]
        exact hc_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, heS, hc_eq.symm⟩))
  · intro v
    rw [netFlow_add, netFlow_mul_left, hg₀_cons v, hh_cons v, mul_zero, add_zero]

-- Section 2: Tutte lifting from a nowhere-zero `ZMod 5`-flow to an integer `5`-flow

private def resSrc {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then head e else tail e

private def resDst {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then tail e else head e

private def ResAdj {V E : Type} (tail head : E → V) (s : E → Bool) (u w : V) : Prop :=
  ∃ e : E, resSrc tail head s e = u ∧ resDst tail head s e = w

private def IsResTrail {V E : Type} (tail head : E → V) (s : E → Bool) : List E → V → V → Prop
  | [], u, w => u = w
  | e :: es, u, w => resSrc tail head s e = u ∧ IsResTrail tail head s es (resDst tail head s e) w

private lemma isResTrail_append {V E : Type} (tail head : E → V) (s : E → Bool) :
    ∀ (L₁ L₂ : List E) (u w : V),
      IsResTrail tail head s (L₁ ++ L₂) u w →
      ∃ z : V, IsResTrail tail head s L₁ u z ∧ IsResTrail tail head s L₂ z w
  | [], L₂, u, w, h => ⟨u, rfl, h⟩
  | e :: es, L₂, u, w, ⟨hsrc, hrest⟩ => by
      obtain ⟨z, h1, h2⟩ := isResTrail_append tail head s es L₂ (resDst tail head s e) w hrest
      exact ⟨z, ⟨hsrc, h1⟩, h2⟩

private lemma exists_nodup_resTrail {V E : Type} [DecidableEq E]
    (tail head : E → V) (s : E → Bool) {u w : V}
    (hreach : Relation.ReflTransGen (ResAdj tail head s) u w) :
    ∃ L : List E, L.Nodup ∧ IsResTrail tail head s L u w := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_nil, rfl⟩
  | @head a b hab _ ih =>
      obtain ⟨e, he_src, he_dst⟩ := hab
      obtain ⟨L, hnd, htr⟩ := ih
      by_cases hmem : e ∈ L
      · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
        obtain ⟨z, _, h2⟩ := isResTrail_append tail head s L₁ (e :: L₂) b w htr
        have hnd2 : (e :: L₂).Nodup := (List.nodup_append.mp hnd).2.1
        have hze : resSrc tail head s e = z := h2.1
        rw [he_src] at hze
        subst hze
        exact ⟨e :: L₂, hnd2, h2⟩
      · refine ⟨e :: L, List.nodup_cons.mpr ⟨hmem, hnd⟩, he_src, ?_⟩
        rw [he_dst]
        exact htr

private def flipOnList {E : Type} [DecidableEq E] (s : E → Bool) (L : List E) : E → Bool :=
  fun e => if e ∈ L then !s e else s e

private def liftVal {E : Type} (g : E → ZMod 5) (s : E → Bool) (e : E) : ℤ :=
  if s e then ((g e).val : ℤ) else ((g e).val : ℤ) - 5

private lemma liftVal_flip {E : Type} [DecidableEq E] (g : E → ZMod 5) (s : E → Bool) (e : E) :
    liftVal g (fun e' => if e' = e then !s e' else s e') e - liftVal g s e =
      if s e then -5 else 5 := by
  unfold liftVal
  cases hs : s e <;> simp [hs]

private lemma netFlow_flip_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 5) (s : E → Bool) (e₀ : E) (v : V) :
    netFlow tail head (liftVal g (fun e => if e = e₀ then !s e else s e)) v =
      netFlow tail head (liftVal g s) v +
        (if resDst tail head s e₀ = v then (5 : ℤ) else 0) -
        (if resSrc tail head s e₀ = v then (5 : ℤ) else 0) := by
  let s' : E → Bool := fun e => if e = e₀ then !s e else s e
  have hdiff : netFlow tail head (liftVal g s') v - netFlow tail head (liftVal g s) v =
      (if resDst tail head s e₀ = v then (5 : ℤ) else 0) -
      (if resSrc tail head s e₀ = v then (5 : ℤ) else 0) := by
    unfold netFlow
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e₀]
    · have hfl := liftVal_flip g s e₀
      unfold resSrc resDst
      cases hs : s e₀
      · simp only [hs, Bool.false_eq_true, ite_false] at hfl ⊢
        have hval : liftVal g s' e₀ = liftVal g s e₀ + 5 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
      · simp only [hs, ite_true] at hfl ⊢
        have hval : liftVal g s' e₀ = liftVal g s e₀ - 5 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
    · intro e _ hne
      have heq : liftVal g s' e = liftVal g s e := by simp [liftVal, s', hne]
      rw [heq, sub_self]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  linarith

private lemma netFlow_flipOnList {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g : E → ZMod 5) :
    ∀ (L : List E) (s : E → Bool) (u w : V),
      L.Nodup → IsResTrail tail head s L u w →
      ∀ v : V,
        netFlow tail head (liftVal g (flipOnList s L)) v =
          netFlow tail head (liftVal g s) v +
            (if w = v then (5 : ℤ) else 0) -
            (if u = v then (5 : ℤ) else 0)
  | [], s, u, w, _, htr, v => by
      have huw : u = w := htr
      subst huw
      have hfl : flipOnList s [] = s := by ext e; simp [flipOnList]
      rw [hfl]
      ring
  | e₀ :: es, s, u, w, hnd, ⟨hsrc, htr⟩, v => by
      rw [List.nodup_cons] at hnd
      obtain ⟨he_not, hes_nd⟩ := hnd
      let s₁ : E → Bool := fun e => if e = e₀ then !s e else s e
      have hflip_eq : flipOnList s (e₀ :: es) = flipOnList s₁ es := by
        ext e
        unfold flipOnList s₁
        by_cases h1 : e = e₀
        · subst h1; simp [he_not]
        · simp [h1]
      have htr₁ : IsResTrail tail head s₁ es (resDst tail head s e₀) w := by
        have hgen : ∀ (M : List E) (a b : V), e₀ ∉ M →
            IsResTrail tail head s M a b → IsResTrail tail head s₁ M a b := by
          intro M
          induction M with
          | nil => intro a b _ h; exact h
          | cons e' ms ih =>
              intro a b hnm ⟨hs', hm'⟩
              have hne : e' ≠ e₀ := fun h => hnm (by rw [h]; exact List.mem_cons_self ..)
              have hnm' : e₀ ∉ ms := fun h => hnm (List.mem_cons_of_mem _ h)
              have hse : s₁ e' = s e' := by simp [s₁, hne]
              refine ⟨?_, ?_⟩
              · unfold resSrc at hs' ⊢; rwa [hse]
              · have hd : resDst tail head s₁ e' = resDst tail head s e' := by
                  unfold resDst; rw [hse]
                rw [hd]
                exact ih _ _ hnm' hm'
        exact hgen es (resDst tail head s e₀) w he_not htr
      rw [hflip_eq]
      have ih := netFlow_flipOnList tail head g es s₁ (resDst tail head s e₀) w hes_nd htr₁ v
      have hstep := netFlow_flip_single tail head g s e₀ v
      rw [ih, hstep, hsrc]
      ring

private lemma exists_int5Flow_of_mod5Flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ZMod 5) (hg : IsNZMod5Flow tail head g) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  classical
  let excess : (E → Bool) → ℕ := fun s => ∑ v : V, (netFlow tail head (liftVal g s) v).natAbs
  have hne : (Finset.univ : Finset (E → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image Finset.univ excess hne
  have hbd : ∀ e : E, 0 < |liftVal g s e| ∧ |liftVal g s e| < 5 := by
    intro e
    have hval_pos : 0 < (g e).val := by
      have hne0 : (g e).val ≠ 0 := by
        intro h0
        apply hg.1 e
        have := ZMod.natCast_zmod_val (g e)
        rw [h0, Nat.cast_zero] at this
        exact this.symm
      omega
    have hval_lt : (g e).val < 5 := ZMod.val_lt (g e)
    unfold liftVal
    cases s e
    · simp only [Bool.false_eq_true, ite_false]
      rw [abs_of_neg (by omega)]
      omega
    · simp only [ite_true]
      rw [abs_of_pos (by omega)]
      omega
  have hmod5 : ∀ v : V, (5 : ℤ) ∣ netFlow tail head (liftVal g s) v := by
    intro v
    change ((5 : ℕ) : ℤ) ∣ netFlow tail head (liftVal g s) v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, netFlow_cast_zmod5]
    have hcast : (fun e => (liftVal g s e : ZMod 5)) = g := by
      ext e
      unfold liftVal
      cases s e
      · simp only [Bool.false_eq_true, ite_false, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
        have h5 : ((5 : ℤ) : ZMod 5) = 0 := by decide
        rw [h5, sub_zero]
      · simp only [ite_true, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]
    exact hg.2 v
  have hzero : ∀ v : V, netFlow tail head (liftVal g s) v = 0 := by
    by_contra hnot
    push Not at hnot
    have hex_pos : ∃ v₀ : V, 0 < netFlow tail head (liftVal g s) v₀ := by
      by_contra hle
      push Not at hle
      obtain ⟨v₁, hv₁⟩ := hnot
      have hlt₁ : netFlow tail head (liftVal g s) v₁ < 0 := lt_of_le_of_ne (hle v₁) hv₁
      have hsum_neg : (∑ v : V, netFlow tail head (liftVal g s) v) < 0 := by
        have hsub := Finset.sum_lt_sum (fun v _ => hle v) ⟨v₁, Finset.mem_univ v₁, hlt₁⟩
        simpa using hsub
      rw [sum_netFlow] at hsum_neg
      exact lt_irrefl 0 hsum_neg
    obtain ⟨v₀, hv₀⟩ := hex_pos
    have hv₀_ge5 : 5 ≤ netFlow tail head (liftVal g s) v₀ := by
      obtain ⟨k, hk⟩ := hmod5 v₀
      omega
    let A : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen (ResAdj tail head s) v₀ w)
    have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hA_nonneg : ∀ w ∈ A, 0 ≤ netFlow tail head (liftVal g s) w := by
      intro w hw
      by_contra hneg
      push Not at hneg
      have hw_le : netFlow tail head (liftVal g s) w ≤ -5 := by
        obtain ⟨k, hk⟩ := hmod5 w
        omega
      have hv₀w : v₀ ≠ w := fun h => by rw [h] at hv₀; omega
      have hreach : Relation.ReflTransGen (ResAdj tail head s) v₀ w := (Finset.mem_filter.mp hw).2
      obtain ⟨L, hnd, htr⟩ := exists_nodup_resTrail tail head s hreach
      let s' := flipOnList s L
      have hfl := netFlow_flipOnList tail head g L s v₀ w hnd htr
      have hlt_ex : excess s' < excess s := by
        unfold excess
        refine Finset.sum_lt_sum ?_ ⟨v₀, Finset.mem_univ v₀, ?_⟩
        · intro v _
          rw [hfl v]
          by_cases hv1 : v = v₀
          · subst hv1
            rw [if_neg hv₀w.symm, if_pos rfl]
            omega
          · by_cases hv2 : v = w
            · subst hv2
              rw [if_pos rfl, if_neg hv₀w]
              omega
            · rw [if_neg (Ne.symm hv2), if_neg (Ne.symm hv1)]
              simp
        · rw [hfl v₀, if_neg hv₀w.symm, if_pos rfl]
          omega
      have hmin := hs_min s' (Finset.mem_univ s')
      omega
    have hsum_pos : 0 < ∑ v ∈ A, netFlow tail head (liftVal g s) v := by
      have h := Finset.sum_lt_sum (fun v hv => hA_nonneg v hv) ⟨v₀, hv₀A, hv₀⟩
      simpa using h
    have hsum_le : (∑ v ∈ A, netFlow tail head (liftVal g s) v) ≤ 0 := by
      unfold netFlow
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun e _ => ?_
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ v ∈ A, if head e = v then liftVal g s e else 0) =
          if head e ∈ A then liftVal g s e else 0 := by
        by_cases hmem : head e ∈ A
        · rw [if_pos hmem, Finset.sum_eq_single (head e)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : head e ≠ b := fun h => hmem (h ▸ hb)
          simp [hne]
      have h2 : (∑ v ∈ A, if tail e = v then liftVal g s e else 0) =
          if tail e ∈ A then liftVal g s e else 0 := by
        by_cases hmem : tail e ∈ A
        · rw [if_pos hmem, Finset.sum_eq_single (tail e)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : tail e ≠ b := fun h => hmem (h ▸ hb)
          simp [hne]
      rw [h1, h2]
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A
      · simp [hh, ht]
      · rw [if_pos hh, if_neg ht, sub_zero]
        have hsf : s e = false := by
          cases hs : s e
          · rfl
          · exfalso
            have hr1 : Relation.ReflTransGen (ResAdj tail head s) v₀ (head e) :=
              (Finset.mem_filter.mp hh).2
            have hadj : ResAdj tail head s (head e) (tail e) :=
              ⟨e, by simp [resSrc, hs], by simp [resDst, hs]⟩
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
        have hlt5 : (g e).val < 5 := ZMod.val_lt (g e)
        unfold liftVal
        rw [hsf]
        simp only [Bool.false_eq_true, ite_false]
        omega
      · rw [if_neg hh, if_pos ht, zero_sub, neg_nonpos]
        have hst : s e = true := by
          cases hs : s e
          · exfalso
            have hr1 : Relation.ReflTransGen (ResAdj tail head s) v₀ (tail e) :=
              (Finset.mem_filter.mp ht).2
            have hadj : ResAdj tail head s (tail e) (head e) :=
              ⟨e, by simp [resSrc, hs], by simp [resDst, hs]⟩
            exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
          · rfl
        unfold liftVal
        rw [hst]
        simp only [ite_true]
        omega
      · simp [hh, ht]
    omega
  refine ⟨liftVal g s, hbd, fun v => ?_⟩
  exact (netFlow_eq_zero_iff tail head (liftVal g s) v).mp (hzero v)

-- Section 3: Bridgeless-preserving multigraph reductions and 2-edge-cut gluing

private lemma reflTransGen_map_drop {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
    (φ : V → W) (hstep : ∀ u w, R u w → φ u = φ w ∨ S (φ u) (φ w)) :
    ∀ {a b : V}, Relation.ReflTransGen R a b → Relation.ReflTransGen S (φ a) (φ b) := by
  intro a b hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head u w huw _ ih =>
      rcases hstep u w huw with heq | hs
      · rwa [heq]
      · exact Relation.ReflTransGen.head hs ih

private lemma bridgeless_map {V W E : Type} (tail head : E → V) (φ : V → W)
    (hbr : Bridgeless tail head) :
    Bridgeless (fun e => φ (tail e)) (fun e => φ (head e)) := by
  intro e
  refine reflTransGen_map_drop φ (fun u w hadj => Or.inr ?_) (hbr e)
  rcases hadj with ⟨e', hne, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
  · exact ⟨e', hne, Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
  · exact ⟨e', hne, Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma bridgeless_delete_loop {V E : Type} (tail head : E → V)
    (hbr : Bridgeless tail head) (e₀ : E) (hloop : tail e₀ = head e₀) :
    Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1) (fun e : {e : E // e ≠ e₀} => head e.1) := by
  intro ⟨e, he⟩
  refine reflTransGen_map_drop id (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases he0 : e' = e₀
  · subst he0
    left
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ht.symm.trans (hloop.trans hh)
    · exact hh.symm.trans (hloop.symm.trans ht)
  · right
    exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub), hdir⟩

private lemma bridgeless_contract_edge {V E : Type} [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (v u₀ : V) (hv_ne : v ≠ u₀) (e₀ : E)
    (he₀ : (tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) :
    let φ : V → {x : V // x ≠ v} := fun x =>
      if hx : x = v then ⟨u₀, hv_ne.symm⟩ else ⟨x, hx⟩
    Bridgeless (fun e : {e : E // e ≠ e₀} => φ (tail e.1))
      (fun e : {e : E // e ≠ e₀} => φ (head e.1)) := by
  intro φ ⟨e, he⟩
  have hφ_vu : φ v = φ u₀ := by
    simp [φ, hv_ne.symm]
  refine reflTransGen_map_drop φ (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases he0 : e' = e₀
  · subst he0
    left
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₀ with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
    · rw [← ht, ← hh, ht0, hh0, hφ_vu]
    · rw [← ht, ← hh, ht0, hh0, hφ_vu]
    · rw [← hh, ← ht, ht0, hh0, hφ_vu]
    · rw [← hh, ← ht, ht0, hh0, hφ_vu]
  · right
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
    · exact ⟨⟨e', he0⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma bridgeless_delete_parallel_deg2 {V E : Type} [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (v u₀ : V) (hv_ne : v ≠ u₀) (e₀ e₁ : E)
    (he₀ : (tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v))
    (he₁ : (tail e₁ = v ∧ head e₁ = u₀) ∨ (tail e₁ = u₀ ∧ head e₁ = v))
    (hinc : ∀ e : E, (tail e = v ∨ head e = v) → e = e₀ ∨ e = e₁) :
    let E' := {e : E // e ≠ e₀ ∧ e ≠ e₁}
    let V' := {x : V // x ≠ v}
    let φ : V → V' := fun x => if hx : x = v then ⟨u₀, hv_ne.symm⟩ else ⟨x, hx⟩
    Bridgeless (fun e : E' => φ (tail e.1)) (fun e : E' => φ (head e.1)) := by
  intro E' V' φ ⟨e, he0, he1⟩
  have hφ_vu : φ v = φ u₀ := by simp [φ, hv_ne.symm]
  refine reflTransGen_map_drop φ (fun a b hab => ?_) (hbr e)
  rcases hab with ⟨e', hne, hdir⟩
  by_cases h01 : e' = e₀ ∨ e' = e₁
  · left
    rcases h01 with rfl | rfl
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₀ with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
      · rw [← ht, ← hh, ht0, hh0, hφ_vu]
      · rw [← ht, ← hh, ht0, hh0, hφ_vu]
      · rw [← hh, ← ht, ht0, hh0, hφ_vu]
      · rw [← hh, ← ht, ht0, hh0, hφ_vu]
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
      · rw [← ht, ← hh, ht1, hh1, hφ_vu]
      · rw [← ht, ← hh, ht1, hh1, hφ_vu]
      · rw [← hh, ← ht, ht1, hh1, hφ_vu]
      · rw [← hh, ← ht, ht1, hh1, hφ_vu]
  · push Not at h01
    right
    rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨⟨e', h01⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inl ⟨congrArg φ ht, congrArg φ hh⟩⟩
    · exact ⟨⟨e', h01⟩, fun hsub => hne (congrArg Subtype.val hsub),
        Or.inr ⟨congrArg φ ht, congrArg φ hh⟩⟩

private lemma two_edge_cut_of_not_bridgeless_delete {V E : Type} [Fintype V] [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head) (e₀ : E)
    (hnb : ¬ Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1)
      (fun e : {e : E // e ≠ e₀} => head e.1)) :
    ∃ (e₁ : E) (A : Finset V),
      e₁ ≠ e₀ ∧
      tail e₁ ∈ A ∧ head e₁ ∉ A ∧
      ((tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A)) ∧
      ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A) := by
  classical
  unfold Bridgeless at hnb
  push Not at hnb
  obtain ⟨⟨e₁, he10⟩, hnot⟩ := hnb
  let R : V → V → Prop := fun u w =>
    ∃ e : E, e ≠ e₀ ∧ e ≠ e₁ ∧ ((tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u))
  let A : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen R (tail e₁) v)
  have hR_to_adj : ∀ u w, R u w →
      AdjWithout (fun e : {e : E // e ≠ e₀} => tail e.1)
        (fun e : {e : E // e ≠ e₀} => head e.1) ⟨e₁, he10⟩ u w := by
    intro u w ⟨e, he0, he1, hdir⟩
    exact ⟨⟨e, he0⟩, fun h => he1 (congrArg Subtype.val h), hdir⟩
  have ht1A : tail e₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hh1A : head e₁ ∉ A := by
    intro hmem
    have hr : Relation.ReflTransGen R (tail e₁) (head e₁) := (Finset.mem_filter.mp hmem).2
    exact hnot (reflTransGen_map_drop id (fun u w h => Or.inr (hR_to_adj u w h)) hr)
  have hother : ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A) := by
    intro e he0 he1
    constructor
    · intro htA
      have hr := (Finset.mem_filter.mp htA).2
      have hstep : R (tail e) (head e) := ⟨e, he0, he1, Or.inl ⟨rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.tail hstep⟩
    · intro hhA
      have hr := (Finset.mem_filter.mp hhA).2
      have hstep : R (head e) (tail e) := ⟨e, he0, he1, Or.inr ⟨rfl, rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.tail hstep⟩
  have he0_cross : (tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A) := by
    by_contra hsame
    have hiff : tail e₀ ∈ A ↔ head e₀ ∈ A := by
      by_cases ht0 : tail e₀ ∈ A <;> by_cases hh0 : head e₀ ∈ A <;> simp_all
    have hreach := hbr e₁
    have hstay : ∀ x y, Relation.ReflTransGen (AdjWithout tail head e₁) x y → x ∈ A → y ∈ A := by
      intro x y hxy hxA
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact hxA
      | @head a b hab _ ih =>
          apply ih
          rcases hab with ⟨e, hne1, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
          · by_cases he0' : e = e₀
            · subst he0'; exact hiff.mp (ht ▸ hxA) |> fun h => hh ▸ h
            · exact (hother e he0' hne1).mp (ht ▸ hxA) |> fun h => hh ▸ h
          · by_cases he0' : e = e₀
            · subst he0'; exact hiff.mpr (hh ▸ hxA) |> fun h => ht ▸ h
            · exact (hother e he0' hne1).mpr (hh ▸ hxA) |> fun h => ht ▸ h
    exact hh1A (hstay _ _ hreach ht1A)
  exact ⟨e₁, A, he10, ht1A, hh1A, he0_cross, hother⟩

private lemma glue_two_edge_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (e₀ e₁ : E) (he10 : e₁ ≠ e₀) (A : Finset V)
    (ht1 : tail e₁ ∈ A) (hh1 : head e₁ ∉ A)
    (he0_cross : (tail e₀ ∈ A ∧ head e₀ ∉ A) ∨ (tail e₀ ∉ A ∧ head e₀ ∈ A))
    (hother : ∀ e : E, e ≠ e₀ → e ≠ e₁ → (tail e ∈ A ↔ head e ∈ A))
    (g₁ : E → ZMod 5)
    (hg₁ : IsNZMod5Flow
      (fun e => if h : tail e ∈ A then some (⟨tail e, h⟩ : {x : V // x ∈ A}) else none)
      (fun e => if h : head e ∈ A then some (⟨head e, h⟩ : {x : V // x ∈ A}) else none) g₁)
    (g₂ : E → ZMod 5)
    (hg₂ : IsNZMod5Flow
      (fun e => if h : tail e ∉ A then some (⟨tail e, h⟩ : {x : V // x ∉ A}) else none)
      (fun e => if h : head e ∉ A then some (⟨head e, h⟩ : {x : V // x ∉ A}) else none) g₂) :
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  classical
  let φA : V → Option {x : V // x ∈ A} := fun x => if h : x ∈ A then some ⟨x, h⟩ else none
  let φB : V → Option {x : V // x ∉ A} := fun x => if h : x ∉ A then some ⟨x, h⟩ else none
  let σ : E → ZMod 5 := fun e => (if head e ∉ A then 1 else 0) - (if tail e ∉ A then 1 else 0)
  have hσ_noneA : ∀ f : E → ZMod 5,
      netFlow (fun e => φA (tail e)) (fun e => φA (head e)) f none =
        σ e₀ * f e₀ + σ e₁ * f e₁ := by
    intro f
    unfold netFlow
    have hterm : ∀ e : E,
        ((if φA (head e) = none then f e else 0) - (if φA (tail e) = none then f e else 0)) =
          σ e * f e := by
      intro e
      unfold φA σ
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A <;> simp [hh, ht]
    simp_rw [hterm]
    rw [Finset.sum_eq_add e₀ e₁ he10.symm]
    · rintro e _ ⟨hne0, hne1⟩
      have hiff := hother e hne0 hne1
      unfold σ
      by_cases ht : tail e ∈ A
      · have hh : head e ∈ A := hiff.mp ht
        simp [ht, hh]
      · have hh : head e ∉ A := fun h => ht (hiff.mpr h)
        simp [ht, hh]
    · intro h; exact absurd (Finset.mem_univ e₀) h
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hσ_noneB : ∀ f : E → ZMod 5,
      netFlow (fun e => φB (tail e)) (fun e => φB (head e)) f none =
        -(σ e₀ * f e₀ + σ e₁ * f e₁) := by
    intro f
    unfold netFlow
    have hterm : ∀ e : E,
        ((if φB (head e) = none then f e else 0) - (if φB (tail e) = none then f e else 0)) =
          -(σ e * f e) := by
      intro e
      unfold φB σ
      by_cases hh : head e ∈ A <;> by_cases ht : tail e ∈ A <;> simp [hh, ht]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_eq_add e₀ e₁ he10.symm]
    · rintro e _ ⟨hne0, hne1⟩
      have hiff := hother e hne0 hne1
      unfold σ
      by_cases ht : tail e ∈ A
      · have hh : head e ∈ A := hiff.mp ht
        simp [ht, hh]
      · have hh : head e ∉ A := fun h => ht (hiff.mpr h)
        simp [ht, hh]
    · intro h; exact absurd (Finset.mem_univ e₀) h
    · intro h; exact absurd (Finset.mem_univ e₁) h
  have hbal₁ : σ e₀ * g₁ e₀ + σ e₁ * g₁ e₁ = 0 := by
    rw [← hσ_noneA g₁]
    exact hg₁.2 none
  have hbal₂ : σ e₀ * g₂ e₀ + σ e₁ * g₂ e₁ = 0 := by
    have h := hg₂.2 none
    rw [hσ_noneB g₂, neg_eq_zero] at h
    exact h
  have hσe1 : σ e₁ = 1 := by simp [σ, ht1, hh1]
  have hσe0_nz : σ e₀ ≠ 0 := by
    unfold σ
    rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
    · simp [ht0, hh0]
    · simp [ht0, hh0]
  let c : ZMod 5 := g₁ e₁ * (g₂ e₁)⁻¹
  have hc_nz : c ≠ 0 := mul_ne_zero (hg₁.1 e₁) (inv_ne_zero (hg₂.1 e₁))
  have hc_e1 : c * g₂ e₁ = g₁ e₁ := by
    dsimp only [c]
    rw [mul_assoc, inv_mul_cancel₀ (hg₂.1 e₁), mul_one]
  have hc_e0 : c * g₂ e₀ = g₁ e₀ := by
    have hmul : σ e₀ * (c * g₂ e₀) = σ e₀ * g₁ e₀ := by
      have h1 : σ e₀ * g₁ e₀ = -(σ e₁ * g₁ e₁) := eq_neg_of_add_eq_zero_left hbal₁
      have h2 : σ e₀ * g₂ e₀ = -(σ e₁ * g₂ e₁) := eq_neg_of_add_eq_zero_left hbal₂
      calc σ e₀ * (c * g₂ e₀)
          = c * (σ e₀ * g₂ e₀) := by ring
        _ = c * (-(σ e₁ * g₂ e₁)) := by rw [h2]
        _ = -(σ e₁ * (c * g₂ e₁)) := by ring
        _ = -(σ e₁ * g₁ e₁) := by rw [hc_e1]
        _ = σ e₀ * g₁ e₀ := h1.symm
    exact mul_left_cancel₀ hσe0_nz hmul
  let g : E → ZMod 5 := fun e => if tail e ∈ A ∨ head e ∈ A then g₁ e else c * g₂ e
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs
    · exact hg₁.1 e
    · exact mul_ne_zero hc_nz (hg₂.1 e)
  · intro v
    by_cases hvA : v ∈ A
    · have hcons := hg₁.2 (some ⟨v, hvA⟩)
      rw [← hcons]
      unfold netFlow
      refine Finset.sum_congr rfl fun e _ => ?_
      have hh_iff : head e = v ↔ φA (head e) = some ⟨v, hvA⟩ := by
        unfold φA
        by_cases hh : head e ∈ A
        · simp [hh]
        · simp only [hh, dite_false, reduceCtorEq, iff_false]
          intro heq; exact hh (heq ▸ hvA)
      have ht_iff : tail e = v ↔ φA (tail e) = some ⟨v, hvA⟩ := by
        unfold φA
        by_cases ht : tail e ∈ A
        · simp [ht]
        · simp only [ht, dite_false, reduceCtorEq, iff_false]
          intro heq; exact ht (heq ▸ hvA)
      rw [if_congr hh_iff.symm rfl rfl, if_congr ht_iff.symm rfl rfl]
      by_cases hh : head e = v <;> by_cases ht : tail e = v
      · have hge : g e = g₁ e := by simp [g, ht ▸ hvA]
        simp [hh, ht, hge]
      · have hge : g e = g₁ e := by simp [g, hh ▸ hvA]
        simp [hh, ht, hge]
      · have hge : g e = g₁ e := by simp [g, ht ▸ hvA]
        simp [hh, ht, hge]
      · simp [hh, ht]
    · have hcons := hg₂.2 (some ⟨v, hvA⟩)
      have hmul0 : c * netFlow (fun e => φB (tail e)) (fun e => φB (head e)) g₂ (some ⟨v, hvA⟩) = 0 := by
        rw [hcons, mul_zero]
      rw [← netFlow_mul_left] at hmul0
      rw [← hmul0]
      unfold netFlow
      refine Finset.sum_congr rfl fun e _ => ?_
      have hh_iff : head e = v ↔ φB (head e) = some ⟨v, hvA⟩ := by
        unfold φB
        by_cases hh : head e ∉ A
        · simp [hh]
        · simp only [hh, dite_false, reduceCtorEq, iff_false]
          intro heq; exact hh (heq ▸ hvA)
      have ht_iff : tail e = v ↔ φB (tail e) = some ⟨v, hvA⟩ := by
        unfold φB
        by_cases ht : tail e ∉ A
        · simp [ht]
        · simp only [ht, dite_false, reduceCtorEq, iff_false]
          intro heq; exact ht (heq ▸ hvA)
      have hge_of_inc : (tail e = v ∨ head e = v) → g e = c * g₂ e := by
        intro hinc
        by_cases h0 : e = e₀
        · subst e
          have hmem : tail e₀ ∈ A ∨ head e₀ ∈ A := by
            rcases he0_cross with ⟨h, _⟩ | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr h
          dsimp only [g]
          rw [if_pos hmem, hc_e0]
        · by_cases h1 : e = e₁
          · subst e
            dsimp only [g]
            rw [if_pos (Or.inl ht1), hc_e1]
          · have hiff := hother e h0 h1
            have hnotA : ¬ (tail e ∈ A ∨ head e ∈ A) := by
              rcases hinc with ht | hh
              · have ht' : tail e ∉ A := ht ▸ hvA
                exact fun h => ht' (h.elim id hiff.mpr)
              · have hh' : head e ∉ A := hh ▸ hvA
                exact fun h => hh' (h.elim hiff.mp id)
            dsimp only [g]
            rw [if_neg hnotA]
      rw [if_congr hh_iff.symm rfl rfl, if_congr ht_iff.symm rfl rfl]
      by_cases hh : head e = v <;> by_cases ht : tail e = v
      · simp [hh, ht, hge_of_inc (Or.inl ht)]
      · simp [hh, ht, hge_of_inc (Or.inr hh)]
      · simp [hh, ht, hge_of_inc (Or.inl ht)]
      · simp [hh, ht]

-- Section 4: Induction on `|V| + |E|` for `|V| ≤ 9`

private lemma card_subtype_ne {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} + 1 = Fintype.card α := by
  have h1 : Fintype.card {x : α // ¬ x = a} = Fintype.card α - Fintype.card {x : α // x = a} :=
    Fintype.card_subtype_compl (fun x : α => x = a)
  have h2 : Fintype.card {x : α // x = a} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  change Fintype.card {x : α // ¬ x = a} + 1 = Fintype.card α
  omega

-- Section 2: Deletion-contraction boundary flow identity and finite certificates for m = 5, 6, 7

private def IsBoundaryFlow {m : ℕ} {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (sh : Fin m → V) (a : Fin m → ZMod 5) (g : E → ZMod 5) : Prop :=
  (∀ e, g e ≠ 0) ∧
  ∀ u : V, netFlow t h g u + (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = u), a i) = 0

private noncomputable def flowCount {m : ℕ} {V E : Type} [Fintype E] [DecidableEq V]
    (t h : E → V) (sh : Fin m → V) (a : Fin m → ZMod 5) : ℤ :=
  (Nat.card {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} : ℤ)

private def baseInd {m : ℕ} (r : Fin m → Fin m) (a : Fin m → ZMod 5) : ℤ :=
  if ∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a i) = 0 then 1 else 0

private def canonMap {m : ℕ} {V : Type} [DecidableEq V] (sh : Fin m → V) (i : Fin m) : Fin m :=
  (Finset.univ.filter (fun j : Fin m => sh j = sh i)).min' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma canonMap_spec {m : ℕ} {V : Type} [DecidableEq V] (sh : Fin m → V) (i : Fin m) :
    sh (canonMap sh i) = sh i :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun j : Fin m => sh j = sh i))
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).2

private lemma canonMap_iff {m : ℕ} {V : Type} [DecidableEq V] (sh : Fin m → V) (i j : Fin m) :
    canonMap sh i = canonMap sh j ↔ sh i = sh j := by
  constructor
  · intro heq
    rw [← canonMap_spec sh i, heq, canonMap_spec sh j]
  · intro heq
    unfold canonMap
    congr 1
    ext x
    simp [heq]

private lemma canonMap_le {m : ℕ} {V : Type} [DecidableEq V] (sh : Fin m → V) (i : Fin m) :
    canonMap sh i ≤ i :=
  Finset.min'_le (Finset.univ.filter (fun j : Fin m => sh j = sh i)) i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma canonMap_idem {m : ℕ} {V : Type} [DecidableEq V] (sh : Fin m → V) (i : Fin m) :
    canonMap sh (canonMap sh i) = canonMap sh i := by
  rw [canonMap_iff]
  exact canonMap_spec sh i

private lemma baseInd_eq_of_iff {m : ℕ} {V : Type} [DecidableEq V]
    (sh : Fin m → V) (r : Fin m → Fin m) (hiff : ∀ i j : Fin m, sh i = sh j ↔ r i = r j)
    (a : Fin m → ZMod 5) :
    (∀ u : V, (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = u), a i) = 0) ↔
    (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a i) = 0) := by
  refine ⟨fun h k => ?_, fun h u => ?_⟩
  · by_cases hex : ∃ j : Fin m, r j = k
    · obtain ⟨j, rfl⟩ := hex
      have hfil : Finset.univ.filter (fun i : Fin m => r i = r j) =
          Finset.univ.filter (fun i : Fin m => sh i = sh j) := by
        ext i; simp [hiff i j]
      rw [hfil]
      exact h (sh j)
    · push Not at hex
      have hfil : Finset.univ.filter (fun i : Fin m => r i = k) = ∅ := by
        ext i; simp [hex i]
      rw [hfil, Finset.sum_empty]
  · by_cases hex : ∃ j : Fin m, sh j = u
    · obtain ⟨j, rfl⟩ := hex
      have hfil : Finset.univ.filter (fun i : Fin m => sh i = sh j) =
          Finset.univ.filter (fun i : Fin m => r i = r j) := by
        ext i; simp [hiff i j]
      rw [hfil]
      exact h (r j)
    · push Not at hex
      have hfil : Finset.univ.filter (fun i : Fin m => sh i = u) = ∅ := by
        ext i; simp [hex i]
      rw [hfil, Finset.sum_empty]

private lemma flowCount_empty {m : ℕ} {V E : Type} [Fintype E] [DecidableEq V]
    (hE : IsEmpty E) (t h : E → V) (sh : Fin m → V) (a : Fin m → ZMod 5) :
    flowCount t h sh a = baseInd (canonMap sh) a := by
  unfold flowCount baseInd
  have hiff := baseInd_eq_of_iff sh (canonMap sh) (fun i j => (canonMap_iff sh i j).symm) a
  by_cases hcond : ∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => canonMap sh i = k), a i) = 0
  · rw [if_pos hcond]
    have hcondV := hiff.mpr hcond
    let g0 : E → ZMod 5 := fun e => hE.elim e
    have huniq : Unique {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} :=
      { default := ⟨g0, fun e => hE.elim e, fun u => by
          have hn : netFlow t h g0 u = 0 := by
            unfold netFlow
            exact Finset.sum_eq_zero fun e _ => hE.elim e
          rw [hn, zero_add]
          exact hcondV u⟩
        uniq := fun ⟨g, _⟩ => Subtype.ext (funext fun e => hE.elim e) }
    rw [Nat.card_unique]
    rfl
  · rw [if_neg hcond]
    have hemp : IsEmpty {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} :=
      ⟨fun ⟨g, hg⟩ => hcond (hiff.mp fun u => by
        have hn : netFlow t h g u = 0 := by
          unfold netFlow
          exact Finset.sum_eq_zero fun e _ => hE.elim e
        have hu := hg.2 u
        rw [hn, zero_add] at hu
        exact hu)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    rfl

private lemma zmod5_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 5) = 0 ↔ n % 5 = 0 := by
  rw [← ZMod.val_eq_zero, ZMod.val_natCast]

private lemma natCard_zmod5_ne_zero : Nat.card {c : ZMod 5 // c ≠ 0} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma flowCount_loop {m : ℕ} {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (sh : Fin m → V) (a : Fin m → ZMod 5) (e₀ : E) (hloop : t e₀ = h e₀) :
    flowCount t h sh a =
      4 * flowCount (fun e : {e : E // e ≠ e₀} => t e.1)
        (fun e : {e : E // e ≠ e₀} => h e.1) sh a := by
  unfold flowCount
  let E' := {e : E // e ≠ e₀}
  let t' : E' → V := fun e => t e.1
  let h' : E' → V := fun e => h e.1
  have hnet : ∀ (g : E → ZMod 5) (u : V),
      netFlow t h g u = netFlow t' h' (fun e => g e.1) u := by
    intro g u
    unfold netFlow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    have hl : ((if h e₀ = u then g e₀ else 0) - (if t e₀ = u then g e₀ else 0)) = 0 := by
      rw [hloop, sub_self]
    rw [hl, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
    let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.sum_equiv eSub _ _ (fun _ => rfl)).symm
  let eqv : {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} ≃
      {c : ZMod 5 // c ≠ 0} × {g' : E' → ZMod 5 // IsBoundaryFlow t' h' sh a g'} :=
    { toFun := fun ⟨g, hg⟩ =>
        (⟨g e₀, hg.1 e₀⟩, ⟨fun e => g e.1, fun e => hg.1 e.1, fun u => by
          rw [← hnet g u]; exact hg.2 u⟩)
      invFun := fun ⟨⟨c, hc⟩, ⟨g', hg'⟩⟩ =>
        ⟨fun e => if he : e = e₀ then c else g' ⟨e, he⟩,
         fun e => by dsimp only; split_ifs with he; exact hc; exact hg'.1 ⟨e, he⟩,
         fun u => by
          rw [hnet]
          have hfun : (fun e : E' => if he : e.1 = e₀ then c else g' ⟨e.1, he⟩) = g' := by
            funext e; simp [e.2]
          rw [hfun]
          exact hg'.2 u⟩
      left_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        funext e
        by_cases he : e = e₀
        · subst he; simp
        · simp [he]
      right_inv := fun ⟨⟨c, _⟩, ⟨g', _⟩⟩ => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp
        · funext e; simp [e.2] }
  have hcard : Nat.card {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} =
      4 * Nat.card {g' : E' → ZMod 5 // IsBoundaryFlow t' h' sh a g'} := by
    rw [Nat.card_congr eqv, Nat.card_prod, natCard_zmod5_ne_zero]
  rw [hcard]
  push_cast
  rfl

private lemma flowCount_nonloop {m : ℕ} {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V) (sh : Fin m → V) (a : Fin m → ZMod 5) (e₀ : E) (hne : t e₀ ≠ h e₀) :
    let E' := {e : E // e ≠ e₀}
    let V' := {v : V // v ≠ h e₀}
    let φ : V → V' := fun v => if hv : v = h e₀ then ⟨t e₀, hne⟩ else ⟨v, hv⟩
    flowCount t h sh a =
      flowCount (fun e : E' => φ (t e.1)) (fun e : E' => φ (h e.1)) (fun i => φ (sh i)) a -
      flowCount (fun e : E' => t e.1) (fun e : E' => h e.1) sh a := by
  dsimp only
  unfold flowCount
  let E' := {e : E // e ≠ e₀}
  let V' := {v : V // v ≠ h e₀}
  let φ : V → V' := fun v => if hv : v = h e₀ then ⟨t e₀, hne⟩ else ⟨v, hv⟩
  let t' : E' → V := fun e => t e.1
  let h' : E' → V := fun e => h e.1
  let tc : E' → V' := fun e => φ (t e.1)
  let hc : E' → V' := fun e => φ (h e.1)
  let shc : Fin m → V' := fun i => φ (sh i)
  let v₀ : V' := ⟨t e₀, hne⟩
  have hφ_eq_v₀ : ∀ v : V, φ v = v₀ ↔ v = t e₀ ∨ v = h e₀ := by
    intro v
    dsimp only [φ, v₀]
    by_cases hv : v = h e₀
    · rw [dif_pos hv]; simp [hv]
    · rw [dif_neg hv]
      exact ⟨fun h => Or.inl (congrArg Subtype.val h),
        fun h => Subtype.ext (h.resolve_right hv)⟩
  have hφ_eq_other : ∀ (u : V') (hu : u ≠ v₀) (v : V), φ v = u ↔ v = u.1 := by
    intro u hu v
    dsimp only [φ]
    by_cases hv : v = h e₀
    · rw [dif_pos hv]
      constructor
      · intro heq; exact absurd heq.symm hu
      · intro heq; exact absurd (heq.symm.trans hv) u.2
    · rw [dif_neg hv, Subtype.ext_iff]
  have hnet_v₀ : ∀ g' : E' → ZMod 5,
      netFlow tc hc g' v₀ = netFlow t' h' g' (t e₀) + netFlow t' h' g' (h e₀) := by
    intro g'
    unfold netFlow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [tc, hc, t', h']
    have h1 : (if φ (h e.1) = v₀ then g' e else 0) =
        (if h e.1 = t e₀ then g' e else 0) + (if h e.1 = h e₀ then g' e else 0) := by
      by_cases ha : h e.1 = t e₀ <;> by_cases hb : h e.1 = h e₀
      · exact absurd (ha.symm.trans hb) hne
      · simp [hφ_eq_v₀, ha, hne]
      · simp [hφ_eq_v₀, hb, hne.symm]
      · simp [hφ_eq_v₀, ha, hb]
    have h2 : (if φ (t e.1) = v₀ then g' e else 0) =
        (if t e.1 = t e₀ then g' e else 0) + (if t e.1 = h e₀ then g' e else 0) := by
      by_cases ha : t e.1 = t e₀ <;> by_cases hb : t e.1 = h e₀
      · exact absurd (ha.symm.trans hb) hne
      · simp [hφ_eq_v₀, ha, hne]
      · simp [hφ_eq_v₀, hb, hne.symm]
      · simp [hφ_eq_v₀, ha, hb]
    rw [h1, h2]
    ring
  have hsh_v₀ :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => shc i = v₀), a i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = t e₀), a i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = h e₀), a i) := by
    simp only [Finset.sum_filter, shc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : sh i = t e₀ <;> by_cases hb : sh i = h e₀
    · exact absurd (ha.symm.trans hb) hne
    · simp [hφ_eq_v₀, ha, hne]
    · simp [hφ_eq_v₀, hb, hne.symm]
    · simp [hφ_eq_v₀, ha, hb]
  have hnet_other : ∀ (g' : E' → ZMod 5) (u : V'), u ≠ v₀ →
      netFlow tc hc g' u = netFlow t' h' g' u.1 := by
    intro g' u hu
    unfold netFlow
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [tc, hc, t', h']
    simp only [hφ_eq_other u hu]
  have hsh_other : ∀ (u : V'), u ≠ v₀ →
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => shc i = u), a i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = u.1), a i) := by
    intro u hu
    simp only [Finset.sum_filter, shc, hφ_eq_other u hu]
  have hnet_ext : ∀ (g : E → ZMod 5) (u : V),
      netFlow t h g u =
        ((if h e₀ = u then g e₀ else 0) - (if t e₀ = u then g e₀ else 0)) +
        netFlow t' h' (fun e => g e.1) u := by
    intro g u
    unfold netFlow
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
    congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase e₀)]
    let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.sum_equiv eSub _ _ (fun _ => rfl)).symm
  let excess : (E' → ZMod 5) → ZMod 5 := fun g' =>
    netFlow t' h' g' (t e₀) + ∑ i ∈ Finset.univ.filter (fun i : Fin m => sh i = t e₀), a i
  let eqv : {g' : E' → ZMod 5 // IsBoundaryFlow tc hc shc a g'} ≃
      {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} ⊕
      {g' : E' → ZMod 5 // IsBoundaryFlow t' h' sh a g'} :=
    { toFun := fun ⟨g', hg'⟩ =>
        if hv : excess g' = 0 then
          Sum.inr ⟨g', hg'.1, fun u => by
            by_cases hut : u = t e₀
            · subst hut; exact hv
            · by_cases huh : u = h e₀
              · subst huh
                have h0 := hg'.2 v₀
                rw [hnet_v₀, hsh_v₀] at h0
                dsimp only [excess] at hv
                linear_combination h0 - hv
              · let u' : V' := ⟨u, huh⟩
                have hu' : u' ≠ v₀ := fun heq => hut (congrArg Subtype.val heq)
                have h0 := hg'.2 u'
                rw [hnet_other g' u' hu', hsh_other u' hu'] at h0
                exact h0⟩
        else
          Sum.inl ⟨fun e => if he : e = e₀ then excess g' else g' ⟨e, he⟩,
            fun e => by dsimp only; split_ifs with he; exact hv; exact hg'.1 ⟨e, he⟩,
            fun u => by
              rw [hnet_ext]
              have hfun : (fun e : E' => if he : e.1 = e₀ then excess g' else g' ⟨e.1, he⟩) = g' := by
                funext e; simp [e.2]
              rw [hfun]
              have he0val : (if he : e₀ = e₀ then excess g' else g' ⟨e₀, he⟩) = excess g' := dif_pos rfl
              rw [he0val]
              by_cases hut : u = t e₀
              · subst hut
                rw [if_neg hne.symm, if_pos rfl]
                dsimp only [excess]
                ring
              · by_cases huh : u = h e₀
                · subst huh
                  rw [if_pos rfl, if_neg hne]
                  have h0 := hg'.2 v₀
                  rw [hnet_v₀, hsh_v₀] at h0
                  dsimp only [excess]
                  linear_combination h0
                · rw [if_neg (Ne.symm huh), if_neg (Ne.symm hut)]
                  let u' : V' := ⟨u, huh⟩
                  have hu' : u' ≠ v₀ := fun heq => hut (congrArg Subtype.val heq)
                  have h0 := hg'.2 u'
                  rw [hnet_other g' u' hu', hsh_other u' hu'] at h0
                  linear_combination h0⟩
      invFun := fun s =>
        match s with
        | Sum.inl ⟨g, hg⟩ =>
            ⟨fun e => g e.1, fun e => hg.1 e.1, fun u => by
              by_cases hu : u = v₀
              · subst hu
                rw [hnet_v₀, hsh_v₀]
                have ht0 := hg.2 (t e₀)
                have hh0 := hg.2 (h e₀)
                rw [hnet_ext] at ht0 hh0
                rw [if_neg hne.symm, if_pos rfl] at ht0
                rw [if_pos rfl, if_neg hne] at hh0
                linear_combination ht0 + hh0
              · rw [hnet_other _ u hu, hsh_other u hu]
                have hu0 := hg.2 u.1
                rw [hnet_ext] at hu0
                have hut : t e₀ ≠ u.1 := fun heq => hu (Subtype.ext heq.symm)
                have huh : h e₀ ≠ u.1 := u.2.symm
                rw [if_neg huh, if_neg hut] at hu0
                linear_combination hu0⟩
        | Sum.inr ⟨g', hg'⟩ =>
            ⟨g', hg'.1, fun u => by
              by_cases hu : u = v₀
              · subst hu
                rw [hnet_v₀, hsh_v₀]
                linear_combination hg'.2 (t e₀) + hg'.2 (h e₀)
              · rw [hnet_other _ u hu, hsh_other u hu]
                exact hg'.2 u.1⟩
      left_inv := fun ⟨g', hg'⟩ => by
        dsimp only
        by_cases hv : excess g' = 0
        · rw [dif_pos hv]
        · rw [dif_neg hv]
          apply Subtype.ext; funext e; simp [e.2]
      right_inv := fun s => by
        rcases s with ⟨g, hg⟩ | ⟨g', hg'⟩
        · dsimp only
          have hex_eq : excess (fun e : E' => g e.1) = g e₀ := by
            have ht0 := hg.2 (t e₀)
            rw [hnet_ext, if_neg hne.symm, if_pos rfl] at ht0
            dsimp only [excess]
            linear_combination ht0
          rw [dif_neg (hex_eq ▸ hg.1 e₀)]
          congr 1
          apply Subtype.ext
          funext e
          by_cases he : e = e₀
          · subst he; simp [hex_eq]
          · simp [he]
        · dsimp only
          have hex_eq : excess g' = 0 := hg'.2 (t e₀)
          rw [dif_pos hex_eq] }
  have hcard : Nat.card {g' : E' → ZMod 5 // IsBoundaryFlow tc hc shc a g'} =
      Nat.card {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} +
      Nat.card {g' : E' → ZMod 5 // IsBoundaryFlow t' h' sh a g'} := by
    rw [Nat.card_congr eqv, Nat.card_sum]
  have hcardZ : (Nat.card {g' : E' → ZMod 5 // IsBoundaryFlow tc hc shc a g'} : ℤ) =
      (Nat.card {g : E → ZMod 5 // IsBoundaryFlow t h sh a g} : ℤ) +
      (Nat.card {g' : E' → ZMod 5 // IsBoundaryFlow t' h' sh a g'} : ℤ) := by
    exact_mod_cast hcard
  linarith

private def ZVal : ℕ → ℤ
  | 0 => 1
  | n + 1 => 4 ^ n - ZVal n

private lemma card_units_zmod5 : Fintype.card (Units (ZMod 5)) = 4 := by
  decide

private lemma zeroSumCount_eq (n : ℕ) :
    (Fintype.card {b : Fin n → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} : ℤ) = ZVal n := by
  induction n with
  | zero =>
    have huniq : Unique {b : Fin 0 → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun ⟨b, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    simp [ZVal, Fintype.card_unique]
  | succ n ih =>
    let eqv : (Fin n → Units (ZMod 5)) ≃
        {b : Fin n → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} ⊕
        {b : Fin (n + 1) → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} :=
      { toFun := fun b =>
          if hs : ∑ i : Fin n, (b i : ZMod 5) = 0 then
            Sum.inl ⟨b, hs⟩
          else
            Sum.inr ⟨Fin.snoc b (Units.mk0 (-(∑ i : Fin n, (b i : ZMod 5))) (neg_ne_zero.mpr hs)), by
              rw [Fin.sum_univ_castSucc]
              simp [Fin.snoc_castSucc, Fin.snoc_last]⟩
        invFun := fun s =>
          match s with
          | Sum.inl ⟨b, _⟩ => b
          | Sum.inr ⟨b', _⟩ => Fin.init b'
        left_inv := fun b => by
          dsimp only
          split_ifs with hs
          · rfl
          · funext i; simp [Fin.init, Fin.snoc_castSucc]
        right_inv := fun s => by
          rcases s with ⟨b, hb⟩ | ⟨b', hb'⟩
          · dsimp only; rw [dif_pos hb]
          · dsimp only
            have hsum_ne : ∑ i : Fin n, ((Fin.init b' i : Units (ZMod 5)) : ZMod 5) ≠ 0 := by
              intro h0
              rw [Fin.sum_univ_castSucc] at hb'
              have hcast : ∀ i : Fin n, b' i.castSucc = Fin.init b' i := fun _ => rfl
              simp_rw [hcast] at hb'
              rw [h0, zero_add] at hb'
              exact (b' (Fin.last n)).ne_zero hb'
            rw [dif_neg hsum_ne]
            congr 1
            apply Subtype.ext
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp only [Fin.snoc_last]
              apply Units.ext
              simp only [Units.val_mk0]
              rw [Fin.sum_univ_castSucc] at hb'
              have hcast : ∀ j : Fin n, b' j.castSucc = Fin.init b' j := fun _ => rfl
              simp_rw [hcast] at hb'
              linear_combination -hb'
            · intro j
              simp [Fin.snoc_castSucc, Fin.init] }
    have hcard : Fintype.card (Fin n → Units (ZMod 5)) =
        Fintype.card {b : Fin n → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} +
        Fintype.card {b : Fin (n + 1) → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} := by
      rw [Fintype.card_congr eqv, Fintype.card_sum]
    have hpow : (Fintype.card (Fin n → Units (ZMod 5)) : ℤ) = 4 ^ n := by
      rw [Fintype.card_fun, card_units_zmod5, Fintype.card_fin]
      norm_cast
    have hcardZ : (Fintype.card (Fin n → Units (ZMod 5)) : ℤ) =
        (Fintype.card {b : Fin n → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} : ℤ) +
        (Fintype.card {b : Fin (n + 1) → Units (ZMod 5) // ∑ i, (b i : ZMod 5) = 0} : ℤ) := by
      exact_mod_cast hcard
    simp only [ZVal]
    linarith

private lemma sum_base_eq_prod_Z {m : ℕ} (r : Fin m → Fin m) :
    (∑ a : Fin m → Units (ZMod 5), baseInd r (fun i => (a i : ZMod 5))) =
    ∏ k : Fin m, ZVal (Finset.univ.filter (fun i : Fin m => r i = k)).card := by
  classical
  unfold baseInd
  have h1 : (∑ a : Fin m → Units (ZMod 5),
      if ∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), (a i : ZMod 5)) = 0
      then (1 : ℤ) else 0) =
      (Fintype.card {a : Fin m → Units (ZMod 5) //
        ∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), (a i : ZMod 5)) = 0} : ℤ) := by
    rw [Finset.sum_boole]
    simp [Fintype.card_subtype]
  rw [h1]
  let fiber := fun k : Fin m => {i : Fin m // r i = k}
  let eqv1 : {a : Fin m → Units (ZMod 5) //
        ∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), (a i : ZMod 5)) = 0} ≃
      (∀ k : Fin m, {b : fiber k → Units (ZMod 5) // ∑ i : fiber k, (b i : ZMod 5) = 0}) :=
    { toFun := fun ⟨a, ha⟩ k => ⟨fun i => a i.1, by
        have hk := ha k
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i : Fin m => r i = k))] at hk
        let eF : fiber k ≃ (Finset.univ.filter (fun i : Fin m => r i = k) : Finset (Fin m)) :=
          { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Fintype.sum_equiv eF (fun x : fiber k => (a x.1 : ZMod 5))
          (fun x : (Finset.univ.filter (fun i : Fin m => r i = k) : Finset (Fin m)) => (a x.1 : ZMod 5))
          (fun _ => rfl)).trans hk⟩
      invFun := fun f => ⟨fun i => (f (r i)).1 ⟨i, rfl⟩, fun k => by
        have hk := (f k).2
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun i : Fin m => r i = k))]
        let eF : fiber k ≃ (Finset.univ.filter (fun i : Fin m => r i = k) : Finset (Fin m)) :=
          { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hsum : (∑ x : fiber k, ((f k).1 x : ZMod 5)) =
            ∑ y : (Finset.univ.filter (fun i : Fin m => r i = k) : Finset (Fin m)),
              (((f (r y.1)).1 ⟨y.1, rfl⟩ : Units (ZMod 5)) : ZMod 5) :=
          Fintype.sum_equiv eF _ _ (fun x => by
            cases x with | mk xi hx =>
            dsimp only [eF]
            subst hx
            rfl)
        exact hsum.symm.trans hk⟩
      left_inv := fun ⟨a, _⟩ => by apply Subtype.ext; funext i; rfl
      right_inv := fun f => by
        funext k
        apply Subtype.ext
        funext ⟨i, hi⟩
        subst hi
        rfl }
  rw [Fintype.card_congr eqv1, Fintype.card_pi]
  push_cast
  refine Finset.prod_congr rfl fun k _ => ?_
  let n := (Finset.univ.filter (fun i : Fin m => r i = k)).card
  have hcard_fib : Fintype.card (fiber k) = n := by
    simp [fiber, n, Fintype.card_subtype]
  let eFin : fiber k ≃ Fin n := (Fintype.equivFin (fiber k)).trans (finCongr hcard_fib)
  let eqv2 : {b : fiber k → Units (ZMod 5) // ∑ i : fiber k, (b i : ZMod 5) = 0} ≃
      {b : Fin n → Units (ZMod 5) // ∑ i : Fin n, (b i : ZMod 5) = 0} :=
    { toFun := fun ⟨b, hb⟩ => ⟨b ∘ eFin.symm, by
        have hsum := Fintype.sum_equiv eFin (fun x : fiber k => (b x : ZMod 5))
          (fun y : Fin n => ((b (eFin.symm y) : Units (ZMod 5)) : ZMod 5))
          (fun x => by simp)
        exact hsum.symm.trans hb⟩
      invFun := fun ⟨b, hb⟩ => ⟨b ∘ eFin, by
        have hsum := Fintype.sum_equiv eFin (fun x : fiber k => ((b (eFin x) : Units (ZMod 5)) : ZMod 5))
          (fun y : Fin n => (b y : ZMod 5)) (fun _ => rfl)
        exact hsum.trans hb⟩
      left_inv := fun ⟨b, _⟩ => by apply Subtype.ext; funext x; simp
      right_inv := fun ⟨b, _⟩ => by apply Subtype.ext; funext x; simp }
  rw [Fintype.card_congr eqv2]
  exact zeroSumCount_eq n

-- Dihedral group action on `Fin m`

private def dihedralFun (m : ℕ) (hm : 0 < m) (rev : Bool) (shift : Fin m) (i : Fin m) : Fin m :=
  if rev then ⟨(shift.val + (m - 1 - i.val)) % m, Nat.mod_lt _ hm⟩
  else ⟨(i.val + shift.val) % m, Nat.mod_lt _ hm⟩

private lemma mod_eq_of_add_mod_eq {m x y a : ℕ} (hx : x < m) (hy : y < m) (ha : a < m)
    (h : (x + a) % m = (y + a) % m) : x = y := by
  by_cases hxa : x + a < m <;> by_cases hya : y + a < m
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_of_lt hya] at h; omega
  · rw [Nat.mod_eq_of_lt hxa, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hya] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

private lemma dihedralFun_true_invol (m : ℕ) (hm : 0 < m) (shift i : Fin m) :
    dihedralFun m hm true shift (dihedralFun m hm true shift i) = i := by
  ext
  simp only [dihedralFun, if_true]
  have hi := i.isLt
  set a := (shift.val + (m - 1 - i.val)) % m
  have ha : a < m := Nat.mod_lt _ hm
  refine mod_eq_of_add_mod_eq (Nat.mod_lt _ hm) hi ha ?_
  have h1 : ((shift.val + (m - 1 - a)) % m + a) % m = (shift.val + (m - 1)) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have h2 : (i.val + a) % m = (shift.val + (m - 1)) % m := by
    rw [Nat.add_mod, show a % m = (shift.val + (m - 1 - i.val)) % m from Nat.mod_mod _ _,
      ← Nat.add_mod]
    congr 1; omega
  exact h1.trans h2.symm

private lemma dihedralFun_false_inv (m : ℕ) (hm : 0 < m) (shift i : Fin m) :
    dihedralFun m hm false ⟨(m - shift.val) % m, Nat.mod_lt _ hm⟩
      (dihedralFun m hm false shift i) = i := by
  ext
  simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte]
  have hi := i.isLt
  have hs := shift.isLt
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.val + shift.val + (m - shift.val) = i.val + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private def dihedralEquiv (m : ℕ) (hm : 0 < m) (rev : Bool) (shift : Fin m) : Fin m ≃ Fin m :=
  if hrev : rev then
    { toFun := dihedralFun m hm true shift
      invFun := dihedralFun m hm true shift
      left_inv := dihedralFun_true_invol m hm shift
      right_inv := dihedralFun_true_invol m hm shift }
  else
    { toFun := dihedralFun m hm false shift
      invFun := dihedralFun m hm false ⟨(m - shift.val) % m, Nat.mod_lt _ hm⟩
      left_inv := dihedralFun_false_inv m hm shift
      right_inv := fun i => by
        ext
        simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte]
        have hi := i.isLt
        have hs := shift.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        by_cases hs0 : shift.val = 0
        · simp [hs0, Nat.mod_eq_of_lt hi]
        · have hms : (m - shift.val) % m = m - shift.val := Nat.mod_eq_of_lt (by omega)
          rw [hms]
          have h1 : i.val + (m - shift.val) + shift.val = i.val + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }

private lemma dihedralEquiv_apply (m : ℕ) (hm : 0 < m) (rev : Bool) (shift i : Fin m) :
    dihedralEquiv m hm rev shift i = dihedralFun m hm rev shift i := by
  cases rev <;> rfl

private lemma dihedralFun_comp (m : ℕ) (hm : 0 < m) (r₁ r₂ : Bool) (s₁ s₂ i : Fin m) :
    dihedralFun m hm r₁ s₁ (dihedralFun m hm r₂ s₂ i) =
    dihedralFun m hm (xor r₁ r₂)
      ⟨(s₁.val + (if r₁ then m - s₂.val else s₂.val)) % m, Nat.mod_lt _ hm⟩ i := by
  ext
  have hi := i.isLt
  have hs1 := s₁.isLt
  have hs2 := s₂.isLt
  cases r₁ <;> cases r₂
  · simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod i.val ((s₁.val + s₂.val) % m), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  · simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((s₁.val + s₂.val) % m), Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  · simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte, Bool.true_xor]
    set a := (i.val + s₂.val) % m
    have ha : a < m := Nat.mod_lt _ hm
    refine mod_eq_of_add_mod_eq (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) ha ?_
    have h1 : ((s₁.val + (m - 1 - a)) % m + a) % m = (s₁.val + (m - 1)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have h2 : (((s₁.val + (m - s₂.val)) % m + (m - 1 - i.val)) % m + a) % m =
        (s₁.val + (m - 1)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, show a % m = (i.val + s₂.val) % m from Nat.mod_mod _ _,
        ← Nat.add_mod]
      rw [Nat.add_mod ((s₁.val + (m - s₂.val)) % m + (m - 1 - i.val)),
        Nat.add_mod ((s₁.val + (m - s₂.val)) % m) (m - 1 - i.val),
        Nat.mod_mod, ← Nat.add_mod (s₁.val + (m - s₂.val)) (m - 1 - i.val),
        ← Nat.add_mod]
      have h4 : s₁.val + (m - s₂.val) + (m - 1 - i.val) + (i.val + s₂.val) =
          s₁.val + (m - 1) + m := by omega
      rw [h4, Nat.add_mod_right]
    exact h1.trans h2.symm
  · simp only [dihedralFun, Bool.false_eq_true, ↓reduceIte, Bool.xor_self]
    set a := (s₂.val + (m - 1 - i.val)) % m
    have ha : a < m := Nat.mod_lt _ hm
    refine mod_eq_of_add_mod_eq (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) ha ?_
    have h1 : ((s₁.val + (m - 1 - a)) % m + a) % m = (s₁.val + (m - 1)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have h2 : ((i.val + (s₁.val + (m - s₂.val)) % m) % m + a) % m =
        (s₁.val + (m - 1)) % m := by
      rw [Nat.add_mod, Nat.mod_mod, show a % m = (s₂.val + (m - 1 - i.val)) % m from Nat.mod_mod _ _,
        ← Nat.add_mod]
      rw [Nat.add_mod (i.val + (s₁.val + (m - s₂.val)) % m),
        Nat.add_mod i.val ((s₁.val + (m - s₂.val)) % m),
        Nat.mod_mod, ← Nat.add_mod i.val (s₁.val + (m - s₂.val)),
        ← Nat.add_mod]
      have h4 : i.val + (s₁.val + (m - s₂.val)) + (s₂.val + (m - 1 - i.val)) =
          s₁.val + (m - 1) + m := by omega
      rw [h4, Nat.add_mod_right]
    exact h1.trans h2.symm

private lemma sum_dihedral_comp (m : ℕ) (hm : 0 < m) (r₀ : Bool) (s₀ : Fin m)
    (F : (Fin m → Fin m) → ℤ) :
    (∑ rev : Bool, ∑ shift : Fin m, F (fun i => dihedralFun m hm rev shift (dihedralFun m hm r₀ s₀ i))) =
    (∑ rev : Bool, ∑ shift : Fin m, F (dihedralFun m hm rev shift)) := by
  let shiftAdd : ℕ → Fin m ≃ Fin m := fun c =>
    { toFun := fun s => ⟨(s.val + c) % m, Nat.mod_lt _ hm⟩
      invFun := fun s => ⟨(s.val + (m - c % m)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun s => by
        ext
        dsimp only
        have hs := s.isLt
        have hc : c % m < m := Nat.mod_lt _ hm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : (s.val + c + (m - c % m)) % m = (s.val + c % m + (m - c % m)) % m := by
          rw [Nat.add_mod (s.val + c), Nat.add_mod s.val c, Nat.add_mod (s.val + c % m),
            Nat.add_mod s.val (c % m), Nat.mod_mod]
        rw [h1]
        have h2 : s.val + c % m + (m - c % m) = s.val + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
      right_inv := fun s => by
        ext
        dsimp only
        have hs := s.isLt
        have hc : c % m < m := Nat.mod_lt _ hm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h1 : (s.val + (m - c % m) + c) % m = (s.val + (m - c % m) + c % m) % m := by
          rw [Nat.add_mod (s.val + (m - c % m)) c, Nat.add_mod (s.val + (m - c % m)) (c % m), Nat.mod_mod]
        rw [h1]
        have h2 : s.val + (m - c % m) + c % m = s.val + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hs] }
  have hstep : ∀ r : Bool,
      (∑ shift : Fin m, F (fun i => dihedralFun m hm r shift (dihedralFun m hm r₀ s₀ i))) =
      ∑ shift : Fin m, F (dihedralFun m hm (xor r r₀) shift) := by
    intro r
    have heq : ∀ shift : Fin m,
        (fun i => dihedralFun m hm r shift (dihedralFun m hm r₀ s₀ i)) =
        dihedralFun m hm (xor r r₀) (shiftAdd (if r then m - s₀.val else s₀.val) shift) := by
      intro shift; funext i; exact dihedralFun_comp m hm r r₀ shift s₀ i
    simp_rw [heq]
    exact Fintype.sum_equiv (shiftAdd (if r then m - s₀.val else s₀.val)) _ _ (fun _ => rfl)
  simp_rw [hstep]
  cases r₀
  · simp
  · rw [Fintype.sum_bool, Fintype.sum_bool, add_comm]
    simp

-- Certificate functionals and deletion-contraction theorem

private def certLHS (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (Φ : (Fin m → ZMod 5) → ℤ) : ℤ :=
  (cert.map fun p => p.2 *
    ∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
      Φ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))).sum

private def certRHS (m : ℕ) (D : ℤ) (Φ : (Fin m → ZMod 5) → ℤ) : ℤ :=
  D * ∑ a : Fin m → Units (ZMod 5), Φ (fun i => (a i : ZMod 5))

private lemma certLHS_mul (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (k : ℤ) (Φ : (Fin m → ZMod 5) → ℤ) :
    certLHS m hm cert (fun a => k * Φ a) = k * certLHS m hm cert Φ := by
  unfold certLHS
  induction cert with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsum : (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
        k * Φ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) =
        k * (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
        Φ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) := by
      simp_rw [← Finset.mul_sum]
    rw [hsum]
    ring

private lemma certRHS_mul (m : ℕ) (D k : ℤ) (Φ : (Fin m → ZMod 5) → ℤ) :
    certRHS m D (fun a => k * Φ a) = k * certRHS m D Φ := by
  unfold certRHS
  rw [← Finset.mul_sum]
  ring

private lemma certLHS_sub (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (Φ₁ Φ₂ : (Fin m → ZMod 5) → ℤ) :
    certLHS m hm cert (fun a => Φ₁ a - Φ₂ a) =
      certLHS m hm cert Φ₁ - certLHS m hm cert Φ₂ := by
  unfold certLHS
  induction cert with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsum : (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
        (Φ₁ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5)) -
         Φ₂ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5)))) =
        (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
          Φ₁ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) -
        (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
          Φ₂ (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hsum]
    ring

private lemma certRHS_sub (m : ℕ) (D : ℤ) (Φ₁ Φ₂ : (Fin m → ZMod 5) → ℤ) :
    certRHS m D (fun a => Φ₁ a - Φ₂ a) = certRHS m D Φ₁ - certRHS m D Φ₂ := by
  unfold certRHS
  rw [Finset.sum_sub_distrib]
  ring

private lemma baseInd_singleton {m : ℕ} (r : Fin m → Fin m)
    (hsing : ∃ k : Fin m, (Finset.univ.filter (fun i : Fin m => r i = k)).card = 1)
    (a : Fin m → ZMod 5) (ha : ∀ i, a i ≠ 0) :
    baseInd r a = 0 := by
  obtain ⟨k, hk⟩ := hsing
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hk
  unfold baseInd
  rw [if_neg]
  intro hall
  have h0 := hall k
  rw [hi₀, Finset.sum_singleton] at h0
  exact ha i₀ h0

private lemma baseInd_comp_equiv {m : ℕ} (r : Fin m → Fin m) (e : Fin m ≃ Fin m)
    (a : Fin m → ZMod 5) :
    baseInd (r ∘ e) a = baseInd r (a ∘ e.symm) := by
  unfold baseInd
  have heq : (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r (e i) = k), a i) = 0) ↔
      (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a (e.symm i)) = 0) := by
    refine forall_congr' fun k => ?_
    have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => r (e i) = k), a i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a (e.symm i) := by
      simp only [Finset.sum_filter]
      exact Fintype.sum_equiv e _ _ (fun i => by simp)
    rw [hsum]
  simp only [Function.comp_def, heq]

private lemma certLHS_baseInd_eq_four_mul (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (r : Fin m → Fin m) :
    certLHS m hm cert (baseInd r) =
    4 * (cert.map fun p => p.2 *
      ∑ rev : Bool, ∑ shift : Fin m,
        baseInd r (fun i => ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))).sum := by
  have hscale : ∀ (c : Units (ZMod 5)) (a : Fin m → ZMod 5),
      baseInd r (fun i => (c : ZMod 5) * a i) = baseInd r a := by
    intro c a
    unfold baseInd
    have heq : (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), (c : ZMod 5) * a i) = 0) ↔
        (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a i) = 0) := by
      refine forall_congr' fun k => ?_
      rw [← Finset.mul_sum]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left c.ne_zero, fun h => by rw [h, mul_zero]⟩
    simp only [heq]
  unfold certLHS
  induction cert with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hinner : ∀ (rev : Bool) (shift : Fin m),
        (∑ c : Units (ZMod 5),
          baseInd r (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) =
        4 * baseInd r (fun i => ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5)) := by
      intro rev shift
      simp_rw [hscale]
      rw [Finset.sum_const, Finset.card_univ, card_units_zmod5]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    ring

private lemma certLHS_baseInd_dihedral (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (r : Fin m → Fin m) (r₀ : Bool) (s₀ : Fin m) :
    certLHS m hm cert (baseInd (r ∘ dihedralEquiv m hm r₀ s₀)) =
    certLHS m hm cert (baseInd r) := by
  rw [certLHS_baseInd_eq_four_mul, certLHS_baseInd_eq_four_mul]
  congr 1
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let e := dihedralEquiv m hm r₀ s₀
  obtain ⟨s₀', hs₀'⟩ : ∃ s₀' : Fin m, ∀ i : Fin m, e.symm i = dihedralFun m hm r₀ s₀' i := by
    cases r₀
    · refine ⟨⟨(m - s₀.val) % m, Nat.mod_lt _ hm⟩, fun i => rfl⟩
    · exact ⟨s₀, fun i => rfl⟩
  have hrew : (∑ rev : Bool, ∑ shift : Fin m,
        baseInd (r ∘ dihedralEquiv m hm r₀ s₀)
          (fun i => ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) =
      ∑ rev : Bool, ∑ shift : Fin m,
        baseInd r (fun i => ((p.1.getD (dihedralFun m hm rev shift (dihedralFun m hm r₀ s₀' i)).val 0 : ℕ) : ZMod 5)) := by
    refine Finset.sum_congr rfl fun rev _ => Finset.sum_congr rfl fun shift _ => ?_
    rw [baseInd_comp_equiv r (dihedralEquiv m hm r₀ s₀)]
    congr 1; funext i; simp [e, hs₀']
  rw [hrew]
  exact sum_dihedral_comp m hm r₀ s₀' (fun f => baseInd r (fun i => ((p.1.getD (f i).val 0 : ℕ) : ZMod 5)))

private lemma certRHS_baseInd_dihedral (m : ℕ) (hm : 0 < m) (D : ℤ)
    (r : Fin m → Fin m) (r₀ : Bool) (s₀ : Fin m) :
    certRHS m D (baseInd (r ∘ dihedralEquiv m hm r₀ s₀)) =
    certRHS m D (baseInd r) := by
  unfold certRHS
  congr 1
  let e := dihedralEquiv m hm r₀ s₀
  let eqvA : (Fin m → Units (ZMod 5)) ≃ (Fin m → Units (ZMod 5)) :=
    { toFun := fun a => a ∘ e.symm
      invFun := fun a => a ∘ e
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  exact Fintype.sum_equiv eqvA _ _ (fun a => baseInd_comp_equiv r e (fun i => (a i : ZMod 5)))

-- Canonical partition list enumeration and fast evaluators

private def extendCanon (k : ℕ) (L : List ℕ) : List (List ℕ) :=
  ((List.range k).filter (fun j => L.getD j k == j) ++ [k]).map (fun v => L ++ [v])

private def allCanonParts : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allCanonParts k).flatMap (extendCanon k)

private lemma mem_allCanonParts :
    ∀ (m : ℕ) (c : Fin m → ℕ),
      (∀ i : Fin m, c i ≤ i.val) →
      (∀ (i : Fin m) (h : c i < m), c ⟨c i, h⟩ = c i) →
      (List.finRange m).map c ∈ allCanonParts m := by
  intro m
  induction m with
  | zero =>
    intro c _ _
    simp [allCanonParts]
  | succ k ih =>
    intro c hle hidem
    let c' : Fin k → ℕ := fun i => c i.castSucc
    have hle' : ∀ i : Fin k, c' i ≤ i.val := fun i => hle i.castSucc
    have hidem' : ∀ (i : Fin k) (h : c' i < k), c' ⟨c' i, h⟩ = c' i := by
      intro i h
      exact hidem i.castSucc (Nat.lt_succ_of_lt h)
    have hmem' : (List.finRange k).map c' ∈ allCanonParts k := ih c' hle' hidem'
    have hfin : (List.finRange (k + 1)).map c = ((List.finRange k).map c') ++ [c (Fin.last k)] := by
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      rfl
    rw [hfin, allCanonParts, List.mem_flatMap]
    refine ⟨(List.finRange k).map c', hmem', ?_⟩
    unfold extendCanon
    rw [List.mem_map]
    refine ⟨c (Fin.last k), ?_, rfl⟩
    rw [List.mem_append, List.mem_singleton]
    have hlast : c (Fin.last k) ≤ k := hle (Fin.last k)
    by_cases heq : c (Fin.last k) = k
    · exact Or.inr heq
    · left
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      have hlt : c (Fin.last k) < k := by omega
      have hget : ((List.finRange k).map c').getD (c (Fin.last k)) k =
          c' ⟨c (Fin.last k), hlt⟩ := by
        rw [List.getD_eq_getElem?_getD]
        have hlen : c (Fin.last k) < ((List.finRange k).map c').length := by simp [hlt]
        rw [List.getElem?_eq_getElem hlen]
        simp [c']
      rw [hget]
      have hid := hidem (Fin.last k) (Nat.lt_succ_of_lt hlt)
      change c ⟨c (Fin.last k), Nat.lt_succ_of_lt hlt⟩ == c (Fin.last k)
      rw [hid, beq_self_eq_true]

private def isNoSingList (L : List ℕ) : Bool :=
  L.all (fun v => 2 ≤ L.count v)

private def toCanonList (m : ℕ) (L : List ℕ) : List ℕ :=
  (List.range m).map (fun i =>
    match L.findIdx? (fun x => x == L.getD i 0) with
    | some j => j
    | none => i)

private def permList (m : ℕ) (rev : Bool) (shift : ℕ) (L : List ℕ) : List ℕ :=
  (List.range m).map (fun i =>
    L.getD (if rev then (shift + (m - 1 - i)) % m else (i + shift) % m) 0)

private def checkBaseIndList (m : ℕ) (L : List ℕ) (a : List ℕ) : Bool :=
  (List.range m).all fun k =>
    (((List.range m).filter (fun i => L.getD i 0 == k)).foldl (fun acc i => acc + a.getD i 0) 0) % 5 == 0

private def fastCertLHS (m : ℕ) (cert : List (List ℕ × ℤ)) (L : List ℕ) : ℤ :=
  (cert.map fun p => p.2 *
    ([false, true].map fun rev =>
      ((List.range m).map fun shift =>
        if checkBaseIndList m L (permList m rev shift p.1) then (1 : ℤ) else 0).sum).sum).sum

private def fastProdZ (m : ℕ) (L : List ℕ) : ℤ :=
  ((List.range m).map fun k => ZVal (((List.range m).filter (fun i => L.getD i 0 == k)).length)).prod

private def isGoodTupleList (m : ℕ) (a : List ℕ) : Bool :=
  a.length == m &&
  a.all (fun x => 0 < x && x < 5) &&
  (a.foldl (· + ·) 0) % 5 == 0 &&
  (List.range 5).any fun x =>
    (List.range m).all fun k =>
      ((List.range k).foldl (fun acc i => acc + a.getD i 0) 0) % 5 != x

private def cert5 : List (List ℕ × ℤ) :=
  [([1, 1, 1, 3, 4], 9), ([1, 1, 2, 2, 4], 33), ([1, 1, 3, 1, 4], 9)]

private def reps5 : List (List ℕ) :=
  [[0, 0, 0, 0, 0], [0, 0, 0, 3, 3], [0, 0, 2, 0, 2]]

private def cert6 : List (List ℕ × ℤ) :=
  [([1, 1, 1, 2, 1, 4], -56), ([1, 1, 1, 2, 2, 3], 232), ([1, 1, 1, 2, 3, 2], -50),
   ([1, 1, 1, 3, 1, 3], -47), ([1, 1, 1, 4, 4, 4], 16), ([1, 1, 2, 1, 2, 3], 140),
   ([1, 1, 3, 1, 1, 3], -54), ([1, 1, 3, 4, 2, 4], -8), ([1, 1, 4, 1, 4, 4], 24),
   ([1, 2, 3, 2, 3, 4], 8)]

private def reps6 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 4, 4], [0, 0, 0, 3, 0, 3], [0, 0, 0, 3, 3, 3],
   [0, 0, 2, 0, 0, 2], [0, 0, 2, 0, 2, 2], [0, 0, 2, 2, 4, 4], [0, 0, 2, 3, 2, 3],
   [0, 0, 2, 3, 3, 2], [0, 1, 0, 1, 0, 1], [0, 1, 0, 3, 1, 3], [0, 1, 2, 0, 1, 2]]

private def cert7 : List (List ℕ × ℤ) :=
  [([1, 1, 1, 2, 1, 1, 3], 78), ([1, 1, 1, 2, 1, 2, 2], -33), ([1, 1, 1, 2, 2, 4, 4], 33),
   ([1, 1, 1, 2, 3, 3, 4], -36), ([1, 1, 1, 2, 3, 4, 3], -33), ([1, 1, 1, 3, 1, 4, 4], 99),
   ([1, 1, 1, 3, 2, 3, 4], -27), ([1, 1, 1, 3, 2, 4, 3], 3), ([1, 1, 1, 3, 4, 1, 4], 30),
   ([1, 1, 2, 1, 2, 4, 4], 48), ([1, 1, 2, 1, 4, 2, 4], -54), ([1, 1, 2, 1, 4, 3, 3], 51),
   ([1, 1, 2, 2, 1, 4, 4], 24), ([1, 1, 2, 2, 3, 2, 4], 51), ([1, 1, 2, 2, 4, 1, 4], -3),
   ([1, 1, 2, 3, 2, 2, 4], 81), ([1, 1, 3, 1, 1, 4, 4], -78)]

private def reps7 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 5, 5], [0, 0, 0, 0, 4, 0, 4], [0, 0, 0, 0, 4, 4, 4],
   [0, 0, 0, 3, 0, 0, 3], [0, 0, 0, 3, 0, 3, 3], [0, 0, 0, 3, 3, 5, 5], [0, 0, 0, 3, 4, 3, 4],
   [0, 0, 0, 3, 4, 4, 3], [0, 0, 2, 0, 0, 2, 2], [0, 0, 2, 0, 2, 0, 2], [0, 0, 2, 0, 2, 5, 5],
   [0, 0, 2, 0, 4, 2, 4], [0, 0, 2, 0, 4, 4, 2], [0, 0, 2, 2, 0, 5, 5], [0, 0, 2, 3, 0, 2, 3],
   [0, 0, 2, 3, 0, 3, 2], [0, 0, 2, 3, 2, 3, 2], [0, 1, 0, 1, 4, 0, 4], [0, 1, 0, 3, 0, 1, 3]]

private lemma cert5_good : cert5.all (fun p => isGoodTupleList 5 p.1) = true := by decide
private lemma cert6_good : cert6.all (fun p => isGoodTupleList 6 p.1) = true := by decide
private lemma cert7_good : cert7.all (fun p => isGoodTupleList 7 p.1) = true := by decide

private lemma cert5_reps_ok : reps5.all (fun L => 4 * fastCertLHS 5 cert5 L == 10 * fastProdZ 5 L) = true := by decide
private lemma cert6_reps_ok : reps6.all (fun L => 4 * fastCertLHS 6 cert6 L == 12 * fastProdZ 6 L) = true := by decide
private lemma cert7_reps_ok : reps7.all (fun L => 4 * fastCertLHS 7 cert7 L == 4 * fastProdZ 7 L) = true := by decide

private def coveredByReps (m : ℕ) (reps : List (List ℕ)) (L : List ℕ) : Bool :=
  !isNoSingList L ||
  [false, true].any fun rev =>
    (List.range m).any fun shift =>
      reps.contains (toCanonList m (permList m rev shift L))

private lemma reps5_cover :
    (allCanonParts 5).all (coveredByReps 5 reps5) = true := by decide

private lemma reps6_cover :
    (allCanonParts 6).all (coveredByReps 6 reps6) = true := by decide

private lemma reps7_cover_nested :
    (allCanonParts 4).all (fun p4 =>
      (extendCanon 4 p4).all (fun p5 =>
        (extendCanon 5 p5).all (fun p6 =>
          (extendCanon 6 p6).all (coveredByReps 7 reps7)))) = true := by decide

private lemma reps7_cover :
    ∀ L ∈ allCanonParts 7, coveredByReps 7 reps7 L = true := by
  intro L hL
  change L ∈ (((allCanonParts 4).flatMap (extendCanon 4)).flatMap (extendCanon 5)).flatMap (extendCanon 6) at hL
  rw [List.mem_flatMap] at hL
  obtain ⟨p6, hp6, hL6⟩ := hL
  rw [List.mem_flatMap] at hp6
  obtain ⟨p5, hp5, hp65⟩ := hp6
  rw [List.mem_flatMap] at hp5
  obtain ⟨p4, hp4, hp54⟩ := hp5
  have h4 := List.all_eq_true.mp reps7_cover_nested p4 hp4
  have h5 := List.all_eq_true.mp h4 p5 hp54
  have h6 := List.all_eq_true.mp h5 p6 hp65
  exact List.all_eq_true.mp h6 L hL6

-- Bridge between `List` evaluators and `Fin m` sums / products

private lemma list_range_eq_map_finRange (m : ℕ) :
    List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

private lemma getD_map_finRange {m : ℕ} (f : Fin m → ℕ) (i : Fin m) :
    ((List.finRange m).map f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem?_getD]
  have hlen : i.val < ((List.finRange m).map f).length := by simp [i.isLt]
  rw [List.getElem?_eq_getElem hlen]
  simp

private lemma foldl_add_filter (P : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ (L : List ℕ) (init : ℕ),
      (L.filter P).foldl (fun acc i => acc + f i) init =
      init + ((L.filter P).map f).sum := by
  intro L
  induction L with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.filter_cons]
    cases hPx : P x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
    · simp only [↓reduceIte, List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private lemma sum_finRange_eq_sum_univ {m : ℕ} {M : Type} [AddCommMonoid M] (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  rw [← Fin.sum_univ_def]

private lemma checkBaseIndList_eq_baseInd {m : ℕ} (r : Fin m → Fin m) (a : List ℕ) :
    (if checkBaseIndList m ((List.finRange m).map (fun i => (r i).val)) a then (1 : ℤ) else 0) =
    baseInd r (fun i => ((a.getD i.val 0 : ℕ) : ZMod 5)) := by
  let L := (List.finRange m).map (fun i => (r i).val)
  unfold checkBaseIndList baseInd
  have hsum_k : ∀ k : Fin m,
      (((List.range m).filter (fun i => L.getD i 0 == k.val)).map (fun i => a.getD i 0)).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a.getD i.val 0 := by
    intro k
    rw [list_range_eq_map_finRange, List.filter_map, List.map_map]
    have hfil : (List.finRange m).filter ((fun i => L.getD i 0 == k.val) ∘ Fin.val) =
        (List.finRange m).filter (fun i : Fin m => decide (r i = k)) := by
      refine List.filter_congr fun i _ => ?_
      simp only [Function.comp_def, L, getD_map_finRange, Fin.ext_iff]
      by_cases h : (r i).val = k.val <;> simp [h]
    rw [hfil]
    have hnodup : ((List.finRange m).filter (fun i : Fin m => decide (r i = k))).Nodup :=
      (List.nodup_finRange m).filter _
    have htoFinset : ((List.finRange m).filter (fun i : Fin m => decide (r i = k))).toFinset =
        Finset.univ.filter (fun i : Fin m => r i = k) := by
      ext i; simp
    rw [← htoFinset]
    exact (List.sum_toFinset (fun i : Fin m => a.getD i.val 0) hnodup).symm
  have hiff : ((List.range m).all fun k =>
      (((List.range m).filter (fun i => L.getD i 0 == k)).foldl (fun acc i => acc + a.getD i 0) 0) % 5 == 0) = true ↔
      (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), ((a.getD i.val 0 : ℕ) : ZMod 5)) = 0) := by
    rw [List.all_eq_true]
    constructor
    · intro h k
      have hk := h k.val (List.mem_range.mpr k.isLt)
      rw [beq_iff_eq, foldl_add_filter, zero_add, hsum_k k] at hk
      have hcast : ((∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), a.getD i.val 0 : ℕ) : ZMod 5) = 0 :=
        (zmod5_natCast_eq_zero_iff _).mpr hk
      simpa using hcast
    · intro h k hk
      rw [List.mem_range] at hk
      let kf : Fin m := ⟨k, hk⟩
      have hkf := h kf
      rw [beq_iff_eq, foldl_add_filter, zero_add]
      change (((List.range m).filter (fun i => L.getD i 0 == kf.val)).map (fun i => a.getD i 0)).sum % 5 = 0
      rw [hsum_k kf]
      have hcast : ((∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = kf), a.getD i.val 0 : ℕ) : ZMod 5) = 0 := by
        simpa using hkf
      exact (zmod5_natCast_eq_zero_iff _).mp hcast
  by_cases h : (∀ k : Fin m, (∑ i ∈ Finset.univ.filter (fun i : Fin m => r i = k), ((a.getD i.val 0 : ℕ) : ZMod 5)) = 0)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · have hfalse : ((List.range m).all fun k =>
        (((List.range m).filter (fun i => L.getD i 0 == k)).foldl (fun acc i => acc + a.getD i 0) 0) % 5 == 0) = false := by
      cases hb : ((List.range m).all fun k =>
        (((List.range m).filter (fun i => L.getD i 0 == k)).foldl (fun acc i => acc + a.getD i 0) 0) % 5 == 0)
      · rfl
      · exact absurd (hiff.mp hb) h
    rw [hfalse, if_neg (by decide), if_neg h]

private lemma fastCertLHS_eq_certLHS (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ))
    (r : Fin m → Fin m) :
    4 * fastCertLHS m cert ((List.finRange m).map (fun i => (r i).val)) =
    certLHS m hm cert (baseInd r) := by
  rw [certLHS_baseInd_eq_four_mul]
  congr 1
  unfold fastCertLHS
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton, Fintype.sum_bool, add_comm]
  congr 1 <;> {
    rw [list_range_eq_map_finRange, List.map_map, sum_finRange_eq_sum_univ]
    refine Finset.sum_congr rfl fun shift _ => ?_
    dsimp only [Function.comp_def]
    rw [checkBaseIndList_eq_baseInd]
    congr 1
    funext i
    simp [permList, dihedralFun, List.getD_eq_getElem?_getD, i.isLt]
  }

private lemma fastProdZ_eq_prod_Z {m : ℕ} (r : Fin m → Fin m) :
    fastProdZ m ((List.finRange m).map (fun i => (r i).val)) =
    ∏ k : Fin m, ZVal (Finset.univ.filter (fun i : Fin m => r i = k)).card := by
  unfold fastProdZ
  rw [list_range_eq_map_finRange, List.map_map]
  have hprod : ∀ (f : Fin m → ℤ), ((List.finRange m).map f).prod = ∏ k : Fin m, f k := by
    intro f
    have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
    have hto : (List.finRange m).toFinset = Finset.univ := by ext i; simp
    rw [← hto]
    exact (List.prod_toFinset f hnodup).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [Function.comp_def]
  congr 1
  rw [List.filter_map, List.length_map]
  have hfil : (List.finRange m).filter ((fun i => ((List.finRange m).map (fun j => (r j).val)).getD i 0 == k.val) ∘ Fin.val) =
      (List.finRange m).filter (fun i : Fin m => decide (r i = k)) := by
    refine List.filter_congr fun i _ => ?_
    simp only [Function.comp_def, getD_map_finRange, Fin.ext_iff]
    by_cases h : (r i).val = k.val <;> simp [h]
  rw [hfil]
  have hnodup : ((List.finRange m).filter (fun i : Fin m => decide (r i = k))).Nodup :=
    (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

private lemma toCanonList_permList_eq (m : ℕ) (hm : 0 < m) (r : Fin m → Fin m)
    (rev : Bool) (shift : Fin m) :
    toCanonList m (permList m rev shift.val ((List.finRange m).map (fun i => (r i).val))) =
    (List.finRange m).map (fun i => (canonMap (r ∘ dihedralEquiv m hm rev shift) i).val) := by
  let P := permList m rev shift.val ((List.finRange m).map (fun i => (r i).val))
  have hP_len : P.length = m := by simp [P, permList]
  have hP_get : ∀ i : Fin m, P.getD i.val 0 = (r (dihedralEquiv m hm rev shift i)).val := by
    intro i
    dsimp only [P, permList]
    rw [List.getD_eq_getElem?_getD]
    have hlt : i.val < ((List.range m).map (fun j =>
        ((List.finRange m).map (fun k => (r k).val)).getD
          (if rev then (shift.val + (m - 1 - j)) % m else (j + shift.val) % m) 0)).length := by
      simp [i.isLt]
    rw [List.getElem?_eq_getElem hlt]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    have hidx : (if rev then (shift.val + (m - 1 - i.val)) % m else (i.val + shift.val) % m) =
        (dihedralEquiv m hm rev shift i).val := by
      rw [dihedralEquiv_apply]; cases rev <;> rfl
    rw [hidx, getD_map_finRange]
  unfold toCanonList
  rw [list_range_eq_map_finRange, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp_def]
  set c := canonMap (r ∘ dihedralEquiv m hm rev shift) i
  have hc_mem : (r (dihedralEquiv m hm rev shift c)).val = (r (dihedralEquiv m hm rev shift i)).val :=
    congrArg Fin.val (canonMap_spec (r ∘ dihedralEquiv m hm rev shift) i)
  have hc_min : ∀ j : Fin m, j < c → (r (dihedralEquiv m hm rev shift j)).val ≠ (r (dihedralEquiv m hm rev shift i)).val := by
    intro j hj heq
    have hle : c ≤ j := Finset.min'_le
      (Finset.univ.filter (fun x : Fin m => (r ∘ dihedralEquiv m hm rev shift) x = (r ∘ dihedralEquiv m hm rev shift) i))
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext heq⟩)
    exact not_lt_of_ge hle hj
  have hfind : P.findIdx? (fun x => x == P.getD i.val 0) = some c.val := by
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    refine ⟨by omega, ?_⟩
    rw [List.findIdx_eq (by omega)]
    refine ⟨?_, ?_⟩
    · have hget : P[c.val]'(by omega) = P.getD c.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget, hP_get c, hP_get i, hc_mem, beq_self_eq_true]
    · intro j hj
      have hjm : j < m := lt_trans hj c.isLt
      let jf : Fin m := ⟨j, hjm⟩
      have hget : P[j]'(by omega) = P.getD j 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget, show P.getD j 0 = P.getD jf.val 0 from rfl, hP_get jf, hP_get i]
      exact beq_eq_false_iff_ne.mpr (hc_min jf hj)
  change (match P.findIdx? (fun x => x == P.getD i.val 0) with | some j => j | none => i.val) = c.val
  rw [hfind]

-- Base-case identity for any `(m, cert, D, reps)` whose `decide` checks hold

private lemma base_cert_identity
    (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ)) (D : ℤ) (reps : List (List ℕ))
    (hgood_nz : ∀ p ∈ cert, p.1.length = m ∧ ∀ x ∈ p.1, 0 < x ∧ x < 5)
    (hreps_ok : reps.all (fun L => 4 * fastCertLHS m cert L == D * fastProdZ m L) = true)
    (hcover : ∀ L ∈ allCanonParts m, coveredByReps m reps L = true)
    {V : Type} [DecidableEq V] (sh : Fin m → V) :
    certLHS m hm cert (baseInd (canonMap sh)) =
    certRHS m D (baseInd (canonMap sh)) := by
  classical
  let r : Fin m → Fin m := canonMap sh
  by_cases hsing : ∃ k : Fin m, (Finset.univ.filter (fun i : Fin m => r i = k)).card = 1
  · have hLHS0 : certLHS m hm cert (baseInd r) = 0 := by
      unfold certLHS
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp_nz := hgood_nz p hp
      have hsum0 : (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
          baseInd r (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) = 0 := by
        refine Finset.sum_eq_zero fun rev _ => Finset.sum_eq_zero fun shift _ =>
          Finset.sum_eq_zero fun c _ => baseInd_singleton r hsing _ fun i => ?_
        apply mul_ne_zero c.ne_zero
        let j := dihedralFun m hm rev shift i
        have hget_mem : p.1.getD j.val 0 ∈ p.1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem (by omega)
        obtain ⟨hpos, hlt5⟩ := hp_nz.2 _ hget_mem
        intro h0
        have hmod : p.1.getD j.val 0 % 5 = 0 := (zmod5_natCast_eq_zero_iff _).mp h0
        omega
      rw [hsum0, mul_zero]
    have hRHS0 : certRHS m D (baseInd r) = 0 := by
      unfold certRHS
      have hsum0 : (∑ a : Fin m → Units (ZMod 5), baseInd r (fun i => (a i : ZMod 5))) = 0 :=
        Finset.sum_eq_zero fun a _ => baseInd_singleton r hsing _ (fun i => (a i).ne_zero)
      rw [hsum0, mul_zero]
    rw [hLHS0, hRHS0]
  · let L := (List.finRange m).map (fun i => (r i).val)
    have hL_mem : L ∈ allCanonParts m :=
      mem_allCanonParts m (fun i => (r i).val)
        (fun i => canonMap_le sh i)
        (fun i h => congrArg Fin.val (canonMap_idem sh i))
    have hcov := hcover L hL_mem
    have hns : isNoSingList L = true := by
      unfold isNoSingList
      rw [List.all_eq_true]
      intro v hv
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      have hcnt : L.count (r j).val = (Finset.univ.filter (fun i : Fin m => r i = r j)).card := by
        dsimp only [L]
        rw [List.count_eq_length_filter, List.filter_map, List.length_map]
        have hfil : (List.finRange m).filter ((fun x => x == (r j).val) ∘ fun i => (r i).val) =
            (List.finRange m).filter (fun i : Fin m => decide (r i = r j)) := by
          refine List.filter_congr fun i _ => ?_
          simp only [Function.comp_def, Fin.ext_iff]
          by_cases h : (r i).val = (r j).val <;> simp [h]
        rw [hfil]
        have hnodup : ((List.finRange m).filter (fun i : Fin m => decide (r i = r j))).Nodup :=
          (List.nodup_finRange m).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1; ext i; simp
      have hpos : 0 < (Finset.univ.filter (fun i : Fin m => r i = r j)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hne1 : (Finset.univ.filter (fun i : Fin m => r i = r j)).card ≠ 1 :=
        fun h1 => hsing ⟨r j, h1⟩
      rw [decide_eq_true_eq]
      omega
    unfold coveredByReps at hcov
    rw [hns, Bool.not_true, Bool.false_or] at hcov
    rw [List.any_eq_true] at hcov
    obtain ⟨rev, _, hcov2⟩ := hcov
    rw [List.any_eq_true] at hcov2
    obtain ⟨sval, hsval_mem, hcont⟩ := hcov2
    have hsval_lt : sval < m := List.mem_range.mp hsval_mem
    let shift : Fin m := ⟨sval, hsval_lt⟩
    let r' : Fin m → Fin m := canonMap (r ∘ dihedralEquiv m hm rev shift)
    have hr'_eq : toCanonList m (permList m rev shift.val L) = (List.finRange m).map (fun i => (r' i).val) :=
      toCanonList_permList_eq m hm r rev shift
    have hrep_mem : (List.finRange m).map (fun i => (r' i).val) ∈ reps := by
      rw [← hr'_eq]
      exact List.contains_iff_mem.mp hcont
    have hok := List.all_eq_true.mp hreps_ok _ hrep_mem
    rw [beq_iff_eq] at hok
    have hbase_eq : baseInd (r ∘ dihedralEquiv m hm rev shift) = baseInd r' := by
      funext a
      unfold baseInd
      have hiff' := baseInd_eq_of_iff (r ∘ dihedralEquiv m hm rev shift) r'
        (fun i j => (canonMap_iff _ i j).symm) a
      have hiff2 := baseInd_eq_of_iff (r ∘ dihedralEquiv m hm rev shift)
        (r ∘ dihedralEquiv m hm rev shift) (fun _ _ => Iff.rfl) a
      simp only [hiff2.symm.trans hiff']
    rw [← certLHS_baseInd_dihedral m hm cert r rev shift,
      ← certRHS_baseInd_dihedral m hm D r rev shift, hbase_eq]
    rw [← fastCertLHS_eq_certLHS m hm cert r']
    unfold certRHS
    rw [sum_base_eq_prod_Z r', ← fastProdZ_eq_prod_Z r']
    exact hok

-- General deletion-contraction theorem for `flowCount`

private lemma certLHS_eq_certRHS_flowCount
    (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ)) (D : ℤ) (reps : List (List ℕ))
    (hgood_nz : ∀ p ∈ cert, p.1.length = m ∧ ∀ x ∈ p.1, 0 < x ∧ x < 5)
    (hreps_ok : reps.all (fun L => 4 * fastCertLHS m cert L == D * fastProdZ m L) = true)
    (hcover : ∀ L ∈ allCanonParts m, coveredByReps m reps L = true) :
    ∀ (k : ℕ) {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      (t h : E → V) (sh : Fin m → V),
      Fintype.card E = k →
      certLHS m hm cert (flowCount t h sh) = certRHS m D (flowCount t h sh) := by
  intro k
  induction k with
  | zero =>
    intro V E _ _ _ t h sh hk
    have hE : IsEmpty E := Fintype.card_eq_zero_iff.mp hk
    have hfun : flowCount t h sh = baseInd (canonMap sh) :=
      funext (flowCount_empty hE t h sh)
    rw [hfun]
    exact base_cert_identity m hm cert D reps hgood_nz hreps_ok hcover sh
  | succ k ih =>
    intro V E _ _ _ t h sh hk
    classical
    have hneE : Nonempty E := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e₀⟩ := hneE
    have hE'_card : Fintype.card {e : E // e ≠ e₀} = k := by
      have := card_subtype_ne e₀
      omega
    by_cases hloop : t e₀ = h e₀
    · have hfun : flowCount t h sh = fun a =>
          4 * flowCount (fun e : {e : E // e ≠ e₀} => t e.1)
            (fun e : {e : E // e ≠ e₀} => h e.1) sh a :=
        funext fun a => flowCount_loop t h sh a e₀ hloop
      rw [hfun, certLHS_mul, certRHS_mul, ih _ _ sh hE'_card]
    · let V' := {v : V // v ≠ h e₀}
      let φ : V → V' := fun v => if hv : v = h e₀ then ⟨t e₀, hloop⟩ else ⟨v, hv⟩
      have hfun : flowCount t h sh = fun a =>
          flowCount (fun e : {e : E // e ≠ e₀} => φ (t e.1))
            (fun e : {e : E // e ≠ e₀} => φ (h e.1)) (fun i => φ (sh i)) a -
          flowCount (fun e : {e : E // e ≠ e₀} => t e.1)
            (fun e : {e : E // e ≠ e₀} => h e.1) sh a :=
        funext fun a => flowCount_nonloop t h sh a e₀ hloop
      rw [hfun, certLHS_sub, certRHS_sub, ih _ _ _ hE'_card, ih _ _ sh hE'_card]

-- Good boundary tuples and dihedral/scaling invariance

private def IsGoodTuple {m : ℕ} (a : Fin m → ZMod 5) : Prop :=
  (∀ i, a i ≠ 0) ∧
  ∃ x : ZMod 5, ∀ k : Fin m, (∑ i : Fin m, if i.val < k.val then a i else 0) ≠ x

private lemma isGoodTuple_scale {m : ℕ} {a : Fin m → ZMod 5} (ha : IsGoodTuple a)
    (c : Units (ZMod 5)) : IsGoodTuple (fun i => (c : ZMod 5) * a i) := by
  refine ⟨fun i => mul_ne_zero c.ne_zero (ha.1 i), ?_⟩
  obtain ⟨x, hx⟩ := ha.2
  refine ⟨(c : ZMod 5) * x, fun k heq => hx k ?_⟩
  have h1 : (∑ i : Fin m, if i.val < k.val then (c : ZMod 5) * a i else 0) =
      (c : ZMod 5) * ∑ i : Fin m, if i.val < k.val then a i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h1] at heq
  exact mul_left_cancel₀ c.ne_zero heq

private lemma isGoodTuple_shift {m : ℕ} (hm : 0 < m) {a : Fin m → ZMod 5}
    (ha : IsGoodTuple a) (hsum0 : ∑ i : Fin m, a i = 0) (s : Fin m) :
    IsGoodTuple (fun i => a (dihedralFun m hm false s i)) := by
  refine ⟨fun i => ha.1 _, ?_⟩
  obtain ⟨x, hx⟩ := ha.2
  let S : Fin m → ZMod 5 := fun j => ∑ i : Fin m, if i.val < j.val then a i else 0
  refine ⟨x - S s, fun k heq => ?_⟩
  let ks : Fin m := ⟨(k.val + s.val) % m, Nat.mod_lt _ hm⟩
  have hpart : (∑ i : Fin m, if i.val < k.val then a (dihedralFun m hm false s i) else 0) =
      S ks - S s := by
    have hbij : (∑ i : Fin m, if i.val < k.val then a (dihedralFun m hm false s i) else 0) =
        ∑ j : Fin m, if ((dihedralEquiv m hm false s).symm j).val < k.val then a j else 0 := by
      let e := dihedralEquiv m hm false s
      refine (Fintype.sum_equiv e _ _ fun i => ?_)
      have he : e i = dihedralFun m hm false s i := dihedralEquiv_apply m hm false s i
      have hsym : e.symm (e i) = i := e.symm_apply_apply i
      rw [he] at hsym
      rw [he, hsym]
    rw [hbij]
    have hpred : ∀ j : Fin m,
        ((dihedralEquiv m hm false s).symm j).val < k.val ↔
        if k.val + s.val < m then (s.val ≤ j.val ∧ j.val < k.val + s.val)
        else (s.val ≤ j.val ∨ j.val < k.val + s.val - m) := by
      intro j
      have hj := j.isLt
      have hk := k.isLt
      have hs := s.isLt
      have hsymm : ((dihedralEquiv m hm false s).symm j).val = (j.val + (m - s.val) % m) % m := rfl
      rw [hsymm]
      by_cases hs0 : s.val = 0
      · simp [hs0, Nat.mod_eq_of_lt hj, hk]
      · have hms : (m - s.val) % m = m - s.val := Nat.mod_eq_of_lt (by omega)
        rw [hms]
        by_cases hjs : s.val ≤ j.val
        · have hmod : (j.val + (m - s.val)) % m = j.val - s.val := by
            have h1 : j.val + (m - s.val) = (j.val - s.val) + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          split_ifs <;> omega
        · have hmod : (j.val + (m - s.val)) % m = j.val + m - s.val := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [hmod]
          split_ifs <;> omega
    by_cases hlt : k.val + s.val < m
    · have hks : ks.val = k.val + s.val := Nat.mod_eq_of_lt hlt
      have hsub : S ks - S s = ∑ j : Fin m, if s.val ≤ j.val ∧ j.val < k.val + s.val then a j else 0 := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hks]
        by_cases h1 : j.val < s.val <;> by_cases h2 : j.val < k.val + s.val
        · simp [h1, h2, show ¬ s.val ≤ j.val by omega]
        · omega
        · simp [h1, h2, show s.val ≤ j.val by omega]
        · simp [h1, h2]
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hpred j, hlt]
    · have hks : ks.val = k.val + s.val - m := by
        dsimp only [ks]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsub : S ks - S s =
          (∑ j : Fin m, if s.val ≤ j.val ∨ j.val < k.val + s.val - m then a j else 0) -
          ∑ j : Fin m, a j := by
        dsimp only [S]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hks]
        have hj := j.isLt
        have hk := k.isLt
        have hs := s.isLt
        by_cases h1 : j.val < k.val + s.val - m <;> by_cases h2 : j.val < s.val
        · simp [h1, h2]
        · omega
        · have hnot : ¬ (s.val ≤ j.val ∨ j.val < k.val + s.val - m) := by omega
          rw [if_neg h1, if_pos h2, if_neg hnot]
        · simp [h1, h2, show s.val ≤ j.val by omega]
      rw [hsum0, sub_zero] at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hpred j, hlt]
  rw [hpart] at heq
  exact hx ks (sub_left_inj.mp heq)

private lemma isGoodTuple_rev {m : ℕ} (hm : 0 < m) {a : Fin m → ZMod 5}
    (ha : IsGoodTuple a) (hsum0 : ∑ i : Fin m, a i = 0) :
    IsGoodTuple (fun i => a (dihedralFun m hm true ⟨0, hm⟩ i)) := by
  refine ⟨fun i => ha.1 _, ?_⟩
  obtain ⟨x, hx⟩ := ha.2
  refine ⟨-x, fun k heq => ?_⟩
  let S : Fin m → ZMod 5 := fun j => ∑ i : Fin m, if i.val < j.val then a i else 0
  by_cases hk0 : k.val = 0
  · have h0 : (∑ i : Fin m, if i.val < k.val then a (dihedralFun m hm true ⟨0, hm⟩ i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_; simp [hk0]
    rw [h0] at heq
    have hx0 : S ⟨0, hm⟩ = x := by
      have : S ⟨0, hm⟩ = 0 := Finset.sum_eq_zero fun i _ => by simp
      rw [this]; linear_combination -heq
    exact hx ⟨0, hm⟩ hx0
  · let mk : Fin m := ⟨m - k.val, by have := k.isLt; omega⟩
    have hbij : (∑ i : Fin m, if i.val < k.val then a (dihedralFun m hm true ⟨0, hm⟩ i) else 0) =
        ∑ j : Fin m, if m - k.val ≤ j.val then a j else 0 := by
      let e := dihedralEquiv m hm true ⟨0, hm⟩
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have hi := i.isLt
      have hk := k.isLt
      have heval : (e i).val = m - 1 - i.val := by
        simp only [e, dihedralEquiv_apply, dihedralFun, if_true, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hiff : i.val < k.val ↔ m - k.val ≤ (e i).val := by rw [heval]; omega
      simp [e, dihedralEquiv_apply, hiff]
    rw [hbij] at heq
    have hcomp : (∑ j : Fin m, if m - k.val ≤ j.val then a j else 0) + S mk = ∑ j : Fin m, a j := by
      dsimp only [S, mk]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : m - k.val ≤ j.val
      · simp [h, show ¬ j.val < m - k.val by omega]
      · simp [h, show j.val < m - k.val by omega]
    rw [hsum0] at hcomp
    have hS : S mk = x := by linear_combination hcomp - heq
    exact hx mk hS

private lemma isGoodTuple_dihedral_scale {m : ℕ} (hm : 0 < m) {a : Fin m → ZMod 5}
    (ha : IsGoodTuple a) (hsum0 : ∑ i : Fin m, a i = 0)
    (rev : Bool) (shift : Fin m) (c : Units (ZMod 5)) :
    IsGoodTuple (fun i => (c : ZMod 5) * a (dihedralFun m hm rev shift i)) := by
  apply isGoodTuple_scale _ c
  cases rev
  · exact isGoodTuple_shift hm ha hsum0 shift
  · have hrev := isGoodTuple_rev hm ha hsum0
    have hsum_rev : (∑ i : Fin m, a (dihedralFun m hm true ⟨0, hm⟩ i)) = 0 := by
      let e := dihedralEquiv m hm true ⟨0, hm⟩
      have := Fintype.sum_equiv e (fun i => a (e i)) a (fun _ => rfl)
      simpa [e, dihedralEquiv_apply] using this.trans hsum0
    have hsh := isGoodTuple_shift hm hrev hsum_rev ⟨(m - shift.val) % m, Nat.mod_lt _ hm⟩
    have hcomp : ∀ i : Fin m,
        dihedralFun m hm true ⟨0, hm⟩ (dihedralFun m hm false ⟨(m - shift.val) % m, Nat.mod_lt _ hm⟩ i) =
        dihedralFun m hm true shift i := by
      intro i
      rw [dihedralFun_comp]
      ext
      simp only [dihedralFun, if_true, Bool.true_xor, Bool.not_false]
      have hs := shift.isLt
      have hi := i.isLt
      by_cases hs0 : shift.val = 0
      · simp [hs0]
      · have hms : (m - shift.val) % m = m - shift.val := Nat.mod_eq_of_lt (by omega)
        simp only [hms]
        have h1 : 0 + (m - (m - shift.val)) = shift.val := by omega
        rw [h1, Nat.mod_eq_of_lt hs]
    simpa only [hcomp] using hsh

private lemma isGoodTuple_of_isGoodTupleList (m : ℕ) (a : List ℕ)
    (h : isGoodTupleList m a = true) :
    (a.length = m ∧ ∀ x ∈ a, 0 < x ∧ x < 5) ∧
    (∑ i : Fin m, ((a.getD i.val 0 : ℕ) : ZMod 5)) = 0 ∧
    IsGoodTuple (fun i : Fin m => ((a.getD i.val 0 : ℕ) : ZMod 5)) := by
  unfold isGoodTupleList at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hbounds⟩, hsum5⟩, ⟨x, hx_mem, hx_all⟩⟩ := h
  have hsum_fold : ∀ (L : List ℕ) (init : ℕ), L.foldl (· + ·) init = init + L.sum := by
    intro L; induction L with
    | nil => intro init; simp
    | cons y ys ih => intro init; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  have hnz : ∀ i : Fin m, ((a.getD i.val 0 : ℕ) : ZMod 5) ≠ 0 := by
    intro i h0
    have hmem : a.getD i.val 0 ∈ a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem (by omega)
    obtain ⟨hpos, hlt5⟩ := hbounds _ hmem
    have hmod := (zmod5_natCast_eq_zero_iff _).mp h0
    omega
  have hsum_eq : (∑ i : Fin m, a.getD i.val 0) = a.sum := by
    rw [← sum_finRange_eq_sum_univ]
    have hmap : (List.finRange m).map (fun i : Fin m => a.getD i.val 0) = a := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hj1 hj2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
    rw [hmap]
  have hsum0 : (∑ i : Fin m, ((a.getD i.val 0 : ℕ) : ZMod 5)) = 0 := by
    rw [← Nat.cast_sum, hsum_eq, zmod5_natCast_eq_zero_iff]
    rw [hsum_fold, zero_add] at hsum5
    exact hsum5
  refine ⟨⟨hlen, hbounds⟩, hsum0, hnz, (x : ZMod 5), fun k heq => ?_⟩
  have hk := hx_all k.val (List.mem_range.mpr k.isLt)
  rw [bne_iff_ne] at hk
  have hpart : ((List.range k.val).foldl (fun acc i => acc + a.getD i 0) 0) =
      ∑ i : Fin m, if i.val < k.val then a.getD i.val 0 else 0 := by
    have hfold : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun acc i => acc + a.getD i 0) init = init + (L.map (fun i => a.getD i 0)).sum := by
      intro L; induction L with
      | nil => intro init; simp
      | cons y ys ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
    rw [hfold, zero_add]
    have hrange_k : List.range k.val = ((List.finRange m).filter (fun i : Fin m => decide (i.val < k.val))).map Fin.val := by
      have h1 : ((List.finRange m).filter (fun i : Fin m => decide (i.val < k.val))).map Fin.val =
          ((List.finRange m).map Fin.val).filter (fun n => decide (n < k.val)) := by
        rw [List.filter_map]; rfl
      rw [h1, ← list_range_eq_map_finRange]
      have hsplit : List.range m = List.range k.val ++ (List.range (m - k.val)).map (· + k.val) := by
        have := @List.range_add k.val (m - k.val)
        rw [Nat.add_sub_of_le (Nat.le_of_lt k.isLt)] at this
        simpa [add_comm] using this
      rw [hsplit, List.filter_append]
      have hf1 : (List.range k.val).filter (fun n => decide (n < k.val)) = List.range k.val :=
        List.filter_eq_self.mpr fun n hn => decide_eq_true (List.mem_range.mp hn)
      have hf2 : ((List.range (m - k.val)).map (· + k.val)).filter (fun n => decide (n < k.val)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro n hn
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
        simp
      rw [hf1, hf2, List.append_nil]
    rw [hrange_k, List.map_map]
    have hnodup : ((List.finRange m).filter (fun i : Fin m => decide (i.val < k.val))).Nodup :=
      (List.nodup_finRange m).filter _
    have hto : ((List.finRange m).filter (fun i : Fin m => decide (i.val < k.val))).toFinset =
        Finset.univ.filter (fun i : Fin m => i.val < k.val) := by ext i; simp
    rw [← Finset.sum_filter, ← hto]
    exact (List.sum_toFinset _ hnodup).symm
  rw [hpart] at hk
  have hcast : ((∑ i : Fin m, if i.val < k.val then a.getD i.val 0 else 0 : ℕ) : ZMod 5) = (x : ZMod 5) := by
    have : (∑ i : Fin m, if i.val < k.val then ((a.getD i.val 0 : ℕ) : ZMod 5) else 0) =
        ((∑ i : Fin m, if i.val < k.val then a.getD i.val 0 else 0 : ℕ) : ZMod 5) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    exact this.symm.trans heq
  have hx5 : x < 5 := List.mem_range.mp hx_mem
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx5] at hval
  exact hk hval

-- Main theorem of Section 2: any boundary-flowable graph on m ∈ {5, 6, 7} spokes has a good boundary flow

private lemma exists_good_boundaryFlow_of_cert
    (m : ℕ) (hm : 0 < m) (cert : List (List ℕ × ℤ)) (D : ℤ) (hD : 0 < D) (reps : List (List ℕ))
    (hgood : cert.all (fun p => isGoodTupleList m p.1) = true)
    (hreps_ok : reps.all (fun L => 4 * fastCertLHS m cert L == D * fastProdZ m L) = true)
    (hcover : ∀ L ∈ allCanonParts m, coveredByReps m reps L = true)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (sh : Fin m → V)
    (hex : ∃ (a : Fin m → Units (ZMod 5)) (g : E → ZMod 5),
      IsBoundaryFlow t h sh (fun i => (a i : ZMod 5)) g) :
    ∃ (a : Fin m → ZMod 5) (g : E → ZMod 5),
      IsGoodTuple a ∧ IsBoundaryFlow t h sh a g := by
  classical
  have hgood_nz : ∀ p ∈ cert, p.1.length = m ∧ ∀ x ∈ p.1, 0 < x ∧ x < 5 := fun p hp =>
    (isGoodTuple_of_isGoodTupleList m p.1 (List.all_eq_true.mp hgood p hp)).1
  have hid := certLHS_eq_certRHS_flowCount m hm cert D reps hgood_nz hreps_ok hcover
    (Fintype.card E) t h sh rfl
  obtain ⟨a₀, g₀, hg₀⟩ := hex
  have hpos_a0 : 0 < flowCount t h sh (fun i => (a₀ i : ZMod 5)) := by
    unfold flowCount
    have hcard : 0 < Nat.card {g : E → ZMod 5 // IsBoundaryFlow t h sh (fun i => (a₀ i : ZMod 5)) g} :=
      Nat.card_pos_iff.mpr ⟨⟨⟨g₀, hg₀⟩⟩, inferInstance⟩
    exact_mod_cast hcard
  have hnonneg : ∀ a : Fin m → ZMod 5, 0 ≤ flowCount t h sh a := fun a => by
    unfold flowCount; exact Nat.cast_nonneg _
  have hRHS_pos : 0 < certRHS m D (flowCount t h sh) := by
    unfold certRHS
    apply mul_pos hD
    exact Finset.sum_pos' (fun a _ => hnonneg _) ⟨a₀, Finset.mem_univ _, hpos_a0⟩
  by_contra hnone
  push Not at hnone
  have hLHS0 : certLHS m hm cert (flowCount t h sh) = 0 := by
    unfold certLHS
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, hsum0, hgt⟩ := isGoodTuple_of_isGoodTupleList m p.1 (List.all_eq_true.mp hgood p hp)
    have hsum_zero : (∑ rev : Bool, ∑ shift : Fin m, ∑ c : Units (ZMod 5),
        flowCount t h sh (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5))) = 0 := by
      refine Finset.sum_eq_zero fun rev _ => Finset.sum_eq_zero fun shift _ =>
        Finset.sum_eq_zero fun c _ => ?_
      have hgt' := isGoodTuple_dihedral_scale hm hgt hsum0 rev shift c
      unfold flowCount
      have hemp : IsEmpty {g : E → ZMod 5 //
          IsBoundaryFlow t h sh (fun i => (c : ZMod 5) * ((p.1.getD (dihedralFun m hm rev shift i).val 0 : ℕ) : ZMod 5)) g} :=
        ⟨fun ⟨g, hg⟩ => hnone _ g hgt' hg⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
      rfl
    rw [hsum_zero, mul_zero]
  linarith

private lemma exists_good_boundaryFlow
    {m : ℕ} (hm : m = 5 ∨ m = 6 ∨ m = 7)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (t h : E → V) (sh : Fin m → V)
    (hex : ∃ (a : Fin m → Units (ZMod 5)) (g : E → ZMod 5),
      IsBoundaryFlow t h sh (fun i => (a i : ZMod 5)) g) :
    ∃ (a : Fin m → ZMod 5) (g : E → ZMod 5),
      IsGoodTuple a ∧ IsBoundaryFlow t h sh a g := by
  rcases hm with rfl | rfl | rfl
  · exact exists_good_boundaryFlow_of_cert 5 (by omega) cert5 10 (by omega) reps5
      cert5_good cert5_reps_ok (fun L hL => List.all_eq_true.mp reps5_cover L hL) t h sh hex
  · exact exists_good_boundaryFlow_of_cert 6 (by omega) cert6 12 (by omega) reps6
      cert6_good cert6_reps_ok (fun L hL => List.all_eq_true.mp reps6_cover L hL) t h sh hex
  · exact exists_good_boundaryFlow_of_cert 7 (by omega) cert7 4 (by omega) reps7
      cert7_good cert7_reps_ok reps7_cover t h sh hex


-- Section 3: 2-vertex-connectivity, 3-edge-connectivity cut bound, and Fleischner-Mader splitting

private def cutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (X : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))

private lemma reflTransGen_adjWithout_symm {V E : Type} (tail head : E → V) (e₀ : E)
    {a b : V} (h : Relation.ReflTransGen (AdjWithout tail head e₀) a b) :
    Relation.ReflTransGen (AdjWithout tail head e₀) b a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head u w huw _ ih =>
      rcases huw with ⟨e', hne', hdir⟩
      exact ih.tail ⟨e', hne', hdir.symm⟩

private lemma bridgeless_delete_loops {V E : Type} (tail head : E → V)
    (hbr : Bridgeless tail head) (P : E → Prop) (hP : ∀ e, ¬ P e → tail e = head e) :
    Bridgeless (fun e : {e : E // P e} => tail e.1) (fun e : {e : E // P e} => head e.1) := by
  intro ⟨e, he⟩
  refine reflTransGen_map_drop (R := AdjWithout tail head e)
    (S := AdjWithout (fun x : {x : E // P x} => tail x.1) (fun x : {x : E // P x} => head x.1) ⟨e, he⟩)
    id ?_ (hbr e)
  intro x y ⟨e', hne', hdir⟩
  by_cases hp : P e'
  · right
    exact ⟨⟨e', hp⟩, fun h => hne' (congrArg Subtype.val h), hdir⟩
  · left
    have hloop := hP e' hp
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hloop
    · exact hloop.symm

-- 2-vertex-connectivity: gluing across a separation `A ∪ B = univ`, `|A ∩ B| ≤ 1`

private lemma glue_vertex_separation {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (hbr : Bridgeless tail head)
    (A B : Finset V) (_hAB : A ∪ B = Finset.univ) (hinter : (A ∩ B).card ≤ 1)
    (hsplit : ∀ e : E, (tail e ∈ A ∧ head e ∈ A) ∨ (tail e ∈ B ∧ head e ∈ B)) :
    let VA := {v : V // v ∈ A}
    let VB := {v : V // v ∈ B}
    let EA := {e : E // tail e ∈ A ∧ head e ∈ A}
    let EB := {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)}
    have hEB_inB : ∀ e : EB, tail e.1 ∈ B ∧ head e.1 ∈ B := fun e => (hsplit e.1).resolve_left e.2
    let tA : EA → VA := fun e => ⟨tail e.1, e.2.1⟩
    let hA : EA → VA := fun e => ⟨head e.1, e.2.2⟩
    let tB : EB → VB := fun e => ⟨tail e.1, (hEB_inB e).1⟩
    let hB : EB → VB := fun e => ⟨head e.1, (hEB_inB e).2⟩
    Bridgeless tA hA ∧ Bridgeless tB hB ∧
    ((∃ gA, IsNZMod5Flow tA hA gA) → (∃ gB, IsNZMod5Flow tB hB gB) →
      ∃ g, IsNZMod5Flow tail head g) := by
  classical
  dsimp only
  let VA := {v : V // v ∈ A}
  let VB := {v : V // v ∈ B}
  let EA := {e : E // tail e ∈ A ∧ head e ∈ A}
  let EB := {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)}
  have hEB_inB : ∀ e : EB, tail e.1 ∈ B ∧ head e.1 ∈ B := fun e => (hsplit e.1).resolve_left e.2
  have hEA_notB : ∀ e : EA, ¬ (tail e.1 ∈ B ∧ head e.1 ∈ B) := by
    intro e ⟨htB, hhB⟩
    have htI : tail e.1 ∈ A ∩ B := Finset.mem_inter.mpr ⟨e.2.1, htB⟩
    have hhI : head e.1 ∈ A ∩ B := Finset.mem_inter.mpr ⟨e.2.2, hhB⟩
    have hsub : ({tail e.1, head e.1} : Finset V) ⊆ A ∩ B := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({tail e.1, head e.1} : Finset V).card = 2 := Finset.card_pair (hloop e.1)
    have hle := Finset.card_le_card hsub
    omega
  let tA : EA → VA := fun e => ⟨tail e.1, e.2.1⟩
  let hA : EA → VA := fun e => ⟨head e.1, e.2.2⟩
  let tB : EB → VB := fun e => ⟨tail e.1, (hEB_inB e).1⟩
  let hB : EB → VB := fun e => ⟨head e.1, (hEB_inB e).2⟩
  have hbrA : Bridgeless tA hA := by
    intro ⟨e, heA⟩
    by_cases hI : (A ∩ B).Nonempty
    · obtain ⟨vstar, hvstar⟩ := hI
      have hvstar_uniq : ∀ x ∈ A ∩ B, x = vstar := by
        intro x hx
        by_contra hne
        have hsub : ({x, vstar} : Finset V) ⊆ A ∩ B := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : ({x, vstar} : Finset V).card = 2 := Finset.card_pair hne
        have := Finset.card_le_card hsub; omega
      let φ : V → VA := fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨vstar, (Finset.mem_inter.mp hvstar).1⟩
      have hmap := reflTransGen_map_drop (R := AdjWithout tail head e) (S := AdjWithout tA hA ⟨e, heA⟩) φ ?_ (hbr e)
      · simpa only [φ, dif_pos heA.1, dif_pos heA.2] using hmap
      · intro x y ⟨e', hne', hdir⟩
        by_cases he'A : tail e' ∈ A ∧ head e' ∈ A
        · right
          refine ⟨⟨e', he'A⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; simp [φ, tA, hA, he'A.1, he'A.2]
          · right; simp [φ, tA, hA, he'A.1, he'A.2]
        · left
          have he'B : tail e' ∈ B ∧ head e' ∈ B := (hsplit e').resolve_left he'A
          have hφ_of_B : ∀ z : V, z ∈ B → φ z = ⟨vstar, (Finset.mem_inter.mp hvstar).1⟩ := by
            intro z hzB
            dsimp only [φ]
            by_cases hzA : z ∈ A
            · rw [dif_pos hzA]
              exact Subtype.ext (hvstar_uniq z (Finset.mem_inter.mpr ⟨hzA, hzB⟩))
            · rw [dif_neg hzA]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφ_of_B _ he'B.1, hφ_of_B _ he'B.2]
          · rw [hφ_of_B _ he'B.2, hφ_of_B _ he'B.1]
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      let φ : V → VA := fun x => if hx : x ∈ A then ⟨x, hx⟩ else ⟨tail e, heA.1⟩
      have hreachA : ∀ u w, Relation.ReflTransGen (AdjWithout tail head e) u w → u ∈ A →
          w ∈ A ∧ Relation.ReflTransGen (AdjWithout tA hA ⟨e, heA⟩) (φ u) (φ w) := by
        intro u w hr huA
        induction hr with
        | refl => exact ⟨huA, Relation.ReflTransGen.refl⟩
        | @tail b c _ hstep ih =>
            obtain ⟨hbA, hpath⟩ := ih
            obtain ⟨e', hne', hdir⟩ := hstep
            have he'A : tail e' ∈ A ∧ head e' ∈ A := by
              rcases hsplit e' with h | h
              · exact h
              · exfalso
                have hbB : b ∈ B := by rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact h.1; exact h.2
                have : b ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbA, hbB⟩
                rw [hI] at this; exact Finset.notMem_empty b this
            have hcA : c ∈ A := by rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact he'A.2; exact he'A.1
            refine ⟨hcA, hpath.tail ⟨⟨e', he'A⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩⟩
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; simp [φ, tA, hA, he'A.1, he'A.2]
            · right; simp [φ, tA, hA, he'A.1, he'A.2]
      have hres := (hreachA _ _ (hbr e) heA.1).2
      simpa only [φ, dif_pos heA.1, dif_pos heA.2] using hres
  have hbrB : Bridgeless tB hB := by
    intro ⟨e, henotA⟩
    have heB : tail e ∈ B ∧ head e ∈ B := hEB_inB ⟨e, henotA⟩
    by_cases hI : (A ∩ B).Nonempty
    · obtain ⟨vstar, hvstar⟩ := hI
      have hvstar_uniq : ∀ x ∈ A ∩ B, x = vstar := by
        intro x hx
        by_contra hne
        have hsub : ({x, vstar} : Finset V) ⊆ A ∩ B := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        have h2 : ({x, vstar} : Finset V).card = 2 := Finset.card_pair hne
        have := Finset.card_le_card hsub; omega
      let φ : V → VB := fun x => if hx : x ∈ B then ⟨x, hx⟩ else ⟨vstar, (Finset.mem_inter.mp hvstar).2⟩
      have hmap := reflTransGen_map_drop (R := AdjWithout tail head e) (S := AdjWithout tB hB ⟨e, henotA⟩) φ ?_ (hbr e)
      · simpa only [φ, dif_pos heB.1, dif_pos heB.2] using hmap
      · intro x y ⟨e', hne', hdir⟩
        by_cases he'A : tail e' ∈ A ∧ head e' ∈ A
        · left
          have hφ_of_A : ∀ z : V, z ∈ A → φ z = ⟨vstar, (Finset.mem_inter.mp hvstar).2⟩ := by
            intro z hzA
            dsimp only [φ]
            by_cases hzB : z ∈ B
            · rw [dif_pos hzB]
              exact Subtype.ext (hvstar_uniq z (Finset.mem_inter.mpr ⟨hzA, hzB⟩))
            · rw [dif_neg hzB]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hφ_of_A _ he'A.1, hφ_of_A _ he'A.2]
          · rw [hφ_of_A _ he'A.2, hφ_of_A _ he'A.1]
        · right
          have he'B : tail e' ∈ B ∧ head e' ∈ B := hEB_inB ⟨e', he'A⟩
          refine ⟨⟨e', he'A⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; simp [φ, tB, hB, he'B.1, he'B.2]
          · right; simp [φ, tB, hB, he'B.1, he'B.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hI
      let φ : V → VB := fun x => if hx : x ∈ B then ⟨x, hx⟩ else ⟨tail e, heB.1⟩
      have hreachB : ∀ u w, Relation.ReflTransGen (AdjWithout tail head e) u w → u ∈ B →
          w ∈ B ∧ Relation.ReflTransGen (AdjWithout tB hB ⟨e, henotA⟩) (φ u) (φ w) := by
        intro u w hr huB
        induction hr with
        | refl => exact ⟨huB, Relation.ReflTransGen.refl⟩
        | @tail b c _ hstep ih =>
            obtain ⟨hbB, hpath⟩ := ih
            obtain ⟨e', hne', hdir⟩ := hstep
            have he'notA : ¬ (tail e' ∈ A ∧ head e' ∈ A) := by
              intro hA'
              have hbA : b ∈ A := by rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact hA'.1; exact hA'.2
              have : b ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbA, hbB⟩
              rw [hI] at this; exact Finset.notMem_empty b this
            have he'B : tail e' ∈ B ∧ head e' ∈ B := hEB_inB ⟨e', he'notA⟩
            have hcB : c ∈ B := by rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩; exact he'B.2; exact he'B.1
            refine ⟨hcB, hpath.tail ⟨⟨e', he'notA⟩, fun h => hne' (congrArg Subtype.val h), ?_⟩⟩
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · left; simp [φ, tB, hB, he'B.1, he'B.2]
            · right; simp [φ, tB, hB, he'B.1, he'B.2]
      have hres := (hreachB _ _ (hbr e) heB.1).2
      simpa only [φ, dif_pos heB.1, dif_pos heB.2] using hres
  refine ⟨hbrA, hbrB, ?_⟩
  rintro ⟨gA, hgA⟩ ⟨gB, hgB⟩
  let g : E → ZMod 5 := fun e => if h : tail e ∈ A ∧ head e ∈ A then gA ⟨e, h⟩ else gB ⟨e, h⟩
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs with h
    · exact hgA.1 ⟨e, h⟩
    · exact hgB.1 ⟨e, h⟩
  · intro v
    unfold netFlow
    let fE : E → ZMod 5 := fun e => (if head e = v then g e else 0) - (if tail e = v then g e else 0)
    have hpart : (∑ e : E, fE e) =
        (∑ e ∈ Finset.univ.filter (fun e : E => tail e ∈ A ∧ head e ∈ A), fE e) +
        (∑ e ∈ Finset.univ.filter (fun e : E => ¬ (tail e ∈ A ∧ head e ∈ A)), fE e) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ fE).symm
    rw [hpart]
    have hsumA : (∑ e ∈ Finset.univ.filter (fun e : E => tail e ∈ A ∧ head e ∈ A), fE e) = 0 := by
      by_cases hvA : v ∈ A
      · rw [← Finset.sum_coe_sort]
        let eEq : EA ≃ (Finset.univ.filter (fun e : E => tail e ∈ A ∧ head e ∈ A) : Finset E) :=
          { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_equiv eEq (fun e : EA => fE e.1) (fun e => fE e.1) (fun _ => rfl)]
        have hcons := hgA.2 ⟨v, hvA⟩
        rw [← hcons]
        unfold netFlow
        refine Finset.sum_congr rfl fun e _ => ?_
        cases e with | mk e he =>
        dsimp only [fE, g, tA, hA]
        rw [dif_pos he]
        simp only [Subtype.mk.injEq]
      · refine Finset.sum_eq_zero fun e he => ?_
        have hmem := (Finset.mem_filter.mp he).2
        have h1 : head e ≠ v := fun heq => hvA (heq ▸ hmem.2)
        have h2 : tail e ≠ v := fun heq => hvA (heq ▸ hmem.1)
        simp [fE, h1, h2]
    have hsumB : (∑ e ∈ Finset.univ.filter (fun e : E => ¬ (tail e ∈ A ∧ head e ∈ A)), fE e) = 0 := by
      by_cases hvB : v ∈ B
      · rw [← Finset.sum_coe_sort]
        let eEq : EB ≃ (Finset.univ.filter (fun e : E => ¬ (tail e ∈ A ∧ head e ∈ A)) : Finset E) :=
          { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_equiv eEq (fun e : EB => fE e.1) (fun e => fE e.1) (fun _ => rfl)]
        have hcons := hgB.2 ⟨v, hvB⟩
        rw [← hcons]
        unfold netFlow
        refine Finset.sum_congr rfl fun e _ => ?_
        cases e with | mk e he =>
        dsimp only [fE, g, tB, hB]
        rw [dif_neg he]
        simp only [Subtype.mk.injEq]
      · refine Finset.sum_eq_zero fun e he => ?_
        have hmem := hEB_inB ⟨e, (Finset.mem_filter.mp he).2⟩
        have h1 : head e ≠ v := fun heq => hvB (heq ▸ hmem.2)
        have h2 : tail e ≠ v := fun heq => hvB (heq ▸ hmem.1)
        simp [fE, h1, h2]
    rw [hsumA, hsumB, add_zero]

-- 3-edge-connectivity: every proper nonempty vertex cut has at least 3 edges

private lemma cutEdges_card_ge_three {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (hcut : ∀ e₀ : E, Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1)
      (fun e : {e : E // e ≠ e₀} => head e.1))
    (hconn : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → (cutEdges tail head X).Nonempty)
    (X : Finset V) (hX : X.Nonempty) (hXc : (Finset.univ \ X).Nonempty) :
    3 ≤ (cutEdges tail head X).card := by
  classical
  have hge1 : 1 ≤ (cutEdges tail head X).card := Finset.card_pos.mpr (hconn X hX hXc)
  have hne1 : (cutEdges tail head X).card ≠ 1 := by
    intro h1
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp h1
    have hmem : e₀ ∈ cutEdges tail head X := he₀ ▸ Finset.mem_singleton_self e₀
    have hcross := (Finset.mem_filter.mp hmem).2
    have hstay : ∀ u w, Relation.ReflTransGen (AdjWithout tail head e₀) u w → (u ∈ X ↔ w ∈ X) := by
      intro u w hr
      induction hr with
      | refl => exact Iff.rfl
      | @tail b c _ hstep ih =>
          obtain ⟨e', hne', hdir⟩ := hstep
          have hnotC : e' ∉ cutEdges tail head X := by
            rw [he₀, Finset.mem_singleton]; exact hne'
          have hsame : tail e' ∈ X ↔ head e' ∈ X := by
            by_contra hiff
            have hcross' : (tail e' ∈ X ∧ head e' ∉ X) ∨ (tail e' ∉ X ∧ head e' ∈ X) := by
              by_cases ht : tail e' ∈ X <;> by_cases hh : head e' ∈ X <;> simp_all
            exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross'⟩)
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih.trans hsame
          · exact ih.trans hsame.symm
    have hiff := hstay _ _ (hbr e₀)
    rcases hcross with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact hh (hiff.mp ht)
    · exact ht (hiff.mpr hh)
  have hne2 : (cutEdges tail head X).card ≠ 2 := by
    intro h2
    obtain ⟨e₀, e₁, hne01, hpair⟩ := Finset.card_eq_two.mp h2
    have hmem1 : e₁ ∈ cutEdges tail head X := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₁)
    have hcross1 := (Finset.mem_filter.mp hmem1).2
    have hbr' := hcut e₀ ⟨e₁, hne01.symm⟩
    have hstay : ∀ u w,
        Relation.ReflTransGen
          (AdjWithout (fun e : {e : E // e ≠ e₀} => tail e.1)
            (fun e : {e : E // e ≠ e₀} => head e.1) ⟨e₁, hne01.symm⟩) u w →
        (u ∈ X ↔ w ∈ X) := by
      intro u w hr
      induction hr with
      | refl => exact Iff.rfl
      | @tail b c _ hstep ih =>
          obtain ⟨⟨e', he'0⟩, hne'1, hdir⟩ := hstep
          have he'1 : e' ≠ e₁ := fun h => hne'1 (Subtype.ext h)
          have hnotC : e' ∉ cutEdges tail head X := by
            rw [hpair]; simp [he'0, he'1]
          have hsame : tail e' ∈ X ↔ head e' ∈ X := by
            by_contra hiff
            have hcross' : (tail e' ∈ X ∧ head e' ∉ X) ∨ (tail e' ∉ X ∧ head e' ∈ X) := by
              by_cases ht : tail e' ∈ X <;> by_cases hh : head e' ∈ X <;> simp_all
            exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross'⟩)
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih.trans hsame
          · exact ih.trans hsame.symm
    have hiff := hstay _ _ hbr'
    rcases hcross1 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact hh (hiff.mp ht)
    · exact ht (hiff.mpr hh)
  omega

-- Exact cut submodularity identity

private lemma cutEdges_submod {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (B C : Finset V) :
    (cutEdges tail head B).card + (cutEdges tail head C).card =
    (cutEdges tail head (B \ C)).card + (cutEdges tail head (C \ B)).card +
    2 * (Finset.univ.filter (fun e : E =>
      (tail e ∈ B ∩ C ∧ head e ∉ B ∪ C) ∨ (head e ∈ B ∩ C ∧ tail e ∉ B ∪ C))).card := by
  unfold cutEdges
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases htB : tail e ∈ B <;> by_cases htC : tail e ∈ C <;>
    by_cases hhB : head e ∈ B <;> by_cases hhC : head e ∈ C <;>
    simp [htB, htC, hhB, hhC]

-- Fleischner-Mader vertex splitting at a vertex `v` of degree ≥ 4

private lemma fleischner_split_lift_flow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (v u₁ u₂ : V) (e₁ e₂ : E) (hne12 : e₁ ≠ e₂)
    (he₁ : (tail e₁ = u₁ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₁))
    (he₂ : (tail e₂ = v ∧ head e₂ = u₂) ∨ (tail e₂ = u₂ ∧ head e₂ = v)) :
    let E' := {e : E // e ≠ e₂}
    let t' : E' → V := fun e => if e.1 = e₁ then u₁ else tail e.1
    let h' : E' → V := fun e => if e.1 = e₁ then u₂ else head e.1
    (∃ g' : E' → ZMod 5, IsNZMod5Flow t' h' g') →
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  dsimp only
  rintro ⟨g', hg'⟩
  let e1' : {e : E // e ≠ e₂} := ⟨e₁, hne12⟩
  let c : ZMod 5 := g' e1'
  have hc_ne : c ≠ 0 := hg'.1 e1'
  let s1 : ZMod 5 := if tail e₁ = u₁ ∧ head e₁ = v then 1 else -1
  let s2 : ZMod 5 := if tail e₂ = v ∧ head e₂ = u₂ then 1 else -1
  have hs1_ne : s1 ≠ 0 := by dsimp only [s1]; split_ifs <;> decide
  have hs2_ne : s2 ≠ 0 := by dsimp only [s2]; split_ifs <;> decide
  let g : E → ZMod 5 := fun e =>
    if h1 : e = e₁ then s1 * c
    else if h2 : e = e₂ then s2 * c
    else g' ⟨e, h2⟩
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs with h1 h2
    · exact mul_ne_zero hs1_ne hc_ne
    · exact mul_ne_zero hs2_ne hc_ne
    · exact hg'.1 ⟨e, h2⟩
  · intro x
    have hcons' := hg'.2 x
    rw [← hcons']
    unfold netFlow
    let fG : E → ZMod 5 := fun e => (if head e = x then g e else 0) - (if tail e = x then g e else 0)
    let fS : {e : E // e ≠ e₂} → ZMod 5 := fun e =>
      (if (if e.1 = e₁ then u₂ else head e.1) = x then g' e else 0) -
      (if (if e.1 = e₁ then u₁ else tail e.1) = x then g' e else 0)
    change ∑ e : E, fG e = ∑ e : {e : E // e ≠ e₂}, fS e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₂)]
    have he1_mem : e₁ ∈ Finset.univ.erase e₂ := Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ he1_mem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e1')]
    have hrest : (∑ e ∈ (Finset.univ.erase e₂).erase e₁, fG e) =
        ∑ e ∈ Finset.univ.erase e1', fS e := by
      rw [← Finset.sum_coe_sort ((Finset.univ.erase e₂).erase e₁),
        ← Finset.sum_coe_sort (Finset.univ.erase e1')]
      let eSub : (((Finset.univ.erase e₂).erase e₁ : Finset E) : Type) ≃
          ((Finset.univ.erase e1' : Finset {e : E // e ≠ e₂}) : Type) :=
        { toFun := fun y =>
            have hy1 : y.1 ≠ e₁ := (Finset.mem_erase.mp y.2).1
            have hy2 : y.1 ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1
            ⟨⟨y.1, hy2⟩, Finset.mem_erase.mpr ⟨fun h => hy1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          invFun := fun y =>
            have hy1 : y.1.1 ≠ e₁ := fun h => (Finset.mem_erase.mp y.2).1 (Subtype.ext h)
            ⟨y.1.1, Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨y.1.2, Finset.mem_univ _⟩⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eSub (fun y => fG y.1) (fun y => fS y.1) fun y => ?_
      have hy1 : y.1 ≠ e₁ := (Finset.mem_erase.mp y.2).1
      have hy2 : y.1 ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1
      simp only [eSub, Equiv.coe_fn_mk, fG, fS, g, hy1, hy2, ↓reduceDIte, ↓reduceIte]
    rw [hrest]
    have hf1 : fG e₁ = (if v = x then c else 0) - (if u₁ = x then c else 0) := by
      dsimp only [fG, g]
      rw [dif_pos rfl]
      rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
      · have hs1_eq : s1 = 1 := if_pos ⟨ht1, hh1⟩
        rw [hs1_eq, one_mul, ht1, hh1]
      · by_cases hboth : tail e₁ = u₁ ∧ head e₁ = v
        · have hs1_eq : s1 = 1 := if_pos hboth
          rw [hs1_eq, one_mul, hboth.1, hboth.2]
        · have hs1_eq : s1 = -1 := if_neg hboth
          rw [hs1_eq, ht1, hh1]
          by_cases hv : v = x <;> by_cases hu : u₁ = x <;> simp [hv, hu]
    have hf2 : fG e₂ = (if u₂ = x then c else 0) - (if v = x then c else 0) := by
      dsimp only [fG, g]
      rw [dif_neg hne12.symm, dif_pos rfl]
      rcases he₂ with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
      · have hs2_eq : s2 = 1 := if_pos ⟨ht2, hh2⟩
        rw [hs2_eq, one_mul, ht2, hh2]
      · by_cases hboth : tail e₂ = v ∧ head e₂ = u₂
        · have hs2_eq : s2 = 1 := if_pos hboth
          rw [hs2_eq, one_mul, hboth.1, hboth.2]
        · have hs2_eq : s2 = -1 := if_neg hboth
          rw [hs2_eq, ht2, hh2]
          by_cases hv : v = x <;> by_cases hu : u₂ = x <;> simp [hv, hu]
    have hfS : fS e1' = (if u₂ = x then c else 0) - (if u₁ = x then c else 0) := by
      simp [fS, e1', c]
    rw [hf1, hf2, hfS]
    ring

private lemma bridge_of_split_gives_3cut {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e)
    (h3ec : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → 3 ≤ (cutEdges tail head X).card)
    (h2vc : ∀ A B : Finset V, A ∪ B = Finset.univ → (A ∩ B).card ≤ 1 →
      (A \ B).Nonempty → (B \ A).Nonempty →
      ∃ e : E, ¬ ((tail e ∈ A ∧ head e ∈ A) ∨ (tail e ∈ B ∧ head e ∈ B)))
    (v u₁ u₂ : V) (e₁ e₂ : E) (hne12 : e₁ ≠ e₂)
    (he₁ : (tail e₁ = u₁ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₁))
    (he₂ : (tail e₂ = v ∧ head e₂ = u₂) ∨ (tail e₂ = u₂ ∧ head e₂ = v))
    (hdeg4 : 4 ≤ (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card)
    (hnb : ¬ Bridgeless (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₁ else tail e.1)
      (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₂ else head e.1)) :
    ∃ (B : Finset V) (b : E),
      v ∉ B ∧ u₁ ∈ B ∧ u₂ ∈ B ∧
      tail b ≠ v ∧ head b ≠ v ∧
      cutEdges tail head B ⊆ ({b, e₁, e₂} : Finset E) := by
  classical
  let E' := {e : E // e ≠ e₂}
  let t' : E' → V := fun e => if e.1 = e₁ then u₁ else tail e.1
  let h' : E' → V := fun e => if e.1 = e₁ then u₂ else head e.1
  have hu1_ne : u₁ ≠ v := by
    rcases he₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hloop e₁
    · exact (hloop e₁).symm
  have hu2_ne : u₂ ≠ v := by
    rcases he₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hloop e₂).symm
    · exact hloop e₂
  unfold Bridgeless at hnb
  push Not at hnb
  obtain ⟨b', hb'⟩ := hnb
  let R : Finset V := Finset.univ.filter (fun x => Relation.ReflTransGen (AdjWithout t' h' b') (t' b') x)
  have ht_inR : t' b' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hh_notR : h' b' ∉ R := fun hm => hb' (Finset.mem_filter.mp hm).2
  have hcutR : ∀ e : E', e ≠ b' → (t' e ∈ R ↔ h' e ∈ R) := by
    intro e he
    constructor
    · intro ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ht).2.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
    · intro hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hh).2.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
  let B : Finset V := if v ∈ R then Finset.univ \ R else R
  have hv_notB : v ∉ B := by
    dsimp only [B]; split_ifs with hv <;> simp [hv]
  have hB_iff : ∀ x : V, x ∈ B ↔ if v ∈ R then x ∉ R else x ∈ R := by
    intro x; dsimp only [B]; split_ifs <;> simp
  have hB_ne : B.Nonempty := by
    dsimp only [B]; split_ifs with hv
    · exact ⟨h' b', Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh_notR⟩⟩
    · exact ⟨t' b', ht_inR⟩
  have hBc_ne : (Finset.univ \ B).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notB⟩⟩
  have hcutB_ge3 : 3 ≤ (cutEdges tail head B).card := h3ec B hB_ne hBc_ne
  have hB_same : ∀ e : E', e ≠ b' → (t' e ∈ B ↔ h' e ∈ B) := by
    intro e he
    rw [hB_iff, hB_iff]
    split_ifs <;> simp [hcutR e he]
  have hb'_ne_e1 : b'.1 ≠ e₁ := by
    intro heq
    have hsub : cutEdges tail head B ⊆ ({e₁, e₂} : Finset E) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnot
      push Not at hnot
      have hne_b : (⟨e, hnot.2⟩ : E') ≠ b' := fun h => hnot.1 (by rw [← heq]; exact congrArg Subtype.val h)
      have hsame := hB_same ⟨e, hnot.2⟩ hne_b
      simp only [t', h', if_neg hnot.1] at hsame
      have hcr := (Finset.mem_filter.mp he).2
      rcases hcr with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact hh (hsame.mp ht)
      · exact ht (hsame.mpr hh)
    have hle := Finset.card_le_card hsub
    have h2 : ({e₁, e₂} : Finset E).card ≤ 2 := Finset.card_le_two
    omega
  have hu12_same : u₁ ∈ B ↔ u₂ ∈ B := by
    have hne : (⟨e₁, hne12⟩ : E') ≠ b' := fun h => hb'_ne_e1 (congrArg Subtype.val h).symm
    have hsame := hB_same ⟨e₁, hne12⟩ hne
    simpa [t', h'] using hsame
  have hcut_sub : cutEdges tail head B ⊆ ({b'.1, e₁, e₂} : Finset E) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    have hne_b : (⟨e, hnot.2.2⟩ : E') ≠ b' := fun h => hnot.1 (congrArg Subtype.val h)
    have hsame := hB_same ⟨e, hnot.2.2⟩ hne_b
    simp only [t', h', if_neg hnot.2.1] at hsame
    have hcr := (Finset.mem_filter.mp he).2
    rcases hcr with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact hh (hsame.mp ht)
    · exact ht (hsame.mpr hh)
  have hu1_inB : u₁ ∈ B := by
    by_contra hu1_out
    have hu2_out : u₂ ∉ B := fun h => hu1_out (hu12_same.mpr h)
    have hsub1 : cutEdges tail head B ⊆ ({b'.1} : Finset E) := by
      intro e he
      have hm := hcut_sub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with rfl | rfl | rfl
      · rfl
      · exfalso
        have hcr := (Finset.mem_filter.mp he).2
        rcases he₁ with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rw [ht1, hh1] at hcr <;>
          rcases hcr with ⟨h1, _⟩ | ⟨_, h1⟩ <;> simp [hu1_out, hv_notB] at h1
      · exfalso
        have hcr := (Finset.mem_filter.mp he).2
        rcases he₂ with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩ <;> rw [ht2, hh2] at hcr <;>
          rcases hcr with ⟨h1, _⟩ | ⟨_, h1⟩ <;> simp [hu2_out, hv_notB] at h1
    have hle := Finset.card_le_card hsub1
    simp at hle
    omega
  have hu2_inB : u₂ ∈ B := hu12_same.mp hu1_inB
  have hb_not_v : tail b'.1 ≠ v ∧ head b'.1 ≠ v := by
    by_contra hinc
    have hb_v : tail b'.1 = v ∨ head b'.1 = v := by
      by_cases ht : tail b'.1 = v
      · exact Or.inl ht
      · exact Or.inr (by tauto)
    have hall_v : ∀ e ∈ cutEdges tail head B, tail e = v ∨ head e = v := by
      intro e he
      have hm := hcut_sub he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hb_v
      · rcases he₁ with ⟨_, hh1⟩ | ⟨ht1, _⟩; exact Or.inr hh1; exact Or.inl ht1
      · rcases he₂ with ⟨ht2, _⟩ | ⟨_, hh2⟩; exact Or.inl ht2; exact Or.inr hh2
    have hrest_ne : (Finset.univ \ (insert v B)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hsub_inc : Finset.univ.filter (fun e : E => tail e = v ∨ head e = v) ⊆ cutEdges tail head B := by
        intro e he
        have hi := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hi with ht | hh
        · right
          refine ⟨ht.symm ▸ hv_notB, ?_⟩
          have hm : head e ∈ insert v B := hemp (Finset.mem_univ _)
          exact (Finset.mem_insert.mp hm).resolve_left (fun h => hloop e (ht.trans h.symm))
        · left
          refine ⟨?_, hh.symm ▸ hv_notB⟩
          have hm : tail e ∈ insert v B := hemp (Finset.mem_univ _)
          exact (Finset.mem_insert.mp hm).resolve_left (fun h => hloop e (h.trans hh.symm))
      have hle1 := Finset.card_le_card hsub_inc
      have hle2 : (cutEdges tail head B).card ≤ 3 :=
        (Finset.card_le_card hcut_sub).trans Finset.card_le_three
      omega
    let A1 : Finset V := insert v B
    let A2 : Finset V := Finset.univ \ B
    have hA12_union : A1 ∪ A2 = Finset.univ := by
      ext x
      simp only [A1, A2, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hxB : x ∈ B
      · exact iff_of_true (Or.inl (Or.inr hxB)) trivial
      · exact iff_of_true (Or.inr hxB) trivial
    have hA12_inter : (A1 ∩ A2).card ≤ 1 := by
      have hsub : A1 ∩ A2 ⊆ ({v} : Finset V) := by
        intro x hx
        have hx1 : x ∈ insert v B := (Finset.mem_inter.mp hx).1
        have hx2 : x ∉ B := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
        exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hx1).resolve_right hx2)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hA1_diff : (A1 \ A2).Nonempty := by
      obtain ⟨x, hx⟩ := hB_ne
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩⟩
    have hA2_diff : (A2 \ A1).Nonempty := by
      obtain ⟨x, hx⟩ := hrest_ne
      have hx1 : x ∉ insert v B := (Finset.mem_sdiff.mp hx).2
      have hxB : x ∉ B := fun h => hx1 (Finset.mem_insert_of_mem h)
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxB⟩, hx1⟩⟩
    obtain ⟨e, he_cross⟩ := h2vc A1 A2 hA12_union hA12_inter hA1_diff hA2_diff
    apply he_cross
    by_cases htB : tail e ∈ B <;> by_cases hhB : head e ∈ B
    · left; exact ⟨Finset.mem_insert_of_mem htB, Finset.mem_insert_of_mem hhB⟩
    · have hmemC : e ∈ cutEdges tail head B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨htB, hhB⟩⟩
      rcases hall_v e hmemC with htv | hhv
      · exact absurd (htv ▸ htB) hv_notB
      · left; exact ⟨Finset.mem_insert_of_mem htB, hhv.symm ▸ Finset.mem_insert_self v B⟩
    · have hmemC : e ∈ cutEdges tail head B :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨htB, hhB⟩⟩
      rcases hall_v e hmemC with htv | hhv
      · left; exact ⟨htv.symm ▸ Finset.mem_insert_self v B, Finset.mem_insert_of_mem hhB⟩
      · exact absurd (hhv ▸ hhB) hv_notB
    · right; exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htB⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhB⟩⟩
  exact ⟨B, b'.1, hv_notB, hu1_inB, hu2_inB, hb_not_v.1, hb_not_v.2, hcut_sub⟩

private lemma exists_bridgeless_split_of_deg_ge_four {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e)
    (h3ec : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → 3 ≤ (cutEdges tail head X).card)
    (h2vc : ∀ A B : Finset V, A ∪ B = Finset.univ → (A ∩ B).card ≤ 1 →
      (A \ B).Nonempty → (B \ A).Nonempty →
      ∃ e : E, ¬ ((tail e ∈ A ∧ head e ∈ A) ∨ (tail e ∈ B ∧ head e ∈ B)))
    (v : V) (hdeg4 : 4 ≤ (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card) :
    ∃ (e₁ e₂ : E) (u₁ u₂ : V), e₁ ≠ e₂ ∧
      ((tail e₁ = u₁ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₁)) ∧
      ((tail e₂ = v ∧ head e₂ = u₂) ∨ (tail e₂ = u₂ ∧ head e₂ = v)) ∧
      Bridgeless (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₁ else tail e.1)
        (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₂ else head e.1) := by
  let Inc : Finset E := Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)
  have hInc_ge4 : 4 ≤ Inc.card := hdeg4
  obtain ⟨e₁, he₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < Inc.card)
  have h1 : 3 ≤ (Inc.erase e₁).card := by rw [Finset.card_erase_of_mem he₁_mem]; omega
  obtain ⟨e₂, he₂_mem'⟩ := Finset.card_pos.mp (by omega : 0 < (Inc.erase e₁).card)
  have hne21 : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂_mem').1
  have he₂_mem : e₂ ∈ Inc := (Finset.mem_erase.mp he₂_mem').2
  have h2 : 2 ≤ ((Inc.erase e₁).erase e₂).card := by rw [Finset.card_erase_of_mem he₂_mem']; omega
  obtain ⟨e₃, he₃_mem'⟩ := Finset.card_pos.mp (by omega : 0 < ((Inc.erase e₁).erase e₂).card)
  have hne32 : e₃ ≠ e₂ := (Finset.mem_erase.mp he₃_mem').1
  have he₃_mem'' := (Finset.mem_erase.mp he₃_mem').2
  have hne31 : e₃ ≠ e₁ := (Finset.mem_erase.mp he₃_mem'').1
  have he₃_mem : e₃ ∈ Inc := (Finset.mem_erase.mp he₃_mem'').2
  let other : E → V := fun e => if tail e = v then head e else tail e
  let u₁ := other e₁
  let u₂ := other e₂
  let u₃ := other e₃
  have hend : ∀ e ∈ Inc, (tail e = other e ∧ head e = v) ∨ (tail e = v ∧ head e = other e) := by
    intro e he
    have hi := (Finset.mem_filter.mp he).2
    dsimp only [other]
    by_cases ht : tail e = v
    · rw [if_pos ht]; exact Or.inr ⟨ht, rfl⟩
    · rw [if_neg ht]; exact Or.inl ⟨rfl, hi.resolve_left ht⟩
  have he₁_end : (tail e₁ = u₁ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₁) := hend e₁ he₁_mem
  have he₂_end : (tail e₂ = v ∧ head e₂ = u₂) ∨ (tail e₂ = u₂ ∧ head e₂ = v) := (hend e₂ he₂_mem).symm
  have he₃_end : (tail e₃ = v ∧ head e₃ = u₃) ∨ (tail e₃ = u₃ ∧ head e₃ = v) := (hend e₃ he₃_mem).symm
  by_cases hbr12 : Bridgeless (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₁ else tail e.1)
      (fun e : {e : E // e ≠ e₂} => if e.1 = e₁ then u₂ else head e.1)
  · exact ⟨e₁, e₂, u₁, u₂, hne21.symm, he₁_end, he₂_end, hbr12⟩
  · by_cases hbr13 : Bridgeless (fun e : {e : E // e ≠ e₃} => if e.1 = e₁ then u₁ else tail e.1)
        (fun e : {e : E // e ≠ e₃} => if e.1 = e₁ then u₃ else head e.1)
    · exact ⟨e₁, e₃, u₁, u₃, hne31.symm, he₁_end, he₃_end, hbr13⟩
    · exfalso
      obtain ⟨B, b, hvB, hu1B, hu2B, htb, hhb, hcutB⟩ :=
        bridge_of_split_gives_3cut tail head hloop h3ec h2vc v u₁ u₂ e₁ e₂ hne21.symm
          he₁_end he₂_end hdeg4 hbr12
      obtain ⟨C, c, hvC, hu1C, hu3C, htc, hhc, hcutC⟩ :=
        bridge_of_split_gives_3cut tail head hloop h3ec h2vc v u₁ u₃ e₁ e₃ hne31.symm
          he₁_end he₃_end hdeg4 hbr13
      have hu3_notB : u₃ ∉ B := by
        intro hu3B
        have he3_in_cut : e₃ ∈ cutEdges tail head B := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases he₃_end with ⟨ht3, hh3⟩ | ⟨ht3, hh3⟩
          · right; rw [ht3, hh3]; exact ⟨hvB, hu3B⟩
          · left; rw [ht3, hh3]; exact ⟨hu3B, hvB⟩
        have hm := hcutB he3_in_cut
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rcases he₃_end with ⟨ht3, _⟩ | ⟨_, hh3⟩; exact htb ht3; exact hhb hh3
        · exact hne31 rfl
        · exact hne32 rfl
      have hu2_notC : u₂ ∉ C := by
        intro hu2C
        have he2_in_cut : e₂ ∈ cutEdges tail head C := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases he₂_end with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
          · right; rw [ht2, hh2]; exact ⟨hvC, hu2C⟩
          · left; rw [ht2, hh2]; exact ⟨hu2C, hvC⟩
        have hm := hcutC he2_in_cut
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rcases he₂_end with ⟨ht2, _⟩ | ⟨_, hh2⟩; exact htc ht2; exact hhc hh2
        · exact hne21 rfl
        · exact hne32.symm rfl
      have hBC_ne : (B \ C).Nonempty := ⟨u₂, Finset.mem_sdiff.mpr ⟨hu2B, hu2_notC⟩⟩
      have hCB_ne : (C \ B).Nonempty := ⟨u₃, Finset.mem_sdiff.mpr ⟨hu3C, hu3_notB⟩⟩
      have hBC_c : (Finset.univ \ (B \ C)).Nonempty :=
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hvB (Finset.mem_sdiff.mp h).1⟩⟩
      have hCB_c : (Finset.univ \ (C \ B)).Nonempty :=
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hvC (Finset.mem_sdiff.mp h).1⟩⟩
      have hge_BC : 3 ≤ (cutEdges tail head (B \ C)).card := h3ec (B \ C) hBC_ne hBC_c
      have hge_CB : 3 ≤ (cutEdges tail head (C \ B)).card := h3ec (C \ B) hCB_ne hCB_c
      have hle_B : (cutEdges tail head B).card ≤ 3 :=
        (Finset.card_le_card hcutB).trans Finset.card_le_three
      have hle_C : (cutEdges tail head C).card ≤ 3 :=
        (Finset.card_le_card hcutC).trans Finset.card_le_three
      have he1_cross : e₁ ∈ Finset.univ.filter (fun e : E =>
          (tail e ∈ B ∩ C ∧ head e ∉ B ∪ C) ∨ (head e ∈ B ∩ C ∧ tail e ∉ B ∪ C)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hu1_in : u₁ ∈ B ∩ C := Finset.mem_inter.mpr ⟨hu1B, hu1C⟩
        have hv_out : v ∉ B ∪ C := by simp [hvB, hvC]
        rcases he₁_end with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩
        · left; rw [ht1, hh1]; exact ⟨hu1_in, hv_out⟩
        · right; rw [ht1, hh1]; exact ⟨hu1_in, hv_out⟩
      have hpos_cross : 1 ≤ (Finset.univ.filter (fun e : E =>
          (tail e ∈ B ∩ C ∧ head e ∉ B ∪ C) ∨ (head e ∈ B ∩ C ∧ tail e ∉ B ∪ C))).card :=
        Finset.card_pos.mpr ⟨e₁, he1_cross⟩
      have hsub := cutEdges_submod tail head B C
      omega


-- Section 4: Elimination of 5-, 6-, and 7-cycles and Moore bound for girth ≥ 8

private def GraphAdj {V E : Type} (tail head : E → V) (a b : V) : Prop :=
  ∃ e : E, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)

private lemma elim_cycle_m {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (hbr : Bridgeless tail head) (hloop : ∀ e, tail e ≠ head e)
    (hpar : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁)))
    (htri : ¬ ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      GraphAdj tail head a b ∧ GraphAdj tail head b c ∧ GraphAdj tail head c a)
    (hquad : ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      GraphAdj tail head a b ∧ GraphAdj tail head b c ∧
      GraphAdj tail head c d ∧ GraphAdj tail head d a)
    (hcubic : ∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3)
    (m : ℕ) (hm : m = 5 ∨ m = 6 ∨ m = 7)
    (v : Fin m → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : Fin m, GraphAdj tail head (v i)
      (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by rcases hm with rfl | rfl | rfl <;> omega)⟩))
    (ih : ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] (t' h' : E' → V'),
      Fintype.card V' + Fintype.card E' < Fintype.card V + Fintype.card E →
      Fintype.card V' ≤ Fintype.card V →
      Bridgeless t' h' → ∃ g : E' → ZMod 5, IsNZMod5Flow t' h' g) :
    ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  classical
  have hm_ge5 : 5 ≤ m := by omega
  have hm_le7 : m ≤ 7 := by omega
  have hm_pos : 0 < m := by omega
  let nxt : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ hm_pos⟩
  let prv : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm_pos⟩
  have hnxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
    intro i; ext; dsimp only [nxt, prv]; have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      have h1 : m - 1 + 1 = m := by omega
      rw [h1, Nat.mod_self]
    · have h1 : (i.val + m - 1) % m = i.val - 1 := by
        have h2 : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h3 : i.val - 1 + 1 = i.val := by omega
      rw [h3, Nat.mod_eq_of_lt hi]
  have hprv_nxt : ∀ i : Fin m, prv (nxt i) = i := by
    intro i; ext; dsimp only [nxt, prv]; have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : i.val + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h1 : i.val + 1 + m - 1 = i.val + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hnxt_ne : ∀ i : Fin m, nxt i ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [nxt] at this
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self] at this; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hnxt_nxt_ne : ∀ i : Fin m, nxt (nxt i) ≠ i := by
    intro i h; have := congrArg Fin.val h; dsimp only [nxt] at this
    have hi := i.isLt
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at this
      by_cases h2 : i.val + 1 + 1 < m
      · rw [Nat.mod_eq_of_lt h2] at this; omega
      · have h2eq : i.val + 1 + 1 = m := by omega
        rw [h2eq, Nat.mod_self] at this; omega
    · have h1eq : i.val + 1 = m := by omega
      rw [h1eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hnxt_inj : Function.Injective nxt := fun a b h => by
    have := congrArg prv h; rwa [hprv_nxt, hprv_nxt] at this
  have hprv_ne : ∀ i : Fin m, prv i ≠ i := fun i h => hnxt_ne (prv i) (by rw [hnxt_prv]; exact h.symm)
  have hv_adj' := hv_adj
  choose ce hce0 using hv_adj'
  have hce : ∀ i : Fin m,
      (tail (ce i) = v i ∧ head (ce i) = v (nxt i)) ∨
      (tail (ce i) = v (nxt i) ∧ head (ce i) = v i) := hce0
  have hce_inj : Function.Injective ce := by
    intro i j hij
    have hi := hce i
    have hj := hce j
    rw [hij] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hv_inj (h1.symm.trans h3)
    · exfalso
      have eq1 : i = nxt j := hv_inj (h1.symm.trans h3)
      have eq2 : nxt i = j := hv_inj (h2.symm.trans h4)
      exact hnxt_nxt_ne j (by rw [← eq1, eq2])
    · exfalso
      have eq1 : nxt i = j := hv_inj (h1.symm.trans h3)
      have eq2 : i = nxt j := hv_inj (h2.symm.trans h4)
      exact hnxt_nxt_ne j (by rw [← eq2, eq1])
    · exact hv_inj (h2.symm.trans h4)
  -- Chordlessness: no edge outside `range ce` has both endpoints in `range v`
  have hchord : ∀ e : E, (∀ i : Fin m, e ≠ ce i) →
      ¬ ((∃ i : Fin m, tail e = v i) ∧ (∃ j : Fin m, head e = v j)) := by
    intro e hnotce ⟨⟨i, hti⟩, ⟨j, hhj⟩⟩
    have hij : i ≠ j := fun heq => hloop e (hti.trans (heq ▸ hhj.symm))
    have hadj_ij : GraphAdj tail head (v i) (v j) := ⟨e, Or.inl ⟨hti, hhj⟩⟩
    have hadj_symm : ∀ {x y : V}, GraphAdj tail head x y → GraphAdj tail head y x :=
      fun ⟨e', h'⟩ => ⟨e', h'.symm⟩
    let d : ℕ := (j.val + m - i.val) % m
    have hd_lt : d < m := Nat.mod_lt _ hm_pos
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      dsimp only [d] at hd0
      have hi := i.isLt; have hj := j.isLt
      by_cases hji : i.val ≤ j.val
      · have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd0
        exact hij (Fin.ext (by omega))
      · rw [Nat.mod_eq_of_lt (by omega)] at hd0; omega
    have hstep_d : ∀ (a b : Fin m) (k : ℕ), k < m → (b.val + m - a.val) % m = k →
        b.val = (a.val + k) % m := by
      intro a b k hk hmod
      have ha := a.isLt; have hb := b.isLt
      by_cases hba : a.val ≤ b.val
      · have h1 : b.val + m - a.val = (b.val - a.val) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod
        rw [← hmod, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod
        have h1 : a.val + (b.val + m - a.val) = b.val + m := by omega
        rw [← hmod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have hstep1 : ∀ (a b : Fin m), (b.val + m - a.val) % m = 1 → b = nxt a := by
      intro a b h1; exact Fin.ext (hstep_d a b 1 (by omega) h1)
    have hmod_add : ∀ x y : ℕ, (x % m + y) % m = (x + y) % m := fun x y => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hstep2 : ∀ (a b : Fin m), (b.val + m - a.val) % m = 2 → b = nxt (nxt a) := by
      intro a b h2
      have hb := hstep_d a b 2 (by omega) h2
      ext; rw [hb]; dsimp only [nxt]
      rw [hmod_add]
    have hstep3 : ∀ (a b : Fin m), (b.val + m - a.val) % m = 3 → b = nxt (nxt (nxt a)) := by
      intro a b h3
      have hb := hstep_d a b 3 (by omega) h3
      ext; rw [hb]; dsimp only [nxt]
      rw [hmod_add, show (a.val + 1) % m + 1 + 1 = (a.val + 1) % m + 2 by omega, hmod_add]
    have hsym_d : (i.val + m - j.val) % m = m - d := by
      have hi := i.isLt; have hj := j.isLt
      have hbd := hstep_d i j d hd_lt rfl
      by_cases hji : i.val ≤ j.val
      · have hd_eq : d = j.val - i.val := by
          dsimp only [d]
          have h1 : j.val + m - i.val = (j.val - i.val) + m := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hd_eq, Nat.mod_eq_of_lt (by omega)]; omega
      · have hd_eq : d = j.val + m - i.val := by
          dsimp only [d]; rw [Nat.mod_eq_of_lt (by omega)]
        have h1 : i.val + m - j.val = (i.val - j.val) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hd_eq]; omega
    have hno_d1 : ∀ (a b : Fin m), GraphAdj tail head (v a) (v b) →
        ((tail e = v a ∧ head e = v b) ∨ (tail e = v b ∧ head e = v a)) →
        (b.val + m - a.val) % m = 1 → False := by
      intro a b _ hend h1
      have hba : b = nxt a := hstep1 a b h1
      subst hba
      have hne := hnotce a
      have hpa := hpar (ce a) e hne.symm
      rcases hce a with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hend with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
      · exact hpa (Or.inl ⟨ht2.trans ht1.symm, hh2.trans hh1.symm⟩)
      · exact hpa (Or.inr ⟨ht2.trans hh1.symm, hh2.trans ht1.symm⟩)
      · exact hpa (Or.inr ⟨ht2.trans hh1.symm, hh2.trans ht1.symm⟩)
      · exact hpa (Or.inl ⟨ht2.trans ht1.symm, hh2.trans hh1.symm⟩)
    have hno_d2 : ∀ (a b : Fin m), GraphAdj tail head (v a) (v b) →
        (b.val + m - a.val) % m = 2 → False := by
      intro a b hab h2
      have hba : b = nxt (nxt a) := hstep2 a b h2
      subst hba
      apply htri
      refine ⟨v a, v (nxt a), v (nxt (nxt a)),
        fun h => hnxt_ne a (hv_inj h).symm,
        fun h => hnxt_ne (nxt a) (hv_inj h).symm,
        fun h => hnxt_nxt_ne a (hv_inj h),
        hv_adj a, hv_adj (nxt a), hadj_symm hab⟩
    have hno_d3 : ∀ (a b : Fin m), GraphAdj tail head (v a) (v b) →
        (b.val + m - a.val) % m = 3 → False := by
      intro a b hab h3
      have hba : b = nxt (nxt (nxt a)) := hstep3 a b h3
      subst hba
      have hne3 : nxt (nxt (nxt a)) ≠ a := by
        intro h
        have hv3 := congrArg Fin.val h
        have ha := a.isLt
        dsimp only [nxt] at hv3
        have hstep3' : (((a.val + 1) % m + 1) % m + 1) % m = (a.val + 3) % m := by
          rw [hmod_add, show (a.val + 1) % m + 1 + 1 = (a.val + 1) % m + 2 by omega, hmod_add]
        rw [hstep3'] at hv3
        by_cases hlt : a.val + 3 < m
        · rw [Nat.mod_eq_of_lt hlt] at hv3; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv3; omega
      apply hquad
      refine ⟨v a, v (nxt a), v (nxt (nxt a)), v (nxt (nxt (nxt a))),
        fun h => hnxt_ne a (hv_inj h).symm,
        fun h => hnxt_nxt_ne a (hv_inj h).symm,
        fun h => hne3 (hv_inj h).symm,
        fun h => hnxt_ne (nxt a) (hv_inj h).symm,
        fun h => hnxt_nxt_ne (nxt a) (hv_inj h).symm,
        fun h => hnxt_ne (nxt (nxt a)) (hv_inj h).symm,
        hv_adj a, hv_adj (nxt a), hv_adj (nxt (nxt a)), hadj_symm hab⟩
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ m - d = 1 ∨ m - d = 2 ∨ m - d = 3 := by omega
    rcases hcases with hd | hd | hd | hd | hd | hd
    · exact hno_d1 i j hadj_ij (Or.inl ⟨hti, hhj⟩) hd
    · exact hno_d2 i j hadj_ij hd
    · exact hno_d3 i j hadj_ij hd
    · exact hno_d1 j i (hadj_symm hadj_ij) (Or.inr ⟨hti, hhj⟩) (hsym_d.trans hd)
    · exact hno_d2 j i (hadj_symm hadj_ij) (hsym_d.trans hd)
    · exact hno_d3 j i (hadj_symm hadj_ij) (hsym_d.trans hd)
  -- Extract the unique spoke edge `sp i` at each vertex `v i`
  have hsp_ex : ∀ i : Fin m, ∃ e : E,
      (tail e = v i ∨ head e = v i) ∧ e ≠ ce i ∧ e ≠ ce (prv i) := by
    intro i
    let Inc := Finset.univ.filter (fun e : E => tail e = v i ∨ head e = v i)
    have hcard3 : Inc.card = 3 := hcubic (v i)
    have hmem1 : ce i ∈ Inc := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hce i with ⟨ht, _⟩ | ⟨_, hh⟩; exact Or.inl ht; exact Or.inr hh
    have hmem2 : ce (prv i) ∈ Inc := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcp := hce (prv i)
      rw [hnxt_prv] at hcp
      rcases hcp with ⟨_, hh⟩ | ⟨ht, _⟩; exact Or.inr hh; exact Or.inl ht
    have hne12 : ce (prv i) ≠ ce i := fun h => hprv_ne i (hce_inj h)
    have hmem2' : ce (prv i) ∈ Inc.erase (ce i) := Finset.mem_erase.mpr ⟨hne12, hmem2⟩
    have hcard1 : ((Inc.erase (ce i)).erase (ce (prv i))).card = 1 := by
      rw [Finset.card_erase_of_mem hmem2', Finset.card_erase_of_mem hmem1, hcard3]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < ((Inc.erase (ce i)).erase (ce (prv i))).card)
    have h1 := Finset.mem_erase.mp he
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨e, (Finset.mem_filter.mp h2.2).2, h2.1, h1.1⟩
  choose sp hsp_inc hsp_ne1 hsp_ne2 using hsp_ex
  have hsp_not_ce : ∀ i j : Fin m, sp i ≠ ce j := by
    intro i j heq
    have hinc := hsp_inc i
    rw [heq] at hinc
    rcases hce j with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases hinc with h1 | h1
    · exact hsp_ne1 i (heq.trans (congrArg ce (hv_inj (ht.symm.trans h1))))
    · have : j = prv i := by
        have : nxt j = i := hv_inj (hh.symm.trans h1)
        rw [← this, hprv_nxt]
      exact hsp_ne2 i (heq.trans (congrArg ce this))
    · have : j = prv i := by
        have : nxt j = i := hv_inj (ht.symm.trans h1)
        rw [← this, hprv_nxt]
      exact hsp_ne2 i (heq.trans (congrArg ce this))
    · exact hsp_ne1 i (heq.trans (congrArg ce (hv_inj (hh.symm.trans h1))))
  let shV : Fin m → V := fun i => if tail (sp i) = v i then head (sp i) else tail (sp i)
  have hsp_ends : ∀ i : Fin m,
      (tail (sp i) = v i ∧ head (sp i) = shV i) ∨ (tail (sp i) = shV i ∧ head (sp i) = v i) := by
    intro i; dsimp only [shV]
    by_cases ht : tail (sp i) = v i
    · rw [if_pos ht]; exact Or.inl ⟨ht, rfl⟩
    · rw [if_neg ht]; exact Or.inr ⟨rfl, (hsp_inc i).resolve_left ht⟩
  have hshV_not_v : ∀ i j : Fin m, shV i ≠ v j := by
    intro i j heq
    apply hchord (sp i) (hsp_not_ce i)
    rcases hsp_ends i with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact ⟨⟨i, ht⟩, ⟨j, hh.trans heq⟩⟩
    · exact ⟨⟨j, ht.trans heq⟩, ⟨i, hh⟩⟩
  have hsp_inj : Function.Injective sp := by
    intro i j hij
    by_contra hne
    have hinc_j := hsp_inc j
    rw [← hij] at hinc_j
    rcases hsp_ends i with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rcases hinc_j with h1 | h1
      · exact hne (hv_inj (ht.symm.trans h1))
      · exact hshV_not_v i j (hh.symm.trans h1)
    · rcases hinc_j with h1 | h1
      · exact hshV_not_v i j (ht.symm.trans h1)
      · exact hne (hv_inj (hh.symm.trans h1))
  -- Every incident edge at `v i` is `ce i`, `ce (prv i)`, or `sp i`
  have hinc_v_eq : ∀ (i : Fin m) (e : E), (tail e = v i ∨ head e = v i) →
      e = ce i ∨ e = ce (prv i) ∨ e = sp i := by
    intro i e he
    let Inc := Finset.univ.filter (fun e' : E => tail e' = v i ∨ head e' = v i)
    let T : Finset E := {ce i, ce (prv i), sp i}
    have hsub : T ⊆ Inc := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · rcases hce i with ⟨ht, _⟩ | ⟨_, hh⟩; exact Or.inl ht; exact Or.inr hh
      · have hcp := hce (prv i); rw [hnxt_prv] at hcp
        rcases hcp with ⟨_, hh⟩ | ⟨ht, _⟩; exact Or.inr hh; exact Or.inl ht
      · exact hsp_inc i
    have hcardT : T.card = 3 := by
      dsimp only [T]
      have hne12 : ce i ≠ ce (prv i) := fun h => hprv_ne i (hce_inj h.symm)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [(hsp_ne2 i).symm]
      · simp [hne12, (hsp_ne1 i).symm]
    have hTeq : T = Inc := Finset.eq_of_subset_of_card_le hsub (by rw [hcubic (v i), hcardT])
    have heT : e ∈ T := hTeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    simpa [T] using heT
  -- Contract `V(C)` to `none` in `VH := Option V_rest`, `EH := {e : E // ∀ i, e ≠ ce i}`
  let V_rest := {x : V // ∀ i : Fin m, x ≠ v i}
  let VH := Option V_rest
  let EH := {e : E // ∀ i : Fin m, e ≠ ce i}
  let φ : V → VH := fun x => if hx : ∀ i : Fin m, x ≠ v i then some ⟨x, hx⟩ else none
  have hVH_card : Fintype.card VH + m = Fintype.card V + 1 := by
    have hcomp : Fintype.card V_rest + Fintype.card {x : V // ¬ ∀ i : Fin m, x ≠ v i} = Fintype.card V := by
      have h1 := Fintype.card_subtype_compl (fun x : V => ∀ i : Fin m, x ≠ v i)
      have hle : Fintype.card {x : V // ∀ i : Fin m, x ≠ v i} ≤ Fintype.card V := Fintype.card_subtype_le _
      change Fintype.card {x : V // ∀ i : Fin m, x ≠ v i} +
        Fintype.card {x : V // ¬ ∀ i : Fin m, x ≠ v i} = Fintype.card V
      omega
    have hrange_card : Fintype.card {x : V // ¬ ∀ i : Fin m, x ≠ v i} = m := by
      have hex_v : ∀ x : V, (¬ ∀ i : Fin m, x ≠ v i) → ∃ i : Fin m, x = v i := by
        intro x hx; push Not at hx; exact hx
      let eqv : Fin m ≃ {x : V // ¬ ∀ i : Fin m, x ≠ v i} :=
        { toFun := fun i => ⟨v i, fun h => h i rfl⟩
          invFun := fun ⟨x, hx⟩ => Classical.choose (hex_v x hx)
          left_inv := fun i => hv_inj (Classical.choose_spec (hex_v (v i) (fun h => h i rfl))).symm
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (Classical.choose_spec (hex_v x hx)).symm }
      rw [← Fintype.card_congr eqv, Fintype.card_fin]
    rw [Fintype.card_option]
    omega
  have hEH_le : Fintype.card EH ≤ Fintype.card E := Fintype.card_subtype_le _
  have hbrH : Bridgeless (fun e : EH => φ (tail e.1)) (fun e : EH => φ (head e.1)) := by
    have hbrMap := bridgeless_map tail head φ hbr
    refine bridgeless_delete_loops (fun e => φ (tail e)) (fun e => φ (head e)) hbrMap
      (fun e => ∀ i : Fin m, e ≠ ce i) ?_
    intro e hnot
    push Not at hnot
    obtain ⟨i, rfl⟩ := hnot
    have ht_n : ¬ ∀ j : Fin m, tail (ce i) ≠ v j := by
      push Not; rcases hce i with ⟨ht, _⟩ | ⟨ht, _⟩; exact ⟨i, ht⟩; exact ⟨nxt i, ht⟩
    have hh_n : ¬ ∀ j : Fin m, head (ce i) ≠ v j := by
      push Not; rcases hce i with ⟨_, hh⟩ | ⟨_, hh⟩; exact ⟨nxt i, hh⟩; exact ⟨i, hh⟩
    simp [φ, ht_n, hh_n]
  obtain ⟨gH, hgH⟩ := ih VH EH (fun e => φ (tail e.1)) (fun e => φ (head e.1))
    (by omega) (by omega) hbrH
  -- Build the boundary-flow graph on `(V_rest, E_rest)` with `sh_r : Fin m → V_rest`
  let E_rest := {e : E // (∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i)}
  have hErest_in : ∀ e : E_rest, (∀ i : Fin m, tail e.1 ≠ v i) ∧ (∀ i : Fin m, head e.1 ≠ v i) := by
    intro e
    constructor <;> intro i heq
    · rcases hinc_v_eq i e.1 (Or.inl heq) with h | h | h
      · exact e.2.1 i h
      · exact e.2.1 (prv i) h
      · exact e.2.2 i h
    · rcases hinc_v_eq i e.1 (Or.inr heq) with h | h | h
      · exact e.2.1 i h
      · exact e.2.1 (prv i) h
      · exact e.2.2 i h
  let t_r : E_rest → V_rest := fun e => ⟨tail e.1, (hErest_in e).1⟩
  let h_r : E_rest → V_rest := fun e => ⟨head e.1, (hErest_in e).2⟩
  let sh_r : Fin m → V_rest := fun i => ⟨shV i, hshV_not_v i⟩
  let sgnSp : Fin m → ZMod 5 := fun i => if tail (sp i) = v i then 1 else -1
  have hsgnSp_ne : ∀ i : Fin m, sgnSp i ≠ 0 := fun i => by dsimp only [sgnSp]; split_ifs <;> decide
  have hsgnSp_sq : ∀ i : Fin m, sgnSp i * sgnSp i = 1 := fun i => by dsimp only [sgnSp]; split_ifs <;> decide
  -- For any `a : Fin m → ZMod 5` and `g_r : E_rest → ZMod 5`, relate `IsBoundaryFlow` to `netFlow` on `EH`
  let a0_val : Fin m → ZMod 5 := fun i => sgnSp i * gH ⟨sp i, hsp_not_ce i⟩
  have ha0_ne : ∀ i : Fin m, a0_val i ≠ 0 := fun i => mul_ne_zero (hsgnSp_ne i) (hgH.1 ⟨sp i, hsp_not_ce i⟩)
  let a0 : Fin m → Units (ZMod 5) := fun i => Units.mk0 (a0_val i) (ha0_ne i)
  let g0 : E_rest → ZMod 5 := fun e => gH ⟨e.1, e.2.1⟩
  have hbd0 : IsBoundaryFlow t_r h_r sh_r (fun i => (a0 i : ZMod 5)) g0 := by
    refine ⟨fun e => hgH.1 ⟨e.1, e.2.1⟩, fun u => ?_⟩
    have hcons := hgH.2 (some u)
    rw [← hcons]
    unfold netFlow
    let fH : EH → ZMod 5 := fun e =>
      (if φ (head e.1) = some u then gH e else 0) - (if φ (tail e.1) = some u then gH e else 0)
    change netFlow t_r h_r g0 u + (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = u), (a0 i : ZMod 5)) =
      ∑ e : EH, fH e
    have hsplit : (∑ e : EH, fH e) =
        (∑ e ∈ Finset.univ.filter (fun e : EH => ∀ i : Fin m, e.1 ≠ sp i), fH e) +
        (∑ e ∈ Finset.univ.filter (fun e : EH => ¬ ∀ i : Fin m, e.1 ≠ sp i), fH e) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ fH).symm
    rw [hsplit]
    have hpart1 : netFlow t_r h_r g0 u =
        ∑ e ∈ Finset.univ.filter (fun e : EH => ∀ i : Fin m, e.1 ≠ sp i), fH e := by
      unfold netFlow
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun e : EH => ∀ i : Fin m, e.1 ≠ sp i))]
      let eEq : E_rest ≃ (Finset.univ.filter (fun e : EH => ∀ i : Fin m, e.1 ≠ sp i) : Finset EH) :=
        { toFun := fun e => ⟨⟨e.1, e.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2.2⟩⟩
          invFun := fun e => ⟨e.1.1, e.1.2, (Finset.mem_filter.mp e.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv eEq
        (fun e : E_rest => (if h_r e = u then g0 e else 0) - (if t_r e = u then g0 e else 0))
        (fun e => fH e.1) fun e => ?_
      dsimp only [eEq, Equiv.coe_fn_mk, fH, g0, t_r, h_r, φ]
      simp only [dif_pos (hErest_in e).2, dif_pos (hErest_in e).1]
      have h1_iff : (some (⟨head e.1, (hErest_in e).2⟩ : V_rest) = some u) ↔ (⟨head e.1, (hErest_in e).2⟩ : V_rest) = u :=
        Iff.of_eq (Option.some.injEq _ _)
      have h2_iff : (some (⟨tail e.1, (hErest_in e).1⟩ : V_rest) = some u) ↔ (⟨tail e.1, (hErest_in e).1⟩ : V_rest) = u :=
        Iff.of_eq (Option.some.injEq _ _)
      rw [if_congr h1_iff rfl rfl, if_congr h2_iff rfl rfl]
    have hpart2 : (∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = u), (a0 i : ZMod 5)) =
        ∑ e ∈ Finset.univ.filter (fun e : EH => ¬ ∀ i : Fin m, e.1 ≠ sp i), fH e := by
      rw [Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter (fun e : EH => ¬ ∀ i : Fin m, e.1 ≠ sp i))]
      have hex_sp : ∀ e : EH, (¬ ∀ i : Fin m, e.1 ≠ sp i) → ∃ i : Fin m, e.1 = sp i := by
        intro e he; push Not at he; exact he
      let spEq : Fin m ≃ (Finset.univ.filter (fun e : EH => ¬ ∀ i : Fin m, e.1 ≠ sp i) : Finset EH) :=
        { toFun := fun i => ⟨⟨sp i, hsp_not_ce i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h i rfl⟩⟩
          invFun := fun e => Classical.choose (hex_sp e.1 (Finset.mem_filter.mp e.2).2)
          left_inv := fun i => hsp_inj (Classical.choose_spec (hex_sp ⟨sp i, hsp_not_ce i⟩ (fun h => h i rfl))).symm
          right_inv := fun e => by
            apply Subtype.ext; apply Subtype.ext
            exact (Classical.choose_spec (hex_sp e.1 (Finset.mem_filter.mp e.2).2)).symm }
      refine Fintype.sum_equiv spEq (fun i : Fin m => if sh_r i = u then (a0 i : ZMod 5) else 0)
        (fun e => fH e.1) fun i => ?_
      dsimp only [spEq, Equiv.coe_fn_mk, fH, a0, Units.val_mk0, a0_val, sgnSp, sh_r, φ]
      have hnv : ¬ ∀ j : Fin m, v i ≠ v j := fun h => h i rfl
      rcases hsp_ends i with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have hsg : (if tail (sp i) = v i then (1 : ZMod 5) else -1) = 1 := if_pos ht
        rw [hsg, one_mul, ht, hh]
        simp only [dif_pos (hshV_not_v i), dif_neg hnv, reduceCtorEq, ↓reduceIte, sub_zero]
        have h_iff : (some (⟨shV i, hshV_not_v i⟩ : V_rest) = some u) ↔ (⟨shV i, hshV_not_v i⟩ : V_rest) = u :=
          Iff.of_eq (Option.some.injEq _ _)
        rw [if_congr h_iff rfl rfl]
      · have htne : tail (sp i) ≠ v i := fun h => hloop (sp i) (h.trans hh.symm)
        have hsg : (if tail (sp i) = v i then (1 : ZMod 5) else -1) = -1 := if_neg htne
        rw [hsg, ht, hh]
        simp only [dif_neg hnv, dif_pos (hshV_not_v i), reduceCtorEq, ↓reduceIte, zero_sub]
        have h_iff : (some (⟨shV i, hshV_not_v i⟩ : V_rest) = some u) ↔ (⟨shV i, hshV_not_v i⟩ : V_rest) = u :=
          Iff.of_eq (Option.some.injEq _ _)
        rw [if_congr h_iff rfl rfl]
        by_cases hsh : (⟨shV i, hshV_not_v i⟩ : V_rest) = u <;> simp [hsh]
    rw [hpart1, hpart2]
  -- Apply Section 2 (`exists_good_boundaryFlow`)!
  obtain ⟨a, g_r, ha_good, hbd⟩ := exists_good_boundaryFlow hm t_r h_r sh_r ⟨a0, g0, hbd0⟩
  -- Deduce `∑ i : Fin m, a i = 0` by summing `hbd.2` over `u : V_rest`
  have ha_sum0 : (∑ i : Fin m, a i) = 0 := by
    have hsum_all : (∑ u : V_rest, (netFlow t_r h_r g_r u +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = u), a i)) = 0 :=
      Finset.sum_eq_zero fun u _ => hbd.2 u
    rw [Finset.sum_add_distrib, sum_netFlow, zero_add] at hsum_all
    have hfib : (∑ u : V_rest, ∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = u), a i) =
        ∑ i : Fin m, a i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (sh_r i)]
      · simp
      · intro u _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfib] at hsum_all
    exact hsum_all
  obtain ⟨x, hx⟩ := ha_good.2
  let S : Fin m → ZMod 5 := fun k => ∑ i : Fin m, if i.val < k.val then a i else 0
  have hS_step : ∀ k : Fin m, S (nxt k) = S k + a k := by
    intro k
    have hk := k.isLt
    by_cases hlast : k.val + 1 < m
    · have hnxt_val : (nxt k).val = k.val + 1 := Nat.mod_eq_of_lt hlast
      dsimp only [S]
      have h1 : (∑ i : Fin m, if i.val < (nxt k).val then a i else 0) =
          (∑ i : Fin m, if i.val < k.val then a i else 0) +
          (∑ i : Fin m, if i = k then a i else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hnxt_val]
        by_cases hlt : i.val < k.val
        · have hne : i ≠ k := fun h => by subst h; omega
          simp [hlt, hne, show i.val < k.val + 1 by omega]
        · by_cases heq : i = k
          · subst heq; simp
          · have hgt : ¬ i.val < k.val + 1 := by
              intro h; exact heq (Fin.ext (by omega))
            simp [hlt, heq, hgt]
      rw [h1]; simp
    · have hlast_eq : k.val + 1 = m := by omega
      have hnxt0 : (nxt k).val = 0 := by dsimp only [nxt]; rw [hlast_eq, Nat.mod_self]
      have hS0 : S (nxt k) = 0 := by
        dsimp only [S]; rw [hnxt0]; exact Finset.sum_eq_zero fun i _ => by simp
      have hSk : S k + a k = ∑ i : Fin m, a i := by
        dsimp only [S]
        have h1 : (∑ i : Fin m, if i.val < k.val then a i else 0) +
            (∑ i : Fin m, if i = k then a i else 0) = ∑ i : Fin m, a i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi := i.isLt
          by_cases hlt : i.val < k.val
          · have hne : i ≠ k := fun h => by subst h; omega
            simp [hlt, hne]
          · have heq : i = k := Fin.ext (by omega)
            simp [heq]
        simpa using h1
      rw [hS0, hSk, ha_sum0]
  -- Define the extended flow `g : E → ZMod 5` on all of `G`
  let sgnCe : Fin m → ZMod 5 := fun i =>
    if tail (ce i) = v i ∧ head (ce i) = v (nxt i) then 1 else -1
  have hsgnCe_ne : ∀ i : Fin m, sgnCe i ≠ 0 := fun i => by dsimp only [sgnCe]; split_ifs <;> decide
  let g : E → ZMod 5 := fun e =>
    if h1 : ∃ i : Fin m, e = ce i then
      let i := Classical.choose h1
      sgnCe i * (x - S (nxt i))
    else if h2 : ∃ i : Fin m, e = sp i then
      let i := Classical.choose h2
      sgnSp i * a i
    else
      g_r ⟨e, fun i heq => h1 ⟨i, heq⟩, fun i heq => h2 ⟨i, heq⟩⟩
  have hg_ce : ∀ i : Fin m, g (ce i) = sgnCe i * (x - S (nxt i)) := by
    intro i
    dsimp only [g]
    have hex : ∃ j : Fin m, ce i = ce j := ⟨i, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = i := (hce_inj (Classical.choose_spec hex)).symm
    rw [hch]
  have hg_sp : ∀ i : Fin m, g (sp i) = sgnSp i * a i := by
    intro i
    dsimp only [g]
    have hnot1 : ¬ ∃ j : Fin m, sp i = ce j := fun ⟨j, hj⟩ => hsp_not_ce i j hj
    have hex2 : ∃ j : Fin m, sp i = sp j := ⟨i, rfl⟩
    rw [dif_neg hnot1, dif_pos hex2]
    have hch : Classical.choose hex2 = i := (hsp_inj (Classical.choose_spec hex2)).symm
    rw [hch]
  have hg_rest : ∀ e : E_rest, g e.1 = g_r e := by
    intro e
    dsimp only [g]
    have hnot1 : ¬ ∃ j : Fin m, e.1 = ce j := fun ⟨j, hj⟩ => e.2.1 j hj
    have hnot2 : ¬ ∃ j : Fin m, e.1 = sp j := fun ⟨j, hj⟩ => e.2.2 j hj
    rw [dif_neg hnot1, dif_neg hnot2]
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp only [g]
    split_ifs with h1 h2
    · exact mul_ne_zero (hsgnCe_ne _) (sub_ne_zero.mpr (Ne.symm (hx _)))
    · exact mul_ne_zero (hsgnSp_ne _) (ha_good.1 _)
    · exact hbd.1 _
  · intro u
    by_cases hu : ∃ k : Fin m, u = v k
    · obtain ⟨k, rfl⟩ := hu
      unfold netFlow
      let T : Finset E := {ce k, ce (prv k), sp k}
      have hsum_T : (∑ e : E, ((if head e = v k then g e else 0) - (if tail e = v k then g e else 0))) =
          ∑ e ∈ T, ((if head e = v k then g e else 0) - (if tail e = v k then g e else 0)) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ T)]
        have hzero : (∑ e ∈ Finset.univ \ T, ((if head e = v k then g e else 0) -
            (if tail e = v k then g e else 0))) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hnotT : e ∉ T := (Finset.mem_sdiff.mp he).2
          have hni : ¬ (tail e = v k ∨ head e = v k) := fun hi =>
            hnotT (by rcases hinc_v_eq k e hi with rfl | rfl | rfl <;> simp [T])
          push Not at hni
          simp [hni.1, hni.2]
        rw [hzero, zero_add]
      rw [hsum_T]
      have hne_c1 : ce k ≠ ce (prv k) := fun h => hprv_ne k (hce_inj h).symm
      have hne_c2 : ce k ≠ sp k := (hsp_ne1 k).symm
      have hne_c3 : ce (prv k) ≠ sp k := (hsp_ne2 k).symm
      dsimp only [T]
      rw [Finset.sum_insert (by simp [hne_c1, hne_c2]),
        Finset.sum_insert (by simp [hne_c3]), Finset.sum_singleton]
      have hc_k : ((if head (ce k) = v k then g (ce k) else 0) -
          (if tail (ce k) = v k then g (ce k) else 0)) = -(x - S (nxt k)) := by
        rw [hg_ce k]
        have hvk_ne : v (nxt k) ≠ v k := fun h => hnxt_ne k (hv_inj h)
        rcases hce k with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hsg : sgnCe k = 1 := if_pos ⟨ht, hh⟩
          rw [hsg, one_mul, ht, hh, if_neg hvk_ne, if_pos rfl]; ring
        · have hnot : ¬ (tail (ce k) = v k ∧ head (ce k) = v (nxt k)) :=
            fun h => hvk_ne (ht.symm.trans h.1)
          have hsg : sgnCe k = -1 := if_neg hnot
          rw [hsg, ht, hh, if_pos rfl, if_neg hvk_ne]; ring
      have hc_pk : ((if head (ce (prv k)) = v k then g (ce (prv k)) else 0) -
          (if tail (ce (prv k)) = v k then g (ce (prv k)) else 0)) = x - S k := by
        rw [hg_ce (prv k), hnxt_prv]
        have hcp := hce (prv k)
        rw [hnxt_prv] at hcp
        have hvpk_ne : v (prv k) ≠ v k := fun h => hprv_ne k (hv_inj h)
        rcases hcp with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hcond : tail (ce (prv k)) = v (prv k) ∧ head (ce (prv k)) = v (nxt (prv k)) := by
            rw [hnxt_prv]; exact ⟨ht, hh⟩
          have hsg : sgnCe (prv k) = 1 := if_pos hcond
          rw [hsg, one_mul, ht, hh, if_pos rfl, if_neg hvpk_ne]; ring
        · have hnot : ¬ (tail (ce (prv k)) = v (prv k) ∧ head (ce (prv k)) = v (nxt (prv k))) := by
            rw [hnxt_prv]; intro h; exact hvpk_ne (h.1.symm.trans ht)
          have hsg : sgnCe (prv k) = -1 := if_neg hnot
          rw [hsg, ht, hh, if_neg hvpk_ne, if_pos rfl]; ring
      have hc_sp : ((if head (sp k) = v k then g (sp k) else 0) -
          (if tail (sp k) = v k then g (sp k) else 0)) = -a k := by
        rw [hg_sp k]
        have hsh_ne : shV k ≠ v k := hshV_not_v k k
        rcases hsp_ends k with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hsg : sgnSp k = 1 := if_pos ht
          rw [hsg, one_mul, ht, hh, if_neg hsh_ne, if_pos rfl]; ring
        · have htne : tail (sp k) ≠ v k := fun h => hsh_ne (ht.symm.trans h)
          have hsg : sgnSp k = -1 := if_neg htne
          rw [hsg, ht, hh, if_pos rfl, if_neg hsh_ne]; ring
      rw [hc_k, hc_pk, hc_sp, hS_step k]
      ring
    · push Not at hu
      let uR : V_rest := ⟨u, hu⟩
      have hcons := hbd.2 uR
      rw [← hcons]
      unfold netFlow
      let fG : E → ZMod 5 := fun e =>
        (if head e = u then g e else 0) - (if tail e = u then g e else 0)
      change ∑ e : E, fG e =
        (∑ e : E_rest, ((if h_r e = uR then g_r e else 0) - (if t_r e = uR then g_r e else 0))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = uR), a i
      have hsplit1 : (∑ e : E, fG e) =
          (∑ e ∈ Finset.univ.filter (fun e : E => (∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i)), fG e) +
          (∑ e ∈ Finset.univ.filter (fun e : E => ¬ ((∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i))), fG e) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ fG).symm
      rw [hsplit1]
      have hp1 : (∑ e ∈ Finset.univ.filter (fun e : E => (∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i)), fG e) =
          ∑ e : E_rest, ((if h_r e = uR then g_r e else 0) - (if t_r e = uR then g_r e else 0)) := by
        rw [← Finset.sum_coe_sort]
        let eEq : E_rest ≃ (Finset.univ.filter (fun e : E => (∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i)) : Finset E) :=
          { toFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
            invFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine (Fintype.sum_equiv eEq
          (fun e : E_rest => (if h_r e = uR then g_r e else 0) - (if t_r e = uR then g_r e else 0))
          (fun e => fG e.1) fun e => ?_).symm
        dsimp only [eEq, Equiv.coe_fn_mk, fG, h_r, t_r, uR]
        rw [hg_rest e]
        have h1_iff : ((⟨head e.1, (hErest_in e).2⟩ : V_rest) = ⟨u, hu⟩) ↔ head e.1 = u :=
          Iff.of_eq (Subtype.mk.injEq _ _ _ _)
        have h2_iff : ((⟨tail e.1, (hErest_in e).1⟩ : V_rest) = ⟨u, hu⟩) ↔ tail e.1 = u :=
          Iff.of_eq (Subtype.mk.injEq _ _ _ _)
        rw [if_congr h1_iff rfl rfl, if_congr h2_iff rfl rfl]
      have hp2 : (∑ e ∈ Finset.univ.filter (fun e : E => ¬ ((∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i))), fG e) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => sh_r i = uR), a i := by
        let S_ce_sp := Finset.univ.filter (fun e : E => ¬ ((∀ i : Fin m, e ≠ ce i) ∧ (∀ i : Fin m, e ≠ sp i)))
        let S_sp := Finset.univ.filter (fun e : E => ∃ i : Fin m, e = sp i)
        have hsub_sp : S_sp ⊆ S_ce_sp := by
          intro e he
          obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp he).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h.2 i rfl⟩
        rw [show (∑ e ∈ S_ce_sp, fG e) = (∑ e ∈ S_ce_sp \ S_sp, fG e) + ∑ e ∈ S_sp, fG e from
          (Finset.sum_sdiff hsub_sp).symm]
        have hce0 : (∑ e ∈ S_ce_sp \ S_sp, fG e) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
          have h2 : ∀ i : Fin m, e ≠ sp i := fun i h => (Finset.mem_sdiff.mp he).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, h⟩)
          have hce_ex : ∃ i : Fin m, e = ce i := by
            by_contra hnone; push Not at hnone; exact h1 ⟨hnone, h2⟩
          obtain ⟨i, rfl⟩ := hce_ex
          have h1u : v i ≠ u := (hu i).symm
          have h2u : v (nxt i) ≠ u := (hu (nxt i)).symm
          rcases hce i with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · dsimp only [fG]; rw [ht, hh, if_neg h2u, if_neg h1u, sub_self]
          · dsimp only [fG]; rw [ht, hh, if_neg h1u, if_neg h2u, sub_self]
        rw [hce0, zero_add, ← Finset.sum_coe_sort S_sp, Finset.sum_filter]
        let spEq : Fin m ≃ S_sp :=
          { toFun := fun i => ⟨sp i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, rfl⟩⟩
            invFun := fun e => Classical.choose (Finset.mem_filter.mp e.2).2
            left_inv := fun i => hsp_inj (Classical.choose_spec (show ∃ j : Fin m, sp i = sp j from ⟨i, rfl⟩)).symm
            right_inv := fun e => Subtype.ext (Classical.choose_spec (Finset.mem_filter.mp e.2).2).symm }
        refine (Fintype.sum_equiv spEq (fun i : Fin m => if sh_r i = uR then a i else 0)
          (fun e => fG e.1) fun i => ?_).symm
        dsimp only [spEq, Equiv.coe_fn_mk, fG, sh_r, uR]
        rw [hg_sp i]
        rcases hsp_ends i with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hsg : sgnSp i = 1 := if_pos ht
          rw [hsg, one_mul, ht, hh, if_neg (hu i).symm, sub_zero]
          have h_iff : ((⟨shV i, hshV_not_v i⟩ : V_rest) = ⟨u, hu⟩) ↔ shV i = u :=
            Iff.of_eq (Subtype.mk.injEq _ _ _ _)
          rw [if_congr h_iff rfl rfl]
        · have htne : tail (sp i) ≠ v i := fun h => hloop (sp i) (h.trans hh.symm)
          have hsg : sgnSp i = -1 := if_neg htne
          rw [hsg, ht, hh, if_neg (hu i).symm, zero_sub]
          have h_iff : ((⟨shV i, hshV_not_v i⟩ : V_rest) = ⟨u, hu⟩) ↔ shV i = u :=
            Iff.of_eq (Subtype.mk.injEq _ _ _ _)
          rw [if_congr h_iff rfl rfl]
          by_cases heq : shV i = u <;> simp [heq]
      rw [hp1, hp2]

-- Non-backtracking walks and Moore bound `|V| ≥ 30` for cubic graphs of girth ≥ 8


/-- An integer nowhere-zero 5-flow reduces to a nowhere-zero `ZMod 5`-flow. -/
private lemma nzMod5Flow_of_int5Flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (hf : IsNowhereZeroFlow tail head 5 f) :
    IsNZMod5Flow tail head (fun e => (f e : ZMod 5)) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · obtain ⟨h0, h5⟩ := hf.1 e
    intro hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    obtain ⟨c, hc⟩ := hz
    have hc' : f e = 5 * c := by simpa using hc
    have h0' : f e ≠ 0 := abs_pos.mp h0
    have h5' : |f e| < 5 := by exact_mod_cast h5
    have h5'' := abs_lt.mp h5'
    omega
  · rw [← netFlow_cast_zmod5]
    have := (netFlow_eq_zero_iff tail head f v).mpr (hf.2 v)
    rw [this]
    simp

/-- The core graphs: loopless, no parallel edges, cubic, 3-edge-connected, no cycle of
length 3 to 7. -/
private def IsCore {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V) : Prop :=
  (∀ e : E, tail e ≠ head e) ∧
  (∀ e₁ e₂ : E, e₁ ≠ e₂ →
    ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁))) ∧
  (∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3) ∧
  (∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
    3 ≤ (Finset.univ.filter
      (fun e : E => (tail e ∈ X ∧ head e ∉ X) ∨ (tail e ∉ X ∧ head e ∈ X))).card) ∧
  (∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
    ¬ ∃ v : Fin k → V, Function.Injective v ∧ ∀ i : Fin k, ∃ e : E,
      (tail e = v i ∧ head e =
         v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) ∨
      (tail e = v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩ ∧
         head e = v i))

private lemma flow_of_not_core :
    ∀ (n : ℕ) (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (tail head : E → V),
      Fintype.card V + Fintype.card E = n →
      (∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V'] (t' h' : E' → V'),
        Fintype.card V' + Fintype.card E' < n → Bridgeless t' h' →
        ∃ g : E' → ZMod 5, IsNZMod5Flow t' h' g) →
      ¬ IsCore tail head →
      Bridgeless tail head →
      ∃ g : E → ZMod 5, IsNZMod5Flow tail head g := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n _ih0 =>
    intro V E _ _ _ tail head hcard hsmall hnotcore hbr
    have hV29 : Fintype.card V ≤ Fintype.card V := le_refl _
    have ih : ∀ m < n, ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V']
        (t' h' : E' → V'), Fintype.card V' + Fintype.card E' = m →
        Fintype.card V' ≤ Fintype.card V → Bridgeless t' h' →
        ∃ g : E' → ZMod 5, IsNZMod5Flow t' h' g :=
      fun m hm V' E' _ _ _ t' h' hm' _ hbr' => hsmall V' E' t' h' (by omega) hbr'
    classical
    by_cases hE_empty : IsEmpty E
    · exact ⟨fun e => hE_empty.elim e, fun e => hE_empty.elim e, fun v => by simp [netFlow]⟩
    · rw [not_isEmpty_iff] at hE_empty
      by_cases hloop : ∃ e₀ : E, tail e₀ = head e₀
      · obtain ⟨e₀, he₀⟩ := hloop
        let E' := {e : E // e ≠ e₀}
        have hbr' := bridgeless_delete_loop tail head hbr e₀ he₀
        have hE'_card : Fintype.card E' + 1 = Fintype.card E := card_subtype_ne e₀
        obtain ⟨g', hg'⟩ := ih (Fintype.card V + Fintype.card E') (by omega) V E'
          (fun e => tail e.1) (fun e => head e.1) rfl hV29 hbr'
        let g : E → ZMod 5 := fun e => if h : e = e₀ then 1 else g' ⟨e, h⟩
        refine ⟨g, ?_, ?_⟩
        · intro e
          dsimp only [g]
          split_ifs with h
          · decide
          · exact hg'.1 ⟨e, h⟩
        · intro v
          have hcons := hg'.2 v
          rw [← hcons]
          unfold netFlow
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
          have hloop_term : ((if head e₀ = v then g e₀ else 0) -
              (if tail e₀ = v then g e₀ else 0)) = 0 := by
            rw [he₀, sub_self]
          rw [hloop_term, zero_add]
          let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
            { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
              invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Finset.sum_coe_sort (Finset.univ.erase e₀)]
          refine (Fintype.sum_equiv eSub _ _ (fun x => ?_)).symm
          simp [g, eSub, x.2]
      · push Not at hloop
        by_cases hcut : ∃ e₀ : E,
            ¬ Bridgeless (fun e : {e : E // e ≠ e₀} => tail e.1)
              (fun e : {e : E // e ≠ e₀} => head e.1)
        · obtain ⟨e₀, hnb⟩ := hcut
          obtain ⟨e₁, A, he10, ht1, hh1, he0_cross, hother⟩ :=
            two_edge_cut_of_not_bridgeless_delete tail head hbr e₀ hnb
          let B : Finset V := Finset.univ \ A
          have hAB_card : A.card + B.card = Fintype.card V := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
            simp only [Finset.card_univ] at this
            change A.card + (Finset.univ \ A).card = Fintype.card V
            omega
          have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨tail e₁, ht1⟩
          have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr
            ⟨head e₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh1⟩⟩
          by_cases hboth : 2 ≤ A.card ∧ 2 ≤ B.card
          · let VA := Option {x : V // x ∈ A}
            let VB := Option {x : V // x ∉ A}
            let φA : V → VA := fun x => if h : x ∈ A then some ⟨x, h⟩ else none
            let φB : V → VB := fun x => if h : x ∉ A then some ⟨x, h⟩ else none
            have hVA_card : Fintype.card VA = A.card + 1 := by
              rw [Fintype.card_option, Fintype.card_coe]
            have hVB_card : Fintype.card VB = B.card + 1 := by
              have hsub : Fintype.card {x : V // x ∉ A} = B.card := by
                rw [← Fintype.card_coe]
                refine Fintype.card_congr
                  { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                    invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rw [Fintype.card_option, hsub]
            obtain ⟨g₁, hg₁⟩ := ih (Fintype.card VA + Fintype.card E) (by omega) VA E
              (fun e => φA (tail e)) (fun e => φA (head e)) rfl (by omega)
              (bridgeless_map tail head φA hbr)
            obtain ⟨g₂, hg₂⟩ := ih (Fintype.card VB + Fintype.card E) (by omega) VB E
              (fun e => φB (tail e)) (fun e => φB (head e)) rfl (by omega)
              (bridgeless_map tail head φB hbr)
            exact glue_two_edge_cut tail head e₀ e₁ he10 A ht1 hh1 he0_cross hother g₁ hg₁ g₂ hg₂
          · have hdeg2 : ∃ (v u₀ u₁ : V), v ≠ u₀ ∧ v ≠ u₁ ∧
                ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) ∧
                ((tail e₁ = v ∧ head e₁ = u₁) ∨ (tail e₁ = u₁ ∧ head e₁ = v)) ∧
                ∀ e : E, (tail e = v ∨ head e = v) → e = e₀ ∨ e = e₁ := by
              by_cases hA1 : A.card = 1
              · obtain ⟨v, hvA⟩ := Finset.card_eq_one.mp hA1
                have htv : tail e₁ = v := by
                  rw [hvA, Finset.mem_singleton] at ht1; exact ht1
                have hhv : head e₁ ≠ v := fun h => hh1 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                have he0_v : ∃ u₀ : V, v ≠ u₀ ∧
                    ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) := by
                  rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
                  · have ht0v : tail e₀ = v := by rw [hvA, Finset.mem_singleton] at ht0; exact ht0
                    have hh0v : head e₀ ≠ v := fun h => hh0 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                    exact ⟨head e₀, hh0v.symm, Or.inl ⟨ht0v, rfl⟩⟩
                  · have hh0v : head e₀ = v := by rw [hvA, Finset.mem_singleton] at hh0; exact hh0
                    have ht0v : tail e₀ ≠ v := fun h => ht0 (by rw [hvA, h]; exact Finset.mem_singleton_self v)
                    exact ⟨tail e₀, ht0v.symm, Or.inr ⟨rfl, hh0v⟩⟩
                obtain ⟨u₀, hvu₀, he₀_end⟩ := he0_v
                refine ⟨v, u₀, head e₁, hvu₀, hhv.symm, he₀_end, Or.inl ⟨htv, rfl⟩, ?_⟩
                intro e hinc
                by_contra hnot
                push Not at hnot
                have hiff := hother e hnot.1 hnot.2
                have hv_in : v ∈ A := by rw [hvA]; exact Finset.mem_singleton_self v
                rcases hinc with ht | hh
                · have hh_in : head e ∈ A := hiff.mp (ht ▸ hv_in)
                  rw [hvA, Finset.mem_singleton] at hh_in
                  exact hloop e (ht.trans hh_in.symm)
                · have ht_in : tail e ∈ A := hiff.mpr (hh ▸ hv_in)
                  rw [hvA, Finset.mem_singleton] at ht_in
                  exact hloop e (ht_in.trans hh.symm)
              · have hB1 : B.card = 1 := by omega
                obtain ⟨v, hvB⟩ := Finset.card_eq_one.mp hB1
                have hv_notA : ∀ x : V, x ∉ A ↔ x = v := by
                  intro x
                  have : x ∈ B ↔ x = v := by rw [hvB, Finset.mem_singleton]
                  simpa [B] using this
                have hhv : head e₁ = v := (hv_notA _).mp hh1
                have htv : tail e₁ ≠ v := fun h => ((hv_notA _).mpr h) ht1
                have he0_v : ∃ u₀ : V, v ≠ u₀ ∧
                    ((tail e₀ = v ∧ head e₀ = u₀) ∨ (tail e₀ = u₀ ∧ head e₀ = v)) := by
                  rcases he0_cross with ⟨ht0, hh0⟩ | ⟨ht0, hh0⟩
                  · have hh0v : head e₀ = v := (hv_notA _).mp hh0
                    have ht0v : tail e₀ ≠ v := fun h => ((hv_notA _).mpr h) ht0
                    exact ⟨tail e₀, ht0v.symm, Or.inr ⟨rfl, hh0v⟩⟩
                  · have ht0v : tail e₀ = v := (hv_notA _).mp ht0
                    have hh0v : head e₀ ≠ v := fun h => ((hv_notA _).mpr h) hh0
                    exact ⟨head e₀, hh0v.symm, Or.inl ⟨ht0v, rfl⟩⟩
                obtain ⟨u₀, hvu₀, he₀_end⟩ := he0_v
                refine ⟨v, u₀, tail e₁, hvu₀, htv.symm, he₀_end, Or.inr ⟨rfl, hhv⟩, ?_⟩
                intro e hinc
                by_contra hnot
                push Not at hnot
                have hiff := hother e hnot.1 hnot.2
                rcases hinc with ht | hh
                · have ht' : tail e ∉ A := (hv_notA _).mpr ht
                  have hh' : head e ∉ A := fun h => ht' (hiff.mpr h)
                  exact hloop e (ht.trans ((hv_notA _).mp hh').symm)
                · have hh' : head e ∉ A := (hv_notA _).mpr hh
                  have ht' : tail e ∉ A := fun h => hh' (hiff.mp h)
                  exact hloop e (((hv_notA _).mp ht').trans hh.symm)
            obtain ⟨v, u₀, u₁, hvu₀, hvu₁, he₀_end, he₁_end, hinc_v⟩ := hdeg2
            let V' := {x : V // x ≠ v}
            let φ : V → V' := fun x => if hx : x = v then ⟨u₀, hvu₀.symm⟩ else ⟨x, hx⟩
            have hV'_card : Fintype.card V' + 1 = Fintype.card V := card_subtype_ne v
            by_cases hu01 : u₀ = u₁
            · subst hu01
              let E' := {e : E // e ≠ e₀ ∧ e ≠ e₁}
              have hbr' := bridgeless_delete_parallel_deg2 tail head hbr v u₀ hvu₀ e₀ e₁
                he₀_end he₁_end hinc_v
              have hE'_le : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
              obtain ⟨g', hg'⟩ := ih (Fintype.card V' + Fintype.card E') (by omega) V' E'
                (fun e => φ (tail e.1)) (fun e => φ (head e.1)) rfl (by omega) hbr'
              let d₀ : ZMod 5 := edgeDir tail head e₀ v u₀
              let d₁ : ZMod 5 := edgeDir tail head e₁ u₀ v
              let g : E → ZMod 5 := fun e =>
                if h0 : e = e₀ then d₀
                else if h1 : e = e₁ then d₁
                else g' ⟨e, h0, h1⟩
              have he₁_swap : (tail e₁ = u₀ ∧ head e₁ = v) ∨ (tail e₁ = v ∧ head e₁ = u₀) :=
                he₁_end.symm
              refine ⟨g, ?_, ?_⟩
              · intro e
                dsimp only [g]
                split_ifs with h0 h1
                · exact edgeDir_ne_zero tail head e₀ v u₀
                · exact edgeDir_ne_zero tail head e₁ u₀ v
                · exact hg'.1 ⟨e, h0, h1⟩
              · intro x
                let g_base : E → ZMod 5 := fun e =>
                  if h : e ≠ e₀ ∧ e ≠ e₁ then g' ⟨e, h⟩ else 0
                have hg_decomp : g = fun e =>
                    g_base e + edgeFlow tail head e₀ v u₀ e + edgeFlow tail head e₁ u₀ v e := by
                  ext e
                  dsimp only [g, g_base, edgeFlow, d₀, d₁]
                  by_cases h0 : e = e₀
                  · subst h0; simp [he10.symm]
                  · by_cases h1 : e = e₁
                    · subst h1; simp [h0]
                    · simp [h0, h1]
                rw [hg_decomp, netFlow_add, netFlow_add,
                  netFlow_edgeFlow tail head he₀_end x,
                  netFlow_edgeFlow tail head he₁_swap x]
                have hbase0 : netFlow tail head g_base x = 0 := by
                  by_cases hxv : x = v
                  · subst x
                    unfold netFlow
                    refine Finset.sum_eq_zero fun e _ => ?_
                    by_cases hinc : tail e = v ∨ head e = v
                    · rcases hinc_v e hinc with rfl | rfl <;> simp [g_base]
                    · push Not at hinc; simp [hinc.1, hinc.2]
                  · have hcons := hg'.2 ⟨x, hxv⟩
                    rw [← hcons]
                    unfold netFlow
                    let S : Finset E := Finset.univ.filter (fun e => e ≠ e₀ ∧ e ≠ e₁)
                    have hsum_eq : (∑ e : E, ((if head e = x then g_base e else 0) -
                          (if tail e = x then g_base e else 0))) =
                        ∑ e ∈ S, ((if head e = x then g_base e else 0) -
                          (if tail e = x then g_base e else 0)) := by
                      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
                      have hzero_out : (∑ e ∈ Finset.univ \ S,
                          ((if head e = x then g_base e else 0) -
                            (if tail e = x then g_base e else 0))) = 0 := by
                        refine Finset.sum_eq_zero fun e he => ?_
                        have hnotS : ¬ (e ≠ e₀ ∧ e ≠ e₁) := by
                          simpa [S] using (Finset.mem_sdiff.mp he).2
                        simp [g_base, hnotS]
                      rw [hzero_out, zero_add]
                    rw [hsum_eq, ← Finset.sum_coe_sort S]
                    let eSub : E' ≃ S :=
                      { toFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
                        invFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                    have hne_v : tail e.1 ≠ v ∧ head e.1 ≠ v := by
                      constructor <;> intro h
                      · exact (hinc_v e.1 (Or.inl h)).elim e.2.1 e.2.2
                      · exact (hinc_v e.1 (Or.inr h)).elim e.2.1 e.2.2
                    have hh_iff : φ (head e.1) = ⟨x, hxv⟩ ↔ head e.1 = x := by
                      unfold φ
                      rw [dif_neg hne_v.2]
                      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    have ht_iff : φ (tail e.1) = ⟨x, hxv⟩ ↔ tail e.1 = x := by
                      unfold φ
                      rw [dif_neg hne_v.1]
                      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    simp [g_base, eSub, e.2, hh_iff, ht_iff]
                rw [hbase0, zero_add]
                ring
            · let E' := {e : E // e ≠ e₀}
              have hbr' := bridgeless_contract_edge tail head hbr v u₀ hvu₀ e₀ he₀_end
              have hE'_le : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
              obtain ⟨g', hg'⟩ := ih (Fintype.card V' + Fintype.card E') (by omega) V' E'
                (fun e => φ (tail e.1)) (fun e => φ (head e.1)) rfl (by omega) hbr'
              let s₀ : ZMod 5 := (if head e₀ = v then 1 else 0) - (if tail e₀ = v then 1 else 0)
              let s₁ : ZMod 5 := (if head e₁ = v then 1 else 0) - (if tail e₁ = v then 1 else 0)
              have hs₀_sq : s₀ * s₀ = 1 := by
                dsimp only [s₀]
                rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₀.symm]
              have hs₁_nz : s₁ ≠ 0 := by
                dsimp only [s₁]
                rcases he₁_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₁.symm]
              have hs₀_nz : s₀ ≠ 0 := by
                intro h0; rw [h0, zero_mul] at hs₀_sq; exact zero_ne_one hs₀_sq
              let c₀ : ZMod 5 := -(s₀ * s₁ * g' ⟨e₁, he10⟩)
              have hc₀_nz : c₀ ≠ 0 :=
                neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hs₀_nz hs₁_nz) (hg'.1 ⟨e₁, he10⟩))
              let g : E → ZMod 5 := fun e => if h : e = e₀ then c₀ else g' ⟨e, h⟩
              have hnet_v : netFlow tail head g v = 0 := by
                unfold netFlow
                rw [Finset.sum_eq_add e₀ e₁ he10.symm]
                · have h0 : ((if head e₀ = v then g e₀ else 0) -
                      (if tail e₀ = v then g e₀ else 0)) = s₀ * c₀ := by
                    dsimp only [g, s₀]
                    rw [dif_pos rfl]
                    rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₀.symm]
                  have h1 : ((if head e₁ = v then g e₁ else 0) -
                      (if tail e₁ = v then g e₁ else 0)) = s₁ * g' ⟨e₁, he10⟩ := by
                    dsimp only [g, s₁]
                    rw [dif_neg he10]
                    rcases he₁_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh, hvu₁.symm]
                  rw [h0, h1]
                  dsimp only [c₀]
                  calc s₀ * -(s₀ * s₁ * g' ⟨e₁, he10⟩) + s₁ * g' ⟨e₁, he10⟩
                      = -(s₀ * s₀) * (s₁ * g' ⟨e₁, he10⟩) + s₁ * g' ⟨e₁, he10⟩ := by ring
                    _ = 0 := by rw [hs₀_sq]; ring
                · rintro e _ ⟨hne0, hne1⟩
                  have hni : ¬ (tail e = v ∨ head e = v) := fun h =>
                    (hinc_v e h).elim hne0 hne1
                  push Not at hni
                  simp [hni.1, hni.2]
                · intro h; exact absurd (Finset.mem_univ e₀) h
                · intro h; exact absurd (Finset.mem_univ e₁) h
              refine ⟨g, ?_, ?_⟩
              · intro e
                dsimp only [g]
                split_ifs with h
                · exact hc₀_nz
                · exact hg'.1 ⟨e, h⟩
              · intro x
                by_cases hxv : x = v
                · subst hxv; exact hnet_v
                · by_cases hxu : x = u₀
                  · subst x
                    have hsum_vu : netFlow tail head g u₀ + netFlow tail head g v =
                        netFlow (fun e : E' => φ (tail e.1)) (fun e : E' => φ (head e.1)) g'
                          ⟨u₀, hvu₀.symm⟩ := by
                      unfold netFlow
                      rw [← Finset.sum_add_distrib]
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
                      have he0_zero :
                          (((if head e₀ = u₀ then g e₀ else 0) - (if tail e₀ = u₀ then g e₀ else 0)) +
                           ((if head e₀ = v then g e₀ else 0) - (if tail e₀ = v then g e₀ else 0))) = 0 := by
                        rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
                          simp [ht, hh, hvu₀, hvu₀.symm]
                      rw [he0_zero, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                      let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
                        { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                          invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                          left_inv := fun _ => rfl
                          right_inv := fun _ => rfl }
                      refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                      have hge : g e.1 = g' e := by simp [g, e.2]
                      have hh_iff : φ (head e.1) = ⟨u₀, hvu₀.symm⟩ ↔ head e.1 = u₀ ∨ head e.1 = v := by
                        unfold φ
                        by_cases hv' : head e.1 = v
                        · rw [dif_pos hv']; exact ⟨fun _ => Or.inr hv', fun _ => rfl⟩
                        · rw [dif_neg hv']
                          exact ⟨fun h => Or.inl (congrArg Subtype.val h),
                            fun h => Subtype.ext (h.resolve_right hv')⟩
                      have ht_iff : φ (tail e.1) = ⟨u₀, hvu₀.symm⟩ ↔ tail e.1 = u₀ ∨ tail e.1 = v := by
                        unfold φ
                        by_cases hv' : tail e.1 = v
                        · rw [dif_pos hv']; exact ⟨fun _ => Or.inr hv', fun _ => rfl⟩
                        · rw [dif_neg hv']
                          exact ⟨fun h => Or.inl (congrArg Subtype.val h),
                            fun h => Subtype.ext (h.resolve_right hv')⟩
                      simp only [eSub, Equiv.coe_fn_mk, hge]
                      rw [if_congr hh_iff rfl rfl, if_congr ht_iff rfl rfl]
                      by_cases hhu : head e.1 = u₀ <;> by_cases hhv : head e.1 = v <;>
                        by_cases htu : tail e.1 = u₀ <;> by_cases htv : tail e.1 = v
                      all_goals
                        try exact absurd (hhu.symm.trans hhv) hvu₀.symm
                        try exact absurd (htu.symm.trans htv) hvu₀.symm
                      all_goals
                        simp [hhu, hhv, htu, htv, hvu₀, hvu₀.symm]
                    rw [hnet_v, add_zero, hg'.2 ⟨u₀, hvu₀.symm⟩] at hsum_vu
                    exact hsum_vu
                  · have hcons := hg'.2 ⟨x, hxv⟩
                    rw [← hcons]
                    unfold netFlow
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
                    have he0_zero : ((if head e₀ = x then g e₀ else 0) -
                        (if tail e₀ = x then g e₀ else 0)) = 0 := by
                      rcases he₀_end with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
                        simp [ht, hh, Ne.symm hxv, Ne.symm hxu]
                    rw [he0_zero, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
                    let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
                      { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                        invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                        left_inv := fun _ => rfl
                        right_inv := fun _ => rfl }
                    refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
                    have hh_iff : φ (head e.1) = ⟨x, hxv⟩ ↔ head e.1 = x := by
                      unfold φ
                      by_cases hv' : head e.1 = v
                      · rw [dif_pos hv']
                        exact ⟨fun h => absurd (congrArg Subtype.val h) (Ne.symm hxu),
                          fun h => absurd (hv'.symm.trans h) (Ne.symm hxv)⟩
                      · rw [dif_neg hv']
                        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    have ht_iff : φ (tail e.1) = ⟨x, hxv⟩ ↔ tail e.1 = x := by
                      unfold φ
                      by_cases hv' : tail e.1 = v
                      · rw [dif_pos hv']
                        exact ⟨fun h => absurd (congrArg Subtype.val h) (Ne.symm hxu),
                          fun h => absurd (hv'.symm.trans h) (Ne.symm hxv)⟩
                      · rw [dif_neg hv']
                        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                    simp [g, eSub, e.2, hh_iff, ht_iff]
        · push Not at hcut
          have hdel_flow : ∀ e₀ : E, ∃ g₀ : E → ZMod 5,
              (∀ v : V, netFlow tail head g₀ v = 0) ∧
              g₀ e₀ = 0 ∧ ∀ e : E, e ≠ e₀ → g₀ e ≠ 0 := by
            intro e₀
            let E' := {e : E // e ≠ e₀}
            have hE'_card : Fintype.card E' + 1 = Fintype.card E := card_subtype_ne e₀
            obtain ⟨g', hg'⟩ := ih (Fintype.card V + Fintype.card E') (by omega) V E'
              (fun e => tail e.1) (fun e => head e.1) rfl hV29 (hcut e₀)
            let g₀ : E → ZMod 5 := fun e => if h : e = e₀ then 0 else g' ⟨e, h⟩
            refine ⟨g₀, ?_, dif_pos rfl, fun e he => by simp [g₀, he, hg'.1 ⟨e, he⟩]⟩
            intro v
            have hcons := hg'.2 v
            rw [← hcons]
            unfold netFlow
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
            have h0 : ((if head e₀ = v then g₀ e₀ else 0) -
                (if tail e₀ = v then g₀ e₀ else 0)) = 0 := by
              simp [g₀]
            rw [h0, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase e₀)]
            let eSub : E' ≃ (Finset.univ.erase e₀ : Finset E) :=
              { toFun := fun e => ⟨e.1, Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩⟩
                invFun := fun e => ⟨e.1, (Finset.mem_erase.mp e.2).1⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            refine (Fintype.sum_equiv eSub _ _ (fun e => ?_)).symm
            simp [g₀, eSub, e.2]
          by_cases hpar : ∃ e₀ e₁ : E, e₀ ≠ e₁ ∧
              ((tail e₁ = tail e₀ ∧ head e₁ = head e₀) ∨
               (tail e₁ = head e₀ ∧ head e₁ = tail e₀))
          · obtain ⟨e₀, e₁, hne01, hpar_end⟩ := hpar
            obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
            let h : E → ZMod 5 := fun e =>
              edgeFlow tail head e₀ (tail e₀) (head e₀) e +
              edgeFlow tail head e₁ (head e₀) (tail e₀) e
            refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
            · intro v
              rw [netFlow_add,
                netFlow_edgeFlow tail head (Or.inl ⟨rfl, rfl⟩) v,
                netFlow_edgeFlow tail head hpar_end.symm v]
              ring
            · dsimp only [h, edgeFlow]
              rw [if_pos rfl, if_neg hne01, add_zero]
              exact edgeDir_ne_zero tail head e₀ (tail e₀) (head e₀)
            · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆ ({e₁} : Finset E) := by
                intro e he
                obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                rw [Finset.mem_singleton]
                by_contra he1
                apply hne
                simp [h, edgeFlow, he0, he1]
              calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                  ≤ ({e₁} : Finset E).card := Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton e₁
                _ ≤ 3 := by omega
          · push Not at hpar
            let Adj : V → V → Prop := fun a b =>
              ∃ e : E, (tail e = a ∧ head e = b) ∨ (tail e = b ∧ head e = a)
            have hAdj_symm : ∀ {a b : V}, Adj a b → Adj b a := by
              intro a b ⟨e, h⟩; exact ⟨e, h.symm⟩
            have hAdj_irrefl : ∀ {a : V}, ¬ Adj a a := by
              intro a ⟨e, h⟩
              rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> exact hloop e (ht.trans hh.symm)
            by_cases htri : ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ Adj a b ∧ Adj b c ∧ Adj c a
            · obtain ⟨a, b, c, hab_ne, hbc_ne, hca_ne, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := htri
              have hne01 : e₀ ≠ e₁ := by
                rintro rfl
                rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₁ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact hab_ne (h1.symm.trans h3)
                · exact hca_ne (h3.symm.trans h1)
                · exact hca_ne (h4.symm.trans h2)
                · exact hab_ne (h2.symm.trans h4)
              have hne02 : e₀ ≠ e₂ := by
                rintro rfl
                rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                · exact hca_ne (h3.symm.trans h1)
                · exact hbc_ne (h2.symm.trans h4)
                · exact hbc_ne (h1.symm.trans h3)
                · exact hca_ne (h4.symm.trans h2)
              obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
              let h : E → ZMod 5 := fun e =>
                edgeFlow tail head e₀ a b e +
                edgeFlow tail head e₁ b c e +
                edgeFlow tail head e₂ c a e
              refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
              · intro v
                rw [netFlow_add, netFlow_add,
                  netFlow_edgeFlow tail head he₀ v,
                  netFlow_edgeFlow tail head he₁ v,
                  netFlow_edgeFlow tail head he₂ v]
                ring
              · dsimp only [h, edgeFlow]
                rw [if_pos rfl, if_neg hne01, if_neg hne02, add_zero, add_zero]
                exact edgeDir_ne_zero tail head e₀ a b
              · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆
                    ({e₁, e₂} : Finset E) := by
                  intro e he
                  obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_contra hnot
                  push Not at hnot
                  apply hne
                  simp [h, edgeFlow, he0, hnot.1, hnot.2]
                calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                    ≤ ({e₁, e₂} : Finset E).card := Finset.card_le_card hsub
                  _ ≤ 2 := Finset.card_le_two
                  _ ≤ 3 := by omega
            · by_cases hquad : ∃ a b c d : V,
                  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
                  Adj a b ∧ Adj b c ∧ Adj c d ∧ Adj d a
              · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd,
                    ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩⟩ := hquad
                have hne01 : e₀ ≠ e₁ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₁ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact hab (h1.symm.trans h3)
                  · exact hac (h1.symm.trans h3)
                  · exact hac (h2.symm.trans h4)
                  · exact hab (h2.symm.trans h4)
                have hne02 : e₀ ≠ e₂ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact hac (h1.symm.trans h3)
                  · exact had (h1.symm.trans h3)
                  · exact hbc (h1.symm.trans h3)
                  · exact hbd (h1.symm.trans h3)
                have hne03 : e₀ ≠ e₃ := by
                  rintro rfl
                  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he₃ with ⟨h3, h4⟩ | ⟨h3, h4⟩
                  · exact had (h1.symm.trans h3)
                  · exact hbd (h2.symm.trans h4)
                  · exact hbd (h1.symm.trans h3)
                  · exact had (h2.symm.trans h4)
                obtain ⟨g₀, hg₀_c, hg₀_0, hg₀_nz⟩ := hdel_flow e₀
                let h : E → ZMod 5 := fun e =>
                  edgeFlow tail head e₀ a b e +
                  edgeFlow tail head e₁ b c e +
                  edgeFlow tail head e₂ c d e +
                  edgeFlow tail head e₃ d a e
                refine extend_flow_by_short_cycle tail head e₀ g₀ h hg₀_c hg₀_0 hg₀_nz ?_ ?_ ?_
                · intro v
                  rw [netFlow_add, netFlow_add, netFlow_add,
                    netFlow_edgeFlow tail head he₀ v,
                    netFlow_edgeFlow tail head he₁ v,
                    netFlow_edgeFlow tail head he₂ v,
                    netFlow_edgeFlow tail head he₃ v]
                  ring
                · dsimp only [h, edgeFlow]
                  rw [if_pos rfl, if_neg hne01, if_neg hne02, if_neg hne03,
                    add_zero, add_zero, add_zero]
                  exact edgeDir_ne_zero tail head e₀ a b
                · have hsub : Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0) ⊆
                      ({e₁, e₂, e₃} : Finset E) := by
                    intro e he
                    obtain ⟨he0, hne⟩ := (Finset.mem_filter.mp he).2
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    by_contra hnot
                    push Not at hnot
                    apply hne
                    simp [h, edgeFlow, he0, hnot.1, hnot.2.1, hnot.2.2]
                  calc (Finset.univ.filter (fun e : E => e ≠ e₀ ∧ h e ≠ 0)).card
                      ≤ ({e₁, e₂, e₃} : Finset E).card := Finset.card_le_card hsub
                    _ ≤ 3 := Finset.card_le_three
              · -- Now G is loopless, 3-edge-connected (no 2-edge-cut), simple, no 3-cycles, no 4-cycles!
                by_cases hsep : ∃ A B : Finset V,
                    A ∪ B = Finset.univ ∧ (A ∩ B).card ≤ 1 ∧
                    (A \ B).Nonempty ∧ (B \ A).Nonempty ∧
                    ∀ e : E, (tail e ∈ A ∧ head e ∈ A) ∨ (tail e ∈ B ∧ head e ∈ B)
                · obtain ⟨A, B, hAB, hinter, hAdiff, hBdiff, hsplit⟩ := hsep
                  obtain ⟨hbrA, hbrB, hglue⟩ := glue_vertex_separation tail head hloop hbr A B hAB hinter hsplit
                  have hA_lt : A.card < Fintype.card V := by
                    obtain ⟨x, hx⟩ := hBdiff
                    have hxnotA : x ∉ A := (Finset.mem_sdiff.mp hx).2
                    have hsub : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.subset_univ A, fun heq => hxnotA (heq.symm ▸ Finset.mem_univ x)⟩
                    exact Finset.card_lt_card hsub
                  have hB_lt : B.card < Fintype.card V := by
                    obtain ⟨x, hx⟩ := hAdiff
                    have hxnotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
                    have hsub : B ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.subset_univ B, fun heq => hxnotB (heq.symm ▸ Finset.mem_univ x)⟩
                    exact Finset.card_lt_card hsub
                  have hVA_lt : Fintype.card {v : V // v ∈ A} < Fintype.card V := by
                    rw [Fintype.card_coe]; exact hA_lt
                  have hVB_lt : Fintype.card {v : V // v ∈ B} < Fintype.card V := by
                    rw [Fintype.card_coe]; exact hB_lt
                  have hEA_le : Fintype.card {e : E // tail e ∈ A ∧ head e ∈ A} ≤ Fintype.card E :=
                    Fintype.card_subtype_le _
                  have hEB_le : Fintype.card {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)} ≤ Fintype.card E :=
                    Fintype.card_subtype_le _
                  have hgA := ih (Fintype.card {v : V // v ∈ A} + Fintype.card {e : E // tail e ∈ A ∧ head e ∈ A})
                    (by omega) {v : V // v ∈ A} {e : E // tail e ∈ A ∧ head e ∈ A} _ _ rfl (by omega) hbrA
                  have hgB := ih (Fintype.card {v : V // v ∈ B} + Fintype.card {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)})
                    (by omega) {v : V // v ∈ B} {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)} _ _ rfl (by omega) hbrB
                  exact hglue hgA hgB
                · have h2vc : ∀ A B : Finset V, A ∪ B = Finset.univ → (A ∩ B).card ≤ 1 →
                      (A \ B).Nonempty → (B \ A).Nonempty →
                      ∃ e : E, ¬ ((tail e ∈ A ∧ head e ∈ A) ∨ (tail e ∈ B ∧ head e ∈ B)) := by
                    intro A B hU hI hD1 hD2
                    by_contra hall
                    push Not at hall
                    exact hsep ⟨A, B, hU, hI, hD1, hD2, hall⟩
                  have hconn : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
                      (cutEdges tail head X).Nonempty := by
                    intro X hX hXc
                    have hU : X ∪ (Finset.univ \ X) = Finset.univ := by
                      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
                    have hI : (X ∩ (Finset.univ \ X)).card ≤ 1 := by
                      have : X ∩ (Finset.univ \ X) = ∅ := Finset.inter_sdiff_self X Finset.univ
                      rw [this]; simp
                    have hD1 : (X \ (Finset.univ \ X)).Nonempty := by
                      obtain ⟨x, hx⟩ := hX; exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => (Finset.mem_sdiff.mp h).2 hx⟩⟩
                    have hD2 : ((Finset.univ \ X) \ X).Nonempty := by
                      obtain ⟨x, hx⟩ := hXc; exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, (Finset.mem_sdiff.mp hx).2⟩⟩
                    obtain ⟨e, he⟩ := h2vc X (Finset.univ \ X) hU hI hD1 hD2
                    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
                    by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X
                    · exact absurd (Or.inl ⟨ht, hh⟩) he
                    · exact Or.inl ⟨ht, hh⟩
                    · exact Or.inr ⟨ht, hh⟩
                    · exact absurd (Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh⟩⟩) he
                  have h3ec : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty →
                      3 ≤ (cutEdges tail head X).card :=
                    cutEdges_card_ge_three tail head hbr hcut hconn
                  by_cases hdeg4 : ∃ v : V, 4 ≤ (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card
                  · obtain ⟨v, hv4⟩ := hdeg4
                    obtain ⟨e₁, e₂, u₁, u₂, hne12, he₁, he₂, hbrS⟩ :=
                      exists_bridgeless_split_of_deg_ge_four tail head hloop h3ec h2vc v hv4
                    have hE'_card : Fintype.card {e : E // e ≠ e₂} + 1 = Fintype.card E := card_subtype_ne e₂
                    have hgS := ih (Fintype.card V + Fintype.card {e : E // e ≠ e₂}) (by omega)
                      V {e : E // e ≠ e₂} _ _ rfl hV29 hbrS
                    exact fleischner_split_lift_flow tail head v u₁ u₂ e₁ e₂ hne12 he₁ he₂ hgS
                  · push Not at hdeg4
                    obtain ⟨eStar⟩ := hE_empty
                    have hV_ge2 : 2 ≤ Fintype.card V := by
                      have hne : tail eStar ≠ head eStar := hloop eStar
                      have hcard2 : ({tail eStar, head eStar} : Finset V).card = 2 := Finset.card_pair hne
                      exact hcard2 ▸ Finset.card_le_univ _
                    have hcubic : ∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3 := by
                      intro x
                      have hle3 : (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card ≤ 3 := by
                        have := hdeg4 x; omega
                      have hXc : (Finset.univ \ ({x} : Finset V)).Nonempty := by
                        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ,
                          Finset.card_univ, Finset.card_singleton]; omega
                      have hge3 : 3 ≤ (cutEdges tail head {x}).card :=
                        h3ec {x} (Finset.singleton_nonempty x) hXc
                      have hcut_eq : cutEdges tail head {x} =
                          Finset.univ.filter (fun e : E => tail e = x ∨ head e = x) := by
                        ext e
                        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                        constructor
                        · rintro (⟨ht, _⟩ | ⟨_, hh⟩); exact Or.inl ht; exact Or.inr hh
                        · rintro (ht | hh)
                          · exact Or.inl ⟨ht, fun h => hloop e (ht.trans h.symm)⟩
                          · exact Or.inr ⟨fun h => hloop e (h.trans hh.symm), hh⟩
                      rw [hcut_eq] at hge3
                      omega
                    have hpar' : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
                        ¬ ((tail e₂ = tail e₁ ∧ head e₂ = head e₁) ∨ (tail e₂ = head e₁ ∧ head e₂ = tail e₁)) := by
                      intro e₁ e₂ hne h
                      have hnp := hpar e₁ e₂ hne
                      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact hnp.1 h1 h2
                      · exact hnp.2 h1 h2
                    by_cases hcyc567 : ∃ (m : ℕ) (hm : m = 5 ∨ m = 6 ∨ m = 7),
                        ∃ v : Fin m → V, Function.Injective v ∧
                          ∀ i : Fin m, GraphAdj tail head (v i)
                            (v ⟨(i.val + 1) % m, Nat.mod_lt _ (by rcases hm with rfl | rfl | rfl <;> omega)⟩)
                    · obtain ⟨m, hm, v, hv_inj, hv_adj⟩ := hcyc567
                      exact elim_cycle_m tail head hbr hloop hpar' htri hquad hcubic m hm v hv_inj hv_adj
                        (fun V' E' _ _ _ t' h' hlt hVle hbr' =>
                          ih (Fintype.card V' + Fintype.card E') (by omega) V' E' t' h' rfl (by omega) hbr')
                    · have hnocyc : ∀ (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7),
                          ¬ ∃ v : Fin k → V, Function.Injective v ∧
                            ∀ i : Fin k, GraphAdj tail head (v i)
                              (v ⟨(i.val + 1) % k, Nat.mod_lt _ (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega)⟩) := by
                        intro k hk ⟨v, hv_inj, hv_adj⟩
                        rcases hk with rfl | rfl | rfl | rfl | rfl
                        · exact htri ⟨v 0, v 1, v 2,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            hv_adj 0, hv_adj 1, hv_adj 2⟩
                        · exact hquad ⟨v 0, v 1, v 2, v 3,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            fun h => by have := hv_inj h; omega,
                            hv_adj 0, hv_adj 1, hv_adj 2, hv_adj 3⟩
                        · exact hcyc567 ⟨5, Or.inl rfl, v, hv_inj, hv_adj⟩
                        · exact hcyc567 ⟨6, Or.inr (Or.inl rfl), v, hv_inj, hv_adj⟩
                        · exact hcyc567 ⟨7, Or.inr (Or.inr rfl), v, hv_inj, hv_adj⟩
                      exact (hnotcore (by unfold IsCore; exact ⟨hloop, hpar', hcubic, h3ec, hnocyc⟩)).elim


end OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R2_H2_R1.H1 := by
  intro V E _ _ _ tail head hbr hsmall
  by_cases hcore : OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1.IsCore tail head
  · exact Or.inr hcore
  · left
    obtain ⟨g, hg⟩ := OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1.flow_of_not_core _ V E tail head rfl
      (fun V' E' _ _ _ t' h' hlt hbr' => by
        obtain ⟨f, hf⟩ := hsmall V' E' t' h' hlt hbr'
        exact ⟨_, OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1.nzMod5Flow_of_int5Flow t' h' f hf⟩)
      hcore hbr
    exact OMA.P_opg_5_flow_conjecture_R2_H2_R1_H1.exists_int5Flow_of_mod5Flow tail head g hg
