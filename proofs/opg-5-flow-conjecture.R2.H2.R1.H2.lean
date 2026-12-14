import OMAReductions.R_opg_5_flow_conjecture_R2_H2_R1
import Mathlib

/-!
# A 3-edge-colourable cubic multigraph has a nowhere-zero 5-flow

Proves `OMA.R_opg_5_flow_conjecture_R2_H2_R1.H2`. Only three of its hypotheses are used: there
are no loops, every vertex meets exactly three edges, and `c` is a proper 3-edge-colouring.

At each vertex the three incident edges receive the three colours once each, so for every
colour `j` the edges of the two other colours meet every vertex exactly twice. An orientation
argument then gives an integer flow `φ` equal to `±1` on the edges of colour `≠ j` and to `0` on
the edges of colour `j`: choose the signs minimizing the total vertex excess `∑ v, |netFlow v|`;
a vertex of positive excess reaches only vertices of nonnegative excess along residual edges
(otherwise reversing a residual trail lowers the excess), and the edges leaving that reachable
set carry no positive flow out of it, which contradicts its positive total excess.

With `φ₂` vanishing on colour `2` and `φ₁` vanishing on colour `1`, the flow `φ₂ + 2 φ₁` takes the
values `±1, ±3` on colour `0`, `±1` on colour `1` and `±2` on colour `2`: a nowhere-zero 4-flow,
hence a nowhere-zero 5-flow.

The net-flow and residual-trail lemmas are adapted from the merged proof
`proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean` (Tutte lifting), with signs `±1` in place of
`ZMod 5` representatives and with the edges outside the chosen colour classes kept at `0`.
-/

namespace OMA.P_opg_5_flow_conjecture_R2_H2_R1_H2

open OMA.S_opg_5_flow_conjecture

-- Section 1: net flows

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private def netFlow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma netFlow_eq_zero_iff {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) (v : V) :
    netFlow tail head f v = 0 ↔
      (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  unfold netFlow
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.sum_filter]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma sum_netFlow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) :
    (∑ v : V, netFlow tail head f v) = 0 := by
  unfold netFlow
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma netFlow_add {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f g : E → ℤ) (v : V) :
    netFlow tail head (fun e => f e + g e) v = netFlow tail head f v + netFlow tail head g v := by
  unfold netFlow
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> (simp [hh, ht]; try ring)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma netFlow_mul_left {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (c : ℤ) (f : E → ℤ) (v : V) :
    netFlow tail head (fun e => c * f e) v = c * netFlow tail head f v := by
  unfold netFlow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v <;> by_cases ht : tail e = v <;> simp [hh, ht]

-- Section 2: residual trails restricted to the edges satisfying `p`

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean
private def resSrc {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then head e else tail e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean
private def resDst {V E : Type} (tail head : E → V) (s : E → Bool) (e : E) : V :=
  if s e then tail e else head e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private def ResAdj {V E : Type} (tail head : E → V) (p : E → Prop) (s : E → Bool)
    (u w : V) : Prop :=
  ∃ e : E, p e ∧ resSrc tail head s e = u ∧ resDst tail head s e = w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private def IsResTrail {V E : Type} (tail head : E → V) (p : E → Prop) (s : E → Bool) :
    List E → V → V → Prop
  | [], u, w => u = w
  | e :: es, u, w =>
      p e ∧ resSrc tail head s e = u ∧ IsResTrail tail head p s es (resDst tail head s e) w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma isResTrail_append {V E : Type} (tail head : E → V) (p : E → Prop)
    (s : E → Bool) :
    ∀ (L₁ L₂ : List E) (u w : V),
      IsResTrail tail head p s (L₁ ++ L₂) u w →
      ∃ z : V, IsResTrail tail head p s L₁ u z ∧ IsResTrail tail head p s L₂ z w
  | [], L₂, u, w, h => ⟨u, rfl, h⟩
  | e :: es, L₂, u, w, ⟨hp, hsrc, hrest⟩ => by
      obtain ⟨z, h1, h2⟩ :=
        isResTrail_append tail head p s es L₂ (resDst tail head s e) w hrest
      exact ⟨z, ⟨hp, hsrc, h1⟩, h2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma exists_nodup_resTrail {V E : Type} [DecidableEq E]
    (tail head : E → V) (p : E → Prop) (s : E → Bool) {u w : V}
    (hreach : Relation.ReflTransGen (ResAdj tail head p s) u w) :
    ∃ L : List E, L.Nodup ∧ IsResTrail tail head p s L u w := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_nil, rfl⟩
  | @head a b hab _ ih =>
      obtain ⟨e, hpe, he_src, he_dst⟩ := hab
      obtain ⟨L, hnd, htr⟩ := ih
      by_cases hmem : e ∈ L
      · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hmem
        obtain ⟨z, _, h2⟩ := isResTrail_append tail head p s L₁ (e :: L₂) b w htr
        have hnd2 : (e :: L₂).Nodup := (List.nodup_append.mp hnd).2.1
        have hze : resSrc tail head s e = z := h2.2.1
        rw [he_src] at hze
        subst hze
        exact ⟨e :: L₂, hnd2, h2⟩
      · refine ⟨e :: L, List.nodup_cons.mpr ⟨hmem, hnd⟩, hpe, he_src, ?_⟩
        rw [he_dst]
        exact htr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean
private def flipOnList {E : Type} [DecidableEq E] (s : E → Bool) (L : List E) : E → Bool :=
  fun e => if e ∈ L then !s e else s e

/-- The `±1` flow values of the sign choice `s` on the edges satisfying `p`, and `0` elsewhere. -/
private def liftPM {E : Type} (p : E → Prop) [DecidablePred p] (s : E → Bool) (e : E) : ℤ :=
  if p e then (if s e then 1 else -1) else 0

private lemma liftPM_flip {E : Type} [DecidableEq E] (p : E → Prop) [DecidablePred p]
    (s : E → Bool) (e : E) (hp : p e) :
    liftPM p (fun e' => if e' = e then !s e' else s e') e - liftPM p s e =
      if s e then -2 else 2 := by
  unfold liftPM
  cases hs : s e <;> simp [hs, hp] <;> norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma netFlow_flip_single {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (p : E → Prop) [DecidablePred p] (s : E → Bool) (e₀ : E)
    (hp : p e₀) (v : V) :
    netFlow tail head (liftPM p (fun e => if e = e₀ then !s e else s e)) v =
      netFlow tail head (liftPM p s) v +
        (if resDst tail head s e₀ = v then (2 : ℤ) else 0) -
        (if resSrc tail head s e₀ = v then (2 : ℤ) else 0) := by
  let s' : E → Bool := fun e => if e = e₀ then !s e else s e
  have hdiff : netFlow tail head (liftPM p s') v - netFlow tail head (liftPM p s) v =
      (if resDst tail head s e₀ = v then (2 : ℤ) else 0) -
      (if resSrc tail head s e₀ = v then (2 : ℤ) else 0) := by
    unfold netFlow
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single e₀]
    · have hfl := liftPM_flip p s e₀ hp
      unfold resSrc resDst
      cases hs : s e₀
      · simp only [hs, Bool.false_eq_true, ite_false] at hfl ⊢
        have hval : liftPM p s' e₀ = liftPM p s e₀ + 2 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
      · simp only [hs, ite_true] at hfl ⊢
        have hval : liftPM p s' e₀ = liftPM p s e₀ - 2 := by linarith
        rw [hval]
        by_cases hh : head e₀ = v <;> by_cases ht : tail e₀ = v <;> simp [hh, ht]
    · intro e _ hne
      have heq : liftPM p s' e = liftPM p s e := by simp [liftPM, s', hne]
      rw [heq, sub_self]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-5-flow-conjecture.R1.H2.R1.H1.lean (adapted)
private lemma netFlow_flipOnList {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (p : E → Prop) [DecidablePred p] :
    ∀ (L : List E) (s : E → Bool) (u w : V),
      L.Nodup → IsResTrail tail head p s L u w →
      ∀ v : V,
        netFlow tail head (liftPM p (flipOnList s L)) v =
          netFlow tail head (liftPM p s) v +
            (if w = v then (2 : ℤ) else 0) -
            (if u = v then (2 : ℤ) else 0)
  | [], s, u, w, _, htr, v => by
      have huw : u = w := htr
      subst huw
      have hfl : flipOnList s [] = s := by ext e; simp [flipOnList]
      rw [hfl]
      ring
  | e₀ :: es, s, u, w, hnd, ⟨hpe, hsrc, htr⟩, v => by
      rw [List.nodup_cons] at hnd
      obtain ⟨he_not, hes_nd⟩ := hnd
      let s₁ : E → Bool := fun e => if e = e₀ then !s e else s e
      have hflip_eq : flipOnList s (e₀ :: es) = flipOnList s₁ es := by
        ext e
        unfold flipOnList s₁
        by_cases h1 : e = e₀
        · subst h1; simp [he_not]
        · simp [h1]
      have htr₁ : IsResTrail tail head p s₁ es (resDst tail head s e₀) w := by
        have hgen : ∀ (M : List E) (a b : V), e₀ ∉ M →
            IsResTrail tail head p s M a b → IsResTrail tail head p s₁ M a b := by
          intro M
          induction M with
          | nil => intro a b _ h; exact h
          | cons e' ms ih =>
              intro a b hnm ⟨hp', hs', hm'⟩
              have hne : e' ≠ e₀ := fun h => hnm (by rw [h]; exact List.mem_cons_self ..)
              have hnm' : e₀ ∉ ms := fun h => hnm (List.mem_cons_of_mem _ h)
              have hse : s₁ e' = s e' := by simp [s₁, hne]
              refine ⟨hp', ?_, ?_⟩
              · unfold resSrc at hs' ⊢; rwa [hse]
              · have hd : resDst tail head s₁ e' = resDst tail head s e' := by
                  unfold resDst; rw [hse]
                rw [hd]
                exact ih _ _ hnm' hm'
        exact hgen es (resDst tail head s e₀) w he_not htr
      rw [hflip_eq]
      have ih := netFlow_flipOnList tail head p es s₁ (resDst tail head s e₀) w hes_nd htr₁ v
      have hstep := netFlow_flip_single tail head p s e₀ hpe v
      rw [ih, hstep, hsrc]
      ring

-- Section 3: the orientation lemma

/-- If every vertex meets an even number of edge-ends of edges satisfying `p`, those edges carry
an integer flow with values `±1`, vanishing on the other edges. -/
private lemma exists_pm_one_flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (tail head : E → V) (p : E → Prop) [DecidablePred p]
    (heven : ∀ v : V, (2 : ℤ) ∣ ∑ e : E,
      if p e then ((if head e = v then (1 : ℤ) else 0) + (if tail e = v then 1 else 0))
        else 0) :
    ∃ φ : E → ℤ, (∀ e, p e → (φ e = 1 ∨ φ e = -1)) ∧ (∀ e, ¬ p e → φ e = 0) ∧
      ∀ v, netFlow tail head φ v = 0 := by
  classical
  let excess : (E → Bool) → ℕ := fun s => ∑ v : V, (netFlow tail head (liftPM p s) v).natAbs
  have hne : (Finset.univ : Finset (E → Bool)).Nonempty := ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image Finset.univ excess hne
  have hmod2 : ∀ v : V, (2 : ℤ) ∣ netFlow tail head (liftPM p s) v := by
    intro v
    have hsplit : netFlow tail head (liftPM p s) v =
        (∑ e : E, (((if head e = v then liftPM p s e else 0) -
            (if tail e = v then liftPM p s e else 0)) +
          (if p e then ((if head e = v then (1 : ℤ) else 0) + (if tail e = v then 1 else 0))
            else 0))) -
        ∑ e : E, (if p e then ((if head e = v then (1 : ℤ) else 0) + (if tail e = v then 1 else 0))
            else 0) := by
      unfold netFlow
      rw [Finset.sum_add_distrib]
      ring
    rw [hsplit]
    refine dvd_sub (Finset.dvd_sum fun e _ => ?_) (heven v)
    unfold liftPM
    by_cases hp : p e <;> by_cases hh : head e = v <;> by_cases ht : tail e = v <;>
      cases hs : s e <;> simp [hp, hh, ht, hs] <;> norm_num
  have hzero : ∀ v : V, netFlow tail head (liftPM p s) v = 0 := by
    by_contra hnot
    push Not at hnot
    have hex_pos : ∃ v₀ : V, 0 < netFlow tail head (liftPM p s) v₀ := by
      by_contra hle
      push Not at hle
      obtain ⟨v₁, hv₁⟩ := hnot
      have hlt₁ : netFlow tail head (liftPM p s) v₁ < 0 := lt_of_le_of_ne (hle v₁) hv₁
      have hsum_neg : (∑ v : V, netFlow tail head (liftPM p s) v) < 0 := by
        have hsub := Finset.sum_lt_sum (fun v _ => hle v) ⟨v₁, Finset.mem_univ v₁, hlt₁⟩
        simpa using hsub
      rw [sum_netFlow] at hsum_neg
      exact lt_irrefl 0 hsum_neg
    obtain ⟨v₀, hv₀⟩ := hex_pos
    have hv₀_ge2 : 2 ≤ netFlow tail head (liftPM p s) v₀ := by
      obtain ⟨k, hk⟩ := hmod2 v₀
      omega
    let A : Finset V :=
      Finset.univ.filter (fun w => Relation.ReflTransGen (ResAdj tail head p s) v₀ w)
    have hv₀A : v₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hA_nonneg : ∀ w ∈ A, 0 ≤ netFlow tail head (liftPM p s) w := by
      intro w hw
      by_contra hneg
      push Not at hneg
      have hw_le : netFlow tail head (liftPM p s) w ≤ -2 := by
        obtain ⟨k, hk⟩ := hmod2 w
        omega
      have hv₀w : v₀ ≠ w := fun h => by rw [h] at hv₀; omega
      have hreach : Relation.ReflTransGen (ResAdj tail head p s) v₀ w :=
        (Finset.mem_filter.mp hw).2
      obtain ⟨L, hnd, htr⟩ := exists_nodup_resTrail tail head p s hreach
      let s' := flipOnList s L
      have hfl := netFlow_flipOnList tail head p L s v₀ w hnd htr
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
    have hsum_pos : 0 < ∑ v ∈ A, netFlow tail head (liftPM p s) v := by
      have h := Finset.sum_lt_sum (fun v hv => hA_nonneg v hv) ⟨v₀, hv₀A, hv₀⟩
      simpa using h
    have hsum_le : (∑ v ∈ A, netFlow tail head (liftPM p s) v) ≤ 0 := by
      unfold netFlow
      rw [Finset.sum_comm]
      refine Finset.sum_nonpos fun e _ => ?_
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ v ∈ A, if head e = v then liftPM p s e else 0) =
          if head e ∈ A then liftPM p s e else 0 := by
        by_cases hmem : head e ∈ A
        · rw [if_pos hmem, Finset.sum_eq_single (head e)]
          · simp
          · intro b _ hne; simp [Ne.symm hne]
          · intro h; exact absurd hmem h
        · rw [if_neg hmem]
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : head e ≠ b := fun h => hmem (h ▸ hb)
          simp [hne]
      have h2 : (∑ v ∈ A, if tail e = v then liftPM p s e else 0) =
          if tail e ∈ A then liftPM p s e else 0 := by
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
        by_cases hpe : p e
        · have hsf : s e = false := by
            cases hs : s e
            · rfl
            · exfalso
              have hr1 : Relation.ReflTransGen (ResAdj tail head p s) v₀ (head e) :=
                (Finset.mem_filter.mp hh).2
              have hadj : ResAdj tail head p s (head e) (tail e) :=
                ⟨e, hpe, by simp [resSrc, hs], by simp [resDst, hs]⟩
              exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
          simp [liftPM, hpe, hsf]
        · simp [liftPM, hpe]
      · rw [if_neg hh, if_pos ht, zero_sub, neg_nonpos]
        by_cases hpe : p e
        · have hst : s e = true := by
            cases hs : s e
            · exfalso
              have hr1 : Relation.ReflTransGen (ResAdj tail head p s) v₀ (tail e) :=
                (Finset.mem_filter.mp ht).2
              have hadj : ResAdj tail head p s (tail e) (head e) :=
                ⟨e, hpe, by simp [resSrc, hs], by simp [resDst, hs]⟩
              exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1.tail hadj⟩)
            · rfl
          simp [liftPM, hpe, hst]
        · simp [liftPM, hpe]
      · simp [hh, ht]
    omega
  refine ⟨liftPM p s, fun e he => ?_, fun e he => ?_, hzero⟩
  · unfold liftPM
    rw [if_pos he]
    cases s e <;> simp
  · simp [liftPM, he]

-- Section 4: colour classes

/-- An injectively 3-coloured set of three edges has exactly two edges of colour `≠ j`. -/
private lemma card_filter_ne_of_injOn {E : Type} [DecidableEq E] (I : Finset E) (c : E → Fin 3)
    (hI : I.card = 3) (hinj : Set.InjOn c I) (j : Fin 3) :
    (I.filter (fun e => c e ≠ j)).card = 2 := by
  have himg : I.image c = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hI]
    simp
  have hj : j ∈ I.image c := by rw [himg]; exact Finset.mem_univ j
  obtain ⟨e₀, he₀I, he₀j⟩ := Finset.mem_image.mp hj
  have hfilt : I.filter (fun e => c e ≠ j) = I.erase e₀ := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨heI, hne⟩
      exact ⟨fun h => hne (by subst h; exact he₀j), heI⟩
    · rintro ⟨hne, heI⟩
      exact ⟨heI, fun h => hne (hinj heI he₀I (h.trans he₀j.symm))⟩
  have hcard := Finset.card_erase_of_mem he₀I
  rw [hfilt]
  omega

/-- A loopless cubic multigraph with a proper 3-edge-colouring has a nowhere-zero 5-flow. -/
private lemma flow_of_colouring {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e : E, tail e ≠ head e)
    (hcubic : ∀ x : V, (Finset.univ.filter (fun e : E => tail e = x ∨ head e = x)).card = 3)
    (c : E → Fin 3)
    (hcol : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
      (tail e₁ = tail e₂ ∨ tail e₁ = head e₂ ∨ head e₁ = tail e₂ ∨ head e₁ = head e₂) →
      c e₁ ≠ c e₂) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  classical
  have hinj : ∀ v : V,
      Set.InjOn c ↑(Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)) := by
    intro v e₁ he₁ e₂ he₂ heq
    by_contra hne
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
    refine hcol e₁ e₂ hne ?_ heq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · exact Or.inr (Or.inl (h1.trans h2.symm))
    · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
    · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
  have hpar : ∀ (j : Fin 3) (v : V), (2 : ℤ) ∣ ∑ e : E,
      if c e ≠ j then ((if head e = v then (1 : ℤ) else 0) + (if tail e = v then 1 else 0))
        else 0 := by
    intro j v
    have hterm : ∀ e : E,
        (if c e ≠ j then ((if head e = v then (1 : ℤ) else 0) + (if tail e = v then 1 else 0))
          else 0) =
        if ((tail e = v ∨ head e = v) ∧ c e ≠ j) then 1 else 0 := by
      intro e
      have hl := hloop e
      by_cases hcj : c e = j <;> by_cases hh : head e = v <;> by_cases ht : tail e = v <;>
        simp [hcj, hh, ht] <;> exact hl (ht.trans hh.symm)
    have hf : (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).filter
        (fun e => c e ≠ j) =
        Finset.univ.filter (fun e : E => (tail e = v ∨ head e = v) ∧ c e ≠ j) := by
      ext e
      simp [Finset.mem_filter]
    simp_rw [hterm]
    rw [Finset.sum_boole, ← hf, card_filter_ne_of_injOn _ c (hcubic v) (hinj v) j]
    norm_num
  obtain ⟨φ₂, hφ₂pm, hφ₂z, hφ₂flow⟩ := exists_pm_one_flow tail head (fun e => c e ≠ 2) (hpar 2)
  obtain ⟨φ₁, hφ₁pm, hφ₁z, hφ₁flow⟩ := exists_pm_one_flow tail head (fun e => c e ≠ 1) (hpar 1)
  refine ⟨fun e => φ₂ e + 2 * φ₁ e, fun e => ?_, fun v => ?_⟩
  · have hfin : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin (c e) with h | h | h
    · rcases hφ₂pm e (show c e ≠ 2 by rw [h]; decide) with ha | ha <;>
        rcases hφ₁pm e (show c e ≠ 1 by rw [h]; decide) with hb | hb <;>
        norm_num [ha, hb]
    · have hb : φ₁ e = 0 := hφ₁z e (show ¬ (c e ≠ 1) from fun hne => hne h)
      rcases hφ₂pm e (show c e ≠ 2 by rw [h]; decide) with ha | ha <;> norm_num [ha, hb]
    · have ha : φ₂ e = 0 := hφ₂z e (show ¬ (c e ≠ 2) from fun hne => hne h)
      rcases hφ₁pm e (show c e ≠ 1 by rw [h]; decide) with hb | hb <;> norm_num [ha, hb]
  · have hsum : netFlow tail head (fun e => φ₂ e + 2 * φ₁ e) v =
        netFlow tail head φ₂ v + 2 * netFlow tail head φ₁ v := by
      rw [netFlow_add tail head φ₂ (fun e => 2 * φ₁ e) v, netFlow_mul_left]
    exact (netFlow_eq_zero_iff tail head (fun e => φ₂ e + 2 * φ₁ e) v).mp
      (by rw [hsum, hφ₂flow v, hφ₁flow v]; norm_num)

end OMA.P_opg_5_flow_conjecture_R2_H2_R1_H2

theorem OMA.solution : OMA.R_opg_5_flow_conjecture_R2_H2_R1.H2 := by
  intro V E _ _ _ tail head _ hloop _ hcubic _ _ hcol
  obtain ⟨c, hc⟩ := hcol
  exact OMA.P_opg_5_flow_conjecture_R2_H2_R1_H2.flow_of_colouring tail head hloop hcubic c hc
