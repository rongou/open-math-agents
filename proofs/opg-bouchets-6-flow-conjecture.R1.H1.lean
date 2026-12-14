import OMAReductions.R_opg_bouchets_6_flow_conjecture_R1
import Mathlib

/-
Step opg-bouchets-6-flow-conjecture.R1.H1.

When the two arrowheads of every edge disagree, the bidirected graph is an ordinary directed
multigraph and the statement is Seymour's 6-flow theorem: a multigraph with a nowhere-zero
integer flow has a nowhere-zero 6-flow.

Outline of the proof (everything is phrased with cuts, no paths are used).
* hoffman: Hoffman's circulation theorem with demands, integral version, by induction on the
  total slack of the capacities and submodularity of the cut capacity.
* lift, lift_zmod, six_of_mod: Tutte's lifting of a flow modulo k to an integer flow with
  values of absolute value below k, obtained from hoffman; a flow modulo 2 and a flow
  modulo 3 whose supports cover all edges give a nowhere-zero 6-flow f2 + 2 * f3.
* Inv, inv_base, inv_step, exists_blob, inv_univ: Seymour's construction for a graph in which
  every nontrivial cut has at least three edges. The processed vertex set U carries a flow
  modulo 2 and can route every zero-sum demand modulo 3 with a flow that is nonzero on all
  edges not covered by the flow modulo 2. A new blob is a connected even subgraph inside a
  minimal set with at most one edge to the unprocessed rest; it has two edges to U, and it is
  found by sending two units of flow between the two attachment vertices (hoffman again).
* six_flow_bd: induction on the number of vertices. A cut with at most two edges is removed
  by identifying two vertices on opposite sides (the two ends of a cut edge when there is
  one) and repairing the value on that edge with the cut equation.
* final_bridge: translation between the signed sums of the statement and circulations.
-/

namespace SeymourSix

open Finset

variable {V E : Type}

/-- Net outflow of `f` at the vertex `v`. -/
def bd [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f : E → R) (v : V) : R :=
  ∑ e, ((if src e = v then f e else 0) - (if tgt e = v then f e else 0))

theorem bd_add [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f g : E → R) (v : V) :
    bd src tgt (fun e => f e + g e) v = bd src tgt f v + bd src tgt g v := by
  unfold bd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem sum_bd [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f : E → R) (X : Finset V) :
    ∑ v ∈ X, bd src tgt f v =
      ∑ e, ((if src e ∈ X then f e else 0) - (if tgt e ∈ X then f e else 0)) := by
  unfold bd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq]

theorem bd_sum_univ [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f : E → R) :
    ∑ v, bd src tgt f v = 0 := by
  rw [sum_bd]
  simp

/-- The contribution of one edge to the capacity of the cut `X`. -/
def tm [DecidableEq V] (src tgt : E → V) (X : Finset V) (lo hi : ℤ) (e : E) : ℤ :=
  (if src e ∈ X ∧ tgt e ∉ X then hi else 0) - (if tgt e ∈ X ∧ src e ∉ X then lo else 0)

theorem sum_bd_tm [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (f : E → ℤ) (X : Finset V) :
    ∑ v ∈ X, bd src tgt f v = ∑ e, tm src tgt X (f e) (f e) e := by
  rw [sum_bd]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold tm
  by_cases h1 : src e ∈ X <;> by_cases h2 : tgt e ∈ X <;> simp [h1, h2]

theorem tm_submod [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (X Y : Finset V) (lo hi : ℤ) (h : lo ≤ hi) (e : E) :
    tm src tgt (X ∩ Y) lo hi e + tm src tgt (X ∪ Y) lo hi e ≤
      tm src tgt X lo hi e + tm src tgt Y lo hi e := by
  unfold tm
  by_cases h1 : src e ∈ X <;> by_cases h2 : tgt e ∈ X <;> by_cases h3 : src e ∈ Y <;>
    by_cases h4 : tgt e ∈ Y <;> simp [h1, h2, h3, h4] <;> linarith

theorem tm_special [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (X Y : Finset V) (lo hi : ℤ) (h : lo + 1 ≤ hi) (e : E)
    (h1 : src e ∈ X) (h2 : tgt e ∉ X) (h3 : tgt e ∈ Y) (h4 : src e ∉ Y) :
    tm src tgt (X ∩ Y) lo hi e + tm src tgt (X ∪ Y) lo hi e ≤
      tm src tgt X lo (hi - 1) e + tm src tgt Y (lo + 1) hi e + 1 := by
  unfold tm
  simp [h1, h2, h3, h4]
  linarith

theorem hoffman_base [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (l : E → ℤ) (b : V → ℤ) (hb : ∑ v, b v = 0)
    (hc : ∀ X : Finset V, ∑ v ∈ X, b v ≤ ∑ e, tm src tgt X (l e) (l e) e) :
    ∀ v, bd src tgt l v = b v := by
  have hm : ∀ X : Finset V, 0 ≤ ∑ v ∈ X, (bd src tgt l v - b v) := by
    intro X
    rw [Finset.sum_sub_distrib, sum_bd_tm]
    linarith [hc X]
  have htot : ∑ v, (bd src tgt l v - b v) = 0 := by
    rw [Finset.sum_sub_distrib, hb, bd_sum_univ]
    simp
  intro v
  have h1 := hm {v}
  have h2 := hm (Finset.univ.erase v)
  have h3 : (bd src tgt l v - b v) + ∑ w ∈ Finset.univ.erase v, (bd src tgt l w - b w) =
      ∑ w, (bd src tgt l w - b w) :=
    Finset.add_sum_erase Finset.univ (fun w => bd src tgt l w - b w) (Finset.mem_univ v)
  rw [Finset.sum_singleton] at h1
  linarith

/-- Hoffman's circulation theorem with demands, integral version. -/
theorem hoffman [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (b : V → ℤ) (hb : ∑ v, b v = 0) :
    ∀ (n : ℕ) (l u : E → ℤ), (∀ e, l e ≤ u e) → ∑ e, (u e - l e) ≤ (n : ℤ) →
      (∀ X : Finset V, ∑ v ∈ X, b v ≤ ∑ e, tm src tgt X (l e) (u e) e) →
      ∃ f : E → ℤ, (∀ e, l e ≤ f e ∧ f e ≤ u e) ∧ ∀ v, bd src tgt f v = b v := by
  classical
  have key : ∀ (l u : E → ℤ), (∀ e, l e ≤ u e) → (∀ e, u e = l e) →
      (∀ X : Finset V, ∑ v ∈ X, b v ≤ ∑ e, tm src tgt X (l e) (u e) e) →
      ∃ f : E → ℤ, (∀ e, l e ≤ f e ∧ f e ≤ u e) ∧ ∀ v, bd src tgt f v = b v := by
    intro l u hlu heq hc
    refine ⟨l, fun e => ⟨le_refl _, hlu e⟩, hoffman_base src tgt l b hb ?_⟩
    intro X
    have h := hc X
    simp only [heq] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro l u hlu hsum hc
    push_cast at hsum
    have h0 : ∑ e, (u e - l e) = 0 :=
      le_antisymm hsum (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (hlu e))
    have heq : ∀ e, u e = l e := by
      intro e
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun e _ => sub_nonneg.mpr (hlu e))).mp h0 e (Finset.mem_univ e)
      linarith
    exact key l u hlu heq hc
  | succ n ih =>
    intro l u hlu hsum hc
    by_cases heq : ∀ e, u e = l e
    · exact key l u hlu heq hc
    · push Not at heq
      obtain ⟨e0, he0⟩ := heq
      have hlt : l e0 + 1 ≤ u e0 := by
        have := hlu e0
        omega
      push_cast at hsum
      by_cases hA : ∀ X : Finset V, ∑ v ∈ X, b v ≤
          ∑ e, tm src tgt X (l e) (if e = e0 then u e - 1 else u e) e
      · have g1 : ∀ e, l e ≤ (if e = e0 then u e - 1 else u e) := by
          intro e
          split_ifs with h
          · subst h; linarith
          · exact hlu e
        have g2 : ∑ e, ((if e = e0 then u e - 1 else u e) - l e) ≤ (n : ℤ) := by
          have h1 : ∀ e, ((if e = e0 then u e - 1 else u e) - l e) =
              (u e - l e) - (if e = e0 then 1 else 0) := by
            intro e
            split_ifs <;> ring
          have h2 : ∑ e, ((if e = e0 then u e - 1 else u e) - l e) = ∑ e, (u e - l e) - 1 := by
            simp only [h1]
            rw [Finset.sum_sub_distrib]
            simp
          rw [h2]
          linarith
        obtain ⟨f, hf, hfb⟩ := ih l (fun e => if e = e0 then u e - 1 else u e) g1 g2 hA
        refine ⟨f, fun e => ⟨(hf e).1, ?_⟩, hfb⟩
        have h := (hf e).2
        split_ifs at h with h'
        · linarith
        · exact h
      · by_cases hB : ∀ X : Finset V, ∑ v ∈ X, b v ≤
            ∑ e, tm src tgt X (if e = e0 then l e + 1 else l e) (u e) e
        · have g1 : ∀ e, (if e = e0 then l e + 1 else l e) ≤ u e := by
            intro e
            split_ifs with h
            · subst h; linarith
            · exact hlu e
          have g2 : ∑ e, (u e - (if e = e0 then l e + 1 else l e)) ≤ (n : ℤ) := by
            have h1 : ∀ e, (u e - (if e = e0 then l e + 1 else l e)) =
                (u e - l e) - (if e = e0 then 1 else 0) := by
              intro e
              split_ifs <;> ring
            have h2 : ∑ e, (u e - (if e = e0 then l e + 1 else l e)) = ∑ e, (u e - l e) - 1 := by
              simp only [h1]
              rw [Finset.sum_sub_distrib]
              simp
            rw [h2]
            linarith
          obtain ⟨f, hf, hfb⟩ := ih (fun e => if e = e0 then l e + 1 else l e) u g1 g2 hB
          refine ⟨f, fun e => ⟨?_, (hf e).2⟩, hfb⟩
          have h := (hf e).1
          split_ifs at h with h'
          · linarith
          · exact h
        · exfalso
          push Not at hA hB
          obtain ⟨X, hX⟩ := hA
          obtain ⟨Y, hY⟩ := hB
          have hXm : src e0 ∈ X ∧ tgt e0 ∉ X := by
            by_contra hcon
            have h1 : ∑ e, tm src tgt X (l e) (if e = e0 then u e - 1 else u e) e =
                ∑ e, tm src tgt X (l e) (u e) e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases h : e = e0
              · subst h
                simp only [tm, if_neg hcon]
              · simp only [if_neg h]
            have := hc X
            linarith
          have hYm : tgt e0 ∈ Y ∧ src e0 ∉ Y := by
            by_contra hcon
            have h1 : ∑ e, tm src tgt Y (if e = e0 then l e + 1 else l e) (u e) e =
                ∑ e, tm src tgt Y (l e) (u e) e := by
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases h : e = e0
              · subst h
                simp only [tm, if_neg hcon]
              · simp only [if_neg h]
            have := hc Y
            linarith
          have hsub : ∑ e, (tm src tgt (X ∩ Y) (l e) (u e) e + tm src tgt (X ∪ Y) (l e) (u e) e) ≤
              ∑ e, (tm src tgt X (l e) (if e = e0 then u e - 1 else u e) e +
                tm src tgt Y (if e = e0 then l e + 1 else l e) (u e) e +
                (if e = e0 then 1 else 0)) := by
            refine Finset.sum_le_sum fun e _ => ?_
            by_cases h : e = e0
            · subst h
              have := tm_special src tgt X Y (l e) (u e) hlt e hXm.1 hXm.2 hYm.1 hYm.2
              simpa using this
            · simp only [if_neg h, add_zero]
              exact tm_submod src tgt X Y (l e) (u e) (hlu e) e
          have hs1 : ∑ e, (tm src tgt (X ∩ Y) (l e) (u e) e + tm src tgt (X ∪ Y) (l e) (u e) e) =
              ∑ e, tm src tgt (X ∩ Y) (l e) (u e) e + ∑ e, tm src tgt (X ∪ Y) (l e) (u e) e :=
            Finset.sum_add_distrib
          have hs2 : ∑ e, (tm src tgt X (l e) (if e = e0 then u e - 1 else u e) e +
                tm src tgt Y (if e = e0 then l e + 1 else l e) (u e) e +
                (if e = e0 then (1 : ℤ) else 0)) =
              ∑ e, tm src tgt X (l e) (if e = e0 then u e - 1 else u e) e +
                ∑ e, tm src tgt Y (if e = e0 then l e + 1 else l e) (u e) e + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp
          have e1 := Finset.sum_union_inter (s₁ := X) (s₂ := Y) (f := b)
          have c1 := hc (X ∩ Y)
          have c2 := hc (X ∪ Y)
          linarith


theorem bd_lin [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f g : E → R) (c : R) (v : V) :
    bd src tgt (fun e => f e + c * g e) v = bd src tgt f v + c * bd src tgt g v := by
  unfold bd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

theorem bd_cast [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (f : E → ℤ) (v : V) :
    ((bd src tgt f v : ℤ) : R) = bd src tgt (fun e => ((f e : ℤ) : R)) v := by
  unfold bd
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem bd_off [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (g : E → R) (v : V)
    (h : ∀ e, g e ≠ 0 → src e ≠ v ∧ tgt e ≠ v) : bd src tgt g v = 0 := by
  unfold bd
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases h0 : g e = 0
  · simp [h0]
  · obtain ⟨p, q⟩ := h e h0
    simp [p, q]

/-- Tutte lifting. -/
theorem lift [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (k : ℤ) (hk : 0 < k) (F : E → ℤ) (hF : ∀ e, 0 ≤ F e ∧ F e < k)
    (hdiv : ∀ v, k ∣ bd src tgt F v) :
    ∃ f : E → ℤ, (∀ v, bd src tgt f v = 0) ∧
      ∀ e, (F e = 0 → f e = 0) ∧ (f e = F e ∨ f e = F e - k) := by
  classical
  have hmul : ∀ v, k * (bd src tgt F v / k) = bd src tgt F v :=
    fun v => Int.mul_ediv_cancel' (hdiv v)
  have hb : ∑ v, bd src tgt F v / k = 0 := by
    have h1 : k * ∑ v, bd src tgt F v / k = 0 := by
      rw [Finset.mul_sum]
      simp only [hmul]
      exact bd_sum_univ src tgt F
    rcases mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  have g1 : ∀ e : E, (0 : ℤ) ≤ (if F e = 0 then 0 else 1) := by
    intro e
    split_ifs <;> norm_num
  have g2 : ∑ e : E, ((if F e = 0 then (0 : ℤ) else 1) - 0) ≤ ((Fintype.card E : ℕ) : ℤ) := by
    calc ∑ e : E, ((if F e = 0 then (0 : ℤ) else 1) - 0) ≤ ∑ _e : E, (1 : ℤ) :=
          Finset.sum_le_sum (fun e _ => by split_ifs <;> norm_num)
      _ = ((Fintype.card E : ℕ) : ℤ) := by simp
  have g3 : ∀ X : Finset V, ∑ v ∈ X, bd src tgt F v / k ≤
      ∑ e, tm src tgt X 0 (if F e = 0 then 0 else 1) e := by
    intro X
    have h1 : k * ∑ v ∈ X, bd src tgt F v / k = ∑ e, tm src tgt X (F e) (F e) e := by
      rw [Finset.mul_sum, ← sum_bd_tm]
      exact Finset.sum_congr rfl fun v _ => hmul v
    have h2 : ∑ e, tm src tgt X (F e) (F e) e ≤
        k * ∑ e, tm src tgt X 0 (if F e = 0 then 0 else 1) e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hFe := hF e
      unfold tm
      by_cases h1 : src e ∈ X <;> by_cases h2 : tgt e ∈ X <;> by_cases h3 : F e = 0 <;>
        simp [h1, h2, h3] <;> linarith
    exact le_of_mul_le_mul_left (by linarith) hk
  obtain ⟨z, hz, hzb⟩ := hoffman src tgt (fun v => bd src tgt F v / k) hb (Fintype.card E)
    (fun _ => 0) (fun e => if F e = 0 then 0 else 1) g1 g2 g3
  refine ⟨fun e => F e + (-k) * z e, ?_, ?_⟩
  · intro v
    rw [bd_lin, hzb v]
    have := hmul v
    linarith
  · intro e
    show (F e = 0 → F e + (-k) * z e = 0) ∧
      (F e + (-k) * z e = F e ∨ F e + (-k) * z e = F e - k)
    have h1 := hz e
    by_cases h0 : F e = 0
    · rw [if_pos h0] at h1
      have hz0 : z e = 0 := le_antisymm h1.2 h1.1
      rw [hz0, h0]
      simp
    · rw [if_neg h0] at h1
      have hz01 : z e = 0 ∨ z e = 1 := by omega
      refine ⟨fun h => absurd h h0, ?_⟩
      rcases hz01 with h | h
      · left
        rw [h]
        ring
      · right
        rw [h]
        ring

theorem lift_zmod [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (k : ℕ) [NeZero k] (g : E → ZMod k)
    (hg : ∀ v, bd src tgt g v = 0) :
    ∃ f : E → ℤ, (∀ v, bd src tgt f v = 0) ∧
      ∀ e, (g e = 0 → f e = 0) ∧ (g e ≠ 0 → f e ≠ 0) ∧ |f e| < (k : ℤ) := by
  have hk : (0 : ℤ) < (k : ℤ) := by
    have := NeZero.ne k
    omega
  have hfun : (fun e => ((((g e).val : ℕ) : ℤ) : ZMod k)) = g := by
    funext e
    simp
  have hdiv : ∀ v, (k : ℤ) ∣ bd src tgt (fun e => (((g e).val : ℕ) : ℤ)) v := by
    intro v
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, bd_cast, hfun, hg]
  have hF : ∀ e, (0 : ℤ) ≤ (((g e).val : ℕ) : ℤ) ∧ (((g e).val : ℕ) : ℤ) < (k : ℤ) := by
    intro e
    have := ZMod.val_lt (g e)
    omega
  obtain ⟨f, hf0, hf⟩ := lift src tgt (k : ℤ) hk (fun e => (((g e).val : ℕ) : ℤ)) hF hdiv
  refine ⟨f, hf0, fun e => ?_⟩
  have hv := ZMod.val_lt (g e)
  obtain ⟨h1, h2⟩ := hf e
  refine ⟨fun h0 => h1 (by simp [h0]), fun hne => ?_, ?_⟩
  · have hv0 : (g e).val ≠ 0 := fun h => hne ((ZMod.val_eq_zero (g e)).mp h)
    rcases h2 with h | h <;> omega
  · rw [abs_lt]
    rcases h2 with h | h <;> constructor <;> omega

theorem six_of_mod [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (h2 : E → ZMod 2) (g3 : E → ZMod 3)
    (hh : ∀ v, bd src tgt h2 v = 0) (hg : ∀ v, bd src tgt g3 v = 0)
    (hcov : ∀ e, h2 e = 0 → g3 e ≠ 0) :
    ∃ ψ : E → ℤ, (∀ v, bd src tgt ψ v = 0) ∧ ∀ e, ψ e ≠ 0 ∧ |ψ e| < 6 := by
  obtain ⟨f2, hf2, hp2⟩ := lift_zmod src tgt 2 h2 hh
  obtain ⟨f3, hf3, hp3⟩ := lift_zmod src tgt 3 g3 hg
  refine ⟨fun e => f2 e + 2 * f3 e, fun v => ?_, fun e => ?_⟩
  · rw [bd_lin, hf2, hf3]
    simp
  · obtain ⟨a1, a2, a3⟩ := hp2 e
    obtain ⟨b1, b2, b3⟩ := hp3 e
    show f2 e + 2 * f3 e ≠ 0 ∧ |f2 e + 2 * f3 e| < 6
    rw [abs_lt] at a3 b3 ⊢
    push_cast at a3 b3
    by_cases hz : h2 e = 0
    · have h3 := b2 (hcov e hz)
      have h4 := a1 hz
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · have h4 := a2 hz
      refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The edge `e` has exactly one end in `X`. -/
abbrev crosses (src tgt : E → V) (X : Finset V) (e : E) : Prop :=
  (src e ∈ X ∧ tgt e ∉ X) ∨ (tgt e ∈ X ∧ src e ∉ X)

open Classical in
/-- A function supported on a single edge. -/
noncomputable def sgl {R : Type} [Zero R] (e0 : E) (a : R) : E → R :=
  fun e => if e = e0 then a else 0

lemma sgl_self {R : Type} [Zero R] (e0 : E) (a : R) : sgl e0 a e0 = a := if_pos rfl

lemma sgl_ne {R : Type} [Zero R] {e e0 : E} {a : R} (h : e ≠ e0) : sgl e0 a e = 0 := if_neg h

theorem sum_bd_sgl [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (e0 : E) (a : R) (X : Finset V) :
    ∑ v ∈ X, bd src tgt (sgl e0 a) v =
      (if src e0 ∈ X then a else 0) - (if tgt e0 ∈ X then a else 0) := by
  rw [sum_bd, Finset.sum_eq_single e0]
  · rw [sgl_self]
  · intro e _ hne
    rw [sgl_ne hne]
    simp
  · intro h
    exact absurd (Finset.mem_univ e0) h

theorem bd_sgl [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (e0 : E) (a : R) (v : V) :
    bd src tgt (sgl e0 a) v = (if src e0 = v then a else 0) - (if tgt e0 = v then a else 0) := by
  unfold bd
  rw [Finset.sum_eq_single e0]
  · rw [sgl_self]
  · intro e _ hne
    rw [sgl_ne hne]
    simp
  · intro h
    exact absurd (Finset.mem_univ e0) h

lemma zmod3_solve : ∀ s1 s2 d : ZMod 3, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
    ∃ α β : ZMod 3, α + 1 ≠ 0 ∧ β + 1 ≠ 0 ∧ α * s1 + β * s2 = d := by
  decide

lemma sum_split [Fintype V] [DecidableEq V] {R : Type} [AddCommMonoid R] (U Y : Finset V)
    (hdisj : ∀ v, v ∈ Y → v ∉ U) (F : V → R)
    (h0 : ∀ v, v ∉ U → v ∉ Y → F v = 0) : ∑ v, F v = ∑ v ∈ U, F v + ∑ v ∈ Y, F v := by
  rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun v hU hY => hdisj v hY hU))]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  rw [Finset.mem_union, not_or] at hv
  exact h0 v hv.1 hv.2

theorem route_int [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (Y : Finset V) (hT : E → ZMod 2)
    (hconn : ∀ X : Finset V, (∃ y ∈ Y, y ∈ X) → (∃ y ∈ Y, y ∉ X) →
      ∃ e, hT e ≠ 0 ∧ crosses src tgt X e)
    (bt : V → ℤ) (hbt0 : ∀ v, v ∉ Y → bt v = 0) (hbtsum : ∑ v, bt v = 0) :
    ∃ f : E → ℤ, (∀ e, hT e = 0 → f e = 0) ∧ ∀ v, bd src tgt f v = bt v := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ∑ v, |bt v| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  have hMX : ∀ X : Finset V, ∑ v ∈ X, bt v ≤ M := by
    intro X
    calc ∑ v ∈ X, bt v ≤ ∑ v ∈ X, |bt v| := Finset.sum_le_sum fun v _ => le_abs_self _
      _ ≤ ∑ v, |bt v| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun v _ _ => abs_nonneg _)
      _ = M := hM.symm
  have g1 : ∀ e : E, (if hT e = 0 then (0 : ℤ) else -M) ≤ (if hT e = 0 then 0 else M) := by
    intro e
    split_ifs <;> linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∑ e : E, ((if hT e = 0 then (0 : ℤ) else M) -
      (if hT e = 0 then 0 else -M)) ≤ (n : ℤ) :=
    ⟨(∑ e : E, ((if hT e = 0 then (0 : ℤ) else M) - (if hT e = 0 then 0 else -M))).toNat,
      Int.self_le_toNat _⟩
  have hnn : ∀ (X : Finset V) (e : E),
      0 ≤ tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e := by
    intro X e
    unfold tm
    split_ifs <;> linarith
  have g3 : ∀ X : Finset V, ∑ v ∈ X, bt v ≤
      ∑ e, tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e := by
    intro X
    by_cases h1 : ∃ y ∈ Y, y ∈ X
    · by_cases h2 : ∃ y ∈ Y, y ∉ X
      · obtain ⟨e, he, hcr⟩ := hconn X h1 h2
        have hterm : tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e
            = M := by
          unfold tm
          simp only [if_neg he]
          rcases hcr with ⟨a, c⟩ | ⟨a, c⟩
          · have hno : ¬ (tgt e ∈ X ∧ src e ∉ X) := fun h => c h.1
            rw [if_pos ⟨a, c⟩, if_neg hno]
            ring
          · have hno : ¬ (src e ∈ X ∧ tgt e ∉ X) := fun h => h.2 a
            rw [if_neg hno, if_pos ⟨a, c⟩]
            ring
        calc ∑ v ∈ X, bt v ≤ M := hMX X
          _ = tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e :=
            hterm.symm
          _ ≤ ∑ e, tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e :=
            Finset.single_le_sum
              (f := fun e => tm src tgt X (if hT e = 0 then 0 else -M) (if hT e = 0 then 0 else M) e)
              (fun e _ => hnn X e) (Finset.mem_univ e)
      · push Not at h2
        have h0 : ∑ v ∈ X, bt v = 0 := by
          rw [Finset.sum_subset (Finset.subset_univ X)
            (fun v _ hv => hbt0 v (fun hY => hv (h2 v hY))), hbtsum]
        rw [h0]
        exact Finset.sum_nonneg fun e _ => hnn X e
    · push Not at h1
      have h0 : ∑ v ∈ X, bt v = 0 :=
        Finset.sum_eq_zero fun v hv => hbt0 v (fun hY => h1 v hY hv)
      rw [h0]
      exact Finset.sum_nonneg fun e _ => hnn X e
  obtain ⟨f, hf, hfb⟩ := hoffman src tgt bt hbtsum n (fun e => if hT e = 0 then 0 else -M)
    (fun e => if hT e = 0 then 0 else M) g1 hn g3
  refine ⟨f, fun e he => ?_, hfb⟩
  have h := hf e
  rw [if_pos he, if_pos he] at h
  exact le_antisymm h.2 h.1

theorem route_of_conn [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (Y : Finset V) (hT : E → ZMod 2) (hne : Y.Nonempty)
    (hconn : ∀ X : Finset V, (∃ y ∈ Y, y ∈ X) → (∃ y ∈ Y, y ∉ X) →
      ∃ e, hT e ≠ 0 ∧ crosses src tgt X e)
    (b : V → ZMod 3) (hb : ∀ v, v ∉ Y → b v = 0) (hsum : ∑ v, b v = 0) :
    ∃ g : E → ZMod 3, (∀ e, hT e = 0 → g e = 0) ∧ ∀ v, bd src tgt g v = b v := by
  classical
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = ∑ w, (((b w).val : ℕ) : ℤ) := ⟨_, rfl⟩
  have hScast : ((S : ℤ) : ZMod 3) = 0 := by
    rw [hS, Int.cast_sum, ← hsum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp
  have h0 : ∀ v, v ∉ Y → ((((b v).val : ℕ) : ℤ) - (if v = y0 then S else 0)) = 0 := by
    intro v hv
    have hvy : v ≠ y0 := fun h => hv (by rw [h]; exact hy0)
    rw [if_neg hvy, hb v hv]
    simp
  have hs : ∑ v, ((((b v).val : ℕ) : ℤ) - (if v = y0 then S else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, ← hS]
    simp
  obtain ⟨f, hf, hfb⟩ := route_int src tgt Y hT hconn
    (fun v => (((b v).val : ℕ) : ℤ) - (if v = y0 then S else 0)) h0 hs
  refine ⟨fun e => ((f e : ℤ) : ZMod 3), fun e he => ?_, fun v => ?_⟩
  · show ((f e : ℤ) : ZMod 3) = 0
    rw [hf e he]
    simp
  · rw [← bd_cast, hfb v]
    by_cases h : v = y0 <;> simp [h, hScast]

/-- The base assignment of the step: chords of the new blob and edges to the old part get 1. -/
def gA [DecidableEq V] (src tgt : E → V) (U Y : Finset V) (hT : E → ZMod 2) (e : E) : ZMod 3 :=
  if src e ∈ Y ∧ tgt e ∈ Y then (if hT e = 0 then 1 else 0)
  else if (src e ∈ Y ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ Y) then 1 else 0

/-- The invariant of the construction on the processed vertex set `U`. -/
structure Inv [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (U : Finset V)
    (h : E → ZMod 2) : Prop where
  supp : ∀ e, h e ≠ 0 → src e ∈ U ∧ tgt e ∈ U
  even : ∀ v, bd src tgt h v = 0
  route : ∀ b : V → ZMod 3, (∀ v, v ∉ U → b v = 0) → ∑ v, b v = 0 →
    ∃ g : E → ZMod 3, (∀ e, g e ≠ 0 → src e ∈ U ∧ tgt e ∈ U) ∧ (∀ v, bd src tgt g v = b v) ∧
      ∀ e, src e ∈ U → tgt e ∈ U → h e = 0 → g e ≠ 0

theorem inv_base [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (v0 : V) : Inv src tgt {v0} (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact absurd rfl he
  · intro v
    simp [bd]
  · intro b hb hsum
    have hb0 : ∀ v, b v = 0 := by
      intro v
      by_cases hv : v = v0
      · have h1 : ∑ w, b w = b v0 :=
          Finset.sum_eq_single v0 (fun w _ hw => hb w (by simpa using hw))
            (fun h => absurd (Finset.mem_univ v0) h)
        rw [hv, ← h1, hsum]
      · exact hb v (by simpa using hv)
    refine ⟨fun e => if src e = v0 ∧ tgt e = v0 then 1 else 0, ?_, ?_, ?_⟩
    · intro e he
      by_cases hc : src e = v0 ∧ tgt e = v0
      · simp [hc.1, hc.2]
      · exact absurd (if_neg hc) he
    · intro v
      rw [hb0 v]
      unfold bd
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases hc : src e = v0 ∧ tgt e = v0
      · simp [hc.1, hc.2]
      · simp [hc]
    · intro e h1 h2 _
      rw [Finset.mem_singleton] at h1 h2
      simp [h1, h2]

theorem inv_step [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (U Y : Finset V) (h hT : E → ZMod 2)
    (hI : Inv src tgt U h) (hdisj : ∀ v, v ∈ Y → v ∉ U)
    (hTs : ∀ e, hT e ≠ 0 → src e ∈ Y ∧ tgt e ∈ Y)
    (hTe : ∀ v, bd src tgt hT v = 0)
    (hTr : ∀ b : V → ZMod 3, (∀ v, v ∉ Y → b v = 0) → ∑ v, b v = 0 →
      ∃ g : E → ZMod 3, (∀ e, hT e = 0 → g e = 0) ∧ ∀ v, bd src tgt g v = b v)
    (f1 f2 : E) (hf : f1 ≠ f2)
    (hf1 : (src f1 ∈ Y ∧ tgt f1 ∈ U) ∨ (src f1 ∈ U ∧ tgt f1 ∈ Y))
    (hf2 : (src f2 ∈ Y ∧ tgt f2 ∈ U) ∨ (src f2 ∈ U ∧ tgt f2 ∈ Y)) :
    Inv src tgt (U ∪ Y) (fun e => h e + hT e) := by
  classical
  have hdisj' : ∀ v, v ∈ U → v ∉ Y := fun v hU hY => hdisj v hY hU
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    by_cases h0 : h e = 0
    · have h1 : hT e ≠ 0 := by
        intro h1
        apply he
        show h e + hT e = 0
        rw [h0, h1]
        simp
      obtain ⟨p, q⟩ := hTs e h1
      exact ⟨Finset.mem_union_right _ p, Finset.mem_union_right _ q⟩
    · obtain ⟨p, q⟩ := hI.supp e h0
      exact ⟨Finset.mem_union_left _ p, Finset.mem_union_left _ q⟩
  · intro v
    rw [bd_add, hI.even v, hTe v]
    simp
  · intro b hb hsum
    have hs : ∀ f0 : E, ((src f0 ∈ Y ∧ tgt f0 ∈ U) ∨ (src f0 ∈ U ∧ tgt f0 ∈ Y)) →
        ∃ s : ZMod 3, (s = 1 ∨ s = -1) ∧
          ∀ a : ZMod 3, ∑ v ∈ Y, bd src tgt (sgl f0 a) v = a * s := by
      intro f0 hf0
      rcases hf0 with ⟨p, q⟩ | ⟨p, q⟩
      · refine ⟨1, Or.inl rfl, fun a => ?_⟩
        rw [sum_bd_sgl, if_pos p, if_neg (hdisj' _ q)]
        ring
      · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
        rw [sum_bd_sgl, if_neg (hdisj' _ p), if_pos q]
        ring
    obtain ⟨s1, hs1, hs1'⟩ := hs f1 hf1
    obtain ⟨s2, hs2, hs2'⟩ := hs f2 hf2
    obtain ⟨α, β, hα, hβ, hαβ⟩ := zmod3_solve s1 s2
      (∑ v ∈ Y, b v - ∑ v ∈ Y, bd src tgt (gA src tgt U Y hT) v) hs1 hs2
    obtain ⟨g0, hg0def⟩ : ∃ g0 : E → ZMod 3,
        g0 = fun e => (gA src tgt U Y hT e + sgl f1 α e) + sgl f2 β e := ⟨_, rfl⟩
    have hg0e : ∀ e, g0 e = gA src tgt U Y hT e + sgl f1 α e + sgl f2 β e := by
      intro e
      rw [hg0def]
    have hbd0 : ∀ v, bd src tgt g0 v = bd src tgt (gA src tgt U Y hT) v +
        bd src tgt (sgl f1 α) v + bd src tgt (sgl f2 β) v := by
      intro v
      rw [hg0def, bd_add, bd_add]
    have hg0Y : ∑ v ∈ Y, bd src tgt g0 v = ∑ v ∈ Y, b v := by
      simp only [hbd0]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1', hs2']
      linear_combination hαβ
    have hsupp0 : ∀ e, g0 e ≠ 0 → (src e ∈ U ∨ src e ∈ Y) ∧ (tgt e ∈ U ∨ tgt e ∈ Y) := by
      intro e he
      by_cases hYY : src e ∈ Y ∧ tgt e ∈ Y
      · exact ⟨Or.inr hYY.1, Or.inr hYY.2⟩
      · by_cases hbt : (src e ∈ Y ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ Y)
        · rcases hbt with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨Or.inr p, Or.inl q⟩
          · exact ⟨Or.inl p, Or.inr q⟩
        · exfalso
          apply he
          have e1 : e ≠ f1 := fun hh => hbt (by rw [hh]; exact hf1)
          have e2 : e ≠ f2 := fun hh => hbt (by rw [hh]; exact hf2)
          rw [hg0e, sgl_ne e1, sgl_ne e2]
          unfold gA
          rw [if_neg hYY, if_neg hbt]
          simp
    have hbd0off : ∀ v, v ∉ U → v ∉ Y → bd src tgt g0 v = 0 := by
      intro v hvU hvY
      refine bd_off src tgt g0 v fun e he => ?_
      obtain ⟨p, q⟩ := hsupp0 e he
      constructor
      · intro hh
        rw [hh] at p
        rcases p with p | p
        · exact hvU p
        · exact hvY p
      · intro hh
        rw [hh] at q
        rcases q with q | q
        · exact hvU q
        · exact hvY q
    have hbU : ∑ v ∈ U, b v + ∑ v ∈ Y, b v = 0 :=
      (sum_split U Y hdisj b
        (fun v h1 h2 => hb v (fun hm => (Finset.mem_union.mp hm).elim h1 h2))).symm.trans hsum
    have hgU : ∑ v ∈ U, bd src tgt g0 v + ∑ v ∈ Y, bd src tgt g0 v = 0 :=
      (sum_split U Y hdisj (bd src tgt g0) hbd0off).symm.trans (bd_sum_univ src tgt g0)
    obtain ⟨gT, hgT0, hgTb⟩ := hTr (fun v => if v ∈ Y then b v - bd src tgt g0 v else 0)
      (fun v hv => if_neg hv)
      (by
        show ∑ v, (if v ∈ Y then b v - bd src tgt g0 v else 0) = 0
        rw [Finset.sum_ite_mem_eq, Finset.sum_sub_distrib, hg0Y]
        simp)
    obtain ⟨gU, hgUs, hgUb, hgUnz⟩ := hI.route
      (fun v => if v ∈ U then b v - bd src tgt g0 v else 0)
      (fun v hv => if_neg hv)
      (by
        show ∑ v, (if v ∈ U then b v - bd src tgt g0 v else 0) = 0
        rw [Finset.sum_ite_mem_eq, Finset.sum_sub_distrib]
        have e1 : ∑ v ∈ U, b v = - ∑ v ∈ Y, b v := eq_neg_of_add_eq_zero_left hbU
        have e2 : ∑ v ∈ U, bd src tgt g0 v = - ∑ v ∈ Y, bd src tgt g0 v :=
          eq_neg_of_add_eq_zero_left hgU
        rw [e1, e2, hg0Y]
        simp)
    refine ⟨fun e => g0 e + gT e + gU e, ?_, ?_, ?_⟩
    · intro e he
      by_cases h0 : g0 e = 0
      · by_cases h1 : gT e = 0
        · have h2 : gU e ≠ 0 := by
            intro h2
            apply he
            show g0 e + gT e + gU e = 0
            rw [h0, h1, h2]
            simp
          obtain ⟨p, q⟩ := hgUs e h2
          exact ⟨Finset.mem_union_left _ p, Finset.mem_union_left _ q⟩
        · obtain ⟨p, q⟩ := hTs e (fun hz => h1 (hgT0 e hz))
          exact ⟨Finset.mem_union_right _ p, Finset.mem_union_right _ q⟩
      · obtain ⟨p, q⟩ := hsupp0 e h0
        exact ⟨Finset.mem_union.mpr p, Finset.mem_union.mpr q⟩
    · intro v
      have e1 : bd src tgt (fun e => g0 e + gT e + gU e) v =
          bd src tgt g0 v + bd src tgt gT v + bd src tgt gU v := by
        rw [bd_add, bd_add]
      rw [e1, hgTb v, hgUb v]
      show bd src tgt g0 v + (if v ∈ Y then b v - bd src tgt g0 v else 0) +
        (if v ∈ U then b v - bd src tgt g0 v else 0) = b v
      by_cases hvU : v ∈ U
      · have hvY : v ∉ Y := hdisj' v hvU
        rw [if_neg hvY, if_pos hvU]
        ring
      · by_cases hvY : v ∈ Y
        · rw [if_pos hvY, if_neg hvU]
          ring
        · rw [if_neg hvY, if_neg hvU, hbd0off v hvU hvY,
            hb v (fun hm => (Finset.mem_union.mp hm).elim hvU hvY)]
          ring
    · intro e hsU htU hz
      have hz' : h e + hT e = 0 := hz
      show g0 e + gT e + gU e ≠ 0
      rw [Finset.mem_union] at hsU htU
      have hnotU : ¬(src e ∈ U ∧ tgt e ∈ U) → h e = 0 := fun hn => by
        by_contra hh
        exact hn (hI.supp e hh)
      have hnotY : ¬(src e ∈ Y ∧ tgt e ∈ Y) → hT e = 0 := fun hn => by
        by_contra hh
        exact hn (hTs e hh)
      have hgUz : ¬(src e ∈ U ∧ tgt e ∈ U) → gU e = 0 := fun hn => by
        by_contra hh
        exact hn (hgUs e hh)
      by_cases hUU : src e ∈ U ∧ tgt e ∈ U
      · have hnY : ¬(src e ∈ Y ∧ tgt e ∈ Y) := fun hc => hdisj' _ hUU.1 hc.1
        have hT0 : hT e = 0 := hnotY hnY
        have hh0 : h e = 0 := by
          rw [hT0] at hz'
          simpa using hz'
        have hnb : ¬((src e ∈ Y ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ Y)) := by
          rintro (⟨p, _⟩ | ⟨_, q⟩)
          · exact hdisj' _ hUU.1 p
          · exact hdisj' _ hUU.2 q
        have e1 : e ≠ f1 := fun hh => hnb (by rw [hh]; exact hf1)
        have e2 : e ≠ f2 := fun hh => hnb (by rw [hh]; exact hf2)
        have hg00 : g0 e = 0 := by
          rw [hg0e, sgl_ne e1, sgl_ne e2]
          unfold gA
          rw [if_neg hnY, if_neg hnb]
          simp
        rw [hg00, hgT0 e hT0]
        simpa using hgUnz e hUU.1 hUU.2 hh0
      · have hh0 : h e = 0 := hnotU hUU
        have hT0 : hT e = 0 := by
          rw [hh0] at hz'
          simpa using hz'
        have hgU0 : gU e = 0 := hgUz hUU
        rw [hgT0 e hT0, hgU0]
        by_cases hYY : src e ∈ Y ∧ tgt e ∈ Y
        · have hnb : ¬((src e ∈ Y ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ Y)) := by
            rintro (⟨_, q⟩ | ⟨p, _⟩)
            · exact hdisj _ hYY.2 q
            · exact hdisj _ hYY.1 p
          have e1 : e ≠ f1 := fun hh => hnb (by rw [hh]; exact hf1)
          have e2 : e ≠ f2 := fun hh => hnb (by rw [hh]; exact hf2)
          have hg01 : g0 e = 1 := by
            rw [hg0e, sgl_ne e1, sgl_ne e2]
            unfold gA
            rw [if_pos hYY, if_pos hT0]
            simp
          rw [hg01]
          decide
        · have hbt : (src e ∈ Y ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ Y) := by
            rcases hsU with p | p <;> rcases htU with q | q
            · exact absurd ⟨p, q⟩ hUU
            · exact Or.inr ⟨p, q⟩
            · exact Or.inl ⟨p, q⟩
            · exact absurd ⟨p, q⟩ hYY
          have hgA1 : gA src tgt U Y hT e = 1 := by
            unfold gA
            rw [if_neg hYY, if_pos hbt]
          rw [hg0e, hgA1]
          by_cases c1 : e = f1
          · have c2 : e ≠ f2 := fun hh => hf (c1.symm.trans hh)
            rw [sgl_ne c2, c1, sgl_self]
            intro hcon
            exact hα (by linear_combination hcon)
          · rw [sgl_ne c1]
            by_cases c2 : e = f2
            · rw [c2, sgl_self]
              intro hcon
              exact hβ (by linear_combination hcon)
            · rw [sgl_ne c2]
              decide

/-- The edge `e` joins `X` to the part of the graph outside `U ∪ X`. -/
abbrev outer (src tgt : E → V) (U X : Finset V) (e : E) : Prop :=
  (src e ∈ X ∧ tgt e ∉ X ∧ tgt e ∉ U) ∨ (tgt e ∈ X ∧ src e ∉ X ∧ src e ∉ U)

theorem bd_restrict [Fintype V] [DecidableEq V] [Fintype E] {R : Type} [CommRing R] (src tgt : E → V) (k : E → R) (Y : Finset V)
    (hk : ∀ e, k e ≠ 0 → (src e ∈ Y ↔ tgt e ∈ Y)) (v : V) :
    bd src tgt (fun e => if src e ∈ Y then k e else 0) v =
      if v ∈ Y then bd src tgt k v else 0 := by
  unfold bd
  by_cases hv : v ∈ Y
  · rw [if_pos hv]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h0 : k e = 0
    · simp [h0]
    · have hiff := hk e h0
      by_cases p : src e = v
      · by_cases q : tgt e = v
        · simp [p, q, hv]
        · simp [p, q, hv]
      · by_cases q : tgt e = v
        · have ht : tgt e ∈ Y := by
            rw [q]
            exact hv
          have hs : src e ∈ Y := hiff.mpr ht
          simp [p, q, hs]
        · simp [p, q]
  · rw [if_neg hv]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases h0 : k e = 0
    · simp [h0]
    · have hiff := hk e h0
      by_cases p : src e = v
      · have hs : src e ∉ Y := by
          rw [p]
          exact hv
        simp [hs]
      · by_cases q : tgt e = v
        · have ht : tgt e ∉ Y := by
            rw [q]
            exact hv
          have hs : src e ∉ Y := fun hh => ht (hiff.mp hh)
          simp [hs]
        · simp [p, q]

theorem exists_blob [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (h3c : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 ≤ (Finset.univ.filter (fun e => crosses src tgt X e)).card)
    (U : Finset V) (hU : U.Nonempty) (hU' : U ≠ Finset.univ) :
    ∃ (Y : Finset V) (hT : E → ZMod 2) (f1 f2 : E), Y.Nonempty ∧ (∀ v, v ∈ Y → v ∉ U) ∧
      (∀ e, hT e ≠ 0 → src e ∈ Y ∧ tgt e ∈ Y) ∧ (∀ v, bd src tgt hT v = 0) ∧
      (∀ X : Finset V, (∃ y ∈ Y, y ∈ X) → (∃ y ∈ Y, y ∉ X) →
        ∃ e, hT e ≠ 0 ∧ crosses src tgt X e) ∧
      f1 ≠ f2 ∧ ((src f1 ∈ Y ∧ tgt f1 ∈ U) ∨ (src f1 ∈ U ∧ tgt f1 ∈ Y)) ∧
      ((src f2 ∈ Y ∧ tgt f2 ∈ U) ∨ (src f2 ∈ U ∧ tgt f2 ∈ Y)) := by
  classical
  -- a minimal set outside `U` with at most one edge to the rest
  have hcand : (Finset.univ.filter (fun X : Finset V => X ⊆ Uᶜ ∧ X.Nonempty ∧
      (Finset.univ.filter (fun e => outer src tgt U X e)).card ≤ 1)).Nonempty := by
    refine ⟨Uᶜ, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.Subset.refl _, ?_, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hne
      exact hU' hne
    · have hemp : Finset.univ.filter (fun e => outer src tgt U Uᶜ e) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e _ he
        rcases he with ⟨_, q, r⟩ | ⟨_, q, r⟩
        · exact q (Finset.mem_compl.mpr r)
        · exact q (Finset.mem_compl.mpr r)
      rw [hemp]
      simp
  obtain ⟨X, hXmem, hXmin⟩ := Finset.exists_min_image _ Finset.card hcand
  rw [Finset.mem_filter] at hXmem
  obtain ⟨-, hXsub, hXne, hXout⟩ := hXmem
  have hXU : ∀ v, v ∈ X → v ∉ U := fun v hv => Finset.mem_compl.mp (hXsub hv)
  have hmin : ∀ X' : Finset V, X' ⊆ X → X'.Nonempty → X'.card < X.card →
      2 ≤ (Finset.univ.filter (fun e => outer src tgt U X' e)).card := by
    intro X' hsub hne hlt
    by_contra hcon
    have hmem : X' ∈ Finset.univ.filter (fun X : Finset V => X ⊆ Uᶜ ∧ X.Nonempty ∧
        (Finset.univ.filter (fun e => outer src tgt U X e)).card ≤ 1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hsub.trans hXsub, hne, by omega⟩
    have := hXmin X' hmem
    omega
  -- two edges from `X` to `U`
  have hXuniv : X ≠ Finset.univ := by
    obtain ⟨u, hu⟩ := hU
    intro hh
    exact hXU u (by rw [hh]; exact Finset.mem_univ u) hu
  have h3 := h3c X hXne hXuniv
  have hsubset : Finset.univ.filter (fun e => crosses src tgt X e) ⊆
      Finset.univ.filter (fun e => outer src tgt U X e) ∪
        Finset.univ.filter (fun e => (src e ∈ X ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ X)) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases he.2 with ⟨p, q⟩ | ⟨p, q⟩
    · by_cases hu : tgt e ∈ U
      · exact Or.inr ⟨Finset.mem_univ _, Or.inl ⟨p, hu⟩⟩
      · exact Or.inl ⟨Finset.mem_univ _, Or.inl ⟨p, q, hu⟩⟩
    · by_cases hu : src e ∈ U
      · exact Or.inr ⟨Finset.mem_univ _, Or.inr ⟨hu, p⟩⟩
      · exact Or.inl ⟨Finset.mem_univ _, Or.inr ⟨p, q, hu⟩⟩
  have hBU : 1 < (Finset.univ.filter
      (fun e => (src e ∈ X ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ X))).card := by
    have h4 := Finset.card_le_card hsubset
    have h5 := Finset.card_union_le (Finset.univ.filter (fun e => outer src tgt U X e))
      (Finset.univ.filter (fun e => (src e ∈ X ∧ tgt e ∈ U) ∨ (src e ∈ U ∧ tgt e ∈ X)))
    omega
  obtain ⟨f1, hf1m, f2, hf2m, hf12⟩ := Finset.one_lt_card.mp hBU
  rw [Finset.mem_filter] at hf1m hf2m
  have hend : ∀ f0 : E, ((src f0 ∈ X ∧ tgt f0 ∈ U) ∨ (src f0 ∈ U ∧ tgt f0 ∈ X)) →
      ∃ x ∈ X, (src f0 = x ∧ tgt f0 ∈ U) ∨ (src f0 ∈ U ∧ tgt f0 = x) := by
    intro f0 hh
    rcases hh with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨src f0, p, Or.inl ⟨rfl, q⟩⟩
    · exact ⟨tgt f0, q, Or.inr ⟨p, rfl⟩⟩
  obtain ⟨x1, hx1, hx1f⟩ := hend f1 hf1m.2
  obtain ⟨x2, hx2, hx2f⟩ := hend f2 hf2m.2
  -- the graph induced on `X` has no cut with fewer than two edges
  have hX2 : ∀ Z : Finset V, (∃ x ∈ X, x ∈ Z) → (∃ x ∈ X, x ∉ Z) →
      2 ≤ (Finset.univ.filter
        (fun e => (src e ∈ X ∧ tgt e ∈ X) ∧ crosses src tgt Z e)).card := by
    intro Z ⟨xa, hxa, hxaZ⟩ ⟨xb, hxb, hxbZ⟩
    have hA := hmin (X.filter (fun v => v ∈ Z)) (Finset.filter_subset _ _)
      ⟨xa, Finset.mem_filter.mpr ⟨hxa, hxaZ⟩⟩
      (Finset.card_lt_card ⟨Finset.filter_subset _ _,
        fun hsup => hxbZ (Finset.mem_filter.mp (hsup hxb)).2⟩)
    have hB := hmin (X.filter (fun v => v ∉ Z)) (Finset.filter_subset _ _)
      ⟨xb, Finset.mem_filter.mpr ⟨hxb, hxbZ⟩⟩
      (Finset.card_lt_card ⟨Finset.filter_subset _ _,
        fun hsup => (Finset.mem_filter.mp (hsup hxa)).2 hxaZ⟩)
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun e => outer src tgt U X e))
      (fun e => (src e ∈ X ∧ src e ∈ Z) ∨ (tgt e ∈ X ∧ tgt e ∈ Z))
    have hA' : Finset.univ.filter (fun e => outer src tgt U (X.filter (fun v => v ∈ Z)) e) ⊆
        Finset.univ.filter (fun e => (src e ∈ X ∧ tgt e ∈ X) ∧ crosses src tgt Z e) ∪
          (Finset.univ.filter (fun e => outer src tgt U X e)).filter
            (fun e => (src e ∈ X ∧ src e ∈ Z) ∨ (tgt e ∈ X ∧ tgt e ∈ Z)) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      rcases he.2 with ⟨p, q, r⟩ | ⟨p, q, r⟩
      · rw [Finset.mem_filter] at p q
        by_cases ht : tgt e ∈ X
        · have htZ : tgt e ∉ Z := fun hz => q ⟨ht, hz⟩
          exact Or.inl ⟨Finset.mem_univ _, ⟨p.1, ht⟩, Or.inl ⟨p.2, htZ⟩⟩
        · exact Or.inr ⟨⟨Finset.mem_univ _, Or.inl ⟨p.1, ht, r⟩⟩, Or.inl p⟩
      · rw [Finset.mem_filter] at p q
        by_cases hs : src e ∈ X
        · have hsZ : src e ∉ Z := fun hz => q ⟨hs, hz⟩
          exact Or.inl ⟨Finset.mem_univ _, ⟨hs, p.1⟩, Or.inr ⟨p.2, hsZ⟩⟩
        · exact Or.inr ⟨⟨Finset.mem_univ _, Or.inr ⟨p.1, hs, r⟩⟩, Or.inr p⟩
    have hB' : Finset.univ.filter (fun e => outer src tgt U (X.filter (fun v => v ∉ Z)) e) ⊆
        Finset.univ.filter (fun e => (src e ∈ X ∧ tgt e ∈ X) ∧ crosses src tgt Z e) ∪
          (Finset.univ.filter (fun e => outer src tgt U X e)).filter
            (fun e => ¬((src e ∈ X ∧ src e ∈ Z) ∨ (tgt e ∈ X ∧ tgt e ∈ Z))) := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      rcases he.2 with ⟨p, q, r⟩ | ⟨p, q, r⟩
      · rw [Finset.mem_filter] at p q
        by_cases ht : tgt e ∈ X
        · have htZ : tgt e ∈ Z := by
            by_contra hz
            exact q ⟨ht, hz⟩
          exact Or.inl ⟨Finset.mem_univ _, ⟨p.1, ht⟩, Or.inr ⟨htZ, p.2⟩⟩
        · refine Or.inr ⟨⟨Finset.mem_univ _, Or.inl ⟨p.1, ht, r⟩⟩, ?_⟩
          rintro (⟨_, hz⟩ | ⟨hx, _⟩)
          · exact p.2 hz
          · exact ht hx
      · rw [Finset.mem_filter] at p q
        by_cases hs : src e ∈ X
        · have hsZ : src e ∈ Z := by
            by_contra hz
            exact q ⟨hs, hz⟩
          exact Or.inl ⟨Finset.mem_univ _, ⟨hs, p.1⟩, Or.inl ⟨hsZ, p.2⟩⟩
        · refine Or.inr ⟨⟨Finset.mem_univ _, Or.inr ⟨p.1, hs, r⟩⟩, ?_⟩
          rintro (⟨hx, _⟩ | ⟨_, hz⟩)
          · exact hs hx
          · exact p.2 hz
    have c1 := (Finset.card_le_card hA').trans (Finset.card_union_le _ _)
    have c2 := (Finset.card_le_card hB').trans (Finset.card_union_le _ _)
    omega
  -- two units of flow from `x1` to `x2` inside `X`
  have hbsum : ∑ v, ((if v = x1 then (2 : ℤ) else 0) - (if v = x2 then 2 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp
  have g1 : ∀ e : E, (if src e ∈ X ∧ tgt e ∈ X then (-1 : ℤ) else 0) ≤
      (if src e ∈ X ∧ tgt e ∈ X then 1 else 0) := by
    intro e
    split_ifs <;> norm_num
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∑ e : E, ((if src e ∈ X ∧ tgt e ∈ X then (1 : ℤ) else 0) -
      (if src e ∈ X ∧ tgt e ∈ X then (-1 : ℤ) else 0)) ≤ (n : ℤ) :=
    ⟨(∑ e : E, ((if src e ∈ X ∧ tgt e ∈ X then (1 : ℤ) else 0) -
      (if src e ∈ X ∧ tgt e ∈ X then (-1 : ℤ) else 0))).toNat, Int.self_le_toNat _⟩
  have g3 : ∀ Z : Finset V,
      ∑ v ∈ Z, ((if v = x1 then (2 : ℤ) else 0) - (if v = x2 then 2 else 0)) ≤
      ∑ e, tm src tgt Z (if src e ∈ X ∧ tgt e ∈ X then -1 else 0)
        (if src e ∈ X ∧ tgt e ∈ X then 1 else 0) e := by
    intro Z
    have hL : ∑ v ∈ Z, ((if v = x1 then (2 : ℤ) else 0) - (if v = x2 then 2 else 0)) =
        (if x1 ∈ Z then 2 else 0) - (if x2 ∈ Z then 2 else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hpt : ∀ e ∈ (Finset.univ : Finset E),
        tm src tgt Z (if src e ∈ X ∧ tgt e ∈ X then -1 else 0)
          (if src e ∈ X ∧ tgt e ∈ X then 1 else 0) e =
        if ((src e ∈ X ∧ tgt e ∈ X) ∧ crosses src tgt Z e) then (1 : ℤ) else 0 := by
      intro e _
      unfold tm
      by_cases hw : src e ∈ X ∧ tgt e ∈ X
      · simp only [if_pos hw]
        by_cases p : src e ∈ Z <;> by_cases q : tgt e ∈ Z <;> simp [hw, p, q, crosses]
      · simp only [if_neg hw]
        have hno : ¬((src e ∈ X ∧ tgt e ∈ X) ∧ crosses src tgt Z e) := fun hh => hw hh.1
        rw [if_neg hno]
        simp
    obtain ⟨k, hk, hk2⟩ : ∃ k : ℕ,
        ∑ e, tm src tgt Z (if src e ∈ X ∧ tgt e ∈ X then -1 else 0)
          (if src e ∈ X ∧ tgt e ∈ X then 1 else 0) e = (k : ℤ) ∧
        (x1 ∈ Z → x2 ∉ Z → 2 ≤ k) := by
      refine ⟨_, ?_, fun c1 c2 => hX2 Z ⟨x1, hx1, c1⟩ ⟨x2, hx2, c2⟩⟩
      rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
    rw [hL, hk]
    by_cases c1 : x1 ∈ Z
    · by_cases c2 : x2 ∈ Z
      · rw [if_pos c1, if_pos c2]
        omega
      · have := hk2 c1 c2
        rw [if_pos c1, if_neg c2]
        omega
    · rw [if_neg c1]
      split_ifs <;> omega
  obtain ⟨f, hf, hfb⟩ := hoffman src tgt
    (fun v => (if v = x1 then (2 : ℤ) else 0) - (if v = x2 then 2 else 0)) hbsum n
    (fun e => if src e ∈ X ∧ tgt e ∈ X then -1 else 0)
    (fun e => if src e ∈ X ∧ tgt e ∈ X then 1 else 0) g1 hn g3
  have hfX : ∀ e, f e ≠ 0 → src e ∈ X ∧ tgt e ∈ X := by
    intro e he
    by_contra hw
    have hh := hf e
    rw [if_neg hw, if_neg hw] at hh
    exact he (le_antisymm hh.2 hh.1)
  have hf01 : ∀ e, f e = 0 ∨ f e = 1 ∨ f e = -1 := by
    intro e
    have hh := hf e
    split_ifs at hh <;> omega
  have hcast : ∀ e, ((f e : ℤ) : ZMod 2) ≠ 0 ↔ f e ≠ 0 := by
    intro e
    rcases hf01 e with hh | hh | hh <;> rw [hh] <;> simp
  -- the part of the support of `f` attached to `x1`
  obtain ⟨Y, hYdef⟩ : ∃ Y : Finset V, Y = Finset.univ.filter (fun v => ∀ Z : Finset V,
      x1 ∈ Z → (∀ e, f e ≠ 0 → (src e ∈ Z ↔ tgt e ∈ Z)) → v ∈ Z) := ⟨_, rfl⟩
  have hYmem : ∀ v, v ∈ Y ↔ ∀ Z : Finset V,
      x1 ∈ Z → (∀ e, f e ≠ 0 → (src e ∈ Z ↔ tgt e ∈ Z)) → v ∈ Z := by
    intro v
    rw [hYdef, Finset.mem_filter]
    exact ⟨fun hh => hh.2, fun hh => ⟨Finset.mem_univ _, hh⟩⟩
  have hx1Y : x1 ∈ Y := (hYmem x1).mpr (fun Z hz _ => hz)
  have hYcl : ∀ e, f e ≠ 0 → (src e ∈ Y ↔ tgt e ∈ Y) := by
    intro e he
    constructor
    · intro hs
      rw [hYmem] at hs ⊢
      intro Z hz hcl
      exact (hcl e he).mp (hs Z hz hcl)
    · intro ht
      rw [hYmem] at ht ⊢
      intro Z hz hcl
      exact (hcl e he).mpr (ht Z hz hcl)
  have hYX : ∀ v, v ∈ Y → v ∈ X := fun v hv =>
    (hYmem v).mp hv X hx1 (fun e he => ⟨fun _ => (hfX e he).2, fun _ => (hfX e he).1⟩)
  have hx2Y : x2 ∈ Y := by
    rw [hYmem]
    intro Z hz hcl
    by_contra hx2Z
    have h1 : ∑ v ∈ Z, bd src tgt f v = 0 := by
      rw [sum_bd]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : f e = 0
      · simp [he]
      · have hiff := hcl e he
        by_cases p : src e ∈ Z
        · rw [if_pos p, if_pos (hiff.mp p)]
          ring
        · rw [if_neg p, if_neg (fun q => p (hiff.mpr q))]
          ring
    have h2 : ∑ v ∈ Z, bd src tgt f v = 2 := by
      simp only [hfb]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hz,
        if_neg hx2Z]
      ring
    omega
  have hT_ne : ∀ e, f e ≠ 0 → src e ∈ Y →
      (if src e ∈ Y then ((f e : ℤ) : ZMod 2) else 0) ≠ 0 := by
    intro e he hs
    rw [if_pos hs]
    exact (hcast e).mpr he
  refine ⟨Y, fun e => if src e ∈ Y then ((f e : ℤ) : ZMod 2) else 0, f1, f2, ⟨x1, hx1Y⟩,
    fun v hv => hXU v (hYX v hv), ?_, ?_, ?_, hf12, ?_, ?_⟩
  · intro e he
    by_cases hs : src e ∈ Y
    · have he' : ((f e : ℤ) : ZMod 2) ≠ 0 := by
        intro h0
        apply he
        show (if src e ∈ Y then ((f e : ℤ) : ZMod 2) else 0) = 0
        rw [if_pos hs, h0]
      exact ⟨hs, (hYcl e ((hcast e).mp he')).mp hs⟩
    · exfalso
      apply he
      show (if src e ∈ Y then ((f e : ℤ) : ZMod 2) else 0) = 0
      rw [if_neg hs]
  · intro v
    have hk : ∀ e, ((f e : ℤ) : ZMod 2) ≠ 0 → (src e ∈ Y ↔ tgt e ∈ Y) :=
      fun e he => hYcl e ((hcast e).mp he)
    rw [bd_restrict src tgt (fun e => ((f e : ℤ) : ZMod 2)) Y hk v]
    by_cases hv : v ∈ Y
    · rw [if_pos hv, ← bd_cast, hfb v, ZMod.intCast_zmod_eq_zero_iff_dvd]
      split_ifs <;> norm_num
    · rw [if_neg hv]
  · intro Z ⟨y, hyY, hyZ⟩ ⟨y', hy'Y, hy'Z⟩
    by_contra hcon
    have hkey : ∀ Z' : Finset V, x1 ∈ Z' →
        (∀ e, f e ≠ 0 → src e ∈ Y → ¬ crosses src tgt Z' e) → ∀ w ∈ Y, w ∈ Z' := by
      intro Z' hx hnc w hw
      have hcl : ∀ e, f e ≠ 0 → (src e ∈ Y ∩ Z' ↔ tgt e ∈ Y ∩ Z') := by
        intro e he
        constructor
        · intro hs
          rw [Finset.mem_inter] at hs ⊢
          have ht := (hYcl e he).mp hs.1
          refine ⟨ht, ?_⟩
          by_contra htZ
          exact hnc e he hs.1 (Or.inl ⟨hs.2, htZ⟩)
        · intro ht
          rw [Finset.mem_inter] at ht ⊢
          have hs := (hYcl e he).mpr ht.1
          refine ⟨hs, ?_⟩
          by_contra hsZ
          exact hnc e he hs (Or.inr ⟨ht.2, hsZ⟩)
      have hw' := (hYmem w).mp hw (Y ∩ Z') (Finset.mem_inter.mpr ⟨hx1Y, hx⟩) hcl
      exact (Finset.mem_inter.mp hw').2
    have hcompl : ∀ e, crosses src tgt Zᶜ e → crosses src tgt Z e := by
      intro e hc
      rcases hc with ⟨p, q⟩ | ⟨p, q⟩
      · rw [Finset.mem_compl] at p q
        exact Or.inr ⟨not_not.mp q, p⟩
      · rw [Finset.mem_compl] at p q
        exact Or.inl ⟨not_not.mp q, p⟩
    by_cases hxZ : x1 ∈ Z
    · exact hy'Z (hkey Z hxZ (fun e he hs hc => hcon ⟨e, hT_ne e he hs, hc⟩) y' hy'Y)
    · have hy := hkey Zᶜ (Finset.mem_compl.mpr hxZ)
        (fun e he hs hc => hcon ⟨e, hT_ne e he hs, hcompl e hc⟩) y hyY
      exact (Finset.mem_compl.mp hy) hyZ
  · rcases hx1f with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨by rw [p]; exact hx1Y, q⟩
    · exact Or.inr ⟨p, by rw [q]; exact hx1Y⟩
  · rcases hx2f with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inl ⟨by rw [p]; exact hx2Y, q⟩
    · exact Or.inr ⟨p, by rw [q]; exact hx2Y⟩

theorem inv_univ [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (h3c : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 ≤ (Finset.univ.filter (fun e => crosses src tgt X e)).card)
    (v0 : V) : ∃ h : E → ZMod 2, Inv src tgt Finset.univ h := by
  have main : ∀ n : ℕ, ∀ (U : Finset V) (h : E → ZMod 2), Inv src tgt U h → U.Nonempty →
      (Uᶜ).card ≤ n → ∃ h' : E → ZMod 2, Inv src tgt Finset.univ h' := by
    intro n
    induction n with
    | zero =>
      intro U h hI _ hc
      have hU : U = Finset.univ := by
        rw [← Finset.compl_eq_empty_iff, ← Finset.card_eq_zero]
        omega
      rw [hU] at hI
      exact ⟨h, hI⟩
    | succ n ih =>
      intro U h hI hU hc
      by_cases hUu : U = Finset.univ
      · rw [hUu] at hI
        exact ⟨h, hI⟩
      · obtain ⟨Y, hT, f1, f2, hYne, hdisj, hTs, hTe, hconn, hf, hf1, hf2⟩ :=
          exists_blob src tgt h3c U hU hUu
        have hI' := inv_step src tgt U Y h hT hI hdisj hTs hTe
          (fun b hb hs => route_of_conn src tgt Y hT hYne hconn b hb hs) f1 f2 hf hf1 hf2
        refine ih (U ∪ Y) _ hI' (hU.mono Finset.subset_union_left) ?_
        have hss : (U ∪ Y)ᶜ ⊂ Uᶜ := by
          refine ⟨fun v hv => ?_, fun hsup => ?_⟩
          · rw [Finset.mem_compl] at hv ⊢
            exact fun hvU => hv (Finset.mem_union_left _ hvU)
          · obtain ⟨y, hy⟩ := hYne
            have hy' := hsup (Finset.mem_compl.mpr (hdisj y hy))
            rw [Finset.mem_compl] at hy'
            exact hy' (Finset.mem_union_right _ hy)
        have hlt := Finset.card_lt_card hss
        omega
  exact main _ {v0} _ (inv_base src tgt v0) ⟨v0, Finset.mem_singleton_self v0⟩ le_rfl

theorem three_conn_six [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (h3c : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 ≤ (Finset.univ.filter (fun e => crosses src tgt X e)).card)
    (v0 : V) : ∃ ψ : E → ℤ, (∀ v, bd src tgt ψ v = 0) ∧ ∀ e, ψ e ≠ 0 ∧ |ψ e| < 6 := by
  obtain ⟨h, hI⟩ := inv_univ src tgt h3c v0
  obtain ⟨g, -, hgb, hgnz⟩ := hI.route (fun _ => 0) (fun _ _ => rfl) (by simp)
  exact six_of_mod src tgt h g hI.even hgb
    (fun e he => hgnz e (Finset.mem_univ _) (Finset.mem_univ _) he)

/-- Identify the vertex `b` with the vertex `a`. -/
def mergeMap [DecidableEq V] (a b : V) (hab : a ≠ b) (v : V) : {v : V // v ≠ b} :=
  if h : v = b then ⟨a, hab⟩ else ⟨v, h⟩

lemma mergeMap_val [DecidableEq V] (a b : V) (hab : a ≠ b) (v : V) :
    (mergeMap a b hab v).val = if v = b then a else v := by
  unfold mergeMap
  split_ifs <;> rfl

lemma merge_term [DecidableEq V] (a b : V) (hab : a ≠ b) (w v : V) (hv : v ≠ b) (x : ℤ) :
    (if mergeMap a b hab w = ⟨v, hv⟩ then x else 0) =
      (if w = v then x else 0) + (if v = a then (if w = b then x else 0) else 0) := by
  have key : (mergeMap a b hab w = ⟨v, hv⟩) ↔ ((if w = b then a else w) = v) := by
    rw [← mergeMap_val a b hab w]
    exact Subtype.ext_iff
  by_cases hw : w = b
  · have hwv : w ≠ v := fun h => hv (h.symm.trans hw)
    rw [if_pos hw] at key
    rw [if_neg hwv, zero_add, if_pos hw]
    by_cases hva : v = a
    · rw [if_pos hva, if_pos (key.mpr hva.symm)]
    · rw [if_neg hva, if_neg (fun h => hva (key.mp h).symm)]
  · rw [if_neg hw] at key
    rw [if_neg hw]
    by_cases hwv : w = v
    · rw [if_pos hwv, if_pos (key.mpr hwv)]
      simp
    · rw [if_neg hwv, if_neg (fun h => hwv (key.mp h))]
      simp

theorem merge_bd [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (a b : V) (hab : a ≠ b) (f : E → ℤ) (v : V) (hv : v ≠ b) :
    bd (fun e => mergeMap a b hab (src e)) (fun e => mergeMap a b hab (tgt e)) f ⟨v, hv⟩ =
      bd src tgt f v + (if v = a then bd src tgt f b else 0) := by
  unfold bd
  simp only [merge_term]
  by_cases hva : v = a
  · simp only [if_pos hva]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  · simp only [if_neg hva, add_zero]

theorem merge_step [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (a b : V) (hab : a ≠ b)
    (IH : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (src' tgt' : E → V'),
      Fintype.card V' < Fintype.card V →
      (∃ φ : E → ℤ, (∀ v, bd src' tgt' φ v = 0) ∧ ∀ e, φ e ≠ 0) →
      ∃ ψ : E → ℤ, (∀ v, bd src' tgt' ψ v = 0) ∧ ∀ e, ψ e ≠ 0 ∧ |ψ e| < 6)
    (φ : E → ℤ) (hφ0 : ∀ v, bd src tgt φ v = 0) (hφ : ∀ e, φ e ≠ 0) :
    ∃ ψ : E → ℤ, (∀ e, ψ e ≠ 0 ∧ |ψ e| < 6) ∧
      (∀ v, v ≠ a → v ≠ b → bd src tgt ψ v = 0) ∧
      bd src tgt ψ a + bd src tgt ψ b = 0 := by
  have hcard : Fintype.card {v : V // v ≠ b} < Fintype.card V :=
    Fintype.card_subtype_lt (x := b) (fun h => h rfl)
  have hφ' : ∀ v' : {v : V // v ≠ b},
      bd (fun e => mergeMap a b hab (src e)) (fun e => mergeMap a b hab (tgt e)) φ v' = 0 := by
    rintro ⟨v, hv⟩
    rw [merge_bd, hφ0 v, hφ0 b]
    simp
  obtain ⟨ψ, hψ0, hψ⟩ := IH {v : V // v ≠ b} (fun e => mergeMap a b hab (src e))
    (fun e => mergeMap a b hab (tgt e)) hcard ⟨φ, hφ', hφ⟩
  refine ⟨ψ, hψ, ?_, ?_⟩
  · intro v hva hvb
    have h := hψ0 ⟨v, hvb⟩
    rw [merge_bd, if_neg hva, add_zero] at h
    exact h
  · have h := hψ0 ⟨a, hab⟩
    rw [merge_bd, if_pos rfl] at h
    exact h

/-- Seymour's theorem for circulations: a multigraph with a nowhere-zero integer circulation
has one with all values of absolute value at most five. -/
lemma six_flow_bd : ∀ (n : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V), Fintype.card V = n →
    (∃ φ : E → ℤ, (∀ v, bd src tgt φ v = 0) ∧ ∀ e, φ e ≠ 0) →
    ∃ ψ : E → ℤ, (∀ v, bd src tgt ψ v = 0) ∧ ∀ e, ψ e ≠ 0 ∧ |ψ e| < 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V E _ _ _ src tgt hcard hex
    obtain ⟨φ, hφ0, hφ⟩ := hex
    classical
    have IH : ∀ (V' : Type) [Fintype V'] [DecidableEq V'] (src' tgt' : E → V'),
        Fintype.card V' < Fintype.card V →
        (∃ φ : E → ℤ, (∀ v, bd src' tgt' φ v = 0) ∧ ∀ e, φ e ≠ 0) →
        ∃ ψ : E → ℤ, (∀ v, bd src' tgt' ψ v = 0) ∧ ∀ e, ψ e ≠ 0 ∧ |ψ e| < 6 := by
      intro V' _ _ src' tgt' hlt hex'
      exact ih (Fintype.card V') (lt_of_lt_of_eq hlt hcard) V' E src' tgt' rfl hex'
    by_cases hcut : ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧
        (Finset.univ.filter (fun e => crosses src tgt X e)).card ≤ 2
    · obtain ⟨X, hXne, hXu, hXc⟩ := hcut
      have hcutsum : ∀ f : E → ℤ, ∑ v ∈ X, bd src tgt f v =
          ∑ e ∈ Finset.univ.filter (fun e => crosses src tgt X e),
            f e * ((if src e ∈ X then (1 : ℤ) else 0) - (if tgt e ∈ X then 1 else 0)) := by
        intro f
        have h1 : ∑ e ∈ Finset.univ.filter (fun e => crosses src tgt X e),
            f e * ((if src e ∈ X then (1 : ℤ) else 0) - (if tgt e ∈ X then 1 else 0)) =
            ∑ e, f e * ((if src e ∈ X then (1 : ℤ) else 0) - (if tgt e ∈ X then 1 else 0)) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          rw [Finset.mem_filter] at he
          have hnc : ¬ crosses src tgt X e := fun hc => he ⟨Finset.mem_univ _, hc⟩
          by_cases p : src e ∈ X <;> by_cases q : tgt e ∈ X
          · simp [p, q]
          · exact absurd (Or.inl ⟨p, q⟩) hnc
          · exact absurd (Or.inr ⟨q, p⟩) hnc
          · simp [p, q]
        rw [sum_bd, h1]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have hD : (Finset.univ.filter (fun e => crosses src tgt X e)).card = 0 ∨
          (Finset.univ.filter (fun e => crosses src tgt X e)).card = 1 ∨
          (Finset.univ.filter (fun e => crosses src tgt X e)).card = 2 := by omega
      rcases hD with h0 | h1 | h2
      · -- the cut is empty
        rw [Finset.card_eq_zero] at h0
        obtain ⟨a, haX⟩ := hXne
        obtain ⟨b, hbX⟩ : ∃ b, b ∉ X := by
          by_contra hall
          push Not at hall
          exact hXu (Finset.eq_univ_iff_forall.mpr hall)
        have hab : a ≠ b := fun h => hbX (h ▸ haX)
        obtain ⟨ψ, hψ, hoff, hsum⟩ := merge_step src tgt a b hab IH φ hφ0 hφ
        have hXsum : ∑ v ∈ X, bd src tgt ψ v = bd src tgt ψ a :=
          Finset.sum_eq_single_of_mem a haX
            (fun v hv hne => hoff v hne (fun h => hbX (h ▸ hv)))
        have hz : ∑ v ∈ X, bd src tgt ψ v = 0 := by
          rw [hcutsum, h0, Finset.sum_empty]
        have ha0 : bd src tgt ψ a = 0 := by
          rw [← hXsum]
          exact hz
        refine ⟨ψ, fun v => ?_, hψ⟩
        by_cases hva : v = a
        · rw [hva]
          exact ha0
        · by_cases hvb : v = b
          · rw [hvb]
            linarith
          · exact hoff v hva hvb
      · -- a single edge in the cut contradicts the given circulation
        exfalso
        obtain ⟨e1, he1⟩ := Finset.card_eq_one.mp h1
        have hmem : e1 ∈ Finset.univ.filter (fun e => crosses src tgt X e) := by
          rw [he1]
          exact Finset.mem_singleton_self e1
        rw [Finset.mem_filter] at hmem
        have hz : ∑ v ∈ X, bd src tgt φ v = 0 := Finset.sum_eq_zero (fun v _ => hφ0 v)
        rw [hcutsum, he1, Finset.sum_singleton] at hz
        rcases hmem.2 with ⟨p, q⟩ | ⟨p, q⟩
        · rw [if_pos p, if_neg q] at hz
          have h0 : φ e1 = 0 := by linarith
          exact hφ e1 h0
        · rw [if_neg q, if_pos p] at hz
          have h0 : φ e1 = 0 := by linarith
          exact hφ e1 h0
      · -- two edges in the cut: contract one of them
        obtain ⟨e1, e2, hne, hD2⟩ := Finset.card_eq_two.mp h2
        have hm1 : crosses src tgt X e1 := by
          have hmem : e1 ∈ Finset.univ.filter (fun e => crosses src tgt X e) := by
            rw [hD2]
            simp
          exact (Finset.mem_filter.mp hmem).2
        have hm2 : crosses src tgt X e2 := by
          have hmem : e2 ∈ Finset.univ.filter (fun e => crosses src tgt X e) := by
            rw [hD2]
            simp
          exact (Finset.mem_filter.mp hmem).2
        obtain ⟨a, b, haX, hbX, hends⟩ : ∃ a b, a ∈ X ∧ b ∉ X ∧
            ((src e1 = a ∧ tgt e1 = b) ∨ (src e1 = b ∧ tgt e1 = a)) := by
          rcases hm1 with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨src e1, tgt e1, p, q, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨tgt e1, src e1, p, q, Or.inr ⟨rfl, rfl⟩⟩
        have hab : a ≠ b := fun h => hbX (h ▸ haX)
        obtain ⟨ψ', hψ', hoff', hsum'⟩ := merge_step src tgt a b hab IH φ hφ0 hφ
        obtain ⟨s1, hs1, hs1e⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
            (if src e1 ∈ X then (1 : ℤ) else 0) - (if tgt e1 ∈ X then 1 else 0) = s := by
          rcases hm1 with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨1, Or.inl rfl, by rw [if_pos p, if_neg q]; ring⟩
          · exact ⟨-1, Or.inr rfl, by rw [if_neg q, if_pos p]; ring⟩
        obtain ⟨s2, hs2, hs2e⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
            (if src e2 ∈ X then (1 : ℤ) else 0) - (if tgt e2 ∈ X then 1 else 0) = s := by
          rcases hm2 with ⟨p, q⟩ | ⟨p, q⟩
          · exact ⟨1, Or.inl rfl, by rw [if_pos p, if_neg q]; ring⟩
          · exact ⟨-1, Or.inr rfl, by rw [if_neg q, if_pos p]; ring⟩
        obtain ⟨c, hc⟩ : ∃ c : ℤ, c = -(s1 * s2 * ψ' e2) - ψ' e1 := ⟨_, rfl⟩
        have hψe1 : ψ' e1 + sgl e1 c e1 = -(s1 * s2 * ψ' e2) := by
          rw [sgl_self, hc]
          ring
        have hψne : ∀ e, e ≠ e1 → ψ' e + sgl e1 c e = ψ' e := by
          intro e he
          rw [sgl_ne he, add_zero]
        have hbdψ : ∀ v, bd src tgt (fun e => ψ' e + sgl e1 c e) v =
            bd src tgt ψ' v + ((if src e1 = v then c else 0) - (if tgt e1 = v then c else 0)) := by
          intro v
          rw [bd_add, bd_sgl]
        have hoff : ∀ v, v ≠ a → v ≠ b → bd src tgt (fun e => ψ' e + sgl e1 c e) v = 0 := by
          intro v hva hvb
          rw [hbdψ, hoff' v hva hvb]
          rcases hends with ⟨p, q⟩ | ⟨p, q⟩
          · rw [p, q, if_neg (Ne.symm hva), if_neg (Ne.symm hvb)]
            ring
          · rw [p, q, if_neg (Ne.symm hva), if_neg (Ne.symm hvb)]
            ring
        have hsum : bd src tgt (fun e => ψ' e + sgl e1 c e) a +
            bd src tgt (fun e => ψ' e + sgl e1 c e) b = 0 := by
          rw [hbdψ a, hbdψ b]
          rcases hends with ⟨p, q⟩ | ⟨p, q⟩
          · rw [p, q, if_pos rfl, if_pos rfl, if_neg hab, if_neg (Ne.symm hab)]
            linarith
          · rw [p, q, if_pos rfl, if_pos rfl, if_neg hab, if_neg (Ne.symm hab)]
            linarith
        have hXsum : ∑ v ∈ X, bd src tgt (fun e => ψ' e + sgl e1 c e) v =
            bd src tgt (fun e => ψ' e + sgl e1 c e) a :=
          Finset.sum_eq_single_of_mem a haX
            (fun v hv hne' => hoff v hne' (fun h => hbX (h ▸ hv)))
        have hz : ∑ v ∈ X, bd src tgt (fun e => ψ' e + sgl e1 c e) v = 0 := by
          rw [hcutsum, hD2, Finset.sum_pair hne, hs1e, hs2e, hψe1, hψne e2 (Ne.symm hne)]
          rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> subst h <;> subst h' <;> ring
        have ha0 : bd src tgt (fun e => ψ' e + sgl e1 c e) a = 0 := by
          rw [← hXsum]
          exact hz
        have hval : (ψ' e1 + sgl e1 c e1 ≠ 0) ∧ |ψ' e1 + sgl e1 c e1| < 6 := by
          rw [hψe1]
          have h6 := hψ' e2
          rcases hs1 with h | h <;> rcases hs2 with h' | h' <;> subst h <;> subst h' <;>
            simpa using h6
        refine ⟨fun e => ψ' e + sgl e1 c e, fun v => ?_, fun e => ?_⟩
        · by_cases hva : v = a
          · rw [hva]
            exact ha0
          · by_cases hvb : v = b
            · rw [hvb]
              linarith
            · exact hoff v hva hvb
        · by_cases he : e = e1
          · rw [he]
            exact hval
          · show ψ' e + sgl e1 c e ≠ 0 ∧ |ψ' e + sgl e1 c e| < 6
            rw [hψne e he]
            exact hψ' e
    · by_cases hV : Nonempty V
      · obtain ⟨v0⟩ := hV
        refine three_conn_six src tgt (fun X h1 h2 => ?_) v0
        by_contra hlt
        exact hcut ⟨X, h1, h2, by omega⟩
      · exact ⟨fun _ => 1, fun v => (hV ⟨v⟩).elim, fun e => (hV ⟨src e⟩).elim⟩

open OMA.S_opg_bouchets_6_flow_conjecture in
lemma final_bridge (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V)
    (inSrc inTgt : E → Bool) (hor : ∀ e, inSrc e ≠ inTgt e) (k : ℕ) (φ : E → ℤ)
    (hφ : IsNowhereZeroFlow src tgt inSrc inTgt k φ) :
    ∃ ψ : E → ℤ, IsNowhereZeroFlow src tgt inSrc inTgt 6 ψ := by
  obtain ⟨hnz, hcons⟩ := hφ
  have hsg : ∀ e, sgn (inTgt e) = - sgn (inSrc e) := by
    intro e
    have hne := hor e
    cases h1 : inSrc e <;> cases h2 : inTgt e <;> simp_all [sgn]
  have hsq : ∀ e, sgn (inSrc e) * sgn (inSrc e) = 1 := by
    intro e
    cases h1 : inSrc e <;> simp [sgn]
  have key : ∀ (f : E → ℤ) (v : V),
      (∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * f e) +
      (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * f e) =
      bd src tgt (fun e => sgn (inSrc e) * f e) v := by
    intro f v
    have hA : ∑ e ∈ Finset.univ.filter (fun e => src e = v), sgn (inSrc e) * f e =
        ∑ e, (if src e = v then sgn (inSrc e) * f e else 0) := Finset.sum_filter _ _
    have hB : ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), sgn (inTgt e) * f e =
        ∑ e, (if tgt e = v then sgn (inTgt e) * f e else 0) := Finset.sum_filter _ _
    rw [hA, hB]
    unfold bd
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsg e]
    split_ifs <;> ring
  have h1 : ∀ v, bd src tgt (fun e => sgn (inSrc e) * φ e) v = 0 :=
    fun v => (key φ v).symm.trans (hcons v)
  have h2 : ∀ e, sgn (inSrc e) * φ e ≠ 0 := by
    intro e
    have hne := (hnz e).1
    cases h : inSrc e <;> simpa [sgn] using hne
  obtain ⟨ψ, hψ0, hψ⟩ := six_flow_bd (Fintype.card V) V E src tgt rfl
    ⟨fun e => sgn (inSrc e) * φ e, h1, h2⟩
  refine ⟨fun e => sgn (inSrc e) * ψ e, ?_⟩
  unfold IsNowhereZeroFlow
  refine ⟨fun e => ⟨?_, ?_⟩, fun v => ?_⟩
  · show sgn (inSrc e) * ψ e ≠ 0
    have hne := (hψ e).1
    cases h : inSrc e <;> simpa [sgn] using hne
  · show |sgn (inSrc e) * ψ e| < ((6 : ℕ) : ℤ)
    have h6 := (hψ e).2
    cases h : inSrc e <;> simpa [sgn] using h6
  · have hfun : (fun e => sgn (inSrc e) * (sgn (inSrc e) * ψ e)) = ψ := by
      funext e
      rw [← mul_assoc, hsq e, one_mul]
    have hk := key (fun e => sgn (inSrc e) * ψ e) v
    have hbd : bd src tgt (fun e => sgn (inSrc e) * (sgn (inSrc e) * ψ e)) v = 0 := by
      rw [hfun]
      exact hψ0 v
    exact hk.trans hbd

end SeymourSix

theorem OMA.solution : OMA.R_opg_bouchets_6_flow_conjecture_R1.H1 := by
  intro V E _ _ _ src tgt inSrc inTgt _ hor hex
  obtain ⟨k, φ, _, hφ⟩ := hex
  exact SeymourSix.final_bridge V E src tgt inSrc inTgt hor k φ hφ

