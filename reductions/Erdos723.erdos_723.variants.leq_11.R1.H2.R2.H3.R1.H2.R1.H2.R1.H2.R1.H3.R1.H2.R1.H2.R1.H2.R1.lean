import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Fin.Tuple.Sort

/-! Order the grid matchings by their incident edge at a fixed vertex.
Split on the cross edge in the first tail matching. -/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset

private abbrev G := Fin 4 × Fin 4
private abbrev L := Fin 4 ⊕ Fin 4
private abbrev E := {p : G × G // p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2}
private abbrev M := (L × Fin 6) ⊕ Fin 5
private abbrev AxisBags := L → Fin 6 → Finset E
private abbrev TailBags := Fin 5 → Finset E

private def pivot : E := ⟨((0,0),(1,1)), by decide⟩

private abbrev incident (e : E) (u : G) := u = e.val.1 ∨ u = e.val.2

private def onAxis (d : L) (u : G) :=
  d.elim (fun a => decide (a=u.1)) (fun b => decide (b=u.2))

private def bags (A : AxisBags) (T : TailBags) (m : M) :=
  m.elim (fun p => A p.1 p.2) T

private def Good (A : AxisBags) (T : TailBags) : Prop :=
  (∀ d k, (A d k).card = 6 ∧ ∀ u : G,
    ((A d k).filter (fun e => incident e u)).card = if onAxis d u then 0 else 1) ∧
  (∀ k, (T k).card = 8 ∧ ∀ u : G, ((T k).filter (fun e => incident e u)).card = 1) ∧
  (∀ d e, (Finset.univ.filter (fun k : Fin 6 => e ∈ A d k)).card =
    if ∃ u : G, incident e u ∧ onAxis d u = true then 0 else 1) ∧
  (∀ k, pivot ∈ T k) ∧
  (∀ a b : M, a ≠ b → ((bags A T a) ∩ (bags A T b)).card ≤ 1)

private def links (dir : G → Fin 4) (e : E) :=
  (dir e.val.1 = 0 ∧ dir e.val.2 = 1) ∨ (dir e.val.1 = 1 ∧ dir e.val.2 = 0)

private def shares (A : AxisBags) (d₁ d₂ : L) (dir : G → Fin 4) :=
  ∃ i j : Fin 6, pivot ∈ A d₁ i ∧ pivot ∈ A d₂ j ∧
  ∃ e ∈ A d₁ i, ∃ f ∈ A d₂ j, e ≠ pivot ∧ f ≠ pivot ∧ links dir e ∧ links dir f ∧
    ∃ u : G, incident e u ∧ incident f u

private def rows (A : AxisBags) := shares A (.inl 2) (.inl 3) Prod.fst

private def cols (A : AxisBags) := shares A (.inr 2) (.inr 3) Prod.snd

private def edgeCode (e : E) : ℕ :=
  64 * e.val.1.1.val + 16 * e.val.1.2.val + 4 * e.val.2.1.val + e.val.2.2.val

-- Each matching has a unique edge at the chosen vertex.
private def slot (u : G) (s : Finset E) : ℕ :=
  ∑ e ∈ s.filter (fun e => incident e u), edgeCode e

private def axisVertex : L → G
  | .inl a => (if a = 0 then 1 else 0, 0)
  | .inr a => (0, if a = 0 then 1 else 0)

private def Ordered (A : AxisBags) (T : TailBags) : Prop :=
  (∀ d, Monotone (fun k => slot (axisVertex d) (A d k))) ∧
  Monotone (fun k => slot (0,1) (T k))

private def cross : E := ⟨((0,1),(1,0)), by decide⟩

private theorem reindex_shares (A : AxisBags) (p : L → Equiv.Perm (Fin 6)) (d₁ d₂ : L)
    (dir : G → Fin 4) :
    shares (fun d k => A d (p d k)) d₁ d₂ dir ↔ shares A d₁ d₂ dir := by
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    exact ⟨p d₁ i, p d₂ j, hi, hj, h⟩
  · rintro ⟨i, j, hi, hj, h⟩
    refine ⟨(p d₁).symm i, (p d₂).symm j, ?_⟩
    simpa only [Equiv.apply_symm_apply] using And.intro hi (And.intro hj h)

private theorem reindex_good {A : AxisBags} {T : TailBags}
    (h : Good A T) (p : L → Equiv.Perm (Fin 6)) (q : Equiv.Perm (Fin 5)) :
    Good (fun d k => A d (p d k)) (fun k => T (q k)) := by
  classical
  obtain ⟨ha, ht, hc, hp, hi⟩ := h
  refine ⟨fun d k => ha d (p d k), fun k => ht (q k), ?_, fun k => hp (q k), ?_⟩
  · intro d e
    rw [← hc d e]
    apply Finset.card_bij (fun k _ => p d k)
    · intro k hk
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
    · intro i _ j _ hij
      exact (p d).injective hij
    · intro k hk
      refine ⟨(p d).symm k, ?_, (p d).apply_symm_apply k⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] using hk
  · let r : M → M := Sum.map (fun x : L × Fin 6 => (x.1, p x.1 x.2)) q
    have hr : Function.Injective r := by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          obtain ⟨d, i⟩ := a
          obtain ⟨c, j⟩ := b
          have hpair := Sum.inl.inj hab
          have hdc : d = c := congrArg Prod.fst hpair
          subst c
          have hij : i = j := (p d).injective (congrArg Prod.snd hpair)
          subst j
          rfl
        | inr b => nomatch hab
      | inr a =>
        cases b with
        | inl b => nomatch hab
        | inr b => exact congrArg Sum.inr (q.injective (Sum.inr.inj hab))
    have hb (m : M) :
        bags (fun d k => A d (p d k)) (fun k => T (q k)) m = bags A T (r m) := by
      cases m <;> rfl
    intro a b hab
    rw [hb a, hb b]
    exact hi (r a) (r b) (fun h => hab (hr h))

private def Leaf (A : AxisBags) : Prop := (rows A ∧ ¬cols A) ∨ (¬rows A ∧ cols A)

private theorem ordered_counterexample {A : AxisBags} {T : TailBags}
    (hg : Good A T) (hc : Leaf A) :
    ∃ A' T', Good A' T' ∧ Leaf A' ∧ Ordered A' T' := by
  let p (d : L) := Tuple.sort (fun k => slot (axisVertex d) (A d k))
  let q := Tuple.sort (fun k => slot (0,1) (T k))
  refine ⟨_, _, reindex_good hg p q, ?_, ?_⟩
  · simpa only [Leaf, rows, cols, reindex_shares] using hc
  · exact ⟨fun d => Tuple.monotone_sort (fun k => slot (axisVertex d) (A d k)),
      Tuple.monotone_sort (fun k => slot (0,1) (T k))⟩

def H1 : Prop :=
  ¬ ∃ A T, Good A T ∧ Leaf A ∧ Ordered A T ∧ cross ∈ T 0

def H2 : Prop :=
  ¬ ∃ A T, Good A T ∧ Leaf A ∧ Ordered A T ∧ cross ∉ T 0

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂
  change ¬ ∃ A T, Good A T ∧ Leaf A
  rintro ⟨A, T, hg, hc⟩
  obtain ⟨B, U, hB, hC, hO⟩ := ordered_counterexample hg hc
  by_cases h : cross ∈ U 0
  · exact h₁ ⟨B, U, hB, hC, hO, h⟩
  · exact h₂ ⟨B, U, hB, hC, hO, h⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
