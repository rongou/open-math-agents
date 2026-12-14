import OMAStatements.S_erdos_612

set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 100000 in
section

-- Problem: Erdős Problem 612
-- Upstream: formal-conjectures statements/erdos-612.lean:0 (declaration OMA.S_erdos_612.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- Refutation (the case r = 3: connected K_7-free graphs, minimum degree 800, divisible by 8).
--
-- The counterexample family and its Lean proof below are ported from
--   KitaKen1/erdos-612-lean (Kenta Kitamura), file lean4web/Erdos612K7Lean4Web.lean,
--   commit 66060d98c780b7c75624a3fd613fab4735803d9b, https://github.com/KitaKen1/erdos-612-lean
-- Copyright (c) 2026 Kenta Kitamura. Used under the Apache License, Version 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).
-- Changes: file-level options attached to each declaration, #check and #print commands removed,
-- comments removed, and the final bridge to OMA.S_erdos_612.main added (our own).
-- The family is a 71-layer periodic K_7-free q28 of order 21296p+960, minimum degree 800 and
-- diameter at least 71p+1, so the diameter exceeds (8/3) n/800 + C for every constant C.


namespace Erdos612K7

def q0 : Array (List ℕ) := #[
  [160, 160, 160],
  [1],
  [152, 152, 16],
  [168, 168, 168, 128],
  [8, 8],
  [80, 80],
  [176, 176, 176, 176],
  [56, 56],
  [24, 16],
  [168, 168, 168, 168],
  [128, 128],
  [1],
  [160, 160, 160, 64],
  [160, 160, 96],
  [1],
  [160, 160, 64],
  [160, 160, 160, 96],
  [1],
  [112, 112],
  [176, 176, 176, 160],
  [32, 32],
  [48, 32],
  [176, 176, 176, 176],
  [96, 96],
  [1],
  [160, 160, 160, 128],
  [160, 160, 32],
  [1],
  [160, 160, 128],
  [160, 160, 160, 32],
  [1],
  [160, 128],
  [160, 160, 160, 160, 32],
  [1],
  [64, 64],
  [192, 192, 192, 160]
]

def q1 (i : Fin 36) : List ℕ :=
  q0[i.1]'(by simpa [q0] using i.2)

def q2 (i : Fin 71) : Fin 36 :=
  if h : i.1 ≤ 35 then
    ⟨i.1, by omega⟩
  else
    ⟨70 - i.1, by omega⟩

def q3 (i : Fin 71) : List ℕ := q1 (q2 i)

def q4 (i : Fin 71) : Fin 71 :=
  if h : i.1 = 0 then ⟨70, by omega⟩ else ⟨i.1 - 1, by omega⟩

def q5 (i : Fin 71) : Fin 71 :=
  if h : i.1 = 70 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩

def q6 (i : Fin 71) : ℕ := (q3 i).length
abbrev q7 := Fin 5 × Fin 192

def q8 (i : Fin 71) (a : Fin 5) : ℕ := (q3 i).getD a.1 0

def q9 (i : Fin 71) (c : q7) : Prop := c.2.1 < q8 i c.1

instance (i : Fin 71) : DecidablePred (q9 i) := fun _ => by
  unfold q9
  infer_instance

abbrev q10 (i : Fin 71) := {c : q7 // q9 i c}

abbrev q11 := q10 ⟨0, by omega⟩
abbrev q12 := Σ i : Fin 71, q10 i

abbrev q13 (p : ℕ) := q11 ⊕ ((Fin p × q12) ⊕ q11)

theorem q14 : Fintype.card q11 = 480 := by decide
theorem q15 : Fintype.card q12 = 21296 := by decide

theorem q16 (p : ℕ) : Fintype.card (q13 p) = 21296 * p + 960 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [q14, q15]
  omega

theorem q17 :
    ∀ i : Fin 71,
      q6 i + q6 (q5 i) ≤ 7 := by
  decide

theorem q18 : ∀ i : Fin 71, q6 i ≤ 5 := by decide

theorem q19 : ∀ i : Fin 71, 0 < q8 i ⟨0, by omega⟩ := by
  decide

theorem q20 :
    ∀ i : Fin 71, ∀ c : q7, q9 i c → c.1.1 < q6 i := by
  decide

end Erdos612K7

namespace Erdos612K7

def q21 {p : ℕ} : q13 p → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (b, ⟨i, _⟩)) => 71 * b.1 + i.1 + 1
  | Sum.inr (Sum.inr _) => 71 * p + 1

def q22 {p : ℕ} : q13 p → ℕ
  | Sum.inl _ => q6 ⟨0, by omega⟩
  | Sum.inr (Sum.inl (_, ⟨i, _⟩)) => q6 i
  | Sum.inr (Sum.inr _) => q6 ⟨0, by omega⟩

def q23 {p : ℕ} : q13 p → ℕ
  | Sum.inl v => v.1.1.1
  | Sum.inr (Sum.inl (_, ⟨_, v⟩)) => v.1.1.1
  | Sum.inr (Sum.inr v) => v.1.1.1

theorem q24 {p : ℕ} (v : q13 p) : q22 v ≤ 5 := by
  rcases v with v | ⟨⟨b, i, v⟩ | v⟩
  · exact q18 ⟨0, by omega⟩
  · exact q18 i
  · exact q18 ⟨0, by omega⟩

def q25 {p : ℕ} (v w : q13 p) : Prop :=
  ¬(q22 v + q22 w = 7 ∧
    q23 v + 1 = q22 v ∧
    q23 w + 1 = q22 w)

instance {p : ℕ} (v w : q13 p) : Decidable (q25 v w) := by
  unfold q25
  infer_instance

def q26 {p : ℕ} (v w : q13 p) : Prop :=
  (q21 v = q21 w ∧ q23 v ≠ q23 w) ∨
  (Nat.dist (q21 v) (q21 w) = 1 ∧ q25 v w)

instance {p : ℕ} : DecidableRel (@q26 p) := fun _ _ => by
  unfold q26
  infer_instance

theorem q27 {p : ℕ} (v w : q13 p) :
    q25 v w ↔ q25 w v := by
  unfold q25
  constructor <;> rintro h ⟨hs, hv, hw⟩
  · exact h ⟨by omega, hw, hv⟩
  · exact h ⟨by omega, hw, hv⟩

def q28 (p : ℕ) : SimpleGraph (q13 p) where
  Adj := q26
  symm := by
    constructor
    intro v w h
    rcases h with h | h
    · exact Or.inl ⟨h.1.symm, Ne.symm h.2⟩
    · exact Or.inr ⟨by simpa [Nat.dist_comm] using h.1,
        (q27 v w).mp h.2⟩
  loopless := by
    constructor
    intro v h
    rcases h with h | h
    · exact h.2 rfl
    · simpa using h.1

instance {p : ℕ} : DecidableRel (q28 p).Adj := fun v w => by
  change Decidable (q26 v w)
  infer_instance

@[simp] theorem graph_adj {p : ℕ} {v w : q13 p} :
    (q28 p).Adj v w ↔ q26 v w := Iff.rfl

private def q29 (i : Fin 71) : q10 i :=
  ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), q19 i⟩

def q30 (p : ℕ) : q13 p := Sum.inl (q29 ⟨0, by omega⟩)

def q31 {p : ℕ} (b : Fin p) (i : Fin 71) : q13 p :=
  Sum.inr (Sum.inl (b, ⟨i, q29 i⟩))

def q32 (p : ℕ) : q13 p := Sum.inr (Sum.inr (q29 ⟨0, by omega⟩))

@[simp] theorem layerPos_leftHub (p : ℕ) : q21 (q30 p) = 0 := rfl
@[simp] theorem layerPos_coreHub {p : ℕ} (b : Fin p) (i : Fin 71) :
    q21 (q31 b i) = 71 * b.1 + i.1 + 1 := rfl
@[simp] theorem layerPos_rightHub (p : ℕ) : q21 (q32 p) = 71 * p + 1 := rfl

@[simp] theorem vertexPart_leftHub (p : ℕ) : q23 (q30 p) = 0 := rfl
@[simp] theorem vertexPart_coreHub {p : ℕ} (b : Fin p) (i : Fin 71) :
    q23 (q31 b i) = 0 := rfl
@[simp] theorem vertexPart_rightHub (p : ℕ) : q23 (q32 p) = 0 := rfl

theorem q33 {p : ℕ} {v w : q13 p}
    (hd : Nat.dist (q21 v) (q21 w) = 1)
    (hw : q23 w = 0) : (q28 p).Adj v w := by
  rw [graph_adj]
  exact Or.inr ⟨hd, by
    intro h
    rcases h with ⟨hs, _, hlast⟩
    have hv := q24 v
    omega⟩

theorem q34 {p : ℕ} {v w : q13 p}
    (hd : Nat.dist (q21 v) (q21 w) = 1)
    (hv : q23 v = 0) : (q28 p).Adj v w := by
  exact (q33
    (by simpa [Nat.dist_comm] using hd) hv
    ).symm

def q35 {p : ℕ} (b : Fin p) (i : Fin 71) : q13 p :=
  if hi : i.1 = 0 then
    if hb : b.1 = 0 then
      q30 p
    else
      q31 ⟨b.1 - 1, by omega⟩ ⟨70, by omega⟩
  else
    q31 b ⟨i.1 - 1, by omega⟩

@[simp] theorem vertexPart_corePrevHub {p : ℕ} (b : Fin p) (i : Fin 71) :
    q23 (q35 b i) = 0 := by
  unfold q35
  split
  · split <;> rfl
  · rfl

theorem q36 {p : ℕ} (b : Fin p) (i : Fin 71) :
    Nat.dist (q21 (q31 b i)) (q21 (q35 b i)) = 1 := by
  unfold q35
  split
  · split <;>
      simp only [layerPos_coreHub, layerPos_leftHub, Nat.dist] <;>
      omega
  · simp only [layerPos_coreHub, Nat.dist]
    omega

theorem q37 {p : ℕ} (b : Fin p) (i : Fin 71)
    (v : q10 i) :
    (q28 p).Reachable
      (Sum.inr (Sum.inl (b, ⟨i, v⟩))) (q31 b i) := by
  let x : q13 p := Sum.inr (Sum.inl (b, ⟨i, v⟩))
  have hxpos : q21 x = q21 (q31 b i) := rfl
  have h₁ : (q28 p).Adj x (q35 b i) :=
    q33 (by simpa [hxpos] using q36 b i)
      (vertexPart_corePrevHub b i)
  have h₂ : (q28 p).Adj (q35 b i) (q31 b i) :=
    q33
      (by simpa [Nat.dist_comm] using q36 b i)
      (vertexPart_coreHub b i)
  exact h₁.reachable.trans h₂.reachable

def q38 {p : ℕ} (hp : 0 < p) : Fin p := ⟨0, hp⟩
def q39 {p : ℕ} (hp : 0 < p) : Fin p := ⟨p - 1, by omega⟩

theorem q40 {p : ℕ} (hp : 0 < p) :
    (q28 p).Adj (q30 p) (q31 (q38 hp) ⟨0, by omega⟩) := by
  apply q34
  · simp [Nat.dist, q38]
  · rfl

theorem q41 {p : ℕ} (b : Fin p) (i j : Fin 71)
    (hij : i.1 + 1 = j.1) :
    (q28 p).Adj (q31 b i) (q31 b j) := by
  apply q34
  · simp only [layerPos_coreHub]
    simp [Nat.dist]
    omega
  · rfl

theorem q42 {p : ℕ} (b c : Fin p) (hbc : b.1 + 1 = c.1) :
    (q28 p).Adj (q31 b ⟨70, by omega⟩) (q31 c ⟨0, by omega⟩) := by
  apply q34
  · simp only [layerPos_coreHub]
    simp [Nat.dist]
    omega
  · rfl

theorem q43 {p : ℕ} (hp : 0 < p) :
    (q28 p).Adj (q31 (q39 hp) ⟨70, by omega⟩) (q32 p) := by
  apply q34
  · simp only [layerPos_coreHub, layerPos_rightHub]
    simp [Nat.dist, q39]
    omega
  · rfl

private theorem q44 {p : ℕ} (b : Fin p)
    (hstart : (q28 p).Reachable (q30 p) (q31 b ⟨0, by omega⟩))
    (i : Fin 71) :
    (q28 p).Reachable (q30 p) (q31 b i) := by
  induction i using Fin.strong_induction_on with
  | h i ih =>
      by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        simpa [hieq] using hstart
      · let j : Fin 71 := ⟨i.1 - 1, by omega⟩
        have hjlt : j < i := by
          change i.1 - 1 < i.1
          omega
        have hji : j.1 + 1 = i.1 := by simp [j]; omega
        exact (ih j hjlt).trans (q41 b j i hji).reachable

theorem q45 {p : ℕ} (hp : 0 < p) (b : Fin p) (i : Fin 71) :
    (q28 p).Reachable (q30 p) (q31 b i) := by
  revert i
  induction b using Fin.strong_induction_on with
  | h b ih =>
      intro i
      by_cases hb : b.1 = 0
      · have hbeq : b = q38 hp := Fin.ext hb
        subst b
        exact q44 (q38 hp)
          (q40 hp).reachable i
      · let c : Fin p := ⟨b.1 - 1, by omega⟩
        have hclt : c < b := by
          change b.1 - 1 < b.1
          omega
        have hcb : c.1 + 1 = b.1 := by simp [c]; omega
        have hend := ih c hclt ⟨70, by omega⟩
        have hstart : (q28 p).Reachable (q30 p) (q31 b ⟨0, by omega⟩) :=
          hend.trans (q42 c b hcb).reachable
        exact q44 b hstart i

theorem q46 {p : ℕ} (hp : 0 < p) (v : q11) :
    (q28 p).Reachable (Sum.inl v) (q30 p) := by
  let bridge := q31 (q38 hp) ⟨0, by omega⟩
  have h₁ : (q28 p).Adj (Sum.inl v) bridge := by
    apply q33
    · change Nat.dist 0 1 = 1
      decide
    · rfl
  have h₂ : (q28 p).Adj bridge (q30 p) := by
    apply q33
    · simp [bridge, Nat.dist, q38]
    · rfl
  exact h₁.reachable.trans h₂.reachable

theorem q47 {p : ℕ} (hp : 0 < p) (v : q11) :
    (q28 p).Reachable (Sum.inr (Sum.inr v)) (q32 p) := by
  let bridge := q31 (q39 hp) ⟨70, by omega⟩
  have h₁ : (q28 p).Adj (Sum.inr (Sum.inr v)) bridge := by
    apply q33
    · change Nat.dist (71 * p + 1) (71 * (p - 1) + 71) = 1
      simp [Nat.dist]
      omega
    · rfl
  have h₂ : (q28 p).Adj bridge (q32 p) := q43 hp
  exact h₁.reachable.trans h₂.reachable

theorem q48 {p : ℕ} (hp : 0 < p) : (q28 p).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨q30 p, ?_⟩
  intro v
  rcases v with v | ⟨⟨b, i, v⟩ | v⟩
  · exact (q46 hp v).symm
  · exact (q45 hp b i).trans (q37 b i v).symm
  · have hend := (q45 hp (q39 hp) ⟨70, by omega⟩).trans
        (q43 hp).reachable
    exact hend.trans (q47 hp v).symm

theorem q49 {p : ℕ} {v w : q13 p} (h : (q28 p).Adj v w) :
    Nat.dist (q21 v) (q21 w) ≤ 1 := by
  rcases h with h | h
  · simp [h.1]
  · omega

theorem q50 {p : ℕ} {u v : q13 p}
    (W : (q28 p).Walk u v) : Nat.dist (q21 u) (q21 v) ≤ W.length := by
  induction W with
  | nil => simp
  | @cons u v w huv W ih =>
      calc
        Nat.dist (q21 u) (q21 w)
            ≤ Nat.dist (q21 u) (q21 v) + Nat.dist (q21 v) (q21 w) :=
              Nat.dist.triangle_inequality _ _ _
        _ ≤ 1 + W.length := Nat.add_le_add (q49 huv) ih
        _ = (SimpleGraph.Walk.cons huv W).length := by simp; omega

abbrev q51 (i : Fin 71) :=
  q10 (q4 i) ⊕ (q10 i ⊕ q10 (q5 i))

def q52 (i j : Fin 71) (a b : Fin 5) : Prop :=
  ¬(q6 i + q6 j = 7 ∧
    a.1 + 1 = q6 i ∧ b.1 + 1 = q6 j)

instance (i j : Fin 71) (a b : Fin 5) : Decidable (q52 i j a b) := by
  unfold q52
  infer_instance

def q53 (i : Fin 71) (a : Fin 5) : q51 i → Prop
  | Sum.inl x => q52 i (q4 i) a x.1.1
  | Sum.inr (Sum.inl x) => x.1.1 ≠ a
  | Sum.inr (Sum.inr x) => q52 i (q5 i) a x.1.1

instance (i : Fin 71) (a : Fin 5) : DecidablePred (q53 i a) := fun x => by
  rcases x with x | (x | x) <;> simp only [q53] <;> infer_instance

abbrev q54 (i : Fin 71) (a : Fin 5) :=
  {x : q51 i // q53 i a x}

theorem q55 :
    ∀ i : Fin 71, ∀ a : Fin 5,
      0 < q8 i a → 800 ≤ Fintype.card (q54 i a) := by
  decide

def q56 {p : ℕ} : q13 p → q7
  | Sum.inl v => v.1
  | Sum.inr (Sum.inl (_, ⟨_, v⟩)) => v.1
  | Sum.inr (Sum.inr v) => v.1

def q57 {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q4 i)) : q13 p :=
  if hi : i.1 = 0 then
    if hb : b.1 = 0 then
      Sum.inl ⟨x.1, by
        simpa [q4, hi, q9, q8, q3, q2,
          q1, q0] using x.2⟩
    else
      Sum.inr (Sum.inl (⟨b.1 - 1, by omega⟩,
        ⟨⟨70, by omega⟩, ⟨x.1, by
          simpa [q4, hi] using x.2⟩⟩))
  else
    Sum.inr (Sum.inl (b,
      ⟨⟨i.1 - 1, by omega⟩, ⟨x.1, by
        simpa [q4, hi] using x.2⟩⟩))

def q58 {p : ℕ} (b : Fin p) (i : Fin 71) (x : q10 i) : q13 p :=
  Sum.inr (Sum.inl (b, ⟨i, x⟩))

def q59 {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q5 i)) : q13 p :=
  if hi : i.1 = 70 then
    if hb : b.1 + 1 = p then
      Sum.inr (Sum.inr ⟨x.1, by
        simpa [q5, hi, q9, q8, q3, q2,
          q1, q0] using x.2⟩)
    else
      Sum.inr (Sum.inl (⟨b.1 + 1, by omega⟩,
        ⟨⟨0, by omega⟩, ⟨x.1, by
          simpa [q5, hi] using x.2⟩⟩))
  else
    Sum.inr (Sum.inl (b,
      ⟨⟨i.1 + 1, by omega⟩, ⟨x.1, by
        simpa [q5, hi] using x.2⟩⟩))

@[simp] theorem vertexCoord_embedPrev {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q4 i)) : q56 (q57 b i x) = x.1 := by
  unfold q57
  split
  · split <;> rfl
  · rfl

@[simp] theorem vertexCoord_embedSame {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 i) : q56 (q58 b i x) = x.1 := rfl

@[simp] theorem vertexCoord_embedNext {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q5 i)) : q56 (q59 b i x) = x.1 := by
  unfold q59
  split
  · split <;> rfl
  · rfl

theorem q60 {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q4 i)) :
    q21 (q57 b i x) + 1 = 71 * b.1 + i.1 + 1 := by
  unfold q57
  split
  · split <;> simp [q21] <;> omega
  · simp [q21]
    omega

theorem q61 {p : ℕ} (b : Fin p) (i : Fin 71) (x : q10 i) :
    q21 (q58 b i x) = 71 * b.1 + i.1 + 1 := rfl

theorem q62 {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q5 i)) :
    q21 (q59 b i x) = 71 * b.1 + i.1 + 2 := by
  unfold q59
  split
  · split <;> simp [q21] <;> omega
  · simp [q21]
    omega

@[simp] theorem vertexPart_embedPrev {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q4 i)) : q23 (q57 b i x) = x.1.1.1 := by
  unfold q57
  split
  · split <;> rfl
  · rfl

@[simp] theorem vertexPart_embedSame {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 i) : q23 (q58 b i x) = x.1.1.1 := rfl

@[simp] theorem vertexPart_embedNext {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q5 i)) : q23 (q59 b i x) = x.1.1.1 := by
  unfold q59
  split
  · split <;> rfl
  · rfl

@[simp] theorem vertexPartCount_embedPrev {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q4 i)) :
    q22 (q57 b i x) = q6 (q4 i) := by
  unfold q57
  split
  · rename_i hi
    split
    · simp [q22, q4, hi, q6, q3, q2,
        q1, q0]
    · simp [q22, q4, hi]
  · rename_i hi
    simp [q22, q4, hi]

@[simp] theorem vertexPartCount_embedSame {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 i) : q22 (q58 b i x) = q6 i := rfl

@[simp] theorem vertexPartCount_embedNext {p : ℕ} (b : Fin p) (i : Fin 71)
    (x : q10 (q5 i)) :
    q22 (q59 b i x) = q6 (q5 i) := by
  unfold q59
  split
  · rename_i hi
    split
    · simp [q22, q5, hi, q6, q3, q2,
        q1, q0]
    · simp [q22, q5, hi]
  · rename_i hi
    simp [q22, q5, hi]

def q63 {p : ℕ} (b : Fin p) (i : Fin 71) : q51 i → q13 p
  | Sum.inl x => q57 b i x
  | Sum.inr (Sum.inl x) => q58 b i x
  | Sum.inr (Sum.inr x) => q59 b i x

theorem q64 {p : ℕ} (b : Fin p) (i : Fin 71) :
    Function.Injective (q63 b i) := by
  intro x y hxy
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  · have hval : x.1 = y.1 := by
      simpa only [q63, vertexCoord_embedPrev] using congrArg q56 hxy
    exact congrArg Sum.inl (Subtype.ext hval)
  · change q57 b i x = q58 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q60 b i x
    have hy := q61 b i y
    omega
  · change q57 b i x = q59 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q60 b i x
    have hy := q62 b i y
    omega
  · change q58 b i x = q57 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q61 b i x
    have hy := q60 b i y
    omega
  · have hval : x.1 = y.1 := by
      simpa only [q63, vertexCoord_embedSame] using congrArg q56 hxy
    exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext hval))
  · change q58 b i x = q59 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q61 b i x
    have hy := q62 b i y
    omega
  · change q59 b i x = q57 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q62 b i x
    have hy := q60 b i y
    omega
  · change q59 b i x = q58 b i y at hxy
    have hp := congrArg q21 hxy
    have hx := q62 b i x
    have hy := q61 b i y
    omega
  · have hval : x.1 = y.1 := by
      simpa only [q63, vertexCoord_embedNext] using congrArg q56 hxy
    exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext hval))

theorem q65 {p : ℕ} (b : Fin p) (i : Fin 71)
    (center : q10 i) (x : q54 i center.1.1) :
    (q28 p).Adj (q58 b i center) (q63 b i x.1) := by
  rcases x with ⟨x | (x | x), hx⟩
  · change (q28 p).Adj (q58 b i center) (q57 b i x)
    rw [graph_adj]
    right
    refine ⟨?_, ?_⟩
    · have hp := q60 b i x
      rw [q61]
      simp [Nat.dist]
      omega
    · change q52 i (q4 i) center.1.1 x.1.1 at hx
      change q25 (q58 b i center) (q57 b i x)
      simpa [q25, q52] using hx
  · change (q28 p).Adj (q58 b i center) (q58 b i x)
    rw [graph_adj]
    left
    change x.1.1 ≠ center.1.1 at hx
    refine ⟨rfl, ?_⟩
    intro hnat
    exact hx (Fin.ext hnat.symm)
  · change (q28 p).Adj (q58 b i center) (q59 b i x)
    rw [graph_adj]
    right
    refine ⟨?_, ?_⟩
    · have hp := q62 b i x
      rw [q61]
      simp [Nat.dist]
      omega
    · change q52 i (q5 i) center.1.1 x.1.1 at hx
      change q25 (q58 b i center) (q59 b i x)
      simpa [q25, q52] using hx

def q66 {p : ℕ} (b : Fin p) (i : Fin 71) (center : q10 i) :
    q54 i center.1.1 ↪ (q28 p).neighborSet (q58 b i center) where
  toFun x := ⟨q63 b i x.1, q65 b i center x⟩
  inj' h := by
    intro y hxy
    apply Subtype.ext
    exact q64 b i (congrArg Subtype.val hxy)

theorem q67 {p : ℕ} (b : Fin p) (i : Fin 71) (v : q10 i) :
    800 ≤ (q28 p).degree (q58 b i v) := by
  have hv := v.2
  unfold q9 at hv
  have hvpos : 0 < q8 i v.1.1 := by omega
  have hcard := q55 i v.1.1 hvpos
  have hle := Fintype.card_le_of_injective
    (q66 b i v) (q66 b i v).injective
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hcard.trans hle

abbrev q68 := q11 ⊕ q11

def q69 (a : Fin 5) : q68 → Prop
  | Sum.inl x => x.1.1 ≠ a
  | Sum.inr _ => True

instance (a : Fin 5) : DecidablePred (q69 a) := fun x => by
  rcases x with x | x <;> simp only [q69] <;> infer_instance

abbrev q70 (a : Fin 5) := {x : q68 // q69 a x}

theorem q71 :
    ∀ a : Fin 5, 0 < q8 ⟨0, by omega⟩ a →
      Fintype.card (q70 a) = 800 := by
  decide

def q72 {p : ℕ} (hp : 0 < p) : q68 → q13 p
  | Sum.inl x => Sum.inl x
  | Sum.inr x => q58 (q38 hp) ⟨0, by omega⟩ x

theorem q73 {p : ℕ} (hp : 0 < p) :
    Function.Injective (q72 hp) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · contradiction
  · contradiction
  · have hc := congrArg q56 h
    exact congrArg Sum.inr (Subtype.ext (by simpa [q72] using hc))

theorem q74 {p : ℕ} (hp : 0 < p) (center : q11)
    (x : q70 center.1.1) :
    (q28 p).Adj (Sum.inl center) (q72 hp x.1) := by
  rcases x with ⟨x | x, hx⟩
  · rw [graph_adj]
    left
    refine ⟨rfl, ?_⟩
    intro hnat
    exact hx (Fin.ext hnat.symm)
  · rw [graph_adj]
    right
    refine ⟨?_, ?_⟩
    · change Nat.dist 0 1 = 1
      decide
    · change q25 (Sum.inl center)
        (q58 (q38 hp) ⟨0, by omega⟩ x)
      intro h
      rcases h with ⟨hs, _, _⟩
      norm_num [q22, q58, q6, q3, q2,
        q1, q0] at hs

def q75 {p : ℕ} (hp : 0 < p) (center : q11) :
    q70 center.1.1 ↪ (q28 p).neighborSet (Sum.inl center) where
  toFun x := ⟨q72 hp x.1, q74 hp center x⟩
  inj' x := by
    intro y hxy
    apply Subtype.ext
    exact q73 hp (congrArg Subtype.val hxy)

def q76 (x : q11) : q10 ⟨70, by omega⟩ :=
  ⟨x.1, by
    simpa [q9, q8, q3, q2, q1, q0] using x.2⟩

def q77 {p : ℕ} (hp : 0 < p) : q68 → q13 p
  | Sum.inl x => Sum.inr (Sum.inr x)
  | Sum.inr x => q58 (q39 hp) ⟨70, by omega⟩ (q76 x)

theorem q78 {p : ℕ} (hp : 0 < p) :
    Function.Injective (q77 hp) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (Sum.inr.inj (Sum.inr.inj h))
  · change Sum.inr (Sum.inr x) =
      q58 (q39 hp) ⟨70, by omega⟩ (q76 y) at h
    simp [q58] at h
  · change q58 (q39 hp) ⟨70, by omega⟩ (q76 x) =
      Sum.inr (Sum.inr y) at h
    simp [q58] at h
  · have hc := congrArg q56 h
    apply congrArg Sum.inr
    apply Subtype.ext
    simpa [q77, q76] using hc

theorem q79 {p : ℕ} (hp : 0 < p) (center : q11)
    (x : q70 center.1.1) :
    (q28 p).Adj (Sum.inr (Sum.inr center)) (q77 hp x.1) := by
  rcases x with ⟨x | x, hx⟩
  · rw [graph_adj]
    left
    refine ⟨rfl, ?_⟩
    intro hnat
    exact hx (Fin.ext hnat.symm)
  · rw [graph_adj]
    right
    refine ⟨?_, ?_⟩
    · change Nat.dist (71 * p + 1) (71 * (p - 1) + 71) = 1
      simp [Nat.dist]
      omega
    · change q25 (Sum.inr (Sum.inr center))
        (q58 (q39 hp) ⟨70, by omega⟩ (q76 x))
      intro h
      rcases h with ⟨hs, _, _⟩
      norm_num [q22, q58, q6, q3, q2,
        q1, q0, q76] at hs

def q80 {p : ℕ} (hp : 0 < p) (center : q11) :
    q70 center.1.1 ↪ (q28 p).neighborSet (Sum.inr (Sum.inr center)) where
  toFun x := ⟨q77 hp x.1, q79 hp center x⟩
  inj' x := by
    intro y hxy
    apply Subtype.ext
    exact q78 hp (congrArg Subtype.val hxy)

theorem q81 {p : ℕ} (hp : 0 < p) (v : q11) :
    800 ≤ (q28 p).degree (Sum.inl v) := by
  have hv := v.2
  unfold q9 at hv
  have hvpos : 0 < q8 ⟨0, by omega⟩ v.1.1 := by omega
  have hcard := q71 v.1.1 hvpos
  have hle := Fintype.card_le_of_injective
    (q75 hp v) (q75 hp v).injective
  rw [hcard] at hle
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hle

theorem q82 {p : ℕ} (hp : 0 < p) (v : q11) :
    800 ≤ (q28 p).degree (Sum.inr (Sum.inr v)) := by
  have hv := v.2
  unfold q9 at hv
  have hvpos : 0 < q8 ⟨0, by omega⟩ v.1.1 := by omega
  have hcard := q71 v.1.1 hvpos
  have hle := Fintype.card_le_of_injective
    (q80 hp v) (q80 hp v).injective
  rw [hcard] at hle
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hle

theorem q83 {p : ℕ} (hp : 0 < p) (v : q13 p) :
    800 ≤ (q28 p).degree v := by
  rcases v with v | ⟨⟨b, i, v⟩ | v⟩
  · exact q81 hp v
  · exact q67 b i v
  · exact q82 hp v

theorem q84 {p : ℕ} (hp : 0 < p)
    (w : (q28 p).neighborSet (q30 p)) :
    ∃ x : q70 ⟨0, by omega⟩,
      (q75 hp (q29 ⟨0, by omega⟩)) x = w := by
  rcases w with ⟨w, hw⟩
  change q26 (q30 p) w at hw
  rcases w with x | (⟨b, ⟨i, x⟩⟩ | x)
  · rcases hw with hw | hw
    · let z : q70 ⟨0, by omega⟩ := ⟨Sum.inl x, by
        change x.1.1 ≠ ⟨0, by omega⟩
        intro hx
        apply hw.2
        change 0 = x.1.1.1
        exact (congrArg Fin.val hx).symm⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      rfl
    · simp [q30, q21, Nat.dist] at hw
  · rcases hw with hw | hw
    · simp [q30, q21] at hw
    · have hpos : 71 * b.1 + i.1 + 1 = 1 := by
        simpa [q30, q21, Nat.dist] using hw.1
      have hbval : b.1 = 0 := by omega
      have hival : i.1 = 0 := by omega
      have hb : b = q38 hp := Fin.ext hbval
      have hi : i = (0 : Fin 71) := Fin.ext hival
      subst b
      subst i
      let z : q70 ⟨0, by omega⟩ := ⟨Sum.inr x, by trivial⟩
      refine ⟨z, ?_⟩
      apply Subtype.ext
      rfl
  · rcases hw with hw | hw
    · simp [q30, q21] at hw
    · have hpos : 71 * p + 1 = 1 := by
        simpa [q30, q21, Nat.dist] using hw.1
      omega

theorem q85 {p : ℕ} (hp : 0 < p) :
    (q28 p).degree (q30 p) ≤ 800 := by
  have hsurj : Function.Surjective
      (q75 hp (q29 (0 : Fin 71))) :=
    q84 hp
  have hle := Fintype.card_le_of_surjective
    (q75 hp (q29 (0 : Fin 71))) hsurj
  have hcard : Fintype.card
      (q70 (q29 (0 : Fin 71)).1.1) = 800 := by
    apply q71
    exact q19 (0 : Fin 71)
  rw [hcard] at hle
  change (q28 p).degree (Sum.inl (q29 (0 : Fin 71))) ≤ 800
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hle

theorem q86 {p : ℕ} (hp : 0 < p) : (q28 p).minDegree = 800 := by
  letI : Nonempty (q13 p) := ⟨q30 p⟩
  apply Nat.le_antisymm
  · exact (q28 p).minDegree_le_degree (q30 p) |>.trans (q85 hp)
  · exact (q28 p).le_minDegree_of_forall_le_degree 800 (q83 hp)

theorem q87 {p : ℕ} (v : q13 p) :
    q23 v < q22 v := by
  rcases v with v | (⟨b, ⟨i, v⟩⟩ | v)
  · simpa [q23, q22] using
      q20 (0 : Fin 71) v.1 v.2
  · simpa [q23, q22] using q20 i v.1 v.2
  · simpa [q23, q22] using
      q20 (0 : Fin 71) v.1 v.2

theorem q88 {p : ℕ} {v w : q13 p}
    (h : q21 v = q21 w) : q22 v = q22 w := by
  rcases v with v | v
  · rcases w with w | w
    · rfl
    · rcases w with ⟨c, ⟨j, w⟩⟩ | w
      · simp [q21] at h
      · simp [q21] at h
  · rcases v with ⟨b, ⟨i, v⟩⟩ | v
    · rcases w with w | w
      · simp [q21] at h
      · rcases w with ⟨c, ⟨j, w⟩⟩ | w
        · have hi : i.1 = j.1 := by
            simp only [q21] at h
            omega
          exact congrArg q6 (Fin.ext hi)
        · simp [q21] at h
          omega
    · rcases w with w | w
      · simp [q21] at h
      · rcases w with ⟨c, ⟨j, w⟩⟩ | w
        · simp [q21] at h
          omega
        · rfl

theorem q89 {p : ℕ} {v w : q13 p}
    (h : q21 v + 1 = q21 w) :
    q22 v + q22 w ≤ 7 := by
  rcases v with v | v
  · rcases w with w | w
    · simp [q21] at h
    · rcases w with ⟨c, ⟨j, w⟩⟩ | w
      · have hc : c.1 = 0 := by simp [q21] at h; omega
        have hj : j.1 = 0 := by simp [q21] at h; omega
        have hjeq : j = (0 : Fin 71) := Fin.ext hj
        change q6 (0 : Fin 71) + q6 j ≤ 7
        rw [hjeq]
        norm_num [q22, q6, q3, q2, q1, q0]
      · simp [q21] at h
        have hp : p = 0 := by omega
        subst p
        norm_num [q22, q6, q3, q2, q1, q0]
  · rcases v with ⟨b, ⟨i, v⟩⟩ | v
    · rcases w with w | w
      · simp [q21] at h
      · rcases w with ⟨c, ⟨j, w⟩⟩ | w
        · have hjeq : j = q5 i := by
            apply Fin.ext
            simp only [q21] at h
            by_cases hi : i.1 = 70
            · simp [q5, hi]
              omega
            · simp [q5, hi]
              omega
          have hcount := q17 i
          simpa [q22, hjeq] using hcount
        · have hi : i.1 = 70 := by simp only [q21] at h; omega
          have hieq : i = (70 : Fin 71) := Fin.ext hi
          subst i
          norm_num [q22, q6, q3, q2, q1, q0]
    · rcases w with w | w
      · simp [q21] at h
      · rcases w with ⟨c, ⟨j, w⟩⟩ | w <;> simp [q21] at h <;> omega

def q90 {p : ℕ} (v : q13 p) : ℕ × ℕ := (q21 v, q23 v)

theorem q91 {p : ℕ} {s : Finset (q13 p)}
    (hc : (q28 p).IsClique s) : Set.InjOn q90 (↑s : Set (q13 p)) := by
  intro v hv w hw hkey
  by_contra hvw
  have hadj := hc hv hw hvw
  have hpos : q21 v = q21 w := congrArg Prod.fst hkey
  have hpart : q23 v = q23 w := congrArg Prod.snd hkey
  rcases hadj with hadj | hadj
  · exact hadj.2 hpart
  · rw [hpos, Nat.dist_self] at hadj
    omega

theorem q92 {p : ℕ} {s : Finset (q13 p)}
    (hc : (q28 p).IsClique s) (hs : s.Nonempty) :
    ∃ (u : q13 p) (hu : u ∈ s),
      ∀ v ∈ s, q21 u ≤ q21 v ∧ q21 v ≤ q21 u + 1 := by
  let positions : Finset ℕ := s.image q21
  have hpne : positions.Nonempty := hs.image q21
  let m : ℕ := positions.min' hpne
  have hmmem : m ∈ positions := Finset.min'_mem positions hpne
  obtain ⟨u, hu, hum⟩ := Finset.mem_image.mp hmmem
  refine ⟨u, hu, ?_⟩
  intro v hv
  have hmin : m ≤ q21 v :=
    Finset.min'_le positions (q21 v) (Finset.mem_image_of_mem q21 hv)
  have hdist : Nat.dist m (q21 v) ≤ 1 := by
    by_cases huv : u = v
    · subst v
      simp [hum]
    · have hadj := hc hu hv huv
      simpa [hum] using q49 hadj
  constructor
  · simpa [hum] using hmin
  · rw [Nat.dist_eq_sub_of_le hmin] at hdist
    omega

theorem q93 {p : ℕ} {v w : q13 p}
    (hpos : q21 v + 1 = q21 w)
    (hsum : q22 v + q22 w = 7)
    (hvlast : q23 v + 1 = q22 v)
    (hwlast : q23 w + 1 = q22 w) :
    ¬(q28 p).Adj v w := by
  intro hadj
  rcases hadj with hadj | hadj
  · omega
  · exact hadj.2 ⟨hsum, hvlast, hwlast⟩

theorem q94 {p : ℕ} {s : Finset (q13 p)}
    (hc : (q28 p).IsClique s) : s.card ≤ 6 := by
  by_cases hsempty : s = ∅
  · simp [hsempty]
  have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsempty
  obtain ⟨u, hu, hwindow⟩ := q92 hc hsne
  have hpos (x : {v // v ∈ s}) :
      q21 x.1 = q21 u ∨ q21 x.1 = q21 u + 1 := by
    have hx := hwindow x.1 x.2
    omega
  by_cases hupp : ∃ w ∈ s, q21 w = q21 u + 1
  · obtain ⟨w, hw, hwpos⟩ := hupp
    have hsumle : q22 u + q22 w ≤ 7 := by
      apply q89
      omega
    by_cases hsum6 : q22 u + q22 w ≤ 6
    · let rawColor : {v // v ∈ s} → ℕ := fun x =>
        if q21 x.1 = q21 u then q23 x.1
        else q22 u + q23 x.1
      have hraw_lt (x : {v // v ∈ s}) : rawColor x < 6 := by
        have hxpart := q87 x.1
        have hxpos := hpos x
        by_cases hxlow : q21 x.1 = q21 u
        · have huq := q24 u
          have hxu := q88 hxlow
          simp [rawColor, hxlow]
          rw [hxu] at hxpart
          omega
        · have hxupper : q21 x.1 = q21 w := by omega
          have hxq := q88 hxupper
          simp [rawColor, hxlow]
          rw [hxq] at hxpart
          omega
      let color : {v // v ∈ s} → Fin 6 := fun x => ⟨rawColor x, hraw_lt x⟩
      have hcolorinj : Function.Injective color := by
        intro x y hxy
        have hraw : rawColor x = rawColor y := congrArg Fin.val hxy
        have hxpos := hpos x
        have hypos := hpos y
        by_cases hxlow : q21 x.1 = q21 u <;>
          by_cases hylow : q21 y.1 = q21 u
        · apply Subtype.ext
          apply q91 hc x.2 y.2
          apply Prod.ext
          · exact hxlow.trans hylow.symm
          · simpa [q90, rawColor, hxlow, hylow] using hraw
        · have hypart := q87 y.1
          have hyupper : q21 y.1 = q21 w := by omega
          have hyq := q88 hyupper
          simp [rawColor, hxlow, hylow] at hraw
          have hxpart := q87 x.1
          have hxu := q88 hxlow
          omega
        · have hxpart := q87 x.1
          have hxupper : q21 x.1 = q21 w := by omega
          have hxq := q88 hxupper
          simp [rawColor, hxlow, hylow] at hraw
          have hypart := q87 y.1
          have hyu := q88 hylow
          omega
        · have hxupper : q21 x.1 = q21 w := by omega
          have hyupper : q21 y.1 = q21 w := by omega
          apply Subtype.ext
          apply q91 hc x.2 y.2
          apply Prod.ext
          · exact hxupper.trans hyupper.symm
          · simp [rawColor, hxlow, hylow] at hraw
            change q23 x.1 = q23 y.1
            omega
      have hcard := Fintype.card_le_of_injective color hcolorinj
      simpa using hcard
    · have hsum7 : q22 u + q22 w = 7 := by omega
      have huPos : 0 < q22 u := by
        have := q87 u
        omega
      let rawColor : {v // v ∈ s} → ℕ := fun x =>
        if q21 x.1 = q21 u then q23 x.1
        else if q23 x.1 + 1 = q22 x.1 then
          q22 u - 1
        else q22 u + q23 x.1
      have hraw_lt (x : {v // v ∈ s}) : rawColor x < 6 := by
        have hxpart := q87 x.1
        have hxpos := hpos x
        by_cases hxlow : q21 x.1 = q21 u
        · have huq := q24 u
          have hxu := q88 hxlow
          simp [rawColor, hxlow]
          rw [hxu] at hxpart
          omega
        · have hxupper : q21 x.1 = q21 w := by omega
          have hxq := q88 hxupper
          by_cases hxlast : q23 x.1 + 1 = q22 x.1
          · simp [rawColor, hxlow, hxlast]
            omega
          · simp [rawColor, hxlow, hxlast]
            rw [hxq] at hxpart
            omega
      let color : {v // v ∈ s} → Fin 6 := fun x => ⟨rawColor x, hraw_lt x⟩
      have hcolorinj : Function.Injective color := by
        intro x y hxy
        have hraw : rawColor x = rawColor y := congrArg Fin.val hxy
        have hxpos := hpos x
        have hypos := hpos y
        have hxpart := q87 x.1
        have hypart := q87 y.1
        by_cases hxlow : q21 x.1 = q21 u <;>
          by_cases hylow : q21 y.1 = q21 u
        · apply Subtype.ext
          apply q91 hc x.2 y.2
          apply Prod.ext
          · exact hxlow.trans hylow.symm
          · simpa [q90, rawColor, hxlow, hylow] using hraw
        · have hyupper : q21 y.1 = q21 w := by omega
          have hyq := q88 hyupper
          have hxu := q88 hxlow
          by_cases hylast : q23 y.1 + 1 = q22 y.1
          · have hxlast : q23 x.1 + 1 = q22 x.1 := by
              simp [rawColor, hxlow, hylow, hylast] at hraw
              omega
            have hne : x.1 ≠ y.1 := by
              intro h
              have := congrArg q21 h
              omega
            have hadj := hc x.2 y.2 hne
            exact False.elim
              ((q93 (p := p) (v := x.1) (w := y.1)
                (by omega) (by omega) hxlast hylast) hadj)
          · simp [rawColor, hxlow, hylow, hylast] at hraw
            omega
        · have hxupper : q21 x.1 = q21 w := by omega
          have hxq := q88 hxupper
          have hyu := q88 hylow
          by_cases hxlast : q23 x.1 + 1 = q22 x.1
          · have hylast : q23 y.1 + 1 = q22 y.1 := by
              simp [rawColor, hxlow, hylow, hxlast] at hraw
              omega
            have hne : y.1 ≠ x.1 := by
              intro h
              have := congrArg q21 h
              omega
            have hadj := hc y.2 x.2 hne
            exact False.elim
              ((q93 (p := p) (v := y.1) (w := x.1)
                (by omega) (by omega) hylast hxlast) hadj)
          · simp [rawColor, hxlow, hylow, hxlast] at hraw
            omega
        · have hxupper : q21 x.1 = q21 w := by omega
          have hyupper : q21 y.1 = q21 w := by omega
          have hxq := q88 hxupper
          have hyq := q88 hyupper
          by_cases hxlast : q23 x.1 + 1 = q22 x.1 <;>
            by_cases hylast : q23 y.1 + 1 = q22 y.1
          · apply Subtype.ext
            apply q91 hc x.2 y.2
            apply Prod.ext
            · exact hxupper.trans hyupper.symm
            · change q23 x.1 = q23 y.1
              omega
          · simp [rawColor, hxlow, hylow, hxlast, hylast] at hraw
            omega
          · simp [rawColor, hxlow, hylow, hxlast, hylast] at hraw
            omega
          · apply Subtype.ext
            apply q91 hc x.2 y.2
            apply Prod.ext
            · exact hxupper.trans hyupper.symm
            · simp [rawColor, hxlow, hylow, hxlast, hylast] at hraw
              change q23 x.1 = q23 y.1
              omega
      have hcard := Fintype.card_le_of_injective color hcolorinj
      simpa using hcard
  · let color : {v // v ∈ s} → Fin 6 := fun x =>
      ⟨q23 x.1, by
        have hx := q87 x.1
        have hq := q24 x.1
        omega⟩
    have hsame (x : {v // v ∈ s}) : q21 x.1 = q21 u := by
      rcases hpos x with hx | hx
      · exact hx
      · exact False.elim (hupp ⟨x.1, x.2, hx⟩)
    have hcolorinj : Function.Injective color := by
      intro x y hxy
      apply Subtype.ext
      apply q91 hc x.2 y.2
      apply Prod.ext
      · exact (hsame x).trans (hsame y).symm
      · exact congrArg Fin.val hxy
    have hcard := Fintype.card_le_of_injective color hcolorinj
    simpa using hcard

theorem q95 (p : ℕ) : (q28 p).CliqueFree 7 := by
  intro s hs
  have hle := q94 hs.1
  have heq := hs.card_eq
  omega

end Erdos612K7

namespace Erdos612K7

end Erdos612K7

namespace Erdos612

end Erdos612

namespace Erdos612K7

noncomputable def q96 (p : ℕ) :
    q13 p ≃ Fin (Fintype.card (q13 p)) := Fintype.equivFin _

noncomputable def q97 (p : ℕ) :
    SimpleGraph (Fin (Fintype.card (q13 p))) :=
  (q28 p).map (q96 p).toEmbedding

noncomputable def q98 (p : ℕ) : q28 p ≃g q97 p :=
  SimpleGraph.Iso.map (q96 p) (q28 p)

noncomputable instance graphFin_decidableAdj (p : ℕ) :
    DecidableRel (q97 p).Adj := Classical.decRel _

theorem q99 {p : ℕ} (hp : 0 < p) : (q97 p).Connected :=
  (q98 p).connected_iff.mp (q48 hp)

theorem q100 (p : ℕ) : (q97 p).CliqueFree 7 := by
  letI : Nonempty (q13 p) := ⟨q30 p⟩
  rw [q97, SimpleGraph.cliqueFree_map_iff]
  exact q95 p

theorem q101 {p : ℕ} (hp : 0 < p) :
    (q97 p).minDegree = 800 := by
  rw [← (q98 p).minDegree_eq]
  exact q86 hp

theorem q102 {p : ℕ} (hp : 0 < p) :
    71 * p + 1 ≤
      (q97 p).dist
        (q96 p (q30 p)) (q96 p (q32 p)) := by
  obtain ⟨W, hW⟩ := (q99 hp).exists_walk_length_eq_dist
    (q96 p (q30 p)) (q96 p (q32 p))
  let W' := W.map (q98 p).symm.toHom
  have hleft :
      (q98 p).symm.toHom (q96 p (q30 p)) = q30 p := by
    change (q96 p).symm (q96 p (q30 p)) = q30 p
    exact (q96 p).symm_apply_apply (q30 p)
  have hright :
      (q98 p).symm.toHom (q96 p (q32 p)) = q32 p := by
    change (q96 p).symm (q96 p (q32 p)) = q32 p
    exact (q96 p).symm_apply_apply (q32 p)
  have hW' :
      Nat.dist (q21 (q30 p)) (q21 (q32 p)) ≤ W'.length :=
    by
      simpa only [hleft, hright] using q50 W'
  calc
    71 * p + 1 = Nat.dist (q21 (q30 p)) (q21 (q32 p)) := by
      simp [Nat.dist]
    _ ≤ W'.length := hW'
    _ = W.length := by simp [W']
    _ = (q97 p).dist
          (q96 p (q30 p)) (q96 p (q32 p)) := hW

theorem q103 {p : ℕ} (hp : 0 < p) :
    71 * p + 1 ≤ (q97 p).diam := by
  have hc := q99 hp
  letI : Nonempty (Fin (Fintype.card (q13 p))) := hc.nonempty
  have htop : (q97 p).ediam ≠ ⊤ :=
    (SimpleGraph.connected_iff_ediam_ne_top).mp hc
  exact (q102 hp).trans (SimpleGraph.dist_le_diam htop)

end Erdos612K7

namespace Erdos612

end Erdos612

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_612.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 3 (by norm_num) 800 (by norm_num)
  obtain ⟨N, hCN⟩ := exists_nat_ge C
  let p := 75 * (N + 3)
  have hp : 0 < p := by simp [p]
  have hconn := Erdos612K7.q99 hp
  have hfree := Erdos612K7.q100 p
  have hmin := Erdos612K7.q101 hp
  have hupper := hC (Fintype.card (Erdos612K7.q13 p)) (Erdos612K7.q97 p) hconn hfree hmin
  have hcardR : (Fintype.card (Erdos612K7.q13 p) : ℝ) = (21296 * p + 960 : ℕ) := by
    exact_mod_cast Erdos612K7.q16 p
  rw [hcardR] at hupper
  push_cast at hupper
  have hdiam := Erdos612K7.q103 hp
  have hdiamR : (71 * p + 1 : ℝ) ≤ ((Erdos612K7.q97 p).diam : ℝ) := by
    exact_mod_cast hdiam
  have hgap : (N : ℝ) <
      (71 * p + 1 : ℝ) - (8 / 3 : ℝ) * ((21296 * p + 960 : ℝ) / 800) := by
    dsimp [p]
    push_cast
    norm_num
    linarith
  norm_num at hupper
  linarith

end
end
