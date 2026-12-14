import OMAReductions.R_arxiv_2302_11668_R1_H1_R1
import Mathlib.Tactic

-- ===== Layer0.lean =====
/-!
Project FDN, H1, package G1-A, Layer 0 (interface v1): f-dominating r-colourings as finite
weighted families of vertex sets.

Conventions.
* Everything lives in one ambient vertex type `V` with a fixed graph `G`; a colouring lives on a
  vertex set `C : Finset V` (think: the induced subgraph `G[C]`). Its weight `w : Finset V → ℝ`
  is supported on subsets of `C`. A vertex `v ∈ C` is dominated by `S ⊆ C` iff `v ∈ S` or some
  `u ∈ S` is adjacent to `v`; since `S ⊆ C` only neighbours inside `C` count, exactly as in `G[C]`.
* `IsFDomColOn G C f r w`: `w ≥ 0`, supported on subsets of `C`, total weight `1`, every `v ∈ C`
  has load (probability of `v ∈ D`) exactly `r`, and is dominated with probability `≥ f v`.
  The paper's f-dominating r-colouring of G[C].
* Weights are real; computed certificates enter through a rational checker (layer 1, later).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pushforward of weights along a map of vertex sets. -/
noncomputable def push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) : ℝ :=
  ∑ S : Finset α, if φ S = T then w S else 0

lemma sum_push {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (P : Finset β → Prop) [DecidablePred P] :
    ∑ T : Finset β, (if P T then push φ w T else 0) = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
  unfold push
  calc ∑ T : Finset β, (if P T then ∑ S : Finset α, (if φ S = T then w S else 0) else 0)
      = ∑ T : Finset β, ∑ S : Finset α, (if φ S = T then (if P T then w S else 0) else 0) := by
        apply Finset.sum_congr rfl; intro T _
        by_cases hP : P T
        · simp only [hP, if_true]
        · simp only [hP, if_false]; symm; apply Finset.sum_eq_zero; intro S _; split_ifs <;> rfl
    _ = ∑ S : Finset α, ∑ T : Finset β, (if φ S = T then (if P T then w S else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ S : Finset α, (if P (φ S) then w S else 0) := by
        apply Finset.sum_congr rfl; intro S _
        rw [Finset.sum_ite_eq]; simp

lemma push_nonneg {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (hw : ∀ S, 0 ≤ w S) (T : Finset β) :
    0 ≤ push φ w T :=
  Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw S]

lemma push_ne_zero {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (φ : Finset α → Finset β) (w : Finset α → ℝ) (T : Finset β) (h : push φ w T ≠ 0) :
    ∃ S, φ S = T ∧ w S ≠ 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : φ S = T
  · rw [if_pos e] at hS; exact ⟨S, e, hS⟩
  · rw [if_neg e] at hS; exact absurd rfl hS

lemma sum_ite_mono {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ S, 0 ≤ w S) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ S, w S ≠ 0 → P S → Q S) :
    ∑ S, (if P S then w S else 0) ≤ ∑ S, (if Q S then w S else 0) := by
  apply Finset.sum_le_sum; intro S _
  by_cases h0 : w S = 0
  · simp [h0]
  by_cases hp : P S
  · simp [hp, hPQ S h0 hp]
  · rw [if_neg hp]; split_ifs <;> simp [hw S]

/-- `S` dominates `v`: `v ∈ S` or a neighbour of `v` is in `S`. -/
def Dominates (G : SimpleGraph V) (S : Finset V) (v : V) : Prop := v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- Load of `v`: total weight of the sets containing `v`. -/
noncomputable def load (w : Finset V → ℝ) (v : V) : ℝ := ∑ S : Finset V, if v ∈ S then w S else 0

/-- Domination probability of `v`. -/
noncomputable def domProb (G : SimpleGraph V) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S : Finset V, if Dominates G S v then w S else 0

/-- An f-dominating r-colouring of `G[C]`, as a weighted family. -/
def IsFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) (w : Finset V → ℝ) :
    Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → S ⊆ C) ∧ ∑ S : Finset V, w S = 1 ∧
    (∀ v ∈ C, load w v = r) ∧ (∀ v ∈ C, f v ≤ domProb G w v)

/-- Existence form. -/
def HasFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ) : Prop :=
  ∃ w, IsFDomColOn G C f r w

/-- **Bridge.** A dominating r-colouring of the whole graph (demand 1 everywhere) gives
`1 / r ≤ fdn G`. With `r = 2/5` this is `5/2 ≤ fdn G`. -/
theorem le_fdn_of_col [Nonempty V] (G : SimpleGraph V) (r : ℝ) (hr : 0 < r)
    (h : HasFDomColOn G Finset.univ (fun _ => 1) r) : 1 / r ≤ fdn G := by
  obtain ⟨w, hw0, -, htot, hload, hdom⟩ := h
  -- all weight sits on dominating sets
  have hzero : ∀ S, ¬ IsDominating G S → w S = 0 := by
    intro S hS
    simp only [IsDominating, not_forall] at hS
    obtain ⟨v, hv⟩ := hS
    have h1 := hdom v (Finset.mem_univ v)
    have hsplit : ∑ S : Finset V, w S = domProb G w v +
        ∑ S : Finset V, (if Dominates G S v then 0 else w S) := by
      unfold domProb; rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
    have hrest : ∑ S : Finset V, (if Dominates G S v then 0 else w S) = 0 := by
      have hnn : 0 ≤ ∑ S : Finset V, (if Dominates G S v then 0 else w S) :=
        Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hw0 S]
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => by
      split_ifs <;> simp [hw0 S])).1 hrest S (Finset.mem_univ S)
    rwa [if_neg (show ¬ Dominates G S v from hv)] at this
  have hbdd : BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧
      (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro t ⟨p, hp0, hpd, hpc, rfl⟩
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have key : ∀ S : Finset V, p S ≤ ∑ x : V, (if x ∈ S then p S else 0) := by
      intro S
      by_cases hS : IsDominating G S
      · obtain ⟨x, hx⟩ : S.Nonempty := by
          rcases hS v₀ with h | ⟨u, hu, -⟩
          · exact ⟨v₀, h⟩
          · exact ⟨u, hu⟩
        calc p S = (if x ∈ S then p S else 0) := by simp [hx]
          _ ≤ ∑ y : V, (if y ∈ S then p S else 0) :=
            Finset.single_le_sum (f := fun y => if y ∈ S then p S else 0)
              (fun y _ => by split_ifs <;> simp [hp0 S]) (Finset.mem_univ x)
      · rw [hpd S hS]; exact Finset.sum_nonneg fun y _ => by split_ifs <;> simp
    calc ∑ S, p S ≤ ∑ S : Finset V, ∑ x : V, (if x ∈ S then p S else 0) :=
          Finset.sum_le_sum fun S _ => key S
      _ = ∑ x : V, ∑ S : Finset V, (if x ∈ S then p S else 0) := Finset.sum_comm
      _ ≤ ∑ x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ => hpc x
      _ = Fintype.card V := by simp
  apply le_csSup hbdd
  refine ⟨fun S => w S / r, fun S => div_nonneg (hw0 S) hr.le,
    fun S hS => by show w S / r = 0; rw [hzero S hS, zero_div], fun v => ?_, ?_⟩
  · have := hload v (Finset.mem_univ v)
    unfold load at this
    have e : ∑ S : Finset V, (if v ∈ S then w S / r else 0) =
        (∑ S : Finset V, if v ∈ S then w S else 0) / r := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
    rw [e, this, div_self hr.ne']
  · rw [← Finset.sum_div, htot]

/-- **Mixture** of two colourings of the same `G[C]`. -/
theorem IsFDomColOn.mix {G : SimpleGraph V} {C : Finset V} {f g : V → ℝ} {r s : ℝ}
    {w₁ w₂ : Finset V → ℝ} (h₁ : IsFDomColOn G C f r w₁) (h₂ : IsFDomColOn G C g s w₂)
    (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsFDomColOn G C (fun v => α * f v + (1 - α) * g v) (α * r + (1 - α) * s)
      (fun S => α * w₁ S + (1 - α) * w₂ S) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h₁
  obtain ⟨b0, b1, b2, b3, b4⟩ := h₂
  have lin : ∀ (P : Finset V → Prop) [DecidablePred P], ∑ S : Finset V,
      (if P S then α * w₁ S + (1 - α) * w₂ S else 0) =
      α * (∑ S : Finset V, if P S then w₁ S else 0) +
        (1 - α) * (∑ S : Finset V, if P S then w₂ S else 0) := by
    intro P _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp
  refine ⟨fun S => add_nonneg (mul_nonneg h0 (a0 S)) (mul_nonneg (by linarith) (b0 S)),
    fun S hS => ?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases h : w₁ S = 0
    · have : w₂ S ≠ 0 := fun h' => hS (by simp [h, h'])
      exact b1 S this
    · exact a1 S h
  · have := lin (fun _ => True); simp only [if_true] at this
    rw [this, a2, b2]; ring
  · unfold load; rw [lin (fun S => v ∈ S)]
    have e1 := a3 v hv; have e2 := b3 v hv; unfold load at e1 e2; rw [e1, e2]
  · unfold domProb; rw [lin (fun S => Dominates G S v)]
    have e1 := a4 v hv; have e2 := b4 v hv; unfold domProb at e1 e2
    have : 0 ≤ 1 - α := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_left e2 this]

/-- **Weaker demand.** -/
theorem IsFDomColOn.mono_demand {G : SimpleGraph V} {C : Finset V} {f g : V → ℝ} {r : ℝ}
    {w : Finset V → ℝ} (h : IsFDomColOn G C g r w) (hfg : ∀ v ∈ C, f v ≤ g v) :
    IsFDomColOn G C f r w := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  exact ⟨a0, a1, a2, a3, fun v hv => (hfg v hv).trans (a4 v hv)⟩

/-- **More edges.** A colouring of `G[C]` is one of `G'[C]` when `G ≤ G'`. -/
theorem IsFDomColOn.mono_graph {G G' : SimpleGraph V} (hGG : G ≤ G') {C : Finset V}
    {f : V → ℝ} {r : ℝ} {w : Finset V → ℝ} (h : IsFDomColOn G C f r w) :
    IsFDomColOn G' C f r w := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  refine ⟨a0, a1, a2, a3, fun v hv => (a4 v hv).trans ?_⟩
  unfold domProb
  apply sum_ite_mono w a0
  intro S _ h
  rcases h with h | ⟨u, hu, huv⟩
  · exact Or.inl h
  · exact Or.inr ⟨u, hu, hGG huv⟩

/-- **Relabelling** along an embedding `e : W ↪ V` that maps edges of `H` to edges of `G`: a
colouring of `H` (on all of `W`) pushes forward to one of `G[e(W)]`, with any demand `f'`
bounded by `f ∘ e` on the image. -/
theorem HasFDomColOn.map {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : W ↪ V) (he : ∀ a b, H.Adj a b → G.Adj (e a) (e b))
    {f : W → ℝ} {r : ℝ} (h : HasFDomColOn H Finset.univ f r)
    (f' : V → ℝ) (hf' : ∀ a, f' (e a) ≤ f a) :
    HasFDomColOn G (Finset.univ.map e) f' r := by
  obtain ⟨w, a0, -, a2, a3, a4⟩ := h
  refine ⟨push (fun S => S.map e) w, push_nonneg _ w a0, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, rfl, -⟩ := push_ne_zero _ w T hT
    exact Finset.map_subset_map.2 (Finset.subset_univ S)
  · have := sum_push (fun S => S.map e) w (fun _ => True)
    simp only [if_true] at this; rw [this, a2]
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    unfold load
    rw [sum_push (fun S => S.map e) w (fun T => e a ∈ T)]
    have := a3 a (Finset.mem_univ a); unfold load at this
    rw [← this]
    apply Finset.sum_congr rfl; intro S _
    simp [Finset.mem_map' e]
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    refine (hf' a).trans ((a4 a (Finset.mem_univ a)).trans ?_)
    unfold domProb
    rw [sum_push (fun S => S.map e) w (fun T => Dominates G T (e a))]
    apply sum_ite_mono w a0
    intro S _ h
    rcases h with h | ⟨u, hu, hua⟩
    · exact Or.inl (Finset.mem_map_of_mem e h)
    · exact Or.inr ⟨e u, Finset.mem_map_of_mem e hu, he u a hua⟩

end OMA.FDN1

-- ===== Layer1.lean =====
/-!
Project FDN, H1, package G1-A, layer 1: kernel-checkable certificates of exact-load
f-dominating colourings of mask graphs (the interface for the small-graph table).

Encoding (same as H2's `Common.lean`): `edgeIdx n i j = i * (2n - i - 1) / 2 + (j - i - 1)`,
lex order; `maskGraph n m : SimpleGraph (Fin n)`; a vertex set is a bitmask.
Certificate: `d : ℕ` and `L : List (ℕ × ℕ)` of (set mask, weight numerator), weights `w / d`.
`certCol n m rnum rden fnums fden d L = true` checks: positivity; the weights sum to exactly `d`;
every vertex `v < n` has load exactly `rnum / rden` (`load·rden = rnum·d`); and is dominated with
weight at least `fnums[v] / fden` (`fnums[v]·d ≤ dom·fden`; missing entries mean demand 0).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

def edgeIdx (n i j : ℕ) : ℕ := i * (2 * n - i - 1) / 2 + (j - i - 1)

def maskAdj (n m a b : ℕ) : Bool := a != b && m.testBit (edgeIdx n (min a b) (max a b))

lemma maskAdj_comm (n m a b : ℕ) : maskAdj n m a b = maskAdj n m b a := by
  unfold maskAdj; rw [min_comm, max_comm, bne_comm]

def maskGraph (n m : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.mk (fun a b : Fin n => maskAdj n m a.1 b.1 = true)
    ⟨fun a b (h : maskAdj n m a.1 b.1 = true) => show maskAdj n m b.1 a.1 = true by
      rw [maskAdj_comm]; exact h⟩
    ⟨fun a h => by simp [maskAdj] at h⟩

instance (n m : ℕ) : DecidableRel (maskGraph n m).Adj :=
  fun a b => decEq (maskAdj n m a.1 b.1) true

def toSet (n x : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => x.testBit v.1

/-- `x` (a vertex mask) dominates `v` in the mask graph. -/
def domAtB (n m x v : ℕ) : Bool :=
  x.testBit v || (List.range n).any fun u => x.testBit u && maskAdj n m u v

/-- Total weight of the listed sets satisfying `P`. -/
def wsum (L : List (ℕ × ℕ)) (P : ℕ → Bool) : ℕ := ((L.filter fun p => P p.1).map Prod.snd).sum

def certCol (n m rnum rden : ℕ) (fnums : List ℕ) (fden d : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  0 < n && 0 < d && 0 < rden && 0 < fden && (L.map Prod.snd).sum == d &&
    (List.range n).all fun v =>
      wsum L (fun x => x.testBit v) * rden == rnum * d &&
        decide (fnums.getD v 0 * d ≤ wsum L (fun x => domAtB n m x v) * fden)

noncomputable def certW (n d : ℕ) (L : List (ℕ × ℕ)) (S : Finset (Fin n)) : ℝ :=
  (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum

lemma certW_nonneg (n d : ℕ) (L : List (ℕ × ℕ)) (S : Finset (Fin n)) : 0 ≤ certW n d L S := by
  unfold certW
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_nonneg ?_ ih
    split_ifs <;> positivity

/-- Sums of the certificate weights over any family of sets collapse onto the list. -/
lemma certW_sum_ite (n d : ℕ) (L : List (ℕ × ℕ)) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ∑ S, (if P S then certW n d L S else 0) =
      (L.map fun p => if P (toSet n p.1) then (p.2 : ℝ) / d else 0).sum := by
  unfold certW
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    have split : ∀ S : Finset (Fin n), (if P S then (if toSet n p.1 = S then (p.2 : ℝ) / d
        else 0) + (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum else 0) =
        (if toSet n p.1 = S then (if P (toSet n p.1) then (p.2 : ℝ) / d else 0) else 0) +
        (if P S then (L.map fun p => if toSet n p.1 = S then (p.2 : ℝ) / d else 0).sum
          else 0) := by
      intro S
      by_cases h : toSet n p.1 = S
      · subst h; split_ifs <;> simp
      · simp only [h, if_false]; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun S _ => split S), Finset.sum_add_distrib, ih,
      Finset.sum_ite_eq]
    simp

lemma wsum_cast (L : List (ℕ × ℕ)) (P : ℕ → Bool) :
    ((wsum L P : ℕ) : ℝ) = (L.map fun p => if P p.1 then (p.2 : ℝ) else 0).sum := by
  unfold wsum
  induction L with
  | nil => simp
  | cons p L ih => by_cases h : P p.1 <;> simp [h, ih]

lemma list_map_div (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (d : ℝ) :
    (L.map fun p => f p / d).sum = (L.map f).sum / d := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih, add_div]

lemma domAtB_iff (n m x : ℕ) (v : Fin n) :
    domAtB n m x v.1 = true ↔ Dominates (maskGraph n m) (toSet n x) v := by
  unfold domAtB Dominates
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, toSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨u, hu, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨u, hu⟩, h1, h2⟩
  · rintro (h | ⟨u, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u.1, u.2, h1, h2⟩

/-- **Layer 1.** A checked certificate gives an exact-load f-dominating colouring of the mask
graph. Use with `(by decide)`. -/
theorem hasCol_of_cert (n m rnum rden : ℕ) (fnums : List ℕ) (fden d : ℕ) (L : List (ℕ × ℕ))
    (h : certCol n m rnum rden fnums fden d L = true) :
    HasFDomColOn (maskGraph n m) Finset.univ (fun v => (fnums.getD v.1 0 : ℝ) / fden)
      ((rnum : ℝ) / rden) := by
  simp only [certCol, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hn, hd⟩, hrd⟩, hfd⟩, hsum⟩, hv⟩ := h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hrdR : (0 : ℝ) < rden := by exact_mod_cast hrd
  have hfdR : (0 : ℝ) < fden := by exact_mod_cast hfd
  refine ⟨certW n d L, certW_nonneg n d L, fun S _ => Finset.subset_univ S, ?_, ?_, ?_⟩
  · have := certW_sum_ite n d L (fun _ => True)
    simp only [if_true] at this
    rw [this, list_map_div L (fun p => (p.2 : ℝ)), div_eq_one_iff_eq hdR.ne']
    have h2 : (((L.map Prod.snd).sum : ℕ) : ℝ) = d := by exact_mod_cast hsum
    rw [← h2, Nat.cast_list_sum, List.map_map]; rfl
  · intro v _
    obtain ⟨hl, -⟩ := hv v.1 v.2
    unfold load
    rw [certW_sum_ite n d L (fun S => v ∈ S)]
    have e : (L.map fun p => if v ∈ toSet n p.1 then (p.2 : ℝ) / d else 0) =
        L.map (fun p => (if (p.1.testBit v.1 : Bool) then (p.2 : ℝ) else (0 : ℝ)) / (d : ℝ)) := by
      apply List.map_congr_left; intro p _
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp
    have hw := wsum_cast L (fun x => x.testBit v.1)
    rw [e, list_map_div, ← hw, div_eq_div_iff hdR.ne' hrdR.ne']
    have : ((wsum L (fun x => x.testBit v.1) * rden : ℕ) : ℝ) = ((rnum * d : ℕ) : ℝ) := by
      exact_mod_cast hl
    push_cast at this; linarith
  · intro v _
    obtain ⟨-, hdm⟩ := hv v.1 v.2
    show (fnums.getD v.1 0 : ℝ) / fden ≤ domProb (maskGraph n m) (certW n d L) v
    unfold domProb
    rw [certW_sum_ite n d L (fun S => Dominates (maskGraph n m) S v)]
    have e : (L.map fun p => if Dominates (maskGraph n m) (toSet n p.1) v then (p.2 : ℝ) / d
        else 0) = L.map (fun p => (if domAtB n m p.1 v.1 then (p.2 : ℝ) else (0 : ℝ)) /
          (d : ℝ)) := by
      apply List.map_congr_left; intro p _
      by_cases hb : domAtB n m p.1 v.1 = true
      · rw [if_pos ((domAtB_iff n m p.1 v).1 hb), if_pos hb]
      · rw [if_neg (fun h => hb ((domAtB_iff n m p.1 v).2 h))]; simp [hb]
    have hw := wsum_cast L (fun x => domAtB n m x v.1)
    rw [e, list_map_div, ← hw, div_le_div_iff₀ hfdR hdR]
    have : ((fnums.getD v.1 0 * d : ℕ) : ℝ) ≤ ((wsum L (fun x => domAtB n m x v.1) * fden : ℕ) : ℝ) := by
      exact_mod_cast hdm
    push_cast at this; linarith

end OMA.FDN1

-- ===== Layer4Defs.lean =====
/-!
Project FDN, H1, layer 4 shared definitions (lead, v1). Every layer-4 session imports this
file; the skeleton `Layer4.lean` imports it as well as the sessions' proof files.
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

/-- The demand of Theorem 5: `4/5` at leaves, `1` elsewhere. -/
noncomputable def f5 {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℝ :=
  if G.degree v = 1 then 4 / 5 else 1

/-- Theorem 5's conclusion for `G`. -/
def T5 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  HasFDomColOn G Finset.univ (f5 G) (2 / 5)

/-- The eight graphs of the family B as lex masks `(n, mask)`: C4, K23, C7, VC4, C7+chord,
two C4 joined (C4C4e), C7X, C7XC4 (paper Figure 2; vertex order a, b, c, … = 0, 1, 2, …). -/
def badMasks : List (ℕ × ℕ) :=
  [(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645), (7, 1362529),
   (7, 1370721)]

/-- `G` is isomorphic to a graph of B. -/
def InB {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p ∈ badMasks, Nonempty (maskGraph p.1 p.2 ≃g G)

/-- Induction hypothesis plus table, for graphs with fewer than `E` edges. -/
def Good (E : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    H.Connected → 2 ≤ Fintype.card W → H.edgeFinset.card < E → ¬ InB H → T5 H

/-- The context of the minimal counterexample: `Γ` connected on at least 8 vertices, every
graph with fewer edges is good, and `Γ` itself fails. -/
structure MinCtx {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) : Prop where
  conn : Γ.Connected
  card : 8 ≤ Fintype.card V
  good : Good Γ.edgeFinset.card
  bad : ¬ T5 Γ

/-- A graph on at least 8 vertices is not in B. -/
theorem not_inB_of_card {W : Type} [Fintype W] (H : SimpleGraph W)
    (h : 8 ≤ Fintype.card W) : ¬ InB H := by
  rintro ⟨p, hp, ⟨e⟩⟩
  have hc := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_fin] at hc
  simp only [badMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hc <;> omega

/-- Table T (supplied by step A of the reduction R1.H1.R1, through `tableT_of_A`). -/
def TableT : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
    H.Connected → 2 ≤ Fintype.card W → Fintype.card W ≤ 7 → ¬ InB H → T5 H

/-- The base lemma (supplied by step B, `HammockBase`, through `baseB_of_B`). -/
def BaseB : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    HasFDomColOn G Finset.univ (fun _ => 1) (2 / 5)

end OMA.FDN1

-- ===== SmallCore.lean =====
namespace OMA.FDN1.Small
open SimpleGraph

variable {n k : Nat}

/-- Lexicographic slot for an unordered pair of distinct vertices. -/
def slot (n a b : Nat) : Nat :=
  let i := min a b
  let j := max a b
  i * (2 * n - i - 1) / 2 + (j - i - 1)

theorem slot_comm (n a b : Nat) : slot n a b = slot n b a := by
  simp [slot, min_comm, max_comm]

def graph (n mask : Nat) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ mask.testBit (slot n a.val b.val) = true
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, by rw [slot_comm n b.val a.val]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n mask : Nat) : DecidableRel (graph n mask).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ mask.testBit (slot n a.val b.val) = true))

def absent (n no : Nat) (a b : Fin n) : Bool := no.testBit (slot n a.val b.val)

/-- Upper bound graph with every still possible edge. -/
def upperGraph (n no : Nat) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ absent n no a b = false
  symm := ⟨fun a b h => ⟨h.1.symm, by simpa [absent, slot_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n no : Nat) : DecidableRel (upperGraph n no).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ absent n no a b = false))

noncomputable def leafDemand {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : Fin n) : ℝ :=
  if G.degree a = 1 then 4 / 5 else 1

def Good {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  HasFDomColOn G Finset.univ (leafDemand G) (2 / 5)

def InBlock (d : Nat) (a b : Fin n) : Prop :=
  0 < a.val ∧ a.val < b.val ∧ (b.val ≤ d ∨ d < a.val)

instance (d : Nat) (a b : Fin n) : Decidable (InBlock d a b) :=
  inferInstanceAs (Decidable (0 < a.val ∧ a.val < b.val ∧ (b.val ≤ d ∨ d < a.val)))

inductive Tree (n : Nat) where
  | take (m code : Nat)
  | exception (m code : Nat)
  | cut (side : Nat)
  | aboveDegree (v : Fin n)
  | outOfOrder (a b : Fin n)
  | split (a b : Fin n) (present absent : Tree n)

end OMA.FDN1.Small

-- ===== SmallNormalize.lean =====
namespace OMA.FDN1.Small

open SimpleGraph

end OMA.FDN1.Small

-- ===== SmallCert.lean =====
namespace OMA.FDN1.Small

def quasiNums (n d : Nat) (v : Fin n) : List Nat :=
  List.ofFn fun a : Fin n => if a = v then d else 5

theorem quasi_of_cert (n m d : Nat) (v : Fin n) (L : List (Nat × Nat))
    (h : certCol n m 2 5 (quasiNums n d v) 5 5 L = true) :
    HasFDomColOn (maskGraph n m) Finset.univ (fun a => if a = v then (d : ℝ)/5 else 1) (2/5) := by
  have hc := hasCol_of_cert n m 2 5 (quasiNums n d v) 5 5 L h
  have hEq : (fun a : Fin n => ((quasiNums n d v).getD a.val 0 : ℝ) / 5) =
      (fun a : Fin n => if a = v then (d : ℝ)/5 else 1) := by
    funext a
    have ha : a.val < (quasiNums n d v).length := by simpa [quasiNums] using a.isLt
    rw [List.getD_eq_getElem (quasiNums n d v) 0 ha]
    by_cases hv : a = v <;> norm_num [quasiNums, hv]
  change HasFDomColOn (maskGraph n m) Finset.univ
    (fun a => ((quasiNums n d v).getD a.val 0 : ℝ) / 5) (2/5) at hc
  rw [hEq] at hc
  exact hc

end OMA.FDN1.Small

-- ===== QuasiTable.lean =====
namespace OMA.FDN1.Small

set_option maxHeartbeats 3000000 in
theorem quasiC4 (v : Fin 4) :
    HasFDomColOn (maskGraph 4 45) Finset.univ
      (fun a => if a = v then (3 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 4 45 3 0 [(3, 1), (4, 2), (9, 1), (10, 1)] (by decide +kernel)
  · exact quasi_of_cert 4 45 3 1 [(3, 1), (5, 1), (6, 1), (8, 2)] (by decide +kernel)
  · exact quasi_of_cert 4 45 3 2 [(1, 2), (6, 1), (10, 1), (12, 1)] (by decide +kernel)
  · exact quasi_of_cert 4 45 3 3 [(2, 2), (5, 1), (9, 1), (12, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiK23 (v : Fin 5) :
    HasFDomColOn (maskGraph 5 413) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 5 413 4 0 [(3, 1), (4, 1), (9, 1), (20, 1), (26, 1)] (by decide +kernel)
  · exact quasi_of_cert 5 413 4 1 [(3, 2), (12, 1), (20, 1), (24, 1)] (by decide +kernel)
  · exact quasi_of_cert 5 413 4 2 [(1, 1), (3, 1), (12, 1), (20, 1), (26, 1)] (by decide +kernel)
  · exact quasi_of_cert 5 413 4 3 [(3, 1), (9, 1), (12, 1), (18, 1), (20, 1)] (by decide +kernel)
  · exact quasi_of_cert 5 413 4 4 [(3, 1), (9, 1), (10, 1), (20, 2)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiC7 (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1345633) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1345633 4 0 [(19, 1), (36, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 1 [(19, 1), (37, 1), (42, 1), (72, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 2 [(17, 1), (37, 1), (42, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 3 [(25, 1), (34, 1), (37, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 4 [(19, 1), (25, 1), (42, 1), (68, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 5 [(9, 1), (19, 1), (42, 1), (84, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345633 4 6 [(18, 1), (25, 1), (37, 1), (74, 1), (100, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasivertexgluedC4 (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1312877) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1312877 4 0 [(19, 1), (36, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 1 [(19, 1), (40, 1), (42, 1), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 2 [(17, 1), (42, 2), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 3 [(25, 1), (34, 1), (42, 1), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 4 [(25, 1), (35, 1), (42, 1), (68, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 5 [(9, 1), (35, 1), (42, 1), (84, 2)] (by decide +kernel)
  · exact quasi_of_cert 7 1312877 4 6 [(20, 1), (35, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiC7C4 (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1353825) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1353825 4 0 [(19, 1), (36, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 1 [(19, 1), (37, 1), (42, 1), (72, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 2 [(17, 1), (37, 1), (42, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 3 [(25, 1), (34, 1), (37, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 4 [(19, 1), (25, 1), (42, 1), (68, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 5 [(9, 1), (19, 1), (42, 1), (84, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1353825 4 6 [(18, 1), (25, 1), (37, 1), (74, 1), (100, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiC4C4edge (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1345645) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1345645 4 0 [(25, 1), (35, 1), (36, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 1 [(19, 1), (40, 1), (42, 1), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 2 [(17, 1), (42, 2), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 3 [(25, 1), (34, 1), (42, 1), (69, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 4 [(25, 1), (35, 1), (42, 1), (68, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 5 [(9, 1), (35, 1), (42, 1), (84, 2)] (by decide +kernel)
  · exact quasi_of_cert 7 1345645 4 6 [(18, 1), (25, 1), (42, 1), (69, 1), (100, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiC7X (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1362529) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1362529 4 0 [(19, 1), (22, 1), (40, 1), (73, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 1 [(19, 1), (37, 1), (42, 1), (72, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 2 [(17, 1), (37, 1), (42, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 3 [(22, 2), (41, 1), (73, 1), (96, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 4 [(11, 1), (25, 1), (50, 1), (68, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 5 [(9, 1), (19, 1), (42, 1), (84, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1362529 4 6 [(18, 1), (37, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)

set_option maxHeartbeats 3000000 in
theorem quasiC7XC4 (v : Fin 7) :
    HasFDomColOn (maskGraph 7 1370721) Finset.univ
      (fun a => if a = v then (4 : ℝ)/5 else 1) (2/5) := by
  fin_cases v
  · exact quasi_of_cert 7 1370721 4 0 [(11, 1), (22, 1), (36, 1), (81, 1), (104, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 1 [(19, 1), (37, 1), (42, 1), (72, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 2 [(17, 1), (37, 1), (42, 1), (74, 1), (84, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 3 [(22, 2), (33, 1), (73, 1), (104, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 4 [(6, 1), (19, 1), (25, 1), (100, 1), (104, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 5 [(9, 1), (19, 1), (42, 1), (84, 1), (100, 1)] (by decide +kernel)
  · exact quasi_of_cert 7 1370721 4 6 [(18, 1), (37, 1), (42, 1), (73, 1), (84, 1)] (by decide +kernel)

end OMA.FDN1.Small

-- ===== Gluing.lean =====
namespace OMA.FDN1.Gluing
noncomputable section
open Classical
open scoped BigOperators

inductive Tag
  | contains | meets | misses
  deriving DecidableEq

open Tag

instance : Fintype Tag where
  elems := {contains, meets, misses}
  complete i := by cases i <;> simp

lemma sum_tag (f : Tag → ℝ) :
    ∑ i, f i = f contains + f meets + f misses := by
  have h : (Finset.univ : Finset Tag) = {contains, meets, misses} := by
    rfl
  rw [h]
  simp [Finset.sum_insert, show contains ≠ meets by decide, show contains ≠ misses by decide,
    show meets ≠ misses by decide, add_assoc]

/-- The two bad events overlap only by the amount forced by the marginals. -/
def table (r b₀ b₁ c₀ c₁ : ℝ) : Tag → Tag → ℝ
  | contains, contains => r
  | meets, misses => min b₀ c₁
  | misses, meets => min c₀ b₁
  | meets, meets => b₀ - min b₀ c₁
  | misses, misses => c₀ - min c₀ b₁
  | _, _ => 0

def masses (r b c : ℝ) : Tag → ℝ
  | contains => r
  | meets => b
  | misses => c

lemma table_nonneg {r b₀ b₁ c₀ c₁ : ℝ}
    (hr : 0 ≤ r) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (i j : Tag) : 0 ≤ table r b₀ b₁ c₀ c₁ i j := by
  cases i <;> cases j <;>
    simp [table, hr, hb₀, hb₁, hc₀, hc₁, sub_nonneg]

lemma table_row (r b₀ b₁ c₀ c₁ : ℝ) (i : Tag) :
    ∑ j, table r b₀ b₁ c₀ c₁ i j = masses r b₀ c₀ i := by
  rw [sum_tag]
  cases i <;> simp [table, masses]

lemma table_col (r b₀ b₁ c₀ c₁ : ℝ) (h : b₀ + c₀ = b₁ + c₁) (j : Tag) :
    ∑ i, table r b₀ b₁ c₀ c₁ i j = masses r b₁ c₁ j := by
  rw [sum_tag]
  cases j <;> simp [table, masses] <;>
    rcases le_total b₀ c₁ with hle | hle
  all_goals
    first
    | have hle' : b₁ ≤ c₀ := by linarith
      rw [min_eq_left hle, min_eq_right hle']
      linarith
    | have hle' : c₀ ≤ b₁ := by linarith
      rw [min_eq_right hle, min_eq_left hle']
      linarith

lemma table_misses (r b₀ b₁ c₀ c₁ : ℝ) (h : r + b₀ + c₀ = 1) :
    1 - table r b₀ b₁ c₀ c₁ misses misses = min 1 (r + b₀ + b₁) := by
  simp only [table]
  rcases le_total c₀ b₁ with hle | hle
  · rw [min_eq_left hle, min_eq_left (show 1 ≤ r + b₀ + b₁ by linarith)]
    ring
  · rw [min_eq_right hle, min_eq_right (show r + b₀ + b₁ ≤ 1 by linarith)]
    linarith

section Coupling
variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

/-- Mass at each value of a finite classification. -/
def mass {X A : Type*} [Fintype X] [DecidableEq A]
    (w : X → ℝ) (tag : X → A) (i : A) : ℝ :=
  ∑ x, if tag x = i then w x else 0

omit [Fintype A] in
lemma mass_nonneg (w : X → ℝ) (tag : X → A) (hw : ∀ x, 0 ≤ w x) (i : A) :
    0 ≤ mass w tag i := by
  apply Finset.sum_nonneg
  intro x _
  split <;> simp [hw]

lemma sum_mass (w : X → ℝ) (tag : X → A) :
    ∑ i, mass w tag i = ∑ x, w x := by
  unfold mass
  rw [Finset.sum_comm]
  simp

omit [Fintype A] in
lemma weight_eq_zero (w : X → ℝ) (tag : X → A) (hw : ∀ x, 0 ≤ w x)
    (x : X) (h : mass w tag (tag x) = 0) : w x = 0 := by
  classical
  have hle : w x ≤ mass w tag (tag x) := by
    unfold mass
    calc
      w x = (if tag x = tag x then w x else 0) := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun y => if tag y = tag x then w y else 0)
        (fun y _ => by split; exact hw y; exact le_rfl) (Finset.mem_univ x)
  linarith [hw x]

def conditional (w : X → ℝ) (tag : X → A) (x : X) : ℝ :=
  w x / mass w tag (tag x)

omit [Fintype A] in
lemma conditional_sum (w : X → ℝ) (tag : X → A) (i : A) :
    mass (conditional w tag) tag i = if mass w tag i = 0 then 0 else 1 := by
  have hrewrite : mass (conditional w tag) tag i = mass w tag i / mass w tag i := by
    unfold conditional mass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · simp [h]
    · simp
  rw [hrewrite]
  split_ifs with h
  · simp [h]
  · exact div_self h

/-- Lift a coupling of tags to a coupling of all atoms. -/
def joint (w : X → ℝ) (z : Y → ℝ) (a : X → A) (b : Y → B) (t : A → B → ℝ)
    (x : X) (y : Y) : ℝ :=
  conditional w a x * conditional z b y * t (a x) (b y)

lemma mass_mul (w : X → ℝ) (tag : X → A) (f : A → ℝ) :
    ∑ x, w x * f (tag x) = ∑ i, mass w tag i * f i := by
  unfold mass
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma joint_left (w : X → ℝ) (z : Y → ℝ) (a : X → A) (b : Y → B) (t : A → B → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∀ i j, 0 ≤ t i j)
    (hrow : ∀ i, ∑ j, t i j = mass w a i)
    (hcol : ∀ j, ∑ i, t i j = mass z b j) (x : X) :
    ∑ y, joint w z a b t x y = w x := by
  classical
  have hzero (j : B) (h : mass z b j = 0) : t (a x) j = 0 := by
    have hh : t (a x) j ≤ ∑ i, t i j :=
      Finset.single_le_sum (fun i _ => ht i j) (Finset.mem_univ (a x))
    rw [hcol, h] at hh
    exact le_antisymm hh (ht _ _)
  simp only [joint, mul_assoc, ← Finset.mul_sum]
  rw [mass_mul _ b (t (a x))]
  simp_rw [conditional_sum]
  have hclean : (∑ j, (if mass z b j = 0 then 0 else 1) * t (a x) j) = ∑ j, t (a x) j := by
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with h
    · simp [hzero j h]
    · simp
  rw [hclean, hrow, conditional]
  by_cases hx : mass w a (a x) = 0
  · simp [hx, weight_eq_zero w a hw x hx]
  · exact div_mul_cancel₀ _ hx

lemma joint_right (w : X → ℝ) (z : Y → ℝ) (a : X → A) (b : Y → B) (t : A → B → ℝ)
    (hz : ∀ y, 0 ≤ z y) (ht : ∀ i j, 0 ≤ t i j)
    (hrow : ∀ i, ∑ j, t i j = mass w a i)
    (hcol : ∀ j, ∑ i, t i j = mass z b j) (y : Y) :
    ∑ x, joint w z a b t x y = z y := by
  simpa [joint, mul_comm (conditional w a _)] using
    joint_left z w b a (fun j i => t i j) hz (fun j i => ht i j) hcol hrow y

lemma joint_nonneg (w : X → ℝ) (z : Y → ℝ) (a : X → A) (b : Y → B) (t : A → B → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ y, 0 ≤ z y) (ht : ∀ i j, 0 ≤ t i j)
    (x : X) (y : Y) : 0 ≤ joint w z a b t x y := by
  exact mul_nonneg (mul_nonneg (div_nonneg (hw _) (mass_nonneg w a hw _))
    (div_nonneg (hz _) (mass_nonneg z b hz _))) (ht _ _)

lemma joint_cell (w : X → ℝ) (z : Y → ℝ) (a : X → A) (b : Y → B) (t : A → B → ℝ)
    (ht : ∀ i j, 0 ≤ t i j)
    (hrow : ∀ i, ∑ j, t i j = mass w a i)
    (hcol : ∀ j, ∑ i, t i j = mass z b j) (i : A) (j : B) :
    ∑ x, ∑ y, (if a x = i ∧ b y = j then joint w z a b t x y else 0) = t i j := by
  have eqprod :
      (∑ x, ∑ y, (if a x = i ∧ b y = j then joint w z a b t x y else 0)) =
        mass (conditional w a) a i * mass (conditional z b) b j * t i j := by
    unfold mass
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : a x = i <;> by_cases hy : b y = j <;> simp [hx, hy, joint]
  rw [eqprod, conditional_sum, conditional_sum]
  by_cases hi : mass w a i = 0
  · have hle : t i j ≤ ∑ l, t i l :=
      Finset.single_le_sum (fun l _ => ht i l) (Finset.mem_univ j)
    rw [hrow, hi] at hle
    simp [hi, le_antisymm hle (ht i j)]
  · by_cases hj : mass z b j = 0
    · have hle : t i j ≤ ∑ l, t l j :=
        Finset.single_le_sum (fun l _ => ht l j) (Finset.mem_univ i)
      rw [hcol, hj] at hle
      simp [hi, hj, le_antisymm hle (ht i j)]
    · simp [hi, hj]

end Coupling

section WeightedSets
variable {V : Type} [Fintype V] [DecidableEq V]

def classify (G : SimpleGraph V) (v : V) (S : Finset V) : Tag :=
  if v ∈ S then contains else if Dominates G S v then meets else misses

omit [Fintype V] in
lemma classify_contains (G : SimpleGraph V) (v : V) (S : Finset V) :
    classify G v S = contains ↔ v ∈ S := by
  unfold classify
  split_ifs <;> simp_all

omit [Fintype V] in
lemma classify_misses (G : SimpleGraph V) (v : V) (S : Finset V) :
    classify G v S = misses ↔ ¬ Dominates G S v := by
  unfold classify
  split_ifs <;> simp_all [Dominates]

lemma masses_at (G : SimpleGraph V) (v : V) (w : Finset V → ℝ) :
    ∀ i, mass w (classify G v) i =
      masses (load w v) (mass w (classify G v) meets) (mass w (classify G v) misses) i := by
  intro i
  cases i <;> simp [masses, mass, classify_contains, load]

lemma domProb_eq (G : SimpleGraph V) (v : V) (w : Finset V → ℝ) :
    domProb G w v = load w v + mass w (classify G v) meets := by
  unfold domProb load mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hv : v ∈ S
  · have hd : Dominates G S v := Or.inl hv
    simp [classify, hv, hd]
  · by_cases hd : Dominates G S v <;> simp [classify, hv, hd]

omit [Fintype V] in
lemma dominates_union (G : SimpleGraph V) (u : V) (S T : Finset V) :
    Dominates G (S ∪ T) u ↔ Dominates G S u ∨ Dominates G T u := by
  simp only [Dominates, Finset.mem_union, or_and_right, exists_or]
  constructor
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

def unionWeights (k : Finset V → Finset V → ℝ) (U : Finset V) : ℝ :=
  ∑ S, ∑ T, if S ∪ T = U then k S T else 0

lemma unionWeights_nonneg {k : Finset V → Finset V → ℝ} (hk : ∀ S T, 0 ≤ k S T) (U : Finset V) :
    0 ≤ unionWeights k U := by
  apply Finset.sum_nonneg
  intro S _
  apply Finset.sum_nonneg
  intro T _
  split
  · exact hk S T
  · rfl

lemma unionWeights_support {k : Finset V → Finset V → ℝ} {C : Finset V}
    (hk : ∀ S T, k S T ≠ 0 → S ∪ T ⊆ C)
    (U : Finset V) (hU : unionWeights k U ≠ 0) : U ⊆ C := by
  by_contra hn
  apply hU
  unfold unionWeights
  apply Finset.sum_eq_zero
  intro S _
  apply Finset.sum_eq_zero
  intro T _
  split
  · rename_i he
    exact not_not.mp (fun h => hn (he ▸ hk S T h))
  · rfl

lemma sum_unionWeights (k : Finset V → Finset V → ℝ) (f : Finset V → ℝ) :
    ∑ U, unionWeights k U * f U = ∑ S, ∑ T, k S T * f (S ∪ T) := by
  unfold unionWeights
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp

lemma unionWeights_event (k : Finset V → Finset V → ℝ) (P : Finset V → Prop) [DecidablePred P] :
    ∑ U, (if P U then unionWeights k U else 0) = ∑ S, ∑ T, if P (S ∪ T) then k S T else 0 := by
  simpa [mul_ite] using sum_unionWeights k (fun U => if P U then 1 else 0)

lemma unionWeights_total {k : Finset V → Finset V → ℝ} {w : Finset V → ℝ}
    (hk : ∀ S, ∑ T, k S T = w S) :
    ∑ U, unionWeights k U = ∑ S, w S := by
  simpa [hk] using sum_unionWeights k (fun _ => 1)

omit [DecidableEq V] in
lemma event_left {k : Finset V → Finset V → ℝ} {w : Finset V → ℝ}
    (hk : ∀ S, ∑ T, k S T = w S) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S, ∑ T, (if P S then k S T else 0) = ∑ S, if P S then w S else 0 := by
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : P S <;> simp [h, hk]

lemma event_right {k : Finset V → Finset V → ℝ} {w : Finset V → ℝ}
    (hk : ∀ T, ∑ S, k S T = w T) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S, ∑ T, (if P T then k S T else 0) = ∑ T, if P T then w T else 0 := by
  rw [Finset.sum_comm]
  exact event_left hk P

omit [DecidableEq V] in
lemma event_congr_on_support (k : Finset V → Finset V → ℝ) (P Q : Finset V → Finset V → Prop)
    [DecidableRel P] [DecidableRel Q]
    (h : ∀ S T, k S T ≠ 0 → (P S T ↔ Q S T)) :
    ∑ S, ∑ T, (if P S T then k S T else 0) = ∑ S, ∑ T, if Q S T then k S T else 0 := by
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  by_cases hz : k S T = 0
  · simp [hz]
  · simp [h S T hz]

omit [DecidableEq V] in
lemma event_mono (k : Finset V → Finset V → ℝ) (P Q : Finset V → Finset V → Prop)
    [DecidableRel P] [DecidableRel Q]
    (hk : ∀ S T, 0 ≤ k S T) (h : ∀ S T, P S T → Q S T) :
    ∑ S, ∑ T, (if P S T then k S T else 0) ≤ ∑ S, ∑ T, if Q S T then k S T else 0 := by
  apply Finset.sum_le_sum
  intro S _
  exact sum_ite_mono (k S) (hk S) (P S) (Q S) (fun T _ => h S T)

end WeightedSets

end
end OMA.FDN1.Gluing

namespace OMA.FDN1
open Gluing Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The finite-weight gluing lemma for two induced sides meeting at one vertex. -/
theorem gluing {G : SimpleGraph V} {C₀ C₁ : Finset V} {v : V}
    (hcut : C₀ ∩ C₁ = {v}) {f₀ f₁ : V → ℝ} {r : ℝ}
    (h₀ : HasFDomColOn G C₀ f₀ r) (h₁ : HasFDomColOn G C₁ f₁ r) :
    HasFDomColOn G (C₀ ∪ C₁)
      (fun u => if u = v then min 1 (f₀ v + f₁ v - r) else if u ∈ C₀ then f₀ u else f₁ u) r := by
  classical
  obtain ⟨w₀, hw₀, hs₀, ht₀, hl₀, hd₀⟩ := h₀
  obtain ⟨w₁, hw₁, hs₁, ht₁, hl₁, hd₁⟩ := h₁
  have hv : v ∈ C₀ ∧ v ∈ C₁ := Finset.mem_inter.mp (by simp [hcut])
  let a := classify G v
  let b₀ := mass w₀ a .meets
  let b₁ := mass w₁ a .meets
  let c₀ := mass w₀ a .misses
  let c₁ := mass w₁ a .misses
  have hm₀ (i : Tag) : mass w₀ a i = masses r b₀ c₀ i := by
    exact (masses_at G v w₀ i).trans (congrArg (fun x => masses x b₀ c₀ i) (hl₀ _ hv.1))
  have hm₁ (i : Tag) : mass w₁ a i = masses r b₁ c₁ i := by
    exact (masses_at G v w₁ i).trans (congrArg (fun x => masses x b₁ c₁ i) (hl₁ _ hv.2))
  have hparts₀ : r + b₀ + c₀ = 1 := by
    simpa only [sum_tag, hm₀, masses, ht₀] using sum_mass w₀ a
  have hparts₁ : r + b₁ + c₁ = 1 := by
    simpa only [sum_tag, hm₁, masses, ht₁] using sum_mass w₁ a
  let t := table r b₀ b₁ c₀ c₁
  have ht : ∀ i j, 0 ≤ t i j :=
    table_nonneg (by simpa only [hm₀, masses] using mass_nonneg w₀ a hw₀ .contains)
      (mass_nonneg w₀ a hw₀ _) (mass_nonneg w₁ a hw₁ _)
      (mass_nonneg w₀ a hw₀ _) (mass_nonneg w₁ a hw₁ _)
  have hrow (i : Tag) : ∑ j, t i j = mass w₀ a i :=
    (table_row r b₀ b₁ c₀ c₁ i).trans (hm₀ i).symm
  have hcol (j : Tag) : ∑ i, t i j = mass w₁ a j :=
    (table_col r b₀ b₁ c₀ c₁ (by linarith) j).trans (hm₁ j).symm
  let k := joint w₀ w₁ a a t
  have hk : ∀ S T, 0 ≤ k S T := joint_nonneg _ _ _ _ _ hw₀ hw₁ ht
  have hleft (S : Finset V) : ∑ T, k S T = w₀ S := joint_left _ _ _ _ _ hw₀ ht hrow hcol S
  have hright (T : Finset V) : ∑ S, k S T = w₁ T := joint_right _ _ _ _ _ hw₁ ht hrow hcol T
  have hsubset (S T : Finset V) (hn : k S T ≠ 0) : S ⊆ C₀ ∧ T ⊆ C₁ := by
    constructor
    · apply hs₀
      intro hz
      exact hn (by simp [k, joint, conditional, hz])
    · apply hs₁
      intro hz
      exact hn (by simp [k, joint, conditional, hz])
  have hagree (S T : Finset V) (hn : k S T ≠ 0) : v ∈ S ↔ v ∈ T := by
    have htne : t (a S) (a T) ≠ 0 := by
      intro hz
      exact hn (by simp only [k, joint, hz, mul_zero])
    rw [← classify_contains G v S, ← classify_contains G v T]
    change a S = .contains ↔ a T = .contains
    revert htne
    cases a S <;> cases a T <;> simp [t, table]
  have htotal : ∑ U, unionWeights k U = 1 := (unionWeights_total hleft).trans ht₀
  refine ⟨unionWeights k, unionWeights_nonneg hk, ?_, htotal, ?_, ?_⟩
  · apply unionWeights_support
    intro S T hn x hx
    obtain ⟨hS, hT⟩ := hsubset S T hn
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (fun h => hS h) (fun h => hT h))
  · intro u hu
    unfold load
    rw [unionWeights_event k (fun S => u ∈ S)]
    by_cases hC : u ∈ C₀
    · refine (event_congr_on_support k _ (fun S _ => u ∈ S) ?_).trans
        ((event_left hleft (fun S => u ∈ S)).trans (hl₀ u hC))
      intro S T hn
      rw [Finset.mem_union]
      refine ⟨fun h => h.elim id (fun huT => ?_), Or.inl⟩
      have huv : u = v := by
        simpa [hcut] using Finset.mem_inter.mpr ⟨hC, (hsubset S T hn).2 huT⟩
      subst u
      exact (hagree S T hn).mpr huT
    · have hC₁ := (Finset.mem_union.mp hu).resolve_left hC
      refine (event_congr_on_support k _ (fun _ T => u ∈ T) ?_).trans
        ((event_right hright (fun T => u ∈ T)).trans (hl₁ u hC₁))
      intro S T hn
      rw [Finset.mem_union]
      exact or_iff_right (fun huS => hC ((hsubset S T hn).1 huS))
  · intro u hu
    by_cases huv : u = v
    · subst u
      have hmiss :
          (∑ U, if ¬ Dominates G U v then unionWeights k U else 0) = t .misses .misses := by
        rw [unionWeights_event k (fun U => ¬ Dominates G U v)]
        simpa only [dominates_union, not_or, classify_misses, a, k] using
          joint_cell w₀ w₁ a a t ht hrow hcol .misses .misses
      have hsum : domProb G (unionWeights k) v + t .misses .misses = 1 := by
        rw [← hmiss, domProb, ← Finset.sum_add_distrib, ← htotal]
        apply Finset.sum_congr rfl
        intro U _
        by_cases hh : Dominates G U v <;> simp [hh]
      have hexact : domProb G (unionWeights k) v = min 1 (r + b₀ + b₁) := by
        rw [show domProb G (unionWeights k) v = 1 - t .misses .misses by linarith]
        exact table_misses r b₀ b₁ c₀ c₁ hparts₀
      have h₀' : f₀ v ≤ r + b₀ := by simpa [domProb_eq, hl₀ v hv.1, b₀, a] using hd₀ v hv.1
      have h₁' : f₁ v ≤ r + b₁ := by simpa [domProb_eq, hl₁ v hv.2, b₁, a] using hd₁ v hv.2
      simpa [hexact] using min_le_min_left (1 : ℝ)
        (show f₀ v + f₁ v - r ≤ r + b₀ + b₁ by linarith)
    · simp only [if_neg huv]
      unfold domProb
      rw [unionWeights_event k (fun U => Dominates G U u)]
      by_cases hu₀ : u ∈ C₀
      · rw [if_pos hu₀]
        refine (hd₀ u hu₀).trans ?_
        rw [domProb, ← event_left hleft (fun S => Dominates G S u)]
        exact event_mono k _ _ hk (fun S T h => (dominates_union G u S T).mpr (Or.inl h))
      · rw [if_neg hu₀]
        refine (hd₁ u ((Finset.mem_union.mp hu).resolve_left hu₀)).trans ?_
        rw [domProb, ← event_right hright (fun T => Dominates G T u)]
        exact event_mono k _ _ hk (fun S T h => (dominates_union G u S T).mpr (Or.inr h))

end OMA.FDN1

-- ===== D_Cut.lean =====
/-!
# Project FDN part 2, package D: cut-vertex structure

`AvoidR G v x y`: some walk of `G` from `x` to `y` avoids `v`. `IsCutV G v`: two vertices other than `v` are not
joined avoiding `v` (removing `v` disconnects the rest).

* `cut_split`: in a connected graph, a cut vertex `v` gives `C₀ ∪ C₁ = univ`, `C₀ ∩ C₁ = {v}`, no edge between
  `C₀ \ {v}` and `C₁ \ {v}`, `G[C₀]` and `G[C₁]` connected, each with fewer vertices than `G`.
* `two_le_degree_of_no_cut`: a connected graph on at least 3 vertices with no cut vertex has minimum degree at least 2.
-/

namespace OMA.FDN1
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `x` and `y` are joined by a walk avoiding `v` -/
def AvoidR (G : SimpleGraph V) (v x y : V) : Prop := ∃ q : G.Walk x y, v ∉ q.support

/-- removing `v` disconnects the other vertices -/
def IsCutV (G : SimpleGraph V) (v : V) : Prop := ∃ a b, a ≠ v ∧ b ≠ v ∧ ¬ AvoidR G v a b

variable {G : SimpleGraph V}

lemma AvoidR.refl {v x : V} (hx : x ≠ v) : AvoidR G v x x := ⟨SimpleGraph.Walk.nil, by simp [Ne.symm hx]⟩

lemma AvoidR.trans {v x y z : V} (h₁ : AvoidR G v x y) (h₂ : AvoidR G v y z) : AvoidR G v x z := by
  obtain ⟨q₁, h₁⟩ := h₁; obtain ⟨q₂, h₂⟩ := h₂
  exact ⟨q₁.append q₂, by rw [SimpleGraph.Walk.mem_support_append_iff]; tauto⟩

lemma AvoidR.symm {v x y : V} (h : AvoidR G v x y) : AvoidR G v y x := by
  obtain ⟨q, h⟩ := h; exact ⟨q.reverse, by simpa using h⟩

lemma AvoidR.adj {v x y z : V} (h : AvoidR G v x y) (hyz : G.Adj y z) (hz : z ≠ v) : AvoidR G v x z := by
  obtain ⟨q, h⟩ := h
  exact ⟨q.concat hyz, by simp [SimpleGraph.Walk.support_concat, h, Ne.symm hz]⟩

/-- the part of a walk up to its first visit of `v`: every other vertex on it is joined to the start avoiding `v` -/
lemma avoid_of_takeUntil {x y v : V} (p : G.Walk x y) (hv : v ∈ p.support) {w : V}
    (hw : w ∈ (p.takeUntil v hv).support) (hwv : w ≠ v) : AvoidR G v x w :=
  ⟨p.takeUntil w (p.support_takeUntil_subset_support hv hw),
    SimpleGraph.Walk.notMem_support_takeUntil_support_takeUntil_subset hwv hv hw⟩

/-- a vertex set containing a walk's support patches `G[s]` together -/
lemma reach_in (s : Set V) {x y : V} (q : G.Walk x y) (hs : ∀ w ∈ q.support, w ∈ s) :
    ∃ s' ⊆ s, ∃ (hx : x ∈ s') (hy : y ∈ s'), (G.induce s').Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  ⟨{w | w ∈ q.support}, fun w hw => hs w hw, q.start_mem_support, q.end_mem_support,
    q.connected_induce_support.preconnected _ _⟩

/-- **Splitting at a cut vertex.** -/
theorem cut_split (hG : G.Connected) {v : V} (hv : IsCutV G v) :
    ∃ C₀ C₁ : Finset V, C₀ ∪ C₁ = Finset.univ ∧ C₀ ∩ C₁ = {v} ∧
      (∀ x ∈ C₀, ∀ y ∈ C₁, x ≠ v → y ≠ v → ¬ G.Adj x y) ∧
      (G.induce (C₀ : Set V)).Connected ∧ (G.induce (C₁ : Set V)).Connected ∧
      C₀.card < Fintype.card V ∧ C₁.card < Fintype.card V ∧ 2 ≤ C₀.card ∧ 2 ≤ C₁.card := by
  obtain ⟨a, b, hav, hbv, hab⟩ := hv
  set A : Finset V := Finset.univ.filter (fun x => x ≠ v ∧ AvoidR G v a x) with hA
  have memA : ∀ x, x ∈ A ↔ x ≠ v ∧ AvoidR G v a x := by intro x; simp [hA]
  have haA : a ∈ A := (memA a).2 ⟨hav, AvoidR.refl hav⟩
  have hbA : b ∉ A := fun h => hab ((memA b).1 h).2
  refine ⟨insert v A, Finset.univ.filter (fun x => x ∉ A), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; by_cases h : x ∈ A <;> simp [h]
  · ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro hx; exact ⟨Or.inl hx, fun h => ((memA x).1 h).1 hx⟩
  · intro x hx y hy hxv hyv hxy
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | hx
    · exact hxv rfl
    · exact hy ((memA y).2 ⟨hyv, ((memA x).1 hx).2.adj hxy hyv⟩)
  · -- G[C₀] connected, every vertex joined to v inside C₀
    apply SimpleGraph.induce_connected_of_patches v (by simp)
    intro x hx
    obtain ⟨p⟩ := hG.preconnected x v
    have hvp : v ∈ p.support := p.end_mem_support
    obtain ⟨s', hs', hx', hv', r⟩ := reach_in (↑(insert v A)) (p.takeUntil v hvp) (by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        right
        have hx' : x ∈ insert v A := by simpa using hx
        rcases Finset.mem_insert.1 hx' with rfl | hxA
        · exact absurd (by simpa [SimpleGraph.Walk.takeUntil_first] using hw) hwv
        · exact (memA w).2 ⟨hwv, ((memA x).1 hxA).2.trans (avoid_of_takeUntil p hvp hw hwv)⟩)
    exact ⟨s', hs', hv', hx', r.symm⟩
  · -- G[C₁] connected
    apply SimpleGraph.induce_connected_of_patches v (by simp [memA])
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
    obtain ⟨p⟩ := hG.preconnected y v
    have hvp : v ∈ p.support := p.end_mem_support
    obtain ⟨s', hs', hy', hv', r⟩ := reach_in {x | x ∉ A} (p.takeUntil v hvp) (by
      intro w hw hwA
      have hwv : w ≠ v := fun e => ((memA w).1 hwA).1 e
      have hyv : y ≠ v := by
        rintro rfl
        exact hwv (by simpa [SimpleGraph.Walk.takeUntil_first] using hw)
      exact hy ((memA y).2 ⟨hyv, ((memA w).1 hwA).2.trans (avoid_of_takeUntil p hvp hw hwv).symm⟩))
    refine ⟨s', ?_, hv', hy', r.symm⟩
    intro z hz; simpa using hs' hz
  · -- b is not in C₀
    apply Finset.card_lt_univ_of_notMem (x := b)
    simp only [Finset.mem_insert, not_or]
    exact ⟨hbv, fun h => hab ((memA b).1 h).2⟩
  · -- a is not in C₁
    apply Finset.card_lt_univ_of_notMem (x := a)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact (memA a).2 ⟨hav, AvoidR.refl hav⟩
  · -- {v, a} ⊆ C₀
    have : ({v, a} : Finset V) ⊆ insert v A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem haA
    exact (Finset.card_pair (Ne.symm hav)).symm.le.trans (Finset.card_le_card this)
  · -- {v, b} ⊆ C₁
    have : ({v, b} : Finset V) ⊆ Finset.univ.filter (fun x => x ∉ A) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [memA]
      · simp [hbA]
    exact (Finset.card_pair (Ne.symm hbv)).symm.le.trans (Finset.card_le_card this)

/-- **Bridge.** If `v` is not a cut vertex and some vertex differs from `v`, then `G - v` is connected. -/
theorem induce_ne_connected_of_not_cut {v : V} (hno : ¬ IsCutV G v) {u : V} (hu : u ≠ v) :
    (G.induce {w | w ≠ v}).Connected := by
  apply SimpleGraph.induce_connected_of_patches u hu
  intro x hx
  have hr : AvoidR G v u x := by
    by_contra h; exact hno ⟨u, x, hu, hx, h⟩
  obtain ⟨q, hq⟩ := hr
  exact reach_in {w | w ≠ v} q (fun w hw e => hq (e ▸ hw))

/-- **No cut vertex, at least three vertices: minimum degree at least 2.** -/
theorem two_le_degree_of_no_cut [DecidableRel G.Adj] (hG : G.Connected) (h3 : 3 ≤ Fintype.card V)
    (hno : ∀ v, ¬ IsCutV G v) (x : V) : 2 ≤ G.degree x := by
  by_contra hlt
  push Not at hlt
  -- some vertex other than x, hence a neighbour y of x
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ≠ x := by
    by_contra h; push Not at h
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    omega
  obtain ⟨p⟩ := hG.preconnected x z₀
  obtain ⟨y, hxy, -⟩ : ∃ y, G.Adj x y ∧ True := by
    cases p with
    | nil => exact absurd rfl hz₀
    | cons h _ => exact ⟨_, h, trivial⟩
  -- y is x's only neighbour
  have honly : ∀ w, G.Adj x w → w = y := by
    intro w hw
    have hcard : (G.neighborFinset x).card ≤ 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    exact Finset.card_le_one.1 hcard w (by simpa using hw) y (by simpa using hxy)
  -- a third vertex z
  obtain ⟨z, hzx, hzy⟩ : ∃ z, z ≠ x ∧ z ≠ y := by
    by_contra h; push Not at h
    have : (Finset.univ : Finset V) ⊆ {x, y} := fun w _ => by
      by_cases hw : w = x
      · simp [hw]
      · simp [h w hw]
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    have := Finset.card_le_two (a := x) (b := y)
    omega
  apply hno y
  refine ⟨x, z, G.ne_of_adj hxy, hzy, ?_⟩
  rintro ⟨q, hq⟩
  cases q with
  | nil => exact hzx rfl
  | cons h q' =>
    obtain rfl := honly _ h
    exact hq (by simp)

end OMA.FDN1

-- ===== Claim1.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

noncomputable def cutQuasiAt {W : Type} [DecidableEq W] (count : Nat) (u w : W) : ℝ :=
  if w = u then if count = 4 then 3/5 else 4/5 else 1

private theorem quasi_for_mask {p : Nat × Nat} (hp : p ∈ badMasks) :
    ∀ v : Fin p.1, HasFDomColOn (maskGraph p.1 p.2) Finset.univ (cutQuasiAt p.1 v) (2/5) := by
  simp only [badMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro v
    exact Small.quasiC4 v
  · intro v
    exact Small.quasiK23 v
  · intro v
    exact Small.quasiC7 v
  · intro v
    exact Small.quasivertexgluedC4 v
  · intro v
    exact Small.quasiC7C4 v
  · intro v
    exact Small.quasiC4C4edge v
  · intro v
    exact Small.quasiC7X v
  · intro v
    exact Small.quasiC7XC4 v

private theorem quasi_from_inB {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    (he : InB G) (v : W) :
    HasFDomColOn G Finset.univ (cutQuasiAt (Fintype.card W) v) (2/5) := by
  obtain ⟨p,hp,⟨iso⟩⟩ := he
  let e := iso.toEquiv
  have hcard : p.1 = Fintype.card W := by simpa using Fintype.card_congr e
  have h := quasi_for_mask hp (e.symm v)
  have hmap := HasFDomColOn.map e.toEmbedding (fun a b h => iso.map_rel_iff.mpr h)
    h (cutQuasiAt (Fintype.card W) v) (by
      intro a
      have heq : e a = v ↔ a = e.symm v := e.eq_symm_apply.symm
      simp [cutQuasiAt, heq, hcard])
  have hUniv : Finset.univ.map e.toEmbedding = Finset.univ := by ext; simp
  simpa only [hUniv] using hmap

section ClaimOne

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Any proper induced subgraph of a nontrivial connected graph misses an edge incident
to a vertex outside the vertex set. -/
private theorem side_edge_lt [Nontrivial V] (hc : G.Connected) {C : Finset V}
    (hp : C.card < Fintype.card V) :
    (G.induce (C : Set V)).edgeFinset.card < G.edgeFinset.card := by
  classical
  have hlt : C.card < (Finset.univ : Finset V).card := by simpa using hp
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj w).1 (hc.preconnected.degree_pos_of_nontrivial w)
  rw [← G.card_filter_edgeFinset_toFinset_subset C]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_exists_subset_erase.2 ⟨s(w,u), G.mem_edgeFinset.mpr hu, ?_⟩
  intro e he
  obtain ⟨heG,heC⟩ := Finset.mem_filter.mp he
  refine Finset.mem_erase.mpr ⟨?_,heG⟩
  rintro rfl
  apply hw
  apply heC
  exact Sym2.mem_toFinset.mpr (by simp)

private theorem degree_independent {W : Type} (H : SimpleGraph W) (x : W)
    (i j : Fintype (H.neighborSet x)) :
    @SimpleGraph.degree W H x i = @SimpleGraph.degree W H x j :=
  congrArg (@SimpleGraph.degree W H x) (Subsingleton.elim i j)

private theorem outside_cut_degree {C D : Finset V} {v : V}
    (hu : C ∪ D = Finset.univ) (hv : v ∈ C)
    (cross : ∀ x ∈ C, ∀ y ∈ D, x ≠ v → y ≠ v → ¬ G.Adj x y)
    (x : (C : Set V)) (hx : (x : V) ≠ v) :
    (G.induce (C : Set V)).degree x = G.degree x := by
  classical
  have hN : G.neighborSet x ⊆ (C : Set V) := by
    intro y hy
    by_contra hyC
    have hyD : y ∈ D := by
      have h : y ∈ C ∪ D := by simp [hu]
      exact (Finset.mem_union.mp h).resolve_left hyC
    have hyv : y ≠ v := fun e => hyC (e.symm ▸ hv)
    exact cross x x.2 y hyD hx hyv hy
  convert degree_induce_of_neighborSet_subset (G := G) (s := (C : Set V)) (v := x) hN using 1
  exact degree_independent _ _ _ _

noncomputable def sideFloor (C : Finset V) : ℝ :=
  if C.card = 4 then 3/5 else 4/5

private theorem f5_bounds {W : Type} [Fintype W] (H : SimpleGraph W) (x : W) :
    (4/5 : ℝ) ≤ f5 H x ∧ f5 H x ≤ 1 := by
  unfold f5
  split <;> norm_num

private theorem side_colour {C : Finset V} {v : V} (hv : v ∈ C)
    (hc : (G.induce (C : Set V)).Connected) (hC : 2 ≤ C.card)
    (hE : (G.induce (C : Set V)).edgeFinset.card < G.edgeFinset.card)
    (ih : Good G.edgeFinset.card)
    (deg : ∀ x : (C : Set V), (x : V) ≠ v →
      (G.induce (C : Set V)).degree x = G.degree x) :
    ∃ f : V → ℝ, HasFDomColOn G C f (2/5) ∧
      (∀ x ∈ C, x ≠ v → f5 G x ≤ f x) ∧ sideFloor C ≤ f v := by
  classical
  let H := G.induce (C : Set V)
  let i : (C : Set V) ↪ V := Function.Embedding.subtype _
  have hcard : Fintype.card (C : Set V) = C.card := by simp
  have hi : (Finset.univ : Finset (C : Set V)).map i = C := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hu
      exact x.2
    · intro hu
      exact Finset.mem_map.mpr ⟨⟨u,hu⟩,Finset.mem_univ _,rfl⟩
  have transfer (g : ↥(C : Set V) → ℝ)
      (col : HasFDomColOn H Finset.univ g (2/5))
      (other : ∀ x : (C : Set V), (x : V) ≠ v → f5 G x ≤ g x)
      (bound : sideFloor C ≤ g ⟨v,hv⟩) :
      ∃ f : V → ℝ, HasFDomColOn G C f (2/5) ∧
        (∀ x ∈ C, x ≠ v → f5 G x ≤ f x) ∧ sideFloor C ≤ f v := by
    let f : V → ℝ := fun u => if h : u ∈ C then g ⟨u,h⟩ else 0
    have same (x : (C : Set V)) : f x = g x := by simp [f, x.2]
    have hcol := HasFDomColOn.map i (fun _ _ h => h) col f
      (fun x => le_of_eq (same x))
    rw [hi] at hcol
    refine ⟨f,hcol, fun u hu hne => ?_, ?_⟩
    · exact (other ⟨u,hu⟩ hne).trans (le_of_eq (same ⟨u,hu⟩).symm)
    · exact bound.trans (le_of_eq (same ⟨v,hv⟩).symm)
  by_cases exc : InB H
  · refine transfer _ (quasi_from_inB exc ⟨v,hv⟩) ?_ ?_
    · intro x hne
      have hsub : x ≠ (⟨v,hv⟩ : (C : Set V)) := fun e => hne (congrArg Subtype.val e)
      simpa [cutQuasiAt, hsub] using (f5_bounds G x).2
    · simp [cutQuasiAt, sideFloor, hcard]
  · have col : T5 H := ih _ H hc (by simpa [hcard] using hC) hE exc
    refine transfer (f5 H) col (fun x hx => ?_) ?_
    · unfold f5
      apply le_of_eq
      apply congrArg (fun d : Nat => if d = 1 then (4/5 : ℝ) else 1)
      convert (deg x hx).symm using 1
      exact degree_independent _ _ _ _
    · exact (by unfold sideFloor; split <;> norm_num : sideFloor C ≤ (4/5 : ℝ)).trans
        (f5_bounds H ⟨v,hv⟩).1

private theorem glue_sides {C D : Finset V} {v : V}
    (hu : C ∪ D = Finset.univ) (hi : C ∩ D = {v}) (h8 : 8 ≤ Fintype.card V)
    {f g : V → ℝ}
    (hc : HasFDomColOn G C f (2/5)) (hd : HasFDomColOn G D g (2/5))
    (otherC : ∀ x ∈ C, x ≠ v → f5 G x ≤ f x)
    (otherD : ∀ x ∈ D, x ≠ v → f5 G x ≤ g x)
    (atC : sideFloor C ≤ f v) (atD : sideFloor D ≤ g v) : T5 G := by
  classical
  have cards := Finset.card_union_add_card_inter C D
  rw [hu, hi, Finset.card_univ, Finset.card_singleton] at cards
  have hsum : (1 : ℝ) ≤ f v + g v - 2/5 := by
    by_cases hC : C.card = 4 <;> by_cases hD : D.card = 4
    · omega
    all_goals
      simp [sideFloor, hC, hD] at atC atD <;> linarith
  obtain ⟨w, hw⟩ := gluing hi hc hd
  rw [hu] at hw
  refine ⟨w, hw.mono_demand ?_⟩
  intro x _
  by_cases hx : x = v
  · subst x
    simp only [if_pos rfl]
    exact le_min (f5_bounds G v).2 ((f5_bounds G v).2.trans hsum)
  · by_cases hmem : x ∈ C
    · simp [hx, hmem, otherC x hmem hx]
    · have hxD : x ∈ D := by
        have hm : x ∈ C ∪ D := by simp [hu]
        exact (Finset.mem_union.mp hm).resolve_left hmem
      simp [hx, hmem, otherD x hxD hx]

private theorem minCtx_no_cut (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ v, ¬ IsCutV Γ v := by
  classical
  intro v hv
  obtain ⟨C,D,hu,hi,cross,hc,hd,hpc,hpd,hc2,hd2⟩ := cut_split h.conn hv
  have mem : v ∈ C ∩ D := by simp [hi]
  obtain ⟨vc,vd⟩ := Finset.mem_inter.mp mem
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by have := h.card; omega)
  have reverse : ∀ x ∈ D, ∀ y ∈ C, x ≠ v → y ≠ v → ¬ Γ.Adj x y := by
    intro x hx y hy ex ey e
    exact cross y hy x hx ey ex e.symm
  obtain ⟨f,fc,fc_other,fc_at⟩ := side_colour vc hc hc2 (side_edge_lt h.conn hpc)
    h.good (outside_cut_degree hu vc cross)
  obtain ⟨g,gd,gd_other,gd_at⟩ := side_colour vd hd hd2 (side_edge_lt h.conn hpd)
    h.good (outside_cut_degree (Finset.union_comm D C ▸ hu) vd reverse)
  exact h.bad (glue_sides hu hi h.card fc gd fc_other gd_other fc_at gd_at)

theorem claim1_proof (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ v : V, (Γ.induce {w | w ≠ v}).Connected := by
  intro v
  have hcard : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
    simp only [Finset.card_singleton, Finset.card_univ]
    have := h.card
    omega
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact induce_ne_connected_of_not_cut (minCtx_no_cut Γ h v) (by simpa using hu)

theorem claim1_deg_proof (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ v, 2 ≤ Γ.degree v := by
  classical
  exact two_le_degree_of_no_cut h.conn (by have := h.card; omega) (minCtx_no_cut Γ h)

end ClaimOne
end OMA.FDN1

-- ===== HammockStructure.lean =====
namespace OMA.FDN1.Hammock
noncomputable section
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Shape : Prop where
  minDegree : ∀ a, 2 ≤ G.degree a
  branchNeighbors : ∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2
  noSquare : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y
  hammock : ∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
    ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
      G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2

lemma neighbor_mem {a b : V} : b ∈ G.neighborFinset a ↔ G.Adj a b := G.mem_neighborFinset _ _

lemma exists_other {x a : V} (hx : G.degree x = 2) (hxa : G.Adj x a) :
    ∃ b, b ≠ a ∧ G.Adj x b := by
  have hcard : (G.neighborFinset x).card = 2 := (G.card_neighborFinset_eq_degree x).trans hx
  obtain ⟨b, c, hbc, h⟩ := Finset.card_eq_two.mp hcard
  have ha := (neighbor_mem G).mpr hxa
  rw [h] at ha
  rcases Finset.mem_insert.mp ha with ha | ha
  · refine ⟨c, ?_, (neighbor_mem G).mp (by simp [h])⟩
    simpa [ha] using hbc.symm
  · have hac := Finset.mem_singleton.mp ha
    refine ⟨b, ?_, (neighbor_mem G).mp (by simp [h])⟩
    simpa [hac] using hbc

def other (x a : V) : V :=
  if h : ∃ b, b ≠ a ∧ G.Adj x b then h.choose else a

lemma two_neighbors {x a b : V} (hx : G.degree x = 2) (ha : G.Adj x a)
    (hb : G.Adj x b) (hab : a ≠ b) : G.neighborFinset x = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (neighbor_mem G).mpr ha
    · exact (neighbor_mem G).mpr hb
  · simpa [hab, G.card_neighborFinset_eq_degree, hx]

end
end OMA.FDN1.Hammock

-- ===== Claim5Contraction.lean =====
namespace OMA.FDN1.Contract3
noncomputable section
open Classical
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An induced suspended 3-path whose ends have disjoint open neighbourhoods. -/
structure Config where
  a : V
  x : V
  y : V
  b : V
  ax : G.Adj a x
  xy : G.Adj x y
  yb : G.Adj y b
  ay : a ≠ y
  xb : x ≠ b
  ab : a ≠ b
  dx : G.degree x = 2
  dy : G.degree y = 2
  da : 3 ≤ G.degree a
  db : 3 ≤ G.degree b
  noEdge : ¬ G.Adj a b
  noCommon : ∀ v, G.Adj a v → G.Adj b v → False

namespace Config

variable {G} (p : Config G)

def Outside (v : V) : Prop := v ≠ p.a ∧ v ≠ p.x ∧ v ≠ p.y ∧ v ≠ p.b

abbrev Vertices := Option {v // p.Outside v}

def collapse (v : V) : p.Vertices :=
  if hv : p.Outside v then some ⟨v,hv⟩ else none

def graph : SimpleGraph p.Vertices := G.map p.collapse

lemma collapse_none_iff (v : V) :
    p.collapse v = none ↔ v = p.a ∨ v = p.x ∨ v = p.y ∨ v = p.b := by
  unfold collapse
  split_ifs with h
  · simp [Outside] at h
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · simp [Outside] at h
    tauto

@[simp] lemma collapse_a : p.collapse p.a = none := (p.collapse_none_iff _).mpr (Or.inl rfl)
@[simp] lemma collapse_x : p.collapse p.x = none := (p.collapse_none_iff _).mpr (Or.inr (Or.inl rfl))
@[simp] lemma collapse_y : p.collapse p.y = none := (p.collapse_none_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
@[simp] lemma collapse_b : p.collapse p.b = none := (p.collapse_none_iff _).mpr (Or.inr (Or.inr (Or.inr rfl)))

@[simp] lemma collapse_some (v : {v // p.Outside v}) : p.collapse v.val = some v := by
  simp [collapse, v.property]

lemma collapse_eq_some {v : V} {z : {v // p.Outside v}} (h : p.collapse v = some z) : v = z.val := by
  unfold collapse at h
  split_ifs at h with hv
  exact congrArg Subtype.val (Option.some.inj h)

lemma collapse_surjective : Function.Surjective p.collapse := by
  rintro (_ | z)
  · exact ⟨p.a,p.collapse_a⟩
  · exact ⟨z.val,p.collapse_some z⟩

lemma neighbors_x : G.neighborFinset p.x = {p.a,p.y} :=
  Hammock.two_neighbors G p.dx p.ax.symm p.xy p.ay

lemma neighbors_y : G.neighborFinset p.y = {p.x,p.b} :=
  Hammock.two_neighbors G p.dy p.xy.symm p.yb p.xb

lemma adj_x_iff (v : V) : G.Adj p.x v ↔ v = p.a ∨ v = p.y := by
  rw [← G.mem_neighborFinset, p.neighbors_x, Finset.mem_insert, Finset.mem_singleton]

lemma adj_y_iff (v : V) : G.Adj p.y v ↔ v = p.x ∨ v = p.b := by
  rw [← G.mem_neighborFinset, p.neighbors_y, Finset.mem_insert, Finset.mem_singleton]

lemma outer_or {u : V} {z : {v // p.Outside v}} (hu : p.collapse u = none)
    (h : G.Adj u z.val) : (u = p.a ∨ u = p.b) := by
  rcases (p.collapse_none_iff _).mp hu with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (((p.adj_x_iff _).mp h).elim z.property.1 z.property.2.2.1)
  · exact False.elim (((p.adj_y_iff _).mp h).elim z.property.2.1 z.property.2.2.2)
  · exact Or.inr rfl

lemma graph_adj_some_some (u v : {v // p.Outside v}) :
    p.graph.Adj (some u) (some v) ↔ G.Adj u.val v.val := by
  constructor
  · rintro ⟨_,i,j,h,hi,hj⟩
    rw [p.collapse_eq_some hi, p.collapse_eq_some hj] at h
    exact h
  · intro h
    refine ⟨fun he => h.ne (congrArg Subtype.val (Option.some.inj he)), ?_⟩
    exact ⟨u.val,v.val,h,p.collapse_some u,p.collapse_some v⟩

lemma graph_adj_none_some (v : {v // p.Outside v}) :
    p.graph.Adj none (some v) ↔ G.Adj p.a v.val ∨ G.Adj p.b v.val := by
  constructor
  · rintro ⟨_,i,j,h,hi,hj⟩
    rw [p.collapse_eq_some hj] at h
    rcases p.outer_or hi h with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨by simp, p.a,v.val,h,p.collapse_a,p.collapse_some v⟩
    · exact ⟨by simp, p.b,v.val,h,p.collapse_b,p.collapse_some v⟩

lemma reach_map {u v : V} (w : G.Walk u v) :
    p.graph.Reachable (p.collapse u) (p.collapse v) := by
  induction w with
  | nil => exact .refl _
  | @cons u v w h _ ih =>
    by_cases he : p.collapse u = p.collapse v
    · exact he ▸ ih
    · exact (show p.graph.Adj (p.collapse u) (p.collapse v) from
        ⟨he,u,v,h,rfl,rfl⟩).reachable.trans ih

lemma connected (hc : G.Connected) : p.graph.Connected := by
  constructor
  · intro u v
    obtain ⟨u,rfl⟩ := p.collapse_surjective u
    obtain ⟨v,rfl⟩ := p.collapse_surjective v
    obtain ⟨w⟩ := hc.preconnected u v
    exact p.reach_map w

lemma small_edge : p.graph.edgeFinset.card < G.edgeFinset.card := by
  let T := (G.edgeFinset.erase s(p.x,p.y)).image (Sym2.map p.collapse)
  have hs : p.graph.edgeFinset ⊆ T := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have ha : p.graph.Adj u v := by simpa using he
      rcases ha with ⟨hne,i,j,hij,hi,hj⟩
      have hm : Sym2.map p.collapse s(i,j) = s(u,v) := by simp [hi,hj]
      refine Finset.mem_image.mpr ⟨s(i,j), Finset.mem_erase.mpr ⟨?_, by simpa⟩, hm⟩
      intro hh
      rw [hh] at hm
      have hh' : s((none : p.Vertices),none) = s(u,v) := by simpa using hm
      rcases Sym2.eq_iff.mp hh' with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)
  refine (Finset.card_le_card hs).trans_lt (Finset.card_image_le.trans_lt ?_)
  exact Finset.card_erase_lt_of_mem (by simpa using p.xy)

lemma endpointA_outside {v : V} (hv : G.Adj p.a v) (hx : v ≠ p.x) : p.Outside v := by
  refine ⟨hv.ne.symm,hx,?_,?_⟩
  · intro he
    subst v
    exact ((p.adj_y_iff _).mp hv.symm).elim p.ax.ne p.ab
  · intro he
    subst v
    exact p.noEdge hv

lemma endpointB_outside {v : V} (hv : G.Adj p.b v) (hy : v ≠ p.y) : p.Outside v := by
  refine ⟨?_,?_,hy,hv.ne.symm⟩
  · intro he
    subst v
    exact p.noEdge hv.symm
  · intro he
    subst v
    exact ((p.adj_x_iff _).mp hv.symm).elim p.ab.symm p.yb.ne.symm

lemma degree_root : 4 ≤ p.graph.degree (none : p.Vertices) := by
  let A := (G.neighborFinset p.a).erase p.x
  let B := (G.neighborFinset p.b).erase p.y
  have hout {v : V} (hv : v ∈ A ∪ B) : p.Outside v := by
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hx,ha⟩ := Finset.mem_erase.mp hv
      exact p.endpointA_outside ((G.mem_neighborFinset _ _).mp ha) hx
    · obtain ⟨hy,hb⟩ := Finset.mem_erase.mp hv
      exact p.endpointB_outside ((G.mem_neighborFinset _ _).mp hb) hy
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w ha hb
    exact p.noCommon w ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp ha).2)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hb).2)
  have hcount : 4 ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hdisj]
    dsimp [A,B]
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr p.ax),
      Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr p.yb.symm),
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]
    have := p.da
    have := p.db
    omega
  have hinj : Set.InjOn p.collapse ↑(A ∪ B) := by
    intro u hu v hv he
    exact p.collapse_eq_some (he.trans (p.collapse_some ⟨v,hout hv⟩))
  have hsub : (A ∪ B).image p.collapse ⊆ p.graph.neighborFinset none := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    rw [p.collapse_some ⟨v,hout hv⟩, p.graph.mem_neighborFinset, p.graph_adj_none_some]
    exact (Finset.mem_union.mp hv).imp
      (fun h => (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h).2)
      (fun h => (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h).2)
  rw [← p.graph.card_neighborFinset_eq_degree]
  exact hcount.trans ((Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub))

lemma degree_outside (u : {v // p.Outside v}) :
    G.degree u.val ≤ p.graph.degree (some u) := by
  have hinj : Set.InjOn p.collapse ↑(G.neighborFinset u.val) := by
    intro i hi j hj he
    have hi' := (G.mem_neighborFinset _ _).mp hi
    have hj' := (G.mem_neighborFinset _ _).mp hj
    by_cases hjout : p.Outside j
    · exact p.collapse_eq_some (he.trans (p.collapse_some ⟨j,hjout⟩))
    · have hj0 : p.collapse j = none := by simp [collapse, hjout]
      have hi0 := he.trans hj0
      rcases p.outer_or hi0 hi'.symm with rfl | rfl <;>
        rcases p.outer_or hj0 hj'.symm with rfl | rfl
      · rfl
      · exact False.elim (p.noCommon u.val hi'.symm hj'.symm)
      · exact False.elim (p.noCommon u.val hj'.symm hi'.symm)
      · rfl
  have hsub : (G.neighborFinset u.val).image p.collapse ⊆ p.graph.neighborFinset (some u) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    have h := (G.mem_neighborFinset _ _).mp hw
    have hneq : some u ≠ p.collapse w := fun he => h.ne (p.collapse_eq_some he.symm).symm
    exact (p.graph.mem_neighborFinset _ _).mpr ⟨hneq,u.val,w,h,p.collapse_some u,rfl⟩
  rw [← G.card_neighborFinset_eq_degree, ← p.graph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

lemma minDegree (hd : ∀ v, 2 ≤ G.degree v) : ∀ v, 2 ≤ p.graph.degree v := by
  rintro (_ | v)
  · exact (by norm_num : 2 ≤ 4).trans p.degree_root
  · exact (hd v.val).trans (p.degree_outside v)

end Config
end
end OMA.FDN1.Contract3

-- ===== ExactMarginals.lean =====
namespace OMA.FDN1
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A colouring with upper bounds on its loads. -/
def IsWeakFDomColOn (G : SimpleGraph V) (C : Finset V) (f : V → ℝ) (r : ℝ)
    (w : Finset V → ℝ) : Prop :=
  (∀ S, 0 ≤ w S) ∧ (∀ S, w S ≠ 0 → S ⊆ C) ∧ (∑ S, w S) = 1 ∧
    (∀ v ∈ C, load w v ≤ r) ∧ (∀ v ∈ C, f v ≤ domProb G w v)

private noncomputable def blend (a : ℝ) (w z : Finset V → ℝ) (S : Finset V) : ℝ :=
  (1 - a) * w S + a * z S

private lemma blend_event (a : ℝ) (w z : Finset V → ℝ) (P : Finset V → Prop)
    [DecidablePred P] :
    (∑ S, if P S then blend a w z S else 0) =
      (1 - a) * (∑ S, if P S then w S else 0) + a * (∑ S, if P S then z S else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : P S <;> simp [blend, h]

private lemma increase_one {G : SimpleGraph V} {C : Finset V} {f : V → ℝ} {r : ℝ}
    (hr : r ≤ 1) {w : Finset V → ℝ} (hw : IsWeakFDomColOn G C f r w)
    {v : V} (hv : v ∈ C) :
    ∃ z, IsWeakFDomColOn G C f r z ∧ load z v = r ∧
      ∀ u, u ≠ v → load z u = load w u := by
  classical
  obtain ⟨hw₀, hs, hsum, hl, hd⟩ := hw
  by_cases he : load w v = r
  · exact ⟨w, ⟨hw₀, hs, hsum, hl, hd⟩, he, fun _ _ => rfl⟩
  have hlt : load w v < r := lt_of_le_of_ne (hl v hv) he
  have hdpos : 0 < 1 - load w v := by linarith
  let a := (r - load w v) / (1 - load w v)
  have ha₀ : 0 ≤ a := div_nonneg (by linarith) hdpos.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hdpos).mpr (by linarith)
  have ha : a * (1 - load w v) = r - load w v := div_mul_cancel₀ _ hdpos.ne'
  let y := push (insert v) w
  have hytotal : ∑ S, y S = 1 := by
    simpa [y] using (sum_push (insert v) w (fun _ => True)).trans (by simpa using hsum)
  have hyload (u : V) : load y u = if u = v then 1 else load w u := by
    unfold load
    rw [show (∑ S, if u ∈ S then y S else 0) = ∑ S, if u ∈ insert v S then w S else 0 from
      sum_push (insert v) w (fun S => u ∈ S)]
    by_cases huv : u = v <;> simp [Finset.mem_insert, huv, hsum]
  have hydom (u : V) : domProb G w u ≤ domProb G y u := by
    unfold domProb
    rw [show (∑ S, if Dominates G S u then y S else 0) =
      ∑ S, if Dominates G (insert v S) u then w S else 0 from
      sum_push (insert v) w (fun S => Dominates G S u)]
    apply sum_ite_mono w hw₀
    intro S _ h
    rcases h with h | ⟨x, hx, hadj⟩
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, hadj⟩
  let z := blend a w y
  have hzload (u : V) : load z u = (1 - a) * load w u + a * load y u :=
    blend_event a w y (fun S => u ∈ S)
  have hzv : load z v = r := by
    rw [hzload, hyload, if_pos rfl]
    nlinarith [ha]
  have hzu (u : V) (h : u ≠ v) : load z u = load w u := by
    rw [hzload, hyload, if_neg h]
    ring
  refine ⟨z, ⟨?_, ?_, ?_, ?_, ?_⟩, hzv, hzu⟩
  · intro S
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (hw₀ S))
      (mul_nonneg ha₀ (push_nonneg _ _ hw₀ S))
  · intro S hS u hu
    by_cases hy : y S = 0
    · exact hs S (by intro h; exact hS (by simp [z, blend, h, hy])) hu
    · obtain ⟨T, rfl, hT⟩ := push_ne_zero (insert v) w S hy
      rcases Finset.mem_insert.mp hu with rfl | h
      · exact hv
      · exact hs T hT h
  · have h := blend_event a w y (fun _ => True)
    simp only [if_true] at h
    rw [show (∑ S, z S) = _ from h, hsum, hytotal]
    ring
  · intro u hu
    by_cases h : u = v
    · simpa [h, hzv]
    · exact (hzu u h).trans_le (hl u hu)
  · intro u hu
    have humm : domProb G z u = (1 - a) * domProb G w u + a * domProb G y u :=
      blend_event a w y (fun S => Dominates G S u)
    rw [humm]
    refine (hd u hu).trans ?_
    nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr (hydom u))]

/-- Increase loads to r, one vertex at a time, without losing any demanded domination. -/
theorem exact_marginals {G : SimpleGraph V} {C : Finset V} {f : V → ℝ} {r : ℝ}
    (hr : r ≤ 1) {w : Finset V → ℝ} (hw : IsWeakFDomColOn G C f r w) :
    HasFDomColOn G C f r := by
  classical
  have step (A : Finset V) (hA : A ⊆ C) :
      ∃ z, IsWeakFDomColOn G C f r z ∧ ∀ u ∈ A, load z u = r := by
    induction A using Finset.induction_on with
    | empty => exact ⟨w, hw, by simp⟩
    | @insert v A hv ih =>
      obtain ⟨z, hz, hzA⟩ := ih (fun _ h => hA (Finset.mem_insert_of_mem h))
      obtain ⟨z', hz', hzv, hzu⟩ := increase_one hr hz (hA (Finset.mem_insert_self _ _))
      refine ⟨z', hz', fun u hu => ?_⟩
      by_cases he : u = v
      · simpa [he] using hzv
      · exact (hzu u he).trans (hzA u ((Finset.mem_insert.mp hu).resolve_left he))
  obtain ⟨z, ⟨hz, hs, ht, _, hd⟩, hl⟩ := step C (Finset.Subset.refl _)
  exact ⟨z, hz, hs, ht, hl, hd⟩

end OMA.FDN1

-- ===== Claim5Lift.lean =====
namespace OMA.FDN1.Contract3
noncomputable section
open Classical
open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Config
variable (p : Config G)

def liftSet (S : Finset p.Vertices) : Finset V :=
  Finset.univ.filter fun u => u ≠ p.x ∧ u ≠ p.y ∧ p.collapse u ∈ S

@[simp] lemma mem_liftSet (S : Finset p.Vertices) (u : V) :
    u ∈ p.liftSet S ↔ u ≠ p.x ∧ u ≠ p.y ∧ p.collapse u ∈ S := by simp [liftSet]

lemma lift_a (S : Finset p.Vertices) : p.a ∈ p.liftSet S ↔ none ∈ S := by
  simp [p.ax.ne, p.ay]

lemma lift_b (S : Finset p.Vertices) : p.b ∈ p.liftSet S ↔ none ∈ S := by
  simp [p.xb.symm, p.yb.ne.symm]

lemma lift_outside (S : Finset p.Vertices) (u : {v // p.Outside v}) :
    u.val ∈ p.liftSet S ↔ some u ∈ S := by
  simp [u.property.2.1,u.property.2.2.1]

lemma lift_dom_outside {S : Finset p.Vertices} (u : {v // p.Outside v})
    (hu : Dominates p.graph S (some u)) : Dominates G (p.liftSet S) u.val := by
  rcases hu with hu | ⟨(_ | v),hv,ha⟩
  · exact Or.inl ((p.lift_outside S u).mpr hu)
  · rcases (p.graph_adj_none_some u).mp ha with ha | hb
    · exact Or.inr ⟨p.a,(p.lift_a S).mpr hv,ha⟩
    · exact Or.inr ⟨p.b,(p.lift_b S).mpr hv,hb⟩
  · exact Or.inr ⟨v.val,(p.lift_outside S v).mpr hv,(p.graph_adj_some_some v u).mp ha⟩

lemma lift_dom_end {S : Finset p.Vertices} (h : Dominates p.graph S none) :
    Dominates G (p.liftSet S) p.a ∨ Dominates G (p.liftSet S) p.b := by
  rcases h with h | ⟨(_ | v),hv,ha⟩
  · exact Or.inl (Or.inl ((p.lift_a S).mpr h))
  · exact False.elim (ha.ne rfl)
  · rcases (p.graph_adj_none_some v).mp ha.symm with ha | hb
    · exact Or.inl (Or.inr ⟨v.val,(p.lift_outside S v).mpr hv,ha.symm⟩)
    · exact Or.inr (Or.inr ⟨v.val,(p.lift_outside S v).mpr hv,hb.symm⟩)

def missA (S : Finset p.Vertices) : Prop := ¬Dominates G (p.liftSet S) p.a
def missB (S : Finset p.Vertices) : Prop := ¬Dominates G (p.liftSet S) p.b
def free (S : Finset p.Vertices) : Prop :=
  none ∉ S ∧ Dominates G (p.liftSet S) p.a ∧ Dominates G (p.liftSet S) p.b

def extend (chooseX : Bool) (S : Finset p.Vertices) : Finset V :=
  let T := p.liftSet S
  if none ∈ S then T
  else if p.missA S then insert p.x T
  else if p.missB S then insert p.y T
  else if chooseX then insert p.x T else insert p.y T

lemma lift_subset_extend (c : Bool) (S : Finset p.Vertices) : p.liftSet S ⊆ p.extend c S := by
  unfold extend
  split_ifs <;> simp

lemma extend_noninner (c : Bool) (S : Finset p.Vertices) {u : V} (hx : u ≠ p.x) (hy : u ≠ p.y) :
    u ∈ p.extend c S ↔ p.collapse u ∈ S := by
  unfold extend
  split_ifs <;> simp [hx,hy]

lemma dominates_mono {S T : Finset V} {v : V} (hST : S ⊆ T) :
    Dominates G S v → Dominates G T v := by
  rintro (h | ⟨u,hu,ha⟩)
  · exact Or.inl (hST h)
  · exact Or.inr ⟨u,hST hu,ha⟩

lemma extend_dominates (c : Bool) (S : Finset p.Vertices)
    (hS : ∀ v, Dominates p.graph S v) (u : V) :
    Dominates G (p.extend c S) u := by
  have hmono : ∀ u, Dominates G (p.liftSet S) u → Dominates G (p.extend c S) u :=
    fun _ => dominates_mono (p.lift_subset_extend c S)
  by_cases hout : p.Outside u
  · exact hmono _ (p.lift_dom_outside ⟨u,hout⟩ (hS _))
  have hcases : u = p.a ∨ u = p.x ∨ u = p.y ∨ u = p.b := by
    apply (p.collapse_none_iff _).mp
    simp [collapse,hout]
  have hn := p.lift_dom_end (hS none)
  by_cases hr : none ∈ S
  · rcases hcases with rfl | rfl | rfl | rfl
    · exact hmono _ (Or.inl ((p.lift_a S).mpr hr))
    · exact hmono _ (Or.inr ⟨p.a,(p.lift_a S).mpr hr,p.ax⟩)
    · exact hmono _ (Or.inr ⟨p.b,(p.lift_b S).mpr hr,p.yb.symm⟩)
    · exact hmono _ (Or.inl ((p.lift_b S).mpr hr))
  have hin : p.x ∈ p.extend c S ∨ p.y ∈ p.extend c S := by
    unfold extend
    rw [if_neg hr]
    split_ifs <;> simp
  rcases hcases with rfl | rfl | rfl | rfl
  · by_cases ha : Dominates G (p.liftSet S) p.a
    · exact hmono _ ha
    · refine Or.inr ⟨p.x,?_,p.ax.symm⟩
      simp [extend, hr, missA, ha]
  · exact hin.imp_right (fun h => ⟨p.y,h,p.xy.symm⟩)
  · exact hin.symm.imp_right (fun h => ⟨p.x,h,p.xy⟩)
  · by_cases hb : Dominates G (p.liftSet S) p.b
    · exact hmono _ hb
    · have ha := hn.resolve_right hb
      refine Or.inr ⟨p.y,?_,p.yb⟩
      simp [extend,hr,missA,missB,ha,hb]

end Config

section Weighted
variable {W : Type} [Fintype W] [DecidableEq W]

def weightOf (w : Finset W → ℝ) (P : Finset W → Prop) : ℝ :=
  ∑ S, if P S then w S else 0

lemma weightOf_nonneg {w : Finset W → ℝ} (hw : ∀ S, 0 ≤ w S) (P : Finset W → Prop) :
    0 ≤ weightOf w P := by
  apply Finset.sum_nonneg
  intro S _
  split <;> simp [hw]

lemma weightOf_congr {w : Finset W → ℝ} {P Q : Finset W → Prop}
    (h : ∀ S, w S ≠ 0 → (P S ↔ Q S)) : weightOf w P = weightOf w Q := by
  unfold weightOf
  apply Finset.sum_congr rfl
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · simp [h S hz]

lemma weightOf_mono {w : Finset W → ℝ} (hw : ∀ S, 0 ≤ w S)
    {P Q : Finset W → Prop} (h : ∀ S, w S ≠ 0 → P S → Q S) :
    weightOf w P ≤ weightOf w Q :=
  sum_ite_mono w hw P Q h

lemma weightOf_load (w : Finset W → ℝ) (v : W) : weightOf w (fun S => v ∈ S) = load w v := by
  unfold weightOf load
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : v ∈ S <;> simp [h]

lemma weightOf_all {w : Finset W → ℝ} {P : Finset W → Prop}
    (h : ∀ S, w S ≠ 0 → P S) : weightOf w P = ∑ S, w S := by
  rw [weightOf_congr (Q := fun _ => True) (fun S hs => iff_true_intro (h S hs)), weightOf]
  simp

lemma support_dominates {H : SimpleGraph W} {w : Finset W → ℝ}
    (hw : IsFDomColOn H Finset.univ (fun _ => 1) (2/5) w) :
    ∀ S, w S ≠ 0 → ∀ v, Dominates H S v := by
  intro S hS v
  by_contra nh
  obtain ⟨hneg,_,hnorm,_,hd⟩ := hw
  have hsum : domProb H w v + weightOf w (fun T => ¬Dominates H T v) = 1 := by
    unfold domProb weightOf
    rw [← Finset.sum_add_distrib, ← hnorm]
    apply Finset.sum_congr rfl
    intro T _
    by_cases h : Dominates H T v <;> simp [h]
  have hnonpos : weightOf w (fun T => ¬Dominates H T v) ≤ 0 := by
    linarith [hd v (Finset.mem_univ v)]
  have hbelow : w S ≤ weightOf w (fun T => ¬Dominates H T v) := by
    unfold weightOf
    have h := Finset.single_le_sum
      (f := fun T => @ite ℝ (¬Dominates H T v) (Classical.propDecidable _) (w T) 0)
      (fun T _ => by split <;> simp [hneg T]) (Finset.mem_univ S)
    simpa only [if_pos nh] using h
  exact hS (le_antisymm (hbelow.trans hnonpos) (hneg S))

lemma split_capacity (A B P : ℝ) (hA : A ≤ 2/5) (hB : B ≤ 2/5)
    (hP : 0 ≤ P) (ht : A + B + P = 3/5) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ A + t * P ≤ 2/5 ∧ B + (1 - t) * P ≤ 2/5 := by
  by_cases hz : P = 0
  · exact ⟨0,by norm_num,by norm_num,by simpa [hz],by simpa [hz]⟩
  let d := min P (2/5 - A)
  have hd0 : 0 ≤ d := le_min hP (sub_nonneg.mpr hA)
  have hd1 : d ≤ P := min_le_left _ _
  have hpos := lt_of_le_of_ne hP (Ne.symm hz)
  let t := d / P
  have hm : t * P = d := div_mul_cancel₀ _ hz
  refine ⟨t,div_nonneg hd0 hP,(div_le_iff₀ hpos).mpr (by simpa using hd1),?_,?_⟩
  · rw [hm]
    have := min_le_right P (2/5 - A)
    linarith
  · have hcalc : (1 - t) * P = P - d := by rw [sub_mul, one_mul, hm]
    rw [hcalc]
    rcases le_total P (2/5 - A) with hl | hl
    · simp [d, min_eq_left hl, hB]
    · have hd : d = 2/5 - A := min_eq_right hl
      linarith

end Weighted
namespace Config
variable (p : Config G)

lemma miss_le_at {w : Finset p.Vertices → ℝ}
    (hw : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w)
    {a u : V} (hu : p.Outside u) (hau : G.Adj a u) (hd : G.degree u = 2) :
    weightOf w (fun S => ¬Dominates G (p.liftSet S) a) ≤ 2/5 := by
  obtain ⟨t, hta, hut⟩ := Hammock.exists_other G hd hau.symm
  have hpair := Hammock.two_neighbors G hd hau.symm hut hta.symm
  calc
    _ ≤ weightOf w (fun S => p.collapse t ∈ S) := by
      apply weightOf_mono hw.1
      intro S hS hmiss
      have hdom := p.lift_dom_outside ⟨u,hu⟩ (support_dominates hw S hS _)
      rcases hdom with hmem | ⟨v,hmem,hvu⟩
      · exact False.elim (hmiss (Or.inr ⟨u,hmem,hau.symm⟩))
      · have hv := (G.mem_neighborFinset _ _).mpr hvu.symm
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact False.elim (hmiss (Or.inl hmem))
        · exact ((p.mem_liftSet _ _).mp hmem).2.2
    _ = _ := (weightOf_load w _).trans (hw.2.2.2.1 _ (Finset.mem_univ _))

lemma miss_bounds {w : Finset p.Vertices → ℝ}
    (hw : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w)
    (hd : ∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) :
    weightOf w p.missA ≤ 2/5 ∧ weightOf w p.missB ≤ 2/5 := by
  have hposA : 0 < ((G.neighborFinset p.a).erase p.x).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr p.ax), G.card_neighborFinset_eq_degree]
    have := p.da
    omega
  have hposB : 0 < ((G.neighborFinset p.b).erase p.y).card := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr p.yb.symm), G.card_neighborFinset_eq_degree]
    have := p.db
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hposA
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hposB
  obtain ⟨hux, hua⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvy, hvb⟩ := Finset.mem_erase.mp hv
  have ha := (G.mem_neighborFinset _ _).mp hua
  have hb := (G.mem_neighborFinset _ _).mp hvb
  exact ⟨p.miss_le_at hw (p.endpointA_outside ha hux) ha (hd _ _ ha p.da),
    p.miss_le_at hw (p.endpointB_outside hb hvy) hb (hd _ _ hb p.db)⟩

lemma class_total {w : Finset p.Vertices → ℝ}
    (hw : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w) :
    weightOf w p.missA + weightOf w p.missB + weightOf w p.free = 3/5 := by
  have h : load w none + weightOf w p.missA + weightOf w p.missB + weightOf w p.free =
      ∑ S, w S := by
    unfold load weightOf
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hz : w S = 0
    · simp [hz]
    · by_cases hr : none ∈ S
      · have ha : Dominates G (p.liftSet S) p.a := Or.inl ((p.lift_a S).mpr hr)
        have hb : Dominates G (p.liftSet S) p.b := Or.inl ((p.lift_b S).mpr hr)
        simp [hr,missA,missB,free,ha,hb]
      · rcases p.lift_dom_end (support_dominates hw S hz none) with ha | hb
        · by_cases hb : Dominates G (p.liftSet S) p.b <;> simp [hr,missA,missB,free,ha,hb]
        · by_cases ha : Dominates G (p.liftSet S) p.a <;> simp [hr,missA,missB,free,ha,hb]
  rw [hw.2.2.1, hw.2.2.2.1 _ (Finset.mem_univ _)] at h
  linarith

lemma count_x {w : Finset p.Vertices → ℝ}
    (hw : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w) (c : Bool) :
    weightOf w (fun S => p.x ∈ p.extend c S) =
      weightOf w p.missA + (if c then 1 else 0) * weightOf w p.free := by
  unfold weightOf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · by_cases hr : none ∈ S
    · have ha : Dominates G (p.liftSet S) p.a := Or.inl ((p.lift_a S).mpr hr)
      simp [extend,hr,missA,free,ha]
    · rcases p.lift_dom_end (support_dominates hw S hz none) with ha | hb
      · by_cases hb : Dominates G (p.liftSet S) p.b <;> cases c <;>
          simp [extend,hr,missA,missB,free,ha,hb,p.xy.ne]
      · by_cases ha : Dominates G (p.liftSet S) p.a <;> cases c <;>
          simp [extend,hr,missA,missB,free,ha,hb,p.xy.ne]

lemma count_y {w : Finset p.Vertices → ℝ}
    (hw : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w) (c : Bool) :
    weightOf w (fun S => p.y ∈ p.extend c S) =
      weightOf w p.missB + (if c then 0 else 1) * weightOf w p.free := by
  unfold weightOf
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hz : w S = 0
  · simp [hz]
  · by_cases hr : none ∈ S
    · have hb : Dominates G (p.liftSet S) p.b := Or.inl ((p.lift_b S).mpr hr)
      simp [extend,hr,missB,free,hb]
    · rcases p.lift_dom_end (support_dominates hw S hz none) with ha | hb
      · by_cases hb : Dominates G (p.liftSet S) p.b <;> cases c <;>
          simp [extend,hr,missA,missB,free,ha,hb,p.xy.ne.symm]
      · by_cases ha : Dominates G (p.liftSet S) p.a <;> cases c <;>
          simp [extend,hr,missA,missB,free,ha,hb,p.xy.ne.symm]

lemma lift_colouring
    (hd : ∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2)
    (H : HasFDomColOn p.graph Finset.univ (fun _ => 1) (2/5)) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  classical
  obtain ⟨w, hw⟩ := H
  obtain ⟨ha,hb⟩ := p.miss_bounds hw hd
  obtain ⟨t,ht₀,ht₁,hx,hy⟩ := split_capacity _ _ _ ha hb
    (weightOf_nonneg hw.1 p.free) (p.class_total hw)
  let w' (S : Finset V) := t * push (p.extend true) w S + (1 - t) * push (p.extend false) w S
  have hw' (P : Finset V → Prop) [DecidablePred P] :
      (∑ S, if P S then w' S else 0) =
        t * weightOf w (fun S => P (p.extend true S)) +
          (1 - t) * weightOf w (fun S => P (p.extend false S)) := by
    have hpush (c : Bool) :
        ∑ S, (if P S then push (p.extend c) w S else 0) = weightOf w (fun S => P (p.extend c S)) := by
      rw [sum_push]
      unfold weightOf
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : P (p.extend c S) <;> simp [h]
    rw [← hpush true, ← hpush false, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    by_cases h : P S <;> simp [w',h]
  apply exact_marginals (by norm_num : (2/5 : ℝ) ≤ 1) (w := w')
  refine ⟨?_,fun S _ => Finset.subset_univ S,?_,?_,?_⟩
  · intro S
    exact add_nonneg (mul_nonneg ht₀ (push_nonneg _ _ hw.1 _))
      (mul_nonneg (sub_nonneg.mpr ht₁) (push_nonneg _ _ hw.1 _))
  · have h := hw' (fun _ => True)
    simp only [if_true] at h
    rw [h, weightOf_all (fun _ _ => trivial), hw.2.2.1]
    ring
  · intro v _
    unfold load
    rw [hw' (fun S => v ∈ S)]
    by_cases hxx : v = p.x
    · subst v
      rw [p.count_x hw true, p.count_x hw false]
      simp only [if_true, Bool.false_eq_true, if_false, one_mul, zero_mul, add_zero]
      linarith
    · by_cases hyy : v = p.y
      · subst v
        rw [p.count_y hw true, p.count_y hw false]
        simp only [if_true, Bool.false_eq_true, if_false, one_mul, zero_mul, add_zero]
        linarith
      · have h (c : Bool) : weightOf w (fun S => v ∈ p.extend c S) = 2/5 :=
          (weightOf_congr (fun S _ => p.extend_noninner c S hxx hyy)).trans
            ((weightOf_load w _).trans (hw.2.2.2.1 _ (Finset.mem_univ _)))
        rw [h true,h false]
        linarith
  · intro v _
    unfold domProb
    rw [hw' (fun S => Dominates G S v)]
    have h (c : Bool) : weightOf w (fun S => Dominates G (p.extend c S) v) = 1 :=
      (weightOf_all (fun S hS => p.extend_dominates c S (support_dominates hw S hS) v)).trans hw.2.2.1
    rw [h true, h false]
    linarith

end Config

end
end OMA.FDN1.Contract3

-- ===== Claim5Exceptional.lean =====
namespace OMA.FDN1.Contract3
noncomputable section
open Classical
open SimpleGraph

private def cycleReindex (p : Fin 7 → Fin 7) (hp : Function.Bijective p) :
    Fin 7 ≃ Fin 7 := Equiv.ofBijective p hp

private def reindex2 : Fin 7 ≃ Fin 7 :=
  cycleReindex ![2,1,0,6,3,4,5] (by decide)

private def reindex5 : Fin 7 ≃ Fin 7 :=
  cycleReindex ![5,1,0,6,2,3,4] (by decide)

/-- For each bad mask, every vertex of degree at least four is the common
vertex of two spanning squares. -/
private lemma rooted_mask (p : ℕ × ℕ) (hp : p ∈ badMasks) (r : Fin p.1)
    (hr : 4 ≤ (maskGraph p.1 p.2).degree r) :
    ∃ e : Fin 7 ≃ Fin p.1, e 0 = r ∧
      ∀ i j, (maskGraph 7 1312877).Adj i j → (maskGraph p.1 p.2).Adj (e i) (e j) := by
  simp only [badMasks, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ∀ v, ¬4 ≤ (maskGraph 4 45).degree v) r hr)
  · exact False.elim ((by decide : ∀ v, ¬4 ≤ (maskGraph 5 413).degree v) r hr)
  · exact False.elim ((by decide : ∀ v, ¬4 ≤ (maskGraph 7 1345633).degree v) r hr)
  · have he := (by decide : ∀ v, 4 ≤ (maskGraph 7 1312877).degree v → v = 0) r hr
    exact ⟨Equiv.refl _, he.symm, fun _ _ h => h⟩
  · exact False.elim ((by decide : ∀ v, ¬4 ≤ (maskGraph 7 1353825).degree v) r hr)
  · have he := (by decide : ∀ v, 4 ≤ (maskGraph 7 1345645).degree v → v = 0) r hr
    exact ⟨Equiv.refl _, he.symm, by decide⟩
  · exact False.elim ((by decide : ∀ v, ¬4 ≤ (maskGraph 7 1362529).degree v) r hr)
  · have he := (by decide : ∀ v, 4 ≤ (maskGraph 7 1370721).degree v → v = 2 ∨ v = 5) r hr
    rcases he with rfl | rfl
    · exact ⟨reindex2, by decide, by decide⟩
    · exact ⟨reindex5, by decide, by decide⟩

lemma rooted_cycles {W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (r : W) (hr : 4 ≤ H.degree r) (h : InB H) :
    ∃ e : Fin 7 ≃ W, e 0 = r ∧ ∀ i j, (maskGraph 7 1312877).Adj i j → H.Adj (e i) (e j) := by
  obtain ⟨p,hp,⟨iso⟩⟩ := h
  have hdeg : 4 ≤ (maskGraph p.1 p.2).degree (iso.symm r) := by
    simpa only [iso.symm.degree_eq] using hr
  obtain ⟨e,he,hedge⟩ := rooted_mask p hp (iso.symm r) hdeg
  refine ⟨e.trans iso.toEquiv, ?_, fun i j hij => iso.toHom.map_adj (hedge i j hij)⟩
  change iso (e 0) = r
  rw [he, iso.apply_symm_apply]

private def exceptionEdges : List (Fin 10 × Fin 10) :=
  [(0,1),(1,2),(2,3),(0,4),(4,5),(5,6),(6,3),(0,7),(7,8),(8,9),(9,3)]

private lemma exception_edges :
    ∀ i j, (maskGraph 10 22026270147145).Adj i j →
      (i,j) ∈ exceptionEdges ∨ (j,i) ∈ exceptionEdges := by decide

lemma exception_colouring :
    HasFDomColOn (maskGraph 10 22026270147145) Finset.univ (fun _ => 1) (2/5) := by
  have h := hasCol_of_cert 10 22026270147145 2 5 [1,1,1,1,1,1,1,1,1,1] 1 5
    [(153,1),(156,1),(354,1),(581,1),(802,1)] (by decide)
  have he : (fun v : Fin 10 => (([1,1,1,1,1,1,1,1,1,1] : List ℕ).getD v.val 0 : ℝ) / ((1 : ℕ) : ℝ)) =
      (fun _ => 1) := by
    funext v
    fin_cases v <;> norm_num
  rw [he] at h
  exact h

namespace Config
variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] (p : Config G)

private lemma opposite_attachments
    (hc4 : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    {l m r : {v // p.Outside v}} (hne : l ≠ r)
    (hl : G.Adj p.a l.val ∨ G.Adj p.b l.val)
    (hr : G.Adj p.a r.val ∨ G.Adj p.b r.val)
    (hlm : G.Adj l.val m.val) (hmr : G.Adj m.val r.val) :
    (G.Adj p.a l.val ∧ G.Adj r.val p.b) ∨ (G.Adj p.a r.val ∧ G.Adj l.val p.b) := by
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · exact False.elim (hne (Subtype.ext (hc4 _ _ _ _ m.property.1.symm hl hlm.symm hr hmr)))
  · exact Or.inl ⟨hl,hr.symm⟩
  · exact Or.inr ⟨hr,hl.symm⟩
  · exact False.elim (hne (Subtype.ext (hc4 _ _ _ _ m.property.2.2.2.symm hl hlm.symm hr hmr)))

private lemma injective_path : Function.Injective (![p.a,p.x,p.y,p.b] : Fin 4 → V) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [p.ax.ne, p.ax.ne.symm, p.xy.ne,p.xy.ne.symm,
    p.yb.ne,p.yb.ne.symm,p.ay,p.ay.symm,p.xb,p.xb.symm,p.ab,p.ab.symm]

private lemma lift_two_arms (q : Fin 6 ≃ {v // p.Outside v})
    (h0 : G.Adj p.a (q 0).val) (h1 : G.Adj (q 0).val (q 1).val)
    (h2 : G.Adj (q 1).val (q 2).val) (h3 : G.Adj (q 2).val p.b)
    (h4 : G.Adj p.a (q 3).val) (h5 : G.Adj (q 3).val (q 4).val)
    (h6 : G.Adj (q 4).val (q 5).val) (h7 : G.Adj (q 5).val p.b) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  let f : Fin 4 ⊕ Fin 6 → V := Sum.elim ![p.a,p.x,p.y,p.b] (fun i => (q i).val)
  have hi : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (p.injective_path h)
    · have hj := (q j).property
      fin_cases i <;> simp [f, Outside] at h hj <;> tauto
    · have hi' := (q i).property
      fin_cases j <;> simp [f, Outside, eq_comm] at h hi' <;> tauto
    · exact congrArg Sum.inr (q.injective (Subtype.ext h))
  have hs : Function.Surjective f := by
    intro v
    by_cases hv : p.Outside v
    · obtain ⟨i,he⟩ := q.surjective ⟨v,hv⟩
      exact ⟨Sum.inr i, congrArg Subtype.val he⟩
    · have he : p.collapse v = none := by simp [collapse,hv]
      rcases (p.collapse_none_iff _).mp he with rfl | rfl | rfl | rfl
      · exact ⟨Sum.inl 0,rfl⟩
      · exact ⟨Sum.inl 1,rfl⟩
      · exact ⟨Sum.inl 2,rfl⟩
      · exact ⟨Sum.inl 3,rfl⟩
  let e : Fin 10 ≃ V := finSumFinEquiv.symm.trans (Equiv.ofBijective f ⟨hi,hs⟩)
  have e0 : e 0 = p.a := rfl
  have e1 : e 1 = p.x := rfl
  have e2 : e 2 = p.y := rfl
  have e3 : e 3 = p.b := rfl
  have e4 : e 4 = (q 0).val := rfl
  have e5 : e 5 = (q 1).val := rfl
  have e6 : e 6 = (q 2).val := rfl
  have e7 : e 7 = (q 3).val := rfl
  have e8 : e 8 = (q 4).val := rfl
  have e9 : e 9 = (q 5).val := rfl
  have hedges (i j : Fin 10) (h : (i,j) ∈ exceptionEdges) : G.Adj (e i) (e j) := by
    simp only [exceptionEdges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
      first | exact p.ax | exact p.xy | exact p.yb | assumption
  have hmap (i j : Fin 10) (h : (maskGraph 10 22026270147145).Adj i j) : G.Adj (e i) (e j) :=
    (exception_edges i j h).elim (hedges i j) (fun hh => (hedges j i hh).symm)
  have h := exception_colouring.map e.toEmbedding hmap (fun _ => 1) (fun _ => le_rfl)
  have hu : Finset.univ.map e.toEmbedding = Finset.univ := by
    ext v
    obtain ⟨u,rfl⟩ := e.surjective v
    simp
  rw [hu] at h
  exact h

lemma exceptional (hc4 : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (hbad : InB p.graph) : HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  obtain ⟨e,er,ee⟩ := rooted_cycles none p.degree_root hbad
  have hs (i : Fin 6) : ∃ u : {v // p.Outside v}, e i.succ = some u := by
    cases hh : e i.succ with
    | none => exact False.elim ((Fin.succ_ne_zero i) (e.injective (hh.trans er.symm)))
    | some u => exact ⟨u,rfl⟩
  let z (i : Fin 6) := (hs i).choose
  have hz (i : Fin 6) : e i.succ = some (z i) := (hs i).choose_spec
  have hinj : Function.Injective z := by
    intro i j h
    apply Fin.succ_injective _
    apply e.injective
    rw [hz, hz, h]
  have hc := Fintype.card_congr e
  change Fintype.card (Fin 7) = Fintype.card (Option {v // p.Outside v}) at hc
  simp only [Fintype.card_fin, Fintype.card_option] at hc
  let q : Fin 6 ≃ {v // p.Outside v} :=
    Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp; omega⟩)
  have hroot (i : Fin 6) (h : (maskGraph 7 1312877).Adj 0 i.succ) :
      G.Adj p.a (q i).val ∨ G.Adj p.b (q i).val := by
    have h' := ee _ _ h
    rw [er, hz] at h'
    exact (p.graph_adj_none_some _).mp h'
  have hmiddle (i j : Fin 6) (h : (maskGraph 7 1312877).Adj i.succ j.succ) :
      G.Adj (q i).val (q j).val := by
    have h' := ee _ _ h
    rw [hz, hz] at h'
    exact (p.graph_adj_some_some _ _).mp h'
  have h01 := hmiddle 0 1 (by decide)
  have h12 := hmiddle 1 2 (by decide)
  have h34 := hmiddle 3 4 (by decide)
  have h45 := hmiddle 4 5 (by decide)
  have hA := p.opposite_attachments hc4 (q.injective.ne (by decide : (0 : Fin 6) ≠ 2))
    (hroot 0 (by decide)) (hroot 2 (by decide)) h01 h12
  have hB := p.opposite_attachments hc4 (q.injective.ne (by decide : (3 : Fin 6) ≠ 5))
    (hroot 3 (by decide)) (hroot 5 (by decide)) h34 h45
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact p.lift_two_arms q hA.1 h01 h12 hA.2 hB.1 h34 h45 hB.2
  · let e' := (Equiv.swap (3 : Fin 6) 5).trans q
    exact p.lift_two_arms e' hA.1 h01 h12 hA.2 hB.1 h45.symm h34.symm hB.2
  · let e' := (Equiv.swap (0 : Fin 6) 2).trans q
    exact p.lift_two_arms e' hA.1 h12.symm h01.symm hA.2 hB.1 h34 h45 hB.2
  · let e' := ((Equiv.swap (0 : Fin 6) 2).trans (Equiv.swap 3 5)).trans q
    exact p.lift_two_arms e' hA.1 h12.symm h01.symm hA.2 hB.1 h45.symm h34.symm hB.2

end Config
end
end OMA.FDN1.Contract3

-- ===== Claim5.lean =====
namespace OMA.FDN1
open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private lemma triangle_separates (h8 : 8 ≤ Fintype.card V)
    {a x y : V} (hax : G.Adj a x) (hxy : G.Adj x y) (hya : G.Adj y a) (hay : a ≠ y)
    (hx : G.degree x = 2) (hy : G.degree y = 2) :
    ¬ (G.induce {w | w ≠ a}).Connected := by
  classical
  intro hc
  have hnx := Hammock.two_neighbors G hx hax.symm hxy hay
  have hny := Hammock.two_neighbors G hy hxy.symm hya hax.ne.symm
  have hqc : ({a,x,y} : Finset V).card < (Finset.univ : Finset V).card := by
    simp [Finset.card_insert_of_notMem, hax.ne, hay, hxy.ne]
    omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hqc
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
  let K := G.induce {w | w ≠ a}
  let u : {w // w ≠ a} := ⟨x,hax.ne.symm⟩
  let v : {w // w ≠ a} := ⟨z,hz.1⟩
  have hclosed {s t : {w // w ≠ a}} (hst : K.Adj s t)
      (hs : s.val = x ∨ s.val = y) : t.val = x ∨ t.val = y := by
    change G.Adj s.val t.val at hst
    have ht := (G.mem_neighborFinset _ _).mpr hst
    rcases hs with hs | hs
    · rw [hs, hnx, Finset.mem_insert, Finset.mem_singleton] at ht
      exact Or.inr (ht.resolve_left t.property)
    · rw [hs, hny, Finset.mem_insert, Finset.mem_singleton] at ht
      exact Or.inl (ht.resolve_right t.property)
  have hwalk {s t : {w // w ≠ a}} (w : K.Walk s t) (hs : s.val = x ∨ s.val = y) :
      t.val = x ∨ t.val = y := by
    induction w with
    | nil => exact hs
    | cons h _ ih => exact ih (hclosed h hs)
  obtain ⟨w⟩ := hc.preconnected u v
  exact (hwalk w (Or.inl rfl)).elim hz.2.1 hz.2.2

/-- The suspended-path contraction of Claim 5, parameterized by Claims 1–3. -/
theorem claim5_core (h : MinCtx G)
    (hconn : ∀ v : V, (G.induce {w | w ≠ v}).Connected)
    (hmin : ∀ v, 2 ≤ G.degree v)
    (hind : ∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2)
    (hc4 : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) :
    ∀ a x y b, G.Adj a x → G.Adj x y → G.Adj y b → a ≠ y → x ≠ b →
      G.degree x = 2 → G.degree y = 2 → 3 ≤ G.degree a → 3 ≤ G.degree b →
      a ≠ b ∧ ∃ z, G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2 := by
  classical
  intro a x y b hax hxy hyb hay hxb hx hy ha hb
  have hab : a ≠ b := by
    intro he
    subst b
    exact triangle_separates G h.card hax hxy hyb hay hx hy (hconn a)
  refine ⟨hab,?_⟩
  by_contra hbad
  have noCommon (v : V) (hav : G.Adj a v) (hbv : G.Adj b v) : False :=
    hbad ⟨v,hav,hbv.symm,hind a v hav ha⟩
  have noEdge (hab' : G.Adj a b) : False := by
    have := hind a b hab' ha
    omega
  let p : Contract3.Config G := ⟨a,x,y,b,hax,hxy,hyb,hay,hxb,hab,hx,hy,ha,hb,noEdge,noCommon⟩
  have hweak : HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
    by_cases hex : InB p.graph
    · exact p.exceptional hc4 hex
    · have hc := p.connected h.conn
      have hs : 2 ≤ Fintype.card p.Vertices := by
        have hr := p.degree_root
        have hbound := p.graph.degree_lt_card_verts (none : p.Vertices)
        omega
      have hcol := h.good _ p.graph hc hs p.small_edge hex
      obtain ⟨w,hw⟩ := hcol
      have hD := p.minDegree hmin
      have hw' : IsFDomColOn p.graph Finset.univ (fun _ => 1) (2/5) w := by
        refine hw.mono_demand ?_
        intro v _
        have hne : p.graph.degree v ≠ 1 := by have := hD v; omega
        simp [f5,hne]
      exact p.lift_colouring hind ⟨w,hw'⟩
  apply h.bad
  obtain ⟨w,hw⟩ := hweak
  refine ⟨w,hw.mono_demand ?_⟩
  intro v _
  unfold f5
  split_ifs <;> norm_num

end OMA.FDN1

-- ===== D_Claims.lean =====
/-!
# Project FDN part 2, layer 4, session 2 (tooling): claims 2, 3, 6 and cycles

Each claim is stated for the minimal-counterexample context `MinCtx Γ` with claim 1 (`Γ - v` connected for every `v`)
and its degree corollary as explicit hypotheses, so this file does not import the skeleton `Layer4.lean` (which imports
it). The skeleton's `claimN Γ h` is `S2.claimN Γ h (claim1 Γ h) (claim1_deg Γ h)`.
-/

namespace OMA.FDN1.S2
open OMA.S_arxiv_2302_11668 OMA.FDN1
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `Γ - a` connected gives walks avoiding `a` -/
lemma avoid_of_induce {Γ : SimpleGraph V} {a : V} (h : (Γ.induce {w | w ≠ a}).Connected) {x y : V} (hx : x ≠ a)
    (hy : y ≠ a) : AvoidR Γ a x y := by
  obtain ⟨q⟩ := h.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  show AvoidR Γ a ((SimpleGraph.Embedding.induce (G := Γ) {w | w ≠ a}).toHom ⟨x, hx⟩)
    ((SimpleGraph.Embedding.induce (G := Γ) {w | w ≠ a}).toHom ⟨y, hy⟩)
  refine ⟨q.map (SimpleGraph.Embedding.induce _).toHom, fun hmem => ?_⟩
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
  obtain ⟨z, -, e⟩ := hmem
  exact z.2 e

/-- deleting an edge `ab`: neighbourhoods -/
lemma adj_del {Γ : SimpleGraph V} {a b v w : V} :
    (Γ.deleteEdges {s(a, b)}).Adj v w ↔ Γ.Adj v w ∧ ¬ (s(v, w) = s(a, b)) := by
  simp [SimpleGraph.deleteEdges_adj]

lemma degree_del_ge {Γ : SimpleGraph V} {a b : V} (v : V) :
    Γ.degree v ≤ (Γ.deleteEdges {s(a, b)}).degree v + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have : Γ.neighborFinset v ⊆ insert (if v = a then b else a) ((Γ.deleteEdges {s(a, b)}).neighborFinset v) := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset, adj_del]
    by_cases e : s(v, w) = s(a, b)
    · left
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · have : v ≠ w := Γ.ne_of_adj hw
        split_ifs with h'
        · exact absurd h' this
        · rfl
    · exact Or.inr ⟨hw, e⟩
  exact (Finset.card_le_card this).trans (Finset.card_insert_le _ _)

lemma degree_del_eq {Γ : SimpleGraph V} {a b v : V} (hva : v ≠ a) (hvb : v ≠ b) :
    (Γ.deleteEdges {s(a, b)}).degree v = Γ.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, adj_del]
  constructor
  · exact fun h => h.1
  · intro h; refine ⟨h, fun e => ?_⟩
    rcases Sym2.eq_iff.1 e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hva rfl
    · exact hvb rfl

/-- **Claim 2.** No edge joins two vertices of degree at least 3. -/
theorem claim2 (Γ : SimpleGraph V) (h : MinCtx Γ) (h1 : ∀ v : V, (Γ.induce {w | w ≠ v}).Connected)
    (hdeg : ∀ v, 2 ≤ Γ.degree v) : ∀ a b, Γ.Adj a b → 3 ≤ Γ.degree a → Γ.degree b = 2 := by
  intro a b hab ha
  by_contra hb2
  have hb : 3 ≤ Γ.degree b := by have := hdeg b; omega
  set H := Γ.deleteEdges {s(a, b)} with hH
  have hHle : H ≤ Γ := Γ.deleteEdges_le _
  -- a has a neighbour c other than b
  obtain ⟨c, hac, hcb⟩ : ∃ c, Γ.Adj a c ∧ c ≠ b := by
    by_contra hno; push Not at hno
    have : Γ.neighborFinset a ⊆ {b} := fun t ht => by
      rw [SimpleGraph.mem_neighborFinset] at ht; exact Finset.mem_singleton.2 (hno t ht)
    have := Finset.card_le_card this
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this; simp at this; omega
  -- H is connected: every vertex reaches a
  have hconn : H.Connected := by
    have hne : Nonempty V := ⟨a⟩
    refine SimpleGraph.Connected.mk (fun x y => ?_)
    have reach_a : ∀ x, H.Reachable a x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; rfl
      · have hca : c ≠ a := (Γ.ne_of_adj hac).symm
        obtain ⟨q, hq⟩ := avoid_of_induce (h1 a) hca hxa
        have hq' : ∀ e ∈ q.edges, e ∈ H.edgeSet := by
          intro e he
          rw [hH, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
          refine ⟨q.edges_subset_edgeSet he, fun hs => ?_⟩
          rw [Set.mem_singleton_iff] at hs; subst hs
          exact hq (q.fst_mem_support_of_mem_edges he)
        have hacH : H.Adj a c := (adj_del).2 ⟨hac, fun e => by
          rcases Sym2.eq_iff.1 e with ⟨-, rfl⟩ | ⟨rfl, -⟩
          · exact hcb rfl
          · exact Γ.ne_of_adj hab rfl⟩
        exact ⟨SimpleGraph.Walk.cons hacH (q.transfer H hq')⟩
    exact (reach_a x).symm.trans (reach_a y)
  -- fewer edges
  have hE : H.edgeFinset.card < Γ.edgeFinset.card := by
    apply Finset.card_lt_card
    refine ⟨SimpleGraph.edgeFinset_subset_edgeFinset.2 hHle, fun hsub => ?_⟩
    have : s(a, b) ∈ Γ.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hab
    have := hsub this
    rw [SimpleGraph.mem_edgeFinset, hH, SimpleGraph.edgeSet_deleteEdges] at this
    exact this.2 rfl
  -- the colouring of H lifts to Γ
  have hT : T5 H := h.good V H hconn (by have := h.card; omega) (by convert hE) (not_inB_of_card H h.card)
  apply h.bad
  obtain ⟨w, hw⟩ := hT
  refine ⟨w, (hw.mono_graph hHle).mono_demand (fun v _ => ?_)⟩
  -- no leaves anywhere: demand 1 on both sides
  have hv : (Γ.deleteEdges {s(a, b)}).degree v ≠ 1 := by
    by_cases hva : v = a
    · subst hva; have := degree_del_ge (Γ := Γ) (a := v) (b := b) v; omega
    by_cases hvb : v = b
    · subst hvb; have := degree_del_ge (Γ := Γ) (a := a) (b := v) v; omega
    rw [degree_del_eq hva hvb]; have := hdeg v; omega
  have hv' : Γ.degree v ≠ 1 := by have := hdeg v; omega
  unfold f5; rw [if_neg hv']; split_ifs with hH1
  · exact absurd (by convert hH1) hv
  · exact le_rfl

end OMA.FDN1.S2

-- ===== D_Extend.lean =====
/-!
# Project FDN part 2, package D: gluing by pattern coupling, and the two-vertex-cut extension (L4)

`glue`: two colourings `w₁` of `G[C₁]` and `w₂` of `G[C₂]` at the same rate combine into one of `G[C₁ ∪ C₂]` as soon as
some pattern of a set (a function `π : Finset V → κ`, κ finite) has the same distribution under both, and the pattern
of a support set determines its trace on `C₁ ∩ C₂`. The coupling pairs `S` with `T` of the same pattern,
`W (S, T) = w₁ S * w₂ T / m (π S)`, and the combined colour class is `S ∪ T`.
With `π S = (v ∈ S)` this is gluing at a cut vertex (L3); with `π S = (u ∈ S, v ∈ S)` and a mixture of two colourings of
the second part it is the paper's Lemma `extension` (L4), `extend` below.
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

section sums

/-- an `if` inside a sum of nonnegative terms -/
lemma sum_ite_nonneg {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (P : α → Prop) [DecidablePred P] :
    0 ≤ ∑ a, (if P a then w a else 0) :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hw a]

lemma sum_ite_add {α : Type} [Fintype α] (w : α → ℝ) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ a, (if P a then w a else 0) = ∑ a, (if P a ∧ Q a then w a else 0) + ∑ a, (if P a ∧ ¬ Q a then w a else 0) := by
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro a _
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

lemma sum_ite_congr {α : Type} [Fintype α] (w : α → ℝ) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a, w a ≠ 0 → (P a ↔ Q a)) : ∑ a, (if P a then w a else 0) = ∑ a, (if Q a then w a else 0) := by
  apply Finset.sum_congr rfl; intro a _
  by_cases h0 : w a = 0
  · simp [h0]
  · simp only [h a h0]

lemma sum_ite_le {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ a, w a ≠ 0 → P a → Q a) :
    ∑ a, (if P a then w a else 0) ≤ ∑ a, (if Q a then w a else 0) := by
  apply Finset.sum_le_sum; intro a _
  by_cases h0 : w a = 0
  · simp [h0]
  by_cases hp : P a
  · simp [hp, h a h0 hp]
  · rw [if_neg hp]; split_ifs <;> simp [hw a]

end sums

section couple

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- mass of a pattern class -/
noncomputable def pmass (π : Finset V → κ) (w : Finset V → ℝ) (k : κ) : ℝ :=
  ∑ S : Finset V, if π S = k then w S else 0

/-- the coupling of two families with the same pattern masses -/
noncomputable def cpl (π : Finset V → κ) (w₁ w₂ : Finset V → ℝ) (p : Finset V × Finset V) : ℝ :=
  if π p.1 = π p.2 ∧ pmass π w₁ (π p.1) ≠ 0 then w₁ p.1 * w₂ p.2 / pmass π w₁ (π p.1) else 0

lemma pmass_zero (π : Finset V → κ) (w : Finset V → ℝ) (hw : ∀ S, 0 ≤ w S) (S : Finset V)
    (h : pmass π w (π S) = 0) : w S = 0 := by
  unfold pmass at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => by split_ifs <;> simp [hw T])).1 h S (Finset.mem_univ _)
  simpa using this

lemma cpl_nonneg (π : Finset V → κ) (w₁ w₂ : Finset V → ℝ) (h₁ : ∀ S, 0 ≤ w₁ S) (h₂ : ∀ S, 0 ≤ w₂ S)
    (p : Finset V × Finset V) : 0 ≤ cpl π w₁ w₂ p := by
  unfold cpl; split_ifs with h
  · apply div_nonneg (mul_nonneg (h₁ _) (h₂ _))
    unfold pmass; exact sum_ite_nonneg _ h₁ _
  · exact le_rfl

/-- first marginal -/
lemma cpl_fst (π : Finset V → κ) (w₁ w₂ : Finset V → ℝ) (h₁ : ∀ S, 0 ≤ w₁ S)
    (hm : ∀ k, pmass π w₁ k = pmass π w₂ k) (S : Finset V) :
    ∑ T : Finset V, cpl π w₁ w₂ (S, T) = w₁ S := by
  by_cases h0 : pmass π w₁ (π S) = 0
  · rw [pmass_zero π w₁ h₁ S h0]; apply Finset.sum_eq_zero; intro T _; simp [cpl, h0]
  · have : ∀ T, cpl π w₁ w₂ (S, T) = (if π T = π S then w₂ T else 0) * (w₁ S / pmass π w₁ (π S)) := by
      intro T; unfold cpl
      by_cases e : π S = π T
      · rw [if_pos ⟨e, h0⟩, if_pos e.symm]; ring
      · simp [e, Ne.symm e]
    simp only [this, ← Finset.sum_mul]
    rw [show (∑ T : Finset V, if π T = π S then w₂ T else 0) = pmass π w₂ (π S) from rfl, ← hm, mul_div_cancel₀ _ h0]

/-- second marginal -/
lemma cpl_snd (π : Finset V → κ) (w₁ w₂ : Finset V → ℝ) (h₂ : ∀ S, 0 ≤ w₂ S)
    (hm : ∀ k, pmass π w₁ k = pmass π w₂ k) (T : Finset V) :
    ∑ S : Finset V, cpl π w₁ w₂ (S, T) = w₂ T := by
  by_cases h0 : pmass π w₁ (π T) = 0
  · rw [hm] at h0; rw [pmass_zero π w₂ h₂ T h0]; apply Finset.sum_eq_zero; intro S _
    unfold cpl; split_ifs with h
    · simp [pmass_zero π w₂ h₂ T h0]
    · rfl
  · have : ∀ S, cpl π w₁ w₂ (S, T) = (if π S = π T then w₁ S else 0) * (w₂ T / pmass π w₁ (π T)) := by
      intro S; unfold cpl
      by_cases e : π S = π T
      · simp [e, h0]; ring
      · simp [e]
    simp only [this, ← Finset.sum_mul]
    rw [show (∑ S : Finset V, if π S = π T then w₁ S else 0) = pmass π w₁ (π T) from rfl, mul_div_cancel₀ _ h0]

lemma cpl_ne_zero (π : Finset V → κ) (w₁ w₂ : Finset V → ℝ) {p : Finset V × Finset V} (h : cpl π w₁ w₂ p ≠ 0) :
    π p.1 = π p.2 ∧ w₁ p.1 ≠ 0 ∧ w₂ p.2 ≠ 0 := by
  unfold cpl at h; split_ifs at h with hc
  · refine ⟨hc.1, fun e => h (by simp [e]), fun e => h (by simp [e])⟩
  · exact absurd rfl h

end couple

/-- pushforward of a weight on pairs along union -/
noncomputable def pushU (W : Finset V × Finset V → ℝ) (U : Finset V) : ℝ :=
  ∑ S : Finset V, ∑ T : Finset V, if S ∪ T = U then W (S, T) else 0

lemma sum_pushU (W : Finset V × Finset V → ℝ) (P : Finset V → Prop) [DecidablePred P] :
    ∑ U : Finset V, (if P U then pushU W U else 0) = ∑ S : Finset V, ∑ T : Finset V, (if P (S ∪ T) then W (S, T) else 0) := by
  unfold pushU
  calc ∑ U : Finset V, (if P U then ∑ S : Finset V, ∑ T : Finset V, (if S ∪ T = U then W (S, T) else 0) else 0)
      = ∑ U : Finset V, ∑ S : Finset V, ∑ T : Finset V, (if S ∪ T = U then (if P U then W (S, T) else 0) else 0) := by
        apply Finset.sum_congr rfl; intro U _
        by_cases hP : P U
        · simp only [hP, if_true]
        · simp only [hP, if_false]; symm; apply Finset.sum_eq_zero; intro S _
          apply Finset.sum_eq_zero; intro T _; split_ifs <;> rfl
    _ = ∑ S : Finset V, ∑ T : Finset V, ∑ U : Finset V, (if S ∪ T = U then (if P U then W (S, T) else 0) else 0) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro S _; rw [Finset.sum_comm]
    _ = ∑ S : Finset V, ∑ T : Finset V, (if P (S ∪ T) then W (S, T) else 0) := by
        apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro T _
        rw [Finset.sum_ite_eq]; simp

lemma sum_pair_fst (W : Finset V × Finset V → ℝ) (w : Finset V → ℝ) (hW : ∀ S, ∑ T : Finset V, W (S, T) = w S)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ S : Finset V, ∑ T : Finset V, (if P S then W (S, T) else 0) = ∑ S : Finset V, (if P S then w S else 0) := by
  apply Finset.sum_congr rfl; intro S _
  by_cases h : P S
  · simp [h, hW S]
  · simp [h]

lemma sum_pair_snd (W : Finset V × Finset V → ℝ) (w : Finset V → ℝ) (hW : ∀ T, ∑ S : Finset V, W (S, T) = w T)
    (P : Finset V → Prop) [DecidablePred P] :
    ∑ S : Finset V, ∑ T : Finset V, (if P T then W (S, T) else 0) = ∑ T : Finset V, (if P T then w T else 0) := by
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro T _
  by_cases h : P T
  · simp [h, hW T]
  · simp [h]

/-- a predicate on pairs that agrees with one on the first (or second) set wherever the weight is nonzero -/
lemma sum_pair_congr (W : Finset V × Finset V → ℝ) (P Q : Finset V → Finset V → Prop)
    [∀ S T, Decidable (P S T)] [∀ S T, Decidable (Q S T)] (h : ∀ S T, W (S, T) ≠ 0 → (P S T ↔ Q S T)) :
    ∑ S : Finset V, ∑ T : Finset V, (if P S T then W (S, T) else 0) =
      ∑ S : Finset V, ∑ T : Finset V, (if Q S T then W (S, T) else 0) := by
  apply Finset.sum_congr rfl; intro S _; apply Finset.sum_congr rfl; intro T _
  by_cases h0 : W (S, T) = 0
  · simp [h0]
  · simp only [h S T h0]

lemma sum_pair_le (W : Finset V × Finset V → ℝ) (hW : ∀ p, 0 ≤ W p) (P Q : Finset V → Finset V → Prop)
    [∀ S T, Decidable (P S T)] [∀ S T, Decidable (Q S T)] (h : ∀ S T, W (S, T) ≠ 0 → P S T → Q S T) :
    ∑ S : Finset V, ∑ T : Finset V, (if P S T then W (S, T) else 0) ≤
      ∑ S : Finset V, ∑ T : Finset V, (if Q S T then W (S, T) else 0) := by
  apply Finset.sum_le_sum; intro S _; apply Finset.sum_le_sum; intro T _
  by_cases h0 : W (S, T) = 0
  · simp [h0]
  by_cases hp : P S T
  · simp [hp, h S T h0 hp]
  · rw [if_neg hp]; split_ifs <;> simp [hW (S, T)]

lemma dominates_union_left {G : SimpleGraph V} {S T : Finset V} {x : V} (h : Dominates G S x) :
    Dominates G (S ∪ T) x := by
  rcases h with h | ⟨u, hu, hux⟩
  · exact Or.inl (Finset.mem_union_left _ h)
  · exact Or.inr ⟨u, Finset.mem_union_left _ hu, hux⟩

lemma dominates_union_right {G : SimpleGraph V} {S T : Finset V} {x : V} (h : Dominates G T x) :
    Dominates G (S ∪ T) x := by
  rcases h with h | ⟨u, hu, hux⟩
  · exact Or.inl (Finset.mem_union_right _ h)
  · exact Or.inr ⟨u, Finset.mem_union_right _ hu, hux⟩

/-- **Gluing by pattern coupling.** -/
theorem glue {κ : Type} [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} {C₁ C₂ : Finset V} {f₁ f₂ : V → ℝ}
    {r : ℝ} {w₁ w₂ : Finset V → ℝ} (h₁ : IsFDomColOn G C₁ f₁ r w₁) (h₂ : IsFDomColOn G C₂ f₂ r w₂)
    (π : Finset V → κ) (hm : ∀ k, pmass π w₁ k = pmass π w₂ k)
    (hagree : ∀ S T, w₁ S ≠ 0 → w₂ T ≠ 0 → π S = π T → ∀ x ∈ C₁, x ∈ C₂ → (x ∈ S ↔ x ∈ T)) :
    IsFDomColOn G (C₁ ∪ C₂) (fun x => if x ∈ C₁ then f₁ x else f₂ x) r (pushU (cpl π w₁ w₂)) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h₁
  obtain ⟨b0, b1, b2, b3, b4⟩ := h₂
  set W := cpl π w₁ w₂ with hWdef
  have W0 : ∀ p, 0 ≤ W p := cpl_nonneg π w₁ w₂ a0 b0
  have Wf : ∀ S, ∑ T : Finset V, W (S, T) = w₁ S := cpl_fst π w₁ w₂ a0 hm
  have Ws : ∀ T, ∑ S : Finset V, W (S, T) = w₂ T := cpl_snd π w₁ w₂ b0 hm
  have Wnz : ∀ S T, W (S, T) ≠ 0 → π S = π T ∧ w₁ S ≠ 0 ∧ w₂ T ≠ 0 := fun S T h => cpl_ne_zero π w₁ w₂ h
  -- sums over all sets as sums with a trivially true predicate
  have tot : ∀ (P : Finset V → Prop) [DecidablePred P], ∑ U : Finset V, (if P U then pushU W U else 0) =
      ∑ S : Finset V, ∑ T : Finset V, (if P (S ∪ T) then W (S, T) else 0) := fun P _ => sum_pushU W P
  refine ⟨fun U => Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun T _ => by split_ifs <;> simp [W0 (S, T)],
    fun U hU => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- support
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases e : S ∪ T = U
    · rw [if_pos e] at hT; obtain ⟨-, n1, n2⟩ := Wnz S T hT
      rw [← e]; exact Finset.union_subset_union (a1 S n1) (b1 T n2)
    · rw [if_neg e] at hT; exact absurd rfl hT
  · -- total weight
    have := tot (fun _ => True); simp only [if_true] at this
    rw [this, ← a2]; apply Finset.sum_congr rfl; intro S _; exact Wf S
  · -- load
    unfold load
    rw [tot (fun U => x ∈ U)]
    by_cases hx1 : x ∈ C₁
    · rw [sum_pair_congr W (fun S T => x ∈ S ∪ T) (fun S _ => x ∈ S) ?_, sum_pair_fst W w₁ Wf (fun S => x ∈ S)]
      · exact a3 x hx1
      · intro S T hW; obtain ⟨e, n1, n2⟩ := Wnz S T hW
        simp only [Finset.mem_union]
        constructor
        · rintro (h | h)
          · exact h
          · exact (hagree S T n1 n2 e x hx1 (b1 T n2 h)).2 h
        · exact Or.inl
    · have hx2 : x ∈ C₂ := by simpa [hx1] using hx
      rw [sum_pair_congr W (fun S T => x ∈ S ∪ T) (fun _ T => x ∈ T) ?_, sum_pair_snd W w₂ Ws (fun T => x ∈ T)]
      · exact b3 x hx2
      · intro S T hW; obtain ⟨-, n1, -⟩ := Wnz S T hW
        simp only [Finset.mem_union]
        exact ⟨fun h => h.resolve_left (fun h' => hx1 (a1 S n1 h')), Or.inr⟩
  · -- domination
    unfold domProb
    rw [tot (fun U => Dominates G U x)]
    by_cases hx1 : x ∈ C₁
    · simp only [hx1, if_true]
      refine (a4 x hx1).trans ?_
      unfold domProb
      rw [← sum_pair_fst W w₁ Wf (fun S => Dominates G S x)]
      exact sum_pair_le W W0 _ _ (fun S T _ h => dominates_union_left h)
    · have hx2 : x ∈ C₂ := by simpa [hx1] using hx
      simp only [hx1, if_false]
      refine (b4 x hx2).trans ?_
      unfold domProb
      rw [← sum_pair_snd W w₂ Ws (fun T => Dominates G T x)]
      exact sum_pair_le W W0 _ _ (fun S T _ h => dominates_union_right h)

section extension

/-- the pattern of a set at the separator `{u, v}` -/
def pat2 (u v : V) (S : Finset V) : Bool × Bool := (decide (u ∈ S), decide (v ∈ S))

/-- the four pattern masses, from the two loads and the joint mass `a` -/
lemma pmass_pat2 (u v : V) (w : Finset V → ℝ) (htot : ∑ S : Finset V, w S = 1) :
    pmass (pat2 u v) w (true, true) = ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) ∧
    pmass (pat2 u v) w (true, false) = load w u - ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) ∧
    pmass (pat2 u v) w (false, true) = load w v - ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) ∧
    pmass (pat2 u v) w (false, false) =
      1 - load w u - load w v + ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) := by
  have e : ∀ b c : Bool, ∀ S, pat2 u v S = (b, c) ↔ ((u ∈ S ↔ b = true) ∧ (v ∈ S ↔ c = true)) := by
    intro b c S; cases b <;> cases c <;> simp [pat2]
  have tt : pmass (pat2 u v) w (true, true) = ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) := by
    unfold pmass; exact sum_ite_congr w _ _ (fun S _ => by simp [e])
  have tf : pmass (pat2 u v) w (true, false) = ∑ S : Finset V, (if u ∈ S ∧ ¬ v ∈ S then w S else 0) := by
    unfold pmass; exact sum_ite_congr w _ _ (fun S _ => by simp [e])
  have ft : pmass (pat2 u v) w (false, true) = ∑ S : Finset V, (if v ∈ S ∧ ¬ u ∈ S then w S else 0) := by
    unfold pmass; exact sum_ite_congr w _ _ (fun S _ => by simp [e]; tauto)
  have ff : pmass (pat2 u v) w (false, false) = ∑ S : Finset V, (if ¬ u ∈ S ∧ ¬ v ∈ S then w S else 0) := by
    unfold pmass; exact sum_ite_congr w _ _ (fun S _ => by simp [e])
  have lu := sum_ite_add w (fun S => u ∈ S) (fun S => v ∈ S)
  have lv := sum_ite_add w (fun S => v ∈ S) (fun S => u ∈ S)
  have l1 := sum_ite_add w (fun _ => True) (fun S => u ∈ S)
  have l2 := sum_ite_add w (fun S => ¬ u ∈ S) (fun S => v ∈ S)
  have c1 : ∑ S : Finset V, (if v ∈ S ∧ u ∈ S then w S else 0) = ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w S else 0) :=
    sum_ite_congr w _ _ (fun S _ => and_comm)
  have c2 : ∑ S : Finset V, (if ¬ u ∈ S ∧ v ∈ S then w S else 0) = ∑ S : Finset V, (if v ∈ S ∧ ¬ u ∈ S then w S else 0) :=
    sum_ite_congr w _ _ (fun S _ => and_comm)
  simp only [true_and, if_true] at l1
  unfold load
  refine ⟨tt, ?_, ?_, ?_⟩
  · rw [tf]; beta_reduce at lu; linarith
  · rw [ft]; beta_reduce at lv c2 l2; linarith
  · rw [ff]; beta_reduce at l1 l2 lu c2; linarith

lemma pmass_mix (π : Finset V → Bool × Bool) (w₁ w₀ : Finset V → ℝ) (α : ℝ) (k : Bool × Bool) :
    pmass π (fun S => α * w₁ S + (1 - α) * w₀ S) k = α * pmass π w₁ k + (1 - α) * pmass π w₀ k := by
  unfold pmass; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp

/-- **Extension across a two-vertex cut (paper, Lemma `extension`).** `G[C']` and `G[CH]` meet exactly in `{u, v}`.
A colouring of `G[C']` and two colourings of `G[CH]` at the same rate `r > 0`, in one of which `u` and `v` never lie in
a common colour class and in the other always together, combine into a colouring of `G[C' ∪ CH]`, with demand `f'` on
`C'` and `h` elsewhere. -/
theorem extend {G : SimpleGraph V} {C' CH : Finset V} {u v : V} (huv : u ≠ v) (hcap : C' ∩ CH = {u, v})
    {f' h : V → ℝ} {r : ℝ} (hr : 0 < r) {w' w₀ w₁ : Finset V → ℝ}
    (h' : IsFDomColOn G C' f' r w') (h₀ : IsFDomColOn G CH h r w₀) (h₁ : IsFDomColOn G CH h r w₁)
    (hd₀ : ∀ S, w₀ S ≠ 0 → ¬ (u ∈ S ∧ v ∈ S)) (hd₁ : ∀ S, w₁ S ≠ 0 → (u ∈ S ↔ v ∈ S)) :
    HasFDomColOn G (C' ∪ CH) (fun x => if x ∈ C' then f' x else h x) r := by
  have hu : u ∈ C' ∩ CH := by rw [hcap]; simp
  have hv : v ∈ C' ∩ CH := by rw [hcap]; simp
  rw [Finset.mem_inter] at hu hv
  obtain ⟨a0, a1, a2, a3, a4⟩ := h'
  set a := ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w' S else 0) with ha
  have ha0 : 0 ≤ a := sum_ite_nonneg w' a0 _
  have har : a ≤ r := by
    rw [← a3 u hu.1]; unfold load; exact sum_ite_le w' a0 _ _ (fun S _ h => h.1)
  set α := a / r with hα
  have hα0 : 0 ≤ α := div_nonneg ha0 hr.le
  have hα1 : α ≤ 1 := (div_le_one hr).2 har
  -- the mixture of the two colourings of G[CH]
  have hM := (IsFDomColOn.mix h₁ h₀ α hα0 hα1)
  rw [show α * r + (1 - α) * r = r by ring] at hM
  have hM' := hM.mono_demand (f := h) (fun x _ => le_of_eq (by ring))
  -- pattern masses
  obtain ⟨b0, b1, b2, b3, b4⟩ := h₀
  obtain ⟨c0, c1, c2, c3, c4⟩ := h₁
  obtain ⟨p1, p2, p3, p4⟩ := pmass_pat2 u v w' a2
  obtain ⟨q1, q2, q3, q4⟩ := pmass_pat2 u v w₀ b2
  obtain ⟨s1, s2, s3, s4⟩ := pmass_pat2 u v w₁ c2
  have j0 : ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w₀ S else 0) = 0 := by
    rw [sum_ite_congr w₀ _ (fun _ => False) (fun S hS => iff_false_intro (hd₀ S hS))]; simp
  have j1 : ∑ S : Finset V, (if u ∈ S ∧ v ∈ S then w₁ S else 0) = r := by
    rw [← c3 u hu.2]; unfold load
    exact sum_ite_congr w₁ _ _ (fun S hS => ⟨fun h => h.1, fun h => ⟨h, (hd₁ S hS).1 h⟩⟩)
  have lu' := a3 u hu.1; have lv' := a3 v hv.1
  have lu0 := b3 u hu.2; have lv0 := b3 v hv.2; have lu1 := c3 u hu.2; have lv1 := c3 v hv.2
  have hαr : α * r = a := div_mul_cancel₀ a hr.ne'
  have hm : ∀ k, pmass (pat2 u v) w' k = pmass (pat2 u v) (fun S => α * w₁ S + (1 - α) * w₀ S) k := by
    rintro ⟨b, c⟩
    rw [pmass_mix]
    cases b <;> cases c
    · rw [p4, q4, s4, j0, j1, lu', lv', lu0, lv0, lu1, lv1]; linarith [hαr]
    · rw [p3, q3, s3, j0, j1, lv', lv0, lv1]; linarith [hαr]
    · rw [p2, q2, s2, j0, j1, lu', lu0, lu1]; linarith [hαr]
    · rw [p1, q1, s1, j0, j1]; linarith [hαr]
  have hagree : ∀ S T, w' S ≠ 0 → (fun S => α * w₁ S + (1 - α) * w₀ S) T ≠ 0 →
      pat2 u v S = pat2 u v T → ∀ x ∈ C', x ∈ CH → (x ∈ S ↔ x ∈ T) := by
    intro S T _ _ e x hx1 hx2
    have hx : x ∈ C' ∩ CH := Finset.mem_inter.2 ⟨hx1, hx2⟩
    rw [hcap] at hx
    simp only [pat2, Prod.mk.injEq, decide_eq_decide] at e
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact e.1
    · rw [Finset.mem_singleton] at hx; subst hx; exact e.2
  exact ⟨_, glue ⟨a0, a1, a2, a3, a4⟩ hM' (pat2 u v) hm hagree⟩

end extension

end OMA.FDN1

-- ===== D_PathCol.lean =====
/-!
# Project FDN part 2, G1-D1: colourings of a long path with 5 colours, 2 per vertex (rate 2/5)

For every path length `ℓ ≥ 4` (vertices `0 … ℓ`) there are two colourings `c : ℕ → Finset (Fin 5)`, each vertex getting
2 of the 5 colours, such that every interior vertex `0 < i < ℓ` sees all 5 colours in its closed neighbourhood
`{i-1, i, i+1}`; in one the endpoint colour sets are disjoint, in the other they are equal. A uniformly random colour
class is then a set containing each vertex with probability 2/5 that dominates every interior vertex.

Proof: explicit witnesses for small `ℓ`, and `ℓ → ℓ + 5` by inserting one period of `T i = {2i, 2i+1} (mod 5)` after
the first two vertices (every witness starts `{0,1}, {2,3}`, and three consecutive `T`s cover all colours).
-/

namespace OMA.FDN1.PathCol

/-- every three consecutive sets cover all colours -/
def covB : List (Finset (Fin 5)) → Bool
  | a :: b :: c :: t => decide (a ∪ b ∪ c = Finset.univ) && covB (b :: c :: t)
  | _ => true

/-- a sequence `s 0, …, s ℓ` of 2-sets, interior triples covering, as a Boolean (checked by `decide`) -/
def okB (s : List (Finset (Fin 5))) : Bool := s.all (fun x => decide (x.card = 2)) && covB s

theorem covB_get : ∀ (s : List (Finset (Fin 5))), covB s = true →
    ∀ i, 0 < i → i + 1 < s.length → s.getD (i - 1) ∅ ∪ s.getD i ∅ ∪ s.getD (i + 1) ∅ = Finset.univ
  | [], _, i, _, h => by simp at h
  | [_], _, i, _, h => by simp at h
  | [_, _], _, i, _, h => by simp at h; all_goals omega
  | a :: b :: c :: t, hc, i, hi, hl => by
    simp only [covB, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      simpa using hc.1
    · have := covB_get (b :: c :: t) hc.2 (i - 1) (by omega) (by simp at hl ⊢; omega)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simpa [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega] using this

/-- the period inserted by the induction step -/
def blk : List (Finset (Fin 5)) := [{0, 1}, {2, 3}, {4, 0}, {1, 2}, {3, 4}]

theorem okB_ext (t : List (Finset (Fin 5))) (h : okB ({0, 1} :: {2, 3} :: t) = true) :
    okB (blk ++ ({0, 1} :: {2, 3} :: t)) = true := by
  simp only [okB, Bool.and_eq_true, List.all_append, List.all_cons] at h ⊢
  refine ⟨⟨by decide, h.1⟩, ?_⟩
  have h2 := h.2
  simp only [blk, List.cons_append, List.nil_append, covB, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
  refine ⟨by decide, by decide, by decide, by decide, by decide, h2⟩

/-- what the induction carries: a witness of length `ℓ + 1` starting `{0,1}, {2,3}` -/
def Wit (eq : Bool) (ℓ : ℕ) : Prop :=
  ∃ t : List (Finset (Fin 5)), let s := ({0, 1} :: {2, 3} :: t); s.length = ℓ + 1 ∧ okB s = true ∧
    (if eq then s.getD ℓ ∅ = {0, 1} else Disjoint ({0, 1} : Finset (Fin 5)) (s.getD ℓ ∅))

theorem wit_step (eq : Bool) (ℓ : ℕ) (h : Wit eq ℓ) : Wit eq (ℓ + 5) := by
  obtain ⟨t, hl, hok, he⟩ := h
  have hg : (blk ++ ({0, 1} :: {2, 3} :: t)).getD (ℓ + 5) ∅ = ({0, 1} :: {2, 3} :: t).getD ℓ ∅ := by
    simp [blk]
  refine ⟨[{4, 0}, {1, 2}, {3, 4}, {0, 1}, {2, 3}] ++ t, ?_, ?_, ?_⟩
  · simp at hl ⊢; omega
  · simpa [blk] using okB_ext t hok
  · simpa [blk] using (show (if eq = true then (blk ++ ({0, 1} :: {2, 3} :: t)).getD (ℓ + 5) ∅ = {0, 1}
        else Disjoint ({0, 1} : Finset (Fin 5)) ((blk ++ ({0, 1} :: {2, 3} :: t)).getD (ℓ + 5) ∅)) by rw [hg]; exact he)

theorem wit_dj : ∀ ℓ, 4 ≤ ℓ → Wit false ℓ
  | 4, _ => ⟨[{0, 4}, {0, 1}, {2, 3}], by decide, by decide, by decide⟩
  | 5, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {2, 4}], by decide, by decide, by decide⟩
  | 6, _ => ⟨[{0, 4}, {1, 2}, {0, 3}, {1, 4}, {2, 3}], by decide, by decide, by decide⟩
  | 7, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}], by decide, by decide, by decide⟩
  | 8, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {2, 4}], by decide, by decide, by decide⟩
  | ℓ + 9, _ => wit_step false (ℓ + 4) (wit_dj (ℓ + 4) (by omega))

theorem wit_eq : ∀ ℓ, 5 ≤ ℓ → Wit true ℓ
  | 5, _ => ⟨[{0, 4}, {1, 2}, {3, 4}, {0, 1}], by decide, by decide, by decide⟩
  | 6, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}], by decide, by decide, by decide⟩
  | 7, _ => ⟨[{0, 4}, {1, 2}, {0, 3}, {1, 4}, {2, 3}, {0, 1}], by decide, by decide, by decide⟩
  | 8, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {1, 2}, {3, 4}, {0, 1}], by decide, by decide, by decide⟩
  | 9, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}], by decide, by decide, by decide⟩
  | ℓ + 10, _ => wit_step true (ℓ + 5) (wit_eq (ℓ + 5) (by omega))

/-- from a list witness to a colouring of the path `0 … ℓ` -/
theorem col_of_list (s : List (Finset (Fin 5))) (ℓ : ℕ) (hl : s.length = ℓ + 1) (hok : okB s = true) :
    (∀ i, i ≤ ℓ → (s.getD i ∅).card = 2) ∧
    (∀ i, 0 < i → i < ℓ → s.getD (i - 1) ∅ ∪ s.getD i ∅ ∪ s.getD (i + 1) ∅ = Finset.univ) := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  refine ⟨fun i hi => ?_, fun i h0 hi => covB_get s hok.2 i h0 (by omega)⟩
  have hi' : i < s.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  exact hok.1 _ (List.getElem_mem _)

/-- **G1-D1.** For every path length `ℓ ≥ 4`: two colourings with 5 colours, 2 per vertex, every interior vertex
seeing all 5 colours in its closed neighbourhood; endpoint colour sets disjoint in the first, equal in the second. -/
theorem path_colourings (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    (∃ c : ℕ → Finset (Fin 5), (∀ i, i ≤ ℓ → (c i).card = 2) ∧
        (∀ i, 0 < i → i < ℓ → c (i - 1) ∪ c i ∪ c (i + 1) = Finset.univ) ∧ Disjoint (c 0) (c ℓ)) ∧
    (∃ c : ℕ → Finset (Fin 5), (∀ i, i ≤ ℓ → (c i).card = 2) ∧
        (∀ i, 0 < i → i < ℓ → c (i - 1) ∪ c i ∪ c (i + 1) = Finset.univ) ∧ c 0 = c ℓ) := by
  constructor
  · obtain ⟨t, hl, hok, he⟩ := wit_dj ℓ hℓ
    obtain ⟨h1, h2⟩ := col_of_list _ ℓ hl hok
    exact ⟨fun i => ({0, 1} :: {2, 3} :: t : List (Finset (Fin 5))).getD i ∅, h1, h2, by simpa using he⟩
  · rcases Nat.lt_or_ge ℓ 5 with h4 | h5
    · obtain rfl : ℓ = 4 := by omega
      have hok : okB [{0, 1}, {0, 2}, {3, 4}, {1, 2}, {0, 1}] = true := by decide
      obtain ⟨h1, h2⟩ := col_of_list _ 4 rfl hok
      exact ⟨fun i => ([{0, 1}, {0, 2}, {3, 4}, {1, 2}, {0, 1}] : List (Finset (Fin 5))).getD i ∅, h1, h2, by decide⟩
    · obtain ⟨t, hl, hok, he⟩ := wit_eq ℓ h5
      obtain ⟨h1, h2⟩ := col_of_list _ ℓ hl hok
      exact ⟨fun i => ({0, 1} :: {2, 3} :: t : List (Finset (Fin 5))).getD i ∅, h1, h2, by simpa using he.symm⟩

end OMA.FDN1.PathCol

-- ===== D_Path.lean =====
/-!
# Project FDN part 2, package D: long suspended paths (L5, length at least 4)

A path `p 0, …, p ℓ` in `G` (injective, consecutive vertices adjacent) carries, for `ℓ ≥ 4`, two `2/5`-colourings of
`G[{p 0, …, p ℓ}]` with demand `1` on the interior and `0` at the ends: in one the ends never share a colour class, in
the other they always do (`path_colourings`, weight `1/5` on each colour class). With `extend` (two-vertex cut
`{p 0, p ℓ}`), any `2/5`-colouring of a part `G[C']` meeting the path only in its ends extends over the path.
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

section path

variable (p : ℕ → V) (ℓ : ℕ)

/-- the vertex set of the path -/
def pathSet : Finset V := (Finset.range (ℓ + 1)).image p

/-- colour class `j` of a colouring `c` of the path -/
def pclass (c : ℕ → Finset (Fin 5)) (j : Fin 5) : Finset V := ((Finset.range (ℓ + 1)).filter (fun i => j ∈ c i)).image p

/-- uniform weight on the five colour classes -/
noncomputable def pw (c : ℕ → Finset (Fin 5)) (S : Finset V) : ℝ := ∑ j : Fin 5, if S = pclass p ℓ c j then 1 / 5 else 0

/-- demand: 0 at the ends, 1 elsewhere -/
noncomputable def pdem (x : V) : ℝ := if x = p 0 ∨ x = p ℓ then 0 else 1

variable {p ℓ}

lemma sum_pw (c : ℕ → Finset (Fin 5)) (Q : Finset V → Prop) [DecidablePred Q] :
    ∑ S : Finset V, (if Q S then pw p ℓ c S else 0) = ∑ j : Fin 5, if Q (pclass p ℓ c j) then 1 / 5 else 0 := by
  unfold pw
  calc ∑ S : Finset V, (if Q S then ∑ j : Fin 5, (if S = pclass p ℓ c j then (1 / 5 : ℝ) else 0) else 0)
      = ∑ S : Finset V, ∑ j : Fin 5, (if pclass p ℓ c j = S then (if Q S then (1 / 5 : ℝ) else 0) else 0) := by
        apply Finset.sum_congr rfl; intro S _
        by_cases hQ : Q S
        · simp only [hQ, if_true]; apply Finset.sum_congr rfl; intro j _; simp [eq_comm]
        · simp only [hQ, if_false]; symm; apply Finset.sum_eq_zero; intro j _; split_ifs <;> rfl
    _ = ∑ j : Fin 5, ∑ S : Finset V, (if pclass p ℓ c j = S then (if Q S then (1 / 5 : ℝ) else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin 5, if Q (pclass p ℓ c j) then 1 / 5 else 0 := by
        apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_ite_eq]; simp

lemma mem_pclass (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → p i = p j → i = j) (c : ℕ → Finset (Fin 5)) (j : Fin 5) {i : ℕ}
    (hi : i ≤ ℓ) : p i ∈ pclass p ℓ c j ↔ j ∈ c i := by
  unfold pclass
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hj⟩, e⟩
    rwa [hinj k i (by omega) hi e] at hj
  · intro h; exact ⟨i, ⟨by omega, h⟩, rfl⟩

lemma sum_fifth (s : Finset (Fin 5)) : ∑ j : Fin 5, (if j ∈ s then (1 / 5 : ℝ) else 0) = s.card / 5 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; ring

theorem pw_col {G : SimpleGraph V} (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → p i = p j → i = j)
    (hadj : ∀ i, i < ℓ → G.Adj (p i) (p (i + 1))) (c : ℕ → Finset (Fin 5)) (hcard : ∀ i, i ≤ ℓ → (c i).card = 2)
    (hcov : ∀ i, 0 < i → i < ℓ → c (i - 1) ∪ c i ∪ c (i + 1) = Finset.univ) :
    IsFDomColOn G (pathSet p ℓ) (pdem p ℓ) (2 / 5) (pw p ℓ c) := by
  have nn : ∀ S, 0 ≤ pw p ℓ c S := fun S => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  refine ⟨nn, fun S hS => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases e : S = pclass p ℓ c j
    · rw [e]; unfold pclass pathSet; exact Finset.image_subset_image (Finset.filter_subset _ _)
    · rw [if_neg e] at hj; exact absurd rfl hj
  · have := sum_pw (p := p) (ℓ := ℓ) c (fun _ => True); simp only [if_true] at this
    rw [this]; simp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    unfold load; rw [sum_pw c (fun S => p i ∈ S)]
    simp only [mem_pclass hinj c _ (show i ≤ ℓ by omega)]
    rw [sum_fifth, hcard i (by omega)]; norm_num
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    have d0 : 0 ≤ domProb G (pw p ℓ c) (p i) := sum_ite_nonneg _ nn _
    unfold pdem
    split_ifs with hend
    · exact d0
    · have h0 : i ≠ 0 := fun e => hend (Or.inl (by rw [e]))
      have hl : i ≠ ℓ := fun e => hend (Or.inr (by rw [e]))
      unfold domProb; rw [sum_pw c (fun S => Dominates G S (p i))]
      have : ∀ j : Fin 5, Dominates G (pclass p ℓ c j) (p i) := by
        intro j
        have hj : j ∈ c (i - 1) ∪ c i ∪ c (i + 1) := by rw [hcov i (by omega) (by omega)]; exact Finset.mem_univ _
        simp only [Finset.mem_union] at hj
        rcases hj with (hj | hj) | hj
        · refine Or.inr ⟨p (i - 1), (mem_pclass hinj c j (by omega)).2 hj, ?_⟩
          have := hadj (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
        · exact Or.inl ((mem_pclass hinj c j (by omega)).2 hj)
        · exact Or.inr ⟨p (i + 1), (mem_pclass hinj c j (by omega)).2 hj, (hadj i (by omega)).symm⟩
      simp only [this, if_true]; norm_num

/-- **Long suspended paths (L5, length ≥ 4).** A `2/5`-colouring of `G[C']`, where `C'` meets the path exactly in its two
ends, extends to `G[C' ∪ path]`, with demand `1` on the interior of the path. -/
theorem long_path_extend {G : SimpleGraph V} (hℓ : 4 ≤ ℓ) (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → p i = p j → i = j)
    (hadj : ∀ i, i < ℓ → G.Adj (p i) (p (i + 1))) {C' : Finset V} (hcap : C' ∩ pathSet p ℓ = {p 0, p ℓ})
    {f' : V → ℝ} {w' : Finset V → ℝ} (h' : IsFDomColOn G C' f' (2 / 5) w') :
    HasFDomColOn G (C' ∪ pathSet p ℓ) (fun x => if x ∈ C' then f' x else pdem p ℓ x) (2 / 5) := by
  obtain ⟨⟨c₀, k₀, v₀, d₀⟩, ⟨c₁, k₁, v₁, e₁⟩⟩ := PathCol.path_colourings ℓ hℓ
  have hne : p 0 ≠ p ℓ := fun e => by have := hinj 0 ℓ (by omega) le_rfl e; omega
  refine extend hne hcap (by norm_num) h' (pw_col hinj hadj c₀ k₀ v₀) (pw_col hinj hadj c₁ k₁ v₁) ?_ ?_
  · intro S hS ⟨h0, hl⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases e : S = pclass p ℓ c₀ j
    · subst e
      rw [mem_pclass hinj c₀ j (Nat.zero_le _)] at h0
      rw [mem_pclass hinj c₀ j le_rfl] at hl
      exact Finset.disjoint_left.1 d₀ h0 hl
    · rw [if_neg e] at hj; exact hj rfl
  · intro S hS
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases e : S = pclass p ℓ c₁ j
    · subst e
      rw [mem_pclass hinj c₁ j (Nat.zero_le _), mem_pclass hinj c₁ j le_rfl, e₁]
    · rw [if_neg e] at hj; exact absurd rfl hj

end path

end OMA.FDN1

-- ===== D_Cycle.lean =====
/-!
# Project FDN part 2, package D: cycles of length at least 8 have a dominating 2/5-colouring

A cycle `p 0, …, p m` (`n = m + 1 ≥ 8` vertices, injective, `p (k % n)` adjacent to `p ((k+1) % n)` for every `k`) in any
graph `G` carries a `2/5`-colouring of `G[{p 0, …, p m}]` with demand `1` everywhere. Extra edges of `G` only help.
Combinatorics: a cyclic sequence of 2-subsets of `Fin 5` with every three cyclically consecutive covering `Fin 5`
(base lengths 8–12 by `decide`, then one period of `{2i, 2i+1} mod 5` inserted after the start). C4 and C7 have none.
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

namespace PathCol

theorem covB_ext (u : List (Finset (Fin 5))) (h : covB ({0, 1} :: {2, 3} :: u) = true) :
    covB (blk ++ ({0, 1} :: {2, 3} :: u)) = true := by
  simp only [blk, List.cons_append, List.nil_append, covB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨by decide, by decide, by decide, by decide, by decide, h⟩

/-- a cyclic witness of length `n`, starting `{0,1}, {2,3}` -/
def CWit (n : ℕ) : Prop :=
  ∃ t : List (Finset (Fin 5)), (t.length + 2 = n) ∧ okB ({0, 1} :: {2, 3} :: t) = true ∧
    covB (({0, 1} :: {2, 3} :: t) ++ [{0, 1}, {2, 3}]) = true

theorem cwit_step (n : ℕ) (h : CWit n) : CWit (n + 5) := by
  obtain ⟨t, hl, hok, hc⟩ := h
  refine ⟨[{4, 0}, {1, 2}, {3, 4}, {0, 1}, {2, 3}] ++ t, by simp; omega, by simpa [blk] using okB_ext t hok, ?_⟩
  have := covB_ext (t ++ [{0, 1}, {2, 3}]) (by simpa using hc)
  simpa [blk] using this

theorem cwit : ∀ n, 8 ≤ n → CWit n
  | 8, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {1, 2}, {3, 4}], rfl, by decide, by decide⟩
  | 9, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {0, 4}], rfl, by decide, by decide⟩
  | 10, _ => ⟨[{0, 4}, {1, 2}, {0, 3}, {1, 4}, {2, 3}, {0, 1}, {2, 4}, {3, 4}], rfl, by decide, by decide⟩
  | 11, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {0, 4}, {1, 2}, {3, 4}], rfl, by decide, by decide⟩
  | 12, _ => ⟨[{0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {0, 4}, {0, 1}, {2, 3}, {0, 4}], rfl, by decide,
      by decide⟩
  | n + 13, _ => cwit_step (n + 8) (cwit (n + 8) (by omega))

end PathCol

variable {V : Type} [Fintype V] [DecidableEq V]

/-- the colours of the doubled-start list agree with the cyclic colours -/
lemma getD_wrap (t : List (Finset (Fin 5))) (k : ℕ) (hk : k ≤ t.length + 3) :
    ((({0, 1} :: {2, 3} :: t) ++ [{0, 1}, {2, 3}]) : List (Finset (Fin 5))).getD k ∅ =
      (({0, 1} :: {2, 3} :: t) : List (Finset (Fin 5))).getD (k % (t.length + 2)) ∅ := by
  set s : List (Finset (Fin 5)) := {0, 1} :: {2, 3} :: t with hs
  have hsl : s.length = t.length + 2 := by simp [hs]
  rcases Nat.lt_or_ge k (t.length + 2) with h | h
  · rw [Nat.mod_eq_of_lt h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hsl]
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e; simp [hs]
    · obtain rfl : k = t.length + 3 := by omega
      rw [show t.length + 3 - (t.length + 2) = 1 by omega,
        show (t.length + 3) % (t.length + 2) = 1 by
          rw [show t.length + 3 = 1 + (t.length + 2) by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)]
      simp [hs]

/-- **Cycles of length at least 8.** -/
theorem cycle_col_seq {G : SimpleGraph V} {p : ℕ → V} {m : ℕ} (hm : 7 ≤ m)
    (hinj : ∀ i j, i ≤ m → j ≤ m → p i = p j → i = j)
    (hadj : ∀ k, G.Adj (p (k % (m + 1))) (p ((k + 1) % (m + 1)))) :
    HasFDomColOn G (pathSet p m) (fun _ => 1) (2 / 5) := by
  obtain ⟨t, hl, hok, hc⟩ := PathCol.cwit (m + 1) (by omega)
  set s : List (Finset (Fin 5)) := {0, 1} :: {2, 3} :: t with hs
  set c : ℕ → Finset (Fin 5) := fun i => s.getD i ∅ with hcdef
  have hsl : s.length = m + 1 := by simp [hs]; omega
  obtain ⟨hcard, -⟩ := PathCol.col_of_list s m hsl hok
  have nn : ∀ S, 0 ≤ pw p m c S := fun S => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  refine ⟨pw p m c, nn, fun S hS => ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    by_cases e : S = pclass p m c j
    · rw [e]; unfold pclass pathSet; exact Finset.image_subset_image (Finset.filter_subset _ _)
    · rw [if_neg e] at hj; exact absurd rfl hj
  · have := sum_pw (p := p) (ℓ := m) c (fun _ => True); simp only [if_true] at this
    rw [this]; simp
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    unfold load; rw [sum_pw c (fun S => p i ∈ S)]
    simp only [mem_pclass hinj c _ (show i ≤ m by omega)]
    rw [sum_fifth, hcard i (by omega)]; norm_num
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_range] at hi
    -- the index of `p i` in the doubled list, with both neighbours inside it
    set j := if i = 0 then m + 1 else i with hj
    have hj1 : 1 ≤ j := by simp only [hj]; split_ifs <;> omega
    have hj2 : j ≤ m + 1 := by simp only [hj]; split_ifs <;> omega
    have hji : j % (m + 1) = i := by
      simp only [hj]; split_ifs with h
      · subst h; simp
      · exact Nat.mod_eq_of_lt (by omega)
    have cov := PathCol.covB_get _ hc j (by omega) (by simp; omega)
    have tl : t.length + 2 = m + 1 := hl
    rw [getD_wrap t _ (by omega), getD_wrap t _ (by omega), getD_wrap t _ (by omega), tl] at cov
    unfold domProb; rw [sum_pw c (fun S => Dominates G S (p i))]
    have : ∀ col : Fin 5, Dominates G (pclass p m c col) (p i) := by
      intro col
      have hcol : col ∈ c ((j - 1) % (m + 1)) ∪ c (j % (m + 1)) ∪ c ((j + 1) % (m + 1)) := by
        simp only [hcdef]; rw [cov]; exact Finset.mem_univ _
      simp only [Finset.mem_union] at hcol
      rcases hcol with (h | h) | h
      · refine Or.inr ⟨p ((j - 1) % (m + 1)), (mem_pclass hinj c col (by have := Nat.mod_lt (j - 1) (show 0 < m + 1 by omega); omega)).2 h, ?_⟩
        have := hadj (j - 1); rwa [show j - 1 + 1 = j by omega, hji] at this
      · rw [hji] at h; exact Or.inl ((mem_pclass hinj c col (by omega)).2 h)
      · refine Or.inr ⟨p ((j + 1) % (m + 1)), (mem_pclass hinj c col (by have := Nat.mod_lt (j + 1) (show 0 < m + 1 by omega); omega)).2 h, ?_⟩
        have := hadj j; rw [hji] at this; exact this.symm
    simp only [this, if_true]; norm_num

end OMA.FDN1

-- ===== D_CycleOrd.lean =====
/-!
# Project FDN part 2, layer 4, session 2: connected 2-regular graphs are cycles; `cycle_col`

From adjacent `v₀, v₁`, walk on by always taking the other neighbour. The first repeated vertex is `v₀`, reached after
`k` steps; the walk is then `k`-periodic, meets every vertex (connectedness), so `k = |V|`, and `cycle_col_seq` gives
the colouring.
-/

namespace OMA.FDN1.S2
open OMA.S_arxiv_2302_11668 OMA.FDN1
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)

/-- the neighbour of `u` other than `w` (any, if there is one) -/
noncomputable def oth (u w : V) : V := if h : ∃ t, Γ.Adj u t ∧ t ≠ w then h.choose else u

/-- the non-backtracking walk, as consecutive pairs -/
noncomputable def nbw (v₀ v₁ : V) : ℕ → V × V
  | 0 => (v₀, v₁)
  | k + 1 => ((nbw v₀ v₁ k).2, oth Γ (nbw v₀ v₁ k).2 (nbw v₀ v₁ k).1)

variable {Γ}

lemma nbr_two {u a b : V} (hu : Γ.degree u = 2) (ha : Γ.Adj u a) (hb : Γ.Adj u b) (hab : a ≠ b) {t : V}
    (ht : Γ.Adj u t) : t = a ∨ t = b := by
  have hsub : ({a, b} : Finset V) ⊆ Γ.neighborFinset u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  have heq : ({a, b} : Finset V) = Γ.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hu, Finset.card_pair hab])
  have : t ∈ ({a, b} : Finset V) := by rw [heq]; simpa
  simpa using this

lemma oth_spec {u w : V} (hu : Γ.degree u = 2) (huw : Γ.Adj u w) : Γ.Adj u (oth Γ u w) ∧ oth Γ u w ≠ w := by
  have hex : ∃ t, Γ.Adj u t ∧ t ≠ w := by
    by_contra hno; push Not at hno
    have : Γ.neighborFinset u ⊆ {w} := fun t ht => by
      rw [SimpleGraph.mem_neighborFinset] at ht; exact Finset.mem_singleton.2 (hno t ht)
    have := Finset.card_le_card this
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu] at this; simp at this
  unfold oth; rw [dif_pos hex]; exact hex.choose_spec

section walk

variable (h2 : ∀ v, Γ.degree v = 2) {v₀ v₁ : V} (h01 : Γ.Adj v₀ v₁)
include h2 h01

lemma nbw_adj : ∀ k, Γ.Adj (nbw Γ v₀ v₁ k).1 (nbw Γ v₀ v₁ k).2
  | 0 => h01
  | k + 1 => (oth_spec (h2 _) (nbw_adj k).symm).1

lemma nbw_nb (k : ℕ) : (nbw Γ v₀ v₁ (k + 2)).1 ≠ (nbw Γ v₀ v₁ k).1 :=
  (oth_spec (h2 _) (nbw_adj h2 h01 k).symm).2

/-- the vertex sequence: `p k` adjacent to `p (k+1)`, and `p (k+2) ≠ p k` -/
lemma p_adj (k : ℕ) : Γ.Adj (nbw Γ v₀ v₁ k).1 (nbw Γ v₀ v₁ (k + 1)).1 := nbw_adj h2 h01 k

/-- the pair at `k` determines the rest -/
lemma nbw_shift {k : ℕ} (hk : nbw Γ v₀ v₁ k = nbw Γ v₀ v₁ 0) : ∀ i, nbw Γ v₀ v₁ (k + i) = nbw Γ v₀ v₁ i
  | 0 => hk
  | i + 1 => by
    show ((nbw Γ v₀ v₁ (k + i)).2, oth Γ (nbw Γ v₀ v₁ (k + i)).2 (nbw Γ v₀ v₁ (k + i)).1) =
      ((nbw Γ v₀ v₁ i).2, oth Γ (nbw Γ v₀ v₁ i).2 (nbw Γ v₀ v₁ i).1)
    rw [nbw_shift hk i]

end walk

/-- a property closed under adjacency propagates along walks -/
lemma reach_closed (S : V → Prop) (hS : ∀ u w, S u → Γ.Adj u w → S w) :
    ∀ {a b : V} (q : Γ.Walk a b), S a → S b
  | _, _, .nil, h => h
  | _, _, .cons hadj q, h => reach_closed S hS q (hS _ _ h hadj)

/-- **A connected 2-regular graph on at least 3 vertices is a cycle through all its vertices.** -/
theorem two_regular_cycle (hc : Γ.Connected) (h3 : 3 ≤ Fintype.card V) (h2 : ∀ v, Γ.degree v = 2) :
    ∃ p : ℕ → V, (∀ i j, i < Fintype.card V → j < Fintype.card V → p i = p j → i = j) ∧
      (∀ k, Γ.Adj (p (k % Fintype.card V)) (p ((k + 1) % Fintype.card V))) := by
  obtain ⟨v₀⟩ := hc.nonempty
  obtain ⟨v₁, h01⟩ : ∃ v₁, Γ.Adj v₀ v₁ := by
    have : 0 < (Γ.neighborFinset v₀).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, h2]; norm_num
    obtain ⟨t, ht⟩ := Finset.card_pos.1 this
    exact ⟨t, by simpa using ht⟩
  set p : ℕ → V := fun k => (nbw Γ v₀ v₁ k).1 with hp
  set N := Fintype.card V with hN
  have adj : ∀ k, Γ.Adj (p k) (p (k + 1)) := p_adj h2 h01
  have nb : ∀ k, p (k + 2) ≠ p k := nbw_nb h2 h01
  -- a repeat exists among p 0, …, p N
  have hrep : ∃ k, ∃ j < k, p j = p k := by
    obtain ⟨i, j, hij, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => p i) (by simp [hN])
    rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
    · exact ⟨j, i, h, e⟩
    · exact ⟨i, j, h, e.symm⟩
  obtain ⟨j, hjk, hj⟩ := Nat.find_spec hrep
  have hmin : ∀ k' < Nat.find hrep, ∀ j' < k', p j' ≠ p k' := fun k' hk' j' hj' e => Nat.find_min hrep hk' ⟨j', hj', e⟩
  generalize Nat.find hrep = k at hjk hj hmin
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 < k := by
    rcases (show k = 1 ∨ k = 2 ∨ 2 < k by omega) with e | e | e
    · exfalso; have : j = 0 := by omega
      subst this; rw [e] at hj; exact Γ.ne_of_adj (adj 0) hj
    · exfalso
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rw [e] at hj; exact nb 0 hj.symm
      · rw [e] at hj; exact Γ.ne_of_adj (adj 1) hj
    · exact e
  -- the first repeat returns to p 0
  have hj0 : j = 0 := by
    by_contra hj0
    -- p (k-1) is a neighbour of p k = p j, so it is p (j-1) or p (j+1)
    have hnj1 : Γ.Adj (p j) (p (j - 1)) := by
      have := adj (j - 1); rw [show j - 1 + 1 = j by omega] at this; exact this.symm
    have hnj2 : Γ.Adj (p j) (p (j + 1)) := adj j
    have hne : p (j - 1) ≠ p (j + 1) := by
      have := nb (j - 1); rw [show j - 1 + 2 = j + 1 by omega] at this; exact Ne.symm this
    have hpk : Γ.Adj (p j) (p (k - 1)) := by
      rw [hj]; have := adj (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
    rcases nbr_two (h2 _) hnj1 hnj2 hne hpk with e | e
    · exact hmin (k - 1) (by omega) (j - 1) (by omega) e.symm
    · rcases (show j + 1 < k - 1 ∨ j + 1 = k - 1 ∨ j + 1 = k by omega) with h' | h' | h'
      · exact hmin (k - 1) (by omega) (j + 1) h' e.symm
      · have := nb j; rw [show j + 2 = k by omega] at this; exact this hj.symm
      · exact Γ.ne_of_adj (adj j) (by rw [show j + 1 = k by omega]; exact hj)
  subst hj0
  -- the pair repeats: p (k+1) = p 1
  have hpair : nbw Γ v₀ v₁ k = nbw Γ v₀ v₁ 0 := by
    have hk0 : p k = v₀ := hj.symm
    have h1k : (nbw Γ v₀ v₁ k).2 = p (k + 1) := rfl
    have hn1 : Γ.Adj (p k) (p (k + 1)) := adj k
    have hprev : Γ.Adj (p k) (p (k - 1)) := by
      have := adj (k - 1); rw [show k - 1 + 1 = k by omega] at this; exact this.symm
    have hne : p (k - 1) ≠ p 1 := fun e => hmin (k - 1) (by omega) 1 (by omega) e.symm
    have h01' : Γ.Adj (p k) (p 1) := by rw [hk0]; exact h01
    rcases nbr_two (h2 _) hprev h01' hne hn1 with e | e
    · exact absurd e (by have := nb (k - 1); rwa [show k - 1 + 2 = k + 1 by omega] at this)
    · exact Prod.ext hk0 (h1k.trans e)
  have hper : ∀ i, p (k + i) = p i := fun i => congrArg Prod.fst (nbw_shift h2 h01 hpair i)
  have hmod : ∀ i, p i = p (i % k) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases Nat.lt_or_ge i k with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [show i = k + (i - k) by omega, hper, ih (i - k) (by omega), Nat.add_mod_left]
  have hinjk : ∀ a b, a < k → b < k → p a = p b → a = b := by
    intro a b ha hb e
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact hmin b hb a h e
    · exact hmin a ha b h e.symm
  -- every vertex is on the cycle
  have hcov : ∀ x, ∃ i < k, p i = x := by
    have closed : ∀ i, ∀ w, Γ.Adj (p i) w → ∃ i' < k, p i' = w := by
      intro i w hw
      have hpi : Γ.Adj (p i) (p (i + k - 1)) := by
        have := adj (i + k - 1); rw [show i + k - 1 + 1 = k + i by omega, hper] at this; exact this.symm
      have hne : p (i + 1) ≠ p (i + k - 1) := by
        have := nb (i + k - 1); rw [show i + k - 1 + 2 = k + (i + 1) by omega, hper] at this; exact this
      rcases nbr_two (h2 _) (adj i) hpi hne hw with e | e
      · exact ⟨(i + 1) % k, Nat.mod_lt _ (by omega), by rw [← hmod, e]⟩
      · exact ⟨(i + k - 1) % k, Nat.mod_lt _ (by omega), by rw [← hmod, e]⟩
    intro x
    obtain ⟨q⟩ := hc.preconnected v₀ x
    exact reach_closed (fun y => ∃ i < k, p i = y) (fun u w ⟨i, _, e⟩ huw => closed i w (e ▸ huw)) q
      ⟨0, by omega, rfl⟩
  have hkN : k = N := by
    have himg : (Finset.range k).image p = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]; exact hcov x
    have := Finset.card_image_of_injOn (s := Finset.range k) (f := p)
      (fun a ha b hb e => hinjk a b (by simpa using ha) (by simpa using hb) e)
    rw [himg, Finset.card_univ, Finset.card_range] at this
    omega
  refine ⟨p, fun a b ha hb e => hinjk a b (by omega) (by omega) e, fun i => ?_⟩
  rw [← hkN, ← hmod, ← hmod]; exact adj i

/-- **Skeleton's `cycle_col`.** -/
theorem cycle_col (Γ : SimpleGraph V) (hc : Γ.Connected) (h8 : 8 ≤ Fintype.card V) (h2 : ∀ v, Γ.degree v = 2) :
    HasFDomColOn Γ Finset.univ (fun _ => 1) (2 / 5) := by
  obtain ⟨p, hinj, hadj⟩ := two_regular_cycle hc (by omega) h2
  set N := Fintype.card V with hN
  have hm : N - 1 + 1 = N := by omega
  have hset : pathSet p (N - 1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    unfold pathSet
    rw [Finset.card_image_of_injOn (fun a ha b hb e => hinj a b (by simp at ha; omega) (by simp at hb; omega) e),
      Finset.card_range, hm]
  rw [← hset]
  exact cycle_col_seq (by omega) (fun i j hi hj e => hinj i j (by omega) (by omega) e) (by rw [hm]; exact hadj)

end OMA.FDN1.S2

-- ===== TwinCopy.lean =====
namespace OMA.FDN1

open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Copying membership from y to a new twin x preserves every old domination event.
The event that dominates y also dominates x. -/
theorem twin_copy_col {G : SimpleGraph V} {C : Finset V} {x y : V} {r : ℝ}
    (hx : x ∉ C) (hy : y ∈ C)
    (twin : ∀ u ∈ C, G.Adj u y → G.Adj u x)
    (hcol : HasFDomColOn G C (fun _ => 1) r) :
    HasFDomColOn G (insert x C) (fun _ => 1) r := by
  classical
  obtain ⟨w, hn, hs, ht, hl, hd⟩ := hcol
  let addTwin : Finset V → Finset V := fun S => if y ∈ S then insert x S else S
  let q : Finset V → ℝ := push addTwin w
  have sub (S : Finset V) : S ⊆ addTwin S := by
    by_cases h : y ∈ S
    · simpa [addTwin, h] using Finset.subset_insert x S
    · simp [addTwin, h]
  refine ⟨q, push_nonneg _ _ hn, ?_, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨S,hST,hw⟩ := push_ne_zero addTwin w T hT
    subst T
    have hSC := hs S hw
    by_cases hz : y ∈ S
    · simpa [addTwin, hz] using Finset.insert_subset_insert x hSC
    · simpa [addTwin,hz] using hSC.trans (Finset.subset_insert x C)
  · have h := sum_push addTwin w (fun _ => True)
    simpa [q, ht] using h
  · intro v hv
    unfold load
    change ∑ T : Finset V, (if v ∈ T then push addTwin w T else 0) = r
    rw [sum_push addTwin w (fun T => v ∈ T)]
    by_cases e : v = x
    · subst v
      rw [← hl y hy]
      unfold load
      apply Finset.sum_congr rfl
      intro S _
      by_cases hw : w S = 0
      · simp [hw]
      · have hxS : x ∉ S := fun hh => hx (hs S hw hh)
        by_cases h : y ∈ S <;> simp [addTwin,h,hxS]
    · have hvC := (Finset.mem_insert.mp hv).resolve_left e
      rw [← hl v hvC]
      unfold load
      apply Finset.sum_congr rfl
      intro S _
      by_cases h : y ∈ S <;> simp [addTwin,h,e]
  · intro v hv
    change (1 : ℝ) ≤ ∑ T : Finset V, if Dominates G T v then push addTwin w T else 0
    rw [sum_push addTwin w (fun T => Dominates G T v)]
    by_cases e : v = x
    · subst v
      apply (hd y hy).trans
      apply Finset.sum_le_sum
      intro S _
      by_cases hw : w S = 0
      · simp [hw]
      · by_cases h : Dominates G S y
        · have hxD : Dominates G (addTwin S) x := by
            rcases h with hyS | ⟨u,hu,hey⟩
            · exact Or.inl (by simp [addTwin,hyS])
            · exact Or.inr ⟨u,sub S hu,twin u (hs S hw hu) hey⟩
          simp [h,hxD]
        · simp only [if_neg h]
          split <;> simp [hn]
    · have hvC := (Finset.mem_insert.mp hv).resolve_left e
      apply (hd v hvC).trans
      apply Finset.sum_le_sum
      intro S _
      by_cases h : Dominates G S v
      · have hvD : Dominates G (addTwin S) v := by
          rcases h with hvS | ⟨u,hu,hev⟩
          · exact Or.inl (sub S hvS)
          · exact Or.inr ⟨u,sub S hu,hev⟩
        simp [h,hvD]
      · simp only [if_neg h]
        split <;> simp [hn]

end OMA.FDN1

-- ===== TwinStructure.lean =====
namespace OMA.FDN1

open Classical SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]

theorem degree_two_neighbors (G : SimpleGraph V) {x a b : V}
    (hd : G.degree x = 2) (hab : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) :
    ∀ u, G.Adj x u ↔ u = a ∨ u = b := by
  have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset x := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact G.mem_neighborFinset _ _ |>.2 ha
    · exact G.mem_neighborFinset _ _ |>.2 hb
  have he : ({a,b} : Finset V) = G.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [G.card_neighborFinset_eq_degree, hd]; simp [hab])
  intro u
  rw [← G.mem_neighborFinset, ← he]
  simp

private theorem walk_stays {W : Type} {G : SimpleGraph W} {p : W → Prop}
    (step : ∀ a b, G.Adj a b → p a → p b) {a b : W} (w : G.Walk a b) : p a → p b := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (step _ _ h ha)

private theorem closed_cut {G : SimpleGraph V} {S : Finset V} {r u : V}
    (hr : r ∈ S) (hu : u ∈ S) (hur : u ≠ r) (hcard : S.card < Fintype.card V)
    (connect : (G.induce {t | t ≠ r}).Connected)
    (closed : ∀ a ∈ S, a ≠ r → ∀ b, G.Adj a b → b ∈ S) : False := by
  have hs : S.card < (Finset.univ : Finset V).card := by simpa using hcard
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  have hvr : v ≠ r := fun e => hv (e.symm ▸ hr)
  obtain ⟨w⟩ := connect ⟨u,hur⟩ ⟨v,hvr⟩
  exact hv (walk_stays (p := fun t : {t // t ≠ r} => (t : V) ∈ S)
    (fun a b ha hab => closed a hab a.2 b ha) w hu)

theorem c4_suspended_twins (G : SimpleGraph V) (hcard : 8 ≤ Fintype.card V)
    (connect : ∀ v, (G.induce {w | w ≠ v}).Connected) (mindeg : ∀ v, 2 ≤ G.degree v)
    (noHigh : ∀ u v, G.Adj u v → 3 ≤ G.degree u → G.degree v = 2)
    {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) :
    (3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧ G.degree x = 2 ∧ G.degree y = 2) ∨
    (3 ≤ G.degree x ∧ 3 ≤ G.degree y ∧ G.degree a = 2 ∧ G.degree b = 2) := by
  let S : Finset V := {a,b,x,y}
  have hS : S.card < Fintype.card V :=
    lt_of_le_of_lt (by unfold S; exact Finset.card_le_four) (by omega)
  have ma : a ∈ S := by simp [S]
  have mb : b ∈ S := by simp [S]
  have mx : x ∈ S := by simp [S]
  have my : y ∈ S := by simp [S]
  have closes (u : V) (hu : u ∈ S) (hd : G.degree u = 2) (v : V) (hv : G.Adj u v) : v ∈ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rcases (degree_two_neighbors G hd hxy hax hay v).1 hv with rfl | rfl
      · exact mx
      · exact my
    · rcases (degree_two_neighbors G hd hxy hbx hby v).1 hv with rfl | rfl
      · exact mx
      · exact my
    · rcases (degree_two_neighbors G hd hab hax.symm hbx.symm v).1 hv with rfl | rfl
      · exact ma
      · exact mb
    · rcases (degree_two_neighbors G hd hab hay.symm hby.symm v).1 hv with rfl | rfl
      · exact ma
      · exact mb
  have noSingle (r u : V) (hr : r ∈ S) (hu : u ∈ S) (hur : u ≠ r)
      (hd : ∀ z ∈ S, z ≠ r → G.degree z = 2) : False :=
    closed_cut hr hu hur hS (connect r) (fun z hz hz' => closes z hz (hd z hz hz'))
  by_cases ha : 3 ≤ G.degree a
  · have dx := noHigh a x hax ha
    have dy := noHigh a y hay ha
    by_cases hb : 3 ≤ G.degree b
    · exact Or.inl ⟨ha,hb,dx,dy⟩
    · have db : G.degree b = 2 := by have := mindeg b; omega
      refine (noSingle a b ma mb hab.symm ?_).elim
      intro z hz hza
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hza rfl).elim
      · exact db
      · exact dx
      · exact dy
  · have da : G.degree a = 2 := by have := mindeg a; omega
    by_cases hb : 3 ≤ G.degree b
    · have dx := noHigh b x hbx hb
      have dy := noHigh b y hby hb
      refine (noSingle b a mb ma hab ?_).elim
      intro z hz hzb
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact da
      · exact (hzb rfl).elim
      · exact dx
      · exact dy
    · have db : G.degree b = 2 := by have := mindeg b; omega
      by_cases hx : 3 ≤ G.degree x
      · by_cases hy : 3 ≤ G.degree y
        · exact Or.inr ⟨hx,hy,da,db⟩
        · have dy : G.degree y = 2 := by have := mindeg y; omega
          refine (noSingle x a mx ma hax.ne ?_).elim
          intro z hz hzx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact da
          · exact db
          · exact (hzx rfl).elim
          · exact dy
      · have dx : G.degree x = 2 := by have := mindeg x; omega
        refine (noSingle y a my ma hay.ne ?_).elim
        intro z hz hzy
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact da
        · exact db
        · exact dx
        · exact (hzy rfl).elim

end OMA.FDN1

-- ===== TwinException.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

def addTwinGraph {n : Nat} (G : SimpleGraph (Fin n)) (i : Fin n) : SimpleGraph (Fin (n+1)) :=
  G.comap (Fin.lastCases i id)

instance {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    DecidableRel (addTwinGraph G i).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj (Fin.lastCases i id a) (Fin.lastCases i id b)))

private theorem exactTwinMask (m i b : Nat) (h :
    ∀ a c : Fin 8, (maskGraph 8 b).Adj a c ↔ (addTwinGraph (maskGraph 7 m) (Fin.ofNat 7 i)).Adj a c) :
    maskGraph 8 b = addTwinGraph (maskGraph 7 m) (Fin.ofNat 7 i) :=
  by ext a c; exact h a c

private theorem fullEightCert (m : Nat) (L : List (Nat × Nat))
    (cert : certCol 8 m 2 5 [5,5,5,5,5,5,5,5] 5 5 L = true) :
    HasFDomColOn (maskGraph 8 m) Finset.univ (fun _ => 1) (2/5) := by
  have h := hasCol_of_cert 8 m 2 5 [5,5,5,5,5,5,5,5] 5 5 L cert
  have hD : (fun v : Fin 8 => (([5,5,5,5,5,5,5,5] : List Nat).getD v.val 0 : ℝ) / 5) = fun _ => 1 := by
    funext a
    fin_cases a <;> norm_num [List.getD]
  change HasFDomColOn (maskGraph 8 m) Finset.univ
    (fun v => (([5,5,5,5,5,5,5,5] : List Nat).getD v.val 0 : ℝ) / 5) (2/5) at h
  rw [hD] at h
  exact h

private theorem twinCertificate (m i b : Nat) (L : List (Nat × Nat))
    (hm : ∀ a c : Fin 8, (maskGraph 8 b).Adj a c ↔ (addTwinGraph (maskGraph 7 m) (Fin.ofNat 7 i)).Adj a c)
    (hc : certCol 8 b 2 5 [5,5,5,5,5,5,5,5] 5 5 L = true) :
    HasFDomColOn (addTwinGraph (maskGraph 7 m) (Fin.ofNat 7 i)) Finset.univ (fun _ => 1) (2/5) := by
  rw [← exactTwinMask m i b hm]
  exact fullEightCert b L hc

private theorem addTwin1312877 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1312877) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1312877 0 190853293 [(44, 1), (51, 1), (69, 1), (146, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 1 37888237 [(19, 1), (44, 1), (84, 1), (170, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 2 39858349 [(19, 1), (44, 1), (73, 1), (162, 1), (212, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 3 37888237 [(19, 1), (44, 1), (84, 1), (170, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 4 104866029 [(19, 1), (42, 1), (100, 1), (137, 1), (212, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 5 188752045 [(19, 1), (73, 1), (100, 1), (148, 1), (170, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1312877 6 104866029 [(19, 1), (42, 1), (100, 1), (137, 1), (212, 1)] (by decide +kernel) (by decide +kernel)

private theorem addTwin1345633 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1345633) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1345633 0 172241057 [(19, 1), (38, 1), (100, 1), (153, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 1 38150369 [(25, 1), (38, 1), (73, 1), (164, 1), (210, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 2 40120481 [(19, 1), (38, 1), (41, 1), (200, 1), (212, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 3 54927521 [(19, 1), (25, 1), (100, 1), (170, 1), (196, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 4 107225249 [(38, 1), (50, 1), (73, 1), (137, 1), (212, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 5 189014177 [(21, 1), (50, 1), (74, 1), (169, 1), (196, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345633 6 105128161 [(21, 1), (42, 1), (100, 1), (137, 1), (210, 1)] (by decide +kernel) (by decide +kernel)

private theorem addTwin1345645 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1345645) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1345645 0 191115437 [(44, 1), (52, 1), (67, 1), (152, 1), (195, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 1 38150381 [(19, 1), (44, 2), (193, 1), (210, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 2 40120493 [(35, 1), (44, 1), (82, 1), (149, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 3 54927597 [(44, 2), (82, 1), (147, 1), (193, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 4 107225325 [(50, 1), (76, 1), (116, 1), (131, 1), (137, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 5 189014189 [(19, 1), (74, 1), (100, 1), (148, 1), (169, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1345645 6 105128173 [(38, 1), (52, 1), (73, 1), (137, 1), (210, 1)] (by decide +kernel) (by decide +kernel)

private theorem addTwin1353825 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1353825) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1353825 0 172273825 [(19, 1), (38, 1), (100, 1), (153, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 1 38183137 [(25, 1), (38, 1), (73, 1), (164, 1), (210, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 2 107262113 [(29, 1), (37, 1), (82, 1), (162, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 3 54960289 [(25, 1), (82, 1), (100, 1), (133, 1), (170, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 4 107258017 [(49, 1), (74, 1), (76, 1), (149, 1), (162, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 5 189178017 [(25, 1), (74, 1), (100, 1), (133, 1), (178, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1353825 6 105160929 [(21, 1), (42, 1), (100, 1), (137, 1), (210, 1)] (by decide +kernel) (by decide +kernel)

private theorem addTwin1362529 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1362529) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1362529 0 172307617 [(19, 1), (38, 1), (76, 1), (169, 1), (208, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 1 105325793 [(38, 1), (83, 1), (104, 1), (137, 1), (148, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 2 174404769 [(29, 1), (38, 1), (81, 1), (138, 1), (224, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 3 54994081 [(25, 1), (37, 1), (82, 1), (134, 1), (232, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 4 107291809 [(14, 1), (100, 1), (112, 1), (137, 1), (147, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 5 189084833 [(19, 1), (38, 1), (76, 1), (169, 1), (208, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1362529 6 105325793 [(38, 1), (83, 1), (104, 1), (137, 1), (148, 1)] (by decide +kernel) (by decide +kernel)

private theorem addTwin1370721 (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 1370721) i) Finset.univ (fun _ => 1) (2/5) := by
  fin_cases i
  · exact twinCertificate 1370721 0 172340385 [(11, 1), (38, 1), (104, 1), (149, 1), (208, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 1 105358561 [(38, 1), (83, 1), (104, 1), (137, 1), (148, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 2 241546401 [(22, 1), (39, 1), (112, 1), (137, 1), (200, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 3 55026849 [(14, 1), (82, 1), (112, 1), (133, 1), (169, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 4 107324577 [(14, 1), (100, 1), (112, 1), (137, 1), (147, 1)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 5 189248673 [(49, 1), (85, 1), (100, 1), (138, 2)] (by decide +kernel) (by decide +kernel)
  · exact twinCertificate 1370721 6 105358561 [(38, 1), (83, 1), (104, 1), (137, 1), (148, 1)] (by decide +kernel) (by decide +kernel)

theorem addTwin_exception_cert (m : Nat) (hm : (7,m) ∈ badMasks) (i : Fin 7) :
    HasFDomColOn (addTwinGraph (maskGraph 7 m) i) Finset.univ (fun _ => 1) (2/5) := by
  simp [badMasks] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact addTwin1345633 i
  · exact addTwin1312877 i
  · exact addTwin1353825 i
  · exact addTwin1345645 i
  · exact addTwin1362529 i
  · exact addTwin1370721 i

end OMA.FDN1

-- ===== Claim3.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem removal_card (x : V) :
    Fintype.card {u : V // u ≠ x} = Fintype.card V - 1 := by
  classical
  simpa using Fintype.card_subtype_compl (fun u : V => u = x)

private theorem removal_degree (G : SimpleGraph V) (x : V) (v : {u : V // u ≠ x}) :
    (G.induce {u | u ≠ x}).degree v = ((G.neighborFinset v).erase x).card := by
  classical
  let H := G.induce {u | u ≠ x}
  let i : {u : V // u ≠ x} ↪ V := Function.Embedding.subtype _
  have he : (H.neighborFinset v).map i = (G.neighborFinset v).erase x := by
    ext a
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hm
      exact Finset.mem_erase.mpr ⟨b.2,(G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hb)⟩
    · intro hm
      obtain ⟨hn,ha⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_map.mpr ⟨⟨a,hn⟩,(H.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha),rfl⟩
  rw [← he, Finset.card_map, H.card_neighborFinset_eq_degree]

private theorem removal_edges (G : SimpleGraph V) (x : V) (hd : 0 < G.degree x) :
    (G.induce {u | u ≠ x}).edgeFinset.card < G.edgeFinset.card := by
  classical
  change (G.induce ({x}ᶜ : Set V)).edgeFinset.card < G.edgeFinset.card
  rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
  have hp := hd.trans_le (G.degree_le_card_edgeFinset (v := x))
  omega

private theorem twin_exception (G : SimpleGraph V) {x y : V} (hxy : x ≠ y)
    (card : 8 ≤ Fintype.card V)
    (exc : InB (G.induce {u | u ≠ x}))
    (same : ∀ u, G.Adj x u ↔ G.Adj y u) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  classical
  let H := G.induce {u | u ≠ x}
  obtain ⟨⟨n,m⟩, hm, ⟨iso⟩⟩ := exc
  have heq : n = Fintype.card V - 1 := by
    have hc := Fintype.card_congr iso.toEquiv
    rw [Fintype.card_fin] at hc
    change n = Fintype.card {u : V // u ≠ x} at hc
    exact hc.trans (removal_card x)
  have h7 : n = 7 := by
    simp only [badMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;>
      have hc := congrArg Prod.fst h <;> simp at hc <;> omega
  clear heq
  subst n
  let e := iso.toEquiv
  let p := e.symm ⟨y,hxy.symm⟩
  let f : Fin 8 → V := Fin.lastCases x (fun i => (e i).val)
  have old (i : Fin 7) : f i.castSucc = (e i).val := by simp [f]
  have new : f (Fin.last 7) = x := Fin.lastCases_last
  have yp : (e p).val = y := by simp [p]
  have hinj : Function.Injective f := by
    intro a b hab
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · rw [new, old] at hab
      exact ((e _).2 hab.symm).elim
    · rw [new, old] at hab
      exact ((e _).2 hab).elim
    · rw [old, old] at hab
      exact congrArg Fin.castSucc (e.injective (Subtype.ext hab))
  have hsurj : Function.Surjective f := by
    intro v
    by_cases h : v = x
    · subst v
      exact ⟨Fin.last 7,new⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨v,h⟩
    exact ⟨i.castSucc,(old i).trans (congrArg Subtype.val hi)⟩
  let g : Fin 8 ≃ V := Equiv.ofBijective f ⟨hinj,hsurj⟩
  have iso_edges (a b : Fin 7) : (maskGraph 7 m).Adj a b ↔ G.Adj (e a).val (e b).val :=
    (iso.map_rel_iff (a := a) (b := b)).symm
  have edges : ∀ a b, (addTwinGraph (maskGraph 7 m) p).Adj a b → G.Adj (g a) (g b) := by
    intro a b hab
    change (maskGraph 7 m).Adj (Fin.lastCases p id a) (Fin.lastCases p id b) at hab
    change G.Adj (f a) (f b)
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · simp at hab
    · rename_i j
      rw [new,old]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] at hab
      apply (same _).2
      simpa [yp] using (iso_edges p j).1 hab
    · rename_i i
      rw [new,old]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] at hab
      apply SimpleGraph.Adj.symm
      apply (same _).2
      simpa [yp] using ((iso_edges i p).1 hab).symm
    · rw [old,old]
      simp only [Fin.lastCases_castSucc, id_eq] at hab
      exact (iso_edges _ _).1 hab
  have col := HasFDomColOn.map g.toEmbedding edges (addTwin_exception_cert m hm p)
    (fun _ => 1) (fun _ => le_rfl)
  have hall : (Finset.univ : Finset (Fin 8)).map g.toEmbedding = Finset.univ := by ext; simp
  simpa only [hall] using col

private theorem no_suspended_twin (Γ : SimpleGraph V) (h : MinCtx Γ)
    (connect : ∀ v, (Γ.induce {w | w ≠ v}).Connected)
    (mindeg : ∀ v, 2 ≤ Γ.degree v) {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hax : Γ.Adj a x) (hbx : Γ.Adj b x) (hay : Γ.Adj a y) (hby : Γ.Adj b y)
    (da : 3 ≤ Γ.degree a) (db : 3 ≤ Γ.degree b) (dx : Γ.degree x = 2) (dy : Γ.degree y = 2) :
    False := by
  classical
  let H := Γ.induce {u | u ≠ x}
  have nx := degree_two_neighbors Γ dx hab hax.symm hbx.symm
  have ny := degree_two_neighbors Γ dy hab hay.symm hby.symm
  have same (u) : Γ.Adj x u ↔ Γ.Adj y u := (nx u).trans (ny u).symm
  have full : HasFDomColOn Γ Finset.univ (fun _ => 1) (2/5) := by
    by_cases exc : InB H
    · exact twin_exception Γ hxy h.card exc same
    · have hcard : 2 ≤ Fintype.card {u : V // u ≠ x} := by
        rw [removal_card]
        have := h.card
        omega
      have small := h.good _ H (connect x) hcard (removal_edges Γ x (by omega)) exc
      have reduced (v : {u : V // u ≠ x}) : 2 ≤ H.degree v := by
        have he : H.degree v = ((Γ.neighborFinset v).erase x).card := removal_degree Γ x v
        rw [he]
        by_cases hd : Γ.Adj (v : V) x
        · have hx : x ∈ Γ.neighborFinset v := (Γ.mem_neighborFinset _ _).2 hd
          rw [Finset.card_erase_of_mem hx, Γ.card_neighborFinset_eq_degree]
          rcases (nx _).1 hd.symm with h | h
          · have hh : Γ.degree (v : V) = Γ.degree a := congrArg (fun w => Γ.degree w) h
            omega
          · have hh : Γ.degree (v : V) = Γ.degree b := congrArg (fun w => Γ.degree w) h
            omega
        · have hx : x ∉ Γ.neighborFinset v := fun hc => hd ((Γ.mem_neighborFinset _ _).1 hc)
          rw [Finset.erase_eq_of_notMem hx, Γ.card_neighborFinset_eq_degree]
          exact mindeg v
      have colH : HasFDomColOn H Finset.univ (fun _ => 1) (2/5) := by
        obtain ⟨w,hw⟩ := small
        refine ⟨w,hw.mono_demand (fun v _ => ?_)⟩
        have hp : 2 ≤ H.degree v := reduced v
        unfold f5
        split
        · rename_i hd
          have hd' : H.degree v = 1 := by
            convert hd using 1
            exact congrArg (@SimpleGraph.degree _ H v) (Subsingleton.elim _ _)
          omega
        · rfl
      let C : Finset V := Finset.univ.erase x
      let e : {u : V // u ≠ x} ↪ V := Function.Embedding.subtype _
      have he : (Finset.univ : Finset {u : V // u ≠ x}).map e = C := by
        ext t
        constructor
        · intro ht
          obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ht
          exact Finset.mem_erase.mpr ⟨u.2,Finset.mem_univ _⟩
        · intro ht
          exact Finset.mem_map.mpr ⟨⟨t,(Finset.mem_erase.mp ht).1⟩,Finset.mem_univ _,rfl⟩
      have col := HasFDomColOn.map e (fun _ _ h => h) colH (fun _ => 1) (fun _ => le_rfl)
      rw [he] at col
      have hxC : x ∉ C := by simp [C]
      have hyC : y ∈ C := by simp [C,hxy.symm]
      have col' := twin_copy_col hxC hyC (fun u _ hu => ((same u).2 hu.symm).symm) col
      simpa [C, Finset.insert_erase (Finset.mem_univ x)] using col'
  obtain ⟨w,hw⟩ := full
  apply h.bad
  refine ⟨w,hw.mono_demand (fun v _ => ?_)⟩
  unfold f5
  split <;> norm_num

theorem claim3_proof (Γ : SimpleGraph V) (h : MinCtx Γ)
    (connect : ∀ v, (Γ.induce {w | w ≠ v}).Connected)
    (mindeg : ∀ v, 2 ≤ Γ.degree v)
    (claim2 : ∀ a b, Γ.Adj a b → 3 ≤ Γ.degree a → Γ.degree b = 2) :
    ∀ a b x y, a ≠ b → Γ.Adj a x → Γ.Adj b x → Γ.Adj a y → Γ.Adj b y → x = y := by
  classical
  intro a b x y hab hax hbx hay hby
  by_contra hxy
  rcases c4_suspended_twins Γ h.card connect mindeg claim2 hab hxy hax hbx hay hby with
    ⟨da,db,dx,dy⟩ | ⟨dx,dy,da,db⟩
  · exact no_suspended_twin Γ h connect mindeg hab hxy hax hbx hay hby da db dx dy
  · exact no_suspended_twin Γ h connect mindeg hxy hab hax.symm hay.symm hbx.symm hby.symm dx dy da db

end OMA.FDN1

-- ===== SuspendedDefs.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Internal path positions have precisely their two path neighbors. -/
structure Suspended (G : SimpleGraph V) (p : Nat → V) (l : Nat) : Prop where
  injective : ∀ i j, i ≤ l → j ≤ l → p i = p j → i = j
  adjacent : ∀ i, i < l → G.Adj (p i) (p (i+1))
  inside : ∀ i, 0 < i → i < l → ∀ v, G.Adj (p i) v ↔ v = p (i-1) ∨ v = p (i+1)
  highFirst : 3 ≤ G.degree (p 0)
  highLast : 3 ≤ G.degree (p l)

end OMA.FDN1

-- ===== SuspendedPath.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

namespace PathExtraction

private def Candidate (G : SimpleGraph V) (L : List V) : Prop :=
  L.Nodup ∧ L.IsChain G.Adj ∧ (∀ v ∈ L, G.degree v = 2) ∧ 3 ≤ L.length

private theorem candidate_max (G : SimpleGraph V) {L₀ : List V} (initial : Candidate G L₀) :
    ∃ L, Candidate G L ∧ ∀ K, Candidate G K → K.length ≤ L.length := by
  classical
  let P := fun n => ∃ L : List V, L.length = n ∧ Candidate G L
  have bound (L) (hl : Candidate G L) : L.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl.1]
    exact Finset.card_le_univ _
  obtain ⟨L,hL,cL⟩ := Nat.findGreatest_spec (P := P) (bound L₀ initial) ⟨L₀,rfl,initial⟩
  exact ⟨L,cL,fun K hk => hL ▸ Nat.le_findGreatest (P := P) (bound K hk) ⟨K,rfl,hk⟩⟩

private theorem indexed_adj {G : SimpleGraph V} {L : List V} (c : L.IsChain G.Adj) (d : V)
    {i : Nat} (hi : i+1 < L.length) : G.Adj (L.getD i d) (L.getD (i+1) d) := by
  rw [List.getD_eq_getElem L d (by omega), List.getD_eq_getElem L d hi]
  exact List.isChain_iff_getElem.mp c i hi

private theorem indexed_inj {L : List V} (nd : L.Nodup) (d : V)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (h : L.getD i d = L.getD j d) : i = j := by
  rw [List.getD_eq_getElem L d hi, List.getD_eq_getElem L d hj] at h
  exact List.Nodup.getElem_inj_iff nd |>.1 h

private theorem indexed_mem {L : List V} {d : V} {i : Nat} (hi : i < L.length) :
    L.getD i d ∈ L := by rw [List.getD_eq_getElem L d hi]; exact List.getElem_mem _

private theorem internal_neigh {G : SimpleGraph V} {L : List V} (c : Candidate G L)
    (d : V) {i : Nat} (h₀ : 0 < i) (hi : i+1 < L.length) :
    ∀ v, G.Adj (L.getD i d) v ↔ v = L.getD (i-1) d ∨ v = L.getD (i+1) d := by
  have right := indexed_adj c.2.1 d hi
  have left := indexed_adj c.2.1 d (i := i-1) (by omega)
  rw [show i-1+1=i by omega] at left
  refine degree_two_neighbors G (c.2.2.1 _ (indexed_mem (by omega))) ?_ left.symm right
  intro he
  have := indexed_inj c.1 d (by omega) hi he
  omega

private theorem next_neigh {G : SimpleGraph V} {a b : V} (h : G.Adj a b) (hd : G.degree a = 2) :
    ∃ c, G.Adj a c ∧ c ≠ b := by
  classical
  by_contra hn
  push Not at hn
  have hs : G.neighborFinset a ⊆ {b} := by
    intro t ht
    exact Finset.mem_singleton.mpr (hn t ((G.mem_neighborFinset a t).mp ht))
  have hc := Finset.card_le_card hs
  rw [G.card_neighborFinset_eq_degree, hd, Finset.card_singleton] at hc
  omega

private theorem connected_closed {G : SimpleGraph V} (hc : G.Connected) {S : Set V}
    (seed : S.Nonempty) (closed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) :
    ∀ v, v ∈ S := by
  obtain ⟨a,ha⟩ := seed
  intro v
  obtain ⟨w⟩ := hc a v
  have step : ∀ {x y}, (q : G.Walk x y) → x ∈ S → y ∈ S := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (closed _ hx _ h)
  exact step w ha

/-- A longest path inside the degree-two vertices has an outside branch neighbor
at its first vertex. An internal return would close a degree-two component. -/
private theorem head_exit (G : SimpleGraph V) (hc : G.Connected) (mindeg : ∀ v, 2 ≤ G.degree v)
    (notCycle : ¬ ∀ v, G.degree v = 2) {L : List V} (c : Candidate G L)
    (maximal : ∀ K, Candidate G K → K.length ≤ L.length) (d : V) :
    ∃ a, a ∉ L ∧ 3 ≤ G.degree a ∧ G.Adj a (L.getD 0 d) := by
  have hl := c.2.2.2
  obtain ⟨a,ha,hasecond⟩ := next_neigh (indexed_adj c.2.1 d (i := 0) (by omega))
    (c.2.2.1 _ (indexed_mem (by omega)))
  have hout : a ∉ L := by
    intro hm
    obtain ⟨j,hj,hej⟩ := List.mem_iff_getElem.mp hm
    have he : L.getD j d = a := by rw [List.getD_eq_getElem L d hj]; exact hej
    have hj0 : j ≠ 0 := by
      intro h
      subst j
      exact ha.ne he
    have hj1 : j ≠ 1 := by
      intro h
      subst j
      exact hasecond he.symm
    by_cases hjlt : j+1 < L.length
    · have h := (internal_neigh c d (by omega) hjlt _).mp (he ▸ ha.symm)
      rcases h with h | h
      · have := indexed_inj c.1 d (i := 0) (j := j-1) (by omega) (by omega) h
        omega
      · have := indexed_inj c.1 d (i := 0) (j := j+1) (by omega) hjlt h
        omega
    · apply notCycle
      have hall : ∀ v, v ∈ L := by
        refine connected_closed hc ⟨L.getD 0 d,indexed_mem (by omega)⟩ ?_
        intro u hu v huv
        obtain ⟨i,hi,hei⟩ := List.mem_iff_getElem.mp hu
        have hh : L.getD i d = u := by rw [List.getD_eq_getElem L d hi]; exact hei
        rw [← hh] at huv
        by_cases hz : i = 0
        · subst i
          rcases (degree_two_neighbors G (c.2.2.1 _ (indexed_mem (by omega))) hasecond
              ha (indexed_adj c.2.1 d (i := 0) (by omega)) v).mp huv with rfl | rfl
          · exact hm
          · exact indexed_mem (by omega)
        · by_cases hi' : i+1 < L.length
          · rcases (internal_neigh c d (by omega) hi' v).1 huv with rfl | rfl
            · exact indexed_mem (by omega)
            · exact indexed_mem hi'
          · have eij : j = i := by omega
            subst j
            rw [he] at huv
            have hprev := indexed_adj c.2.1 d (i := i-1) (by omega)
            rw [show i-1+1=i by omega, he] at hprev
            have hne : L.getD 0 d ≠ L.getD (i-1) d := fun hh =>
              by have := indexed_inj c.1 d (i := 0) (j := i-1) (by omega) (by omega) hh; omega
            rcases (degree_two_neighbors G (c.2.2.1 a hm) hne ha.symm hprev.symm v).mp huv with rfl | rfl
            · exact indexed_mem (by omega)
            · exact indexed_mem (by omega)
      exact fun v => c.2.2.1 v (hall v)
  have hd : 3 ≤ G.degree a := by
    by_contra h
    have hdeg : G.degree a = 2 := by have := mindeg a; omega
    have ch : (a :: L).IsChain G.Adj := by
      rw [List.isChain_cons]
      refine ⟨?_,c.2.1⟩
      intro v hv
      have hg : v = L.getD 0 d := by
        cases L with
        | nil => simp at hv
        | cons w T =>
          have hv' : w = v := by simpa using hv
          exact hv'.symm
      rw [hg]
      exact ha.symm
    have cm : Candidate G (a :: L) := by
      refine ⟨List.nodup_cons.mpr ⟨hout,c.1⟩, ch, ?_, by simp; omega⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hm
      · exact hdeg
      · exact c.2.2.1 _ hm
    have := maximal (a :: L) cm
    simp at this
  exact ⟨a,hout,hd,ha.symm⟩

private theorem tail_exit (G : SimpleGraph V) (hc : G.Connected) (mindeg : ∀ v, 2 ≤ G.degree v)
    (notCycle : ¬ ∀ v, G.degree v = 2) {L : List V} (c : Candidate G L)
    (maximal : ∀ K, Candidate G K → K.length ≤ L.length) (d : V) :
    ∃ b, b ∉ L ∧ 3 ≤ G.degree b ∧ G.Adj b (L.getD (L.length-1) d) := by
  have rev (K : List V) (h : Candidate G K) : Candidate G K.reverse := by
    refine ⟨List.nodup_reverse.mpr h.1, List.isChain_reverse.mpr (h.2.1.imp fun _ _ h => h.symm),
      fun v hv => h.2.2.1 v (List.mem_reverse.mp hv), by simpa using h.2.2.2⟩
  have max' (K : List V) (h : Candidate G K) : K.length ≤ L.reverse.length := by
    simpa using maximal K.reverse (rev K h)
  obtain ⟨b, hbo, hbd, hb⟩ := head_exit G hc mindeg notCycle (rev L c) max' d
  have hlen := c.2.2.2
  rw [List.getD_eq_getElem L.reverse d (by simp; omega), List.getElem_reverse] at hb
  simp only [Nat.sub_zero] at hb
  refine ⟨b,by simpa using hbo,hbd,?_⟩
  rw [List.getD_eq_getElem L d (by omega)]
  exact hb

private theorem build_path (G : SimpleGraph V)
    (connect : ∀ v, (G.induce {w | w ≠ v}).Connected) {L : List V} (c : Candidate G L)
    (a b d : V) (hao : a ∉ L) (hbo : b ∉ L)
    (hda : 3 ≤ G.degree a) (hdb : 3 ≤ G.degree b)
    (ha : G.Adj a (L.getD 0 d)) (hb : G.Adj b (L.getD (L.length - 1) d)) :
    ∃ l p, 4 ≤ l ∧ Suspended G p l := by
  let K := a :: (L ++ [b])
  let l := L.length + 1
  let p := fun i => K.getD i d
  have hlen := c.2.2.2
  have kl : K.length = l+1 := by simp [K,l,Nat.add_assoc]
  have first : p 0 = a := rfl
  have last : p l = b := by
    rw [show l = L.length + 1 from rfl]
    change (L ++ [b]).getD L.length d = b
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
    simp
  have inner (i : Nat) (hi : i < L.length) : p (i+1) = L.getD i d := by
    change (L ++ [b]).getD i d = L.getD i d
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
      List.getD_eq_getElem _ _ hi]
  have lenend : p (l-1) = L.getD (L.length-1) d := by
    rw [show l-1=(L.length-1)+1 by dsimp [l]; omega, inner _ (by omega)]
  have pathAdj (i) (hi : i < l) : G.Adj (p i) (p (i+1)) := by
    have hl : l = L.length+1 := rfl
    by_cases hi0 : i=0
    · subst i
      rw [first, inner 0 (by omega)]
      exact ha
    · by_cases hlast : i+1=l
      · rw [hlast, last, show i=l-1 by omega, lenend]
        exact hb.symm
      · rw [show p i = L.getD (i-1) d by
          have h := inner (i-1) (by omega)
          rwa [show i-1+1=i by omega] at h, inner i (by omega)]
        have h := indexed_adj c.2.1 d (i:=i-1) (by omega)
        rwa [show i-1+1=i by omega] at h
  have intMem (i) (hi₀ : 0 < i) (hil : i < l) : p i ∈ L := by
    have hl : l = L.length+1 := rfl
    have h := inner (i-1) (by omega)
    rw [show i-1+1=i by omega] at h
    rw [h]
    exact indexed_mem (by omega)
  have interior (i) (hi₀ : 0 < i) (hil : i < l) :
      ∀ v, G.Adj (p i) v ↔ v = p (i-1) ∨ v = p (i+1) := by
    have hl : l = L.length+1 := rfl
    have hv₀ := pathAdj (i-1) (by omega)
    rw [show i-1+1=i by omega] at hv₀
    refine degree_two_neighbors G (c.2.2.1 _ (intMem i hi₀ hil)) ?_ hv₀.symm (pathAdj i hil)
    intro eq
    by_cases hi₁ : i=1
    · have hh : p (i+1) ∈ L := intMem (i+1) (by omega) (by omega)
      rw [hi₁, show 1-1=0 from rfl, first] at eq
      rw [hi₁] at hh
      exact hao (eq.symm ▸ hh)
    · by_cases hilast : i+1=l
      · have hh : p (i-1) ∈ L := intMem (i-1) (by omega) (by omega)
        rw [hilast,last] at eq
        exact hbo (eq ▸ hh)
      · have h₁ := inner (i-2) (by omega)
        rw [show i-2+1=i-1 by omega] at h₁
        rw [h₁, inner i (by omega)] at eq
        have := indexed_inj c.1 d (by omega) (by omega) eq
        omega
  have ab : a ≠ b := by
    intro eq
    have hl : l = L.length+1 := rfl
    let T : Set {u : V // u ≠ a} := {u | (u : V) ∈ L}
    have hv : L.getD 0 d ∈ L := indexed_mem (by omega)
    have hall := connected_closed (connect a) (S := T)
      ⟨⟨L.getD 0 d, fun e => hao (e ▸ hv)⟩,hv⟩ ?_
    · have sub : G.neighborFinset a ⊆ {p 1,p (l-1)} := by
        intro v hv
        have hAdj := (G.mem_neighborFinset a v).mp hv
        have hm : v ∈ L := hall ⟨v,hAdj.ne.symm⟩
        obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
        have hP : p (j+1)=v := by
          rw [inner _ hj, List.getD_eq_getElem _ _ hj]
          exact he
        by_cases hj0 : j = 0
        · subst j
          exact Finset.mem_insert.mpr (Or.inl hP.symm)
        · by_cases hjlast : j+2 = l
          · have : p (l-1) = v := by rwa [show l-1=j+1 by omega]
            simp [this]
          · have hv' : G.Adj (p (j+1)) a := hP ▸ hAdj.symm
            rcases (interior (j+1) (by omega) (by omega) a).mp hv' with hh | hh
            · exact (hao (hh.symm ▸ intMem j (by omega) (by omega))).elim
            · exact (hao (hh.symm ▸ intMem (j+2) (by omega) (by omega))).elim
      have hd := Finset.card_le_card sub
      rw [G.card_neighborFinset_eq_degree] at hd
      have := hd.trans Finset.card_le_two
      omega
    · intro u hu v hAdj
      obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hu
      have hP : p (j+1)=(u : V) := by
        rw [inner _ hj, List.getD_eq_getElem _ _ hj]
        exact he
      have hA : G.Adj (p (j+1)) v := hP ▸ hAdj
      rcases (interior (j+1) (by omega) (by omega) v).mp hA with hh | hh
      · by_cases hj0 : j=0
        · simp only [hj0, Nat.zero_add, Nat.sub_self, first] at hh
          exact (v.2 hh).elim
        · change (v : V) ∈ L
          exact hh.symm ▸ intMem j (by omega) (by omega)
      · by_cases hjl : j+2=l
        · rw [show j+1+1=j+2 by omega, hjl,last,← eq] at hh
          exact (v.2 hh).elim
        · change (v : V) ∈ L
          exact hh.symm ▸ intMem (j+2) (by omega) (by omega)
  have nd : K.Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [hao,ab], ?_⟩
    refine List.nodup_append.mpr ⟨c.1,by simp, ?_⟩
    intro u hu v hv he
    have hb : v = b := by simpa using hv
    exact hbo ((he.trans hb) ▸ hu)
  refine ⟨l,p,(by dsimp [l]; omega),⟨?_,pathAdj,interior,?_,?_⟩⟩
  · intro i j hi hj eq
    exact indexed_inj nd d (by omega) (by omega) eq
  · rwa [first]
  · rwa [last]

theorem exists_suspended_of_triple (G : SimpleGraph V) (hc : G.Connected)
    (connect : ∀ v, (G.induce {w | w ≠ v}).Connected) (mindeg : ∀ v, 2 ≤ G.degree v)
    (notCycle : ¬ ∀ v, G.degree v = 2) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : x ≠ z)
    (dx : G.degree x = 2) (dy : G.degree y = 2) (dz : G.degree z = 2) :
    ∃ (l : Nat) (p : Nat → V), 4 ≤ l ∧ Suspended G p l := by
  have initial : Candidate G [x,y,z] := by
    refine ⟨by simp [hxy.ne,hyz.ne,hxz],by simp [hxy,hyz], ?_, by simp⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact dx
    · exact dy
    · exact dz
  obtain ⟨L,c,maximal⟩ := candidate_max G initial
  obtain ⟨a,hao,hda,ha⟩ := head_exit G hc mindeg notCycle c maximal x
  obtain ⟨b,hbo,hdb,hb⟩ := tail_exit G hc mindeg notCycle c maximal x
  exact build_path G connect c a b x hao hbo hda hdb ha hb

end PathExtraction
end OMA.FDN1

-- ===== PaperMasks.lean =====
namespace OMA.FDN1.Small

def paperExceptions (n : Nat) : List Nat :=
  if n = 7 then [1312877,1345633,1345645,1353825,1362529,1370721]
  else if n = 4 then [45] else if n = 5 then [413] else []

theorem mask_order {n m : Nat} (hm : m ∈ paperExceptions n) : n = 4 ∨ n = 5 ∨ n = 7 := by
  by_cases h7 : n = 7
  · exact Or.inr (Or.inr h7)
  by_cases h4 : n = 4
  · exact Or.inl h4
  by_cases h5 : n = 5
  · exact Or.inr (Or.inl h5)
  simp [paperExceptions, h7, h4, h5] at hm

theorem mask_mem_pair (n m : Nat) :
    m ∈ Small.paperExceptions n ↔ (n,m) ∈ badMasks := by
  by_cases h4 : n = 4
  · subst n
    simp [paperExceptions, badMasks]
  by_cases h5 : n = 5
  · subst n
    simp [paperExceptions, badMasks]
  by_cases h7 : n = 7
  · subst n
    simp [paperExceptions, badMasks, or_assoc, or_left_comm, or_comm]
  simp [paperExceptions, badMasks, h4, h5, h7]

end OMA.FDN1.Small

-- ===== SmallFacts.lean =====
namespace OMA.FDN1.Small

open SimpleGraph

def Embeds (k src n dst : Nat) : Prop :=
  ∃ e : Fin k ↪ Fin n, ∀ a b, (maskGraph k src).Adj a b → (maskGraph n dst).Adj (e a) (e b)

private theorem embed_C4_C4 :
    Embeds 4 45 4 45 := by
  refine ⟨⟨(![0, 1, 2, 3] : Fin 4 → Fin 4), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_K23 :
    Embeds 4 45 5 413 := by
  refine ⟨⟨(![0, 1, 2, 3] : Fin 4 → Fin 5), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_vertexgluedC4 :
    Embeds 4 45 7 1312877 := by
  refine ⟨⟨(![0, 1, 2, 3] : Fin 4 → Fin 7), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_C7C4 :
    Embeds 4 45 7 1353825 := by
  refine ⟨⟨(![2, 3, 4, 5] : Fin 4 → Fin 7), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_C4C4edge :
    Embeds 4 45 7 1345645 := by
  refine ⟨⟨(![0, 1, 2, 3] : Fin 4 → Fin 7), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_C7X :
    Embeds 4 45 7 1362529 := by
  refine ⟨⟨(![0, 1, 2, 6] : Fin 4 → Fin 7), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

private theorem embed_C4_C7XC4 :
    Embeds 4 45 7 1370721 := by
  refine ⟨⟨(![0, 1, 2, 6] : Fin 4 → Fin 7), ?_⟩, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel

theorem exception_has_c4 {n m : Nat} (hm : m ∈ paperExceptions n)
    (notC7 : ¬(n = 7 ∧ m = 1345633)) : Embeds 4 45 n m := by
  rcases mask_order hm with rfl | rfl | rfl
  ·
    simp [paperExceptions] at hm
    subst m
    exact embed_C4_C4
  ·
    simp [paperExceptions] at hm
    subst m
    exact embed_C4_K23
  ·
    simp [paperExceptions] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact embed_C4_vertexgluedC4
    · exact (notC7 ⟨rfl,rfl⟩).elim
    · exact embed_C4_C4C4edge
    · exact embed_C4_C7C4
    · exact embed_C4_C7X
    · exact embed_C4_C7XC4

end OMA.FDN1.Small

-- ===== FiniteSamples.lean =====
namespace OMA.FDN1.FiniteSamples
noncomputable section
open Classical
open scoped BigOperators

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def event (P : α → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card α

lemma event_nonneg (P : α → Prop) : 0 ≤ event P := by unfold event; positivity

lemma event_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : event P ≤ event Q := by
  unfold event
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x (Finset.mem_filter.mp hx).2⟩)

@[simp] lemma event_true [Nonempty α] : event (fun _ : α => True) = 1 := by
  simp [event, Fintype.card_ne_zero]

@[simp] lemma event_false : event (fun _ : α => False) = 0 := by simp [event]

lemma event_congr {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : event P = event Q :=
  le_antisymm (event_mono fun x => (h x).mp) (event_mono fun x => (h x).mpr)

/-- Push forward uniform weights on a finite sample space. -/
def sampleWeights {V : Type} [DecidableEq V] (choose : α → Finset V) (S : Finset V) : ℝ :=
  event (fun a => choose a = S)

lemma event_sampleWeights {V : Type} [Fintype V] [DecidableEq V]
    (choose : α → Finset V) (P : Finset V → Prop) [DecidablePred P] :
    (∑ S, if P S then sampleWeights choose S else 0) = event (fun a => P (choose a)) := by
  have hcard (Q : α → Prop) :
      ((Finset.univ.filter Q).card : ℝ) = ∑ a, if Q a then (1 : ℝ) else 0 := by
    simp [← Finset.sum_filter]
  unfold sampleWeights event
  simp_rw [hcard]
  calc
    (∑ S : Finset V, if P S then (∑ a,
          @ite ℝ (choose a = S) (Classical.propDecidable _) 1 0) / Fintype.card α else 0)
        = (∑ S : Finset V, ∑ a, if choose a = S then (if P S then 1 else 0) else 0) / Fintype.card α := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro S _
          by_cases h : P S
          · simp only [if_pos h]
            congr 1
            apply Finset.sum_congr rfl
            intro a _
            by_cases he : choose a = S <;> simp [he]
          · simp [h]
    _ = _ := by
          congr 1
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : P (choose a) <;> simp [h]

end
end OMA.FDN1.FiniteSamples

-- ===== C7Ear.lean =====
namespace OMA.FDN1
open Classical

namespace C7Ear

-- Records are indexed by directed distance (1 through 6), then by (ℓ - 2) % 3.
-- Each record contains the seven cycle palettes, then the three periodic interior palettes.
private def data : List (List ℕ × List ℕ) := [
  ([24, 5, 3, 24, 12, 3, 20], [3, 5, 24]),
  ([24, 24, 3, 5, 24, 3, 5], [3, 5, 24]),
  ([24, 6, 3, 24, 12, 3, 20], [3, 5, 24]),
  ([24, 5, 6, 24, 9, 6, 17], [3, 5, 24]),
  ([17, 12, 18, 5, 9, 18, 12], [3, 12, 17]),
  ([24, 3, 6, 3, 24, 5, 6], [3, 5, 24]),
  ([24, 3, 12, 20, 9, 3, 20], [3, 5, 24]),
  ([24, 3, 6, 24, 12, 3, 20], [3, 5, 24]),
  ([24, 6, 9, 18, 12, 3, 20], [3, 5, 24]),
  ([24, 5, 3, 24, 12, 3, 20], [3, 5, 24]),
  ([24, 9, 6, 17, 24, 3, 5], [3, 5, 24]),
  ([24, 6, 5, 24, 10, 5, 18], [3, 5, 24]),
  ([24, 5, 6, 24, 9, 6, 17], [3, 5, 24]),
  ([17, 5, 10, 20, 9, 18, 12], [3, 12, 17]),
  ([24, 3, 5, 24, 3, 6, 5], [3, 5, 24]),
  ([24, 3, 5, 24, 3, 12, 20], [3, 5, 24]),
  ([24, 5, 3, 24, 5, 3, 24], [3, 5, 24]),
  ([24, 6, 5, 24, 10, 5, 18], [3, 5, 24])]

private def record (a b : Fin 7) (k : Fin 3) : List ℕ × List ℕ :=
  data.getD (3 * (((b.val + 7 - a.val) % 7) - 1) + k.val) ([],[])

private def bits (m : ℕ) : Finset (Fin 5) :=
  Finset.univ.filter fun k => m.testBit k.val

private def cyc (a b : Fin 7) (k : Fin 3) (i : Fin 7) : Finset (Fin 5) :=
  bits ((record a b k).1.getD ((i.val + 7 - a.val) % 7) 0)

private def ear (a b : Fin 7) (k : Fin 3) (i : Fin 3) : Finset (Fin 5) :=
  bits ((record a b k).2.getD i.val 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem valid : ∀ (a b : Fin 7) (k : Fin 3), a ≠ b →
    (∀ i, (cyc a b k i).card = 2) ∧ (∀ i, (ear a b k i).card = 2) ∧
    (∀ i j, j ∈ cyc a b k (i-1) ∨ j ∈ cyc a b k i ∨ j ∈ cyc a b k (i+1) ∨
      (i = a ∧ j ∈ ear a b k 0) ∨ (i = b ∧ j ∈ ear a b k k)) ∧
    (∀ i j, j ∈ ear a b k (i-1) ∨ j ∈ ear a b k i ∨ j ∈ ear a b k (i+1)) ∧
    (∀ j, j ∈ cyc a b k a ∨ j ∈ ear a b k 0 ∨ j ∈ ear a b k 1) ∧
    (∀ j, j ∈ ear a b k (k-1) ∨ j ∈ ear a b k k ∨ j ∈ cyc a b k b) := by
  decide +kernel

private def phase (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private lemma phase_next (n : ℕ) : phase (n+1) = phase n + 1 := by
  apply Fin.ext
  simp [phase, Fin.val_add, Nat.mod_add_mod]

variable {V : Type} [Fintype V] [DecidableEq V]

open FiniteSamples in
private theorem of_palette (G : SimpleGraph V) (pal : V → Finset (Fin 5))
    (hcard : ∀ v, (pal v).card = 2)
    (hcover : ∀ v (j : Fin 5), j ∈ pal v ∨ ∃ u, j ∈ pal u ∧ G.Adj u v) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  classical
  let sets (j : Fin 5) : Finset V := Finset.univ.filter fun v => j ∈ pal v
  let w := sampleWeights sets
  have hmem (j : Fin 5) (v : V) : v ∈ sets j ↔ j ∈ pal v := by simp [sets]
  refine ⟨w, fun _ => event_nonneg _, fun S _ => Finset.subset_univ S, ?_, ?_, ?_⟩
  · simpa using event_sampleWeights sets (fun _ => True)
  · intro v _
    unfold load
    rw [show (∑ S, if v ∈ S then w S else 0) = event (fun j => v ∈ sets j) from
      event_sampleWeights sets (fun S => v ∈ S), event_congr (fun j => hmem j v)]
    have h : (@Finset.filter (Fin 5) (fun j => j ∈ pal v) (Classical.decPred _) Finset.univ) =
        pal v := by ext j; simp
    unfold event
    rw [h, hcard]
    norm_num
  · intro v _
    unfold domProb
    rw [show (∑ S, if Dominates G S v then w S else 0) =
      event (fun j => Dominates G (sets j) v) from
        event_sampleWeights sets (fun S => Dominates G S v)]
    have hd (j : Fin 5) : Dominates G (sets j) v := by
      rcases hcover v j with hv | ⟨u,hu,hadj⟩
      · exact Or.inl ((hmem j v).mpr hv)
      · exact Or.inr ⟨u,(hmem j u).mpr hu,hadj⟩
    rw [event_congr (Q := fun _ => True) (fun j => iff_true_intro (hd j)), event_true]

end C7Ear

/-- A spanning 7-cycle and an ear of length at least four admit a dominating 5:2 colouring. -/
theorem c7_ear_colouring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (c : Fin 7 ↪ V) (p : Fin (ℓ+1) ↪ V) {a b : Fin 7} (hab : a ≠ b)
    (h0 : p 0 = c a) (hl : p (Fin.last ℓ) = c b)
    (hdisj : ∀ (i : Fin (ℓ+1)), i ≠ 0 → i ≠ Fin.last ℓ → ∀ j : Fin 7, p i ≠ c j)
    (hspan : ∀ v, (∃ i, c i = v) ∨ (∃ i, p i = v))
    (hc : ∀ i : Fin 7, G.Adj (c i) (c (i+1)))
    (hp : ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ)) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  classical
  let k := C7Ear.phase (ℓ-2)
  let C := C7Ear.cyc a b k
  let T := C7Ear.ear a b k
  obtain ⟨hC,hT,hcyc,htri,hfirst,hlast⟩ := C7Ear.valid a b k hab
  let P (j : ℕ) (hj : j ≤ ℓ) := p ⟨j, by omega⟩
  have P0 : P 0 (by omega) = c a := h0
  have PL : P ℓ (by omega) = c b := hl
  have step (j : ℕ) (hj : j < ℓ) : G.Adj (P j hj.le) (P (j+1) (by omega)) :=
    hp ⟨j,hj⟩
  let pal (v : V) : Finset (Fin 5) :=
    if h : ∃ i, c i = v then C h.choose
    else if h : ∃ i, p i = v then T (C7Ear.phase (h.choose.val-1)) else ∅
  have palC (i : Fin 7) : pal (c i) = C i := by
    have h : ∃ j, c j = c i := ⟨i,rfl⟩
    simp only [pal, dif_pos h, c.injective h.choose_spec]
  have palP (n : ℕ) (hn : 0 < n) (hN : n < ℓ) :
      pal (P n hN.le) = T (C7Ear.phase (n-1)) := by
    have hno : ¬∃ j, c j = P n hN.le := by
      rintro ⟨j,hj⟩
      have hni : (⟨n, by omega⟩ : Fin (ℓ+1)) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hne : (⟨n, by omega⟩ : Fin (ℓ+1)) ≠ Fin.last ℓ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      exact hdisj _ hni hne j hj.symm
    have hy : ∃ j, p j = P n hN.le := ⟨⟨n,by omega⟩,rfl⟩
    have hi : hy.choose = ⟨n,by omega⟩ := p.injective hy.choose_spec
    simp only [pal, dif_neg hno, dif_pos hy, hi]
  have ph0 : C7Ear.phase ((1 : ℕ)-1) = 0 := rfl
  have ph1 : C7Ear.phase ((2 : ℕ)-1) = 1 := rfl
  have phLast : C7Ear.phase (ℓ-1-1) = k := by
    rw [show ℓ-1-1 = ℓ-2 by omega]
  have phPrev : C7Ear.phase (ℓ-2-1) = k-1 := by
    have he := C7Ear.phase_next (ℓ-2-1)
    rw [show ℓ-2-1+1 = ℓ-2 by omega] at he
    change k = _ at he
    rw [he, add_sub_cancel_right]
  have splitV (v : V) : (∃ i, c i = v) ∨ ∃ n : ℕ, ∃ hn : n < ℓ, 0 < n ∧ P n hn.le = v := by
    rcases hspan v with hc' | ⟨i,hi⟩
    · exact Or.inl hc'
    · have hle : i.val ≤ ℓ := by have := i.isLt; omega
      have hi' : P i.val hle = v := hi
      by_cases hz : i.val = 0
      · exact Or.inl ⟨a, P0.symm.trans (by simpa only [hz] using hi')⟩
      · by_cases hlast : i.val = ℓ
        · exact Or.inl ⟨b, PL.symm.trans (by simpa only [hlast] using hi')⟩
        · exact Or.inr ⟨i.val, by omega, by omega, hi'⟩
  apply C7Ear.of_palette G pal
  · intro v
    rcases splitV v with ⟨i,rfl⟩ | ⟨n,hn,hp',rfl⟩
    · rw [palC]
      exact hC i
    · rw [palP n hp' hn]
      exact hT _
  · intro v j
    rcases splitV v with ⟨i,rfl⟩ | ⟨n,hn,hpos,rfl⟩
    · rcases hcyc i j with h | h | h | ⟨rfl,h⟩ | ⟨rfl,h⟩
      · refine Or.inr ⟨c (i-1), by simpa only [palC] using h, ?_⟩
        simpa only [sub_add_cancel] using hc (i-1)
      · exact Or.inl (by simpa only [palC] using h)
      · exact Or.inr ⟨c (i+1), by simpa only [palC] using h, (hc i).symm⟩
      · refine Or.inr ⟨P 1 (by omega), ?_, ?_⟩
        · simpa only [palP 1 (by omega) (by omega), ph0] using h
        · simpa only [P0] using (step 0 (by omega)).symm
      · refine Or.inr ⟨P (ℓ-1) (by omega), ?_, ?_⟩
        · simpa only [palP (ℓ-1) (by omega) (by omega), phLast] using h
        · simpa only [show ℓ-1+1 = ℓ by omega, PL] using step (ℓ-1) (by omega)
    · by_cases start : n = 1
      · subst n
        rcases hfirst j with h | h | h
        · exact Or.inr ⟨c a, by simpa only [palC] using h, by simpa only [P0] using step 0 (by omega)⟩
        · exact Or.inl (by simpa only [palP 1 (by omega) hn, ph0] using h)
        · exact Or.inr ⟨P 2 (by omega), by simpa only [palP 2 (by omega) (by omega), ph1] using h,
            (step 1 (by omega)).symm⟩
      · by_cases finish : n = ℓ-1
        · subst n
          rcases hlast j with h | h | h
          · refine Or.inr ⟨P (ℓ-2) (by omega), ?_, ?_⟩
            · simpa only [palP (ℓ-2) (by omega) (by omega), phPrev] using h
            · simpa only [show ℓ-2+1 = ℓ-1 by omega] using step (ℓ-2) (by omega)
          · exact Or.inl (by simpa only [palP (ℓ-1) (by omega) hn, phLast] using h)
          · refine Or.inr ⟨c b, by simpa only [palC] using h, ?_⟩
            simpa only [show ℓ-1+1 = ℓ by omega, PL] using (step (ℓ-1) (by omega)).symm
        · have ph0 : C7Ear.phase (n-1-1) = C7Ear.phase (n-1)-1 := by
            have he := C7Ear.phase_next (n-1-1)
            rw [show n-1-1+1 = n-1 by omega] at he
            rw [he, add_sub_cancel_right]
          have ph2 : C7Ear.phase (n+1-1) = C7Ear.phase (n-1)+1 := by
            rw [← C7Ear.phase_next, show n-1+1 = n+1-1 by omega]
          rcases htri (C7Ear.phase (n-1)) j with h | h | h
          · refine Or.inr ⟨P (n-1) (by omega), ?_, ?_⟩
            · simpa only [palP (n-1) (by omega) (by omega), ph0] using h
            · simpa only [show n-1+1 = n by omega] using step (n-1) (by omega)
          · exact Or.inl (by simpa only [palP n hpos hn] using h)
          · exact Or.inr ⟨P (n+1) (by omega),
              by simpa only [palP (n+1) (by omega) (by omega), ph2] using h,
              (step n hn).symm⟩

end OMA.FDN1

-- ===== Claim6Core.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem path_cycle_mask (i : Fin 7) : (maskGraph 7 1345633).Adj i (i+1) := by
  have h : ∀ i : Fin 7, (maskGraph 7 1345633).Adj i (i+1) := by decide +kernel
  exact h i

private theorem not_square_embedding (G : SimpleGraph V)
    (noC4 : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    (e : Fin 4 ↪ V) (he : ∀ a b, (maskGraph 4 45).Adj a b → G.Adj (e a) (e b)) :
    False := by
  have eq := noC4 (e 0) (e 2) (e 1) (e 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (e.injective h))
    (he 0 1 (by decide)) (he 2 1 (by decide))
    (he 0 3 (by decide)) (he 2 3 (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (e.injective eq)

private theorem colour_if_c7 {G : SimpleGraph V} {p : Nat → V} {l : Nat} (sp : Suspended G p l)
    (long : 4 ≤ l) {C : Finset V} (cup : C ∪ pathSet p l = Finset.univ)
    (cap : C ∩ pathSet p l = {p 0,p l}) (iso : maskGraph 7 1345633 ≃g G.induce (C : Set V)) :
    HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
  let e : (C : Set V) ↪ V := Function.Embedding.subtype _
  let c := iso.toEquiv.toEmbedding.trans e
  let q : Fin (l+1) ↪ V := ⟨fun i => p i.val,
    fun i j h => Fin.ext (sp.injective i.val j.val (by omega) (by omega) h)⟩
  have h0 : p 0 ∈ C := (Finset.mem_inter.mp (show p 0 ∈ C ∩ pathSet p l by rw [cap]; simp)).1
  have hl : p l ∈ C := (Finset.mem_inter.mp (show p l ∈ C ∩ pathSet p l by rw [cap]; simp)).1
  let a := iso.toEquiv.symm ⟨p 0,h0⟩
  let b := iso.toEquiv.symm ⟨p l,hl⟩
  have ea : c a = p 0 := by simp [a,c,e]
  have eb : c b = p l := by simp [b,c,e]
  have neq : a ≠ b := by
    intro h
    have hp := ea.symm.trans ((congrArg c h).trans eb)
    have hij := sp.injective 0 l (by omega) le_rfl hp
    omega
  have inPath (i : Nat) (hi : i ≤ l) : p i ∈ pathSet p l :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),rfl⟩
  refine c7_ear_colouring G long c q neq ea.symm eb.symm ?_ ?_ ?_ ?_
  · intro i hi0 hil j eq
    have hmem : p i.val ∈ C := by
      change p i.val = (iso j : (C : Set V)).val at eq
      rw [eq]
      exact (iso j).2
    have hm : p i.val ∈ C ∩ pathSet p l :=
      Finset.mem_inter.mpr ⟨hmem,inPath i.val (by omega)⟩
    rw [cap] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm
    · apply hi0
      apply Fin.ext
      exact sp.injective _ _ (by omega) (by omega) hm
    · apply hil
      apply Fin.ext
      exact sp.injective _ _ (by omega) le_rfl hm
  · intro v
    have hm : v ∈ C ∪ pathSet p l := by simp [cup]
    rcases Finset.mem_union.mp hm with h | h
    · left
      obtain ⟨i,hi⟩ := iso.toEquiv.surjective ⟨v,h⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    · right
      obtain ⟨i,hi,hvi⟩ := Finset.mem_image.mp h
      exact ⟨⟨i,Finset.mem_range.mp hi⟩,hvi⟩
  · intro i
    exact iso.map_rel_iff.mpr (path_cycle_mask i)
  · intro i
    exact sp.adjacent i.val (by omega)

theorem finish_suspended (G : SimpleGraph V) (ctx : MinCtx G)
    (noC4 : ∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y)
    {p : Nat → V} {l : Nat} (sp : Suspended G p l) (long : 4 ≤ l)
    (C : Finset V) (cup : C ∪ pathSet p l = Finset.univ)
    (cap : C ∩ pathSet p l = {p 0,p l})
    (hc : (G.induce (C : Set V)).Connected) (card : 2 ≤ C.card)
    (minDeg : ∀ v : (C : Set V), 2 ≤ (G.induce (C : Set V)).degree v)
    (edges : (G.induce (C : Set V)).edgeFinset.card < G.edgeFinset.card) : False := by
  classical
  let H := G.induce (C : Set V)
  have full : HasFDomColOn G Finset.univ (fun _ => 1) (2/5) := by
    by_cases hB : InB H
    · obtain ⟨⟨n,m⟩, hm, ⟨iso⟩⟩ := hB
      by_cases h7 : n = 7 ∧ m = 1345633
      · obtain ⟨rfl,rfl⟩ := h7
        exact colour_if_c7 sp long cup cap iso
      · obtain ⟨f,hf⟩ := Small.exception_has_c4 (Small.mask_mem_pair n m |>.2 hm) h7
        let e : Fin 4 ↪ V := f.trans (iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
        exact (not_square_embedding G noC4 e (fun a b h => iso.map_rel_iff.mpr (hf a b h))).elim
    · have cardH : 2 ≤ Fintype.card (C : Set V) := by simpa using card
      obtain ⟨w,hw⟩ := ctx.good _ H hc cardH edges hB
      have colFull : HasFDomColOn H Finset.univ (fun _ => 1) (2/5) := by
        refine ⟨w,hw.mono_demand (fun v _ => ?_)⟩
        have hp : 2 ≤ (G.induce (C : Set V)).degree v := minDeg v
        unfold f5
        split
        · rename_i hd
          have hd' : (G.induce (C : Set V)).degree v = 1 := by
            convert hd using 1
            exact congrArg (@SimpleGraph.degree _ H v) (Subsingleton.elim _ _)
          omega
        · rfl
      let e : (C : Set V) ↪ V := Function.Embedding.subtype _
      have hset : (Finset.univ : Finset (C : Set V)).map e = C := by
        ext u
        constructor
        · intro h; obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp h; exact v.2
        · intro h; exact Finset.mem_map.mpr ⟨⟨u,h⟩,Finset.mem_univ _,rfl⟩
      have hem := HasFDomColOn.map e (fun _ _ h => h) colFull (fun _ => 1) (fun _ => le_rfl)
      rw [hset] at hem
      obtain ⟨w',hw'⟩ := hem
      obtain ⟨W,hW⟩ := long_path_extend long sp.injective sp.adjacent cap hw'
      rw [cup] at hW
      refine ⟨W,hW.mono_demand (fun u _ => ?_)⟩
      have h₀ : p 0 ∈ C := (Finset.mem_inter.mp (show p 0 ∈ C ∩ pathSet p l by rw [cap]; simp)).1
      have h₁ : p l ∈ C := (Finset.mem_inter.mp (show p l ∈ C ∩ pathSet p l by rw [cap]; simp)).1
      by_cases h : u ∈ C
      · simp [h]
      · have ha : u ≠ p 0 := fun eq => h (eq.symm ▸ h₀)
        have hb : u ≠ p l := fun eq => h (eq.symm ▸ h₁)
        simp [h,pdem,ha,hb]
  obtain ⟨w,hw⟩ := full
  apply ctx.bad
  refine ⟨w,hw.mono_demand (fun x _ => ?_)⟩
  unfold f5
  split <;> norm_num

end OMA.FDN1

-- ===== D_PathDel.lean =====
/-!
# Project FDN part 2, layer 4: deleting the interior of a suspended path (for claim 6)

`p 0, …, p ℓ` (`ℓ ≥ 4`) a suspended path of `Γ`: injective, consecutive vertices adjacent, each interior vertex adjacent
exactly to its two path neighbours (the fields of `Suspended`). With claim 1 (`Γ - v` connected) and minimum degree 2,
the rest `C' = univ \ interior` induces a connected graph of minimum degree at least 2 with fewer edges, meeting the
path exactly in its ends — what `long_path_extend` needs.
-/

namespace OMA.FDN1.S2
open OMA.S_arxiv_2302_11668 OMA.FDN1
open Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- interior of the path -/
def interior (p : ℕ → V) (ℓ : ℕ) : Finset V := (Finset.Ioo 0 ℓ).image p

/-- the rest of the graph -/
def rest (p : ℕ → V) (ℓ : ℕ) : Finset V := Finset.univ \ interior p ℓ

/-- degree in an induced graph, as a count of neighbours inside -/
lemma induce_degree {Γ : SimpleGraph V} (C : Finset V) (v : (C : Set V)) :
    (Γ.induce (C : Set V)).degree v = ((Γ.neighborFinset v).filter (· ∈ C)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1; ext w
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_filter]
  constructor
  · rintro ⟨⟨w', hw'⟩, h, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at h ⊢; exact ⟨h, hw'⟩
  · rintro ⟨h, hw⟩
    rw [SimpleGraph.mem_neighborFinset] at h
    exact ⟨⟨w, hw⟩, by rw [SimpleGraph.mem_neighborFinset]; exact h, rfl⟩

section

variable {Γ : SimpleGraph V} {p : ℕ → V} {ℓ : ℕ}
  (hinj : ∀ i j, i ≤ ℓ → j ≤ ℓ → p i = p j → i = j)
  (hadj : ∀ i, i < ℓ → Γ.Adj (p i) (p (i + 1)))
  (hin : ∀ i, 0 < i → i < ℓ → ∀ v, Γ.Adj (p i) v ↔ v = p (i - 1) ∨ v = p (i + 1))

include hinj in
lemma mem_interior {x : V} : x ∈ interior p ℓ ↔ ∃ i, 0 < i ∧ i < ℓ ∧ p i = x := by
  unfold interior; simp [Finset.mem_Ioo, and_assoc]

include hinj in
lemma end0_not_interior : p 0 ∉ interior p ℓ := by
  rw [mem_interior hinj]; rintro ⟨i, h0, hl, e⟩; have := hinj i 0 (by omega) (by omega) e; omega

include hinj in
lemma endl_not_interior : p ℓ ∉ interior p ℓ := by
  rw [mem_interior hinj]; rintro ⟨i, h0, hl, e⟩; have := hinj i ℓ (by omega) le_rfl e; omega

include hinj hin in
/-- a vertex outside the interior adjacent to an interior vertex is an end, and the interior vertex is p 1 or p (ℓ-1) -/
lemma adj_interior {v : V} (hv : v ∉ interior p ℓ) {i : ℕ} (h0 : 0 < i) (hl : i < ℓ) (h : Γ.Adj (p i) v) :
    (v = p 0 ∧ i = 1) ∨ (v = p ℓ ∧ i = ℓ - 1) := by
  rcases (hin i h0 hl v).1 h with rfl | rfl
  · by_cases hi : i = 1
    · left; exact ⟨by rw [hi], hi⟩
    · exact absurd ((mem_interior hinj).2 ⟨i - 1, by omega, by omega, rfl⟩) hv
  · by_cases hi : i + 1 = ℓ
    · right; exact ⟨by rw [hi], by omega⟩
    · exact absurd ((mem_interior hinj).2 ⟨i + 1, by omega, by omega, rfl⟩) hv

include hinj in
theorem rest_inter (hℓ : 1 ≤ ℓ) : rest p ℓ ∩ pathSet p ℓ = {p 0, p ℓ} := by
  ext x
  simp only [rest, pathSet, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, i, hi, rfl⟩
    by_cases h0 : i = 0
    · left; rw [h0]
    by_cases hl : i = ℓ
    · right; rw [hl]
    · exact absurd ((mem_interior hinj).2 ⟨i, by omega, by omega, rfl⟩) hx
  · rintro (rfl | rfl)
    · exact ⟨end0_not_interior hinj, 0, by omega, rfl⟩
    · exact ⟨endl_not_interior hinj, ℓ, by omega, rfl⟩

theorem rest_union : rest p ℓ ∪ pathSet p ℓ = Finset.univ := by
  ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true, rest, Finset.mem_sdiff, true_and]
  by_cases hx : x ∈ interior p ℓ
  · right; unfold interior at hx; unfold pathSet
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨i, by simp at hi ⊢; omega, rfl⟩
  · left; exact hx

include hinj hin in
/-- degrees inside the rest -/
theorem rest_degree (hℓ : 4 ≤ ℓ) (hdeg : ∀ v, 2 ≤ Γ.degree v) (h0 : 3 ≤ Γ.degree (p 0)) (hl : 3 ≤ Γ.degree (p ℓ))
    (v : V) (hv : v ∈ rest p ℓ) : 2 ≤ ((Γ.neighborFinset v).filter (· ∈ rest p ℓ)).card := by
  have hvI : v ∉ interior p ℓ := by simpa [rest] using hv
  -- the neighbours of v outside the rest: at most one
  have hsub : Γ.neighborFinset v ⊆ insert (if v = p 0 then p 1 else p (ℓ - 1))
      ((Γ.neighborFinset v).filter (· ∈ rest p ℓ)) := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hwr : w ∈ rest p ℓ
    · exact Or.inr ⟨hw, hwr⟩
    · left
      have hwI : w ∈ interior p ℓ := by simpa [rest] using hwr
      obtain ⟨i, hi0, hil, rfl⟩ := (mem_interior hinj).1 hwI
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases adj_interior hinj hin hvI hi0 hil hw.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · have : p ℓ ≠ p 0 := fun e => by have := hinj ℓ 0 le_rfl (by omega) e; omega
        simp [this]
  -- and v loses one only if it is an end
  by_cases hend : v = p 0 ∨ v = p ℓ
  · have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    rcases hend with rfl | rfl <;> omega
  · push Not at hend
    have heq : (Γ.neighborFinset v).filter (· ∈ rest p ℓ) = Γ.neighborFinset v := by
      apply Finset.filter_true_of_mem
      intro w hw
      by_contra hwr
      have hwI : w ∈ interior p ℓ := by simpa [rest] using hwr
      obtain ⟨i, hi0, hil, rfl⟩ := (mem_interior hinj).1 hwI
      rw [SimpleGraph.mem_neighborFinset] at hw
      rcases adj_interior hinj hin hvI hi0 hil hw.symm with ⟨e, -⟩ | ⟨e, -⟩
      · exact hend.1 e
      · exact hend.2 e
    rw [heq, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v

include hinj hadj hin in
/-- **The rest is connected.** -/
theorem rest_connected (hℓ : 4 ≤ ℓ) (h1 : ∀ v : V, (Γ.induce {w | w ≠ v}).Connected) :
    (Γ.induce (rest p ℓ : Set V)).Connected := by
  have hrℓ : p ℓ ∈ rest p ℓ := by simpa [rest] using endl_not_interior hinj
  apply SimpleGraph.induce_connected_of_patches (p ℓ) hrℓ
  intro x hx
  have hxI : x ∉ interior p ℓ := by simpa [rest] using hx
  have hp1 : p 1 ∈ interior p ℓ := (mem_interior hinj).2 ⟨1, by omega, by omega, rfl⟩
  have hx1 : x ≠ p 1 := fun e => hxI (e ▸ hp1)
  have hl1 : p ℓ ≠ p 1 := fun e => by have := hinj ℓ 1 le_rfl (by omega) e; omega
  -- a walk from x to p ℓ avoiding p 1
  obtain ⟨q, hq⟩ := avoid_of_induce (h1 (p 1)) hx1 hl1
  -- its first visit of interior ∪ {p ℓ}
  set s := insert (p ℓ) (interior p ℓ) with hs
  obtain ⟨z, hzs, hzq, hfirst⟩ := q.exists_mem_support_forall_mem_support_imp_eq s
    ⟨p ℓ, by simp [hs, q.end_mem_support]⟩
  have hzl : z = p ℓ := by
    by_contra hzl
    have hzI : z ∈ interior p ℓ := by
      rcases Finset.mem_insert.1 hzs with h | h
      · exact absurd h hzl
      · exact h
    obtain ⟨i, hi0, hil, rfl⟩ := (mem_interior hinj).1 hzI
    -- the step into p i comes from a vertex u outside s and ≠ p 1
    set r := q.takeUntil (p i) hzq with hr
    have hxs : x ≠ p i := fun e => hxI (e ▸ hzI)
    obtain ⟨u, hpu, rest', e⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (Ne.symm hxs) r.reverse
    have hu : u ∈ r.support := by
      have : u ∈ r.reverse.support := by rw [e]; simp
      simpa using this
    have hus : u ∉ s := fun hus => Γ.ne_of_adj hpu (hfirst u hus hu).symm
    have hi1 : i ≠ 1 := fun e => hq (e ▸ hzq)
    rcases (hin i hi0 hil u).1 hpu with rfl | rfl
    · exact hus (Finset.mem_insert_of_mem ((mem_interior hinj).2 ⟨i - 1, by omega, by omega, rfl⟩))
    · by_cases hi : i + 1 = ℓ
      · exact hus (by rw [hi]; exact Finset.mem_insert_self _ _)
      · exact hus (Finset.mem_insert_of_mem ((mem_interior hinj).2 ⟨i + 1, by omega, by omega, rfl⟩))
  subst hzl
  -- the prefix up to p ℓ stays in the rest
  obtain ⟨s', hs', hx', hl', reach⟩ := reach_in (↑(rest p ℓ)) (q.takeUntil (p ℓ) hzq) (by
    intro w hw
    have hwr : w ∉ interior p ℓ := by
      intro hwI
      have := hfirst w (Finset.mem_insert_of_mem hwI) hw
      exact endl_not_interior hinj (this ▸ hwI)
    simpa [rest] using hwr)
  exact ⟨s', hs', hl', hx', reach.symm⟩

include hinj hadj in
/-- **Fewer edges**: the edge `p 0 – p 1` is gone. -/
theorem rest_edges (hℓ : 2 ≤ ℓ) :
    (Γ.induce (rest p ℓ : Set V)).edgeFinset.card < Γ.edgeFinset.card := by
  have hp1 : p 1 ∉ rest p ℓ := by
    simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact (mem_interior hinj).2 ⟨1, by omega, by omega, rfl⟩
  set f : Sym2 (rest p ℓ : Set V) → Sym2 V := Sym2.map Subtype.val
  have hinjf : Function.Injective f := Sym2.map.injective Subtype.val_injective
  have himg : (Γ.induce (rest p ℓ : Set V)).edgeFinset.map ⟨f, hinjf⟩ ⊆ Γ.edgeFinset.erase s(p 0, p 1) := by
    intro e he
    rw [Finset.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      simp only [f, Function.Embedding.coeFn_mk, Sym2.map_pair_eq, Finset.mem_erase, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      refine ⟨fun e => ?_, he'⟩
      rcases Sym2.eq_iff.1 e with ⟨-, h⟩ | ⟨h, -⟩
      · exact hp1 (h ▸ b.2)
      · exact hp1 (h ▸ a.2)
  have h01 : s(p 0, p 1) ∈ Γ.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hadj 0 (by omega)
  have := Finset.card_le_card himg
  rw [Finset.card_map, Finset.card_erase_of_mem h01] at this
  have hpos : 0 < Γ.edgeFinset.card := Finset.card_pos.2 ⟨_, h01⟩
  convert (show (Γ.induce (rest p ℓ : Set V)).edgeFinset.card < Γ.edgeFinset.card by omega) using 0

end

/-- **Claim 6 side lemma, bundled.** Deleting the interior of a suspended path of length at least 4. -/
theorem path_delete {Γ : SimpleGraph V} {p : ℕ → V} {ℓ : ℕ} (hS : Suspended Γ p ℓ) (hℓ : 4 ≤ ℓ)
    (h1 : ∀ v : V, (Γ.induce {w | w ≠ v}).Connected) (hdeg : ∀ v, 2 ≤ Γ.degree v) :
    (Γ.induce (rest p ℓ : Set V)).Connected ∧
    (∀ v (hv : v ∈ rest p ℓ), 2 ≤ (Γ.induce (rest p ℓ : Set V)).degree ⟨v, hv⟩) ∧
    (Γ.induce (rest p ℓ : Set V)).edgeFinset.card < Γ.edgeFinset.card ∧
    rest p ℓ ∩ pathSet p ℓ = {p 0, p ℓ} ∧ rest p ℓ ∪ pathSet p ℓ = Finset.univ :=
  ⟨rest_connected hS.injective hS.adjacent hS.inside hℓ h1,
   fun v hv => by
     rw [induce_degree]
     exact rest_degree hS.injective hS.inside hℓ hdeg hS.highFirst hS.highLast v hv,
   rest_edges hS.injective hS.adjacent (by omega),
   rest_inter hS.injective (by omega), rest_union⟩

end OMA.FDN1.S2

-- ===== Claim6.lean =====
namespace OMA.FDN1

open Classical SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

theorem claim6_proof (Γ : SimpleGraph V) (h : MinCtx Γ)
    (connect : ∀ v, (Γ.induce {w | w ≠ v}).Connected)
    (mindeg : ∀ v, 2 ≤ Γ.degree v)
    (noC4 : ∀ a b x y, a ≠ b → Γ.Adj a x → Γ.Adj b x → Γ.Adj a y → Γ.Adj b y → x = y) :
    ∀ x y z, Γ.Adj x y → Γ.Adj y z → x ≠ z → Γ.degree x = 2 → Γ.degree y = 2 →
      3 ≤ Γ.degree z := by
  classical
  intro x y z hxy hyz hxz dx dy
  by_contra hz
  have dz : Γ.degree z = 2 := by have := mindeg z; omega
  have notCycle : ¬ ∀ v, Γ.degree v = 2 := by
    intro regular
    obtain ⟨w,hw⟩ := S2.cycle_col Γ h.conn h.card regular
    apply h.bad
    refine ⟨w,hw.mono_demand (fun v _ => ?_)⟩
    unfold f5
    split <;> norm_num
  obtain ⟨l,p,long,sp⟩ := PathExtraction.exists_suspended_of_triple Γ h.conn
    connect mindeg notCycle hxy hyz hxz dx dy dz
  obtain ⟨hc, hdeg, hlt, hi, hu⟩ := S2.path_delete sp long connect mindeg
  have hne : p 0 ≠ p l := by
    intro eq
    have := sp.injective 0 l (by omega) le_rfl eq
    omega
  have hsub : ({p 0,p l} : Finset V) ⊆ S2.rest p l := by
    rw [← hi]
    exact Finset.inter_subset_left
  have hcard : 2 ≤ (S2.rest p l).card := by
    simpa [hne] using Finset.card_le_card hsub
  exact finish_suspended Γ h noC4 sp long (S2.rest p l) hu hi hc hcard
    (fun x => hdeg x x.2) hlt

end OMA.FDN1

-- ===== Layer4.lean =====
/-!
Project FDN, H1, layer 4 skeleton (lead, interface v1): the restructured induction
`T5_ge8`, the claim lemmas with fixed signatures (proofs delegated to the layer-4 sessions' files),
and the assembly of `T5_ge8` and of the step `H1` from them. The assembly proofs are real.
See the audit graph://f28db930-6a4.
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

/-! ### Small-graph table (session 1 and the table sessions) -/

/-! ### The six claims (layer-4 sessions). Each takes the minimal-counterexample context. -/

/-- Claim 1 (session 1): `Γ` is 2-connected: removing any vertex leaves it connected. -/
theorem claim1 {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ v : V, (Γ.induce {w | w ≠ v}).Connected := by
  exact claim1_proof Γ h

/-- Minimum degree at least 2 (from claim 1; session 1). -/
theorem claim1_deg {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ v, 2 ≤ Γ.degree v := by
  exact claim1_deg_proof Γ h

/-- Claim 2 (session 2): no two adjacent vertices of degree at least 3. -/
theorem claim2 {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ a b, Γ.Adj a b → 3 ≤ Γ.degree a → Γ.degree b = 2 := by
  exact S2.claim2 Γ h (claim1 Γ h) (claim1_deg Γ h)

/-- Claim 3 (session 2): no C4: two distinct vertices have at most one common neighbour. -/
theorem claim3 {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ a b x y, a ≠ b → Γ.Adj a x → Γ.Adj b x → Γ.Adj a y → Γ.Adj b y → x = y := by
  exact claim3_proof Γ h (claim1 Γ h) (claim1_deg Γ h) (claim2 Γ h)

/-- Claim 6 (session 2): no suspended path of length ≥ 4: for an edge between two degree-2
vertices, their other neighbours have degree ≥ 3. -/
theorem claim6 {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ x y z, Γ.Adj x y → Γ.Adj y z → x ≠ z → Γ.degree x = 2 → Γ.degree y = 2 →
      3 ≤ Γ.degree z := by
  exact claim6_proof Γ h (claim1 Γ h) (claim1_deg Γ h) (claim3 Γ h)

/-- Claims 4 and 5 (session 3): every suspended 3-path `a – x – y – b` has distinct ends joined
by a suspended 2-path (it lies in a hammock). -/
theorem claim5 {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ a x y b, Γ.Adj a x → Γ.Adj x y → Γ.Adj y b → a ≠ y → x ≠ b →
      Γ.degree x = 2 → Γ.degree y = 2 → 3 ≤ Γ.degree a → 3 ≤ Γ.degree b →
      a ≠ b ∧ ∃ z, Γ.Adj a z ∧ Γ.Adj z b ∧ Γ.degree z = 2 := by
  exact claim5_core Γ h (claim1 Γ h) (claim1_deg Γ h) (claim2 Γ h) (claim3 Γ h)

/-! ### Base cases -/

/-- Cycles (session 2): a connected 2-regular graph on at least 8 vertices has a dominating
2/5-colouring (exact (5:2) blocks, audit item C). -/
theorem cycle_col {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    (hc : Γ.Connected) (h8 : 8 ≤ Fintype.card V) (h2 : ∀ v, Γ.degree v = 2) :
    HasFDomColOn Γ Finset.univ (fun _ => 1) (2 / 5) := by
  exact S2.cycle_col Γ hc h8 h2

/-! ### Assembly (lead) -/

lemma hammock_premise {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V) (h : MinCtx Γ) :
    ∀ x y, Γ.Adj x y → Γ.degree x = 2 → Γ.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ Γ.degree a ∧ 3 ≤ Γ.degree b ∧
        Γ.Adj a x ∧ Γ.Adj y b ∧ Γ.Adj a z ∧ Γ.Adj z b ∧ Γ.degree z = 2 := by
  intro x y hxy hx hy
  -- the other neighbour of x and of y
  have other : ∀ u w, Γ.Adj u w → Γ.degree u = 2 → ∃ t, Γ.Adj u t ∧ t ≠ w := by
    intro u w huw hu
    by_contra hno
    push Not at hno
    have hsub : Γ.neighborFinset u ⊆ {w} := by
      intro t ht
      rw [SimpleGraph.mem_neighborFinset] at ht
      exact Finset.mem_singleton.2 (hno t ht)
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu] at this
    simp at this
  obtain ⟨a, hxa, hay⟩ := other x y hxy hx
  obtain ⟨b, hyb, hbx⟩ := other y x hxy.symm hy
  have ha : 3 ≤ Γ.degree a := claim6 Γ h y x a hxy.symm hxa (Ne.symm hay) hy hx
  have hb : 3 ≤ Γ.degree b := claim6 Γ h x y b hxy hyb (Ne.symm hbx) hx hy
  obtain ⟨hab, z, haz, hzb, hz⟩ :=
    claim5 Γ h a x y b hxa.symm hxy hyb hay (Ne.symm hbx) hx hy ha hb
  exact ⟨a, b, z, hab, ha, hb, hxa.symm, hyb, haz, hzb, hz⟩

/-- The minimal counterexample cannot exist. -/
theorem minCtx_false (hB : BaseB) {V : Type} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    (h : MinCtx Γ) : False := by
  have hdeg := claim1_deg Γ h
  have hf : ∀ v, f5 Γ v ≤ 1 := fun v => by unfold f5; split_ifs <;> norm_num
  apply h.bad
  have hcol : HasFDomColOn Γ Finset.univ (fun _ => 1) (2 / 5) := by
    by_cases hreg : ∀ v, Γ.degree v = 2
    · exact cycle_col Γ h.conn h.card hreg
    · exact hB V Γ hdeg (claim2 Γ h) (claim3 Γ h) (hammock_premise Γ h)
  obtain ⟨w, hw⟩ := hcol
  exact ⟨w, hw.mono_demand (fun v _ => hf v)⟩

/-- **The restructured Theorem 5.** -/
theorem T5_ge8 (hT : TableT) (hB : BaseB) : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → 8 ≤ Fintype.card V → T5 G := by
  suffices key : ∀ E : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.edgeFinset.card = E → G.Connected → 8 ≤ Fintype.card V → T5 G by
    intro V _ _ G hc h8; exact key _ V G rfl hc h8
  intro E
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    intro V _ _ G hE hc h8
    by_contra hbad
    have hgood : Good G.edgeFinset.card := by
      intro W _ _ H hHc hH2 hHE hHB
      by_cases h8' : 8 ≤ Fintype.card W
      · exact ih _ (hE ▸ hHE) W H rfl hHc h8'
      · exact hT W H hHc hH2 (by omega) hHB
    exact minCtx_false hB G ⟨hc, h8, hgood, hbad⟩

/-- **Step H1** in the reduction's form, from `T5_ge8` and the Layer 0 bridge. -/
theorem h1 (hT : TableT) (hB : BaseB) : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → fdn G < 5 / 2 → Fintype.card V ≤ 7 := by
  intro V _ _ G _ hc hdeg hlt
  by_contra h8
  push Not at h8
  obtain ⟨w, hw⟩ := T5_ge8 hT hB V G hc (by omega)
  have hone : ∀ v ∈ (Finset.univ : Finset V), (1 : ℝ) ≤ f5 G v := by
    intro v _; unfold f5
    have h2v := hdeg v
    rw [if_neg]
    intro h1
    have : G.degree v = 1 := by convert h1 using 2
    omega
  have : Nonempty V := hc.nonempty
  have hge := le_fdn_of_col G (2 / 5) (by norm_num) ⟨w, hw.mono_demand hone⟩
  norm_num at hge
  linarith

end OMA.FDN1

-- ===== Engine.lean =====
/-!
Project FDN, H1: the engine, i.e. the statement of step H3 of `arxiv-2302.11668.R1.H1.R1`,
proved from `h1` (Layer 4) through bridges from the inline forms of steps H1 (table) and H2
(base lemma).
-/

namespace OMA.FDN1
open OMA.S_arxiv_2302_11668
open Classical

lemma fromRel_eq_maskGraph (n m : ℕ) :
    SimpleGraph.fromRel (fun a b : Fin n => a.1 < b.1 ∧
      m.testBit (a.1 * (2 * n - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) = maskGraph n m := by
  ext a b
  simp only [SimpleGraph.fromRel_adj, maskGraph, maskAdj, edgeIdx, Bool.and_eq_true,
    bne_iff_ne, ne_eq, Fin.ext_iff]
  show _ ↔ (¬ a.1 = b.1 ∧ m.testBit _ = true)
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · simp [h, min_eq_left h.le, max_eq_right h.le, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, min_eq_right h.le, max_eq_left h.le, h.ne', not_lt.2 h.le]

lemma domProb_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Finset V → ℝ) (v : V) :
    domProb G w v = ∑ S : Finset V, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0 := by
  unfold domProb
  apply Finset.sum_congr rfl; intro S _
  by_cases h : v ∈ S ∨ ∃ u ∈ S, G.Adj u v
  · rw [if_pos (show Dominates G S v from h), if_pos h]
  · rw [if_neg (show ¬ Dominates G S v from h), if_neg h]

/-- Bridge from step H1's inline table to `TableT`. -/
theorem tableT_of_A (hA : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), G.Connected →
    2 ≤ Fintype.card W → Fintype.card W ≤ 7 →
    (∃ p ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ)),
      Nonempty (SimpleGraph.fromRel (fun a b : Fin p.1 => a.1 < b.1 ∧
        p.2.testBit (a.1 * (2 * p.1 - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) ≃g G)) ∨
    ∃ w : Finset W → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ v, ∑ S, (if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, (if G.degree v = 1 then (4 / 5 : ℝ) else 1) ≤
        ∑ S, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0) : TableT := by
  intro W _ _ H hc h2 h7 hnB
  rcases hA W H hc h2 h7 with ⟨p, hp, ⟨e⟩⟩ | ⟨w, h0, htot, hload, hdom⟩
  · apply absurd _ hnB
    refine ⟨p, hp, ⟨?_⟩⟩
    rw [← fromRel_eq_maskGraph]
    exact e
  · refine ⟨w, h0, fun S _ => Finset.subset_univ S, htot, fun v _ => ?_, fun v _ => ?_⟩
    · unfold load; convert hload v
    · rw [domProb_eq]; unfold f5; convert hdom v using 2

/-- Bridge from step H2's inline base lemma to `BaseB`. -/
theorem baseB_of_B (hB : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∀ v, (∑ S, if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, 1 ≤ ∑ S, if v ∈ S ∨ (∃ u ∈ S, G.Adj u v) then w S else 0) : BaseB := by
  intro V _ _ G h2 hind hc4 hham
  obtain ⟨w, h0, htot, hload, hdom⟩ := hB V G h2 hind hc4 hham
  refine ⟨w, h0, fun S _ => Finset.subset_univ S, htot, fun v _ => ?_, fun v _ => ?_⟩
  · unfold load; convert hload v
  · rw [domProb_eq]; exact hdom v

/-- **The engine**: exactly the statement of step H3 of `arxiv-2302.11668.R1.H1.R1`. -/
theorem engine : (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), G.Connected →
    2 ≤ Fintype.card W → Fintype.card W ≤ 7 →
    (∃ p ∈ ([(4, 45), (5, 413), (7, 1345633), (7, 1312877), (7, 1353825), (7, 1345645),
        (7, 1362529), (7, 1370721)] : List (ℕ × ℕ)),
      Nonempty (SimpleGraph.fromRel (fun a b : Fin p.1 => a.1 < b.1 ∧
        p.2.testBit (a.1 * (2 * p.1 - a.1 - 1) / 2 + (b.1 - a.1 - 1)) = true) ≃g G)) ∨
    ∃ w : Finset W → ℝ, (∀ S, 0 ≤ w S) ∧ ∑ S, w S = 1 ∧
      (∀ v, ∑ S, (if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, (if G.degree v = 1 then (4 / 5 : ℝ) else 1) ≤
        ∑ S, if v ∈ S ∨ ∃ u ∈ S, G.Adj u v then w S else 0) →
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ a, 2 ≤ G.degree a) →
    (∀ a b, G.Adj a b → 3 ≤ G.degree a → G.degree b = 2) →
    (∀ a b x y, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y) →
    (∀ x y, G.Adj x y → G.degree x = 2 → G.degree y = 2 →
      ∃ a b z, a ≠ b ∧ 3 ≤ G.degree a ∧ 3 ≤ G.degree b ∧
        G.Adj a x ∧ G.Adj y b ∧ G.Adj a z ∧ G.Adj z b ∧ G.degree z = 2) →
    ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = 1 ∧
      (∀ v, (∑ S, if v ∈ S then w S else 0) = 2 / 5) ∧
      ∀ v, 1 ≤ ∑ S, if v ∈ S ∨ (∃ u ∈ S, G.Adj u v) then w S else 0) →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, 2 ≤ G.degree v) → fdn G < 5 / 2 → Fintype.card V ≤ 7 := by
  intro hA hB
  exact h1 (tableT_of_A hA) (baseB_of_B hB)

end OMA.FDN1

-- ===== Main_H3.lean =====
theorem OMA.solution : OMA.R_arxiv_2302_11668_R1_H1_R1.H3 := OMA.FDN1.engine
