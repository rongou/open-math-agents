import OMAReductions.R_wpc_entropy_influence_conjecture_R3

/-!
# Entropic Polynomial Freiman–Ruzsa (PFR) Theorem over `𝔽₂ⁿ` (step H1 of FEI reduction R3)

We prove `OMA.R_wpc_entropy_influence_conjecture_R3.H1` from scratch in Lean 4 with explicit
constant `K = 25` (following Gowers–Green–Manners–Tao 2023, *On a conjecture of Marton*):
for every `n : ℕ` and every finite probability distribution `p` on `(Finset (Fin n), symmDiff)`,
there exists a `symmDiff`-subgroup `V` such that
```
d[p; U_V] ≤ 25 · d[p; p],
```
where `d[p; q] = H(p * q) - (H(p) + H(q)) / 2` is the entropic Ruzsa distance.

## Proof architecture (pure finite sums, zero measure theory)
1. **Finite Shannon entropy & information theory** (`IsDist`, `ent`, `push`, `prodDist`,
   `condLaw`, `H`, `Hc`, `MI`, `MIc`): chain rule, data processing, nonnegativity and
   equality characterization of mutual information, conditional mutual information and
   submodularity, continuity of `ent`, and compactness of the probability simplex.
2. **Entropic Ruzsa distance** on an elementary abelian 2-group `G` (`∀ x : G, x + x = 0`):
   nonnegativity, symmetry, Ruzsa triangle inequality, adding an independent variable,
   conditioning bound, and the stabilizer characterization `d[p; q] = 0 → ∃ V, d[p; U_V] = 0`.
3. **Entropic Balog–Szemerédi–Gowers (`entropic_bsg`)** and its conditional average.
4. **GGMT `τ`-minimizer argument** with `η = 1 / 48`: on the 4-copy space `(X₁, X₂, X₁', X₂')`,
   two fibring identities bound `I₁, I₃ ≤ 12 η k` and `I₂ ≤ 6 η k`, while the cyclic sum of
   conditional `entropic_bsg` on `(T₁, T₂, T₃)` given `S` yields `3 k ≤ 129 η k`, forcing
   `k = d[X₁; X₂] = 0` and hence `d[p₀; U_V] ≤ (1 / (2 η) + 1) d[p₀; p₀] = 25 d[p₀; p₀]`.
5. **Transport** from `Fin n → ZMod 2` to `(Finset (Fin n), symmDiff)`.
-/

-- Credit: @asystemoffields

namespace OMA.EntropicPFR

open OMA.R_wpc_entropy_influence_conjecture_R3

/-! ### Section 1: Finite probability distributions and Shannon entropy -/

/-- A probability distribution on a finite type `α`. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Base-2 Shannon entropy of a finite distribution. -/
noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.logb 2 (1 / p x)

/-- Pushforward of a distribution along a function `f : α → β`. -/
noncomputable def push {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = b), p a

/-- Independent product of two finite distributions. -/
noncomputable def prodDist {α β : Type*} (p : α → ℝ) (q : β → ℝ) (ab : α × β) : ℝ :=
  p ab.1 * q ab.2

/-- Uniform distribution on a nonempty finset `S`. -/
noncomputable def unif {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ :=
  if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0

lemma isDist_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsDist p) (x : α) :
    p x ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (f := p) (fun y _ => hp.1 y) (Finset.mem_univ x)

lemma isDist_push {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {p : α → ℝ} (hp : IsDist p) : IsDist (push f p) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => hp.1 a, ?_⟩
  unfold push
  rw [Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset β))
    (fun a _ => Finset.mem_univ (f a)) p]
  exact hp.2

lemma isDist_prodDist {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsDist p) (hq : IsDist q) :
    IsDist (prodDist p q) := by
  refine ⟨fun ab => mul_nonneg (hp.1 ab.1) (hq.1 ab.2), ?_⟩
  unfold prodDist
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hq.2, mul_one]
  exact hp.2

lemma isDist_unif {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) : IsDist (unif S) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  refine ⟨fun x => by unfold unif; split_ifs <;> positivity, ?_⟩
  unfold unif
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']

lemma push_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (p : α → ℝ) :
    push g (push f p) = push (g ∘ f) p := by
  classical
  ext c
  unfold push
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor
    · rintro ⟨b, rfl, rfl⟩; rfl
    · intro h; exact ⟨f a, h, rfl⟩
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

lemma push_id {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    push id p = p := by
  ext a
  unfold push
  have h : Finset.univ.filter (fun x : α => id x = a) = {a} := by ext x; simp
  rw [h, Finset.sum_singleton]

lemma push_equiv {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (p : α → ℝ) (b : β) : push e p b = p (e.symm b) := by
  unfold push
  have h : Finset.univ.filter (fun a : α => e a = b) = {e.symm b} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact e.apply_eq_iff_eq_symm_apply
  rw [h, Finset.sum_singleton]

lemma push_fst_prodDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {p : α → ℝ} {q : β → ℝ} (hq : IsDist q) :
    push Prod.fst (prodDist p q) = p := by
  ext a
  unfold push prodDist
  let emb : β ↪ α × β := ⟨fun b => (a, b), by intro _ _ h; exact (Prod.mk.inj h).2⟩
  have hemb : ∀ b, emb b = (a, b) := fun _ => rfl
  have h : Finset.univ.filter (fun ab : α × β => ab.1 = a) = Finset.univ.map emb := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
    exact ⟨fun h => ⟨b', h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
  rw [h, Finset.sum_map]
  simp only [hemb, ← Finset.mul_sum, hq.2, mul_one]

lemma push_snd_prodDist {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsDist p) :
    push Prod.snd (prodDist p q) = q := by
  ext b
  unfold push prodDist
  let emb : α ↪ α × β := ⟨fun a => (a, b), by intro _ _ h; exact (Prod.mk.inj h).1⟩
  have hemb : ∀ a, emb a = (a, b) := fun _ => rfl
  have h : Finset.univ.filter (fun ab : α × β => ab.2 = b) = Finset.univ.map emb := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
    exact ⟨fun h => ⟨a', rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  rw [h, Finset.sum_map]
  simp only [hemb, ← Finset.sum_mul, hp.2, one_mul]

lemma sum_push_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (p : α → ℝ) (g : β → ℝ) :
    ∑ b : β, push f p b * g b = ∑ a : α, p a * g (f a) := by
  unfold push
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.univ : Finset β))
    (fun a _ => Finset.mem_univ (f a)) (fun a => p a * g (f a))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

lemma ent_eq_neg_div_log2 {α : Type*} [Fintype α] (p : α → ℝ) :
    ent p = -(∑ x : α, p x * Real.log (p x)) / Real.log 2 := by
  unfold ent
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.logb, one_div, Real.log_inv]
  ring

lemma ent_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsDist p) : 0 ≤ ent p := by
  unfold ent
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases h0 : p x = 0
  · simp [h0]
  have hpos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm h0)
  have h1le : 1 ≤ 1 / p x := (one_le_div hpos).mpr (isDist_le_one hp x)
  exact mul_nonneg hpos.le (Real.logb_nonneg (by norm_num) h1le)

lemma ent_push_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (p : α → ℝ) : ent (push e p) = ent p := by
  unfold ent
  simp_rw [push_equiv]
  exact Equiv.sum_comp e.symm (fun a => p a * Real.logb 2 (1 / p a))

lemma ent_prodDist {α β : Type*} [Fintype α] [Fintype β]
    {p : α → ℝ} {q : β → ℝ} (hp : IsDist p) (hq : IsDist q) :
    ent (prodDist p q) = ent p + ent q := by
  unfold ent prodDist
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : α,
      ∑ b : β, p a * q b * Real.logb 2 (1 / (p a * q b)) =
      p a * Real.logb 2 (1 / p a) + p a * ∑ b : β, q b * Real.logb 2 (1 / q b) := by
    intro a
    by_cases ha0 : p a = 0
    · simp [ha0]
    have ha_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm ha0)
    have hterm : ∀ b : β,
        p a * q b * Real.logb 2 (1 / (p a * q b)) =
        p a * Real.logb 2 (1 / p a) * q b + p a * (q b * Real.logb 2 (1 / q b)) := by
      intro b
      by_cases hb0 : q b = 0
      · simp [hb0]
      have hb_pos : 0 < q b := lt_of_le_of_ne (hq.1 b) (Ne.symm hb0)
      have hdiv : 1 / (p a * q b) = (1 / p a) * (1 / q b) := by ring
      rw [hdiv, Real.logb_mul (one_div_ne_zero ha_pos.ne') (one_div_ne_zero hb_pos.ne')]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]

lemma ent_push_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) {p : α → ℝ} (hp : IsDist p) : ent (push f p) ≤ ent p := by
  unfold ent
  rw [sum_push_mul f p (fun b => Real.logb 2 (1 / push f p b))]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha0 : p a = 0
  · simp [ha0]
  have ha_pos : 0 < p a := lt_of_le_of_ne (hp.1 a) (Ne.symm ha0)
  have hle : p a ≤ push f p (f a) := by
    unfold push
    exact Finset.single_le_sum (f := p) (fun x _ => hp.1 x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  have hfb_pos : 0 < push f p (f a) := lt_of_lt_of_le ha_pos hle
  have hdiv_le : 1 / push f p (f a) ≤ 1 / p a :=
    one_div_le_one_div_of_le ha_pos hle
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (div_pos one_pos hfb_pos) hdiv_le) ha_pos.le

lemma ent_unif {α : Type*} [Fintype α] [DecidableEq α]
    {S : Finset α} (hS : S.Nonempty) : ent (unif S) = Real.logb 2 (S.card : ℝ) := by
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  unfold ent unif
  have hterm : ∀ x : α,
      (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) *
        Real.logb 2 (1 / (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)) =
      if x ∈ S then (1 : ℝ) / (S.card : ℝ) * Real.logb 2 (S.card : ℝ) else 0 := by
    intro x
    split_ifs <;> simp [one_div_one_div]
  simp_rw [hterm, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hpos.ne', one_mul]

lemma ent_le_logb_card_supp {α : Type*} [Fintype α]
    {p : α → ℝ} (hp : IsDist p) (S : Finset α) (hsupp : ∀ x, x ∉ S → p x = 0) :
    ent p ≤ Real.logb 2 (S.card : ℝ) := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ x : α, p x = 0 := Finset.sum_eq_zero fun x _ => hsupp x (by simp [h])
    linarith [hp.2]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS_ne
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : ∑ x : α, p x * Real.log (1 / p x) ≤ Real.log (S.card : ℝ) := by
    have hpt : ∀ x : α, p x * Real.log (1 / p x) ≤
        p x * Real.log (S.card : ℝ) + (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) - p x := by
      intro x
      by_cases hx0 : p x = 0
      · rw [hx0]; simp only [zero_mul, sub_zero, zero_add]; split_ifs <;> positivity
      have hx_pos : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm hx0)
      have hxS : x ∈ S := by by_contra hni; exact hx0 (hsupp x hni)
      rw [if_pos hxS]
      have hsplit : 1 / p x = (S.card : ℝ) * (1 / ((S.card : ℝ) * p x)) := by
        field_simp [hS_pos.ne', hx_pos.ne']
      rw [hsplit, Real.log_mul hS_pos.ne' (by positivity)]
      have hle := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hS_pos hx_pos))
      have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
      have hsimp : p x * (1 / ((S.card : ℝ) * p x) - 1) = 1 / (S.card : ℝ) - p x := by
        field_simp [hS_pos.ne', hx_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul] at hsum
    have hSsum : ∑ x : α, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun x : α => x ∈ S) = S := by ext x; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hS_pos.ne']
    linarith
  have hrew : ent p = (∑ x : α, p x * Real.log (1 / p x)) / Real.log 2 := by
    unfold ent
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.logb, mul_div_assoc]
  rw [hrew, Real.logb]
  exact div_le_div_of_nonneg_right hnat hlog2.le

lemma continuous_ent {α : Type*} [Fintype α] : Continuous (ent (α := α)) := by
  have heq : (ent (α := α)) = fun p => -(∑ x : α, p x * Real.log (p x)) / Real.log 2 :=
    funext ent_eq_neg_div_log2
  rw [heq]
  refine Continuous.div_const (Continuous.neg ?_) (Real.log 2)
  refine continuous_finset_sum Finset.univ fun x _ => ?_
  exact Real.continuous_mul_log.comp (continuous_apply x)

lemma isCompact_isDist {α : Type*} [Fintype α] :
    IsCompact {p : α → ℝ | IsDist p} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : α => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : α → ℝ | ∀ x, 0 ≤ p x} := by
      have : {p : α → ℝ | ∀ x, 0 ≤ p x} = ⋂ x : α, {p : α → ℝ | (0 : ℝ) ≤ p x} := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {p : α → ℝ | ∑ x : α, p x = 1} :=
      isClosed_eq (continuous_finset_sum Finset.univ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  · intro p hp x _
    exact ⟨hp.1 x, isDist_le_one hp x⟩

/-! ### Section 2: Random-variable entropy, conditional entropy, and submodularity -/

/-- Entropy of a random variable `X : Ω → α` under distribution `P` on `Ω`. -/
noncomputable def H {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : Ω → ℝ) (X : Ω → α) : ℝ :=
  ent (push X P)

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
noncomputable def Hc {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  H P (fun ω => (X ω, Y ω)) - H P Y

/-- Mutual information `I(X : Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def MI {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  H P X + H P Y - H P (fun ω => (X ω, Y ω))

/-- Conditional mutual information `I(X : Y | Z) = H(X | Z) + H(Y | Z) - H(X, Y | Z)`. -/
noncomputable def MIc {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  Hc P X Z + Hc P Y Z - Hc P (fun ω => (X ω, Y ω)) Z

/-- Conditional law of `X` given `Z = z` under `P`. -/
noncomputable def condLaw {Ω α γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (z : γ) (a : α) : ℝ :=
  push (fun ω => (X ω, Z ω)) P (a, z) / push Z P z

lemma sum_push_pair_fst {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (a : α) :
    ∑ b : β, push (fun ω => (X ω, Y ω)) P (a, b) = push X P a := by
  have h := congrFun (push_comp Prod.fst (fun ω => (X ω, Y ω)) P) a
  dsimp only [Function.comp_def] at h
  rw [← h]
  unfold push
  let emb : β ↪ α × β := ⟨fun b => (a, b), by intro _ _ h; exact (Prod.mk.inj h).2⟩
  have hemb : ∀ b, emb b = (a, b) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun ab : α × β => ab.1 = a) = Finset.univ.map emb := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
    exact ⟨fun h => ⟨b', h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
  rw [hfilt, Finset.sum_map]
  rfl

lemma sum_push_pair_snd {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a : α, push (fun ω => (X ω, Y ω)) P (a, b) = push Y P b := by
  have h := congrFun (push_comp Prod.snd (fun ω => (X ω, Y ω)) P) b
  dsimp only [Function.comp_def] at h
  rw [← h]
  unfold push
  let emb : α ↪ α × β := ⟨fun a => (a, b), by intro _ _ h; exact (Prod.mk.inj h).1⟩
  have hemb : ∀ a, emb a = (a, b) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun ab : α × β => ab.2 = b) = Finset.univ.map emb := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
    exact ⟨fun h => ⟨a', rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  rw [hfilt, Finset.sum_map]
  rfl

lemma isDist_condLaw {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Z : Ω → γ) {z : γ} (hz : 0 < push Z P z) :
    IsDist (condLaw P X Z z) := by
  have hXZ := isDist_push (fun ω => (X ω, Z ω)) hP
  refine ⟨fun a => div_nonneg (hXZ.1 (a, z)) hz.le, ?_⟩
  unfold condLaw
  rw [← Finset.sum_div, sum_push_pair_snd, div_self hz.ne']

lemma H_comp_equiv {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (e : α ≃ β) :
    H P (fun ω => e (X ω)) = H P X := by
  unfold H
  rw [show (fun ω => e (X ω)) = e ∘ X from rfl, ← push_comp, ent_push_equiv]

lemma H_comp_le {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (f : α → β) : H P (fun ω => f (X ω)) ≤ H P X := by
  unfold H
  rw [show (fun ω => f (X ω)) = f ∘ X from rfl, ← push_comp]
  exact ent_push_le f (isDist_push X hP)

lemma H_pair_comp_right {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) (f : α → β) :
    H P (fun ω => (X ω, f (X ω))) = H P X := by
  unfold H ent
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm : ∀ b : β, push (fun ω => (X ω, f (X ω))) P (a, b) =
      if b = f a then push X P a else 0 := by
    intro b
    unfold push
    split_ifs with hb
    · subst hb
      congr 1; ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, congrArg f h⟩⟩
    · refine Finset.sum_eq_zero fun ω hω => ?_
      have h1 := (Finset.mem_filter.mp hω).2
      have h2 := (Prod.mk.inj h1).1
      have h3 := (Prod.mk.inj h1).2
      exact absurd (h3.symm.trans (congrArg f h2)) hb
  have hsum : ∑ b : β, push (fun ω => (X ω, f (X ω))) P (a, b) *
      Real.logb 2 (1 / push (fun ω => (X ω, f (X ω))) P (a, b)) =
      ∑ b : β, if b = f a then push X P a * Real.logb 2 (1 / push X P a) else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hterm b]
    split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq']
  simp

lemma Hc_eq_sum {Ω α γ : Type*} [Fintype Ω] [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Z : Ω → γ) :
    Hc P X Z = ∑ z : γ, push Z P z * ent (condLaw P X Z z) := by
  have hXZ := isDist_push (fun ω => (X ω, Z ω)) hP
  have hZ := isDist_push Z hP
  unfold Hc H ent
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsub : (∑ z : γ, ∑ a : α, push (fun ω => (X ω, Z ω)) P (a, z) *
      Real.logb 2 (1 / push (fun ω => (X ω, Z ω)) P (a, z))) -
      ∑ z : γ, push Z P z * Real.logb 2 (1 / push Z P z) =
      ∑ z : γ, ((∑ a : α, push (fun ω => (X ω, Z ω)) P (a, z) *
        Real.logb 2 (1 / push (fun ω => (X ω, Z ω)) P (a, z))) -
        push Z P z * Real.logb 2 (1 / push Z P z)) := by
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz0 : push Z P z = 0
  · have hall0 : ∀ a : α, push (fun ω => (X ω, Z ω)) P (a, z) = 0 := by
      intro a
      have hle : push (fun ω => (X ω, Z ω)) P (a, z) ≤ push Z P z := by
        rw [← sum_push_pair_snd P X Z z]
        exact Finset.single_le_sum (f := fun x => push (fun ω => (X ω, Z ω)) P (x, z))
          (fun x _ => hXZ.1 (x, z)) (Finset.mem_univ a)
      linarith [hXZ.1 (a, z)]
    simp [hz0, hall0]
  have hz_pos : 0 < push Z P z := lt_of_le_of_ne (hZ.1 z) (Ne.symm hz0)
  rw [Finset.mul_sum]
  have hinner : ∑ a : α, push (fun ω => (X ω, Z ω)) P (a, z) *
      Real.logb 2 (1 / push (fun ω => (X ω, Z ω)) P (a, z)) =
      ∑ a : α, (push (fun ω => (X ω, Z ω)) P (a, z) * Real.logb 2 (1 / push Z P z) +
        push Z P z * (condLaw P X Z z a * Real.logb 2 (1 / condLaw P X Z z a))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha0 : push (fun ω => (X ω, Z ω)) P (a, z) = 0
    · simp [condLaw, ha0]
    have ha_pos : 0 < push (fun ω => (X ω, Z ω)) P (a, z) :=
      lt_of_le_of_ne (hXZ.1 (a, z)) (Ne.symm ha0)
    have hcl_pos : 0 < condLaw P X Z z a := div_pos ha_pos hz_pos
    have hmul : push (fun ω => (X ω, Z ω)) P (a, z) = push Z P z * condLaw P X Z z a := by
      unfold condLaw
      rw [mul_div_cancel₀ _ hz_pos.ne']
    have hdiv : 1 / push (fun ω => (X ω, Z ω)) P (a, z) =
        (1 / push Z P z) * (1 / condLaw P X Z z a) := by
      rw [hmul]; ring
    rw [hdiv, Real.logb_mul (one_div_ne_zero hz_pos.ne') (one_div_ne_zero hcl_pos.ne')]
    rw [hmul]
    ring
  rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, sum_push_pair_snd]
  ring

lemma MI_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) : 0 ≤ MI P X Y := by
  have hXY := isDist_push (fun ω => (X ω, Y ω)) hP
  have hX := isDist_push X hP
  have hY := isDist_push Y hP
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold MI H ent
  have hnat : 0 ≤ ∑ a : α, push X P a * Real.log (1 / push X P a) +
      ∑ b : β, push Y P b * Real.log (1 / push Y P b) -
      ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab *
        Real.log (1 / push (fun ω => (X ω, Y ω)) P ab) := by
    have h1 : ∑ a : α, push X P a * Real.log (1 / push X P a) =
        ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push X P ab.1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_fst]
    have h2 : ∑ b : β, push Y P b * Real.log (1 / push Y P b) =
        ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push Y P ab.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_snd]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hprod_sum : ∑ ab : α × β, push X P ab.1 * push Y P ab.2 = 1 :=
      (isDist_prodDist hX hY).2
    have hpt : ∀ ab : α × β,
        push (fun ω => (X ω, Y ω)) P ab - push X P ab.1 * push Y P ab.2 ≤
        push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push X P ab.1) +
        push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push Y P ab.2) -
        push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push (fun ω => (X ω, Y ω)) P ab) := by
      intro ab
      set q := push (fun ω => (X ω, Y ω)) P ab
      by_cases hq0 : q = 0
      · rw [hq0]; simp only [zero_mul, zero_add, sub_self, zero_sub, Left.neg_nonpos_iff]
        exact mul_nonneg (hX.1 ab.1) (hY.1 ab.2)
      have hq_pos : 0 < q := lt_of_le_of_ne (hXY.1 ab) (Ne.symm hq0)
      have hXa : 0 < push X P ab.1 := by
        have hle : q ≤ push X P ab.1 := by
          rw [← sum_push_pair_fst P X Y ab.1]
          exact Finset.single_le_sum (f := fun b => push (fun ω => (X ω, Y ω)) P (ab.1, b))
            (fun b _ => hXY.1 (ab.1, b)) (Finset.mem_univ ab.2)
        linarith
      have hYb : 0 < push Y P ab.2 := by
        have hle : q ≤ push Y P ab.2 := by
          rw [← sum_push_pair_snd P X Y ab.2]
          exact Finset.single_le_sum (f := fun a => push (fun ω => (X ω, Y ω)) P (a, ab.2))
            (fun a _ => hXY.1 (a, ab.2)) (Finset.mem_univ ab.1)
        linarith
      have hrew : q * Real.log (1 / push X P ab.1) + q * Real.log (1 / push Y P ab.2) -
          q * Real.log (1 / q) = -(q * Real.log (push X P ab.1 * push Y P ab.2 / q)) := by
        have h1' : Real.log (1 / push X P ab.1) = -Real.log (push X P ab.1) := by
          rw [one_div, Real.log_inv]
        have h2' : Real.log (1 / push Y P ab.2) = -Real.log (push Y P ab.2) := by
          rw [one_div, Real.log_inv]
        have h3' : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
        rw [h1', h2', h3', Real.log_div (mul_pos hXa hYb).ne' hq_pos.ne',
          Real.log_mul hXa.ne' hYb.ne']
        ring
      rw [hrew]
      have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos hXa hYb) hq_pos)
      have hmul := mul_le_mul_of_nonneg_left hle hq_pos.le
      have hsimp : q * (push X P ab.1 * push Y P ab.2 / q - 1) =
          push X P ab.1 * push Y P ab.2 - q := by field_simp [hq_pos.ne']
      linarith
    have hsum := Finset.sum_le_sum fun ab (_ : ab ∈ Finset.univ) => hpt ab
    rw [Finset.sum_sub_distrib, hXY.2, hprod_sum, sub_self] at hsum
    exact hsum
  have hrew : (∑ a : α, push X P a * Real.logb 2 (1 / push X P a)) +
      (∑ b : β, push Y P b * Real.logb 2 (1 / push Y P b)) -
      (∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab *
        Real.logb 2 (1 / push (fun ω => (X ω, Y ω)) P ab)) =
      ((∑ a : α, push X P a * Real.log (1 / push X P a)) +
      (∑ b : β, push Y P b * Real.log (1 / push Y P b)) -
      (∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab *
        Real.log (1 / push (fun ω => (X ω, Y ω)) P ab))) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div, ← add_div, ← sub_div]
  rw [hrew]
  exact div_nonneg hnat hlog2.le

lemma log_lt_sub_one_of_ne_one {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    Real.log t < t - 1 := by
  have h0 : Real.log t ≠ 0 := by
    intro h
    have : Real.exp (Real.log t) = Real.exp 0 := congrArg Real.exp h
    rw [Real.exp_log ht, Real.exp_zero] at this
    exact hne this
  have hexp := Real.add_one_lt_exp h0
  rw [Real.exp_log ht] at hexp
  linarith

lemma MI_eq_zero_imp {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) (hMI : MI P X Y = 0) :
    ∀ a b, push (fun ω => (X ω, Y ω)) P (a, b) = push X P a * push Y P b := by
  have hXY := isDist_push (fun ω => (X ω, Y ω)) hP
  have hX := isDist_push X hP
  have hY := isDist_push Y hP
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_sum : ∑ ab : α × β, push X P ab.1 * push Y P ab.2 = 1 :=
    (isDist_prodDist hX hY).2
  let term : α × β → ℝ := fun ab =>
    push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push X P ab.1) +
    push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push Y P ab.2) -
    push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push (fun ω => (X ω, Y ω)) P ab) -
    (push (fun ω => (X ω, Y ω)) P ab - push X P ab.1 * push Y P ab.2)
  have hterm_nn : ∀ ab : α × β, 0 ≤ term ab := by
    intro ab
    dsimp only [term]
    set q := push (fun ω => (X ω, Y ω)) P ab
    by_cases hq0 : q = 0
    · rw [hq0]; simp only [zero_mul, zero_add, sub_self, zero_sub, neg_neg]
      exact mul_nonneg (hX.1 ab.1) (hY.1 ab.2)
    have hq_pos : 0 < q := lt_of_le_of_ne (hXY.1 ab) (Ne.symm hq0)
    have hXa : 0 < push X P ab.1 := by
      have hle : q ≤ push X P ab.1 := by
        rw [← sum_push_pair_fst P X Y ab.1]
        exact Finset.single_le_sum (f := fun b => push (fun ω => (X ω, Y ω)) P (ab.1, b))
          (fun b _ => hXY.1 (ab.1, b)) (Finset.mem_univ ab.2)
      linarith
    have hYb : 0 < push Y P ab.2 := by
      have hle : q ≤ push Y P ab.2 := by
        rw [← sum_push_pair_snd P X Y ab.2]
        exact Finset.single_le_sum (f := fun a => push (fun ω => (X ω, Y ω)) P (a, ab.2))
          (fun a _ => hXY.1 (a, ab.2)) (Finset.mem_univ ab.1)
      linarith
    have hrew : q * Real.log (1 / push X P ab.1) + q * Real.log (1 / push Y P ab.2) -
        q * Real.log (1 / q) = -(q * Real.log (push X P ab.1 * push Y P ab.2 / q)) := by
      rw [one_div, Real.log_inv, one_div, Real.log_inv, one_div, Real.log_inv,
        Real.log_div (mul_pos hXa hYb).ne' hq_pos.ne', Real.log_mul hXa.ne' hYb.ne']
      ring
    rw [hrew]
    have hle := Real.log_le_sub_one_of_pos (div_pos (mul_pos hXa hYb) hq_pos)
    have hmul := mul_le_mul_of_nonneg_left hle hq_pos.le
    have hsimp : q * (push X P ab.1 * push Y P ab.2 / q - 1) =
        push X P ab.1 * push Y P ab.2 - q := by field_simp [hq_pos.ne']
    linarith
  have hsum_zero : ∑ ab : α × β, term ab = 0 := by
    have h1 : ∑ a : α, push X P a * Real.log (1 / push X P a) =
        ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push X P ab.1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_fst]
    have h2 : ∑ b : β, push Y P b * Real.log (1 / push Y P b) =
        ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab * Real.log (1 / push Y P ab.2) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_snd]
    have hMI_nat : ∑ a : α, push X P a * Real.log (1 / push X P a) +
        ∑ b : β, push Y P b * Real.log (1 / push Y P b) -
        ∑ ab : α × β, push (fun ω => (X ω, Y ω)) P ab *
          Real.log (1 / push (fun ω => (X ω, Y ω)) P ab) = 0 := by
      unfold MI H ent at hMI
      simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div, ← add_div, ← sub_div] at hMI
      exact (div_eq_zero_iff.mp hMI).resolve_right hlog2.ne'
    dsimp only [term]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← h1, ← h2, hXY.2, hprod_sum]
    linarith
  have heach0 : ∀ ab : α × β, term ab = 0 := by
    intro ab
    have hle : term ab ≤ ∑ x : α × β, term x :=
      Finset.single_le_sum (f := term) (fun x _ => hterm_nn x) (Finset.mem_univ ab)
    linarith [hterm_nn ab, hsum_zero]
  intro a b
  have h0 := heach0 (a, b)
  dsimp only [term] at h0
  set q := push (fun ω => (X ω, Y ω)) P (a, b)
  by_cases hq0 : q = 0
  · rw [hq0] at h0 ⊢
    simp only [zero_mul, zero_add, sub_self, zero_sub, neg_neg] at h0
    exact h0.symm
  have hq_pos : 0 < q := lt_of_le_of_ne (hXY.1 (a, b)) (Ne.symm hq0)
  have hXa : 0 < push X P a := by
    have hle : q ≤ push X P a := by
      rw [← sum_push_pair_fst P X Y a]
      exact Finset.single_le_sum (f := fun b' => push (fun ω => (X ω, Y ω)) P (a, b'))
        (fun b' _ => hXY.1 (a, b')) (Finset.mem_univ b)
    linarith
  have hYb : 0 < push Y P b := by
    have hle : q ≤ push Y P b := by
      rw [← sum_push_pair_snd P X Y b]
      exact Finset.single_le_sum (f := fun a' => push (fun ω => (X ω, Y ω)) P (a', b))
        (fun a' _ => hXY.1 (a', b)) (Finset.mem_univ a)
    linarith
  have hrew : q * Real.log (1 / push X P a) + q * Real.log (1 / push Y P b) -
      q * Real.log (1 / q) = -(q * Real.log (push X P a * push Y P b / q)) := by
    rw [one_div, Real.log_inv, one_div, Real.log_inv, one_div, Real.log_inv,
      Real.log_div (mul_pos hXa hYb).ne' hq_pos.ne', Real.log_mul hXa.ne' hYb.ne']
    ring
  rw [hrew] at h0
  by_contra hne
  have hrat_ne : push X P a * push Y P b / q ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hq_pos.ne'] at h1
    exact hne h1.symm
  have hlt := log_lt_sub_one_of_ne_one (div_pos (mul_pos hXa hYb) hq_pos) hrat_ne
  have hmul := mul_lt_mul_of_pos_left hlt hq_pos
  have hsimp : q * (push X P a * push Y P b / q - 1) = push X P a * push Y P b - q := by
    field_simp [hq_pos.ne']
  linarith

lemma Hc_le {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) : Hc P X Y ≤ H P X := by
  have := MI_nonneg hP X Y
  unfold MI Hc at *
  linarith

lemma Hc_nonneg {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) : 0 ≤ Hc P X Y := by
  rw [Hc_eq_sum hP]
  have hY := isDist_push Y hP
  refine Finset.sum_nonneg fun y _ => ?_
  by_cases hy0 : push Y P y = 0
  · simp [hy0]
  have hy_pos : 0 < push Y P y := lt_of_le_of_ne (hY.1 y) (Ne.symm hy0)
  exact mul_nonneg hy_pos.le (ent_nonneg (isDist_condLaw hP X Y hy_pos))

lemma push_fst_condLaw_pair {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (z : γ) :
    push Prod.fst (condLaw P (fun ω => (X ω, Y ω)) Z z) = condLaw P X Z z := by
  ext a
  unfold push condLaw
  rw [← Finset.sum_div]
  congr 1
  let emb1 : β ↪ α × β := ⟨fun b => (a, b), by intro _ _ h; exact (Prod.mk.inj h).2⟩
  have hemb1 : ∀ b, emb1 b = (a, b) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun ab : α × β => ab.1 = a) = Finset.univ.map emb1 := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb1, Prod.mk.injEq]
    exact ⟨fun h => ⟨b', h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
  rw [hfilt, Finset.sum_map]
  simp only [hemb1]
  have hcomp := congrFun (push_comp (fun x : (α × β) × γ => (x.1.1, x.2))
    (fun ω => ((X ω, Y ω), Z ω)) P) (a, z)
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  unfold push
  let emb2 : β ↪ (α × β) × γ :=
    ⟨fun b => ((a, b), z), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).2⟩
  have hemb2 : ∀ b, emb2 b = ((a, b), z) := fun _ => rfl
  have hfilt2 : Finset.univ.filter (fun x : (α × β) × γ => (x.1.1, x.2) = (a, z)) =
      Finset.univ.map emb2 := by
    ext ⟨⟨a', b'⟩, z'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb2, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨b', ⟨h1.symm, rfl⟩, h2.symm⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [hfilt2, Finset.sum_map]
  rfl

lemma push_snd_condLaw_pair {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (z : γ) :
    push Prod.snd (condLaw P (fun ω => (X ω, Y ω)) Z z) = condLaw P Y Z z := by
  ext b
  unfold push condLaw
  rw [← Finset.sum_div]
  congr 1
  let emb1 : α ↪ α × β := ⟨fun a => (a, b), by intro _ _ h; exact (Prod.mk.inj h).1⟩
  have hemb1 : ∀ a, emb1 a = (a, b) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun ab : α × β => ab.2 = b) = Finset.univ.map emb1 := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb1, Prod.mk.injEq]
    exact ⟨fun h => ⟨a', rfl, h.symm⟩, fun ⟨_, _, h⟩ => h.symm⟩
  rw [hfilt, Finset.sum_map]
  simp only [hemb1]
  have hcomp := congrFun (push_comp (fun x : (α × β) × γ => (x.1.2, x.2))
    (fun ω => ((X ω, Y ω), Z ω)) P) (b, z)
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  unfold push
  let emb2 : α ↪ (α × β) × γ :=
    ⟨fun a => ((a, b), z), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1⟩
  have hemb2 : ∀ a, emb2 a = ((a, b), z) := fun _ => rfl
  have hfilt2 : Finset.univ.filter (fun x : (α × β) × γ => (x.1.2, x.2) = (b, z)) =
      Finset.univ.map emb2 := by
    ext ⟨⟨a', b'⟩, z'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb2, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨a', ⟨rfl, h1.symm⟩, h2.symm⟩, fun ⟨_, ⟨_, h1⟩, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [hfilt2, Finset.sum_map]
  rfl

lemma MIc_eq_sum {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    MIc P X Y Z = ∑ z : γ, push Z P z *
      MI (condLaw P (fun ω => (X ω, Y ω)) Z z) Prod.fst Prod.snd := by
  unfold MIc
  rw [Hc_eq_sum hP X Z, Hc_eq_sum hP Y Z, Hc_eq_sum hP (fun ω => (X ω, Y ω)) Z,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold MI H
  rw [push_fst_condLaw_pair, push_snd_condLaw_pair]
  have hid : (fun ab : α × β => (ab.1, ab.2)) = id := funext fun ⟨_, _⟩ => rfl
  rw [hid, push_id]
  ring

lemma MIc_nonneg {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ MIc P X Y Z := by
  rw [MIc_eq_sum hP]
  have hZ := isDist_push Z hP
  refine Finset.sum_nonneg fun z _ => ?_
  by_cases hz0 : push Z P z = 0
  · simp [hz0]
  have hz_pos : 0 < push Z P z := lt_of_le_of_ne (hZ.1 z) (Ne.symm hz0)
  exact mul_nonneg hz_pos.le (MI_nonneg (isDist_condLaw hP _ Z hz_pos) Prod.fst Prod.snd)

lemma submodularity {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {P : Ω → ℝ} (hP : IsDist P)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H P (fun ω => ((X ω, Y ω), Z ω)) + H P Z ≤
      H P (fun ω => (X ω, Z ω)) + H P (fun ω => (Y ω, Z ω)) := by
  have := MIc_nonneg hP X Y Z
  unfold MIc Hc at this
  linarith

/-! ### Section 3: Entropic Ruzsa distance on an elementary abelian 2-group -/

/-- Convolution of two distributions on an abelian group with `x + x = 0`. -/
noncomputable def conv {G : Type*} [Fintype G] [AddCommGroup G]
    (p q : G → ℝ) (z : G) : ℝ :=
  ∑ x : G, p x * q (z + x)

/-- Entropic Ruzsa distance `d[p; q] = H(p * q) - (H(p) + H(q)) / 2`. -/
noncomputable def rdist {G : Type*} [Fintype G] [AddCommGroup G]
    (p q : G → ℝ) : ℝ :=
  ent (conv p q) - (ent p + ent q) / 2

lemma conv_eq_push {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p q : G → ℝ) :
    conv p q = push (fun xy : G × G => xy.1 + xy.2) (prodDist p q) := by
  ext z
  unfold conv push prodDist
  let emb : G ↪ G × G := ⟨fun x => (x, z + x), by intro _ _ h; exact (Prod.mk.inj h).1⟩
  have hemb : ∀ x, emb x = (x, z + x) := fun _ => rfl
  have hfilt : Finset.univ.filter (fun xy : G × G => xy.1 + xy.2 = z) = Finset.univ.map emb := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb,
      Prod.mk.injEq, exists_eq_left]
    constructor
    · intro h
      calc z + x = (x + y) + x := by rw [h]
        _ = y + (x + x) := by abel
        _ = y := by rw [h2 x, add_zero]
    · intro h
      rw [← h]
      calc x + (z + x) = z + (x + x) := by abel
        _ = z + 0 := by rw [h2 x]
        _ = z := add_zero z
  rw [hfilt, Finset.sum_map]
  rfl

lemma isDist_conv {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    IsDist (conv p q) := by
  rw [conv_eq_push h2]
  exact isDist_push _ (isDist_prodDist hp hq)

lemma conv_comm {G : Type*} [Fintype G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p q : G → ℝ) : conv p q = conv q p := by
  ext z
  unfold conv
  let e : G ≃ G :=
    { toFun := fun x => z + x
      invFun := fun x => z + x
      left_inv := fun x => by
        calc z + (z + x) = (z + z) + x := by abel
          _ = 0 + x := by rw [h2 z]
          _ = x := zero_add x
      right_inv := fun x => by
        calc z + (z + x) = (z + z) + x := by abel
          _ = 0 + x := by rw [h2 z]
          _ = x := zero_add x }
  rw [← Equiv.sum_comp e (fun x => p x * q (z + x))]
  refine Finset.sum_congr rfl fun x _ => ?_
  change p (z + x) * q (z + (z + x)) = q x * p (z + x)
  have hz : z + (z + x) = x := by
    calc z + (z + x) = (z + z) + x := by abel
      _ = 0 + x := by rw [h2 z]
      _ = x := zero_add x
  rw [hz, mul_comm]

lemma rdist_comm {G : Type*} [Fintype G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p q : G → ℝ) : rdist p q = rdist q p := by
  unfold rdist
  rw [conv_comm h2]
  ring

lemma ent_le_ent_conv_left {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    ent p ≤ ent (conv p q) := by
  let P := prodDist p q
  have hP : IsDist P := isDist_prodDist hp hq
  have hMI := MI_nonneg hP (fun xy : G × G => xy.1 + xy.2) Prod.snd
  unfold MI H at hMI
  have h1 : push (fun xy : G × G => xy.1 + xy.2) P = conv p q := (conv_eq_push h2 p q).symm
  have h2' : push Prod.snd P = q := push_snd_prodDist hp
  let e : G × G ≃ G × G :=
    { toFun := fun xy => (xy.1 + xy.2, xy.2)
      invFun := fun xy => (xy.1 + xy.2, xy.2)
      left_inv := fun ⟨x, y⟩ => by
        ext
        · change (x + y) + y = x
          calc (x + y) + y = x + (y + y) := by abel
            _ = x + 0 := by rw [h2 y]
            _ = x := add_zero x
        · rfl
      right_inv := fun ⟨x, y⟩ => by
        ext
        · change (x + y) + y = x
          calc (x + y) + y = x + (y + y) := by abel
            _ = x + 0 := by rw [h2 y]
            _ = x := add_zero x
        · rfl }
  have h3 : ent (push (fun xy : G × G => (xy.1 + xy.2, xy.2)) P) = ent p + ent q := by
    change ent (push e P) = _
    rw [ent_push_equiv, ent_prodDist hp hq]
  rw [h1, h2', h3] at hMI
  linarith

lemma ent_le_ent_conv_right {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    ent q ≤ ent (conv p q) := by
  rw [conv_comm h2]
  exact ent_le_ent_conv_left h2 hq hp

lemma rdist_nonneg {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    0 ≤ rdist p q := by
  unfold rdist
  linarith [ent_le_ent_conv_left h2 hp hq, ent_le_ent_conv_right h2 hp hq]

lemma ent_sub_le_two_rdist {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    ent p - ent q ≤ 2 * rdist p q := by
  unfold rdist
  linarith [ent_le_ent_conv_left h2 hp hq]

lemma ent_conv_three_le {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q r : G → ℝ} (hp : IsDist p) (hq : IsDist q) (hr : IsDist r) :
    ent (conv (conv p q) r) + ent q ≤ ent (conv p q) + ent (conv q r) := by
  let P : (G × G) × G → ℝ := prodDist (prodDist p q) r
  have hP : IsDist P := isDist_prodDist (isDist_prodDist hp hq) hr
  let X : (G × G) × G → G := fun ω => ω.1.1
  let Y : (G × G) × G → G := fun ω => ω.1.2
  let Z : (G × G) × G → G := fun ω => ω.2
  have hsub := submodularity hP (fun ω => X ω + Y ω) (fun ω => Y ω + Z ω)
    (fun ω => X ω + Y ω + Z ω)
  -- Compute each of the 4 entropies in hsub!
  have hW : H P (fun ω => X ω + Y ω + Z ω) = ent (conv (conv p q) r) := by
    unfold H
    have hcomp : (fun ω : (G × G) × G => X ω + Y ω + Z ω) =
        (fun ab : G × G => ab.1 + ab.2) ∘ (fun ω : (G × G) × G => (ω.1.1 + ω.1.2, ω.2)) := rfl
    rw [hcomp, ← push_comp]
    have hpush : push (fun ω : (G × G) × G => (ω.1.1 + ω.1.2, ω.2)) P =
        prodDist (conv p q) r := by
      ext ⟨u, z⟩
      unfold push P prodDist
      let emb : G ↪ (G × G) × G :=
        ⟨fun x => ((x, u + x), z), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1⟩
      have hemb : ∀ x, emb x = ((x, u + x), z) := fun _ => rfl
      have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.1 + ω.1.2, ω.2) = (u, z)) =
          Finset.univ.map emb := by
        ext ⟨⟨x, y⟩, z'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, rfl⟩
          refine ⟨x, ⟨rfl, ?_⟩, rfl⟩
          calc u + x = (x + y) + x := by rw [hxy]
            _ = y + (x + x) := by abel
            _ = y := by rw [h2 x, add_zero]
        · rintro ⟨x', ⟨rfl, rfl⟩, rfl⟩
          refine ⟨?_, rfl⟩
          calc x' + (u + x') = u + (x' + x') := by abel
            _ = u := by rw [h2 x', add_zero]
      rw [hfilt, Finset.sum_map]
      simp only [hemb, ← Finset.sum_mul, conv]
    rw [hpush, ← conv_eq_push h2]
  have hUW : H P (fun ω => (X ω + Y ω, X ω + Y ω + Z ω)) = ent (conv p q) + ent r := by
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.1, ab.1 + ab.2)
        invFun := fun ab => (ab.1, ab.1 + ab.2)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · rfl
          · change a + (a + b) = b; rw [← add_assoc, h2 a, zero_add]
        right_inv := fun ⟨a, b⟩ => by
          ext
          · rfl
          · change a + (a + b) = b; rw [← add_assoc, h2 a, zero_add] }
    have h1 : (fun ω : (G × G) × G => (X ω + Y ω, X ω + Y ω + Z ω)) =
        fun ω => e (X ω + Y ω, Z ω) := rfl
    rw [h1, H_comp_equiv]
    unfold H
    have hpush : push (fun ω : (G × G) × G => (X ω + Y ω, Z ω)) P =
        prodDist (conv p q) r := by
      ext ⟨u, z⟩
      unfold push P prodDist X Y Z
      let emb : G ↪ (G × G) × G :=
        ⟨fun x => ((x, u + x), z), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1⟩
      have hemb : ∀ x, emb x = ((x, u + x), z) := fun _ => rfl
      have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.1 + ω.1.2, ω.2) = (u, z)) =
          Finset.univ.map emb := by
        ext ⟨⟨x, y⟩, z'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, rfl⟩
          refine ⟨x, ⟨rfl, ?_⟩, rfl⟩
          calc u + x = (x + y) + x := by rw [hxy]
            _ = y + (x + x) := by abel
            _ = y := by rw [h2 x, add_zero]
        · rintro ⟨x', ⟨rfl, rfl⟩, rfl⟩
          refine ⟨?_, rfl⟩
          calc x' + (u + x') = u + (x' + x') := by abel
            _ = u := by rw [h2 x', add_zero]
      rw [hfilt, Finset.sum_map]
      simp only [hemb, ← Finset.sum_mul, conv]
    rw [hpush, ent_prodDist (isDist_conv h2 hp hq) hr]
  have hVW : H P (fun ω => (Y ω + Z ω, X ω + Y ω + Z ω)) = ent (conv q r) + ent p := by
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.1, ab.2 + ab.1)
        invFun := fun ab => (ab.1, ab.2 + ab.1)
        left_inv := fun ⟨a, b⟩ => by
          ext
          · rfl
          · change (b + a) + a = b; rw [add_assoc, h2 a, add_zero]
        right_inv := fun ⟨a, b⟩ => by
          ext
          · rfl
          · change (b + a) + a = b; rw [add_assoc, h2 a, add_zero] }
    have h1 : (fun ω : (G × G) × G => (Y ω + Z ω, X ω + Y ω + Z ω)) =
        fun ω => e (Y ω + Z ω, X ω) := by
      ext ω
      · rfl
      · change X ω + Y ω + Z ω = X ω + (Y ω + Z ω); abel
    rw [h1, H_comp_equiv]
    unfold H
    have hpush : push (fun ω : (G × G) × G => (Y ω + Z ω, X ω)) P =
        prodDist (conv q r) p := by
      ext ⟨v, x⟩
      unfold push P prodDist X Y Z
      let emb : G ↪ (G × G) × G :=
        ⟨fun y => ((x, y), v + y), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).2⟩
      have hemb : ∀ y, emb y = ((x, y), v + y) := fun _ => rfl
      have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.2 + ω.2, ω.1.1) = (v, x)) =
          Finset.univ.map emb := by
        ext ⟨⟨x', y⟩, z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
        constructor
        · rintro ⟨hyz, rfl⟩
          refine ⟨y, ⟨rfl, rfl⟩, ?_⟩
          calc v + y = (y + z) + y := by rw [hyz]
            _ = z + (y + y) := by abel
            _ = z := by rw [h2 y, add_zero]
        · rintro ⟨y', ⟨rfl, rfl⟩, rfl⟩
          refine ⟨?_, rfl⟩
          calc y' + (v + y') = v + (y' + y') := by abel
            _ = v := by rw [h2 y', add_zero]
      rw [hfilt, Finset.sum_map]
      simp only [hemb, conv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpush, ent_prodDist (isDist_conv h2 hq hr) hp]
  have hUVW : H P (fun ω => ((X ω + Y ω, Y ω + Z ω), X ω + Y ω + Z ω)) =
      ent p + ent q + ent r := by
    let e : (G × G) × G ≃ (G × G) × G :=
      { toFun := fun ω => ((ω.1.1 + ω.1.2, ω.1.2 + ω.2), ω.1.1 + ω.1.2 + ω.2)
        invFun := fun u => ((u.2 + u.1.2, u.1.1 + u.1.2 + u.2), u.2 + u.1.1)
        left_inv := fun ⟨⟨x, y⟩, z⟩ => by
          ext
          · change (x + y + z) + (y + z) = x
            calc (x + y + z) + (y + z) = x + (y + y) + (z + z) := by abel
              _ = x := by rw [h2 y, h2 z, add_zero, add_zero]
          · change (x + y) + (y + z) + (x + y + z) = y
            calc (x + y) + (y + z) + (x + y + z) = y + (x + x) + (y + y) + (z + z) := by abel
              _ = y := by rw [h2 x, h2 y, h2 z, add_zero, add_zero, add_zero]
          · change (x + y + z) + (x + y) = z
            calc (x + y + z) + (x + y) = z + (x + x) + (y + y) := by abel
              _ = z := by rw [h2 x, h2 y, add_zero, add_zero]
        right_inv := fun ⟨⟨u, v⟩, w⟩ => by
          ext
          · change (w + v) + (u + v + w) = u
            calc (w + v) + (u + v + w) = u + (v + v) + (w + w) := by abel
              _ = u := by rw [h2 v, h2 w, add_zero, add_zero]
          · change (u + v + w) + (w + u) = v
            calc (u + v + w) + (w + u) = v + (u + u) + (w + w) := by abel
              _ = v := by rw [h2 u, h2 w, add_zero, add_zero]
          · change (w + v) + (u + v + w) + (w + u) = w
            calc (w + v) + (u + v + w) + (w + u) = w + (u + u) + (v + v) + (w + w) := by abel
              _ = w := by rw [h2 u, h2 v, h2 w, add_zero, add_zero, add_zero] }
    change ent (push e P) = _
    rw [ent_push_equiv, ent_prodDist (isDist_prodDist hp hq) hr, ent_prodDist hp hq]
  rw [hW, hUW, hVW, hUVW] at hsub
  linarith

lemma conv_assoc {G : Type*} [Fintype G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (p q r : G → ℝ) :
    conv (conv p q) r = conv p (conv q r) := by
  ext z
  unfold conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let e : G ≃ G :=
    { toFun := fun y => x + y
      invFun := fun y => x + y
      left_inv := fun y => by show x + (x + y) = y; rw [← add_assoc, h2 x, zero_add]
      right_inv := fun y => by show x + (x + y) = y; rw [← add_assoc, h2 x, zero_add] }
  rw [← Equiv.sum_comp e (fun w => p x * q (w + x) * r (z + w))]
  refine Finset.sum_congr rfl fun y _ => ?_
  change p x * q ((x + y) + x) * r (z + (x + y)) = p x * (q y * r ((z + x) + y))
  have h1 : (x + y) + x = y := by
    calc (x + y) + x = y + (x + x) := by abel
      _ = y := by rw [h2 x, add_zero]
  have h2' : z + (x + y) = (z + x) + y := by abel
  rw [h1, h2', mul_assoc]

lemma rdist_triangle {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q r : G → ℝ} (hp : IsDist p) (hq : IsDist q) (hr : IsDist r) :
    rdist p r ≤ rdist p q + rdist q r := by
  have h3 := ent_conv_three_le h2 hp hq hr
  have hle : ent (conv p r) ≤ ent (conv (conv p q) r) := by
    have heq : conv (conv p q) r = conv (conv p r) q := by
      rw [conv_assoc h2, conv_comm h2 q r, ← conv_assoc h2]
    rw [heq]
    exact ent_le_ent_conv_left h2 (isDist_conv h2 hp hr) hq
  unfold rdist
  linarith

lemma rdist_conv_right {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q r : G → ℝ} (hp : IsDist p) (hq : IsDist q) (hr : IsDist r) :
    rdist p (conv q r) ≤ rdist p q + (ent (conv q r) - ent q) / 2 := by
  have h3 := ent_conv_three_le h2 hp hq hr
  rw [conv_assoc h2] at h3
  unfold rdist
  linarith

lemma continuous_conv {G : Type*} [Fintype G] [AddCommGroup G] :
    Continuous (fun pq : (G → ℝ) × (G → ℝ) => conv pq.1 pq.2) := by
  refine continuous_pi fun z => ?_
  unfold conv
  refine continuous_finset_sum Finset.univ fun x _ => ?_
  exact ((continuous_apply x).comp continuous_fst).mul
    ((continuous_apply (z + x)).comp continuous_snd)

lemma continuous_rdist {G : Type*} [Fintype G] [AddCommGroup G] :
    Continuous (fun pq : (G → ℝ) × (G → ℝ) => rdist pq.1 pq.2) := by
  unfold rdist
  exact (continuous_ent.comp continuous_conv).sub
    (((continuous_ent.comp continuous_fst).add (continuous_ent.comp continuous_snd)).div_const 2)

/-- Zero-distance characterization: if `d[p; q] = 0`, then `p` has zero Ruzsa distance to the
uniform distribution on its stabilizer subgroup `V`. -/
lemma rdist_eq_zero_subgroup {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q)
    (h0 : rdist p q = 0) :
    ∃ V : Finset G, (0 : G) ∈ V ∧ (∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) ∧
      rdist p (unif V) = 0 := by
  have hle_p := ent_le_ent_conv_left h2 hp hq
  have hle_q := ent_le_ent_conv_right h2 hp hq
  unfold rdist at h0
  have heq_p : ent (conv p q) = ent p := by linarith
  have heq_q : ent (conv p q) = ent q := by linarith
  -- Mutual information of (X + Y) and Y vanishes
  let P := prodDist p q
  have hP : IsDist P := isDist_prodDist hp hq
  have hMI0 : MI P (fun xy : G × G => xy.1 + xy.2) Prod.snd = 0 := by
    unfold MI H
    have h1 : push (fun xy : G × G => xy.1 + xy.2) P = conv p q := (conv_eq_push h2 p q).symm
    have h2' : push Prod.snd P = q := push_snd_prodDist hp
    let e : G × G ≃ G × G :=
      { toFun := fun xy => (xy.1 + xy.2, xy.2)
        invFun := fun xy => (xy.1 + xy.2, xy.2)
        left_inv := fun ⟨x, y⟩ => by
          ext
          · change (x + y) + y = x; rw [add_assoc, h2 y, add_zero]
          · rfl
        right_inv := fun ⟨x, y⟩ => by
          ext
          · change (x + y) + y = x; rw [add_assoc, h2 y, add_zero]
          · rfl }
    have h3 : ent (push (fun xy : G × G => (xy.1 + xy.2, xy.2)) P) = ent p + ent q := by
      change ent (push e P) = _
      rw [ent_push_equiv, ent_prodDist hp hq]
    rw [h1, h2', h3]
    linarith
  have hind := MI_eq_zero_imp hP (fun xy : G × G => xy.1 + xy.2) Prod.snd hMI0
  have hshift : ∀ z y : G, q y ≠ 0 → p (z + y) = conv p q z := by
    intro z y hy
    have h := hind z y
    have h1 : push (fun xy : G × G => xy.1 + xy.2) P z = conv p q z := by
      rw [← conv_eq_push h2]
    have h2' : push Prod.snd P y = q y := congrFun (push_snd_prodDist hp) y
    have h3 : push (fun xy : G × G => (xy.1 + xy.2, xy.2)) P (z, y) = p (z + y) * q y := by
      let e : G × G ≃ G × G :=
        { toFun := fun xy => (xy.1 + xy.2, xy.2)
          invFun := fun xy => (xy.1 + xy.2, xy.2)
          left_inv := fun ⟨x, y'⟩ => by
            ext
            · change (x + y') + y' = x; rw [add_assoc, h2 y', add_zero]
            · rfl
          right_inv := fun ⟨x, y'⟩ => by
            ext
            · change (x + y') + y' = x; rw [add_assoc, h2 y', add_zero]
            · rfl }
      change push e P (z, y) = _
      rw [push_equiv]
      rfl
    rw [h1, h2', h3] at h
    exact mul_right_cancel₀ hy h
  have hex_y : ∃ y₀ : G, q y₀ ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ y : G, q y = 0 := Finset.sum_eq_zero fun y _ => h y
    linarith [hq.2]
  obtain ⟨y₀, hy₀⟩ := hex_y
  let V : Finset G := Finset.univ.filter (fun h : G => ∀ z : G, p (z + h) = p z)
  have hV0 : (0 : G) ∈ V := by simp [V]
  have hVclosed : ∀ a ∈ V, ∀ b ∈ V, a + b ∈ V := by
    intro a ha b hb
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    intro z
    rw [← add_assoc, hb, ha]
  have hVne : V.Nonempty := ⟨0, hV0⟩
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hVne
  -- Support of q lies in y₀ + V, so H(q) ≤ log₂ |V|
  have hq_le : ent q ≤ Real.logb 2 (V.card : ℝ) := by
    let S : Finset G := V.image (fun h => y₀ + h)
    have hScard : S.card = V.card := by
      refine Finset.card_image_of_injective V fun a b hab => add_left_cancel hab
    rw [← hScard]
    refine ent_le_logb_card_supp hq S fun y hy => ?_
    by_contra hqy
    have hmemV : y₀ + y ∈ V := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      intro z
      calc p (z + (y₀ + y)) = p ((z + y₀) + y) := by abel_nf
        _ = conv p q (z + y₀) := hshift (z + y₀) y hqy
        _ = p ((z + y₀) + y₀) := (hshift (z + y₀) y₀ hy₀).symm
        _ = p (z + (y₀ + y₀)) := by abel_nf
        _ = p z := by rw [h2 y₀, add_zero]
    have hmemS : y ∈ S := by
      refine Finset.mem_image.mpr ⟨y₀ + y, hmemV, ?_⟩
      calc y₀ + (y₀ + y) = (y₀ + y₀) + y := by abel
        _ = y := by rw [h2 y₀, zero_add]
    exact hy hmemS
  -- Convolution of p with unif V equals p identically
  have hconv_eq : conv p (unif V) = p := by
    ext z
    unfold conv unif
    have hrew : ∀ x : G, p x * (if z + x ∈ V then (1 : ℝ) / (V.card : ℝ) else 0) =
        if z + x ∈ V then p z / (V.card : ℝ) else 0 := by
      intro x
      split_ifs with hx
      · have hpz : p (z + (z + x)) = p z := (Finset.mem_filter.mp hx).2 z
        have hzx : z + (z + x) = x := by rw [← add_assoc, h2 z, zero_add]
        rw [hzx] at hpz
        rw [hpz, mul_one_div]
      · simp
    simp_rw [hrew, ← Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun x : G => z + x ∈ V)).card = V.card := by
      refine Finset.card_bij (fun x _ => z + x) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact add_left_cancel h
      · intro h hh
        refine ⟨z + h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [← add_assoc, h2 z, zero_add]; exact hh
        · rw [← add_assoc, h2 z, zero_add]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hVpos.ne']
  -- Combine to get ent p = log₂ |V| and rdist p (unif V) = 0
  have hp_ge : Real.logb 2 (V.card : ℝ) ≤ ent p := by
    rw [← ent_unif hVne, ← hconv_eq]
    exact ent_le_ent_conv_right h2 hp (isDist_unif hVne)
  refine ⟨V, hV0, hVclosed, ?_⟩
  unfold rdist
  rw [hconv_eq, ent_unif hVne]
  linarith


/-! ### Section 4: Conditional Ruzsa distance and Entropic Balog–Szemerédi–Gowers -/

lemma ent_push_injective {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (p : α → ℝ) :
    ent (push f p) = ent p := by
  unfold ent
  rw [sum_push_mul f p (fun b => Real.logb 2 (1 / push f p b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpush : push f p (f a) = p a := by
    unfold push
    have hfilt : Finset.univ.filter (fun x : α => f x = f a) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hf h, fun h => h ▸ rfl⟩
    rw [hfilt, Finset.sum_singleton]
  rw [hpush]

lemma H_comp_injective {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : Ω → ℝ) (X : Ω → α) {f : α → β}
    (hf : Function.Injective f) :
    H P (fun ω => f (X ω)) = H P X := by
  unfold H
  rw [show (fun ω => f (X ω)) = f ∘ X from rfl, ← push_comp, ent_push_injective hf]

lemma push_prod_map {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂]
    (f : α₁ → β₁) (g : α₂ → β₂) (p : α₁ → ℝ) (q : α₂ → ℝ) :
    push (fun xy : α₁ × α₂ => (f xy.1, g xy.2)) (prodDist p q) =
      prodDist (push f p) (push g q) := by
  ext ⟨b₁, b₂⟩
  unfold push prodDist
  have hfilt : Finset.univ.filter (fun xy : α₁ × α₂ => (f xy.1, g xy.2) = (b₁, b₂)) =
      (Finset.univ.filter (fun x : α₁ => f x = b₁)) ×ˢ
      (Finset.univ.filter (fun y : α₂ => g y = b₂)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.mk.injEq]
  rw [hfilt, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma push_condLaw {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (f : α → β) (z : γ) :
    push f (condLaw P X Z z) = condLaw P (fun ω => f (X ω)) Z z := by
  ext b
  unfold push condLaw
  rw [← Finset.sum_div]
  congr 1
  have hcomp := congrFun (push_comp (fun xz : α × γ => (f xz.1, xz.2))
    (fun ω => (X ω, Z ω)) P) (b, z)
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  unfold push
  have hfilt : Finset.univ.filter (fun xz : α × γ => (f xz.1, xz.2) = (b, z)) =
      (Finset.univ.filter (fun a : α => f a = b)).map
        ⟨fun a : α => (a, z), fun a₁ a₂ h => (Prod.mk.inj h).1⟩ := by
    ext ⟨a', z'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h
      have h1 : f a' = b := (Prod.mk.inj h).1
      have h2 : z' = z := (Prod.mk.inj h).2
      subst h2
      exact ⟨a', h1, rfl⟩
    · rintro ⟨a, h1, h2⟩
      have h3 : a = a' := (Prod.mk.inj h2).1
      have h4 : z = z' := (Prod.mk.inj h2).2
      subst h3 h4
      rw [h1]
  rw [hfilt, Finset.sum_map]
  rfl

lemma push_comp_equiv_apply {Ω γ₁ γ₂ : Type*} [Fintype Ω] [DecidableEq γ₁] [DecidableEq γ₂]
    (P : Ω → ℝ) (Z : Ω → γ₁) (e : γ₁ ≃ γ₂) (z : γ₁) :
    push (fun ω => e (Z ω)) P (e z) = push Z P z := by
  unfold push
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.injective.eq_iff

lemma condLaw_comp_equiv {Ω α γ₁ γ₂ : Type*} [Fintype Ω] [DecidableEq α]
    [DecidableEq γ₁] [DecidableEq γ₂]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ₁) (e : γ₁ ≃ γ₂) (z : γ₁) :
    condLaw P X (fun ω => e (Z ω)) (e z) = condLaw P X Z z := by
  ext a
  unfold condLaw
  rw [push_comp_equiv_apply]
  congr 1
  unfold push
  congr 1
  ext ω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, e.injective.eq_iff]

lemma Hc_comp_equiv {Ω α γ₁ γ₂ : Type*} [Fintype Ω] [Fintype α] [Fintype γ₁] [Fintype γ₂]
    [DecidableEq α] [DecidableEq γ₁] [DecidableEq γ₂]
    (P : Ω → ℝ) (X : Ω → α) (Z : Ω → γ₁) (e : γ₁ ≃ γ₂) :
    Hc P X (fun ω => e (Z ω)) = Hc P X Z := by
  unfold Hc
  have h1 : H P (fun ω => (X ω, e (Z ω))) = H P (fun ω => (X ω, Z ω)) := by
    let e' : α × γ₁ ≃ α × γ₂ := Equiv.prodCongr (Equiv.refl α) e
    exact H_comp_equiv P (fun ω => (X ω, Z ω)) e'
  rw [h1, H_comp_equiv P Z e]

lemma Hc_comp_equiv_left {Ω α₁ α₂ γ : Type*} [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype γ]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α₁) (Z : Ω → γ) (e : α₁ ≃ α₂) :
    Hc P (fun ω => e (X ω)) Z = Hc P X Z := by
  unfold Hc
  let e' : α₁ × γ ≃ α₂ × γ := Equiv.prodCongr e (Equiv.refl γ)
  rw [show (fun ω => (e (X ω), Z ω)) = fun ω => e' (X ω, Z ω) from rfl, H_comp_equiv]

lemma MIc_comm {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    MIc P X Y Z = MIc P Y X Z := by
  unfold MIc
  have hswap : Hc P (fun ω => (X ω, Y ω)) Z = Hc P (fun ω => (Y ω, X ω)) Z := by
    exact (Hc_comp_equiv_left P (fun ω => (X ω, Y ω)) Z (Equiv.prodComm α β)).symm
  rw [hswap]
  ring

lemma Hc_pair_eq_sub_MIc {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    Hc P X (fun ω => (Y ω, Z ω)) = Hc P X Z - MIc P X Y Z := by
  unfold MIc Hc
  have hassoc : H P (fun ω => (X ω, (Y ω, Z ω))) = H P (fun ω => ((X ω, Y ω), Z ω)) :=
    H_comp_equiv P (fun ω => ((X ω, Y ω), Z ω)) (Equiv.prodAssoc α β γ)
  rw [hassoc]
  ring

lemma H_push_equiv_dom {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [DecidableEq Ω₂] [DecidableEq α]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → ℝ) (X : Ω₂ → α) :
    H (push e P) X = H P (fun ω => X (e ω)) := by
  unfold H
  rw [push_comp]
  rfl

lemma Hc_push_equiv_dom {Ω₁ Ω₂ α γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype γ]
    [DecidableEq Ω₂] [DecidableEq α] [DecidableEq γ]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → ℝ) (X : Ω₂ → α) (Z : Ω₂ → γ) :
    Hc (push e P) X Z = Hc P (fun ω => X (e ω)) (fun ω => Z (e ω)) := by
  unfold Hc
  rw [H_push_equiv_dom, H_push_equiv_dom]

lemma MIc_push_equiv_dom {Ω₁ Ω₂ α β γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [Fintype β] [Fintype γ] [DecidableEq Ω₂] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → ℝ) (X : Ω₂ → α) (Y : Ω₂ → β) (Z : Ω₂ → γ) :
    MIc (push e P) X Y Z = MIc P (fun ω => X (e ω)) (fun ω => Y (e ω)) (fun ω => Z (e ω)) := by
  unfold MIc
  rw [Hc_push_equiv_dom, Hc_push_equiv_dom, Hc_push_equiv_dom]

/-- Average Ruzsa distance between a fixed distribution `p` and `Y | Z`. -/
noncomputable def rdistCondL {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (p : G → ℝ) (P : Ω → ℝ) (Y : Ω → G) (Z : Ω → γ) : ℝ :=
  ∑ z : γ, push Z P z * rdist p (condLaw P Y Z z)

/-- Conditional Ruzsa distance `d[X | Z; Y | Z]`. -/
noncomputable def crdist {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (P : Ω → ℝ) (X Y : Ω → G) (Z : Ω → γ) : ℝ :=
  ∑ z : γ, push Z P z * rdist (condLaw P X Z z) (condLaw P Y Z z)

lemma rdistCondL_comp_equiv {Ω G γ₁ γ₂ : Type*} [Fintype Ω] [Fintype G] [Fintype γ₁]
    [Fintype γ₂] [DecidableEq G] [DecidableEq γ₁] [DecidableEq γ₂] [AddCommGroup G]
    (p : G → ℝ) (P : Ω → ℝ) (Y : Ω → G) (Z : Ω → γ₁) (e : γ₁ ≃ γ₂) :
    rdistCondL p P Y (fun ω => e (Z ω)) = rdistCondL p P Y Z := by
  unfold rdistCondL
  rw [← Equiv.sum_comp e (fun z₂ => push (fun ω => e (Z ω)) P z₂ *
    rdist p (condLaw P Y (fun ω => e (Z ω)) z₂))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [push_comp_equiv_apply, condLaw_comp_equiv]

lemma crdist_comp_equiv {Ω G γ₁ γ₂ : Type*} [Fintype Ω] [Fintype G] [Fintype γ₁]
    [Fintype γ₂] [DecidableEq G] [DecidableEq γ₁] [DecidableEq γ₂] [AddCommGroup G]
    (P : Ω → ℝ) (X Y : Ω → G) (Z : Ω → γ₁) (e : γ₁ ≃ γ₂) :
    crdist P X Y (fun ω => e (Z ω)) = crdist P X Y Z := by
  unfold crdist
  rw [← Equiv.sum_comp e (fun z₂ => push (fun ω => e (Z ω)) P z₂ *
    rdist (condLaw P X (fun ω => e (Z ω)) z₂) (condLaw P Y (fun ω => e (Z ω)) z₂))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [push_comp_equiv_apply, condLaw_comp_equiv, condLaw_comp_equiv]

lemma crdist_comm {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) (P : Ω → ℝ) (X Y : Ω → G) (Z : Ω → γ) :
    crdist P X Y Z = crdist P Y X Z := by
  unfold crdist
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [rdist_comm h2]

lemma rdistCondL_push_equiv_dom {Ω₁ Ω₂ G γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype G]
    [Fintype γ] [DecidableEq Ω₂] [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (e : Ω₁ ≃ Ω₂) (p : G → ℝ) (P : Ω₁ → ℝ) (Y : Ω₂ → G) (Z : Ω₂ → γ) :
    rdistCondL p (push e P) Y Z = rdistCondL p P (fun ω => Y (e ω)) (fun ω => Z (e ω)) := by
  unfold rdistCondL condLaw
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : push Z (push e P) = push (fun ω => Z (e ω)) P := push_comp Z e P
  have h2' : push (fun ω => (Y ω, Z ω)) (push e P) =
      push (fun ω => (Y (e ω), Z (e ω))) P := push_comp (fun ω => (Y ω, Z ω)) e P
  rw [h1, h2']

lemma crdist_push_equiv_dom {Ω₁ Ω₂ G γ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype G]
    [Fintype γ] [DecidableEq Ω₂] [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (e : Ω₁ ≃ Ω₂) (P : Ω₁ → ℝ) (X Y : Ω₂ → G) (Z : Ω₂ → γ) :
    crdist (push e P) X Y Z =
      crdist P (fun ω => X (e ω)) (fun ω => Y (e ω)) (fun ω => Z (e ω)) := by
  unfold crdist condLaw
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : push Z (push e P) = push (fun ω => Z (e ω)) P := push_comp Z e P
  have h2' : push (fun ω => (X ω, Z ω)) (push e P) =
      push (fun ω => (X (e ω), Z (e ω))) P := push_comp (fun ω => (X ω, Z ω)) e P
  have h3' : push (fun ω => (Y ω, Z ω)) (push e P) =
      push (fun ω => (Y (e ω), Z (e ω))) P := push_comp (fun ω => (Y ω, Z ω)) e P
  rw [h1, h2', h3']

/-- Conditioning bound: `d[p; Y | Z] ≤ d[p; Y] + (H(Y) - H(Y | Z)) / 2`. -/
lemma rdistCondL_le {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p : G → ℝ} (hp : IsDist p) {P : Ω → ℝ} (hP : IsDist P)
    (Y : Ω → G) (Z : Ω → γ) :
    rdistCondL p P Y Z ≤ rdist p (push Y P) + (H P Y - Hc P Y Z) / 2 := by
  classical
  have hZ := isDist_push Z hP
  let Q : G × Ω → ℝ := prodDist p P
  have hQ : IsDist Q := isDist_prodDist hp hP
  let W : G × Ω → G := fun xω => xω.1 + Y xω.2
  let Z' : G × Ω → γ := fun xω => Z xω.2
  have hpushZ' : push Z' Q = push Z P := by
    change push (Z ∘ Prod.snd) (prodDist p P) = _
    rw [← push_comp, push_snd_prodDist hp]
  have hpushW : push W Q = conv p (push Y P) := by
    have h1 : push (fun xω : G × Ω => (xω.1, Y xω.2)) Q = prodDist p (push Y P) := by
      have h := push_prod_map id Y p P
      rw [push_id] at h
      exact h
    rw [conv_eq_push h2, ← h1, push_comp]
    rfl
  have hcondW : ∀ z : γ, push Z P z ≠ 0 →
      condLaw Q W Z' z = conv p (condLaw P Y Z z) := by
    intro z _
    ext u
    unfold condLaw conv
    rw [hpushZ']
    have hnum : push (fun xω : G × Ω => (W xω, Z' xω)) Q (u, z) =
        ∑ x : G, p x * push (fun ω => (Y ω, Z ω)) P (u + x, z) := by
      unfold push Q prodDist W Z'
      simp_rw [Finset.mul_sum]
      let emb : G → Ω ↪ G × Ω := fun x => ⟨fun ω => (x, ω), by intro _ _ h; exact (Prod.mk.inj h).2⟩
      have hemb : ∀ x ω, emb x ω = (x, ω) := fun _ _ => rfl
      have hfilt : Finset.univ.filter (fun xω : G × Ω => (xω.1 + Y xω.2, Z xω.2) = (u, z)) =
          (Finset.univ : Finset G).biUnion fun x =>
            (Finset.univ.filter (fun ω : Ω => (Y ω, Z ω) = (u + x, z))).map (emb x) := by
        ext ⟨x, ω⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, hemb, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, hz⟩
          refine ⟨x, ω, ⟨?_, hz⟩, rfl, rfl⟩
          calc Y ω = (x + x) + Y ω := by rw [h2 x, zero_add]
            _ = (x + Y ω) + x := by abel
            _ = u + x := by rw [hxy]
        · rintro ⟨x', ω', ⟨hy, hz⟩, rfl, rfl⟩
          refine ⟨?_, hz⟩
          rw [hy]
          calc x' + (u + x') = u + (x' + x') := by abel
            _ = u := by rw [h2 x', add_zero]
      rw [hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_map]
        rfl
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        rcases Finset.mem_map.mp ha₁ with ⟨ω₁, _, h₁⟩
        rcases Finset.mem_map.mp ha₂ with ⟨ω₂, _, h₂⟩
        rw [hemb] at h₁ h₂
        exact hne (Prod.mk.inj (h₁.trans h₂.symm)).1
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    ring
  have hHc_eq : Hc Q W Z' = ∑ z : γ, push Z P z * ent (conv p (condLaw P Y Z z)) := by
    rw [Hc_eq_sum hQ W Z', hpushZ']
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz0 : push Z P z = 0
    · simp [hz0]
    · rw [hcondW z hz0]
  have hle : Hc Q W Z' ≤ H Q W := Hc_le hQ W Z'
  have hHW : H Q W = ent (conv p (push Y P)) := by unfold H; rw [hpushW]
  rw [hHc_eq, hHW] at hle
  unfold rdistCondL rdist H
  have hsplit : ∑ z : γ, push Z P z *
      (ent (conv p (condLaw P Y Z z)) - (ent p + ent (condLaw P Y Z z)) / 2) =
      (∑ z : γ, push Z P z * ent (conv p (condLaw P Y Z z))) -
      ent p / 2 - Hc P Y Z / 2 := by
    have hterm : ∀ z : γ, push Z P z *
        (ent (conv p (condLaw P Y Z z)) - (ent p + ent (condLaw P Y Z z)) / 2) =
        push Z P z * ent (conv p (condLaw P Y Z z)) -
        push Z P z * (ent p / 2) -
        (push Z P z * ent (condLaw P Y Z z)) / 2 := fun z => by ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hZ.2, one_mul,
      ← Finset.sum_div, ← Hc_eq_sum hP Y Z]
  rw [hsplit]
  linarith

lemma Hc_prodDist_fst {α β G γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype G]
    [Fintype γ₁] [Fintype γ₂] [DecidableEq G] [DecidableEq γ₁] [DecidableEq γ₂]
    {μ : α → ℝ} {ν : β → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    (X : α → G) (U : α → γ₁) (V : β → γ₂) :
    Hc (prodDist μ ν) (fun ab : α × β => X ab.1) (fun ab : α × β => (U ab.1, V ab.2)) =
      Hc μ X U := by
  unfold Hc H
  have h1 : push (fun ab : α × β => (U ab.1, V ab.2)) (prodDist μ ν) =
      prodDist (push U μ) (push V ν) := push_prod_map U V μ ν
  have h2' : ent (push (fun ab : α × β => (X ab.1, (U ab.1, V ab.2))) (prodDist μ ν)) =
      ent (push (fun a : α => (X a, U a)) μ) + ent (push V ν) := by
    let e : (G × γ₁) × γ₂ ≃ G × (γ₁ × γ₂) := Equiv.prodAssoc G γ₁ γ₂
    have heq : (fun ab : α × β => (X ab.1, (U ab.1, V ab.2))) =
        e ∘ fun ab : α × β => ((X ab.1, U ab.1), V ab.2) := rfl
    rw [heq, ← push_comp, ent_push_equiv, push_prod_map (fun a => (X a, U a)) V μ ν,
      ent_prodDist (isDist_push _ hμ) (isDist_push _ hν)]
  rw [h1, h2', ent_prodDist (isDist_push _ hμ) (isDist_push _ hν)]
  ring

lemma Hc_prodDist_snd {α β G γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype G]
    [Fintype γ₁] [Fintype γ₂] [DecidableEq G] [DecidableEq γ₁] [DecidableEq γ₂]
    {μ : α → ℝ} {ν : β → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    (Y : β → G) (U : α → γ₁) (V : β → γ₂) :
    Hc (prodDist μ ν) (fun ab : α × β => Y ab.2) (fun ab : α × β => (U ab.1, V ab.2)) =
      Hc ν Y V := by
  unfold Hc H
  have h1 : push (fun ab : α × β => (U ab.1, V ab.2)) (prodDist μ ν) =
      prodDist (push U μ) (push V ν) := push_prod_map U V μ ν
  have h2' : ent (push (fun ab : α × β => (Y ab.2, (U ab.1, V ab.2))) (prodDist μ ν)) =
      ent (push U μ) + ent (push (fun b : β => (Y b, V b)) ν) := by
    let e : γ₁ × (G × γ₂) ≃ G × (γ₁ × γ₂) :=
      { toFun := fun x => (x.2.1, (x.1, x.2.2))
        invFun := fun x => (x.2.1, (x.1, x.2.2))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have heq : (fun ab : α × β => (Y ab.2, (U ab.1, V ab.2))) =
        e ∘ fun ab : α × β => (U ab.1, (Y ab.2, V ab.2)) := rfl
    rw [heq, ← push_comp, ent_push_equiv, push_prod_map U (fun b => (Y b, V b)) μ ν,
      ent_prodDist (isDist_push _ hμ) (isDist_push _ hν)]
  rw [h1, h2', ent_prodDist (isDist_push _ hμ) (isDist_push _ hν)]
  ring

/-- Conditional Ruzsa distance for conditionally independent blocks on a product space. -/
lemma crdist_prodDist {α β G γ₁ γ₂ : Type*} [Fintype α] [Fintype β] [Fintype G]
    [Fintype γ₁] [Fintype γ₂] [DecidableEq G] [DecidableEq γ₁] [DecidableEq γ₂] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {μ : α → ℝ} {ν : β → ℝ} (hμ : IsDist μ) (hν : IsDist ν)
    (X : α → G) (Y : β → G) (U : α → γ₁) (V : β → γ₂) :
    crdist (prodDist μ ν) (fun ab => X ab.1) (fun ab => Y ab.2) (fun ab => (U ab.1, V ab.2)) =
      Hc (prodDist μ ν) (fun ab => X ab.1 + Y ab.2) (fun ab => (U ab.1, V ab.2)) -
        (Hc μ X U + Hc ν Y V) / 2 := by
  classical
  let P := prodDist μ ν
  have hP : IsDist P := isDist_prodDist hμ hν
  let X' : α × β → G := fun ab => X ab.1
  let Y' : α × β → G := fun ab => Y ab.2
  let Z : α × β → γ₁ × γ₂ := fun ab => (U ab.1, V ab.2)
  have hpushZ : push Z P = prodDist (push U μ) (push V ν) := push_prod_map U V μ ν
  have hcondX : ∀ u v, push Z P (u, v) ≠ 0 → condLaw P X' Z (u, v) = condLaw μ X U u := by
    intro u v huv
    rw [hpushZ] at huv
    have hv : push V ν v ≠ 0 := right_ne_zero_of_mul huv
    ext x
    unfold condLaw
    rw [hpushZ]
    have hnum : push (fun ab : α × β => (X' ab, Z ab)) P (x, (u, v)) =
        push (fun a : α => (X a, U a)) μ (x, u) * push V ν v := by
      let e : (G × γ₁) × γ₂ ≃ G × (γ₁ × γ₂) := Equiv.prodAssoc G γ₁ γ₂
      have heq : (fun ab : α × β => (X' ab, Z ab)) =
          e ∘ fun ab : α × β => ((X ab.1, U ab.1), V ab.2) := rfl
      rw [heq, ← push_comp, push_equiv, push_prod_map (fun a => (X a, U a)) V μ ν]
      rfl
    rw [hnum]
    unfold prodDist
    rw [mul_div_mul_right _ _ hv]
  have hcondY : ∀ u v, push Z P (u, v) ≠ 0 → condLaw P Y' Z (u, v) = condLaw ν Y V v := by
    intro u v huv
    rw [hpushZ] at huv
    have hu : push U μ u ≠ 0 := left_ne_zero_of_mul huv
    ext y
    unfold condLaw
    rw [hpushZ]
    have hnum : push (fun ab : α × β => (Y' ab, Z ab)) P (y, (u, v)) =
        push U μ u * push (fun b : β => (Y b, V b)) ν (y, v) := by
      let e : γ₁ × (G × γ₂) ≃ G × (γ₁ × γ₂) :=
        { toFun := fun t => (t.2.1, (t.1, t.2.2))
          invFun := fun t => (t.2.1, (t.1, t.2.2))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      have heq : (fun ab : α × β => (Y' ab, Z ab)) =
          e ∘ fun ab : α × β => (U ab.1, (Y ab.2, V ab.2)) := rfl
      rw [heq, ← push_comp, push_equiv, push_prod_map U (fun b => (Y b, V b)) μ ν]
      rfl
    rw [hnum]
    unfold prodDist
    rw [mul_div_mul_left _ _ hu]
  have hcondSum : ∀ u v, push Z P (u, v) ≠ 0 →
      conv (condLaw P X' Z (u, v)) (condLaw P Y' Z (u, v)) =
        condLaw P (fun ab => X' ab + Y' ab) Z (u, v) := by
    intro u v huv
    rw [hcondX u v huv, hcondY u v huv]
    ext w
    unfold conv condLaw
    rw [hpushZ]
    have hnum : push (fun ab : α × β => (X' ab + Y' ab, Z ab)) P (w, (u, v)) =
        ∑ x : G, push (fun a : α => (X a, U a)) μ (x, u) *
          push (fun b : β => (Y b, V b)) ν (w + x, v) := by
      unfold push P prodDist X' Y' Z
      have hfilt : Finset.univ.filter (fun ab : α × β => (X ab.1 + Y ab.2, (U ab.1, V ab.2)) = (w, (u, v))) =
          (Finset.univ : Finset G).biUnion fun x =>
            (Finset.univ.filter (fun a : α => (X a, U a) = (x, u))) ×ˢ
            (Finset.univ.filter (fun b : β => (Y b, V b) = (w + x, v))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨hxy, hu, hv⟩
          refine ⟨X a, ⟨rfl, hu⟩, ?_, hv⟩
          calc Y b = (X a + X a) + Y b := by rw [h2 (X a), zero_add]
            _ = (X a + Y b) + X a := by abel
            _ = w + X a := by rw [hxy]
        · rintro ⟨x, ⟨hx, hu⟩, hy, hv⟩
          refine ⟨?_, hu, hv⟩
          rw [hx, hy]
          calc x + (w + x) = w + (x + x) := by abel
            _ = w := by rw [h2 x, add_zero]
      rw [hfilt, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      · intro x₁ _ x₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h₁ h₂
        have hx₁ : X a = x₁ := (Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2).1
        have hx₂ : X a = x₂ := (Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2).1
        exact hne (hx₁.symm.trans hx₂)
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold prodDist
    ring
  unfold crdist
  change ∑ uv : γ₁ × γ₂, push Z P uv * rdist (condLaw P X' Z uv) (condLaw P Y' Z uv) = _
  have hterm : ∀ uv : γ₁ × γ₂,
      push Z P uv * rdist (condLaw P X' Z uv) (condLaw P Y' Z uv) =
      push Z P uv * ent (condLaw P (fun ab => X' ab + Y' ab) Z uv) -
      (push Z P uv * ent (condLaw P X' Z uv)) / 2 -
      (push Z P uv * ent (condLaw P Y' Z uv)) / 2 := by
    rintro ⟨u, v⟩
    by_cases huv : push Z P (u, v) = 0
    · simp [huv]
    · unfold rdist
      rw [hcondSum u v huv]
      ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Hc_eq_sum hP (fun ab => X' ab + Y' ab) Z, ← Hc_eq_sum hP X' Z, ← Hc_eq_sum hP Y' Z,
    Hc_prodDist_fst hμ hν X U V, Hc_prodDist_snd hμ hν Y U V]
  ring

/-- Entropic Balog–Szemerédi–Gowers inequality for any joint distribution on `G × G`. -/
lemma entropic_bsg {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {Q : G × G → ℝ} (hQ : IsDist Q) :
    crdist Q Prod.fst Prod.snd (fun ab : G × G => ab.1 + ab.2) ≤
      3 * MI Q Prod.fst Prod.snd + 2 * H Q (fun ab : G × G => ab.1 + ab.2) -
        H Q Prod.fst - H Q Prod.snd := by
  let A : G × G → G := Prod.fst
  let B : G × G → G := Prod.snd
  let C : G × G → G := fun ab => ab.1 + ab.2
  let pC : G → ℝ := push C Q
  have hpC : IsDist pC := isDist_push C hQ
  have hQ_ac : ∀ a c : G, push (fun ab : G × G => (A ab, C ab)) Q (a, c) = Q (a, a + c) := by
    intro a c
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.1, ab.1 + ab.2)
        invFun := fun ac => (ac.1, ac.1 + ac.2)
        left_inv := fun ⟨a', b'⟩ => by
          ext; · rfl
          · change a' + (a' + b') = b'; rw [← add_assoc, h2 a', zero_add]
        right_inv := fun ⟨a', c'⟩ => by
          ext; · rfl
          · change a' + (a' + c') = c'; rw [← add_assoc, h2 a', zero_add] }
    change push e Q (a, c) = Q (a, a + c)
    rw [push_equiv]
    rfl
  have hQ_bc : ∀ b c : G, push (fun ab : G × G => (B ab, C ab)) Q (b, c) = Q (b + c, b) := by
    intro b c
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.2, ab.1 + ab.2)
        invFun := fun bc => (bc.1 + bc.2, bc.1)
        left_inv := fun ⟨a', b'⟩ => by
          ext
          · change b' + (a' + b') = a'
            calc b' + (a' + b') = a' + (b' + b') := by abel
              _ = a' := by rw [h2 b', add_zero]
          · rfl
        right_inv := fun ⟨b', c'⟩ => by
          ext
          · rfl
          · change (b' + c') + b' = c'
            calc (b' + c') + b' = c' + (b' + b') := by abel
              _ = c' := by rw [h2 b', add_zero] }
    change push e Q (b, c) = Q (b + c, b)
    rw [push_equiv]
    rfl
  have hsum_ac : ∀ c : G, ∑ a : G, Q (a, a + c) = pC c := by
    intro c
    have h := sum_push_pair_snd Q A C c
    simp_rw [hQ_ac] at h
    exact h
  have hAC_ent : H Q (fun ab => (A ab, C ab)) = ent Q := by
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.1, ab.1 + ab.2)
        invFun := fun ac => (ac.1, ac.1 + ac.2)
        left_inv := fun ⟨a', b'⟩ => by
          ext; · rfl
          · change a' + (a' + b') = b'; rw [← add_assoc, h2 a', zero_add]
        right_inv := fun ⟨a', c'⟩ => by
          ext; · rfl
          · change a' + (a' + c') = c'; rw [← add_assoc, h2 a', zero_add] }
    change ent (push e Q) = ent Q
    exact ent_push_equiv e Q
  have hBC_ent : H Q (fun ab => (B ab, C ab)) = ent Q := by
    let e : G × G ≃ G × G :=
      { toFun := fun ab => (ab.2, ab.1 + ab.2)
        invFun := fun bc => (bc.1 + bc.2, bc.1)
        left_inv := fun ⟨a', b'⟩ => by
          ext
          · change b' + (a' + b') = a'
            calc b' + (a' + b') = a' + (b' + b') := by abel
              _ = a' := by rw [h2 b', add_zero]
          · rfl
        right_inv := fun ⟨b', c'⟩ => by
          ext
          · rfl
          · change (b' + c') + b' = c'
            calc (b' + c') + b' = c' + (b' + b') := by abel
              _ = c' := by rw [h2 b', add_zero] }
    change ent (push e Q) = ent Q
    exact ent_push_equiv e Q
  -- Construct conditionally independent coupling Q₂ of (A₁, A₂, C)
  let Q₂ : (G × G) × G → ℝ := fun ω =>
    if pC ω.2 = 0 then 0 else Q (ω.1.1, ω.1.1 + ω.2) * Q (ω.1.2, ω.1.2 + ω.2) / pC ω.2
  have hQ₂ : IsDist Q₂ := by
    refine ⟨fun ⟨⟨a₁, a₂⟩, c⟩ => ?_, ?_⟩
    · dsimp only [Q₂]
      split_ifs
      · exact le_refl 0
      · exact div_nonneg (mul_nonneg (hQ.1 _) (hQ.1 _)) (hpC.1 c)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ c : G, ∑ aa : G × G, Q₂ (aa, c) = pC c := by
        intro c
        dsimp only [Q₂]
        by_cases hc : pC c = 0
        · simp [hc]
        · simp only [if_neg hc, Fintype.sum_prod_type, ← Finset.sum_div]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_ac c]
          exact mul_div_cancel_right₀ (pC c) hc
      simp_rw [hinner]
      exact hpC.2
  let A₁ : (G × G) × G → G := fun ω => ω.1.1
  let A₂ : (G × G) × G → G := fun ω => ω.1.2
  let C₂ : (G × G) × G → G := fun ω => ω.2
  let B₁ : (G × G) × G → G := fun ω => ω.1.1 + ω.2
  let B₂ : (G × G) × G → G := fun ω => ω.1.2 + ω.2
  -- Pushforward of C₂ is pC
  have hpushC₂ : push C₂ Q₂ = pC := by
    ext c
    unfold push C₂
    let emb : G × G ↪ (G × G) × G := ⟨fun aa => (aa, c), by intro _ _ h; exact (Prod.mk.inj h).1⟩
    have hemb : ∀ aa : G × G, emb aa = (aa, c) := fun _ => rfl
    have hfilt : Finset.univ.filter (fun ω : (G × G) × G => ω.2 = c) = Finset.univ.map emb := by
      ext ⟨aa, c'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb,
        Prod.mk.injEq, exists_eq_left]
      exact eq_comm
    rw [hfilt, Finset.sum_map]
    simp only [hemb, Q₂]
    by_cases hc : pC c = 0
    · simp [hc]
    · simp only [if_neg hc, Fintype.sum_prod_type, ← Finset.sum_div]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_ac c]
      exact mul_div_cancel_right₀ (pC c) hc
  -- Pushforward of (A₁, B₁) is Q, and pushforward of (A₂, B₂) is Q
  have hpushA₁B₁ : push (fun ω => (A₁ ω, B₁ ω)) Q₂ = Q := by
    ext ⟨a, b⟩
    unfold push A₁ B₁
    let emb : G ↪ (G × G) × G :=
      ⟨fun a₂ => ((a, a₂), a + b), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).2⟩
    have hemb : ∀ a₂ : G, emb a₂ = ((a, a₂), a + b) := fun _ => rfl
    have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.1, ω.1.1 + ω.2) = (a, b)) =
        Finset.univ.map emb := by
      ext ⟨⟨a₁, a₂⟩, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hab⟩
        refine ⟨a₂, ⟨rfl, rfl⟩, ?_⟩
        calc a₁ + b = a₁ + (a₁ + c) := by rw [hab]
          _ = c := by rw [← add_assoc, h2 a₁, zero_add]
      · rintro ⟨a₂', ⟨rfl, rfl⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        rw [← add_assoc, h2 a, zero_add]
    rw [hfilt, Finset.sum_map]
    simp only [hemb, Q₂]
    have hab_simp : a + (a + b) = b := by rw [← add_assoc, h2 a, zero_add]
    by_cases hc : pC (a + b) = 0
    · simp only [if_pos hc, Finset.sum_const_zero]
      have hle : Q (a, b) ≤ pC (a + b) := by
        rw [← hsum_ac (a + b)]
        have hmem : Q (a, a + (a + b)) ≤ ∑ x : G, Q (x, x + (a + b)) :=
          Finset.single_le_sum (f := fun x => Q (x, x + (a + b)))
            (fun x _ => hQ.1 _) (Finset.mem_univ a)
        rwa [hab_simp] at hmem
      linarith [hQ.1 (a, b)]
    · simp only [if_neg hc, hab_simp, ← Finset.sum_div, ← Finset.mul_sum, hsum_ac (a + b)]
      exact mul_div_cancel_right₀ (Q (a, b)) hc
  have hpushA₂B₂ : push (fun ω => (A₂ ω, B₂ ω)) Q₂ = Q := by
    ext ⟨a, b⟩
    unfold push A₂ B₂
    let emb : G ↪ (G × G) × G :=
      ⟨fun a₁ => ((a₁, a), a + b), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1⟩
    have hemb : ∀ a₁ : G, emb a₁ = ((a₁, a), a + b) := fun _ => rfl
    have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.2, ω.1.2 + ω.2) = (a, b)) =
        Finset.univ.map emb := by
      ext ⟨⟨a₁, a₂⟩, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hab⟩
        refine ⟨a₁, ⟨rfl, rfl⟩, ?_⟩
        calc a₂ + b = a₂ + (a₂ + c) := by rw [hab]
          _ = c := by rw [← add_assoc, h2 a₂, zero_add]
      · rintro ⟨a₁', ⟨rfl, rfl⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        rw [← add_assoc, h2 a, zero_add]
    rw [hfilt, Finset.sum_map]
    simp only [hemb, Q₂]
    have hab_simp : a + (a + b) = b := by rw [← add_assoc, h2 a, zero_add]
    by_cases hc : pC (a + b) = 0
    · simp only [if_pos hc, Finset.sum_const_zero]
      have hle : Q (a, b) ≤ pC (a + b) := by
        rw [← hsum_ac (a + b)]
        have hmem : Q (a, a + (a + b)) ≤ ∑ x : G, Q (x, x + (a + b)) :=
          Finset.single_le_sum (f := fun x => Q (x, x + (a + b)))
            (fun x _ => hQ.1 _) (Finset.mem_univ a)
        rwa [hab_simp] at hmem
      linarith [hQ.1 (a, b)]
    · simp only [if_neg hc, hab_simp, ← Finset.sum_div, ← Finset.sum_mul, hsum_ac (a + b)]
      exact mul_div_cancel_left₀ (Q (a, b)) hc
  have hHA₁ : H Q₂ A₁ = H Q A := by
    unfold H
    have hcomp : A₁ = A ∘ fun ω => (A₁ ω, B₁ ω) := rfl
    rw [hcomp, ← push_comp, hpushA₁B₁]
  have hHB₁ : H Q₂ B₁ = H Q B := by
    unfold H
    have hcomp : B₁ = B ∘ fun ω => (A₁ ω, B₁ ω) := rfl
    rw [hcomp, ← push_comp, hpushA₁B₁]
  have hHA₂ : H Q₂ A₂ = H Q A := by
    unfold H
    have hcomp : A₂ = A ∘ fun ω => (A₂ ω, B₂ ω) := rfl
    rw [hcomp, ← push_comp, hpushA₂B₂]
  have hHB₂ : H Q₂ B₂ = H Q B := by
    unfold H
    have hcomp : B₂ = B ∘ fun ω => (A₂ ω, B₂ ω) := rfl
    rw [hcomp, ← push_comp, hpushA₂B₂]
  -- Compute ent Q₂ = 2 * ent Q - H Q C
  have hentQ₂ : ent Q₂ = 2 * ent Q - H Q C := by
    have hcond_pair : ∀ c : G, pC c ≠ 0 →
        condLaw Q₂ (fun ω => (A₁ ω, A₂ ω)) C₂ c =
          prodDist (condLaw Q A C c) (condLaw Q A C c) := by
      intro c hc
      ext ⟨a₁, a₂⟩
      unfold condLaw prodDist
      rw [hpushC₂]
      have hnum : push (fun ω : (G × G) × G => ((A₁ ω, A₂ ω), C₂ ω)) Q₂ ((a₁, a₂), c) =
          Q₂ ((a₁, a₂), c) := by
        have hid : (fun ω : (G × G) × G => ((A₁ ω, A₂ ω), C₂ ω)) = id :=
          funext fun ⟨⟨_, _⟩, _⟩ => rfl
        rw [hid, push_id]
      rw [hnum]
      simp only [Q₂, if_neg hc, hQ_ac]
      change Q (a₁, a₁ + c) * Q (a₂, a₂ + c) / pC c / pC c =
        Q (a₁, a₁ + c) / pC c * (Q (a₂, a₂ + c) / pC c)
      ring
    have hHc : Hc Q₂ (fun ω => (A₁ ω, A₂ ω)) C₂ = 2 * Hc Q A C := by
      rw [Hc_eq_sum hQ₂, Hc_eq_sum hQ, hpushC₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc' : push C Q c = pC c := rfl
      rw [hc']
      by_cases hc : pC c = 0
      · simp [hc]
      have hc_pos : 0 < pC c := lt_of_le_of_ne (hpC.1 c) (Ne.symm hc)
      rw [hcond_pair c hc, ent_prodDist (isDist_condLaw hQ A C hc_pos) (isDist_condLaw hQ A C hc_pos)]
      ring
    have hid : (fun ω : (G × G) × G => ((A₁ ω, A₂ ω), C₂ ω)) = id :=
      funext fun ⟨⟨_, _⟩, _⟩ => rfl
    unfold Hc H at hHc
    rw [hid, push_id, hpushC₂] at hHc
    have h1 : ent (push (fun ab : G × G => (A ab, C ab)) Q) = ent Q := hAC_ent
    change ent Q₂ - ent pC = 2 * (ent (push (fun ab : G × G => (A ab, C ab)) Q) - ent pC) at hHc
    rw [h1] at hHc
    unfold H
    change ent Q₂ = 2 * ent Q - ent pC
    linarith
  -- Apply submodularity to U = (A₁, B₂), V = (A₂, B₁), W = A₁ + B₂ = A₁ + A₂ + C₂
  let U : (G × G) × G → G × G := fun ω => (A₁ ω, B₂ ω)
  let V : (G × G) × G → G × G := fun ω => (A₂ ω, B₁ ω)
  let W : (G × G) × G → G := fun ω => A₁ ω + B₂ ω
  have hsub := submodularity hQ₂ U V W
  -- Term 1: H Q₂ ((U, V), W) = ent Q₂
  have hUVW : H Q₂ (fun ω => ((U ω, V ω), W ω)) = ent Q₂ := by
    have hinj : Function.Injective (fun ω : (G × G) × G => ((U ω, V ω), W ω)) := by
      rintro ⟨⟨a₁, a₂⟩, c⟩ ⟨⟨a₁', a₂'⟩, c'⟩ h
      have h1 : a₁ = a₁' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).1
      have h2' : a₂ + c = a₂' + c' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).1).2
      have h3 : a₂ = a₂' := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1
      subst h1; subst h3
      have hc : c = c' := add_left_cancel h2'
      subst hc; rfl
    unfold H
    exact ent_push_injective hinj Q₂
  -- Term 2: H Q₂ (U, W) ≤ H Q A + H Q B
  have hUW : H Q₂ (fun ω => (U ω, W ω)) ≤ H Q A + H Q B := by
    have h1 : H Q₂ (fun ω => (U ω, W ω)) = H Q₂ U :=
      H_pair_comp_right Q₂ U (fun ab => ab.1 + ab.2)
    have h2' := MI_nonneg hQ₂ A₁ B₂
    unfold MI at h2'
    rw [h1, ← hHA₁, ← hHB₂]
    linarith
  -- Term 3: H Q₂ (V, W) ≤ H Q A + H Q B
  have hVW : H Q₂ (fun ω => (V ω, W ω)) ≤ H Q A + H Q B := by
    have hW_eq : ∀ ω : (G × G) × G, W ω = (V ω).1 + (V ω).2 := by
      intro ⟨⟨a₁, a₂⟩, c⟩
      change a₁ + (a₂ + c) = a₂ + (a₁ + c)
      abel
    have h1 : H Q₂ (fun ω => (V ω, W ω)) = H Q₂ V := by
      have heq : (fun ω : (G × G) × G => (V ω, W ω)) = fun ω => (V ω, (V ω).1 + (V ω).2) :=
        funext fun ω => Prod.ext rfl (hW_eq ω)
      rw [heq]
      exact H_pair_comp_right Q₂ V (fun ab => ab.1 + ab.2)
    have h2' := MI_nonneg hQ₂ A₂ B₁
    unfold MI at h2'
    rw [h1, ← hHA₂, ← hHB₁]
    linarith
  -- Term 4: H Q₂ W ≥ Hc Q₂ W C₂ = crdist Q A B C + ent Q - H Q C
  have hcondW : ∀ c : G, pC c ≠ 0 →
      condLaw Q₂ W C₂ c = conv (condLaw Q A C c) (condLaw Q B C c) := by
    intro c hc
    ext w
    unfold condLaw conv
    rw [hpushC₂]
    have hnum : push (fun ω : (G × G) × G => (W ω, C₂ ω)) Q₂ (w, c) =
        ∑ a₁ : G, Q (a₁, a₁ + c) * Q ((w + a₁) + c, w + a₁) / pC c := by
      unfold push W C₂ A₁ B₂
      let emb : G ↪ (G × G) × G :=
        ⟨fun a₁ => ((a₁, (w + a₁) + c), c), by intro _ _ h; exact (Prod.mk.inj (Prod.mk.inj h).1).1⟩
      have hemb : ∀ a₁ : G, emb a₁ = ((a₁, (w + a₁) + c), c) := fun _ => rfl
      have hfilt : Finset.univ.filter (fun ω : (G × G) × G => (ω.1.1 + (ω.1.2 + ω.2), ω.2) = (w, c)) =
          Finset.univ.map emb := by
        ext ⟨⟨a₁, a₂⟩, c'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb, Prod.mk.injEq]
        constructor
        · rintro ⟨hw, rfl⟩
          refine ⟨a₁, ⟨rfl, ?_⟩, rfl⟩
          calc (w + a₁) + c' = (a₁ + (a₂ + c') + a₁) + c' := by rw [hw]
            _ = a₂ + (a₁ + a₁) + (c' + c') := by abel
            _ = a₂ := by rw [h2 a₁, h2 c', add_zero, add_zero]
        · rintro ⟨a₁', ⟨rfl, rfl⟩, rfl⟩
          refine ⟨?_, rfl⟩
          calc a₁' + ((w + a₁') + c + c) = w + (a₁' + a₁') + (c + c) := by abel
            _ = w := by rw [h2 a₁', h2 c, add_zero, add_zero]
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      simp only [hemb, Q₂, if_neg hc]
      have hsimp : (w + a₁) + c + c = w + a₁ := by rw [add_assoc, h2 c, add_zero]
      rw [hsimp]
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    dsimp only
    rw [hQ_ac, hQ_bc]
    change Q (a₁, a₁ + c) * Q (w + a₁ + c, w + a₁) / pC c / pC c =
      Q (a₁, a₁ + c) / pC c * (Q (w + a₁ + c, w + a₁) / pC c)
    ring
  have hHW_ge : crdist Q A B C + ent Q - H Q C ≤ H Q₂ W := by
    have hle : Hc Q₂ W C₂ ≤ H Q₂ W := Hc_le hQ₂ W C₂
    have hHc_eq : Hc Q₂ W C₂ = crdist Q A B C + ent Q - H Q C := by
      have h1 : Hc Q₂ W C₂ = ∑ c : G, pC c * ent (conv (condLaw Q A C c) (condLaw Q B C c)) := by
        rw [Hc_eq_sum hQ₂ W C₂, hpushC₂]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : pC c = 0
        · simp [hc]
        · rw [hcondW c hc]
      have h2' : crdist Q A B C =
          (∑ c : G, pC c * ent (conv (condLaw Q A C c) (condLaw Q B C c))) -
          (Hc Q A C + Hc Q B C) / 2 := by
        unfold crdist rdist
        have hterm : ∀ c : G, push C Q c * (ent (conv (condLaw Q A C c) (condLaw Q B C c)) -
            (ent (condLaw Q A C c) + ent (condLaw Q B C c)) / 2) =
            push C Q c * ent (conv (condLaw Q A C c) (condLaw Q B C c)) -
            (push C Q c * ent (condLaw Q A C c)) / 2 -
            (push C Q c * ent (condLaw Q B C c)) / 2 := fun c => by ring
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
          ← Hc_eq_sum hQ A C, ← Hc_eq_sum hQ B C]
        change (∑ c : G, pC c * ent (conv (condLaw Q A C c) (condLaw Q B C c))) -
          Hc Q A C / 2 - Hc Q B C / 2 = _
        ring
      have hHcA : Hc Q A C = ent Q - H Q C := by unfold Hc; rw [hAC_ent]
      have hHcB : Hc Q B C = ent Q - H Q C := by unfold Hc; rw [hBC_ent]
      linarith
    linarith
  have hMI_def : MI Q A B = H Q A + H Q B - ent Q := by
    unfold MI H
    have hid : (fun ab : G × G => (A ab, B ab)) = id := funext fun ⟨_, _⟩ => rfl
    rw [hid, push_id]
  linarith

/-- Conditional Entropic Balog–Szemerédi–Gowers inequality averaged over a conditioning variable `S`. -/
lemma entropic_bsg_cond {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {P : Ω → ℝ} (hP : IsDist P)
    (A B : Ω → G) (S : Ω → γ) :
    crdist P A B (fun ω => (A ω + B ω, S ω)) ≤
      3 * MIc P A B S + 2 * Hc P (fun ω => A ω + B ω) S - Hc P A S - Hc P B S := by
  have hS := isDist_push S hP
  have hAB_S := isDist_push (fun ω => (A ω + B ω, S ω)) hP
  let Q : γ → G × G → ℝ := fun s => condLaw P (fun ω => (A ω, B ω)) S s
  let addG : G × G → G := fun ab => ab.1 + ab.2
  have hsum_le : ∑ s : γ, push S P s * crdist (Q s) Prod.fst Prod.snd addG ≤
      ∑ s : γ, push S P s * (3 * MI (Q s) Prod.fst Prod.snd +
        2 * H (Q s) addG - H (Q s) Prod.fst - H (Q s) Prod.snd) := by
    refine Finset.sum_le_sum fun s _ => ?_
    by_cases hs : push S P s = 0
    · simp [hs]
    have hs_pos : 0 < push S P s := lt_of_le_of_ne (hS.1 s) (Ne.symm hs)
    exact mul_le_mul_of_nonneg_left (entropic_bsg h2 (isDist_condLaw hP _ S hs_pos)) hs_pos.le
  -- Evaluate RHS
  have hRHS : ∑ s : γ, push S P s * (3 * MI (Q s) Prod.fst Prod.snd +
      2 * H (Q s) addG - H (Q s) Prod.fst - H (Q s) Prod.snd) =
      3 * MIc P A B S + 2 * Hc P (fun ω => A ω + B ω) S - Hc P A S - Hc P B S := by
    have hterm : ∀ s : γ, push S P s * (3 * MI (Q s) Prod.fst Prod.snd +
        2 * H (Q s) addG - H (Q s) Prod.fst - H (Q s) Prod.snd) =
        3 * (push S P s * MI (Q s) Prod.fst Prod.snd) +
        2 * (push S P s * ent (condLaw P (fun ω => A ω + B ω) S s)) -
        push S P s * ent (condLaw P A S s) -
        push S P s * ent (condLaw P B S s) := by
      intro s
      have h1 : H (Q s) addG = ent (condLaw P (fun ω => A ω + B ω) S s) := by
        unfold H; rw [push_condLaw]
      have h2' : H (Q s) Prod.fst = ent (condLaw P A S s) := by
        unfold H; rw [push_fst_condLaw_pair]
      have h3' : H (Q s) Prod.snd = ent (condLaw P B S s) := by
        unfold H; rw [push_snd_condLaw_pair]
      rw [h1, h2', h3']; ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← MIc_eq_sum hP A B S,
      ← Hc_eq_sum hP (fun ω => A ω + B ω) S, ← Hc_eq_sum hP A S, ← Hc_eq_sum hP B S]
  -- Evaluate LHS
  have hLHS : ∑ s : γ, push S P s * crdist (Q s) Prod.fst Prod.snd addG =
      crdist P A B (fun ω => (A ω + B ω, S ω)) := by
    unfold crdist
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hs : push S P s = 0
    · have hcs0 : push (fun ω => (A ω + B ω, S ω)) P (c, s) = 0 := by
        have hle : push (fun ω => (A ω + B ω, S ω)) P (c, s) ≤ push S P s := by
          rw [← sum_push_pair_snd P (fun ω => A ω + B ω) S s]
          exact Finset.single_le_sum (f := fun c' => push (fun ω => (A ω + B ω, S ω)) P (c', s))
            (fun c' _ => hAB_S.1 (c', s)) (Finset.mem_univ c)
        linarith [hAB_S.1 (c, s)]
      simp [hs, hcs0]
    have hpush_add : push addG (Q s) c =
        push (fun ω => (A ω + B ω, S ω)) P (c, s) / push S P s := by
      rw [show push addG (Q s) = condLaw P (fun ω => A ω + B ω) S s from push_condLaw P _ S addG s]
      rfl
    have hmul_wt : push S P s * push addG (Q s) c =
        push (fun ω => (A ω + B ω, S ω)) P (c, s) := by
      rw [hpush_add, mul_div_cancel₀ _ hs]
    rw [← mul_assoc, hmul_wt]
    by_cases hcs : push (fun ω => (A ω + B ω, S ω)) P (c, s) = 0
    · simp [hcs]
    have hcond1 : condLaw (Q s) Prod.fst addG c =
        condLaw P A (fun ω => (A ω + B ω, S ω)) (c, s) := by
      ext a
      unfold condLaw
      rw [hpush_add]
      have hnum : push (fun ab : G × G => (ab.1, addG ab)) (Q s) (a, c) =
          push (fun ω => (A ω, (A ω + B ω, S ω))) P (a, (c, s)) / push S P s := by
        rw [show push (fun ab : G × G => (ab.1, addG ab)) (Q s) =
            condLaw P (fun ω => (A ω, A ω + B ω)) S s from
            push_condLaw P _ S (fun ab => (ab.1, addG ab)) s]
        unfold condLaw
        congr 1
        let e : (G × G) × γ ≃ G × (G × γ) := Equiv.prodAssoc G G γ
        have heq : (fun ω : Ω => (A ω, (A ω + B ω, S ω))) =
            e ∘ fun ω => ((A ω, A ω + B ω), S ω) := rfl
        rw [heq, ← push_comp, push_equiv]
        rfl
      rw [hnum, div_div_div_cancel_right₀ hs]
    have hcond2 : condLaw (Q s) Prod.snd addG c =
        condLaw P B (fun ω => (A ω + B ω, S ω)) (c, s) := by
      ext b
      unfold condLaw
      rw [hpush_add]
      have hnum : push (fun ab : G × G => (ab.2, addG ab)) (Q s) (b, c) =
          push (fun ω => (B ω, (A ω + B ω, S ω))) P (b, (c, s)) / push S P s := by
        rw [show push (fun ab : G × G => (ab.2, addG ab)) (Q s) =
            condLaw P (fun ω => (B ω, A ω + B ω)) S s from
            push_condLaw P _ S (fun ab => (ab.2, addG ab)) s]
        unfold condLaw
        congr 1
        let e : (G × G) × γ ≃ G × (G × γ) := Equiv.prodAssoc G G γ
        have heq : (fun ω : Ω => (B ω, (A ω + B ω, S ω))) =
            e ∘ fun ω => ((B ω, A ω + B ω), S ω) := rfl
        rw [heq, ← push_comp, push_equiv]
        rfl
      rw [hnum, div_div_div_cancel_right₀ hs]
    rw [hcond1, hcond2]
  linarith


/-! ### Section 5: GGMT `τ`-minimizer proof of Entropic PFR on elementary abelian 2-groups -/

lemma Hc_fst_add_prodDist {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    Hc (prodDist p q) Prod.fst (fun ab : G × G => ab.1 + ab.2) =
      ent p + ent q - ent (conv p q) := by
  unfold Hc H
  let e : G × G ≃ G × G :=
    { toFun := fun ab => (ab.1, ab.1 + ab.2)
      invFun := fun ac => (ac.1, ac.1 + ac.2)
      left_inv := fun ⟨a, b⟩ => by
        ext; · rfl
        · change a + (a + b) = b; rw [← add_assoc, h2 a, zero_add]
      right_inv := fun ⟨a, c⟩ => by
        ext; · rfl
        · change a + (a + c) = c; rw [← add_assoc, h2 a, zero_add] }
  have h1 : ent (push (fun ab : G × G => (ab.1, ab.1 + ab.2)) (prodDist p q)) = ent p + ent q := by
    change ent (push e (prodDist p q)) = _
    rw [ent_push_equiv, ent_prodDist hp hq]
  rw [h1, ← conv_eq_push h2]

lemma Hc_snd_add_prodDist {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p q : G → ℝ} (hp : IsDist p) (hq : IsDist q) :
    Hc (prodDist p q) Prod.snd (fun ab : G × G => ab.1 + ab.2) =
      ent p + ent q - ent (conv p q) := by
  unfold Hc H
  let e : G × G ≃ G × G :=
    { toFun := fun ab => (ab.2, ab.1 + ab.2)
      invFun := fun bc => (bc.1 + bc.2, bc.1)
      left_inv := fun ⟨a, b⟩ => by
        ext
        · change b + (a + b) = a
          calc b + (a + b) = a + (b + b) := by abel
            _ = a := by rw [h2 b, add_zero]
        · rfl
      right_inv := fun ⟨b, c⟩ => by
        ext
        · rfl
        · change (b + c) + b = c
          calc (b + c) + b = c + (b + b) := by abel
            _ = c := by rw [h2 b, add_zero] }
  have h1 : ent (push (fun ab : G × G => (ab.2, ab.1 + ab.2)) (prodDist p q)) = ent p + ent q := by
    change ent (push e (prodDist p q)) = _
    rw [ent_push_equiv, ent_prodDist hp hq]
  rw [h1, ← conv_eq_push h2]

/-- Conditional averaging of the `τ`-minimality lower bound. -/
lemma crdist_ge_of_min {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    {p₁ p₂ : G → ℝ}
    (hdist_ge : ∀ q₁ q₂ : G → ℝ, IsDist q₁ → IsDist q₂ →
      rdist p₁ p₂ - (1 / 48 : ℝ) * (rdist p₁ q₁ + rdist p₂ q₂) ≤ rdist q₁ q₂)
    {P : Ω → ℝ} (hP : IsDist P) (X Y : Ω → G) (Z : Ω → γ) :
    rdist p₁ p₂ - (1 / 48 : ℝ) * (rdistCondL p₁ P X Z + rdistCondL p₂ P Y Z) ≤ crdist P X Y Z := by
  have hZ := isDist_push Z hP
  have hpt : ∀ z : γ, push Z P z * rdist p₁ p₂ -
      (1 / 48 : ℝ) * (push Z P z * rdist p₁ (condLaw P X Z z) +
        push Z P z * rdist p₂ (condLaw P Y Z z)) ≤
      push Z P z * rdist (condLaw P X Z z) (condLaw P Y Z z) := by
    intro z
    by_cases hz : push Z P z = 0
    · simp [hz]
    have hz_pos : 0 < push Z P z := lt_of_le_of_ne (hZ.1 z) (Ne.symm hz)
    have h := hdist_ge _ _ (isDist_condLaw hP X Z hz_pos) (isDist_condLaw hP Y Z hz_pos)
    have hmul := mul_le_mul_of_nonneg_left h hz_pos.le
    linarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hZ.2, one_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  exact hsum

/-- Swapped conditional averaging of the `τ`-minimality lower bound. -/
lemma crdist_ge_of_min_swap {Ω G γ : Type*} [Fintype Ω] [Fintype G] [Fintype γ]
    [DecidableEq G] [DecidableEq γ] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p₁ p₂ : G → ℝ}
    (hdist_ge : ∀ q₁ q₂ : G → ℝ, IsDist q₁ → IsDist q₂ →
      rdist p₁ p₂ - (1 / 48 : ℝ) * (rdist p₁ q₁ + rdist p₂ q₂) ≤ rdist q₁ q₂)
    {P : Ω → ℝ} (hP : IsDist P) (X Y : Ω → G) (Z : Ω → γ) :
    rdist p₁ p₂ - (1 / 48 : ℝ) * (rdistCondL p₂ P X Z + rdistCondL p₁ P Y Z) ≤ crdist P X Y Z := by
  have h := crdist_ge_of_min hdist_ge hP Y X Z
  rw [crdist_comm h2, add_comm (rdistCondL p₁ P Y Z)] at h
  exact h

/-- Parametric compactness minimizer for the GGMT `τ`-functional. -/
lemma exists_tau_min_aux {α : Type*} [TopologicalSpace α]
    (R : α → α → ℝ) (hR : Continuous (fun pq : α × α => R pq.1 pq.2))
    {D : Set α} (hD : IsCompact D) {p₀ : α} (hp₀ : p₀ ∈ D) :
    ∃ p₁ p₂ : α, p₁ ∈ D ∧ p₂ ∈ D ∧
      ∀ q₁ ∈ D, ∀ q₂ ∈ D,
        R p₁ p₂ + (1 / 48 : ℝ) * R p₁ p₀ + (1 / 48 : ℝ) * R p₂ p₀ ≤
          R q₁ q₂ + (1 / 48 : ℝ) * R q₁ p₀ + (1 / 48 : ℝ) * R q₂ p₀ := by
  have hτ : Continuous (fun pq : α × α =>
      R pq.1 pq.2 + (1 / 48 : ℝ) * R pq.1 p₀ + (1 / 48 : ℝ) * R pq.2 p₀) := by
    refine (hR.add ?_).add ?_
    · exact continuous_const.mul (hR.comp (Continuous.prodMk continuous_fst continuous_const))
    · exact continuous_const.mul (hR.comp (Continuous.prodMk continuous_snd continuous_const))
  have hK : IsCompact (D ×ˢ D) := hD.prod hD
  have hKne : (D ×ˢ D).Nonempty := ⟨(p₀, p₀), hp₀, hp₀⟩
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmin⟩ := hK.exists_isMinOn hKne hτ.continuousOn
  refine ⟨p₁, p₂, hp₁, hp₂, fun q₁ hq₁ q₂ hq₂ => ?_⟩
  exact hmin (Set.mk_mem_prod hq₁ hq₂)

/-- Existence of a minimizer of the GGMT `τ`-functional on `Δ(G) × Δ(G)`. -/
lemma exists_tau_min {G : Type*} [Fintype G] [AddCommGroup G]
    {p₀ : G → ℝ} (hp₀ : IsDist p₀) :
    ∃ p₁ p₂ : G → ℝ, IsDist p₁ ∧ IsDist p₂ ∧
      ∀ q₁ q₂ : G → ℝ, IsDist q₁ → IsDist q₂ →
        rdist p₁ p₂ + (1 / 48 : ℝ) * rdist p₁ p₀ + (1 / 48 : ℝ) * rdist p₂ p₀ ≤
          rdist q₁ q₂ + (1 / 48 : ℝ) * rdist q₁ p₀ + (1 / 48 : ℝ) * rdist q₂ p₀ := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hmin⟩ := exists_tau_min_aux rdist continuous_rdist isCompact_isDist hp₀
  exact ⟨p₁, p₂, hp₁, hp₂, fun q₁ q₂ hq₁ hq₂ => hmin q₁ hq₁ q₂ hq₂⟩

/-- Core GGMT step: if `(p₁, p₂)` satisfies the `η = 1/48` minimality lower bound, then `d[p₁; p₂] = 0`. -/
lemma pfr_min_rdist_zero {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p₁ p₂ : G → ℝ} (hp₁ : IsDist p₁) (hp₂ : IsDist p₂)
    (hdist_ge : ∀ q₁ q₂ : G → ℝ, IsDist q₁ → IsDist q₂ →
      rdist p₁ p₂ - (1 / 48 : ℝ) * (rdist p₁ q₁ + rdist p₂ q₂) ≤ rdist q₁ q₂) :
    rdist p₁ p₂ = 0 := by
  set k : ℝ := rdist p₁ p₂
  have hk_nn : 0 ≤ k := rdist_nonneg h2 hp₁ hp₂
  -- Elementary distance bounds between p₁, p₂, and their convolutions
  set s₁ : ℝ := rdist p₁ p₁
  set s₂ : ℝ := rdist p₂ p₂
  have hs₁_eq : s₁ = ent (conv p₁ p₁) - ent p₁ := by unfold s₁ rdist; ring
  have hs₂_eq : s₂ = ent (conv p₂ p₂) - ent p₂ := by unfold s₂ rdist; ring
  have hs₁_le : s₁ ≤ 2 * k := by
    have h := rdist_triangle h2 hp₁ hp₂ hp₁
    rw [rdist_comm h2 p₂ p₁] at h
    linarith
  have hs₂_le : s₂ ≤ 2 * k := by
    have h := rdist_triangle h2 hp₂ hp₁ hp₂
    rw [rdist_comm h2 p₂ p₁] at h
    linarith
  have hdiff12 : ent p₁ - ent p₂ ≤ 2 * k := ent_sub_le_two_rdist h2 hp₁ hp₂
  have hdiff21 : ent p₂ - ent p₁ ≤ 2 * k := by
    have := ent_sub_le_two_rdist h2 hp₂ hp₁
    rwa [rdist_comm h2 p₂ p₁] at this
  have hp12 : IsDist (conv p₁ p₂) := isDist_conv h2 hp₁ hp₂
  have hp11 : IsDist (conv p₁ p₁) := isDist_conv h2 hp₁ hp₁
  have hp22 : IsDist (conv p₂ p₂) := isDist_conv h2 hp₂ hp₂
  have hr_p1_p11 : rdist p₁ (conv p₁ p₁) ≤ (3 / 2 : ℝ) * s₁ := by
    have h := rdist_conv_right h2 hp₁ hp₁ hp₁
    linarith
  have hr_p2_p22 : rdist p₂ (conv p₂ p₂) ≤ (3 / 2 : ℝ) * s₂ := by
    have h := rdist_conv_right h2 hp₂ hp₂ hp₂
    linarith
  have hr_p2_p11 : rdist p₂ (conv p₁ p₁) ≤ k + s₁ / 2 := by
    have h := rdist_conv_right h2 hp₂ hp₁ hp₁
    rw [rdist_comm h2 p₂ p₁] at h
    linarith
  have hr_p1_p12 : rdist p₁ (conv p₁ p₂) ≤ k + (ent (conv p₁ p₂) - ent p₂) / 2 := by
    have h := rdist_conv_right h2 hp₁ hp₂ hp₁
    rw [conv_comm h2 p₂ p₁] at h
    exact h
  have hr_p2_p12 : rdist p₂ (conv p₁ p₂) ≤ k + (ent (conv p₁ p₂) - ent p₁) / 2 := by
    have h := rdist_conv_right h2 hp₂ hp₁ hp₂
    rw [rdist_comm h2 p₂ p₁] at h
    exact h
  have hk_def : ent (conv p₁ p₂) = k + (ent p₁ + ent p₂) / 2 := by
    unfold k rdist; linarith
  have hr_p1_p12_le : rdist p₁ (conv p₁ p₂) ≤ 2 * k := by linarith
  have hr_p2_p12_le : rdist p₂ (conv p₁ p₂) ≤ 2 * k := by linarith
  have hr_p1_p11_le : rdist p₁ (conv p₁ p₁) ≤ 3 * k := by linarith
  have hr_p2_p11_le : rdist p₂ (conv p₁ p₁) ≤ 2 * k := by linarith
  have hconv_S_eq : conv (conv p₁ p₁) (conv p₂ p₂) = conv (conv p₁ p₂) (conv p₁ p₂) := by
    calc conv (conv p₁ p₁) (conv p₂ p₂)
        = conv p₁ (conv p₁ (conv p₂ p₂)) := conv_assoc h2 p₁ p₁ (conv p₂ p₂)
      _ = conv p₁ (conv (conv p₁ p₂) p₂) := by rw [conv_assoc h2 p₁ p₂ p₂]
      _ = conv p₁ (conv p₂ (conv p₁ p₂)) := by rw [conv_comm h2 (conv p₁ p₂) p₂]
      _ = conv (conv p₁ p₂) (conv p₁ p₂) := (conv_assoc h2 p₁ p₂ (conv p₁ p₂)).symm
  have hS_sub_p12 : ent (conv (conv p₁ p₂) (conv p₁ p₂)) - ent (conv p₁ p₂) ≤ 4 * k := by
    have h := rdist_triangle h2 hp12 hp₁ hp12
    rw [rdist_comm h2 (conv p₁ p₂) p₁] at h
    have heq : rdist (conv p₁ p₂) (conv p₁ p₂) =
        ent (conv (conv p₁ p₂) (conv p₁ p₂)) - ent (conv p₁ p₂) := by unfold rdist; ring
    linarith
  have hS_sub_p22 : ent (conv (conv p₁ p₂) (conv p₁ p₂)) - ent (conv p₂ p₂) ≤ 6 * k := by
    have hle : ent p₂ ≤ ent (conv p₂ p₂) := ent_le_ent_conv_left h2 hp₂ hp₂
    linarith
  -- Four-copy probability space Ω₄ = (G × G) × (G × G)
  let P : (G × G) × (G × G) → ℝ := prodDist (prodDist p₁ p₂) (prodDist p₁ p₂)
  have hP : IsDist P := isDist_prodDist (isDist_prodDist hp₁ hp₂) (isDist_prodDist hp₁ hp₂)
  let X₁ : (G × G) × (G × G) → G := fun ω => ω.1.1
  let X₂ : (G × G) × (G × G) → G := fun ω => ω.1.2
  let X₂' : (G × G) × (G × G) → G := fun ω => ω.2.2
  let T₁ : (G × G) × (G × G) → G := fun ω => ω.1.1 + ω.1.2
  let T₂ : (G × G) × (G × G) → G := fun ω => ω.1.1 + ω.2.1
  let T₃ : (G × G) × (G × G) → G := fun ω => ω.1.1 + ω.2.2
  let S : (G × G) × (G × G) → G := fun ω => ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2
  -- Two involutive symmetries on Ω₄
  let σ : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
    { toFun := fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
      invFun := fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let Q : (G × G) × (G × G) → ℝ := prodDist (prodDist p₁ p₁) (prodDist p₂ p₂)
  have hpush_σ : push σ P = Q := by
    ext ⟨⟨a, c⟩, ⟨b, d⟩⟩
    rw [push_equiv]
    change p₁ a * p₂ b * (p₁ c * p₂ d) = p₁ a * p₁ c * (p₂ b * p₂ d)
    ring
  let ρ : (G × G) × (G × G) ≃ (G × G) × (G × G) :=
    { toFun := fun ω => ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2))
      invFun := fun ω => ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hpush_ρ : push ρ P = P := by
    ext ⟨⟨a, d⟩, ⟨c, b⟩⟩
    rw [push_equiv]
    change p₁ a * p₂ b * (p₁ c * p₂ d) = p₁ a * p₂ d * (p₁ c * p₂ b)
    ring
  -- Pushforward laws under P
  have hpush_X₁ : push X₁ P = p₁ := by
    have hcomp : X₁ = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, push_fst_prodDist (isDist_prodDist hp₁ hp₂), push_fst_prodDist hp₂]
  have hpush_X₂ : push X₂ P = p₂ := by
    have hcomp : X₂ = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, push_fst_prodDist (isDist_prodDist hp₁ hp₂), push_snd_prodDist hp₁]
  have hpush_X₂' : push X₂' P = p₂ := by
    have hcomp : X₂' = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← push_comp, push_snd_prodDist (isDist_prodDist hp₁ hp₂), push_snd_prodDist hp₁]
  have hpush_T₁ : push T₁ P = conv p₁ p₂ := by
    have hcomp : T₁ = (fun ab : G × G => ab.1 + ab.2) ∘ Prod.fst := rfl
    rw [hcomp, ← push_comp, push_fst_prodDist (isDist_prodDist hp₁ hp₂), ← conv_eq_push h2]
  have hpush_T₂ : push T₂ P = conv p₁ p₁ := by
    have hcomp : T₂ = (fun ab : G × G => ab.1 + ab.2) ∘ Prod.fst ∘ σ := rfl
    rw [hcomp, ← push_comp, ← push_comp, hpush_σ,
      push_fst_prodDist (isDist_prodDist hp₂ hp₂), ← conv_eq_push h2]
  have hpush_T₃ : push T₃ P = conv p₁ p₂ := by
    have hcomp : T₃ = T₁ ∘ ρ := rfl
    rw [hcomp, ← push_comp, hpush_ρ, hpush_T₁]
  have hpush_Z₂ : push (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)) P =
      prodDist (conv p₁ p₂) (conv p₁ p₂) := by
    have h := push_prod_map (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      (prodDist p₁ p₂) (prodDist p₁ p₂)
    rwa [← conv_eq_push h2] at h
  have hpush_Z₁ : push (fun ω => (ω.1.1 + ω.2.1, ω.1.2 + ω.2.2)) P =
      prodDist (conv p₁ p₁) (conv p₂ p₂) := by
    have hcomp : (fun ω : (G × G) × (G × G) => (ω.1.1 + ω.2.1, ω.1.2 + ω.2.2)) =
        (fun ω : (G × G) × (G × G) => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)) ∘ σ := rfl
    rw [hcomp, ← push_comp, hpush_σ]
    have h := push_prod_map (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      (prodDist p₁ p₁) (prodDist p₂ p₂)
    rwa [← conv_eq_push h2, ← conv_eq_push h2] at h
  have hpush_S : push S P = conv (conv p₁ p₂) (conv p₁ p₂) := by
    have hcomp : S = (fun ab : G × G => ab.1 + ab.2) ∘
        (fun ω : (G × G) × (G × G) => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)) := by
      ext ω; simp [S, add_assoc]
    rw [hcomp, ← push_comp, hpush_Z₂, ← conv_eq_push h2]
  have hHS : H P S = ent (conv (conv p₁ p₂) (conv p₁ p₂)) := by unfold H; rw [hpush_S]
  have hHT₁ : H P T₁ = ent (conv p₁ p₂) := by unfold H; rw [hpush_T₁]
  have hHT₂ : H P T₂ = ent (conv p₁ p₁) := by unfold H; rw [hpush_T₂]
  have hHT₃ : H P T₃ = ent (conv p₁ p₂) := by unfold H; rw [hpush_T₃]
  let eSum : G × G ≃ G × G :=
    { toFun := fun ab => (ab.1, ab.1 + ab.2)
      invFun := fun ac => (ac.1, ac.1 + ac.2)
      left_inv := fun ⟨a, b⟩ => by
        ext; · rfl
        · change a + (a + b) = b; rw [← add_assoc, h2 a, zero_add]
      right_inv := fun ⟨a, c⟩ => by
        ext; · rfl
        · change a + (a + c) = c; rw [← add_assoc, h2 a, zero_add] }
  have hHc_T₁_S : Hc P T₁ S = 2 * ent (conv p₁ p₂) - H P S := by
    unfold Hc
    have heq : (fun ω : (G × G) × (G × G) => (T₁ ω, S ω)) =
        fun ω => eSum (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2) := by
      ext ω; · rfl
      · change ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 = (ω.1.1 + ω.1.2) + (ω.2.1 + ω.2.2); abel
    rw [heq, H_comp_equiv]
    unfold H
    rw [hpush_Z₂, ent_prodDist hp12 hp12]
    ring
  have hHc_T₃_S : Hc P T₃ S = 2 * ent (conv p₁ p₂) - H P S := by
    have hρ_S : (fun ω : (G × G) × (G × G) => S (ρ ω)) = S := by
      ext ω; change ω.1.1 + ω.2.2 + ω.2.1 + ω.1.2 = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2; abel
    have h1 := Hc_push_equiv_dom ρ P T₁ S
    rw [hpush_ρ, hρ_S] at h1
    change Hc P T₁ S = Hc P T₃ S at h1
    rw [← h1, hHc_T₁_S]
  have hHc_T₂_S : Hc P T₂ S = ent (conv p₁ p₁) + ent (conv p₂ p₂) - H P S := by
    unfold Hc
    have heq : (fun ω : (G × G) × (G × G) => (T₂ ω, S ω)) =
        fun ω => eSum (ω.1.1 + ω.2.1, ω.1.2 + ω.2.2) := by
      ext ω; · rfl
      · change ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2 = (ω.1.1 + ω.2.1) + (ω.1.2 + ω.2.2); abel
    rw [heq, H_comp_equiv]
    unfold H
    rw [hpush_Z₁, ent_prodDist hp11 hp22]
  -- Mutual informations I₁, I₂, I₃
  set I₁ : ℝ := MIc P T₁ T₂ S
  set I₂ : ℝ := MIc P T₁ T₃ S
  set I₃ : ℝ := MIc P T₂ T₃ S
  -- Symmetry: I₃ = I₁
  have hI₃_eq : I₃ = I₁ := by
    have hρ_S : (fun ω : (G × G) × (G × G) => S (ρ ω)) = S := by
      ext ω; change ω.1.1 + ω.2.2 + ω.2.1 + ω.1.2 = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2; abel
    have h1 := MIc_push_equiv_dom ρ P T₁ T₂ S
    rw [hpush_ρ, hρ_S] at h1
    change I₁ = MIc P T₃ T₂ S at h1
    rw [MIc_comm] at h1
    exact h1.symm
  -- Fibring 1: I₁ ≤ 12 * (1 / 48) * k
  have hI₁_le : I₁ ≤ (12 / 48 : ℝ) * k := by
    let Z₁ : (G × G) × (G × G) → G × G := fun ω => (ω.1.1 + ω.2.1, ω.1.2 + ω.2.2)
    have hZ₁_eq : (fun ω => eSum (Z₁ ω)) = fun ω => (T₂ ω, S ω) := by
      ext ω; · rfl
      · change (ω.1.1 + ω.2.1) + (ω.1.2 + ω.2.2) = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2; abel
    have hcr1 : crdist P X₁ X₂ Z₁ =
        Hc P T₁ S - I₁ - ent p₁ - ent p₂ + (ent (conv p₁ p₁) + ent (conv p₂ p₂)) / 2 := by
      have hpull := crdist_push_equiv_dom σ P (fun ω => ω.1.1) (fun ω => ω.2.1)
        (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2))
      rw [hpush_σ] at hpull
      have hprod := crdist_prodDist h2 (isDist_prodDist hp₁ hp₁) (isDist_prodDist hp₂ hp₂)
        Prod.fst Prod.fst (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      have hHcQ := Hc_push_equiv_dom σ P (fun ω => ω.1.1 + ω.2.1)
        (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2))
      rw [hpush_σ] at hHcQ
      have hHc_Z₁ : Hc P T₁ Z₁ = Hc P T₁ S - I₁ := by
        rw [← Hc_comp_equiv P T₁ Z₁ eSum, hZ₁_eq, Hc_pair_eq_sub_MIc]
      have hpull' : crdist Q (fun ω => ω.1.1) (fun ω => ω.2.1)
          (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)) = crdist P X₁ X₂ Z₁ := hpull
      have hHcQ' : Hc Q (fun ω => ω.1.1 + ω.2.1)
          (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)) = Hc P T₁ Z₁ := hHcQ
      rw [← hpull', hprod, hHcQ', hHc_Z₁, Hc_fst_add_prodDist h2 hp₁ hp₁,
        Hc_fst_add_prodDist h2 hp₂ hp₂]
      ring
    have hHcX₁ : Hc P X₁ Z₁ = 2 * ent p₁ - ent (conv p₁ p₁) := by
      have h1 := Hc_push_equiv_dom σ P (fun ω => ω.1.1) (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2))
      rw [hpush_σ, Hc_prodDist_fst (isDist_prodDist hp₁ hp₁) (isDist_prodDist hp₂ hp₂)
        Prod.fst (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2),
        Hc_fst_add_prodDist h2 hp₁ hp₁] at h1
      have h1' : ent p₁ + ent p₁ - ent (conv p₁ p₁) = Hc P X₁ Z₁ := h1
      linarith
    have hHcX₂ : Hc P X₂ Z₁ = 2 * ent p₂ - ent (conv p₂ p₂) := by
      have h1 := Hc_push_equiv_dom σ P (fun ω => ω.2.1) (fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2))
      rw [hpush_σ, Hc_prodDist_snd (isDist_prodDist hp₁ hp₁) (isDist_prodDist hp₂ hp₂)
        Prod.fst (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2),
        Hc_fst_add_prodDist h2 hp₂ hp₂] at h1
      have h1' : ent p₂ + ent p₂ - ent (conv p₂ p₂) = Hc P X₂ Z₁ := h1
      linarith
    have hrd1 : rdistCondL p₁ P X₁ Z₁ ≤ (3 / 2 : ℝ) * s₁ := by
      have h := rdistCondL_le h2 hp₁ hP X₁ Z₁
      have hHX₁ : H P X₁ = ent p₁ := by unfold H; rw [hpush_X₁]
      rw [hpush_X₁, hHX₁, hHcX₁] at h
      linarith
    have hrd2 : rdistCondL p₂ P X₂ Z₁ ≤ (3 / 2 : ℝ) * s₂ := by
      have h := rdistCondL_le h2 hp₂ hP X₂ Z₁
      have hHX₂ : H P X₂ = ent p₂ := by unfold H; rw [hpush_X₂]
      rw [hpush_X₂, hHX₂, hHcX₂] at h
      linarith
    have hlb1 : k - (1 / 48 : ℝ) * ((3 / 2 : ℝ) * s₁ + (3 / 2 : ℝ) * s₂) ≤ crdist P X₁ X₂ Z₁ := by
      have h := crdist_ge_of_min hdist_ge hP X₁ X₂ Z₁
      linarith
    have hlb2 : k - (1 / 48 : ℝ) * ((3 / 2 : ℝ) * s₁ + (3 / 2 : ℝ) * s₂) ≤
        rdist (conv p₁ p₁) (conv p₂ p₂) := by
      have h := hdist_ge (conv p₁ p₁) (conv p₂ p₂) hp11 hp22
      linarith
    have hr1122 : rdist (conv p₁ p₁) (conv p₂ p₂) =
        H P S - (ent (conv p₁ p₁) + ent (conv p₂ p₂)) / 2 := by
      unfold rdist
      rw [hconv_S_eq, hHS]
    linarith
  have hI₃_le : I₃ ≤ (12 / 48 : ℝ) * k := by rw [hI₃_eq]; exact hI₁_le
  -- Fibring 2: I₂ ≤ 6 * (1 / 48) * k
  have hI₂_le : I₂ ≤ (6 / 48 : ℝ) * k := by
    let Z₂ : (G × G) × (G × G) → G × G := fun ω => (ω.1.1 + ω.1.2, ω.2.1 + ω.2.2)
    have hZ₂_eq : (fun ω => eSum (Z₂ ω)) = fun ω => (T₁ ω, S ω) := by
      ext ω; · rfl
      · change (ω.1.1 + ω.1.2) + (ω.2.1 + ω.2.2) = ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2; abel
    have hcr2 : crdist P X₁ X₂' Z₂ =
        Hc P T₃ S - I₂ - (ent p₁ + ent p₂ - ent (conv p₁ p₂)) := by
      have hprod := crdist_prodDist h2 (isDist_prodDist hp₁ hp₂) (isDist_prodDist hp₁ hp₂)
        Prod.fst Prod.snd (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      have hHc_Z₂ : Hc P T₃ Z₂ = Hc P T₃ S - I₂ := by
        rw [← Hc_comp_equiv P T₃ Z₂ eSum, hZ₂_eq, Hc_pair_eq_sub_MIc, MIc_comm P T₃ T₁ S]
      have hprod' : crdist P X₁ X₂' Z₂ =
          Hc P T₃ Z₂ - (Hc (prodDist p₁ p₂) Prod.fst (fun ab : G × G => ab.1 + ab.2) +
            Hc (prodDist p₁ p₂) Prod.snd (fun ab : G × G => ab.1 + ab.2)) / 2 := hprod
      rw [hprod', hHc_Z₂, Hc_fst_add_prodDist h2 hp₁ hp₂, Hc_snd_add_prodDist h2 hp₁ hp₂]
      ring
    have hHcX₁ : Hc P X₁ Z₂ = ent p₁ + ent p₂ - ent (conv p₁ p₂) := by
      have h := Hc_prodDist_fst (isDist_prodDist hp₁ hp₂) (isDist_prodDist hp₁ hp₂)
        Prod.fst (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      rw [Hc_fst_add_prodDist h2 hp₁ hp₂] at h
      exact h
    have hHcX₂' : Hc P X₂' Z₂ = ent p₁ + ent p₂ - ent (conv p₁ p₂) := by
      have h := Hc_prodDist_snd (isDist_prodDist hp₁ hp₂) (isDist_prodDist hp₁ hp₂)
        Prod.snd (fun ab : G × G => ab.1 + ab.2) (fun ab : G × G => ab.1 + ab.2)
      rw [Hc_snd_add_prodDist h2 hp₁ hp₂] at h
      exact h
    have hrd1 : rdistCondL p₂ P X₁ Z₂ ≤ k + (ent (conv p₁ p₂) - ent p₂) / 2 := by
      have h := rdistCondL_le h2 hp₂ hP X₁ Z₂
      have hHX₁ : H P X₁ = ent p₁ := by unfold H; rw [hpush_X₁]
      rw [hpush_X₁, hHX₁, hHcX₁, rdist_comm h2 p₂ p₁] at h
      linarith
    have hrd2 : rdistCondL p₁ P X₂' Z₂ ≤ k + (ent (conv p₁ p₂) - ent p₁) / 2 := by
      have h := rdistCondL_le h2 hp₁ hP X₂' Z₂
      have hHX₂' : H P X₂' = ent p₂ := by unfold H; rw [hpush_X₂']
      rw [hpush_X₂', hHX₂', hHcX₂'] at h
      linarith
    have hlb1 : k - (3 / 48 : ℝ) * k ≤ crdist P X₁ X₂' Z₂ := by
      have h := crdist_ge_of_min_swap h2 hdist_ge hP X₁ X₂' Z₂
      linarith
    have hlb2 : k - (3 / 48 : ℝ) * k ≤ rdist (conv p₁ p₂) (conv p₁ p₂) := by
      have h := hdist_ge (conv p₁ p₂) (conv p₁ p₂) hp12 hp12
      linarith
    have hr1212 : rdist (conv p₁ p₂) (conv p₁ p₂) = H P S - ent (conv p₁ p₂) := by
      unfold rdist; rw [hHS]; ring
    linarith
  -- Cyclic sum of conditional Entropic BSG on (T₁, T₂), (T₂, T₃), (T₃, T₁) given S
  let eShift : G × G ≃ G × G :=
    { toFun := fun ts => (ts.1 + ts.2, ts.2)
      invFun := fun ts => (ts.1 + ts.2, ts.2)
      left_inv := fun ⟨t, s⟩ => by
        ext
        · change (t + s) + s = t; rw [add_assoc, h2 s, add_zero]
        · rfl
      right_inv := fun ⟨t, s⟩ => by
        ext
        · change (t + s) + s = t; rw [add_assoc, h2 s, add_zero]
        · rfl }
  have hT12 : (fun ω : (G × G) × (G × G) => (T₁ ω + T₂ ω, S ω)) =
      fun ω => eShift (T₃ ω, S ω) := by
    ext ω
    · change (ω.1.1 + ω.1.2) + (ω.1.1 + ω.2.1) = (ω.1.1 + ω.2.2) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)
      calc (ω.1.1 + ω.1.2) + (ω.1.1 + ω.2.1)
          = (ω.1.2 + ω.2.1) + (ω.1.1 + ω.1.1) := by abel
        _ = ω.1.2 + ω.2.1 := by rw [h2 ω.1.1, add_zero]
        _ = (ω.1.2 + ω.2.1) + (ω.1.1 + ω.1.1) + (ω.2.2 + ω.2.2) := by
            rw [h2 ω.1.1, h2 ω.2.2, add_zero, add_zero]
        _ = (ω.1.1 + ω.2.2) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2) := by abel
    · rfl
  have hT23 : (fun ω : (G × G) × (G × G) => (T₂ ω + T₃ ω, S ω)) =
      fun ω => eShift (T₁ ω, S ω) := by
    ext ω
    · change (ω.1.1 + ω.2.1) + (ω.1.1 + ω.2.2) = (ω.1.1 + ω.1.2) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)
      calc (ω.1.1 + ω.2.1) + (ω.1.1 + ω.2.2)
          = (ω.2.1 + ω.2.2) + (ω.1.1 + ω.1.1) := by abel
        _ = ω.2.1 + ω.2.2 := by rw [h2 ω.1.1, add_zero]
        _ = (ω.2.1 + ω.2.2) + (ω.1.1 + ω.1.1) + (ω.1.2 + ω.1.2) := by
            rw [h2 ω.1.1, h2 ω.1.2, add_zero, add_zero]
        _ = (ω.1.1 + ω.1.2) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2) := by abel
    · rfl
  have hT31 : (fun ω : (G × G) × (G × G) => (T₃ ω + T₁ ω, S ω)) =
      fun ω => eShift (T₂ ω, S ω) := by
    ext ω
    · change (ω.1.1 + ω.2.2) + (ω.1.1 + ω.1.2) = (ω.1.1 + ω.2.1) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)
      calc (ω.1.1 + ω.2.2) + (ω.1.1 + ω.1.2)
          = (ω.1.2 + ω.2.2) + (ω.1.1 + ω.1.1) := by abel
        _ = ω.1.2 + ω.2.2 := by rw [h2 ω.1.1, add_zero]
        _ = (ω.1.2 + ω.2.2) + (ω.1.1 + ω.1.1) + (ω.2.1 + ω.2.1) := by
            rw [h2 ω.1.1, h2 ω.2.1, add_zero, add_zero]
        _ = (ω.1.1 + ω.2.1) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2) := by abel
    · rfl
  have hHc12 : Hc P (fun ω => T₁ ω + T₂ ω) S = Hc P T₃ S := by
    unfold Hc; rw [hT12, H_comp_equiv]
  have hHc23 : Hc P (fun ω => T₂ ω + T₃ ω) S = Hc P T₁ S := by
    unfold Hc; rw [hT23, H_comp_equiv]
  have hHc31 : Hc P (fun ω => T₃ ω + T₁ ω) S = Hc P T₂ S := by
    unfold Hc; rw [hT31, H_comp_equiv]
  have hbsg1 := entropic_bsg_cond h2 hP T₁ T₂ S
  rw [hT12, crdist_comp_equiv, hHc12] at hbsg1
  have hbsg2 := entropic_bsg_cond h2 hP T₂ T₃ S
  rw [hT23, crdist_comp_equiv, hHc23] at hbsg2
  have hbsg3 := entropic_bsg_cond h2 hP T₃ T₁ S
  rw [hT31, crdist_comp_equiv, hHc31, MIc_comm P T₃ T₁ S] at hbsg3
  have hcyc_upper : crdist P T₁ T₂ (fun ω => (T₃ ω, S ω)) +
      crdist P T₂ T₃ (fun ω => (T₁ ω, S ω)) +
      crdist P T₃ T₁ (fun ω => (T₂ ω, S ω)) ≤ (90 / 48 : ℝ) * k := by
    linarith
  -- Bound the 6 conditional distances in the lower bound of the cyclic sum
  have hI₁_k : I₁ ≤ k := by linarith
  have hI₂_k : I₂ ≤ k := by linarith
  have hI₃_k : I₃ ≤ k := by linarith
  have hHT1_sub : H P T₁ - Hc P T₁ S ≤ 4 * k := by
    rw [hHT₁, hHc_T₁_S, hHS]; linarith
  have hHT2_sub : H P T₂ - Hc P T₂ S ≤ 6 * k := by
    rw [hHT₂, hHc_T₂_S, hHS]; linarith
  have hHT3_sub : H P T₃ - Hc P T₃ S ≤ 4 * k := by
    rw [hHT₃, hHc_T₃_S, hHS]; linarith
  have hd_1_13 : rdistCondL p₁ P T₁ (fun ω => (T₃ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₁ hP T₁ (fun ω => (T₃ ω, S ω))
    rw [hpush_T₁, Hc_pair_eq_sub_MIc] at h
    linarith
  have hd_2_23 : rdistCondL p₂ P T₂ (fun ω => (T₃ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₂ hP T₂ (fun ω => (T₃ ω, S ω))
    rw [hpush_T₂, Hc_pair_eq_sub_MIc] at h
    linarith
  have hd_1_21 : rdistCondL p₁ P T₂ (fun ω => (T₁ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₁ hP T₂ (fun ω => (T₁ ω, S ω))
    rw [hpush_T₂, Hc_pair_eq_sub_MIc, MIc_comm P T₂ T₁ S] at h
    linarith
  have hd_2_31 : rdistCondL p₂ P T₃ (fun ω => (T₁ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₂ hP T₃ (fun ω => (T₁ ω, S ω))
    rw [hpush_T₃, Hc_pair_eq_sub_MIc, MIc_comm P T₃ T₁ S] at h
    linarith
  have hd_1_32 : rdistCondL p₁ P T₃ (fun ω => (T₂ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₁ hP T₃ (fun ω => (T₂ ω, S ω))
    rw [hpush_T₃, Hc_pair_eq_sub_MIc, MIc_comm P T₃ T₂ S] at h
    linarith
  have hd_2_12 : rdistCondL p₂ P T₁ (fun ω => (T₂ ω, S ω)) ≤ (13 / 2 : ℝ) * k := by
    have h := rdistCondL_le h2 hp₂ hP T₁ (fun ω => (T₂ ω, S ω))
    rw [hpush_T₁, Hc_pair_eq_sub_MIc] at h
    linarith
  have hcyc_lb1 := crdist_ge_of_min hdist_ge hP T₁ T₂ (fun ω => (T₃ ω, S ω))
  have hcyc_lb2 := crdist_ge_of_min hdist_ge hP T₂ T₃ (fun ω => (T₁ ω, S ω))
  have hcyc_lb3 := crdist_ge_of_min hdist_ge hP T₃ T₁ (fun ω => (T₂ ω, S ω))
  linarith

/-- Entropic PFR on any finite elementary abelian 2-group `G`, with explicit constant `25`. -/
theorem entropic_pfr_group {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {p₀ : G → ℝ} (hp₀ : IsDist p₀) :
    ∃ V : Finset G, (0 : G) ∈ V ∧ (∀ a ∈ V, ∀ b ∈ V, a + b ∈ V) ∧
      rdist p₀ (unif V) ≤ 25 * rdist p₀ p₀ := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hmin⟩ := exists_tau_min hp₀
  have hdist_ge : ∀ q₁ q₂ : G → ℝ, IsDist q₁ → IsDist q₂ →
      rdist p₁ p₂ - (1 / 48 : ℝ) * (rdist p₁ q₁ + rdist p₂ q₂) ≤ rdist q₁ q₂ := by
    intro q₁ q₂ hq₁ hq₂
    have hle := hmin q₁ q₂ hq₁ hq₂
    have ht1 : rdist q₁ p₀ ≤ rdist p₁ q₁ + rdist p₁ p₀ := by
      have := rdist_triangle h2 hq₁ hp₁ hp₀
      rwa [rdist_comm h2 q₁ p₁] at this
    have ht2 : rdist q₂ p₀ ≤ rdist p₂ q₂ + rdist p₂ p₀ := by
      have := rdist_triangle h2 hq₂ hp₂ hp₀
      rwa [rdist_comm h2 q₂ p₂] at this
    linarith
  have hk0 : rdist p₁ p₂ = 0 := pfr_min_rdist_zero h2 hp₁ hp₂ hdist_ge
  obtain ⟨V, hV0, hVclosed, hVdist⟩ := rdist_eq_zero_subgroup h2 hp₁ hp₂ hk0
  have hVne : V.Nonempty := ⟨0, hV0⟩
  have hU : IsDist (unif V) := isDist_unif hVne
  have hd01 : rdist p₀ (unif V) ≤ rdist p₁ p₀ := by
    have h := rdist_triangle h2 hp₀ hp₁ hU
    rw [hVdist, add_zero, rdist_comm h2 p₀ p₁] at h
    exact h
  have hd2U : rdist p₂ (unif V) ≤ 0 := by
    have h := rdist_triangle h2 hp₂ hp₁ hU
    rw [rdist_comm h2 p₂ p₁, hVdist] at h
    linarith
  have hd02 : rdist p₀ (unif V) ≤ rdist p₂ p₀ := by
    have h := rdist_triangle h2 hp₀ hp₂ hU
    rw [rdist_comm h2 p₀ p₂] at h
    linarith
  have hτ_le := hmin p₀ p₀ hp₀ hp₀
  refine ⟨V, hV0, hVclosed, ?_⟩
  linarith

/-! ### Section 6: Transport to `(Finset (Fin n), symmDiff)` -/

/-- Main theorem proving `OMA.R_wpc_entropy_influence_conjecture_R3.H1` with `K = 25`. -/
theorem entropic_pfr_finset : H1 := by
  refine ⟨25, by norm_num, ?_⟩
  intro n p hp0 hpsum
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    rcases a with ⟨val, hlt⟩
    interval_cases val
    · left; rfl
    · right; rfl
  have h2 : ∀ x : Fin n → ZMod 2, x + x = 0 := by
    intro x
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    rcases hz2 (x i) with h | h <;> rw [h] <;> decide
  let e : Finset (Fin n) ≃ (Fin n → ZMod 2) :=
    { toFun := fun S i => if i ∈ S then (1 : ZMod 2) else 0
      invFun := fun v => Finset.univ.filter (fun i => v i ≠ 0)
      left_inv := fun S => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun v => by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hz2 (v i) with h | h <;> simp [h] }
  have he_add : ∀ A B : Finset (Fin n), e (symmDiff A B) = e A + e B := by
    intro A B
    ext i
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply, Finset.mem_symmDiff]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
    · simp only [hA, hB, not_true_eq_false, and_false, or_self, ↓reduceIte]; decide
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  have he_empty : e ∅ = 0 := by ext i; simp [e]
  have he_symm_zero : e.symm 0 = ∅ := by
    apply e.injective; rw [e.apply_symm_apply, he_empty]
  have he_symm_add : ∀ x y : Fin n → ZMod 2, e.symm (x + y) = symmDiff (e.symm x) (e.symm y) := by
    intro x y
    apply e.injective
    rw [e.apply_symm_apply, he_add, e.apply_symm_apply, e.apply_symm_apply]
  let pG : (Fin n → ZMod 2) → ℝ := fun x => p (e.symm x)
  have hpG : IsDist pG := by
    refine ⟨fun x => hp0 (e.symm x), ?_⟩
    exact (Equiv.sum_comp e.symm p).trans hpsum
  obtain ⟨VG, hVG0, hVGclosed, hPFR⟩ := entropic_pfr_group h2 hpG
  have hVGne : VG.Nonempty := ⟨0, hVG0⟩
  let V : Finset (Finset (Fin n)) := VG.map e.symm.toEmbedding
  have hVcard : V.card = VG.card := Finset.card_map _
  have hV0 : ∅ ∈ V := by
    refine Finset.mem_map.mpr ⟨0, hVG0, ?_⟩
    exact he_symm_zero
  have hVclosed : ∀ A ∈ V, ∀ B ∈ V, symmDiff A B ∈ V := by
    intro A hA B hB
    rcases Finset.mem_map.mp hA with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hB with ⟨y, hy, rfl⟩
    refine Finset.mem_map.mpr ⟨x + y, hVGclosed x hx y hy, ?_⟩
    exact he_symm_add x y
  -- Identify the entropy and convolution terms under `e`
  have hent_pG : ent pG = ∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S) := by
    unfold ent pG
    exact Equiv.sum_comp e.symm (fun S => p S * Real.logb 2 (1 / p S))
  have hent_U : ent (unif VG) = Real.logb 2 (V.card : ℝ) := by
    rw [ent_unif hVGne, hVcard]
  have hconv_pp : ∀ S : Finset (Fin n),
      conv pG pG (e S) = ∑ A : Finset (Fin n), p A * p (symmDiff S A) := by
    intro S
    unfold conv pG
    rw [← Equiv.sum_comp e (fun x => p (e.symm x) * p (e.symm (e S + x)))]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [e.symm_apply_apply, ← he_add S A, e.symm_apply_apply]
  have hent_pp : ent (conv pG pG) =
      ∑ S : Finset (Fin n),
        (∑ A : Finset (Fin n), p A * p (symmDiff S A)) *
          Real.logb 2 (1 / (∑ A : Finset (Fin n), p A * p (symmDiff S A))) := by
    unfold ent
    rw [← Equiv.sum_comp e (fun x => conv pG pG x * Real.logb 2 (1 / conv pG pG x))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hconv_pp S]
  have hconv_pU : ∀ S : Finset (Fin n),
      conv pG (unif VG) (e S) = ∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ) := by
    intro S
    rw [conv_comm h2]
    unfold conv unif pG
    have hterm : ∀ x : Fin n → ZMod 2,
        (if x ∈ VG then (1 : ℝ) / (VG.card : ℝ) else 0) * p (e.symm (e S + x)) =
        if x ∈ VG then p (symmDiff S (e.symm x)) / (V.card : ℝ) else 0 := by
      intro x
      split_ifs
      · rw [he_symm_add, e.symm_apply_apply, hVcard]; ring
      · simp
    simp_rw [hterm, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ VG) = VG := by ext x; simp
    rw [hfilt, Finset.sum_map]
    rfl
  have hent_pU : ent (conv pG (unif VG)) =
      ∑ S : Finset (Fin n),
        (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ)) *
          Real.logb 2 (1 / (∑ A ∈ V, p (symmDiff S A) / (V.card : ℝ))) := by
    unfold ent
    rw [← Equiv.sum_comp e (fun x => conv pG (unif VG) x * Real.logb 2 (1 / conv pG (unif VG) x))]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hconv_pU S]
  refine ⟨V, hV0, hVclosed, ?_⟩
  unfold rdist at hPFR
  rw [hent_pU, hent_pG, hent_U, hent_pp] at hPFR
  linarith

end OMA.EntropicPFR

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R3.H1 :=
  OMA.EntropicPFR.entropic_pfr_finset
