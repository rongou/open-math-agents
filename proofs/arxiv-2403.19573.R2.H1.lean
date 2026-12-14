import OMAReductions.R_arxiv_2403_19573_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/arxiv-2403.19573.R1.H1.lean (same-root step reuse)

-- Source step: arxiv-2403.19573.R1.H1
-- Source proof: proofs/arxiv-2403.19573.R1.H1.lean (Git blob e94c348d39935c0074965a446285626801bde02f)
-- Target step: arxiv-2403.19573.R2.H1
-- Normalized body SHA-256: 138e5fff339dc8e470eeb4cfc9684be606cee7d478f1daa20b5a0fc37f42efef
-- Corpus commit: 0b255468236cc12885629528c3dc5ada1aa75e68
-- Elaborate against the pinned OMA environment to confirm definitional equality.

namespace _oma_reuse_08e00706a1a1c922e2d9ab95

section
/-! Coefficientwise inclusion–exclusion for the actual canonical coloring count. -/

open Finset SimpleGraph
open OMA.S_arxiv_2403_19573

namespace StableTree.Bridge

/-- Inclusion–exclusion on any finite indexed collection of forbidden events. -/
theorem countAvoid {α ι : Type*} [Finite α] (indices : Finset ι) (B : ι → α → Prop) :
    (Nat.card {x : α // ∀ i ∈ indices, ¬ B i x} : ℤ) =
      ∑ s ∈ indices.powerset, (-1 : ℤ)^s.card * Nat.card {x : α // ∀ i ∈ s, B i x} := by
  classical
  letI := Fintype.ofFinite α
  let U (i : ι) := univ.filter (B i)
  have hN : indices.inf (fun i => (U i)ᶜ) = univ.filter (fun x => ∀ i ∈ indices, ¬ B i x) := by
    ext x
    simp [Finset.mem_inf, U]
  have hY (s : Finset ι) : s.inf U = univ.filter (fun x => ∀ i ∈ s, B i x) := by
    ext x
    simp [Finset.mem_inf, U]
  simpa only [hN, hY, Nat.card_eq_fintype_card, Fintype.card_subtype] using
    Finset.inclusion_exclusion_card_inf_compl indices U

abbrev Pair (n : ℕ) := Fin n × Fin n

/-- An edge occurs once, with its smaller endpoint first. -/
noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Pair n) := by
  classical
  exact univ.filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

@[simp] theorem mem_edges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Pair n} :
    e ∈ edges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by classical simp [edges]

/-- Lean places the final one outside the vertex sum in the canonical definition. -/
abbrev Assignment (n d : ℕ) :=
  {c : Fin n → Fin (d+1) // (∑ v, (c v).val) + 1 = d}

def bad {n d : ℕ} (e : Pair n) (c : Assignment n d) : Prop := c.val e.1 = c.val e.2

private def properEquiv {n d : ℕ} (G : SimpleGraph (Fin n)) :
    {c : G.Coloring (Fin (d+1)) // (∑ v, (c v).val + 1) = d} ≃
    {c : Assignment n d // ∀ e ∈ edges G, ¬ bad e c} where
  toFun c := ⟨⟨c.val, c.property⟩, fun _ h => c.val.valid (mem_edges.mp h).2⟩
  invFun c := ⟨.mk c.val.val (by
    intro v w h
    rcases lt_or_gt_of_ne h.ne with hvw | hwv
    · exact c.property (v,w) (mem_edges.mpr ⟨hvw,h⟩)
    · exact Ne.symm (c.property (w,v) (mem_edges.mpr ⟨hwv,h.symm⟩))), c.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The given `principalCoeff` equals the alternating count of assignments that are
monochromatic on all the selected edges. -/
theorem principalCoeff_edges {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    (principalCoeff G d : ℤ) = ∑ s ∈ (edges G).powerset, (-1 : ℤ)^s.card *
      Nat.card {c : Assignment n d // ∀ e ∈ s, bad e c} := by
  rw [principalCoeff, Nat.card_congr (properEquiv G)]
  exact countAvoid (edges G) bad

def selected {n : ℕ} (s : Finset (Pair n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun v w => (v,w) ∈ s)

private theorem equal_on_walk {V α : Type*} {G : SimpleGraph V} (c : V → α)
    (h : ∀ {v w}, G.Adj v w → c v = c w) {v w : V} (p : G.Walk v w) : c v = c w := by
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h e).trans ih

private def descend {n d : ℕ} {s : Finset (Pair n)}
    (c : {c : Assignment n d // ∀ e ∈ s, bad e c}) :
    (selected s).ConnectedComponent → Fin (d+1) :=
  ConnectedComponent.lift c.val.val (fun _ _ p _ => equal_on_walk c.val.val (by
    intro v w h
    rcases h.2 with hvw | hwv
    · exact c.property (v,w) hvw
    · exact (c.property (w,v) hwv).symm) p)

noncomputable def componentSize {n : ℕ} (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) : ℕ := by
  classical
  exact (univ.filter (fun v => H.connectedComponentMk v = C)).card

noncomputable def componentWeight {n d : ℕ} (H : SimpleGraph (Fin n))
    (f : H.ConnectedComponent → Fin (d+1)) : ℕ := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  exact ∑ C, componentSize H C * (f C).val

theorem weight_eq {n d : ℕ} (H : SimpleGraph (Fin n)) (f : H.ConnectedComponent → Fin (d+1)) :
    componentWeight H f = ∑ v, (f (H.connectedComponentMk v)).val := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  unfold componentWeight
  calc
    _ = ∑ C : H.ConnectedComponent, ∑ v : Fin n, if H.connectedComponentMk v = C then (f C).val else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      rw [← Finset.sum_filter]
      simp [componentSize]
    _ = ∑ v : Fin n, ∑ C : H.ConnectedComponent, if H.connectedComponentMk v = C then (f C).val else 0 :=
      Finset.sum_comm
    _ = _ := by simp

private def componentEquiv {n d : ℕ} (s : Finset (Pair n)) :
    {c : Assignment n d // ∀ e ∈ s, bad e c} ≃
    {f : (selected s).ConnectedComponent → Fin (d+1) // componentWeight (selected s) f + 1 = d} where
  toFun c := ⟨descend c, by rw [weight_eq]; exact c.val.property⟩
  invFun f := ⟨⟨fun v => f.val ((selected s).connectedComponentMk v), by
    rw [← weight_eq]; exact f.property⟩, by
    rintro ⟨v,w⟩ h
    change f.val ((selected s).connectedComponentMk v) = f.val ((selected s).connectedComponentMk w)
    by_cases heq : v=w
    · rw [heq]
    · apply congrArg f.val
      exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := selected s) ⟨heq, Or.inl h⟩⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext C
    exact ConnectedComponent.ind (fun _ => rfl) C

/-- Coefficientwise component-size form of inclusion–exclusion. Each independent component
color contributes its value times the number of vertices in that component. -/
theorem principalCoeff_components {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :
    (principalCoeff G d : ℤ) = ∑ s ∈ (edges G).powerset, (-1 : ℤ)^s.card *
      Nat.card {f : (selected s).ConnectedComponent → Fin (d+1) // componentWeight (selected s) f + 1 = d} := by
  rw [principalCoeff_edges]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_congr (componentEquiv s)]


end StableTree.Bridge
end

section
/-! The canonical coloring coefficients as a single rational expression of formal series. -/

open Finset SimpleGraph PowerSeries
open OMA.S_arxiv_2403_19573

namespace StableTree.Bridge

abbrev FPS := PowerSeries ℚ

private noncomputable def finiteGeom (k N : ℕ) : FPS :=
  ∑ a : Fin N, ((X : FPS)^k)^a.val

private theorem finiteGeom_mul (k N : ℕ) :
    finiteGeom k N * (1-(X : FPS)^k) = 1-((X : FPS)^k)^N := by
  classical
  induction N with
  | zero => simp [finiteGeom]
  | succ N ih =>
    have he : finiteGeom k (N+1) = finiteGeom k N + ((X : FPS)^k)^N := by
      simp only [finiteGeom, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [he, add_mul, ih, pow_succ]
    ring

private theorem geometric_dvd (k N : ℕ) (hk : 0 < k) :
    (X : FPS)^N ∣ (1-(X : FPS)^k)⁻¹ - finiteGeom k N := by
  let A : FPS := 1-X^k
  have hinv : A*A⁻¹=1 := by
    apply PowerSeries.mul_inv_cancel
    simp [A, ne_of_gt hk]
  change X^N ∣ A⁻¹-finiteGeom k N
  have h : A⁻¹-finiteGeom k N = ((X : FPS)^k)^N*A⁻¹ := by
    calc
      _ = A⁻¹-finiteGeom k N*(A*A⁻¹) := by rw [hinv, mul_one]
      _ = (1-finiteGeom k N*A)*A⁻¹ := by ring
      _ = _ := by change (1-finiteGeom k N*(1-(X : FPS)^k))*A⁻¹ = _; rw [finiteGeom_mul]; ring
  rw [h, ← pow_mul]
  apply dvd_mul_of_dvd_left
  exact pow_dvd_pow X (Nat.le_mul_of_pos_left N hk)

private theorem prod_dvd_difference {ι : Type*} (D : FPS) (s : Finset ι) (f g : ι → FPS)
    (h : ∀ i ∈ s, D ∣ f i-g i) : D ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hab := h a (mem_insert_self ..)
    have hrest := ih fun i hi => h i (mem_insert_of_mem hi)
    have hrewrite : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a*((∏ i ∈ s, f i) - ∏ i ∈ s, g i)+(f a-g a)*(∏ i ∈ s, g i) := by ring
    rw [hrewrite]
    exact dvd_add (dvd_mul_of_dvd_right hrest _) (dvd_mul_of_dvd_left hab _)

theorem componentSize_pos {n : ℕ} (H : SimpleGraph (Fin n)) (C : H.ConnectedComponent) :
    0 < componentSize H C := by
  classical
  induction C using ConnectedComponent.ind with
  | h v => exact Finset.card_pos.mpr ⟨v, by simp⟩

/-- Product of the geometric factors indexed by the components of `H`. -/
noncomputable def componentProduct {n : ℕ} (H : SimpleGraph (Fin n)) : FPS := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  exact ∏ C, (1-X^(componentSize H C) : FPS)⁻¹

private noncomputable def finiteProduct {n : ℕ} (H : SimpleGraph (Fin n)) (N : ℕ) : FPS := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  exact ∏ C, finiteGeom (componentSize H C) N

private theorem finite_count {n : ℕ} (H : SimpleGraph (Fin n)) (d : ℕ) :
    coeff d (X * finiteProduct H (d+1)) = (Nat.card
      {f : H.ConnectedComponent → Fin (d+1) // componentWeight H f + 1 = d} : ℚ) := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  have term (f : H.ConnectedComponent → Fin (d+1)) :
      (X : FPS) * (∏ C, (X^(componentSize H C) : FPS)^(f C).val) = X^(componentWeight H f + 1) := by
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, componentWeight, pow_succ']
  unfold finiteProduct finiteGeom
  rw [Fintype.prod_sum, Finset.mul_sum, map_sum]
  simp_rw [term, coeff_X_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [eq_comm, Finset.sum_boole]

/-- The coefficient of the honest, untruncated product is the canonical component count. -/
theorem product_count {n : ℕ} (H : SimpleGraph (Fin n)) (d : ℕ) :
    coeff d (X * componentProduct H) = (Nat.card
      {f : H.ConnectedComponent → Fin (d+1) // componentWeight H f + 1 = d} : ℚ) := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  have hd : (X : FPS)^(d+1) ∣ componentProduct H - finiteProduct H (d+1) :=
    prod_dvd_difference _ univ _ _ (fun C _ => geometric_dvd _ _ (componentSize_pos H C))
  have hX := dvd_mul_of_dvd_right hd (X : FPS)
  have hcoeff := PowerSeries.X_pow_dvd_iff.mp hX d (Nat.lt_succ_self _)
  rw [mul_sub, map_sub, sub_eq_zero] at hcoeff
  exact hcoeff.trans (finite_count H d)

/-- All coefficients of the exact canonical definition, in one formal identity. -/
theorem canonical_series {n : ℕ} (G : SimpleGraph (Fin n)) :
    (PowerSeries.mk (fun d => (principalCoeff G d : ℚ)) : FPS) =
      ∑ s ∈ (edges G).powerset, ((-1 : ℚ)^s.card) • (X * componentProduct (selected s)) := by
  apply PowerSeries.ext
  intro d
  simp only [coeff_mk, map_sum, map_smul, smul_eq_mul, product_count]
  exact_mod_cast principalCoeff_components G d


end StableTree.Bridge
end

section
/-! Equality of the canonical coefficient sequence is equivalent to equality of the
ordinary zero-based forest rational functions, even when the graph orders differ. -/

open Finset SimpleGraph PowerSeries
open scoped RatFunc
open OMA.S_arxiv_2403_19573

namespace StableTree.Bridge

abbrev RF := RatFunc ℚ
abbrev LS := LaurentSeries ℚ

noncomputable def rComponent {n : ℕ} (H : SimpleGraph (Fin n)) : RF := by
  classical
  letI := Fintype.ofFinite H.ConnectedComponent
  exact ∏ C, (1-RatFunc.X^(componentSize H C) : RF)⁻¹

/-- The rational function for unshifted, nonnegative colors. -/
noncomputable def forestRational {n : ℕ} (G : SimpleGraph (Fin n)) : RF :=
  ∑ s ∈ (edges G).powerset, (-1 : RF)^s.card * rComponent (selected s)

private lemma embedX : algebraMap FPS LS PowerSeries.X = algebraMap RF LS RatFunc.X :=
  (PowerSeries.coe_X (R := ℚ)).trans RatFunc.coe_X.symm

private lemma embedGeom (k : ℕ) (hk : 0<k) :
    algebraMap FPS LS ((1-(X : FPS)^k)⁻¹) = algebraMap RF LS ((1-(RatFunc.X : RF)^k)⁻¹) := by
  let A : FPS := 1-X^k
  have hI : A*A⁻¹=1 := PowerSeries.mul_inv_cancel A (by simp [A, ne_of_gt hk])
  have h : algebraMap FPS LS A * algebraMap FPS LS A⁻¹ = 1 := by
    rw [← map_mul, hI, map_one]
  have hn : algebraMap FPS LS A ≠ 0 := by intro hz; simp [hz] at h
  have hi : algebraMap FPS LS A⁻¹ = (algebraMap FPS LS A)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [h, mul_inv_cancel₀ hn]
  change algebraMap FPS LS A⁻¹ = _
  rw [hi]
  simp only [A, map_sub, map_one, map_pow, map_inv₀, embedX]

private lemma embedComponent {n : ℕ} (H : SimpleGraph (Fin n)) :
    algebraMap FPS LS (componentProduct H) = algebraMap RF LS (rComponent H) := by
  classical
  unfold componentProduct rComponent
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  exact fun C _ => embedGeom _ (componentSize_pos H C)

theorem canonical_laurent {n : ℕ} (G : SimpleGraph (Fin n)) :
    algebraMap FPS LS (PowerSeries.mk (fun d => (principalCoeff G d : ℚ))) =
    algebraMap RF LS (RatFunc.X * forestRational G) := by
  classical
  rw [canonical_series, forestRational, Finset.mul_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, embedX, embedComponent]
  ring

/-- One may use the ordinary unshifted rational function to compare the original
canonical coefficients of any two graphs, without assuming their orders agree. -/
theorem principalCoeff_iff_rational {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) :
    (∀ d, principalCoeff G d = principalCoeff H d) ↔ forestRational G = forestRational H := by
  constructor
  · intro h
    have hmk : (PowerSeries.mk (fun d => (principalCoeff G d : ℚ)) : FPS) =
        PowerSeries.mk (fun d => (principalCoeff H d : ℚ)) := by
      apply PowerSeries.ext
      intro d
      simp [h]
    have he := congrArg (algebraMap FPS LS) hmk
    rw [canonical_laurent, canonical_laurent] at he
    exact mul_left_cancel₀ RatFunc.X_ne_zero ((algebraMap RF LS).injective he)
  · intro h
    have he := (canonical_laurent G).trans (by rw [h, ← canonical_laurent H])
    have hmk := HahnSeries.ofPowerSeries_injective (R := ℚ) (Γ := ℤ) he
    intro d
    have hc := congrArg (PowerSeries.coeff d) hmk
    simp only [PowerSeries.coeff_mk] at hc
    exact_mod_cast hc


end StableTree.Bridge
end

section
/-! A simple-pole evaluation rule for finite sums of component-size products. -/

open Finset Polynomial

namespace StableTree.Bridge

private noncomputable abbrev ev (z : ℂ) (P : Polynomial ℚ) := P.eval₂ (algebraMap ℚ ℂ) z

/-- The reduced denominator is regular at `z` and the rational function takes value `v`. -/
def HasValue (z : ℂ) (r : RF) (v : ℂ) : Prop :=
  r.denom.eval₂ (algebraMap ℚ ℂ) z ≠ 0 ∧ RatFunc.eval (algebraMap ℚ ℂ) z r = v

lemma val_zero (z : ℂ) : HasValue z 0 0 := by simp [HasValue]
lemma val_one (z : ℂ) : HasValue z 1 1 := by simp [HasValue]

lemma val_C (z : ℂ) (w : ℚ) : HasValue z (RatFunc.C w) (w : ℂ) := by
  constructor
  · rw [RatFunc.denom_C, eval₂_one]; exact one_ne_zero
  · rw [RatFunc.eval_C]; rfl

lemma val_add {z : ℂ} {r s : RF} {u v : ℂ}
    (hr : HasValue z r u) (hs : HasValue z s v) : HasValue z (r+s) (u+v) := by
  constructor
  · intro he
    have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_add_dvd r s) he
    rw [Polynomial.eval₂_mul] at hh
    exact (mul_ne_zero hr.1 hs.1) hh
  · rw [RatFunc.eval_add _ _ hr.1 hs.1, hr.2, hs.2]

lemma val_mul {z : ℂ} {r s : RF} {u v : ℂ}
    (hr : HasValue z r u) (hs : HasValue z s v) : HasValue z (r*s) (u*v) := by
  constructor
  · intro he
    have hh := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z
      (RatFunc.denom_mul_dvd r s) he
    rw [Polynomial.eval₂_mul] at hh
    exact (mul_ne_zero hr.1 hs.1) hh
  · rw [RatFunc.eval_mul _ _ hr.1 hs.1, hr.2, hs.2]

lemma val_sum {ι : Type*} {z : ℂ} (I : Finset ι) (f : ι → RF) (v : ι → ℂ)
    (h : ∀ i ∈ I, HasValue z (f i) (v i)) : HasValue z (∑ i ∈ I, f i) (∑ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using val_zero z
  | @insert a s ha ih =>
    simpa [ha] using val_add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

lemma val_prod {ι : Type*} {z : ℂ} (I : Finset ι) (f : ι → RF) (v : ι → ℂ)
    (h : ∀ i ∈ I, HasValue z (f i) (v i)) : HasValue z (∏ i ∈ I, f i) (∏ i ∈ I, v i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using val_one z
  | @insert a s ha ih =>
    simpa [ha] using val_mul (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma val_poly (z : ℂ) (p : Polynomial ℚ) : HasValue z (p : RF) (ev z p) := by
  constructor
  · simp [RatFunc.coePolynomial_eq_algebraMap]
  · change RatFunc.eval _ z (algebraMap (Polynomial ℚ) RF p) = _
    simp [ev]

private lemma val_inv_poly {z : ℂ} (p : Polynomial ℚ) (hp : ev z p ≠ 0) :
    HasValue z ((p : RF)⁻¹) (ev z p)⁻¹ := by
  have reg : ev z ((p : RF)⁻¹).denom ≠ 0 := by
    intro h
    apply hp
    apply Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z (RatFunc.denom_div_dvd 1 p)
    simpa [ev] using h
  refine ⟨reg, ?_⟩
  have hpoly : (p : RF) ≠ 0 := by
    intro h
    have hE := (val_poly z p).2
    rw [h, RatFunc.eval_zero] at hE
    exact hp hE.symm
  have hm := RatFunc.eval_mul _ _ (val_poly z p).1 reg
  rw [mul_inv_cancel₀ hpoly, RatFunc.eval_one, (val_poly z p).2] at hm
  apply mul_left_cancel₀ hp
  rw [← hm, mul_inv_cancel₀ hp]

private noncomputable def denPoly (s : ℕ) : Polynomial ℚ := 1-X^s

private lemma denPoly_coe (s : ℕ) : ((denPoly s : Polynomial ℚ) : RF) = 1-RatFunc.X^s := by
  change algebraMap (Polynomial ℚ) RF (1-X^s) = _
  simp

lemma val_den (z : ℂ) (s : ℕ) : HasValue z (1-RatFunc.X^s) (1-z^s) := by
  simpa [denPoly_coe, ev, denPoly] using val_poly z (denPoly s)

lemma val_den_inv {z : ℂ} {k s : ℕ} (hz : IsPrimitiveRoot z k)
    (hp : 0<s) (hlt : s<2*k) (hne : s≠k) : HasValue z (1-(RatFunc.X : RF)^s)⁻¹ (1-z^s)⁻¹ := by
  have hpow : z^s ≠ 1 := by
    intro he
    obtain ⟨t, ht⟩ := (hz.pow_eq_one_iff_dvd s).mp he
    rcases t with _ | _ | t
    · simp_all
    · simp_all
    · rw [ht] at hlt
      nlinarith
  have he : ev z (denPoly s) = 1-z^s := by simp [ev, denPoly]
  have hn : ev z (denPoly s) ≠ 0 := by rw [he]; exact sub_ne_zero.mpr (Ne.symm hpow)
  rw [← denPoly_coe, ← he]
  exact val_inv_poly (denPoly s) hn

lemma den_ne_zero {k : ℕ} (hk : 0<k) : (1-(RatFunc.X : RF)^k) ≠ 0 := by
  rw [← denPoly_coe, RatFunc.coePolynomial_eq_algebraMap]
  apply RatFunc.algebraMap_ne_zero
  intro h
  have h0 := congrArg (fun p : Polynomial ℚ => p.eval 0) h
  simp [denPoly, ne_of_gt hk] at h0


end StableTree.Bridge
end

section
open Complex
namespace TreeSpecialization

theorem chord_norm (x : ℝ) (hx : 0 ≤ x) (hpi : x ≤ Real.pi) :
    ‖(1 : ℂ) - Complex.exp (((2*x:ℝ):ℂ) * Complex.I)‖ = 2*Real.sin x := by
  have s := Complex.sq_norm ((1:ℂ)-Complex.exp (((2*x:ℝ):ℂ)*Complex.I))
  rw [Complex.normSq_apply] at s
  simp only [Complex.sub_re,Complex.one_re,Complex.exp_ofReal_mul_I_re,
    Complex.sub_im,Complex.one_im,Complex.exp_ofReal_mul_I_im,zero_sub] at s
  have c := Real.sin_sq_add_cos_sq (2*x)
  have w := Real.cos_two_mul_eq_one_sub x
  have pos := Real.sin_nonneg_of_nonneg_of_le_pi hx hpi
  have normpos := norm_nonneg ((1:ℂ)-Complex.exp (((2*x:ℝ):ℂ)*Complex.I))
  nlinarith [sq_nonneg (‖(1:ℂ)-Complex.exp (((2*x:ℝ):ℂ)*Complex.I)‖ - 2*Real.sin x)]

noncomputable def spiderRoot (k : ℕ) : ℂ :=
  Complex.exp (((2*(Real.pi/(k:ℝ)):ℝ):ℂ)*Complex.I)

theorem chord_at_power (k s : ℕ) (hk : 0 < k) (hs : s ≤ k) :
    ‖1 - (spiderRoot k)^s‖ = 2*Real.sin ((s:ℝ)*(Real.pi/k)) := by
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk
  have sr : (s:ℝ) ≤ k := by exact_mod_cast hs
  have angle : (s:ℝ)*(Real.pi/k) ≤ Real.pi := by
    rw [← mul_div_assoc, div_le_iff₀ hkr]
    nlinarith [mul_nonneg (sub_nonneg.mpr sr) Real.pi_pos.le]
  rw [spiderRoot,← Complex.exp_nat_mul]
  convert chord_norm ((s:ℝ)*(Real.pi/k)) (by positivity) angle using 3 <;> push_cast <;> ring

theorem chord_bounds {k : ℕ} (hk : 38 ≤ k) :
    0 < ‖1 - spiderRoot k‖ ∧ ‖1 - spiderRoot k‖ ≤ 1/6 ∧
    ∀ s : ℕ, 0 < s → s < k → ‖1 - spiderRoot k‖ ≤ ‖1 - (spiderRoot k)^s‖ := by
  have kr : (38:ℝ) ≤ k := by exact_mod_cast hk
  have kp : 0 < (k:ℝ) := by linarith
  let a := Real.pi / (k:ℝ)
  have ap : 0 < a := div_pos Real.pi_pos kp
  have ka : (k:ℝ)*a = Real.pi := by dsimp [a]; field_simp
  have half : a ≤ Real.pi/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr kr) ap.le]
  have base : ‖1-spiderRoot k‖ = 2*Real.sin a := by
    simpa [a] using chord_at_power k 1 (by omega) (by omega)
  rw [base]
  refine ⟨by have := Real.sin_pos_of_pos_of_lt_pi ap (by linarith [Real.pi_pos]); positivity, ?_, ?_⟩
  · have h := Real.sin_le ap.le
    nlinarith [Real.pi_lt_d2, mul_nonneg (sub_nonneg.mpr kr) ap.le]
  · intro s hs hu
    rw [chord_at_power k s (by omega) (by omega)]
    change 2*Real.sin a ≤ 2*Real.sin ((s:ℝ)*a)
    have lo : (1:ℝ) ≤ s := by exact_mod_cast hs
    have hi : (s:ℝ)+1 ≤ k := by exact_mod_cast hu
    have left : a ≤ (s:ℝ)*a := by nlinarith [mul_nonneg (sub_nonneg.mpr lo) ap.le]
    have right : a ≤ Real.pi-(s:ℝ)*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) ap.le]
    by_cases h : (s:ℝ)*a ≤ Real.pi/2
    · linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ a) h left]
    · have z := Real.sin_le_sin_of_le_of_le_pi_div_two
               (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ a) (by linarith : Real.pi-(s:ℝ)*a ≤ Real.pi/2) right
      rw [Real.sin_pi_sub] at z
      linarith

end TreeSpecialization
end

section
open scoped BigOperators
namespace TreeSpecialization

theorem third_tail (n : ℕ) :
    ∑ i ∈ Finset.range n, (1/3 : ℝ)^(i+1) ≤ 1/2 := by
  have e (m : ℕ) : ∑ i ∈ Finset.range m, (1/3 : ℝ)^(i+1) =
      (1-(1/3 : ℝ)^m)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [e]
  have := pow_nonneg (by norm_num : 0 ≤ (1/3:ℝ)) n
  linarith

/-- A normalized path recurrence with a geometrically small tail has no zeros. -/
theorem recurrence_nonzero (b f : ℕ → ℂ) (N : ℕ) (start : f 0 = 1)
    (coeff : ∀ i, i+2 ≤ N → ‖b (i+2)‖ ≤ (1/6:ℝ)^(i+1))
    (step : ∀ m < N, f (m+1) = f m +
      ∑ i ∈ Finset.range m, b (i+2) * f (m-1-i)) :
    ∀ m ≤ N, f m ≠ 0 := by
  have induct (m : ℕ) (hm : m ≤ N) :
      f m ≠ 0 ∧ ∀ i ≤ m, ‖f i‖ ≤ (2:ℝ)^(m-i) * ‖f m‖ := by
    induction m with
    | zero =>
      simp [start]
    | succ m ih =>
      obtain ⟨nonzero, old⟩ := ih (by omega)
      have term (i : ℕ) (hi : i ∈ Finset.range m) :
          ‖b (i+2) * f (m-1-i)‖ ≤ (1/3:ℝ)^(i+1)*‖f m‖ := by
        have im := Finset.mem_range.mp hi
        have index : m-(m-1-i) = i+1 := by omega
        have prev := old (m-1-i) (by omega)
        rw [index] at prev
        rw [norm_mul]
        calc
          _ ≤ (1/6:ℝ)^(i+1) * ((2:ℝ)^(i+1) * ‖f m‖) :=
            mul_le_mul (coeff i (by omega)) prev (norm_nonneg _) (by positivity)
          _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
      have total : ‖∑ i ∈ Finset.range m, b (i+2) * f (m-1-i)‖ ≤ (1/2:ℝ)*‖f m‖ := by
        calc
          _ ≤ ∑ i ∈ Finset.range m, ‖b (i+2) * f (m-1-i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Finset.range m, (1/3:ℝ)^(i+1)*‖f m‖ := Finset.sum_le_sum term
          _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (third_tail m) (norm_nonneg _)
      have grow : ‖f m‖ ≤ 2*‖f (m+1)‖ := by
        have q := norm_sub_norm_le (f m) (f (m+1))
        rw [step m (by omega), sub_add_cancel_left, norm_neg] at q
        rw [← step m (by omega)] at q
        linarith
      refine ⟨?_, ?_⟩
      · intro h
        rw [h, norm_zero, mul_zero] at grow
        exact nonzero (norm_le_zero_iff.mp grow)
      · intro i hi
        by_cases eq : i = m+1
        · simp [eq]
        have im : i ≤ m := by omega
        have ex : m+1-i = (m-i)+1 := by omega
        calc
          _ ≤ (2:ℝ)^(m-i)*‖f m‖ := old i im
          _ ≤ (2:ℝ)^(m-i)*(2*‖f (m+1)‖) :=
            mul_le_mul_of_nonneg_left grow (by positivity)
          _ = _ := by rw [ex,pow_succ]; ring
  exact fun m hm => (induct m hm).1

end TreeSpecialization
end

section
open scoped BigOperators
namespace TreeSpecialization

noncomputable def pathAt (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | m+1 => (1-z)⁻¹ * pathAt z m + ∑ i ∈ Finset.range m,
        ((-1:ℂ)^(i+1)/(1-z^(i+2))) * pathAt z (m-1-i)
termination_by m => m
decreasing_by all_goals omega

theorem pathAt_spiderRoot_ne_zero {k m : ℕ} (big : 38 ≤ k) (small : m < k) :
    pathAt (spiderRoot k) m ≠ 0 := by
  let z := spiderRoot k
  have ⟨near,hsmall,closest⟩ := chord_bounds big
  have nz : 1-z ≠ 0 := norm_pos_iff.mp near
  let f (s : ℕ) := pathAt z s * (1-z)^s
  let b (s : ℕ) := ((-1:ℂ)^(s-1)/(1-z^s)) * (1-z)^s
  have init : f 0 = 1 := by simp [f,pathAt]
  have bound (i : ℕ) (hi : i+2 ≤ m) : ‖b (i+2)‖ ≤ (1/6:ℝ)^(i+1) := by
    have lo : ‖1-z‖ ≤ ‖1-z^(i+2)‖ := closest _ (by omega) (by omega)
    have denom : 0 < ‖1-z^(i+2)‖ := lt_of_lt_of_le near lo
    simp only [b,norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_div]
    calc
      _ = (‖1-z‖^(i+1) * ‖1-z‖) / ‖1-z^(i+2)‖ := by rw [show i+2=(i+1)+1 by omega, pow_succ ‖1-z‖]; ring
      _ ≤ ‖1-z‖^(i+1) := (div_le_iff₀ denom).mpr (mul_le_mul_of_nonneg_left lo (by positivity))
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hsmall _
    all_goals simp [one_div]
  have recurse (u : ℕ) (hu : u < m) :
      f (u+1) = f u + ∑ i ∈ Finset.range u, b (i+2)*f (u-1-i) := by
    unfold f
    rw [pathAt,add_mul,Finset.sum_mul]
    congr 1
    · rw [pow_succ]; field_simp
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have kpow : (1-z)^(u+1) = (1-z)^(i+2)*(1-z)^(u-1-i) := by
        rw [← pow_add]; congr 1; omega
      simp only [kpow,b,show i+2-1 = i+1 by omega]
      ring
  have nonzero := recurrence_nonzero b f m init bound recurse m le_rfl
  intro h
  exact nonzero (by simp [f,z,h])

end TreeSpecialization
end

section
open Polynomial
open scoped BigOperators
namespace TreeSpecialization

noncomputable def armPolynomial (f : ℕ → ℂ) (a : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (a+1), monomial i (f i)

theorem arm_coeff (f : ℕ → ℂ) (a i : ℕ) :
    (armPolynomial f a).coeff i = if i ≤ a then f i else 0 := by
  classical
  simp [armPolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    Nat.lt_succ_iff]

theorem product_difference {ι : Type} [DecidableEq ι]
    (s : Finset ι) (P Q : ι → ℂ[X]) (j : ℕ)
    (pzero : ∀ i, (P i).coeff 0 = 1) (qzero : ∀ i, (Q i).coeff 0 = 1)
    (lower : ∀ i k, k < j → (P i).coeff k = (Q i).coeff k) :
    ∃ U : ℂ[X], (∏ i ∈ s, P i) - (∏ i ∈ s, Q i) = X^j * U ∧
      U.coeff 0 = ∑ i ∈ s, ((P i).coeff j - (Q i).coeff j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨U,hU,hU0⟩ := ih
    obtain ⟨B,hB⟩ : X^j ∣ P i - Q i := X_pow_dvd_iff.mpr (by
      intro d hd
      simp [lower i d hd])
    have hb := congrArg (fun p : ℂ[X] => p.coeff j) hB
    have hB0 : (P i).coeff j - (Q i).coeff j = B.coeff 0 := by
      simpa [coeff_X_pow_mul'] using hb
    refine ⟨B*(∏ u ∈ s, P u) + Q i*U, ?_, ?_⟩
    · rw [Finset.prod_insert hi, Finset.prod_insert hi]
      calc _ = (P i-Q i)*(∏ u ∈ s, P u) + Q i*((∏ u ∈ s, P u)-(∏ u ∈ s, Q u)) := by ring
           _ = _ := by rw [hB,hU]; ring
    · simp [Finset.sum_insert hi, mul_coeff_zero, coeff_zero_prod, pzero, qzero, hU0, hB0]

/-- The first discrepancy between two arm profiles changes only the coefficient
arising from a tail cut on a single arm. -/
theorem trimmed_arms_first_difference {r : ℕ} (a b : Fin r → ℕ) (f : ℕ → ℂ)
    (one : f 0 = 1) (L : ℕ) (trunc : ∀ t, min (a t) L = min (b t) L) :
    (∏ t, armPolynomial f (a t)).coeff (L+1) -
      (∏ t, armPolynomial f (b t)).coeff (L+1) =
      ∑ t, ((if L+1 ≤ a t then f (L+1) else 0) -
            (if L+1 ≤ b t then f (L+1) else 0)) := by
  classical
  obtain ⟨U,h,h0⟩ := product_difference Finset.univ
    (fun t => armPolynomial f (a t)) (fun t => armPolynomial f (b t)) (L+1)
    (by intro i; simp [arm_coeff,one]) (by intro i; simp [arm_coeff,one]) (by
      intro t k hk
      have eq := trunc t
      have co : k ≤ a t ↔ k ≤ b t := by omega
      simp [arm_coeff,co])
  have c := congrArg (fun p : ℂ[X] => p.coeff (L+1)) h
  simpa [coeff_X_pow_mul', h0,arm_coeff] using c

end TreeSpecialization
end

section
open Polynomial
open scoped BigOperators
namespace TreeSpecialization

def longArms {r : ℕ} (a : Fin r → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => j ≤ a i)).card

theorem first_difference_separates {r : ℕ} (a b : Fin r → ℕ) (f : ℕ → ℂ)
    (one : f 0 = 1) (L : ℕ) (trunc : ∀ i, min (a i) L = min (b i) L)
    (counts : longArms a (L+1) ≠ longArms b (L+1)) (nonzero : f (L+1) ≠ 0) :
    (∏ t, armPolynomial f (a t)).coeff (L+1) ≠
      (∏ t, armPolynomial f (b t)).coeff (L+1) := by
  classical
  have constantSum (v : Fin r → ℕ) :
      (∑ t, (if L+1 ≤ v t then f (L+1) else 0)) =
      (longArms v (L+1):ℂ)*f (L+1) := by
    rw [← Finset.sum_filter]
    simp [longArms,nsmul_eq_mul]
  have h := trimmed_arms_first_difference a b f one L trunc
  rw [Finset.sum_sub_distrib,constantSum,constantSum,← sub_mul] at h
  intro he
  rw [he,sub_self] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_right nonzero
  apply counts
  exact_mod_cast sub_eq_zero.mp hz

theorem first_difference_at_root {k L r : ℕ} (a b : Fin r → ℕ)
    (hk : 38 ≤ k) (hj : L+1 < k) (trunc : ∀ i, min (a i) L = min (b i) L)
    (counts : longArms a (L+1) ≠ longArms b (L+1)) :
    (∏ t, armPolynomial (pathAt (spiderRoot k)) (a t)).coeff (L+1) ≠
      (∏ t, armPolynomial (pathAt (spiderRoot k)) (b t)).coeff (L+1) :=
  first_difference_separates a b _ (by simp [pathAt]) _ trunc counts
    (pathAt_spiderRoot_ne_zero hk hj)

end TreeSpecialization
end

section
open Polynomial
open scoped BigOperators
namespace TreeSpecialization

theorem profile_difference {r : ℕ} (a b : Fin r → ℕ) (ma : Monotone a) (mb : Monotone b)
    (i : Fin r) (before : ∀ t < i, a t = b t) (atI : a i < b i)
    (same : ∑ t, a t = ∑ t, b t) (large : 75 ≤ 1+∑ t, a t) :
    let L := a i
    let n := 1+∑ t, a t
    let k := n-(L+1)
    L+1 < k ∧ (∏ t, armPolynomial (pathAt (spiderRoot k)) (a t)).coeff (L+1) ≠
      (∏ t, armPolynomial (pathAt (spiderRoot k)) (b t)).coeff (L+1) := by
  classical
  dsimp only
  have tlt : ∃ t, b t < a t := by
    by_contra! h
    have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => h t)
      ⟨i,Finset.mem_univ i,atI⟩
    omega
  obtain ⟨t, ht⟩ := tlt
  have it : i < t := by
    by_contra! no
    rcases lt_or_eq_of_le no with h | h
    · rw [before t h] at ht; omega
    · subst t; omega
  have both : b i + b t ≤ ∑ j, b j := by
    calc
      _ = ∑ j ∈ ({i,t} : Finset (Fin r)), b j := by simp [it.ne]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have bt := mb it.le
  have hj : a i+1 < 1+∑ t, a t - (a i+1) := by omega
  have hk : 38 ≤ 1+∑ t, a t - (a i+1) := by omega
  refine ⟨hj, first_difference_at_root a b hk hj ?_ ?_⟩
  · intro x
    by_cases h : x < i
    · rw [before x h]
    · have lo := ma (le_of_not_gt h)
      have hi := mb (le_of_not_gt h)
      omega
  · let A := Finset.univ.filter (fun t => a i+1 ≤ a t)
    let B := Finset.univ.filter (fun t => a i+1 ≤ b t)
    have incl : A ⊆ B := by
      simp only [A,B, Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
      intro x h
      by_cases xi : x < i
      · rwa [← before x xi]
      · have := mb (le_of_not_gt xi); omega
    have inB : i ∈ B := by simpa [B] using atI
    have notA : i ∉ A := by simp [A]
    have lt : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨incl, fun eq => notA (eq ▸ inB)⟩)
    exact lt.ne


end TreeSpecialization
end

section
open Finset Polynomial
open StableTree.Bridge
namespace TreeSpecialization

noncomputable def pathRatio : ℕ → RF
  | 0 => 1
  | m+1 => (1-RatFunc.X)⁻¹ * pathRatio m + ∑ i ∈ range m,
        ((-1:RF)^(i+1)/(1-RatFunc.X^(i+2))) * pathRatio (m-1-i)
termination_by m => m
decreasing_by all_goals omega

lemma sign_regular (z : ℂ) (i : ℕ) : HasValue z ((-1:RF)^i) ((-1:ℂ)^i) := by
  simpa using val_C z ((-1:ℚ)^i)

theorem pathRatio_regular {k : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z k) (s : ℕ) (hs : s < k) :
    HasValue z (pathRatio s) (pathAt z s) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simpa [pathRatio,pathAt] using val_one z
    | succ m =>
      rw [pathRatio,pathAt]
      apply val_add
      · apply val_mul _ (ih m (by omega) (by omega))
        simpa using val_den_inv (s := 1) hz (by omega) (by omega) (by omega)
      · apply val_sum
        intro i hi
        have il := mem_range.mp hi
        rw [div_eq_mul_inv,div_eq_mul_inv]
        exact val_mul (val_mul (sign_regular z _) (val_den_inv hz (by omega) (by omega) (by omega)))
          (ih _ (by omega) (by omega))

noncomputable def rationalArm (a : ℕ) : Polynomial RF :=
  ∑ i ∈ range (a+1), monomial i (pathRatio i)

private def CoeffValue (z : ℂ) (P : Polynomial RF) (Q : Polynomial ℂ) :=
  ∀ j, HasValue z (P.coeff j) (Q.coeff j)

private lemma coeffValue_one (z : ℂ) : CoeffValue z 1 1 := by
  intro j
  cases j with
  | zero => simpa only [coeff_one_zero] using val_one z
  | succ j => simpa only [coeff_one, Nat.succ_ne_zero, if_false] using val_zero z

private lemma coeffValue_mul {z : ℂ} {P Q : Polynomial RF} {A B : Polynomial ℂ}
    (hP : CoeffValue z P A) (hQ : CoeffValue z Q B) : CoeffValue z (P*Q) (A*B) := by
  intro j
  rw [coeff_mul,coeff_mul]
  exact val_sum _ _ _ (fun t _ => val_mul (hP t.1) (hQ t.2))

private lemma arm_regular {k : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z k) {a : ℕ} (ha : a < k) :
    CoeffValue z (rationalArm a) (armPolynomial (pathAt z) a) := by
  intro j
  rw [arm_coeff]
  simp only [rationalArm,finsetSum_coeff,coeff_monomial]
  by_cases hj : j ≤ a
  · simpa [Finset.sum_ite_eq', Nat.lt_succ_iff,hj] using pathRatio_regular hz j (by omega)
  · simpa [Finset.sum_ite_eq', Nat.lt_succ_iff,hj] using val_zero z

private lemma profile_regular {ι : Type*} {k : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z k)
    (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, a i < k) :
    CoeffValue z (∏ i ∈ s, rationalArm (a i)) (∏ i ∈ s, armPolynomial (pathAt z) (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffValue_one z
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact coeffValue_mul (arm_regular hz (ha i (mem_insert_self ..)))
      (ih (fun t ht => ha t (mem_insert_of_mem ht)))

noncomputable def spiderRatio {r : ℕ} (a : Fin r → ℕ) : RF :=
  let n := 1+∑ t, a t
  ∑ j ∈ range n, ((-1:RF)^(n-1-j) * (∏ t, rationalArm (a t)).coeff j) *
    (1-RatFunc.X^(n-j))⁻¹

theorem spiderRatio_residue {r k : ℕ} (a : Fin r → ℕ) {z : ℂ} (hz : IsPrimitiveRoot z k)
    (ha : ∀ i, a i < k) (hk : 0 < k) (kn : k ≤ 1 + ∑ t, a t) (nk : 1 + ∑ t, a t < 2*k) :
    let n := 1 + ∑ t, a t
    HasValue z ((1-RatFunc.X^k)*spiderRatio a)
      ((-1:ℂ)^(k-1) * (∏ t, armPolynomial (pathAt z) (a t)).coeff (n-k)) := by
  classical
  let n := 1 + ∑ t, a t
  change HasValue z _ ((-1:ℂ)^(k-1) * (∏ t, armPolynomial (pathAt z) (a t)).coeff (n-k))
  change k ≤ n at kn
  change n < 2*k at nk
  let P := (∏ t, rationalArm (a t))
  let A := (∏ t, armPolynomial (pathAt z) (a t))
  have reg : CoeffValue z P A := profile_regular hz univ a (fun i _ => ha i)
  let v (j : ℕ) := if j = n-k then ((-1:ℂ)^(k-1) * A.coeff j) else 0
  have pick : (∑ j ∈ range n, v j) = (-1:ℂ)^(k-1)*A.coeff (n-k) := by
    simp [v, Finset.sum_ite_eq', show n-k<n by omega]
  change HasValue z ((1-RatFunc.X^k) * ∑ j ∈ range n,
    ((-1:RF)^(n-1-j)*P.coeff j)*(1-RatFunc.X^(n-j))⁻¹) _
  rw [← pick, Finset.mul_sum]
  apply val_sum
  intro j hj
  have jl := mem_range.mp hj
  by_cases hit : j = n-k
  · have dj : n-j = k := by omega
    have sj : n-1-j = k-1 := by omega
    rw [dj,sj,mul_left_comm,mul_inv_cancel₀ (den_ne_zero hk),mul_one]
    simpa [v,hit] using val_mul (sign_regular z (k-1)) (reg j)
  · have dj : n-j ≠ k := by omega
    have h := val_mul (val_den z k) (val_mul (val_mul (sign_regular z (n-1-j)) (reg j))
      (val_den_inv (s := n-j) hz (by omega) (by omega) dj))
    simpa [v,hit,hz.pow_eq_one] using h

end TreeSpecialization
end

section
open Finset Polynomial
open StableTree.Bridge
namespace TreeSpecialization

lemma spiderRoot_primitive {k : ℕ} (hk : 0 < k) : IsPrimitiveRoot (spiderRoot k) k := by
  convert Complex.isPrimitiveRoot_exp k hk.ne' using 1
  congr 1
  unfold spiderRoot
  congr 1
  push_cast
  ring

private lemma sum_extra {r L : ℕ} (hr : 3 ≤ r) (a : Fin r → ℕ) (pos : ∀ i, 0 < a i)
    {i t : Fin r} (it : i ≠ t) (hi : L ≤ a i) (ht : L ≤ a t) (u : Fin r) :
    a u + L < ∑ j, a j := by
  classical
  obtain ⟨s, su, hs⟩ : ∃ s, s ≠ u ∧ L ≤ a s := by
    by_cases eq : i=u
    · exact ⟨t, by simpa [←eq] using it.symm,ht⟩
    · exact ⟨i,eq,hi⟩
  have smaller : ({u,s} : Finset (Fin r)).card < (univ : Finset (Fin r)).card := by
    simpa [su.symm] using (show 2 < r by omega)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card smaller
  simp only [mem_insert,mem_singleton,not_or] at hv
  have sub : ∑ j ∈ ({u,s,v} : Finset (Fin r)), a j ≤ ∑ j, a j :=
    sum_le_sum_of_subset (subset_univ _)
  have uv : u ≠ v := Ne.symm hv.1
  have sv : s ≠ v := Ne.symm hv.2
  simp [su.symm,uv,sv] at sub
  have := pos v
  omega

private theorem different_ratios {r : ℕ} (hr : 3 ≤ r) (a b : Fin r → ℕ)
    (ma : Monotone a) (mb : Monotone b) (pa : ∀ t, 0 < a t) (pb : ∀ t, 0 < b t)
    (same : ∑ t, a t = ∑ t, b t) (large : 75 ≤ 1+∑ t, a t)
    (i : Fin r) (before : ∀ t < i, a t = b t) (h : a i < b i) :
    spiderRatio a ≠ spiderRatio b := by
  classical
  let n := 1+∑ t, a t
  let k := n-(a i+1)
  obtain ⟨j,hj⟩ : ∃ j, b j < a j := by
    by_contra! no
    have := sum_lt_sum (s := univ) (fun t _ => no t) ⟨i,mem_univ i,h⟩
    omega
  have ij : i < j := by
    by_contra! he
    rcases lt_or_eq_of_le he with e | e
    · rw [before j e] at hj; omega
    · subst j; omega
  obtain ⟨j_lt, hdiff⟩ := profile_difference a b ma mb i before h same large
  change a i+1 < k at j_lt
  have kn : k ≤ n := Nat.sub_le _ _
  have nk : n < 2*k := by dsimp [k] at *; omega
  have pk : 0 < k := by omega
  have hz := spiderRoot_primitive pk
  have ra := spiderRatio_residue a hz (fun u => by
    have := sum_extra hr a pa ij.ne (le_refl (a i)) (ma ij.le) u
    dsimp [k,n]; omega) pk kn nk
  have nb : 1+∑ t, b t = n := by simp [n,same]
  have rb := spiderRatio_residue b hz (fun u => by
    have := sum_extra hr b pb ij.ne h.le (h.le.trans (mb ij.le)) u
    dsimp [k,n]; omega) pk (by simpa [nb] using kn) (by simpa [nb] using nk)
  intro eq
  have rv := ra.2.symm.trans ((congrArg (fun x : RF =>
    RatFunc.eval (algebraMap ℚ ℂ) (spiderRoot k) ((1-RatFunc.X^k)*x)) eq).trans rb.2)
  have which : n-k = a i+1 := by dsimp [k] at *; omega
  change (-1:ℂ)^(k-1) * _ = (-1:ℂ)^(k-1) * _ at rv
  have val := mul_left_cancel₀ (pow_ne_zero (k-1) (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0))) rv
  apply hdiff
  change (∏ t, armPolynomial (pathAt (spiderRoot k)) (a t)).coeff (a i+1) =
    (∏ t, armPolynomial (pathAt (spiderRoot k)) (b t)).coeff (a i+1)
  simpa only [nb,show 1+∑ t, a t = n from rfl,which] using val

/-- The rational spider expressions determine sorted positive arm lengths at fixed order and rank. -/
theorem spiderRatio_injective_of_large {r : ℕ} (hr : 3 ≤ r) (a b : Fin r → ℕ)
    (ma : Monotone a) (mb : Monotone b) (pa : ∀ t, 0 < a t) (pb : ∀ t, 0 < b t)
    (same : ∑ t, a t = ∑ t, b t) (large : 75 ≤ 1+∑ t, a t)
    (eq : spiderRatio a = spiderRatio b) : a = b := by
  classical
  by_contra neq
  let D := univ.filter (fun t => a t ≠ b t)
  have neD : D.Nonempty := by
    by_contra! no
    apply neq
    funext t
    by_contra ht
    have member : t ∈ D := by simp [D,ht]
    simpa [no] using member
  let i := D.min' neD
  have diff : a i ≠ b i := (mem_filter.mp (D.min'_mem neD)).2
  have before : ∀ t < i, a t = b t := by
    intro t ht
    by_contra neqT
    exact (not_le_of_gt ht) (D.min'_le t (by simp [D,neqT]))
  rcases lt_or_gt_of_ne diff with h | h
  · exact different_ratios hr a b ma mb pa pb same large i before h eq
  · exact different_ratios hr b a mb ma pb pa same.symm (by simpa [same] using large)
      i (fun t ht => (before t ht).symm) h eq.symm

end TreeSpecialization
end

section
open Polynomial Finset StableTree.Bridge
namespace TreeSpecialization

abbrev Cut {r : ℕ} (a : Fin r → ℕ) := ∀ i, Fin (a i+1)

private lemma reverse_arm (a : ℕ) : rationalArm a =
    ∑ j : Fin (a+1), monomial (a-j.val) (pathRatio (a-j.val)) := by
  rw [rationalArm, ← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin (a+1) => monomial j.val (pathRatio j.val))]
  apply sum_congr rfl
  intro j _
  have hj : (Fin.revPerm j).val = a-j.val := by
    change a+1-(j.val+1) = a-j.val
    omega
  rw [hj]

private lemma monomial_product {ι : Type*} (s : Finset ι) (d : ι → ℕ) (v : ι → RF) :
    (∏ i ∈ s, monomial (d i) (v i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih, monomial_mul_monomial]

theorem profile_vector {r : ℕ} (a : Fin r → ℕ) :
    (∏ i, rationalArm (a i)) = ∑ j : Cut a,
    monomial (∑ i, (a i-(j i).val)) (∏ i, pathRatio (a i-(j i).val)) := by
  simp_rw [reverse_arm, Fintype.prod_sum]
  apply sum_congr rfl
  intro j _
  exact monomial_product .. 

theorem spiderRatio_vector {r : ℕ} (a : Fin r → ℕ) : spiderRatio a =
    ∑ j : Cut a, (-1:RF)^(∑ i, (j i).val) * (∏ i, pathRatio (a i-(j i).val)) *
      (1-RatFunc.X^(1+∑ i, (j i).val))⁻¹ := by
  classical
  rw [spiderRatio,profile_vector]
  simp_rw [finsetSum_coeff,Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  let s := ∑ i, (a i-(v i).val)
  let t := ∑ i, (v i).val
  have st : s+t = ∑ i, a i := by
    dsimp [s,t]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := (v i).isLt
    omega
  have member : s ∈ range (1+∑ i, a i) := mem_range.mpr (by omega)
  rw [sum_eq_single s]
  · have hs1 : 1+∑ i, a i - 1 - s = t := by omega
    have hs2 : 1+∑ i, a i - s = 1+t := by omega
    rw [hs1,hs2]
    simp only [coeff_monomial, show (∑ i, (a i-(v i).val)) = s from rfl, if_true]
    rfl
  · intro j _ hj
    simp [coeff_monomial,show (∑ i, (a i-(v i).val)) ≠ j from Ne.symm hj]
  · exact fun h => False.elim (h member)

end TreeSpecialization
end

section
open Finset SimpleGraph PowerSeries StableTree.Bridge
open OMA.S_arxiv_2403_19573

namespace StableTree.Spider

abbrev V {r : ℕ} (a : Fin r → ℕ) := Option (Σ i, Fin (a i))

/-- The edges directed away from the hub. -/
inductive Edge {r : ℕ} (a : Fin r → ℕ) : V a → V a → Prop
  | first (i : Fin r) (p : Fin (a i)) (hp : p.val=0) : Edge a none (some ⟨i,p⟩)
  | next (i : Fin r) (p q : Fin (a i)) (hp : p.val+1=q.val) : Edge a (some ⟨i,p⟩) (some ⟨i,q⟩)

def graph {r} (a : Fin r → ℕ) := SimpleGraph.fromRel (Edge a)

private def height {r} {a : Fin r → ℕ} : V a → ℕ
  | none => 0
  | some w => w.2.val+1

private theorem edge_ne {r} {a : Fin r → ℕ} {v w} (e : Edge a v w) : v ≠ w := by
  have hh : height v + 1 = height w := by cases e <;> simp_all [height]
  intro he
  rw [he] at hh
  omega

def Free {D n : ℕ} (f : Fin n → Fin D) := ∀ p q, p.val+1=q.val → f p ≠ f q
def Attached {D n : ℕ} (h : Fin D) (f : Fin n → Fin D) :=
  Free f ∧ ∀ p, p.val=0 → h ≠ f p

abbrev Arm (D n : ℕ) (h : Fin D) := {f : Fin n → Fin D // Attached h f}

private def colorAt {r D} {a : Fin r → ℕ} (g : Σ h : Fin D, ∀ i, Arm D (a i) h) : V a → Fin D
  | none => g.1
  | some ⟨i,p⟩ => (g.2 i).val p

/-- Actual graph colorings split independently into the hub color and proper arms. -/
def splitColor {r D} (a : Fin r → ℕ) : (graph a).Coloring (Fin D) ≃ Σ h : Fin D, ∀ i, Arm D (a i) h where
  toFun c := ⟨c none, fun i => ⟨fun p => c (some ⟨i,p⟩), by
    constructor
    · intro p q hp
      exact c.valid ⟨edge_ne (Edge.next i p q hp), Or.inl (.next i p q hp)⟩
    · intro p hp
      exact c.valid ⟨edge_ne (Edge.first i p hp), Or.inl (.first i p hp)⟩⟩⟩
  invFun g := .mk (colorAt g) (by
    intro v w adj
    have direct : ∀ {v w}, Edge a v w → colorAt g v ≠ colorAt g w := by
      intro v w e
      cases e with
      | first i p hp => exact (g.2 i).property.2 p hp
      | next i p q hp => exact (g.2 i).property.1 p q hp
    rcases adj.2 with h | h
    · exact direct h
    · exact (direct h).symm)
  left_inv c := by ext v; cases v <;> rfl
  right_inv g := by cases g; rfl

noncomputable def mass {T : Type*} [Fintype T] (G : SimpleGraph T) (D : ℕ) : FPS :=
  ∑ c : G.Coloring (Fin D), (X : FPS)^(∑ v, (c v).val)

noncomputable def arm (D n : ℕ) (h : Fin D) : FPS := by
  classical
  exact ∑ f : Arm D n h, (X : FPS)^(∑ p, (f.val p).val)

noncomputable def path (D n : ℕ) : FPS := by
  classical
  exact ∑ f : {f : Fin n → Fin D // Free f}, (X : FPS)^(∑ p, (f.val p).val)

theorem hub_sum {r} (a : Fin r → ℕ) (D : ℕ) :
    mass (graph a) D = ∑ h : Fin D, (X : FPS)^h.val * ∏ i, arm D (a i) h := by
  classical
  unfold mass
  rw [← (splitColor a).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  unfold arm
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  apply congrArg ((X : FPS)^·)
  rw [Fintype.sum_option, Fintype.sum_sigma]
  rfl

private theorem tail_iff {n D : ℕ} (f : Fin (n+1) → Fin D) :
    Free f ↔ Attached (f 0) (fun p : Fin n => f p.succ) := by
  constructor
  · intro h
    exact ⟨fun p q hp => h p.succ q.succ (by simpa using hp),
      fun p hp => h 0 p.succ (by simpa using hp)⟩
  · rintro ⟨h,ha⟩ p q e
    cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => simp at e
      | succ q => exact ha q (by simpa using e.symm)
    | succ p =>
      cases q using Fin.cases with
      | zero => simp at e
      | succ q => exact h p q (by simpa using e)

private def splitFree {n D : ℕ} : {f : Fin (n+1) → Fin D // Free f} ≃ Σ h : Fin D, Arm D n h where
  toFun f := ⟨f.val 0, ⟨fun p => f.val p.succ, (tail_iff _).mp f.property⟩⟩
  invFun g := ⟨Fin.cons g.1 g.2.val, (tail_iff _).mpr (by simpa using g.2.property)⟩
  left_inv f := by apply Subtype.ext; funext t; cases t using Fin.cases <;> simp
  right_inv g := by cases g; rfl

private def splitAttached {n D : ℕ} (h : Fin D) : Arm D (n+1) h ≃ Σ c : {c : Fin D // h≠c}, Arm D n c.val where
  toFun f := ⟨⟨f.val 0, f.property.2 0 rfl⟩, ⟨fun p => f.val p.succ, (tail_iff _).mp f.property.1⟩⟩
  invFun g := ⟨Fin.cons g.1.val g.2.val, (tail_iff _).mpr (by simpa using g.2.property), by
    intro p hp
    have : p=0 := Fin.ext hp
    subst p
    exact g.1.property⟩
  left_inv f := by apply Subtype.ext; funext t; cases t using Fin.cases <;> simp
  right_inv g := by cases g; rfl

theorem path_succ (D n : ℕ) : path D (n+1) = ∑ h : Fin D, (X : FPS)^h.val * arm D n h := by
  classical
  unfold path arm
  rw [← splitFree.symm.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [← pow_add, Fin.sum_univ_succ]
  rfl

theorem arm_succ (D n : ℕ) (h : Fin D) : arm D (n+1) h = path D (n+1) - (X : FPS)^h.val * arm D n h := by
  classical
  rw [path_succ]
  have heq : arm D (n+1) h = ∑ t : {t : Fin D // h≠t}, (X : FPS)^t.val.val * arm D n t.val := by
    unfold arm
    rw [← (splitAttached h).symm.sum_comp, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [← pow_add, Fin.sum_univ_succ]
    rfl
  rw [heq, eq_sub_iff_add_eq]
  have hmem (t : Fin D) : t ∈ univ.erase h ↔ h≠t := by simp [ne_comm]
  rw [← Finset.sum_subtype (univ.erase h) hmem (fun t : Fin D => X^t.val * arm D n t)]
  exact Finset.sum_erase_add _ _ (mem_univ _)

private theorem allFree0 (D : ℕ) (f : Fin 0 → Fin D) : Free f := fun p => Fin.elim0 p

@[simp] theorem path_zero (D : ℕ) : path D 0=1 := by
  classical
  letI : Unique {f : Fin 0 → Fin D // Free f} := uniqueOfSubsingleton ⟨Fin.elim0, allFree0 _ _⟩
  simp [path]

@[simp] theorem arm_zero (D : ℕ) (h : Fin D) : arm D 0 h=1 := by
  classical
  letI : Unique (Arm D 0 h) := uniqueOfSubsingleton ⟨Fin.elim0, allFree0 _ _, fun p => Fin.elim0 p⟩
  simp [arm]

noncomputable def index {r} (a : Fin r → ℕ) := Fintype.equivFin (V a)

/-- The explicit hub-and-arms graph with the canonical problem's `Fin` carrier. -/
noncomputable def finGraph {r} (a : Fin r → ℕ) : SimpleGraph (Fin (Fintype.card (V a))) :=
  (graph a).comap (index a).symm

private noncomputable def relabel {r D} (a : Fin r → ℕ) :
    (finGraph a).Coloring (Fin D) ≃ (graph a).Coloring (Fin D) where
  toFun f := .mk (fun v => f (index a v)) (by
    intro v w h
    apply f.valid
    change (graph a).Adj ((index a).symm (index a v)) ((index a).symm (index a w))
    simpa using h)
  invFun f := .mk (fun i => f ((index a).symm i)) (by intro i j h; exact f.valid h)
  left_inv f := by ext i; change (f (index a ((index a).symm i))).val = (f i).val; simp
  right_inv f := by ext v; change (f ((index a).symm (index a v))).val = (f v).val; simp

theorem transport_mass {r} (a : Fin r → ℕ) (D : ℕ) : mass (finGraph a) D = mass (graph a) D := by
  classical
  unfold mass
  rw [← (relabel a).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  apply congrArg ((X : FPS)^·)
  exact (index a).symm.sum_comp (fun v => (f v).val)

theorem canonical_finite {n} (G : SimpleGraph (Fin n)) (d : ℕ) :
    (principalCoeff G d : ℚ) = coeff d (X * mass G (d+1)) := by
  classical
  unfold mass principalCoeff
  rw [Finset.mul_sum, map_sum, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [← pow_succ', coeff_X_pow]
  simp [eq_comm, Finset.sum_boole]

theorem canonical_hub_sum {r} (a : Fin r → ℕ) (d : ℕ) :
    (principalCoeff (finGraph a) d : ℚ) = coeff d ((X : FPS)*
      ∑ h : Fin (d+1), X^h.val * ∏ i, arm (d+1) (a i) h) := by
  rw [canonical_finite, transport_mass, hub_sum]


end StableTree.Spider
end

section
open Finset PowerSeries StableTree.Bridge
open OMA.S_arxiv_2403_19573

namespace StableTree.Spider

noncomputable def finiteGeom (D k : ℕ) : FPS := ∑ h : Fin D, ((X : FPS)^k)^h.val

theorem arm_expansion (D n : ℕ) (h : Fin D) : arm D n h =
    ∑ j : Fin (n+1), (-(X : FPS)^h.val)^j.val * path D (n-j.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [arm_succ, ih]
    simp only [Fin.val_zero, pow_zero, Nat.sub_zero, one_mul, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    simp_rw [pow_succ' (-(X : FPS)^h.val), mul_assoc]
    rw [← Finset.mul_sum]
    ring

private theorem exchange {ι : Type*} [Fintype ι] (D : ℕ) (w : ι → ℕ) (P : ι → FPS) :
    (∑ h : Fin D, X^h.val * ∑ i, (-(X : FPS)^h.val)^(w i)*P i) =
    ∑ i, (-1 : FPS)^(w i)*P i*finiteGeom D (1+w i) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteGeom, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [show -(X : FPS)^h.val = (-1 : FPS)*X^h.val by ring, mul_pow, ← pow_mul, ← pow_mul,
    Nat.add_mul, one_mul, pow_add, Nat.mul_comm (w i) h.val]
  ring

theorem path_expansion (D n : ℕ) : path D (n+1) =
    ∑ j : Fin (n+1), (-1 : FPS)^j.val * path D (n-j.val) * finiteGeom D (1+j.val) := by
  rw [path_succ]
  simp_rw [arm_expansion]
  exact exchange ..

abbrev Choice {r : ℕ} (a : Fin r → ℕ) := ∀ i, Fin (a i+1)

def vectorExpression {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → ℕ) (P g : ℕ → R) : R :=
  ∑ j : Choice a, (-1:R)^(∑ i, (j i).val) * (∏ i, P (a i-(j i).val)) * g (1+∑ i, (j i).val)

theorem spider_expansion {r} (a : Fin r → ℕ) (D : ℕ) :
    mass (graph a) D = vectorExpression a (path D) (finiteGeom D) := by
  classical
  rw [hub_sum]
  simp_rw [arm_expansion]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact exchange ..

theorem canonical_vector {r} (a : Fin r → ℕ) (d : ℕ) :
    (principalCoeff (finGraph a) d : ℚ) = coeff d (X * vectorExpression a (path (d+1)) (finiteGeom (d+1))) := by
  rw [canonical_finite, transport_mass, spider_expansion]

/-- Path recurrence over a ring with the chosen geometric factors. -/
def pathValue {R : Type*} [CommRing R] (g : ℕ → R) : ℕ → R
  | 0 => 1
  | n+1 => ∑ j : Fin (n+1), (-1:R)^j.val * pathValue g (n-j.val) * g (1+j.val)
termination_by n => n
decreasing_by omega

theorem finite_path_value (D n : ℕ) : path D n = pathValue (finiteGeom D) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [path_zero, pathValue]
    | succ m =>
      rw [path_expansion, pathValue]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (m-j.val) (by omega)]


end StableTree.Spider
end

section
open Finset PowerSeries StableTree.Bridge
open scoped RatFunc
open OMA.S_arxiv_2403_19573

namespace StableTree.Spider

private theorem path_image {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    (φ : R →+* U) (ψ : S →+* U) (g : ℕ → R) (h : ℕ → S)
    (compat : ∀ k, 0<k → φ (g k) = ψ (h k)) (n : ℕ) :
    φ (pathValue g n) = ψ (pathValue h n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [pathValue, map_one]
    | succ m =>
      rw [pathValue, pathValue, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_mul,map_pow,map_neg,map_one,ih (m-j.val) (by omega),compat _ (by omega : 0<1+j.val)]

theorem vector_image {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    (φ : R →+* U) (ψ : S →+* U) (g : ℕ → R) (h : ℕ → S)
    (compat : ∀ k, 0<k → φ (g k) = ψ (h k)) {r} (a : Fin r → ℕ) :
    φ (vectorExpression a (pathValue g) g) = ψ (vectorExpression a (pathValue h) h) := by
  classical
  simp only [vectorExpression, map_sum, map_mul,map_pow,map_neg,map_one,map_prod]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [path_image φ ψ g h compat]
  rw [compat _ (by omega : 0<1+∑ i, (j i).val)]

noncomputable def seriesGeom (k : ℕ) : FPS := (1-(X : FPS)^k)⁻¹
noncomputable def rationalGeom (k : ℕ) : RF := (1-(RatFunc.X : RF)^k)⁻¹

private theorem finiteGeom_mul (D k : ℕ) : finiteGeom D k * (1-(X : FPS)^k) = 1-((X : FPS)^k)^D := by
  induction D with
  | zero => simp [finiteGeom]
  | succ D ih =>
    have he : finiteGeom (D+1) k = finiteGeom D k + ((X : FPS)^k)^D := by
      simp only [finiteGeom, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [he, add_mul, ih, pow_succ]
    ring

private theorem tail_dvd (D k : ℕ) (hk : 0<k) : (X : FPS)^D ∣ seriesGeom k - finiteGeom D k := by
  let A : FPS := 1-X^k
  have hinv : A*A⁻¹=1 := PowerSeries.mul_inv_cancel A (by simp [A,ne_of_gt hk])
  have h : A⁻¹-finiteGeom D k = ((X : FPS)^k)^D*A⁻¹ := by
    calc
      _ = A⁻¹-finiteGeom D k*(A*A⁻¹) := by rw [hinv, mul_one]
      _ = (1-finiteGeom D k*A)*A⁻¹ := by ring
      _ = _ := by change (1-finiteGeom D k*(1-(X : FPS)^k))*A⁻¹ = _; rw [finiteGeom_mul]; ring
  change X^D ∣ A⁻¹-finiteGeom D k
  rw [h, ← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X (Nat.le_mul_of_pos_left D hk)) _

/-- The stable hub expansion, with the global canonical shift explicit. -/
theorem canonical_stable_vector {r} (a : Fin r → ℕ) :
    (PowerSeries.mk (fun d => (principalCoeff (finGraph a) d : ℚ)) : FPS) =
    X * vectorExpression a (pathValue seriesGeom) seriesGeom := by
  apply PowerSeries.ext
  intro d
  rw [PowerSeries.coeff_mk, canonical_vector]
  have hf : path (d+1) = pathValue (finiteGeom (d+1)) := funext (finite_path_value _)
  rw [hf]
  let I : Ideal FPS := Ideal.span {(X : FPS)^(d+1)}
  let φ := Ideal.Quotient.mk I
  have hc (k : ℕ) (hk : 0<k) : φ (seriesGeom k) = φ (finiteGeom (d+1) k) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (tail_dvd _ _ hk))
  have he := vector_image φ φ seriesGeom (finiteGeom (d+1)) hc a
  have hD : (X : FPS)^(d+1) ∣ _ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have h0 := PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hD (X : FPS)) d (Nat.lt_succ_self _)
  rw [mul_sub, map_sub, sub_eq_zero] at h0
  exact h0.symm

private theorem geom_image (k : ℕ) (hk : 0<k) :
    algebraMap FPS LS (seriesGeom k) = algebraMap RF LS (rationalGeom k) := by
  let A : FPS := 1-X^k
  have hI : A*A⁻¹=1 := PowerSeries.mul_inv_cancel A (by simp [A, ne_of_gt hk])
  have h : algebraMap FPS LS A * algebraMap FPS LS A⁻¹ = 1 := by rw [← map_mul,hI,map_one]
  have hn : algebraMap FPS LS A ≠ 0 := by intro hz; simp [hz] at h
  have hi : algebraMap FPS LS A⁻¹ = (algebraMap FPS LS A)⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [h,mul_inv_cancel₀ hn]
  have eX : algebraMap FPS LS PowerSeries.X = algebraMap RF LS RatFunc.X :=
    (PowerSeries.coe_X (R := ℚ)).trans RatFunc.coe_X.symm
  change algebraMap FPS LS A⁻¹ = _
  rw [hi]
  simp only [A, rationalGeom, map_sub,map_one,map_pow,map_inv₀,eX]

/-- The original `forestRational` of the explicitly constructed `Fin`-labeled spider is
the signed sum over arm choices with its single hub denominator. -/
theorem spider_rational {r} (a : Fin r → ℕ) :
    forestRational (finGraph a) = vectorExpression a (pathValue rationalGeom) rationalGeom := by
  have eqn := canonical_laurent (finGraph a)
  rw [canonical_stable_vector, map_mul, map_mul] at eqn
  have eX : algebraMap FPS LS PowerSeries.X = algebraMap RF LS RatFunc.X :=
    (PowerSeries.coe_X (R := ℚ)).trans RatFunc.coe_X.symm
  rw [eX, vector_image (algebraMap FPS LS) (algebraMap RF LS) seriesGeom rationalGeom geom_image a] at eqn
  exact (algebraMap RF LS).injective (mul_left_cancel₀ ((map_ne_zero _).mpr RatFunc.X_ne_zero) eqn.symm)


end StableTree.Spider
end

section
open Finset SimpleGraph StableTree.Bridge StableTree.Spider TreeSpecialization
open OMA.S_arxiv_2403_19573

namespace TreeSpecialization.Recovery

lemma path_form (m : ℕ) : pathValue rationalGeom m = pathRatio m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [pathValue,pathRatio]
    | succ m =>
      rw [pathValue,pathRatio,Fin.sum_univ_succ]
      congr 1
      · simp [rationalGeom,ih m (by omega),mul_comm]
      · rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j _
        simp only [Fin.val_succ,rationalGeom,div_eq_mul_inv]
        have e : m-(j.val+1)=m-1-j.val := by omega
        have f : 1+(j.val+1)=j.val+2 := by omega
        rw [e,f,ih _ (by omega)]
        ring

theorem actual_ratio {r} (a : Fin r → ℕ) : forestRational (finGraph a) = spiderRatio a := by
  rw [spider_rational,spiderRatio_vector,vectorExpression]
  simp_rw [path_form]
  rfl

theorem spider_profile_recovery {r : ℕ} (hr : 3 ≤ r) (a b : Fin r → ℕ)
    (ma : Monotone a) (mb : Monotone b) (pa : ∀ t, 0 < a t) (pb : ∀ t, 0 < b t)
    (same : ∑ t, a t = ∑ t, b t) (large : 75 ≤ 1+∑ t, a t)
    (eq : ∀ d, principalCoeff (finGraph a) d = principalCoeff (finGraph b) d) : a = b := by
  have h := (principalCoeff_iff_rational _ _).1 eq
  rw [actual_ratio,actual_ratio] at h
  exact spiderRatio_injective_of_large hr a b ma mb pa pb same large h


end TreeSpecialization.Recovery
end

section
open Finset SimpleGraph StableTree.Spider
open OMA.S_arxiv_2403_19573 TreeSpecialization.Recovery
namespace TreeSpecialization

def armModel (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
  SimpleGraph.fromRel (fun u v =>
    (∃ (i : Fin r) (p : Fin (a i)), p.val=0 ∧ u=none ∧ v=some ⟨i,p⟩) ∨
    (∃ (i : Fin r) (p q : Fin (a i)), p.val+1=q.val ∧ u=some ⟨i,p⟩ ∧ v=some ⟨i,q⟩))

lemma armModel_eq {r : ℕ} (a : Fin r → ℕ) : armModel r a = graph a := by
  unfold armModel graph
  apply congrArg SimpleGraph.fromRel
  funext u v
  apply propext
  constructor
  · rintro (⟨i,p,h,rfl,rfl⟩ | ⟨i,p,q,h,rfl,rfl⟩)
    · exact Edge.first i p h
    · exact Edge.next i p q h
  · intro e
    cases e with
    | first i p h => exact Or.inl ⟨i,p,h,rfl,rfl⟩
    | next i p q h => exact Or.inr ⟨i,p,q,h,rfl,rfl⟩

lemma model_count {r} (a : Fin r → ℕ) (d : ℕ) :
    Nat.card {c : (armModel r a).Coloring (Fin (d+1)) // (∑ v, (c v).val)+1=d} =
      principalCoeff (finGraph a) d := by
  rw [armModel_eq]
  let e : finGraph a ≃g graph a :=
    { (index a).symm with map_rel_iff' := Iff.rfl }
  apply Nat.card_congr
  let f := SimpleGraph.coloringCongr e.symm (Equiv.refl (Fin (d+1)))
  apply f.subtypeEquiv
  intro c
  change ((∑ v, (c v).val) + 1 = d) ↔ ((∑ w, (c (e w)).val) + 1 = d)
  have he : (∑ w, (c (e w)).val) = ∑ v, (c v).val :=
    Equiv.sum_comp e.toEquiv (fun v => (c v).val)
  rw [he]

theorem armModel_recovery {r : ℕ} (hr : 3 ≤ r) (a b : Fin r → ℕ)
    (ma : Monotone a) (mb : Monotone b) (pa : ∀ t, 0 < a t) (pb : ∀ t, 0 < b t)
    (same : ∑ t, a t = ∑ t, b t) (large : 75 ≤ 1+∑ t, a t)
    (eq : ∀ d, Nat.card {c : (armModel r a).Coloring (Fin (d+1)) // (∑ v, (c v).val)+1=d} =
      Nat.card {c : (armModel r b).Coloring (Fin (d+1)) // (∑ v, (c v).val)+1=d}) : a = b := by
  apply spider_profile_recovery hr a b ma mb pa pb same large
  intro d
  simpa only [model_count] using eq d

end TreeSpecialization
end

private theorem _oma_reuse_source : OMA.R_arxiv_2403_19573_R2.H1 := by
  intro r a b hr ma mb pa pb same large eq
  exact TreeSpecialization.armModel_recovery hr a b ma mb pa pb same large eq

end _oma_reuse_08e00706a1a1c922e2d9ab95

theorem OMA.solution : OMA.R_arxiv_2403_19573_R2.H1 := by
  exact _oma_reuse_08e00706a1a1c922e2d9ab95._oma_reuse_source
