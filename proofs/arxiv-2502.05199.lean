import OMAStatements.S_arxiv_2502_05199

/-
Crux (base width).
Let a : Fin 24 → Row (Point 5) be the rows baseRow, and let
x₋ = (0, 0, 0, 0, -1) and x₊ = (0, 0, 0, 0, 1).
For every p : Fin 6 → Point 5 with p 0 = x₋, p 5 = x₊, and
a i (p t) ≤ 1 for every t : Fin 6 and i : Fin 24, there is a t : Fin 5
such that p t.castSucc ≠ p t.succ and the following holds.
For every J : Set (Fin 24) with a i (p t.castSucc) = 1 and
a i (p t.succ) = 1 for every i ∈ J, the real subspace
{v : Point 5 | ∀ i ∈ J, a i v = 0} has dimension at least two.

The starting rows are the coordinates in Appendix A.13 of arxiv.org/abs/2502.05199.
The dimension lift uses the perturbed wedge in Santos, A counterexample to
the Hirsch conjecture, Theorem 2.6.
-/

open Set Filter
open scoped Topology BigOperators

namespace HirschCounterexample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type*}

abbrev Row (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ

def region (a : I → Row E) : Set E := {x | ∀ i, a i x ≤ 1}

def commonKernel (a : I → Row E) (J : Set I) : Submodule ℝ E :=
  ⨅ i : J, (a i).ker

theorem mem_commonKernel {a : I → Row E} {J : Set I} {x : E} :
    x ∈ commonKernel a J ↔ ∀ i ∈ J, a i x = 0 := by
  simp [commonKernel, Subtype.forall]

def tight (a : I → Row E) (x : E) : Set I := {i | a i x = 1}

def Step (a : I → Row E) (x y : E) : Prop :=
  x = y ∨ ∃ J : Set I, J ⊆ tight a x ∧ J ⊆ tight a y ∧
    Module.finrank ℝ (commonKernel a J) ≤ 1

theorem Step.refl (a : I → Row E) (x : E) : Step a x x := Or.inl rfl

theorem Step.symm {a : I → Row E} {x y : E} : Step a x y → Step a y x := by
  rintro (h | ⟨J, hx, hy, hd⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨J, hy, hx, hd⟩

def Chain (a : I → Row E) (k : ℕ) (x y : E) : Prop :=
  ∃ p : Fin (k + 1) → E, p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ t, p t ∈ region a) ∧ (∀ t : Fin k, Step a (p t.castSucc) (p t.succ))

structure Spindle (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Type*) where
  rows : I → Row E
  color : I → Bool
  pole : Bool → E
  value : ∀ i b, rows i (pole b) = if color i = b then 1 else -1
  cert : Bool → Finset I
  cert_card : ∀ b, (cert b).card ≤ Module.finrank ℝ E
  cert_color : ∀ b i, i ∈ cert b → color i = b
  cert_sep : ∀ b v, (∀ i ∈ cert b, rows i v = 0) → v = 0
  bounded : Bornology.IsBounded (region rows)

theorem Spindle.pole_mem (S : Spindle E I) (b : Bool) : S.pole b ∈ region S.rows := by
  intro i
  rw [S.value]
  split <;> norm_num

theorem Spindle.pole_tight (S : Spindle E I) (b : Bool) (i : I) :
    i ∈ tight S.rows (S.pole b) ↔ S.color i = b := by
  change S.rows i (S.pole b) = 1 ↔ _
  rw [S.value]
  split <;> simp_all <;> norm_num

def wedgeRows [DecidableEq I] (a : I → Row E) (i : I) : Option I → Row (E × ℝ)
  | none => a i ∘L ContinuousLinearMap.fst ℝ E ℝ - ContinuousLinearMap.snd ℝ E ℝ
  | some t => a t ∘L ContinuousLinearMap.fst ℝ E ℝ +
      if t = i then ContinuousLinearMap.snd ℝ E ℝ else 0

def pushRow (a q : Row E) (δ : ℝ) : Row (E × ℝ) :=
  ((1 - δ) • a + δ • q) ∘L ContinuousLinearMap.fst ℝ E ℝ +
    (δ ^ 2) • ContinuousLinearMap.snd ℝ E ℝ

def perturbedRows [DecidableEq I] (a : I → Row E) (i j : I) (q : Row E) (δ : ℝ) :
    Option I → Row (E × ℝ) :=
  Function.update (wedgeRows a i) (some j) (pushRow (a j) q δ)

theorem Chain.symm {a : I → Row E} {k : ℕ} {x y : E} (h : Chain a k x y) :
    Chain a k y x := by
  obtain ⟨p, h₀, h₁, hm, hs⟩ := h
  refine ⟨fun t => p t.rev, by simpa using h₁, by simpa using h₀, fun t => hm t.rev, ?_⟩
  intro t
  dsimp only
  rw [Fin.rev_castSucc, Fin.rev_succ]
  exact (hs t.rev).symm

private theorem wedge_some [DecidableEq I] (a : I → Row E) (i t : I) (z : E × ℝ) :
    wedgeRows a i (some t) z = a t z.1 + if t = i then z.2 else 0 := by
  by_cases h : t = i <;> simp [wedgeRows, h]

private theorem wedge_none [DecidableEq I] (a : I → Row E) (i : I) (z : E × ℝ) :
    wedgeRows a i none z = a i z.1 - z.2 := rfl

private theorem wedge_mem [DecidableEq I] {a : I → Row E} {i : I} {z : E × ℝ}
    (hz : z ∈ region (wedgeRows a i)) : z.1 ∈ region a := by
  intro t
  have ht := hz (some t)
  rw [wedge_some] at ht
  by_cases h : t = i
  · have h' := hz none
    rw [wedge_none] at h'
    rw [h, if_pos rfl] at ht
    rw [h]
    linarith
  · simpa [h] using ht

private theorem wedge_bounded [DecidableEq I] {a : I → Row E} (i : I)
    (h : Bornology.IsBounded (region a)) :
    Bornology.IsBounded (region (wedgeRows a i)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp h
  refine (Metric.isBounded_iff_subset_closedBall (0 : E × ℝ)).mpr
    ⟨max R (1 + ‖a i‖ * R), ?_⟩
  intro z hz
  have h₁ : ‖z.1‖ ≤ R := by simpa using hR (wedge_mem hz)
  have hp := hz (some i)
  have hn := hz none
  rw [wedge_some, if_pos rfl] at hp
  rw [wedge_none] at hn
  have ha := (a i).le_opNorm z.1
  rw [Real.norm_eq_abs] at ha
  have hb := mul_le_mul_of_nonneg_left h₁ (norm_nonneg (a i))
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
  refine ⟨h₁.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  rw [Real.norm_eq_abs, abs_le]
  have hc := neg_abs_le (a i z.1)
  constructor <;> linarith

private theorem regions_bounded_near [Finite I]
    {w : I → Row E} (h : Bornology.IsBounded (region w))
    {a : ℕ → I → Row E}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (w i))) :
    ∃ R : ℝ, ∀ᶠ n in atTop, region (a n) ⊆ Metric.closedBall 0 R := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp h
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hη : 0 < (2 * R)⁻¹ := inv_pos.mpr (by positivity)
  have hn : ∀ᶠ n in atTop, ∀ i, ‖w i - a n i‖ ≤ (2 * R)⁻¹ := by
    rw [Filter.eventually_all]
    intro i
    have hlim : Tendsto (fun n => ‖w i - a n i‖) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := w i)).sub (ha i)).norm
    exact (hlim.eventually_lt_const hη).mono fun _ h' => h'.le
  refine ⟨2 * R, hn.mono fun n hn z hz => ?_⟩
  let M : ℝ := 1 + (2 * R)⁻¹ * ‖z‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hm : M⁻¹ • z ∈ region w := by
    intro i
    have hd := (w i - a n i).le_opNorm z
    rw [Real.norm_eq_abs, ContinuousLinearMap.sub_apply] at hd
    have hsub := (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)))
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hM, mul_one]
    have hi : a n i z ≤ 1 := hz i
    dsimp [M]
    linarith
  have hs : ‖M⁻¹ • z‖ ≤ R := by
    have ht : ‖M⁻¹ • z‖ ≤ r := by simpa using hr hm
    exact ht.trans (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
    inv_mul_le_iff₀ hM] at hs
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcross : R * (2 * R)⁻¹ = (1 : ℝ) / 2 := by field_simp
  dsimp [M] at hs
  rw [mul_comm _ R, mul_add, mul_one, ← mul_assoc, hcross] at hs
  linarith

private theorem ker_finrank_le_of_nonzero_restriction [FiniteDimensional ℝ E]
    (K : Submodule ℝ E) (f g : E →ₗ[ℝ] ℝ) (hf : (f.comp K.subtype) ≠ 0) :
    Module.finrank ℝ (K ⊓ f.ker : Submodule ℝ E) ≤
      Module.finrank ℝ (K ⊓ g.ker : Submodule ℝ E) := by
  let f' := f.comp K.subtype
  let g' := g.comp K.subtype
  have hker (l : E →ₗ[ℝ] ℝ) :
      Module.finrank ℝ (K ⊓ l.ker : Submodule ℝ E) =
        Module.finrank ℝ ((l.comp K.subtype).ker) := by
    rw [LinearMap.ker_comp]
    have heq : Submodule.comap K.subtype l.ker = Submodule.comap K.subtype (K ⊓ l.ker) := by
      rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    rw [heq]
    exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm
  rw [hker, hker]
  change Module.finrank ℝ f'.ker ≤ Module.finrank ℝ g'.ker
  have hfr : Module.finrank ℝ f'.range = 1 := by
    have htop : f'.range = ⊤ := by
      rcases eq_or_ne f'.range ⊥ with heq | hne
      · exact (hf (LinearMap.range_eq_bot.mp heq)).elim
      · exact (eq_bot_or_eq_top f'.range).resolve_left hne
    rw [htop, finrank_top, Module.finrank_self]
  have hg := Submodule.finrank_le g'.range
  rw [Module.finrank_self] at hg
  have hf' := f'.finrank_range_add_finrank_ker
  have hg' := g'.finrank_range_add_finrank_ker
  omega

private theorem wedge_project_step [DecidableEq I] [FiniteDimensional ℝ E]
    {a : I → Row E} {i : I} {z z' : E × ℝ} {J : Set (Option I)}
    (hz : J ⊆ tight (wedgeRows a i) z) (hz' : J ⊆ tight (wedgeRows a i) z')
    (hd : Module.finrank ℝ (commonKernel (wedgeRows a i) J) ≤ 1) :
    Step a z.1 z'.1 := by
  classical
  let K : Set I := {t | (t ≠ i ∧ some t ∈ J) ∨ (t = i ∧ some i ∈ J ∧ none ∈ J)}
  have hk {p : E × ℝ} (hp : J ⊆ tight (wedgeRows a i) p) : K ⊆ tight a p.1 := by
    intro t ht
    rcases ht with ⟨hne, ht⟩ | ⟨heq, ht, hn⟩
    · have h := hp ht
      change wedgeRows a i (some t) p = 1 at h
      simpa [wedge_some, hne, tight] using h
    · subst t
      have h := hp ht
      have h' := hp hn
      change wedgeRows a i (some i) p = 1 at h
      change wedgeRows a i none p = 1 at h'
      rw [wedge_some, if_pos rfl] at h
      rw [wedge_none] at h'
      change a i p.1 = 1
      linarith
  let c : ℝ := if some i ∈ J then -1 else if none ∈ J then 1 else 0
  let f : E →ₗ[ℝ] E × ℝ := LinearMap.id.prod (c • (a i).toLinearMap)
  have hf (v : E) : f v = (v, c * a i v) := by simp [f]
  have hfK (v : commonKernel a K) : f v ∈ commonKernel (wedgeRows a i) J := by
    have hv := mem_commonKernel.mp v.property
    rw [mem_commonKernel]
    intro t ht
    cases t with
    | none =>
      rw [wedge_none, hf]
      by_cases hs : some i ∈ J
      · have h := hv i (Or.inr ⟨rfl, hs, ht⟩)
        simp [h]
      · simp [c, hs, ht]
    | some t =>
      rw [wedge_some, hf]
      by_cases h : t = i
      · subst t
        simp [c, ht]
      · have h' := hv t (Or.inl ⟨h, ht⟩)
        simp [h, h']
  let g := (f.comp (commonKernel a K).subtype).codRestrict
    (commonKernel (wedgeRows a i) J) hfK
  have hg : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    have hh := congrArg (fun z : commonKernel (wedgeRows a i) J => (z : E × ℝ).1) h
    change (f (u : E)).1 = (f (v : E)).1 at hh
    simpa only [hf] using hh
  exact Or.inr ⟨K, hk hz, hk hz', (LinearMap.finrank_le_finrank_of_injective hg).trans hd⟩

private theorem wedge_first_step [DecidableEq I] [FiniteDimensional ℝ E]
    {a : I → Row E} {i : I} {z z' : E × ℝ} {J : Set (Option I)}
    (hi : some i ∉ J) (hn : none ∉ J)
    (hz : J ⊆ tight (wedgeRows a i) z) (hz' : J ⊆ tight (wedgeRows a i) z')
    (hd : Module.finrank ℝ (commonKernel (wedgeRows a i) J) ≤ 1) :
    z.1 = z'.1 := by
  let K := commonKernel (wedgeRows a i) J
  let v : E × ℝ := (0, 1)
  have hv : v ∈ K := by
    rw [mem_commonKernel]
    intro t ht
    cases t with
    | none => exact (hn ht).elim
    | some t =>
      have hne : t ≠ i := by
        rintro rfl
        exact hi ht
      simp [v, wedge_some, hne]
  have hvne : v ≠ 0 := by simp [v]
  have heq : Submodule.span ℝ {v} = K := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)) ?_
    rw [finrank_span_singleton hvne]
    exact hd
  have hdiff : z - z' ∈ K := by
    rw [mem_commonKernel]
    intro t ht
    rw [map_sub, hz ht, hz' ht, sub_self]
  rw [← heq, Submodule.mem_span_singleton] at hdiff
  obtain ⟨r, hr⟩ := hdiff
  have h := congrArg Prod.fst hr
  change r • (0 : E) = z.1 - z'.1 at h
  exact sub_eq_zero.mp (by simpa only [smul_zero] using h.symm)

private theorem perturb_eq [DecidableEq I] (a : I → Row E) (i j : I) (q : Row E)
    (δ : ℝ) : perturbedRows a i j q δ (some j) = pushRow (a j) q δ := by
  simp [perturbedRows]

private theorem perturb_ne [DecidableEq I] (a : I → Row E) (i j : I) (q : Row E)
    (δ : ℝ) {t : Option I} (ht : t ≠ some j) :
    perturbedRows a i j q δ t = wedgeRows a i t := by
  simp [perturbedRows, ht]

private theorem push_apply (a q : Row E) (δ : ℝ) (z : E × ℝ) :
    pushRow a q δ z = (1 - δ) * a z.1 + δ * q z.1 + δ ^ 2 * z.2 := by
  simp [pushRow]

private noncomputable def meanRow (S : Spindle E I) (b : Bool) : Row E :=
  (↑(S.cert b).card : ℝ)⁻¹ • ∑ t ∈ S.cert b, S.rows t

private theorem cert_card_ne_zero (S : Spindle E I) {b : Bool} {j : I}
    (hj : S.color j = b) : ((S.cert b).card : ℝ) ≠ 0 := by
  intro h
  have hc : (S.cert b).card = 0 := by exact_mod_cast h
  have he := Finset.card_eq_zero.mp hc
  have hp : S.pole b = 0 := S.cert_sep b _ (by simp [he])
  have hval := S.value j b
  simp [hj, hp] at hval

private theorem meanRow_pole (S : Spindle E I) {b : Bool} {j : I}
    (hj : S.color j = b) (c : Bool) :
    meanRow S b (S.pole c) = if b = c then 1 else -1 := by
  have hs : ∑ t ∈ S.cert b, S.rows t (S.pole c) =
      ((S.cert b).card : ℝ) * (if b = c then 1 else -1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun t ht => by rw [S.value, S.cert_color b t ht]
  simp [meanRow, ContinuousLinearMap.sum_apply, hs, ← mul_assoc, cert_card_ne_zero S hj]

private theorem meanRow_tight (S : Spindle E I) {b : Bool} {j : I}
    (hj : S.color j = b) {x : E} (hx : x ∈ region S.rows)
    (hq : meanRow S b x = 1) : x = S.pole b := by
  have hs : ∑ t ∈ S.cert b, S.rows t x = ((S.cert b).card : ℝ) := by
    simp only [meanRow, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      smul_eq_mul] at hq
    rwa [inv_mul_eq_iff_eq_mul₀ (cert_card_ne_zero S hj), mul_one] at hq
  have he (t : I) (ht : t ∈ S.cert b) : S.rows t x = 1 := by
    by_contra hn
    have hlt := Finset.sum_lt_sum (g := fun _ => (1 : ℝ)) (fun i _ => hx i)
      ⟨t, ht, lt_of_le_of_ne (hx t) hn⟩
    simp [hs] at hlt
  apply sub_eq_zero.mp
  refine S.cert_sep b _ fun t ht => ?_
  rw [map_sub, he t ht, S.value, S.cert_color b t ht, if_pos rfl, sub_self]

private noncomputable def liftedSpindle [DecidableEq I] [FiniteDimensional ℝ E]
    (S : Spindle E I) (b : Bool) (i j : I)
    (hi : S.color i = !b) (hj : S.color j = b) (hjc : j ∉ S.cert b) {δ : ℝ}
    (hδ : δ ≠ 0)
    (hbd : Bornology.IsBounded (region (perturbedRows S.rows i j (meanRow S b) δ))) :
    Spindle (E × ℝ) (Option I) := by
  have hij : i ≠ j := by
    intro h
    have he : b = !b := hj.symm.trans (h ▸ hi)
    cases b <;> simp at he
  let A := perturbedRows S.rows i j (meanRow S b) δ
  let cert (c : Bool) : Finset (Option I) :=
    insert (if c = b then some j else none) ((S.cert c).map ⟨some, Option.some_injective _⟩)
  have hcert (c : Bool) {t : I} (ht : t ∈ S.cert c) : some t ∈ cert c := by
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨t, ht, rfl⟩)
  refine {
    rows := A
    color := fun t => t.elim (!b) S.color
    pole := fun c => (S.pole c, 0)
    value := ?_
    cert := cert
    cert_card := ?_
    cert_color := ?_
    cert_sep := ?_
    bounded := hbd }
  · intro t c
    dsimp [A]
    cases t with
    | none =>
      change perturbedRows S.rows i j (meanRow S b) δ none (S.pole c, 0) = _
      rw [perturb_ne _ _ _ _ _ (t := none) (by simp), wedge_none]
      simp [S.value, hi]
    | some t =>
      change perturbedRows S.rows i j (meanRow S b) δ (some t) (S.pole c, 0) = _
      by_cases h : t = j
      · subst t
        rw [perturb_eq, push_apply, meanRow_pole S hj, S.value, hj]
        simp only [Option.elim_some]
        change (1 - δ) * (if b = c then 1 else -1) + δ * (if b = c then 1 else -1) + δ ^ 2 * 0 = _
        simp only [hj]
        split <;> ring
      · rw [perturb_ne _ _ _ _ _ (Option.some_injective _ |>.ne h), wedge_some]
        rw [S.value]
        simp only [Option.elim_some]
        by_cases ht : t = i <;> simp only [ht, ↓reduceIte, add_zero] <;> rfl
  · intro c
    simp only [Module.finrank_prod, Module.finrank_self]
    exact (Finset.card_insert_le _ _).trans (by simpa using Nat.succ_le_succ (S.cert_card c))
  · intro c t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · dsimp only [Option.elim]
      by_cases h : c = b
      · simp [h, hj]
      · have he : c = !b := by cases c <;> cases b <;> simp_all
        simp [h, he]
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht
      exact S.cert_color c u hu
  · intro c z hz
    by_cases hcb : c = b
    · subst c
      have hz₁ : z.1 = 0 := by
        refine S.cert_sep b z.1 fun t ht => ?_
        have hti : t ≠ i := by
          intro heq
          subst t
          have he := S.cert_color b i ht
          rw [hi] at he
          cases b <;> simp at he
        have htj : t ≠ j := by
          intro heq
          subst t
          exact hjc ht
        have h := hz (some t) (hcert b ht)
        dsimp [A] at h
        rw [perturb_ne _ _ _ _ _ (Option.some_injective _ |>.ne htj), wedge_some,
          if_neg hti, add_zero] at h
        exact h
      have h := hz (some j) (by simp [cert])
      dsimp [A] at h
      rw [perturb_eq, push_apply, hz₁] at h
      simp only [map_zero, mul_zero, add_zero, zero_add] at h
      exact Prod.ext hz₁ ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hδ))
    · have hc : c = !b := by cases c <;> cases b <;> simp_all
      have hn := hz none (by simp [cert, hcb])
      dsimp [A] at hn
      rw [perturb_ne _ _ _ _ _ (t := none) (by simp), wedge_none] at hn
      have hz₁ : z.1 = 0 := by
        refine S.cert_sep c z.1 fun t ht => ?_
        have htj : t ≠ j := by
          intro heq
          subst t
          exact hcb ((S.cert_color c j ht).symm.trans hj)
        have h := hz (some t) (hcert c ht)
        dsimp [A] at h
        rw [perturb_ne _ _ _ _ _ (Option.some_injective _ |>.ne htj), wedge_some] at h
        by_cases hti : t = i
        · subst t
          rw [if_pos rfl] at h
          linarith
        · simpa [hti] using h
      rw [hz₁, map_zero] at hn
      exact Prod.ext hz₁ (by change z.2 = 0; linarith)

private theorem perturbed_tendsto [DecidableEq I]
    (a : I → Row E) (i j : I) (hij : i ≠ j) (q : Row E) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (u : Option I) :
    Tendsto (fun n => perturbedRows a i j q (δ n) u) atTop (𝓝 (wedgeRows a i u)) := by
  by_cases hu : u = some j
  · subst u
    simp only [perturb_eq]
    have hcont : Continuous (pushRow (a j) q) := by
      unfold pushRow
      have hrewrite (t : ℝ) :
          ((1 - t) • a j + t • q) ∘L ContinuousLinearMap.fst ℝ E ℝ =
          (1 - t) • (a j ∘L ContinuousLinearMap.fst ℝ E ℝ) +
            t • (q ∘L ContinuousLinearMap.fst ℝ E ℝ) := by
        apply ContinuousLinearMap.ext
        intro x
        simp
      simp_rw [hrewrite]
      fun_prop
    have hzero : pushRow (a j) q 0 = wedgeRows a i (some j) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [push_apply, wedge_some, hij.symm]
    rw [← hzero]
    exact (hcont.tendsto 0).comp hδ
  · simp only [perturb_ne _ _ _ _ _ hu]
    exact tendsto_const_nhds

private theorem eval_tendsto {a : ℕ → Row E} {w : Row E} {x : ℕ → E} {z : E}
    (ha : Tendsto a atTop (𝓝 w)) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => a n (x n)) atTop (𝓝 (w z)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hx)

private theorem limit_constant {X : Type*} [TopologicalSpace X] [T2Space X]
    {x : ℕ → X} {z c : X} (hx : Tendsto x atTop (𝓝 z)) (hc : ∀ n, x n = c) :
    z = c := by
  apply tendsto_nhds_unique hx
  simpa only [show x = fun _ => c from funext hc] using tendsto_const_nhds

private theorem region_limit {w : I → Row E} {a : ℕ → I → Row E}
    {x : ℕ → E} {z : E}
    (ha : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (w t)))
    (hx : Tendsto x atTop (𝓝 z)) (hm : ∀ n, x n ∈ region (a n)) :
    z ∈ region w := fun t => le_of_tendsto' (eval_tendsto (ha t) hx) (fun n => hm n t)

private theorem tight_limit {w : I → Row E} {a : ℕ → I → Row E}
    {x : ℕ → E} {z : E} {J : Set I}
    (ha : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (w t)))
    (hx : Tendsto x atTop (𝓝 z)) (hm : ∀ n, J ⊆ tight (a n) (x n)) :
    J ⊆ tight w z := fun t ht => limit_constant (eval_tendsto (ha t) hx) (fun n => hm n ht)

private theorem kernel_eq_of_rows {a a' : I → Row E} {J : Set I}
    (h : ∀ t ∈ J, a t = a' t) : commonKernel a J = commonKernel a' J := by
  ext v
  simp only [mem_commonKernel]
  exact ⟨fun hv t ht => h t ht ▸ hv t ht, fun hv t ht => (h t ht).symm ▸ hv t ht⟩

private theorem kernel_split (a : I → Row E) {J : Set I} {j : I} (hj : j ∈ J) :
    commonKernel a J = commonKernel a (J \ {j}) ⊓ (a j).ker := by
  ext v
  simp only [mem_commonKernel, Submodule.mem_inf, LinearMap.mem_ker]
  refine ⟨fun h => ⟨fun t ht => h t ht.1, h j hj⟩, ?_⟩
  intro ⟨h, hh⟩ t ht
  by_cases he : t = j
  · rwa [he]
  · exact h t ⟨ht, he⟩

/-- A limiting line-face either remains a line-face in the wedge, or its
projection collapses to the perturbed pole. -/
private theorem limit_step_support [DecidableEq I] [FiniteDimensional ℝ E]
    (S : Spindle E I) {b : Bool} {i j : I} (hj : S.color j = b) (hij : i ≠ j)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδne : ∀ n, δ n ≠ 0)
    {J : Set (Option I)} {x y : ℕ → E × ℝ} {z z' : E × ℝ}
    (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z'))
    (hxm : ∀ n, x n ∈ region (perturbedRows S.rows i j (meanRow S b) (δ n)))
    (hym : ∀ n, y n ∈ region (perturbedRows S.rows i j (meanRow S b) (δ n)))
    (hxJ : ∀ n, J ⊆ tight (perturbedRows S.rows i j (meanRow S b) (δ n)) (x n))
    (hyJ : ∀ n, J ⊆ tight (perturbedRows S.rows i j (meanRow S b) (δ n)) (y n))
    (hd : Module.finrank ℝ
      (commonKernel (perturbedRows S.rows i j (meanRow S b) (δ 0)) J) ≤ 1) :
    Module.finrank ℝ (commonKernel (wedgeRows S.rows i) J) ≤ 1 ∨
      (z.1 = S.pole b ∧ z'.1 = S.pole b) := by
  let w := wedgeRows S.rows i
  let a := fun n => perturbedRows S.rows i j (meanRow S b) (δ n)
  let K := commonKernel w (J \ {some j})
  have ha : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (w t)) :=
    perturbed_tendsto _ _ _ hij _ hδ
  have hr : ∀ n t, t ≠ some j → a n t = w t := fun n t ht => perturb_ne _ _ _ _ _ ht
  have hK (n : ℕ) : commonKernel (a n) (J \ {some j}) = K :=
    kernel_eq_of_rows fun t ht => hr n t ht.2
  by_cases hk : some j ∈ J
  · by_cases hzero : (w (some j)).toLinearMap.comp K.subtype = 0
    · right
      have hcollapse {u : ℕ → E × ℝ} {v : E × ℝ}
          (hu : Tendsto u atTop (𝓝 v)) (hum : ∀ n, u n ∈ region (a n))
          (huJ : ∀ n, J ⊆ tight (a n) (u n)) : v.1 = S.pole b := by
        have hvJ := tight_limit ha hu huJ
        have hav (n : ℕ) : w (some j) (u n) = 1 := by
          have hmem : u n - v ∈ K := by
            rw [mem_commonKernel]
            intro t ht
            rw [map_sub, ← hr n t ht.2, huJ n ht.1, hr n t ht.2, hvJ ht.1, sub_self]
          have hh := LinearMap.congr_fun hzero ⟨u n - v, hmem⟩
          change w (some j) (u n - v) = 0 at hh
          rw [map_sub, hvJ hk] at hh
          exact sub_eq_zero.mp hh
        have hmean (n : ℕ) : meanRow S b (u n).1 + δ n * (u n).2 = 1 := by
          have hw := hav n
          change wedgeRows S.rows i (some j) (u n) = 1 at hw
          rw [wedge_some, if_neg hij.symm, add_zero] at hw
          have hh := huJ n hk
          change perturbedRows S.rows i j (meanRow S b) (δ n) (some j) (u n) = 1 at hh
          rw [perturb_eq, push_apply, hw] at hh
          have hg : δ n * (meanRow S b (u n).1 + δ n * (u n).2 - 1) = 0 := by
            calc
              _ = (1 - δ n) * 1 + δ n * meanRow S b (u n).1 + δ n ^ 2 * (u n).2 - 1 := by ring
              _ = 0 := sub_eq_zero.mpr hh
          exact sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left (hδne n))
        have hlim : Tendsto (fun n => meanRow S b (u n).1 + δ n * (u n).2)
            atTop (𝓝 (meanRow S b v.1)) := by
          have hfst := (continuous_fst.tendsto v).comp hu
          have hsnd := (continuous_snd.tendsto v).comp hu
          simpa using (((meanRow S b).continuous.tendsto v.1).comp hfst).add (hδ.mul hsnd)
        exact meanRow_tight S hj (wedge_mem (region_limit ha hu hum))
          (limit_constant hlim hmean)
      exact ⟨hcollapse hx hxm hxJ, hcollapse hy hym hyJ⟩
    · left
      rw [kernel_split w hk]
      change Module.finrank ℝ (K ⊓ (w (some j)).toLinearMap.ker : Submodule ℝ (E × ℝ)) ≤ 1
      have hh := ker_finrank_le_of_nonzero_restriction K (w (some j)).toLinearMap
        (a 0 (some j)).toLinearMap hzero
      apply hh.trans
      change Module.finrank ℝ (K ⊓ (a 0 (some j)).ker : Submodule ℝ (E × ℝ)) ≤ 1
      rw [← hK 0, ← kernel_split (a 0) hk]
      exact hd
  · left
    rw [kernel_eq_of_rows (a' := a 0) fun t ht => (hr 0 t (by rintro rfl; exact hk ht)).symm]
    exact hd

private def stepSupport (a : I → Row E) (x y : E) (s : Option (Set I)) : Prop :=
  match s with
  | none => x = y
  | some J => J ⊆ tight a x ∧ J ⊆ tight a y ∧ Module.finrank ℝ (commonKernel a J) ≤ 1

private theorem exists_stepSupport {a : I → Row E} {x y : E} (h : Step a x y) :
    ∃ s, stepSupport a x y s := by
  rcases h with h | ⟨J, hJ⟩
  · exact ⟨none, h⟩
  · exact ⟨some J, hJ⟩

private theorem perturbed_chain_eventually [DecidableEq I] [FiniteDimensional ℝ E] [Fintype I]
    (S : Spindle E I) {b : Bool} {i j : I} {k : ℕ}
    (hi : S.color i = !b) (hj : S.color j = b) (hij : i ≠ j)
    (hk : ¬ Chain S.rows k (S.pole b) (S.pole (!b)))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδne : ∀ n, δ n ≠ 0)
    {R : ℝ}
    (hb : ∀ᶠ n in atTop,
      region (perturbedRows S.rows i j (meanRow S b) (δ n)) ⊆ Metric.closedBall 0 R) :
    ∀ᶠ n in atTop, ¬ Chain (perturbedRows S.rows i j (meanRow S b) (δ n)) (k + 1)
      (S.pole b, 0) (S.pole (!b), 0) := by
  classical
  let a := fun n => perturbedRows S.rows i j (meanRow S b) (δ n)
  let w := wedgeRows S.rows i
  let B : Set (E × ℝ) := Metric.closedBall 0 R
  have ha : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (w t)) :=
    perturbed_tendsto _ _ _ hij _ hδ
  by_contra hbad
  have hf : ∃ᶠ n in atTop, Chain (a n) (k + 1) (S.pole b, 0) (S.pole (!b), 0) := by
    exact (Filter.not_eventually.mp hbad).mono fun _ hn => not_not.mp hn
  have hc : ∃ᶠ n in atTop, ∃ s : Fin (k + 1) → Option (Set (Option I)),
      ∃ p : Fin (k + 1 + 1) → E × ℝ,
        p 0 = (S.pole b, 0) ∧ p (Fin.last (k + 1)) = (S.pole (!b), 0) ∧
        (∀ t, p t ∈ region (a n)) ∧ (∀ t, p t ∈ B) ∧
        (∀ t, stepSupport (a n) (p t.castSucc) (p t.succ) (s t)) := by
    refine (hf.and_eventually hb).mono fun n hn => ?_
    obtain ⟨⟨p, hp₀, hp₁, hm, hs⟩, hball⟩ := hn
    choose s hs using fun t => exists_stepSupport (hs t)
    exact ⟨s, p, hp₀, hp₁, hm, fun t => hball (hm t), hs⟩
  rw [Filter.frequently_exists] at hc
  obtain ⟨s, hs⟩ := hc
  obtain ⟨φ, hφ, hφs⟩ := Filter.extraction_of_frequently_atTop hs
  choose p hp₀ hp₁ hpm hpb hps using hφs
  have hcompact : IsCompact (Set.pi (Set.univ : Set (Fin (k + 1 + 1))) (fun _ => B)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨z, _, ψ, hψ, hz⟩ := hcompact.tendsto_subseq
    (x := p) (fun n t _ => hpb n t)
  let u := fun n => p (ψ n)
  let r := φ ∘ ψ
  have hr : Tendsto r atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hu (t : Fin (k + 1 + 1)) : Tendsto (fun n => u n t) atTop (𝓝 (z t)) :=
    tendsto_pi_nhds.mp hz t
  have hm (t : Fin (k + 1 + 1)) : z t ∈ region w :=
    region_limit (fun j => (ha j).comp hr) (hu t) (fun n => hpm (ψ n) t)
  have hz₀ : z 0 = (S.pole b, 0) := limit_constant (hu 0) (fun n => hp₀ (ψ n))
  have hz₁ : z (Fin.last (k + 1)) = (S.pole (!b), 0) :=
    limit_constant (hu _) (fun n => hp₁ (ψ n))
  have hs' (t : Fin (k + 1)) :
      (z t.castSucc).1 = (z t.succ).1 ∨
        ∃ J : Set (Option I), J ⊆ tight w (z t.castSucc) ∧ J ⊆ tight w (z t.succ) ∧
          Module.finrank ℝ (commonKernel w J) ≤ 1 := by
    have hstep (n : ℕ) := hps (ψ n) t
    cases hst : s t with
    | none =>
      left
      have heq (n : ℕ) : u n t.castSucc = u n t.succ := by
        simpa only [hst, stepSupport, u] using hstep n
      have hleft := hu t.castSucc
      simp_rw [heq] at hleft
      exact congrArg Prod.fst (tendsto_nhds_unique hleft (hu t.succ))
    | some J =>
      have hJ (n : ℕ) :
          J ⊆ tight (a (r n)) (u n t.castSucc) ∧ J ⊆ tight (a (r n)) (u n t.succ) ∧
            Module.finrank ℝ (commonKernel (a (r n)) J) ≤ 1 := by
        simpa only [hst, stepSupport, u, r, Function.comp_apply] using hstep n
      have lim := limit_step_support S hj hij (hδ.comp hr) (fun n => hδne (r n))
        (hu t.castSucc) (hu t.succ) (fun n => hpm (ψ n) _) (fun n => hpm (ψ n) _)
        (fun n => (hJ n).1) (fun n => (hJ n).2.1) (hJ 0).2.2
      rcases lim with hd | ⟨hL, hR⟩
      · exact Or.inr ⟨J, tight_limit (fun j => (ha j).comp hr) (hu _) (fun n => (hJ n).1),
          tight_limit (fun j => (ha j).comp hr) (hu _) (fun n => (hJ n).2.1), hd⟩
      · exact Or.inl (hL.trans hR.symm)
  have hfirst : (z (0 : Fin (k + 1)).succ).1 = S.pole b := by
    have h0 : (0 : Fin (k + 1)).castSucc = 0 := rfl
    rcases hs' 0 with h | ⟨J, hJ₀, hJ₁, hd⟩
    · simpa only [h0, hz₀] using h.symm
    · rw [h0, hz₀] at hJ₀
      have hne : S.color i ≠ b := by
        rw [hi]
        cases b <;> decide
      have hnone : none ∉ J := by
        intro hg
        have h := hJ₀ hg
        change wedgeRows S.rows i none (S.pole b, 0) = 1 at h
        norm_num [wedge_none, S.value, hne] at h
      have hsome : some i ∉ J := by
        intro hg
        have h := hJ₀ hg
        change wedgeRows S.rows i (some i) (S.pole b, 0) = 1 at h
        norm_num [wedge_some, S.value, hne] at h
      exact (wedge_first_step hsome hnone hJ₀ hJ₁ hd).symm
  apply hk
  refine ⟨fun t => (z t.succ).1, hfirst, ?_, fun t => wedge_mem (hm _), ?_⟩
  · simpa using congrArg Prod.fst hz₁
  · intro t
    change Step S.rows (z t.castSucc.succ).1 (z t.succ.succ).1
    have he : t.castSucc.succ = t.succ.castSucc := rfl
    rw [he]
    rcases hs' t.succ with h | ⟨J, hJ₀, hJ₁, hd⟩
    · exact Or.inl h
    · exact wedge_project_step hJ₀ hJ₁ hd

private theorem wedge_step [FiniteDimensional ℝ E] [Fintype I]
    (S : Spindle E I) (b : Bool) (i j : I) (k : ℕ)
    (hi : S.color i = !b) (hj : S.color j = b) (hjc : j ∉ S.cert b)
    (hk : ¬ Chain S.rows k (S.pole b) (S.pole (!b))) :
    ∃ T : Spindle (E × ℝ) (Option I),
      (∀ t, T.color (some t) = S.color t) ∧ T.color none = !b ∧
      (∀ c, T.pole c = (S.pole c, 0)) ∧
      ¬ Chain T.rows (k + 1) (T.pole b) (T.pole (!b)) := by
  classical
  have hij : i ≠ j := by
    intro h
    have he : b = !b := hj.symm.trans (h ▸ hi)
    cases b <;> simp at he
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδne (n : ℕ) : δ n ≠ 0 := by dsimp [δ]; positivity
  obtain ⟨R, hR⟩ := regions_bounded_near (wedge_bounded i S.bounded)
    (perturbed_tendsto S.rows i j hij (meanRow S b) hδ)
  have hs := perturbed_chain_eventually S hi hj hij hk hδ hδne hR
  obtain ⟨n, hn, hshort⟩ := (hR.and hs).exists
  let T := liftedSpindle S b i j hi hj hjc (hδne n) (Metric.isBounded_closedBall.subset hn)
  exact ⟨T, fun _ => rfl, rfl, fun _ => rfl, hshort⟩

open OMA.S_arxiv_2502_05199 (Point Facets vertexGraph)

private noncomputable def Spindle.pull {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Spindle E I) (e : F ≃L[ℝ] E) : Spindle F I where
  rows i := S.rows i ∘L e.toContinuousLinearMap
  color := S.color
  pole b := e.symm (S.pole b)
  value i b := by simpa using S.value i b
  cert := S.cert
  cert_card b := by rw [e.toLinearEquiv.finrank_eq]; exact S.cert_card b
  cert_color := S.cert_color
  cert_sep b v hv := by
    apply e.injective
    simpa using S.cert_sep b (e v) hv
  bounded := by
    have h := e.symm.toContinuousLinearMap.lipschitz.isBounded_image S.bounded
    apply h.subset
    intro x hx
    exact ⟨e x, hx, e.symm_apply_apply x⟩

private theorem Chain.push {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    (S : Spindle E I) (e : F ≃L[ℝ] E) {k : ℕ} {x y : F}
    (hc : Chain (S.pull e).rows k x y) : Chain S.rows k (e x) (e y) := by
  obtain ⟨p, hx, hy, hm, hs⟩ := hc
  refine ⟨fun t => e (p t), congrArg e hx, congrArg e hy, hm, fun t => ?_⟩
  rcases hs t with h | ⟨J, hL, hR, hd⟩
  · exact Or.inl (congrArg e h)
  · refine Or.inr ⟨J, hL, hR, ?_⟩
    let f : commonKernel S.rows J →ₗ[ℝ] commonKernel (S.pull e).rows J :=
      (e.symm.toLinearEquiv.toLinearMap.comp (commonKernel S.rows J).subtype).codRestrict _
        (fun z => mem_commonKernel.mpr fun i hi => by
          change S.rows i (e (e.symm z.val)) = 0
          rw [e.apply_symm_apply]
          exact mem_commonKernel.mp z.property i hi)
    exact (LinearMap.finrank_le_finrank_of_injective
      (f := f) (fun u v hu => Subtype.val_injective (e.symm.injective (congrArg Subtype.val hu)))).trans hd

private theorem Spindle.exists_split [Fintype I] (S : Spindle E I) (hne : ∃ v : E, v ≠ 0)
    (h : 2 * Module.finrank ℝ E < Fintype.card I) :
    ∃ (b : Bool) (i j : I), S.color i = !b ∧ S.color j = b ∧ j ∉ S.cert b := by
  classical
  have hbig : ∃ b : Bool, Module.finrank ℝ E <
      (Finset.univ.filter fun i => S.color i = b).card := by
    by_contra! hc
    have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => S.color i = true)
    have he' : (Finset.univ.filter (fun i => S.color i = true)).card +
        (Finset.univ.filter (fun i => S.color i = false)).card = Fintype.card I := by
      simpa only [Bool.not_eq_true, Finset.card_univ] using he
    have h₀ := hc false
    have h₁ := hc true
    omega
  obtain ⟨b, hb⟩ := hbig
  have hj : ∃ j ∈ Finset.univ.filter (fun i => S.color i = b), j ∉ S.cert b := by
    by_contra! hh
    exact (not_le_of_gt hb) ((Finset.card_le_card hh).trans (S.cert_card b))
  obtain ⟨j, hj, hjc⟩ := hj
  have hn : (S.cert (!b)).Nonempty := by
    by_contra h0
    obtain ⟨v, hv⟩ := hne
    exact hv (S.cert_sep (!b) v fun i hi => (h0 ⟨i, hi⟩).elim)
  obtain ⟨i, hi⟩ := hn
  exact ⟨b, i, j, S.cert_color _ _ hi, (Finset.mem_filter.mp hj).2, hjc⟩

private def LiftIndex : ℕ → Type
  | 0 => Fin 24
  | k + 1 => Option (LiftIndex k)

private instance liftIndexFintype (k : ℕ) : Fintype (LiftIndex k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 24))
  | succ k ih =>
    letI : Fintype (LiftIndex k) := ih
    exact inferInstanceAs (Fintype (Option (LiftIndex k)))

private theorem liftIndex_card (k : ℕ) : Fintype.card (LiftIndex k) = 24 + k := by
  induction k with
  | zero => exact Fintype.card_fin 24
  | succ k ih =>
    change Fintype.card (Option (LiftIndex k)) = 24 + (k + 1)
    rw [Fintype.card_option, ih]
    omega

private theorem lift_iterate
    (S : Spindle (Point 5) (Fin 24)) (hS : ¬ Chain S.rows 5 (S.pole false) (S.pole true))
    (k : ℕ) (hk : k ≤ 14) :
    ∃ T : Spindle (Point (5 + k)) (LiftIndex k),
      ¬ Chain T.rows (5 + k) (T.pole false) (T.pole true) := by
  induction k with
  | zero => exact ⟨S, hS⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih (by omega)
    obtain ⟨b, i, j, hi, hj, hjc⟩ := T.exists_split
      (⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩)
      (by rw [Module.finrank_fin_fun, liftIndex_card]; omega)
    have hb : ¬ Chain T.rows (5 + k) (T.pole b) (T.pole (!b)) := by
      cases b
      · exact hT
      · exact fun h => hT h.symm
    obtain ⟨U, _, _, _, hU⟩ := wedge_step T b i j (5 + k) hi hj hjc hb
    let e : Point (5 + (k + 1)) ≃L[ℝ] Point (5 + k) × ℝ :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_fin_fun, Module.finrank_prod, Nat.add_assoc])).toContinuousLinearEquiv
    refine ⟨U.pull e, fun h => ?_⟩
    have h' := h.push U e
    change Chain U.rows (5 + k + 1) (e (e.symm (U.pole false))) (e (e.symm (U.pole true))) at h'
    simp only [e.apply_symm_apply] at h'
    cases b
    · exact hU h'
    · exact hU h'.symm

private theorem region_convex (a : I → Row E) : Convex ℝ (region a) := by
  intro x hx y hy r s hr hs hrs i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc
    r * a i x + s * a i y ≤ r * 1 + s * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) hr) (mul_le_mul_of_nonneg_left (hy i) hs)
    _ = 1 := by simpa using hrs

private theorem region_closed (a : I → Row E) : IsClosed (region a) := by
  have h : region a = ⋂ i, {x | a i x ≤ 1} := by ext x; simp [region]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (a i).continuous continuous_const

private theorem region_full [Finite I] (a : I → Row E) :
    affineSpan ℝ (region a) = ⊤ := by
  apply affineSpan_eq_top_of_nonempty_interior
  rw [(region_convex a).convexHull_eq]
  refine ⟨0, mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun i => ?_)⟩
  exact ((a i).continuous.tendsto 0).eventually
    (gt_mem_nhds (show a i 0 < 1 by simp)) |>.mono fun _ h => h.le

private theorem local_feasible [Finite I] {a : I → Row E} {x v : E}
    (hx : x ∈ region a) (hv : v ∈ commonKernel a (tight a x)) :
    ∀ᶠ n : ℕ in atTop, x + (1 / ((n : ℝ) + 1)) • v ∈ region a := by
  refine eventually_all.mpr fun i => ?_
  change ∀ᶠ n : ℕ in atTop, a i (x + (1 / ((n : ℝ) + 1)) • v) ≤ 1
  by_cases hi : i ∈ tight a x
  · have h := mem_commonKernel.mp hv i hi
    exact Eventually.of_forall fun n => by
      rw [map_add, map_smul, h, smul_zero, add_zero]
      exact hx i
  · have hlt : a i x < 1 := lt_of_le_of_ne (hx i) hi
    have hlim : Tendsto (fun n : ℕ => a i (x + (1 / ((n : ℝ) + 1)) • v))
        atTop (𝓝 (a i x)) := by
      have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simp only [map_add, map_smul, smul_eq_mul]
      have h := (tendsto_const_nhds (x := a i x)).add
        (hδ.mul (tendsto_const_nhds (x := a i v)))
      simpa only [zero_mul, add_zero] using h
    exact (hlim.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le

private theorem exposing_annihilates [Finite I] {a : I → Row E} {x : E} {l : Row E}
    (hx : x ∈ region a) (hl : ∀ y ∈ region a, l y ≤ l x)
    {v : E} (hv : v ∈ commonKernel a (tight a x)) : l v = 0 := by
  obtain ⟨n, hp, hm⟩ := ((local_feasible hx hv).and
    (local_feasible hx ((commonKernel a (tight a x)).neg_mem hv))).exists
  have hp' := hl _ hp
  have hm' := hl _ hm
  rw [map_add, map_smul, smul_eq_mul] at hp'
  rw [map_add, map_smul, smul_eq_mul, map_neg] at hm'
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact (mul_eq_zero.mp (show (1 / ((n : ℝ) + 1)) * l v = 0 by linarith)).resolve_left hn.ne'

private theorem affineSpan_direction_le_ker {F : Set E} {x : E} (hx : x ∈ F)
    (l : Row E) (h : ∀ y ∈ F, l y = l x) :
    (affineSpan ℝ F).direction ≤ l.ker := by
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hx]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  change l (y - x) = 0
  rw [map_sub, h y hy, sub_self]

private theorem tight_midpoint {a : I → Row E} {x y : E}
    (hx : x ∈ region a) (hy : y ∈ region a) :
    tight a (midpoint ℝ x y) = tight a x ∩ tight a y := by
  ext i
  change a i (midpoint ℝ x y) = 1 ↔ a i x = 1 ∧ a i y = 1
  rw [midpoint_eq_smul_add, invOf_eq_inv, map_smul, map_add, smul_eq_mul]
  norm_num
  constructor
  · intro h
    constructor <;> linarith [hx i, hy i]
  · rintro ⟨h, h'⟩
    rw [h, h']
    norm_num

private theorem exposed_segment_step [Finite I] [FiniteDimensional ℝ E]
    {a : I → Row E} {x y : E} (h : IsExposed ℝ (region a) (segment ℝ x y)) :
    Step a x y := by
  have hx := h.subset (left_mem_segment ℝ x y)
  have hy := h.subset (right_mem_segment ℝ x y)
  let m := midpoint ℝ x y
  have hm : m ∈ segment ℝ x y := midpoint_mem_segment x y
  obtain ⟨l, hl⟩ := h ⟨m, hm⟩
  have hm' := hl ▸ hm
  refine Or.inr ⟨tight a m, ?_, ?_, ?_⟩
  · rw [tight_midpoint hx hy]; exact inter_subset_left
  · rw [tight_midpoint hx hy]; exact inter_subset_right
  have hle : commonKernel a (tight a m) ≤ (affineSpan ℝ (segment ℝ x y)).direction := by
    intro v hv
    obtain ⟨n, hn⟩ := (local_feasible hm'.1 hv).exists
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht : t ≠ 0 := by dsimp [t]; positivity
    have hzero := exposing_annihilates hm'.1 hm'.2 hv
    have hval : l (m + t • v) = l m := by simp [map_add, map_smul, hzero]
    have hp : m + t • v ∈ segment ℝ x y := by
      rw [hl]
      exact ⟨hn, fun z hz => hval ▸ hm'.2 z hz⟩
    have hh := (affineSpan ℝ (segment ℝ x y)).vsub_mem_direction
      (mem_affineSpan ℝ hp) (mem_affineSpan ℝ hm)
    have hh' : t • v ∈ (affineSpan ℝ (segment ℝ x y)).direction := by
      simpa [vsub_eq_sub] using hh
    exact (Submodule.smul_mem_iff _ ht).mp hh'
  refine (Submodule.finrank_mono hle).trans ?_
  rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair_rev]
  simpa using (finrank_span_le_card (R := ℝ) ({y - x} : Set E))

private theorem extreme_support_unique [Finite I] {a : I → Row E} {x y : E}
    (hx : x ∈ (region a).extremePoints ℝ) (he : tight a x ⊆ tight a y) : x = y := by
  have hv : y - x ∈ commonKernel a (tight a x) := by
    apply mem_commonKernel.mpr
    intro i hi
    have hj := he hi
    change a i x = 1 at hi
    change a i y = 1 at hj
    rw [map_sub, hi, hj, sub_self]
  obtain ⟨n, hp, hm⟩ := ((local_feasible hx.1 hv).and
    (local_feasible hx.1 ((commonKernel a (tight a x)).neg_mem hv))).exists
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hmid : x = midpoint ℝ (x + t • (y - x)) (x + t • (-(y - x))) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hopen := midpoint_mem_openSegment (𝕜 := ℝ) (x + t • (y - x)) (x + t • (-(y - x)))
  rw [← hmid] at hopen
  have h := hx.2 hp hm hopen
  have hz : t • (y - x) = 0 := add_left_cancel (h.trans (add_zero x).symm)
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht)).symm

private theorem extreme_support_inj [Finite I] (a : I → Row E) :
    Set.InjOn (tight a) ((region a).extremePoints ℝ) :=
  fun _ hx _ _ he => extreme_support_unique hx (he ▸ Subset.rfl)

private theorem Spindle.finite_hull [Finite I] [FiniteDimensional ℝ E] (S : Spindle E I) :
    ∃ V : Finset E, V.Nonempty ∧ region S.rows = convexHull ℝ (V : Set E) := by
  have hc : IsCompact (region S.rows) :=
    (Metric.isCompact_iff_isClosed_bounded).2 ⟨region_closed _, S.bounded⟩
  have hf : ((region S.rows).extremePoints ℝ).Finite :=
    (Set.toFinite (Set.univ : Set (Set I))).of_injOn (fun _ _ => Set.mem_univ _)
      (extreme_support_inj S.rows)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hc.extremePoints_nonempty ⟨S.pole false, S.pole_mem false⟩
    exact ⟨x, hf.mem_toFinset.mpr hx⟩
  · rw [hf.coe_toFinset]
    exact (closure_convexHull_extremePoints hc (region_convex _)).symm.trans
      (hf.isCompact_convexHull ℝ).isClosed.closure_eq

private theorem Spindle.pole_exposed (S : Spindle E I) (b : Bool) :
    S.pole b ∈ (region S.rows).exposedPoints ℝ := by
  classical
  refine ⟨S.pole_mem b, ∑ i ∈ S.cert b, S.rows i, fun y hy => ?_⟩
  have h (i : I) (hi : i ∈ S.cert b) : S.rows i (S.pole b) = 1 := by
    rw [S.value, if_pos (S.cert_color _ _ hi)]
  simp only [ContinuousLinearMap.sum_apply]
  have ho : ∀ i ∈ S.cert b, S.rows i y ≤ S.rows i (S.pole b) := fun i hi => h i hi ▸ hy i
  refine ⟨Finset.sum_le_sum ho, fun hsum => ?_⟩
  apply sub_eq_zero.mp
  apply S.cert_sep b
  intro i hi
  rw [map_sub, sub_eq_zero]
  exact le_antisymm (ho i hi) (by_contra fun hlt =>
    (not_lt_of_ge hsum) (Finset.sum_lt_sum ho ⟨i, hi, lt_of_not_ge hlt⟩))

private theorem exposed_of_tight_subset [Finite I] {a : I → Row E} {F : Set E}
    (hF : IsExposed ℝ (region a) F) {x y : E} (hx : x ∈ F) (hy : y ∈ region a)
    (hxy : tight a x ⊆ tight a y) : y ∈ F := by
  obtain ⟨l, hl⟩ := hF ⟨x, hx⟩
  have hx' := hl ▸ hx
  have hv : y - x ∈ commonKernel a (tight a x) := by
    apply mem_commonKernel.mpr
    intro i hi
    have hj := hxy hi
    change a i x = 1 at hi
    change a i y = 1 at hj
    rw [map_sub, hi, hj, sub_self]
  have hh := exposing_annihilates hx'.1 hx'.2 hv
  rw [map_sub, sub_eq_zero] at hh
  rw [hl]
  exact ⟨hy, fun z hz => hh ▸ hx'.2 z hz⟩

private theorem number_facets_le {d : ℕ} [Fintype I] (a : I → Row (Point d)) :
    (Facets (region a)).ncard ≤ Fintype.card I := by
  classical
  let cut : I → Set (Point d) := fun i => {x | x ∈ region a ∧ i ∈ tight a x}
  have h : Facets (region a) ⊆ range cut := by
    intro F hF
    obtain ⟨hne, he, hd⟩ := hF
    have hex : ∃ n : ℕ, ∃ x ∈ F, (tight a x).ncard = n := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨_, x, hx, rfl⟩
    obtain ⟨x, hx, hmin⟩ := Nat.find_spec hex
    have hxt : ∀ y ∈ F, tight a x ⊆ tight a y := by
      intro y hy
      let m := midpoint ℝ x y
      have hm : m ∈ F := (he.convex (region_convex a)).segment_subset hx hy (midpoint_mem_segment x y)
      have htm : tight a m = tight a x ∩ tight a y := tight_midpoint (he.subset hx) (he.subset hy)
      have hle : tight a m ⊆ tight a x := by rw [htm]; exact inter_subset_left
      have hcard : (tight a x).ncard ≤ (tight a m).ncard := by
        rw [hmin]
        exact Nat.find_min' hex ⟨m, hm, rfl⟩
      have heq : tight a m = tight a x := Set.eq_of_subset_of_ncard_le hle hcard
      rw [← heq, htm]
      exact inter_subset_right
    have hn : (tight a x).Nonempty := by
      by_contra h0
      have hp : F = region a := he.subset.antisymm (fun y hy =>
        exposed_of_tight_subset he hx hy (fun i hi => (h0 ⟨i, hi⟩).elim))
      rw [hp, region_full, AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun] at hd
      omega
    obtain ⟨i, hi⟩ := hn
    have hsub : F ⊆ cut i := fun y hy => ⟨he.subset hy, hxt y hy hi⟩
    have hax : a i x = 1 := hi
    have hcut : (affineSpan ℝ (cut i)).direction ≤ (a i).ker :=
      affineSpan_direction_le_ker (hsub hx) (a i) (fun y hy => (show a i y = 1 from hy.2).trans hax.symm)
    have hr : Module.finrank ℝ (LinearMap.range (a i).toLinearMap) = 1 := by
      have htop : LinearMap.range (a i).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.mpr fun t => ⟨t • x, by simp [hax]⟩
      rw [htop, finrank_top, Module.finrank_self]
    have hk := LinearMap.finrank_range_add_finrank_ker (a i).toLinearMap
    rw [hr, Module.finrank_fin_fun] at hk
    have hs := affineSpan_mono ℝ hsub
    have hs' := AffineSubspace.direction_le hs
    have hd' := Submodule.finrank_mono hcut
    change Module.finrank ℝ (affineSpan ℝ (cut i)).direction ≤
      Module.finrank ℝ (LinearMap.ker (a i).toLinearMap) at hd'
    have hdir := Submodule.eq_of_le_of_finrank_le hs' (by omega)
    have hspan := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
      ⟨x, mem_affineSpan ℝ hx⟩ hs
    refine ⟨i, (hsub.antisymm fun y hy => ?_).symm⟩
    apply exposed_of_tight_subset he hx hy.1
    intro j hj
    have hf : (affineSpan ℝ F).direction ≤ (a j).ker :=
      affineSpan_direction_le_ker hx (a j) (fun z hz =>
        (show a j z = 1 from hxt z hz hj).trans (show a j x = 1 from hj).symm)
    have hy' : y ∈ affineSpan ℝ F := hspan ▸ mem_affineSpan ℝ hy
    have hzero := hf ((affineSpan ℝ F).vsub_mem_direction hy' (mem_affineSpan ℝ hx))
    change a j (y - x) = 0 at hzero
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.trans hj
  refine (Set.ncard_le_ncard h (Set.finite_range cut)).trans ?_
  rw [← Set.image_univ]
  simpa using (Set.ncard_image_le (f := cut) (s := Set.univ) Set.finite_univ)

private theorem walk_chain {d k : ℕ} [Finite I] (a : I → Row (Point d))
    {u v : (region a).exposedPoints ℝ} (w : (vertexGraph (region a)).Walk u v)
    (hk : w.length ≤ k) : Chain a k u.val v.val := by
  refine ⟨fun t => (w.getVert t.val).val, by simp, ?_, fun t => (w.getVert t.val).property.1, ?_⟩
  · exact congrArg Subtype.val (w.getVert_of_length_le hk)
  · intro t
    change Step a (w.getVert t.val).val (w.getVert (t.val + 1)).val
    by_cases ht : t.val < w.length
    · exact exposed_segment_step (w.adj_getVert_succ ht).2
    · rw [w.getVert_of_length_le (by omega : w.length ≤ t.val),
          w.getVert_of_length_le (by omega : w.length ≤ t.val + 1)]
      exact Step.refl _ _

private theorem contradict_diameter {d : ℕ} [Fintype I] (S : Spindle (Point d) I)
    (hc : ¬ Chain S.rows d (S.pole false) (S.pole true)) (hn : Fintype.card I ≤ 2 * d)
    (h : type_of% @OMA.S_arxiv_2502_05199.main) : False := by
  let P := region S.rows
  let n := (Facets P).ncard
  let u : P.exposedPoints ℝ := ⟨S.pole false, S.pole_exposed false⟩
  let v : P.exposedPoints ℝ := ⟨S.pole true, S.pole_exposed true⟩
  have hd := h d n P S.finite_hull (region_full _) rfl
  have hle : (vertexGraph P).edist u v ≤ (↑(n - d) : ℕ∞) :=
    SimpleGraph.edist_le_ediam.trans hd
  have hfin : (vertexGraph P).edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfin
  have hlen : w.length ≤ n - d := by
    rw [← hw] at hle
    exact_mod_cast hle
  have hcard := (number_facets_le S.rows).trans hn
  change n ≤ 2 * d at hcard
  have hw' : w.length ≤ d := by omega
  exact hc (walk_chain S.rows w hw')

private theorem extreme_on_support [Finite I] [FiniteDimensional ℝ E] {a : I → Row E}
    (hb : Bornology.IsBounded (region a)) {x : E} (hx : x ∈ region a) :
    ∃ y ∈ (region a).extremePoints ℝ, tight a x ⊆ tight a y := by
  classical
  let J := (Set.toFinite (tight a x)).toFinset
  let F : Set E := {y ∈ region a | tight a x ⊆ tight a y}
  have hxF : x ∈ F := ⟨hx, Subset.rfl⟩
  have hex : IsExposed ℝ (region a) F := by
    intro _
    refine ⟨∑ i ∈ J, a i, ?_⟩
    ext y
    change (y ∈ region a ∧ tight a x ⊆ tight a y) ↔
      y ∈ region a ∧ ∀ z ∈ region a, (∑ i ∈ J, a i) z ≤ (∑ i ∈ J, a i) y
    simp only [ContinuousLinearMap.sum_apply]
    constructor
    · rintro ⟨hy, ht⟩
      refine ⟨hy, fun z hz => Finset.sum_le_sum fun i hi => ?_⟩
      have h : a i y = 1 := ht ((Set.toFinite (tight a x)).mem_toFinset.mp hi)
      exact h ▸ hz i
    · rintro ⟨hy, hm⟩
      refine ⟨hy, fun i hi => ?_⟩
      have hr := hm x hx
      change a i y = 1
      by_contra hn
      have hle : ∀ j ∈ J, a j y ≤ a j x := fun j hj =>
        (show a j x = 1 from (Set.toFinite (tight a x)).mem_toFinset.mp hj) ▸ hy j
      have hiJ : i ∈ J := (Set.toFinite (tight a x)).mem_toFinset.mpr hi
      have hi' : a i x = 1 := hi
      exact (not_lt_of_ge hr) (Finset.sum_lt_sum hle ⟨i, hiJ, hi' ▸ lt_of_le_of_ne (hy i) hn⟩)
  have hc : IsCompact (region a) := (Metric.isCompact_iff_isClosed_bounded).2 ⟨region_closed _, hb⟩
  obtain ⟨y, hy⟩ := (hex.isCompact hc).extremePoints_nonempty ⟨x, hxF⟩
  exact ⟨y, hex.isExtreme.extremePoints_subset_extremePoints hy, hy.1.2⟩

private theorem chain_on_extreme [Finite I] [FiniteDimensional ℝ E] {a : I → Row E}
    (hb : Bornology.IsBounded (region a)) {k : ℕ} {x y : E}
    (hx : x ∈ (region a).extremePoints ℝ) (hy : y ∈ (region a).extremePoints ℝ)
    (hc : Chain a k x y) :
    ∃ p : Fin (k + 1) → E, p 0 = x ∧ p (Fin.last k) = y ∧
      (∀ t, p t ∈ (region a).extremePoints ℝ) ∧ (∀ t : Fin k, Step a (p t.castSucc) (p t.succ)) := by
  classical
  obtain ⟨p, hp₀, hp₁, hm, hs⟩ := hc
  let f : region a → E := fun q => (extreme_on_support hb q.property).choose
  have hf (q : region a) := (extreme_on_support hb q.property).choose_spec
  let q : Fin (k + 1) → E := fun i => f ⟨p i, hm i⟩
  refine ⟨q, ?_, ?_, fun i => (hf _).1, fun i => ?_⟩
  · exact (extreme_support_unique (hp₀.symm ▸ hx) (hf ⟨p 0, hm 0⟩).2).symm.trans hp₀
  · exact (extreme_support_unique (hp₁.symm ▸ hy) (hf ⟨p _, hm _⟩).2).symm.trans hp₁
  · rcases hs i with h | ⟨J, hL, hR, hd⟩
    · exact Or.inl (congrArg f (Subtype.ext h))
    · exact Or.inr ⟨J, hL.trans (hf ⟨p i.castSucc, hm i.castSucc⟩).2,
      hR.trans (hf ⟨p i.succ, hm i.succ⟩).2, hd⟩

private theorem commonKernel_insert [DecidableEq I] (a : I → Row E) (i : I) (J : Finset I) :
    commonKernel a (↑(insert i J) : Set I) = commonKernel a (J : Set I) ⊓ (a i).ker := by
  ext x
  simp [mem_commonKernel, Finset.coe_insert, or_imp, forall_and, and_comm]

private theorem rank_inf_ker [FiniteDimensional ℝ E] (K : Submodule ℝ E) (l : E →ₗ[ℝ] ℝ)
    (h : K ⊓ l.ker ≠ K) :
    Module.finrank ℝ (K ⊓ l.ker : Submodule ℝ E) + 1 = Module.finrank ℝ K := by
  let f := l.comp K.subtype
  have hf : f ≠ 0 := by
    intro he
    apply h
    refine inf_eq_left.mpr fun v hv => ?_
    have hz := LinearMap.congr_fun he ⟨v, hv⟩
    exact hz
  have heq : f.ker = Submodule.comap K.subtype (K ⊓ l.ker) := by
    rw [LinearMap.ker_comp, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  have hdim := (Submodule.comapSubtypeEquivOfLe
    (show K ⊓ l.ker ≤ K from inf_le_left)).finrank_eq
  have hr : f.range = ⊤ :=
    (eq_bot_or_eq_top f.range).resolve_left fun hbot => hf (LinearMap.range_eq_bot.mp hbot)
  have hn := f.finrank_range_add_finrank_ker
  rw [heq, hdim, hr, finrank_top, Module.finrank_self, Nat.add_comm] at hn
  exact hn

private theorem commonKernel_basis [DecidableEq I] [FiniteDimensional ℝ E]
    (a : I → Row E) (J : Finset I) :
    ∃ K ⊆ J, commonKernel a (K : Set I) = commonKernel a (J : Set I) ∧
      K.card + Module.finrank ℝ (commonKernel a (J : Set I)) = Module.finrank ℝ E := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, rfl, ?_⟩
    have he : commonKernel a (↑(∅ : Finset I) : Set I) = ⊤ := by
      ext x
      simp [mem_commonKernel]
    rw [he, finrank_top, Finset.card_empty, zero_add]
  | @insert i J hi ih =>
    obtain ⟨K, hsub, he, hd⟩ := ih
    rw [commonKernel_insert]
    by_cases h : commonKernel a (J : Set I) ⊓ (a i).ker = commonKernel a (J : Set I)
    · rw [h]
      exact ⟨K, hsub.trans (Finset.subset_insert _ _), he, hd⟩
    · refine ⟨insert i K, Finset.insert_subset_insert _ hsub, ?_, ?_⟩
      · rw [commonKernel_insert, he]
      · have hr := rank_inf_ker (commonKernel a (J : Set I)) (a i).toLinearMap h
        rw [Finset.card_insert_of_notMem (fun hm => hi (hsub hm))]
        change K.card + 1 + Module.finrank ℝ
          (commonKernel a (J : Set I) ⊓ (a i).toLinearMap.ker : Submodule ℝ E) = _
        omega

private theorem step_four {a : I → Row (Point 5)} [Finite I] {x y : Point 5}
    (hxy : x ≠ y) (hs : Step a x y) :
    ∃ K : Finset I, K.card = 4 ∧ (K : Set I) ⊆ tight a x ∧ (K : Set I) ⊆ tight a y ∧
      Module.finrank ℝ (commonKernel a (K : Set I)) = 1 := by
  classical
  obtain h | ⟨J, hL, hR, hd⟩ := hs
  · exact (hxy h).elim
  let L := (Set.toFinite J).toFinset
  have hLJ : (L : Set I) = J := (Set.toFinite J).coe_toFinset
  obtain ⟨K, hK, he, hcard⟩ := commonKernel_basis a L
  rw [hLJ] at he hcard
  rw [Module.finrank_fin_fun] at hcard
  have hyx : y - x ∈ commonKernel a J := by
    rw [mem_commonKernel]
    intro i hi
    rw [map_sub, show a i y = 1 from hR hi, show a i x = 1 from hL hi, sub_self]
  have hp : 1 ≤ Module.finrank ℝ (commonKernel a J) := by
    have hle : Submodule.span ℝ {y - x} ≤ commonKernel a J :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyx)
    have hh := Submodule.finrank_mono hle
    rwa [finrank_span_singleton (sub_ne_zero.mpr hxy.symm)] at hh
  have hsub : (K : Set I) ⊆ J := hLJ ▸ (show (K : Set I) ⊆ (L : Set I) from hK)
  exact ⟨K, by omega, hsub.trans hL, hsub.trans hR, by rw [he]; omega⟩

private def baseData : Fin 24 → Fin 5 → ℤ :=
  ![![-2, 1302, -72, -277, 1], ![28, -1854, -31, -1509, 1],
    ![-31, -2024, 62, -648, 1], ![83, -544, -48, 1771, 1],
    ![-24, 1084, 82, 168, 1], ![47, 108, 46, -2533, 1],
    ![-28, 1317, 2, -1173, 1], ![13, -1755, 51, 348, 1],
    ![-37, -2020, -66, -423, 1], ![1, -1320, 18, -2118, 1],
    ![-86, -1040, 19, 1657, 1], ![-61, 1190, -29, -1518, 1],
    ![1751, 35, -574, -29, -1], ![-821, -17, 2210, 216, -1],
    ![-1696, 33, -938, -46, -1], ![1531, -24, -932, -32, -1],
    ![-1743, -41, 440, -8, -1], ![1344, 34, 1333, 125, -1],
    ![1696, -45, 587, -25, -1], ![670, 5, 1961, -77, -1],
    ![692, 20, -1894, -134, -1], ![-156, -2, -1900, 540, -1],
    ![-1573, -29, -1286, -171, -1], ![-1693, 52, 995, -11, -1]]

private noncomputable def baseRow (i : Fin 24) : Row (Point 5) :=
  ∑ j : Fin 5, (baseData i j : ℝ) • ContinuousLinearMap.proj j

private theorem baseRow_apply (i : Fin 24) (x : Point 5) :
    baseRow i x = ∑ j : Fin 5, (baseData i j : ℝ) * x j := by
  simp [baseRow]

private def baseColor (i : Fin 24) : Bool := decide (i.val < 12)

private noncomputable def basePole (b : Bool) : Point 5 :=
  ![0, 0, 0, 0, if b then 1 else -1]

private def baseCert (b : Bool) : Finset (Fin 24) :=
  if b then {0, 1, 2, 3, 4} else {12, 13, 14, 15, 16}

private theorem base_sep (b : Bool) (x : Point 5)
    (h : ∀ i ∈ baseCert b, baseRow i x = 0) : x = 0 := by
  cases b
  · have h0 := h 12 (by decide)
    have h1 := h 13 (by decide)
    have h2 := h 14 (by decide)
    have h3 := h 15 (by decide)
    have h4 := h 16 (by decide)
    simp only [baseRow_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0 h1 h2 h3 h4
    change ((1751 : ℤ) : ℝ) * x 0 + (((35 : ℤ) : ℝ) * x 1 + (((-574 : ℤ) : ℝ) * x 2 + (((-29 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) = 0 at h0
    change ((-821 : ℤ) : ℝ) * x 0 + (((-17 : ℤ) : ℝ) * x 1 + (((2210 : ℤ) : ℝ) * x 2 + (((216 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) = 0 at h1
    change ((-1696 : ℤ) : ℝ) * x 0 + (((33 : ℤ) : ℝ) * x 1 + (((-938 : ℤ) : ℝ) * x 2 + (((-46 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) = 0 at h2
    change ((1531 : ℤ) : ℝ) * x 0 + (((-24 : ℤ) : ℝ) * x 1 + (((-932 : ℤ) : ℝ) * x 2 + (((-32 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) = 0 at h3
    change ((-1743 : ℤ) : ℝ) * x 0 + (((-41 : ℤ) : ℝ) * x 1 + (((440 : ℤ) : ℝ) * x 2 + (((-8 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) = 0 at h4
    norm_num at h0 h1 h2 h3 h4
    have hz (j : Fin 5) : x j = 0 := by
      fin_cases j
      · change x 0 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 1 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 2 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 3 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 4 = 0; linarith only [h0, h1, h2, h3, h4]
    exact funext hz
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    simp only [baseRow_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0 h1 h2 h3 h4
    change ((-2 : ℤ) : ℝ) * x 0 + (((1302 : ℤ) : ℝ) * x 1 + (((-72 : ℤ) : ℝ) * x 2 + (((-277 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) = 0 at h0
    change ((28 : ℤ) : ℝ) * x 0 + (((-1854 : ℤ) : ℝ) * x 1 + (((-31 : ℤ) : ℝ) * x 2 + (((-1509 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) = 0 at h1
    change ((-31 : ℤ) : ℝ) * x 0 + (((-2024 : ℤ) : ℝ) * x 1 + (((62 : ℤ) : ℝ) * x 2 + (((-648 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) = 0 at h2
    change ((83 : ℤ) : ℝ) * x 0 + (((-544 : ℤ) : ℝ) * x 1 + (((-48 : ℤ) : ℝ) * x 2 + (((1771 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) = 0 at h3
    change ((-24 : ℤ) : ℝ) * x 0 + (((1084 : ℤ) : ℝ) * x 1 + (((82 : ℤ) : ℝ) * x 2 + (((168 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) = 0 at h4
    norm_num at h0 h1 h2 h3 h4
    have hz (j : Fin 5) : x j = 0 := by
      fin_cases j
      · change x 0 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 1 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 2 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 3 = 0; linarith only [h0, h1, h2, h3, h4]
      · change x 4 = 0; linarith only [h0, h1, h2, h3, h4]
    exact funext hz

private theorem base_bounded : Bornology.IsBounded (region baseRow) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : Point 5)).mpr ⟨10000, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  have h0 := hx 3
  have h1 := hx 4
  have h2 := hx 9
  have h3 := hx 16
  have h4 := hx 18
  have h5 := hx 21
  simp only [baseRow_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h0 h1 h2 h3 h4 h5
  change ((83 : ℤ) : ℝ) * x 0 + (((-544 : ℤ) : ℝ) * x 1 + (((-48 : ℤ) : ℝ) * x 2 + (((1771 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) ≤ 1 at h0
  change ((-24 : ℤ) : ℝ) * x 0 + (((1084 : ℤ) : ℝ) * x 1 + (((82 : ℤ) : ℝ) * x 2 + (((168 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) ≤ 1 at h1
  change ((1 : ℤ) : ℝ) * x 0 + (((-1320 : ℤ) : ℝ) * x 1 + (((18 : ℤ) : ℝ) * x 2 + (((-2118 : ℤ) : ℝ) * x 3 + ((1 : ℤ) : ℝ) * x 4))) ≤ 1 at h2
  change ((-1743 : ℤ) : ℝ) * x 0 + (((-41 : ℤ) : ℝ) * x 1 + (((440 : ℤ) : ℝ) * x 2 + (((-8 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) ≤ 1 at h3
  change ((1696 : ℤ) : ℝ) * x 0 + (((-45 : ℤ) : ℝ) * x 1 + (((587 : ℤ) : ℝ) * x 2 + (((-25 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) ≤ 1 at h4
  change ((-156 : ℤ) : ℝ) * x 0 + (((-2 : ℤ) : ℝ) * x 1 + (((-1900 : ℤ) : ℝ) * x 2 + (((540 : ℤ) : ℝ) * x 3 + ((-1 : ℤ) : ℝ) * x 4))) ≤ 1 at h5
  norm_num at h0 h1 h2 h3 h4 h5
  intro j
  rw [Real.norm_eq_abs, abs_le]
  fin_cases j
  · change -10000 ≤ x 0 ∧ x 0 ≤ 10000
    constructor <;> linarith only [h0, h1, h2, h3, h4, h5]
  · change -10000 ≤ x 1 ∧ x 1 ≤ 10000
    constructor <;> linarith only [h0, h1, h2, h3, h4, h5]
  · change -10000 ≤ x 2 ∧ x 2 ≤ 10000
    constructor <;> linarith only [h0, h1, h2, h3, h4, h5]
  · change -10000 ≤ x 3 ∧ x 3 ≤ 10000
    constructor <;> linarith only [h0, h1, h2, h3, h4, h5]
  · change -10000 ≤ x 4 ∧ x 4 ≤ 10000
    constructor <;> linarith only [h0, h1, h2, h3, h4, h5]

private noncomputable def baseSpindle : Spindle (Point 5) (Fin 24) where
  rows := baseRow
  color := baseColor
  pole := basePole
  value i b := by
    have h : ∀ i, baseData i 4 = if baseColor i then 1 else -1 := by decide
    have hv : baseRow i (basePole b) = (baseData i 4 : ℝ) * (if b then 1 else -1) := by
      simp [baseRow_apply, Fin.sum_univ_succ, basePole]
    rw [hv, h]
    cases baseColor i <;> cases b <;> norm_num
  cert := baseCert
  cert_card b := by rw [Module.finrank_fin_fun]; cases b <;> decide
  cert_color b i hi := by cases b <;> fin_cases i <;> revert hi <;> decide
  cert_sep := base_sep
  bounded := base_bounded



private theorem diff_mem_kernel {a : I → Row E} {J : Set I} {x y : E}
    (hx : J ⊆ tight a x) (hy : J ⊆ tight a y) : y - x ∈ commonKernel a J :=
  mem_commonKernel.mpr fun i hi => by
    rw [map_sub, show a i y = 1 from hy hi, show a i x = 1 from hx hi, sub_self]

private theorem line_param [FiniteDimensional ℝ E] {a : I → Row E} {J : Set I}
    {x y v : E} (hx : J ⊆ tight a x) (hy : J ⊆ tight a y)
    (hd : Module.finrank ℝ (commonKernel a J) ≤ 1)
    (hv : v ∈ commonKernel a J) (hne : v ≠ 0) :
    ∃ t : ℝ, y = x + t • v := by
  have he : Submodule.span ℝ {v} = commonKernel a J := by
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    rwa [finrank_span_singleton hne]
  have hh := diff_mem_kernel hx hy
  rw [← he, Submodule.mem_span_singleton] at hh
  obtain ⟨t, ht⟩ := hh
  exact ⟨t, by rw [ht]; abel⟩

private theorem blocked_direction [FiniteDimensional ℝ E] {a : I → Row E} {J : Set I}
    {x y v : E} {i j : I}
    (hx : J ⊆ tight a x) (hy : J ⊆ tight a y) (hym : y ∈ region a)
    (hd : Module.finrank ℝ (commonKernel a J) ≤ 1)
    (hv : v ∈ commonKernel a J) (hi : i ∈ tight a x) (hj : j ∈ tight a x)
    (hil : a i v < 0) (hju : 0 < a j v) : y = x := by
  have hne : v ≠ 0 := by
    rintro rfl
    simpa using hil
  obtain ⟨t, ht⟩ := line_param hx hy hd hv hne
  have hi' := hym i
  have hj' := hym j
  rw [ht, map_add, map_smul, smul_eq_mul, show a i x = 1 from hi] at hi'
  rw [ht, map_add, map_smul, smul_eq_mul, show a j x = 1 from hj] at hj'
  have ht₀ : 0 ≤ t := by
    by_contra! hn
    linarith [mul_pos_of_neg_of_neg hn hil]
  have ht₁ : t ≤ 0 := by
    by_contra! hn
    linarith [mul_pos hn hju]
  rw [ht, le_antisymm ht₁ ht₀, zero_smul, add_zero]

private theorem bounded_edge_endpoint [FiniteDimensional ℝ E] {a : I → Row E} {J : Set I}
    {x y z : E} {i j : I}
    (hxm : x ∈ region a) (hzm : z ∈ region a) (hym : y ∈ (region a).extremePoints ℝ)
    (hx : J ⊆ tight a x) (hy : J ⊆ tight a y) (hz : J ⊆ tight a z)
    (hd : Module.finrank ℝ (commonKernel a J) ≤ 1)
    (hi : i ∈ tight a x) (hj : j ∈ tight a z)
    (hil : a i z < 1) (hju : a j x < 1) : y = x ∨ y = z := by
  have hne : z - x ≠ 0 := by
    intro he
    have h := sub_eq_zero.mp he
    rw [h, show a i x = 1 from hi] at hil
    exact (lt_irrefl _ hil)
  obtain ⟨t, ht⟩ := line_param hx hy hd (diff_mem_kernel hx hz) hne
  have hi' := hym.1 i
  have hj' := hym.1 j
  rw [ht, map_add, map_smul, smul_eq_mul, map_sub, show a i x = 1 from hi] at hi'
  rw [ht, map_add, map_smul, smul_eq_mul, map_sub, show a j z = 1 from hj] at hj'
  have ht₀ : 0 ≤ t := by
    by_contra! hn
    linarith [mul_pos_of_neg_of_neg hn (sub_neg.mpr hil)]
  have ht₁ : t ≤ 1 := by
    by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr hju)]
  rcases ht₀.eq_or_lt with h | h
  · exact Or.inl (by rw [ht, ← h, zero_smul, add_zero])
  rcases ht₁.eq_or_lt with h' | h'
  · exact Or.inr (by rw [ht, h', one_smul]; abel)
  have hseg : y ∈ openSegment ℝ x z := by
    rw [openSegment_eq_image']
    exact ⟨t, ⟨h, h'⟩, ht.symm⟩
  exact Or.inl (hym.2 hxm hzm hseg).symm

/-
The rational points give the vertices of the polar of the base prismatoid.
Each four-element subset of a tight support has a local certificate.
An edge certificate supplies the other endpoint and a constraining row at
each endpoint. A blocked certificate supplies a direction in the common
kernel and two tight rows with opposite signs on that direction.
-/
private inductive LocalCertificate
  | edge (next : Fin 307) (lower upper : Fin 24)
  | blocked (direction : Fin 5 → ℤ) (lower upper : Fin 24)

private def baseVertices0 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (1, ![0, 0, 0, 0, -1]),
  (1, ![0, 0, 0, 0, 1]),
  (524744814029, ![447812272, 3902888, -355006240, -10907794, 491976970179]),
  (461654295490, ![162365782, -2283515, -413362320, -3953010, 434095092774]),
  (10161001592135, ![8400723620, 64871246, -7301955840, -204620238, 9510920050677]),
  (106827399752, ![30515990, 941095, -96313256, -4872938, 97378767784]),
  (6623828269859, ![5469587764, 51556626, -4751248912, -157001854, 6182061283113]),
  (461871951415, ![-10488326, -44669, -469722672, -15772974, 423719987619]),
  (2887449290023, ![-57214784, -388778, -2937209064, -98145318, 2649175743717]),
  (1092712085007, ![-21915534, -21266, -1111482436, -37468450, 1002290446229]),
  (968146301873, ![1037618148, 55433054, 214008972, 4392412, 914673045969]),
  (512894960355, ![-416148964, 88781698, -222454356, 99903604, 408125476307]),
  (181101089273, ![115436984, 96667184, -87568725, 83367738, 72259204899]),
  (291634380637, ![305761812, 52940806, 18012828, 34817708, 234258403581]),
  (295991428538, ![172849898, 166997927, -158507877, 145210020, 107716435776]),
  (77831817298, ![30604570, 44678599, -46661127, 39548424, 27316802844])
]

private def baseVertices1 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (890679999239, ![-436886880, 371205572, -575671251, 359471182, 464621758077]),
  (152579527117, ![140256476, 2324994, -86551580, -2711242, 142850170087]),
  (566986598513, ![637597668, 29620574, 32246412, -141668, 531978306129]),
  (576743624550, ![-236941310, 728071, -563189314, 17090124, 539506127228]),
  (3612502883, ![52448, -8632, -3669282, 33042, 3368810973]),
  (3053111615379, ![-1339331732, 30368170, -2953452832, 117571146, 2830812198113]),
  (431705690081, ![446830828, 34852636, 120252386, -2451044, 395200452269]),
  (66241318959, ![-67833622, 11580368, 366850, 2192552, 51661762683]),
  (880409613097, ![97235990, 495479448, 564701666, 52111584, 290583272501]),
  (774042445373, ![-443213326, 373010572, 330604656, 46410100, 324155386909]),
  (244156662807, ![-241084182, 51828676, 13082836, 8943916, 179612987215]),
  (174042119697, ![157003644, 37181756, 69776834, 1829372, 131476148765]),
  (107673969002, ![54896147, 47535494, 62516674, 4366034, 51603140054]),
  (924096343005, ![-956954152, 57059978, -156818020, 34912492, 846270206189]),
  (11866170135, ![-10154984, 1837918, -4636076, 2002724, 9673848007]),
  (814679828307, ![-851246492, 127221046, -22979344, 28192324, 653490294411])
]

private def baseVertices2 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (17488781180, ![7996170, 14429764, -7375877, 10016830, 960819558]),
  (360743210575, ![205580158, 321777412, 31370658, 156941928, -12068218101]),
  (1302399744653, ![249865607, 1820540351, -19276512, 910884096, -816517075407]),
  (68939630762, ![30519585, 58678121, -28338543, 40061566, 1658435076]),
  (742432489367, ![92300294, 827263804, 242133890, 326034824, -226735096525]),
  (2542809315501, ![53301063, 3803015199, 165076192, 1808557760, -1895753886127]),
  (1386465622838, ![-167150721, 2003841377, 55489081, 954190530, -954564160816]),
  (168086160587, ![-138591600, 82885022, -1218386, 34174272, 69271228295]),
  (218126005607, ![-98061162, 152216234, -99146433, 104032234, 41422732257]),
  (1002359711707, ![-234207465, 1343600278, -24706279, 655184412, -567769035143]),
  (138181198325, ![115065244, 15017836, -77978854, -9527750, 110604442103]),
  (461270289797, ![391770346, 50204082, -248766193, -31073288, 370169649053]),
  (1184756433751, ![1286611688, 115732056, 69027556, -29696299, 1033390629424]),
  (1524187347571, ![1184090816, 145997574, -1014922358, -104637186, 1234407777557]),
  (329662328391, ![-336441248, 62025700, -8422966, 10105534, 250424763861]),
  (101988437569, ![-78424338, 28261484, -32769284, 42442, 62687504711])
]

private def baseVertices3 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (315599720613, ![235405768, 49154324, -200664662, -22580826, 231368857835]),
  (131795227191, ![-6479772, 47269052, -102990038, -7526510, 60737835937]),
  (445718315677, ![-136267274, 171744892, -330640852, -20478014, 192355380523]),
  (120057784207, ![131750, 178919552, -2361322, 2796462, -112290604207]),
  (8006221519963, ![4899414, 11955032148, -120957368, 190008094, -7515297226363]),
  (6003743285, ![3091410, 3673630, -2503211, -234944, 981549165]),
  (334363287425, ![139132378, 333351240, 29547326, 3983626, -96150890425]),
  (16363841935, ![125748, 24410100, 6886, 405571, -15305017810]),
  (2617863232823, ![-5874644, 3738895444, 201709902, 79422662, -2213667194235]),
  (370754548681, ![-302982864, 171785100, -1427426, 11549890, 149580927611]),
  (20597605669, ![-449698, 29199968, -1554754, 373482, -17430139837]),
  (42184701651, ![-5547262, 48164296, -10575386, 93878, -21271729851]),
  (145203040339, ![-168932, 207821476, 10823750, 4377982, -123388848263]),
  (1882474142067, ![-1291795620, 10593266, -1269706140, 16464248, 1779239873111]),
  (6655037146371, ![-2906010160, 10485878, -6484232840, 191581314, 6221775772393]),
  (11588026754193, ![-4840240500, 37813354, -11362097250, -166987178, 10664786835979])
]

private def baseVertices4 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (295150710399, ![-277571614, 12911684, -103441660, 8446918, 272676551369]),
  (207748515959, ![249790, 310622032, -4558478, 10412694, -194124764303]),
  (5312154139559, ![2652902, 7977866124, -84413104, 330946142, -4989427910239]),
  (5913734250473, ![30328816, 8925115050, -36966310, 595868158, -5544310981549]),
  (1376131854193, ![-2107084, 1969285196, 104283330, 48518986, -1166933526285]),
  (4469280869123, ![-41835036, 6774411832, 135697206, 1493579130, -3927595388371]),
  (314604360335, ![254892299, -12907409, 190598109, -5669266, 280890658662]),
  (4283096597, ![3346313, -188915, 2684799, -97990, 3774513282]),
  (123521530715, ![112237182, -27516426, -1808382, 2453404, 73009562609]),
  (985166747745, ![914436122, -213158222, 28571382, 17488612, 591643221091]),
  (67656971488, ![60737361, -7128822, 29500710, -432011, 53002106803]),
  (7934813825, ![-7380342, -1010280, -777606, -621220, 5306877515]),
  (18217580271, ![7575821, -10592204, -2899339, -1259074, -3622311108]),
  (75466055201, ![-50626516, -24587354, -10948240, -7141264, 20183080517]),
  (56708895550, ![12173784, -39549555, -11822058, -5697700, -25921158470]),
  (784490773061, ![-36266158, -584772086, -188172082, -97620156, -451803371905])
]

private def baseVertices5 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (178334686675, ![18471818, -33125726, 130471398, -19367452, 91221508037]),
  (721055043713, ![-426491270, -158163802, 314755278, -94451884, 306990631027]),
  (529853351895, ![-496013660, -76916902, -19750992, -47042784, 329537956259]),
  (219723034147, ![-188698578, -37783950, 23207466, -22897540, 121122194617]),
  (2798984601, ![1833089, -227090, 1916277, -126210, 2195586946]),
  (324345022841, ![83941081, -236893534, -12210089, -39702484, -177495500578]),
  (224079834763, ![-3426782, -198867886, 9611830, -40538468, -205399857467]),
  (526823905637, ![-106279518, -373330818, 71653222, -88734588, -294034847841]),
  (484700076925, ![-243375860, -245161954, -19730384, -62952128, -58622064767]),
  (4446000183761, ![48137957, -4021726694, -57213225, -784590672, -4197349903734]),
  (2571502130209, ![33529828, -2302425361, -87596975, -442842663, -2369098408961]),
  (389164988695, ![-1152515, -351297406, 9257257, -70440746, -368116242356]),
  (2799994962709, ![-6703721, -2538579118, 29368333, -504860888, -2667267679544]),
  (190049010791, ![52026995, -120509342, 42296723, -24797434, -70940194630]),
  (846992277103, ![863671520, -21719966, 282565500, -4343038, 784746543737]),
  (3016769485763, ![2770623104, 9246646, -1703647180, -58981518, 2814519147293])
]

private def baseVertices6 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (2031887426194, ![2262053464, -37673158, 104641220, -22342135, 1868233490375]),
  (131099591657, ![121075961, -14726020, -42320985, 3631845, 104575927239]),
  (1125222956728, ![1211425609, -79576910, 51865035, 11737515, 963087174756]),
  (268123251731, ![232899398, -25507890, -138965330, 5562030, 218395618567]),
  (405440658808, ![316932016, -30340023, -278365570, 5360352, 339775598216]),
  (2851626494815, ![2752709507, -94344472, 1315050387, -30804193, 2593919012291]),
  (178066245043, ![-10794356, -240839, -176490294, -13932980, 151425905571]),
  (289035842475, ![232357793, -14771692, -140065959, -34523770, 198704693644]),
  (754763632457, ![752334202, -45364734, 32757270, -70497020, 544227530155]),
  (870498490830, ![628883992, -40790135, -538994634, -107015660, 599069364170]),
  (539161127249, ![491951689, -28553258, 240677085, -27482690, 438438350050]),
  (596618412431, ![-33123002, -990558, -591219678, -46969460, 506504636797]),
  (1246928952352, ![-68383079, -1473826, -1236812131, -97095175, 1061253410024]),
  (130969769397, ![-64158600, -1825578, -111189540, -7702568, 114311537733]),
  (385320375209, ![-331949204, -41144618, -99449712, -29362288, 270942197485]),
  (4981197435165, ![-1953370311, -54766182, -4835987157, -281141627, 4360196985435])
]

private def baseVertices7 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (371181358677, ![-27163700, -246765702, -123718084, -43332302, -154785373553]),
  (5382910224351, ![-2060020542, -57933852, -5193662028, -377349034, 4602758222745]),
  (323993784431, ![60276209, -167537818, -8171313, -150234888, -215266820688]),
  (2220495753951, ![-154848634, -1272663478, 242423514, -1089560972, -1771318950323]),
  (112901120783, ![-61280828, -38998358, -3308976, -31744960, -5691694661]),
  (1137689350024, ![50830696, -674929598, -12110151, -595038147, -1013341362660]),
  (1132457988469, ![-34048154, -680615698, 47769198, -591443008, -1019456821245]),
  (666785857207, ![-44151162, -384996294, 66705294, -330258424, -542053137035]),
  (232499017011, ![86796175, -86705222, 65143503, -74633914, -41285885110]),
  (3208377647270, ![44196981, -1948333364, 39293271, -1707188776, -2979999696637]),
  (12565850230877, ![269512482, -7600033046, -14823378, -6677209900, -11608526649721]),
  (1188220289545, ![-212043510, -256984042, -827836902, -282542384, 265689692539]),
  (540523371169, ![-36271014, -320756394, 55632590, -255935964, -437626154301]),
  (819127127457, ![15744764, -602125218, -8615240, -307995154, -762685639933]),
  (672942641894, ![-2054287, -565439972, 12411899, -175199056, -639316152793]),
  (608704800963, ![182208976, -3594921, 540244081, -1111924, 572861499341])
]

private def baseVertices8 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (2119503825783, ![-1380580456, 9597506, 1345694324, -57694696, 1975311972695]),
  (24143011573711, ![3730906104, -110776430, 22521410652, -162072808, 22533107528607]),
  (1059334517137, ![-121800352, -10078482, 881174954, 17834590, 992083825829]),
  (9276307366229, ![1456738144, -72320538, 8656729090, 50784906, 8671280895289]),
  (1127414774244, ![-973180748, 2421595, 541642450, -14150614, 1059396049564]),
  (3225324634286, ![-2589672220, 1051972, 1863788501, -27472541, 3013816893164]),
  (15948308425809, ![-12778165960, 54452366, 9234479624, -324118118, 14879830592681]),
  (4777525864929, ![3294091762, -152254044, 3507225748, -65666884, 4311480387287]),
  (198071243451, ![-141799800, 310970, 120220100, -6536296, 182615686923]),
  (375266871559, ![53383106, -12658790, 336142638, -14961772, 320764285073]),
  (423519074823, ![288298267, -18691110, 304757791, -11797510, 368085744938]),
  (128274295279, ![-92359430, -38653874, 29211578, 14842404, 54982471929]),
  (177411666177, ![151565386, -50661086, 3665030, 7027380, 83898665459]),
  (536246272777, ![53809358, -384034042, 166857778, 103185724, -182851371217]),
  (178129285531, ![-85129288, -88428550, 50805526, 28204648, 11637561695]),
  (183900255233, ![74923518, -113405544, 41776272, 27780116, -27898550461])
]

private def baseVertices9 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (267886563477, ![64373498, -186155788, 76019620, 48272780, -80329627997]),
  (1357600094167, ![-872097574, -350226726, 579944222, 139520752, 676159081481]),
  (248170069867, ![-271685520, -4793790, -1753980, -8157544, 224867846035]),
  (101947269263, ![-107569484, -5687750, -3837832, -4950704, 84130498651]),
  (1905204327837, ![-2091800180, -28657770, 31973700, -37082384, 1756343441545]),
  (191690275875, ![-181687230, -26880758, 20913266, 7530212, 135234272437]),
  (81427137559, ![21908999, -62045816, -3236911, -154166, -43373626142]),
  (740359037779, ![-1098596, -719658886, 8129644, 17389504, -705500243297]),
  (131314416523, ![-37234482, -94212382, 19204138, 11606988, -54195041919]),
  (62736300007, ![2165573, -58760770, 3880669, 3310054, -54224052196]),
  (57238262575, ![-25866764, -33348166, -2629160, -1592624, -11929307525]),
  (1079165730113, ![2924985, -1048824832, -14864921, 10267286, -1035990228890]),
  (139498844387, ![1954282, -130988323, -7495853, -1883512, -126316711513]),
  (298490889393, ![1518484, -286426322, -9223939, -114880, -280691471353]),
  (483358061593, ![-350952, -470739986, -3887944, 6147544, -465205888543]),
  (51185825941, ![6782479, -43452382, 6828991, 4838290, -33839723900])
]

private def baseVertices10 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (91729225845, ![-382510, -82815478, -8297534, -3258300, -77498090729]),
  (3134061013983, ![-2486026893, -1589578, 1804464038, -108890028, 2871339365928]),
  (357645567641, ![-381888021, -5860816, 35320586, -12177236, 323864022146]),
  (8550861031649, ![-9219109242, -105175790, 847313500, -159272690, 7896450706067]),
  (11903708842, ![-33129, -11016000, 327905, -1274388, -11239835691]),
  (1005086401750, ![7963670, -948193755, -48049394, -21358111, -924671878100]),
  (1307638658907, ![988165606, 3607626, 921012928, 12396242, 1249838338115]),
  (4474453391223, ![4425412574, 157399444, 2065041932, 31929258, 4235344741935]),
  (812300096133, ![261998459, -1930302, 711683291, 38267287, 755893572439]),
  (3732283301871, ![2610351649, 7128960, 2821776103, 61839809, 3545429220449]),
  (3452908693329, ![586008892, 138566074, 3105332108, 353447156, 3002750927457]),
  (1167216006391, ![-816356882, 265614596, 532334382, 367419974, 754319244203]),
  (2805965543405, ![-2702242348, 705424266, -78838492, 890406508, 1833308285709]),
  (443707040275, ![-368711162, 80493394, -177689098, 91949942, 346726049071]),
  (1174434598531, ![-1104733530, 296336284, 51917350, 378909054, 758778518183]),
  (888029176505, ![437900144, 665989448, -384020721, 616003002, 104607413115])
]

private def baseVertices11 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (815931397609, ![522951925, 606755428, 64562103, 586547133, 66925349067]),
  (6042876606175, ![1983060811, 6840684652, -122722119, 6805048803, -2458017082275]),
  (3407645914403, ![745108402, 2384369520, 1717505024, 2511105822, 278170766307]),
  (372387804256, ![26168601, 458628379, 42762107, 467502205, -206184175370]),
  (6124740616897, ![-1737722475, 6881153785, 305965312, 7129276455, -2598943025467]),
  (594771941921, ![-461263920, 310377186, -8587298, 345310636, 189944709805]),
  (195759345536, ![-99759111, 111518546, -95421810, 112178155, 61457681388]),
  (4516618292360, ![-1818154223, 4658441522, -130636858, 4841860579, -1379488373756]),
  (1022860566446, ![512893238, 726910043, -484547151, 664715436, 175260190680]),
  (4731667821167, ![4630246926, -84089624, 2194398388, -3541328, 4413215385365]),
  (75309699786, ![32002175, -20344840, -48898157, 12337689, 37388767546]),
  (132089085592, ![106540201, -23615270, -61668270, 10565790, 88727450979]),
  (776656880977, ![507623608, -185858540, -461935734, 101060718, 432265628943]),
  (622459121783, ![416238156, -203531458, -223395568, 137191682, 223500785597]),
  (831462504171, ![652309862, -265365766, 11946154, 194574084, 288944521549]),
  (1862031420415, ![1078427124, -590844122, -1007819384, 379654402, 730359490381])
]

private def baseVertices12 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (574875700210, ![425379879, -145669012, 192726611, 116450117, 263342947846]),
  (623402539986, ![360582583, -86929044, 410251171, 84782261, 415727457638]),
  (192087558390, ![20367385, -34001576, -161065243, 23081775, 123291252902]),
  (623068284197, ![195714684, -176881382, -94672232, 423810038, -244511350817]),
  (129570125851, ![33406839, -35189914, -1196671, 102879514, -74603014504]),
  (2575188986900, ![648024885, -698151602, -28432991, 2060192795, -1508357773556]),
  (1429855021567, ![-363553866, -151818422, 36890722, 1221177360, -783493579027]),
  (145698701351, ![-41472054, -12701374, 6516302, 120572376, -70989561023]),
  (620686993105, ![116098575, -93798058, 241911461, 378168820, -98100562264]),
  (4624464095995, ![347643675, -1008080107, 375080519, 4091108305, -3180134850481]),
  (2590282309687, ![-858906236, -199773244, -97523952, 2085162966, -1144609879943]),
  (370170424892, ![-158108761, -10546360, -127716221, 205213933, 7991978264]),
  (119595034007, ![46072884, -35112626, -47767640, 56395730, -5499968459]),
  (171662116843, ![-45625950, 2161390, 4567078, 151480020, -91427028823]),
  (574153716487, ![-202937136, 192396656, -11110502, 526567866, -237423715143]),
  (117016487382, ![-51562267, 4260347, 81783277, -3984901, 105124011480])
]

private def baseVertices13 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (3240961249834, ![453572289, 274887067, 2888409262, -125904805, 2738171851898]),
  (3007190920181, ![2892290940, 274561196, 1343914826, -41095892, 2675684660401]),
  (1222356691243, ![819838528, 120569176, 874626626, -33674024, 1045273681831]),
  (7042352926776, ![4943067947, 9808524, 5323425113, 55439245, 6704519465062]),
  (798323512791, ![-603217676, 78673702, 439401884, -10744450, 664338108711]),
  (272843979685, ![-275773812, 46207026, 17144004, 7828346, 213416021557]),
  (12186985643649, ![1982543252, -68344006, 11319359898, 463985686, 11302514477317]),
  (8538120067747, ![-9456177844, 465101342, -304631280, 256816960, 7788836460443]),
  (3479458020429, ![-3750741510, 150061356, 313143710, 71129886, 3189146109217]),
  (300316771, ![136070, 249145, -126172, 178207, 13916599]),
  (216412146185, ![181487378, 25425742, -115581958, -16333658, 169079873637]),
  (656850564265, ![557943034, 170593526, 38598526, -119634934, 307392320841]),
  (1008559633563, ![93943508, 205712292, 760830582, -153076362, 559186729433]),
  (507512264497, ![360762040, 145671920, 175694350, -103918858, 203515473843]),
  (595993452013, ![321020908, 166515292, 313568282, -120178982, 244084315423]),
  (2972906433240, ![-2337618997, 4727512, 1701884522, -128016434, 2679711639469])
]

private def baseVertices14 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (5136615870383, ![-5242169956, 4931826, -162673844, -575065152, 3933308187915]),
  (1530464432477, ![-1356005620, 742590, -416251580, -175833456, 1167877925529]),
  (1051430193278, ![-1053479127, 1171822, 94136602, -106387598, 827007086045]),
  (6009972640681, ![-2135773418, -5975382, -5670188632, -639864348, 4751051616171]),
  (19851257305, ![1973310, -4200974, -400781, -14263712, -15899329643]),
  (1693304244467, ![145219070, -364010762, -13939918, -1237391828, -1407880153623]),
  (8771335846723, ![-848218850, -1689525134, 1596417994, -5799904228, -5770921790103]),
  (513354754751, ![-273557116, -56203446, -6167792, -224132160, -35161131477]),
  (187853869730, ![-33387945, -35392046, 8263206, -124926066, -123572388541]),
  (460260088443, ![189473921, -66506082, 136387345, -198641058, -50894146772]),
  (3712291855864, ![154746312, -821684573, 39198899, -2807589568, -3319666812014]),
  (32643795219713, ![655743834, -7259691406, 343436138, -24884479276, -29651162137093]),
  (21120103813051, ![-1025430470, -4562575298, 1211560258, -15731575036, -18242754160731]),
  (2833212844797, ![-580140430, -157143382, -2219811998, -754799868, 1067654216527]),
  (54718702809, ![24543680, 20486810, -18286578, -20578822, 67600831]),
  (894326090025, ![120730863, 569993142, 47032589, -591296751, -672825689249])
]

private def baseVertices15 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (2078868841277, ![92528415, 1404482510, 27954317, -1485281215, -1840667321485]),
  (7238636451363, ![-665158428, 4142653788, 1529814014, -4373844786, -4326827999207]),
  (652787523725, ![-398606256, 187635016, 3159738, -242200574, 37618034139]),
  (883684224841, ![-266684710, 435911970, 5050110, -492689598, -399075143343]),
  (311466151041, ![96764527, 162668928, 60332627, -158652477, -115292051035]),
  (13012100225716, ![9106137, 8877863338, 174324397, -9450039743, -11892106594508]),
  (16487161435813, ![-283453694, 11166644794, 423457766, -11902623974, -14874339461699]),
  (1095605003758, ![-227245895, 188014550, -848898871, -287331739, 397218042602]),
  (69273957527, ![3975345, 6365498, 802995, -51098345, -61069403127]),
  (104590472047, ![-43128624, 16316882, 865118, -52940228, -29282098833]),
  (19679288914, ![9698770, 10038971, -7581572, -3941971, 2120760828]),
  (288479386055, ![60225554, 265394140, 21503438, -105388712, -183022346865]),
  (667589550077, ![84972870, 667168444, 39259442, -257250840, -510525804515]),
  (424014388322, ![5048550, 468548269, 4415252, -173359725, -396282110480]),
  (1445270449917, ![-83598524, 1382738236, 236092250, -522225694, -991179489129]),
  (79634117205, ![-61483056, 33547688, -117398, -6457902, 26155402291])
]

private def baseVertices16 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (445111160623, ![-14964094, 468569112, -28238472, -168519042, -370029713835]),
  (90559033807, ![-932071, 99713808, -316173, -36588678, -83708036265]),
  (5699973063613, ![36181104, 6312291384, 59255370, -2332440286, -5348372584421]),
  (188232335449, ![-28890290, 122189203, -99801706, -33248685, -12300877115]),
  (241680349971, ![192070, 346008984, -3199532, -11144330, -227074004023]),
  (1057502393999, ![14532684, 1386438450, 19038440, -188344573, -988996390508]),
  (648156727623, ![5345010, 740394222, 6476234, -241094360, -609609439219]),
  (477033320569, ![-38878410, 557948768, -101792202, -31609454, -295748107505]),
  (421682122936, ![-264975460, -203349883, -22452936, 90484417, 37904281871]),
  (135237777938, ![-70632515, -69963692, -24096567, 32284439, 3363661318]),
  (186064488173, ![-130245030, -69826044, 23590402, 28866506, 53964311753]),
  (89341688526, ![16809355, -35804096, -54552817, 19494549, 22285069046]),
  (311453624007, ![-93098015, -173064122, -124681579, 84441813, -14090626303]),
  (523662126923, ![148589924, -423769990, -22641660, 139453470, -269360957439]),
  (3878501905343, ![-298903638, -3771965226, 41109950, 1309605840, -3195250758763]),
  (226240536437, ![-74275386, -160723716, 33920378, 54911634, -75703193035])
]

private def baseVertices17 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (2002138220793, ![128287072, -1939584800, 137761314, 637428722, -1632351857413]),
  (1482951746181, ![137377744, -1325178500, 219188058, 413305334, -999531279181]),
  (7318778172617, ![293700786, -7333741866, 215387570, 2468944500, -6425934364501]),
  (311125270139, ![-84452312, -252322430, -19052742, 95093684, -162723626645]),
  (1972974072427, ![223376692, -1883942330, -53263872, 641125494, -1556643828159]),
  (198871057315, ![47928298, -145312547, -54286125, 55075080, -73173066009]),
  (3768393824991, ![-645979534, -3395322610, -204324818, 1239903336, -2603065416827]),
  (917465409563, ![251407436, -720710958, -39169988, 411722102, -491932240503]),
  (7381843893529, ![-904563402, -6644234534, 110309474, 3563488020, -5512748003549]),
  (420068907307, ![-145696494, -283184174, 61362950, 145161456, -128670960779]),
  (1302985035546, ![175744673, -966842152, 320635920, 549236983, -603594523967]),
  (11572430277278, ![727170117, -10794722163, 548468096, 5964680800, -9485441121604]),
  (6742984070513, ![-1516957668, -5609972548, -434045282, 2938932096, -4083409361569]),
  (362424700667, ![-85479759, -293595332, -32897601, 153098123, -203324239279]),
  (7031611383893, ![1217122676, -6124035378, -232685948, 3431424362, -4914161993913]),
  (1612562229637, ![491207068, -1017873702, -536456272, 580017262, -354678546561])
]

private def baseVertices18 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (3114522853694, ![270144761, -2878299924, 111496033, 1595337395, -2501269105962]),
  (3289954948473, ![189615852, -3168006968, 133417906, 1449917150, -2783737767849]),
  (780812830795, ![-163774100, -666967092, -49913302, 308620596, -492439741371]),
  (11720118839279, ![-12896977220, -229802222, -441029940, -405895696, 10577928338251]),
  (3531264070349, ![-3317981060, -65328530, -1105015740, -156126592, 3137562553273]),
  (6410261550017, ![-7121969580, -89817386, -244551060, -115465688, 5900335199853]),
  (1394083201399, ![-1328424640, -7550710, -465047400, -8732732, 1295291981483]),
  (5269147843109, ![-4497402, -5200692774, 15821906, 450707400, -5044724488249]),
  (72269574051, ![4858849, -67467890, 6614673, 14038214, -57461053396]),
  (6185247721215, ![13730948, -6028803714, -85427984, 127803326, -5944005176035]),
  (9522249140871, ![-5481886, -9311996866, -92189978, 284932632, -9173745393443]),
  (36859479833, ![3180170, -8445047, -339622, -26598317, -30620284587]),
  (1239038471089, ![-60275574, -413402538, 70181738, -836450048, -1079457076445]),
  (1042084515169, ![22813002, -449954488, 8220354, -665559578, -961681374569]),
  (19069697587, ![4146604, -11987742, -669412, 11557798, -12179498607]),
  (48504184952, ![12090021, -14033084, -526457, 38380253, -28636557140])
]

private def baseVertices19 : Array (ℕ × (Fin 5 → ℤ)) := #[
  (104332320735, ![16676616, 92666396, 7334288, -46145702, -74759898213]),
  (1084626360283, ![-14355574, 1062748152, -656712, -539420682, -999779270535]),
  (1322904347027, ![-6766641, 1119841521, 16188719, -802785176, -1228278252381])
]

private def baseVertices : Array (Array (ℕ × (Fin 5 → ℤ))) := #[baseVertices0, baseVertices1, baseVertices2, baseVertices3, baseVertices4, baseVertices5, baseVertices6, baseVertices7, baseVertices8, baseVertices9, baseVertices10, baseVertices11, baseVertices12, baseVertices13, baseVertices14, baseVertices15, baseVertices16, baseVertices17, baseVertices18, baseVertices19]
private def baseLayers0 : Array (ℕ) := #[
  0,
  6,
  5,
  5,
  4,
  5,
  4,
  5,
  4,
  4,
  5,
  5,
  3,
  4,
  3,
  3
]

private def baseLayers1 : Array (ℕ) := #[
  4,
  4,
  5,
  5,
  4,
  4,
  5,
  5,
  3,
  3,
  4,
  4,
  3,
  5,
  4,
  4
]

private def baseLayers2 : Array (ℕ) := #[
  2,
  3,
  2,
  2,
  2,
  2,
  2,
  3,
  3,
  2,
  5,
  4,
  4,
  4,
  4,
  3
]

private def baseLayers3 : Array (ℕ) := #[
  4,
  3,
  3,
  2,
  2,
  3,
  3,
  2,
  2,
  3,
  2,
  2,
  2,
  5,
  4,
  4
]

private def baseLayers4 : Array (ℕ) := #[
  4,
  1,
  1,
  1,
  1,
  1,
  5,
  5,
  5,
  4,
  4,
  5,
  4,
  4,
  3,
  3
]

private def baseLayers5 : Array (ℕ) := #[
  3,
  3,
  4,
  3,
  4,
  3,
  2,
  2,
  3,
  2,
  2,
  2,
  2,
  3,
  5,
  4
]

private def baseLayers6 : Array (ℕ) := #[
  4,
  5,
  4,
  5,
  4,
  5,
  5,
  3,
  3,
  3,
  4,
  4,
  4,
  5,
  4,
  4
]

private def baseLayers7 : Array (ℕ) := #[
  3,
  4,
  2,
  2,
  3,
  2,
  2,
  2,
  3,
  2,
  2,
  3,
  1,
  1,
  1,
  5
]

private def baseLayers8 : Array (ℕ) := #[
  6,
  5,
  5,
  4,
  5,
  4,
  5,
  4,
  5,
  4,
  4,
  5,
  4,
  3,
  4,
  3
]

private def baseLayers9 : Array (ℕ) := #[
  3,
  4,
  5,
  4,
  5,
  4,
  3,
  2,
  3,
  2,
  3,
  2,
  2,
  2,
  2,
  2
]

private def baseLayers10 : Array (ℕ) := #[
  2,
  4,
  4,
  5,
  1,
  1,
  5,
  4,
  5,
  4,
  4,
  3,
  3,
  4,
  3,
  2
]

private def baseLayers11 : Array (ℕ) := #[
  3,
  3,
  3,
  3,
  2,
  2,
  3,
  2,
  2,
  4,
  5,
  4,
  4,
  3,
  3,
  4
]

private def baseLayers12 : Array (ℕ) := #[
  3,
  4,
  4,
  2,
  2,
  2,
  2,
  2,
  4,
  3,
  2,
  3,
  3,
  1,
  1,
  5
]

private def baseLayers13 : Array (ℕ) := #[
  4,
  4,
  4,
  5,
  4,
  4,
  4,
  4,
  4,
  1,
  4,
  3,
  4,
  3,
  3,
  4
]

private def baseLayers14 : Array (ℕ) := #[
  3,
  3,
  3,
  4,
  2,
  2,
  3,
  2,
  2,
  3,
  2,
  2,
  2,
  3,
  3,
  2
]

private def baseLayers15 : Array (ℕ) := #[
  2,
  3,
  2,
  2,
  2,
  2,
  2,
  3,
  1,
  1,
  3,
  2,
  2,
  2,
  3,
  3
]

private def baseLayers16 : Array (ℕ) := #[
  2,
  2,
  2,
  2,
  1,
  1,
  1,
  1,
  3,
  3,
  4,
  4,
  3,
  3,
  2,
  3
]

private def baseLayers17 : Array (ℕ) := #[
  2,
  2,
  2,
  2,
  2,
  3,
  2,
  2,
  3,
  3,
  3,
  2,
  2,
  2,
  2,
  3
]

private def baseLayers18 : Array (ℕ) := #[
  2,
  1,
  1,
  4,
  4,
  4,
  4,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1
]

private def baseLayers19 : Array (ℕ) := #[
  1,
  1,
  1
]

private def baseLayers : Array (Array (ℕ)) := #[baseLayers0, baseLayers1, baseLayers2, baseLayers3, baseLayers4, baseLayers5, baseLayers6, baseLayers7, baseLayers8, baseLayers9, baseLayers10, baseLayers11, baseLayers12, baseLayers13, baseLayers14, baseLayers15, baseLayers16, baseLayers17, baseLayers18, baseLayers19]
private def baseSupports0 : Array (List (Fin 24)) := #[
  [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  [0, 1, 3, 5, 15],
  [0, 1, 3, 8, 20],
  [0, 1, 3, 15, 20],
  [0, 1, 5, 11, 20],
  [0, 1, 5, 15, 20],
  [0, 1, 8, 11, 21],
  [0, 1, 8, 20, 21],
  [0, 1, 11, 20, 21],
  [0, 3, 4, 5, 18],
  [0, 3, 4, 10, 22],
  [0, 3, 4, 12, 15],
  [0, 3, 4, 12, 18],
  [0, 3, 4, 15, 20],
  [0, 3, 4, 20, 21]
]

private def baseSupports1 : Array (List (Fin 24)) := #[
  [0, 3, 4, 21, 22],
  [0, 3, 5, 12, 15],
  [0, 3, 5, 12, 18],
  [0, 3, 8, 10, 21],
  [0, 3, 8, 20, 21],
  [0, 3, 10, 21, 22],
  [0, 4, 5, 6, 18],
  [0, 4, 6, 11, 16],
  [0, 4, 6, 13, 19],
  [0, 4, 6, 13, 23],
  [0, 4, 6, 16, 23],
  [0, 4, 6, 17, 18],
  [0, 4, 6, 17, 19],
  [0, 4, 10, 11, 14],
  [0, 4, 10, 14, 22],
  [0, 4, 11, 14, 16]
]

private def baseSupports2 : Array (List (Fin 24)) := #[
  [0, 4, 12, 15, 20],
  [0, 4, 12, 17, 18],
  [0, 4, 12, 17, 21],
  [0, 4, 12, 20, 21],
  [0, 4, 13, 17, 19],
  [0, 4, 13, 17, 21],
  [0, 4, 13, 21, 23],
  [0, 4, 14, 16, 23],
  [0, 4, 14, 21, 22],
  [0, 4, 14, 21, 23],
  [0, 5, 6, 11, 15],
  [0, 5, 6, 12, 15],
  [0, 5, 6, 12, 18],
  [0, 5, 11, 15, 20],
  [0, 6, 11, 14, 16],
  [0, 6, 11, 14, 22]
]

private def baseSupports3 : Array (List (Fin 24)) := #[
  [0, 6, 11, 15, 20],
  [0, 6, 11, 20, 21],
  [0, 6, 11, 21, 22],
  [0, 6, 12, 14, 20],
  [0, 6, 12, 14, 23],
  [0, 6, 12, 15, 20],
  [0, 6, 12, 17, 18],
  [0, 6, 12, 17, 23],
  [0, 6, 13, 19, 23],
  [0, 6, 14, 16, 23],
  [0, 6, 14, 20, 21],
  [0, 6, 14, 21, 22],
  [0, 6, 17, 19, 23],
  [0, 8, 10, 11, 22],
  [0, 8, 10, 21, 22],
  [0, 8, 11, 21, 22]
]

private def baseSupports4 : Array (List (Fin 24)) := #[
  [0, 10, 11, 14, 22],
  [0, 12, 14, 20, 21],
  [0, 12, 14, 21, 23],
  [0, 12, 17, 21, 23],
  [0, 13, 17, 19, 23],
  [0, 13, 17, 21, 23],
  [1, 2, 5, 7, 17],
  [1, 2, 5, 9, 17],
  [1, 2, 7, 8, 12],
  [1, 2, 7, 12, 18],
  [1, 2, 7, 17, 18],
  [1, 2, 8, 9, 14],
  [1, 2, 8, 12, 15],
  [1, 2, 8, 14, 22],
  [1, 2, 8, 15, 20],
  [1, 2, 8, 20, 22]
]

private def baseSupports5 : Array (List (Fin 24)) := #[
  [1, 2, 9, 13, 19],
  [1, 2, 9, 13, 23],
  [1, 2, 9, 14, 16],
  [1, 2, 9, 16, 23],
  [1, 2, 9, 17, 19],
  [1, 2, 12, 15, 18],
  [1, 2, 13, 16, 19],
  [1, 2, 13, 16, 23],
  [1, 2, 14, 16, 22],
  [1, 2, 15, 18, 22],
  [1, 2, 15, 20, 22],
  [1, 2, 16, 18, 19],
  [1, 2, 16, 18, 22],
  [1, 2, 17, 18, 19],
  [1, 3, 5, 7, 18],
  [1, 3, 5, 12, 15]
]

private def baseSupports6 : Array (List (Fin 24)) := #[
  [1, 3, 5, 12, 18],
  [1, 3, 7, 8, 12],
  [1, 3, 7, 12, 18],
  [1, 3, 8, 12, 15],
  [1, 3, 8, 15, 20],
  [1, 5, 7, 17, 18],
  [1, 5, 9, 11, 21],
  [1, 5, 9, 12, 15],
  [1, 5, 9, 12, 18],
  [1, 5, 9, 15, 20],
  [1, 5, 9, 17, 18],
  [1, 5, 9, 20, 21],
  [1, 5, 11, 20, 21],
  [1, 8, 9, 11, 22],
  [1, 8, 9, 14, 22],
  [1, 8, 11, 21, 22]
]

private def baseSupports7 : Array (List (Fin 24)) := #[
  [1, 8, 20, 21, 22],
  [1, 9, 11, 21, 22],
  [1, 9, 12, 15, 18],
  [1, 9, 13, 19, 23],
  [1, 9, 14, 16, 22],
  [1, 9, 15, 18, 20],
  [1, 9, 16, 19, 22],
  [1, 9, 16, 19, 23],
  [1, 9, 17, 18, 19],
  [1, 9, 18, 19, 22],
  [1, 9, 18, 20, 22],
  [1, 9, 20, 21, 22],
  [1, 13, 16, 19, 23],
  [1, 15, 18, 20, 22],
  [1, 16, 18, 19, 22],
  [2, 4, 5, 7, 19]
]

private def baseSupports8 : Array (List (Fin 24)) := #[
  [2, 4, 5, 11, 13],
  [2, 4, 5, 13, 19],
  [2, 4, 7, 10, 13],
  [2, 4, 7, 13, 19],
  [2, 4, 10, 11, 23],
  [2, 4, 10, 13, 23],
  [2, 4, 11, 13, 23],
  [2, 5, 7, 17, 19],
  [2, 5, 9, 11, 13],
  [2, 5, 9, 13, 19],
  [2, 5, 9, 17, 19],
  [2, 7, 8, 10, 23],
  [2, 7, 8, 12, 18],
  [2, 7, 8, 13, 19],
  [2, 7, 8, 13, 23],
  [2, 7, 8, 17, 18]
]

private def baseSupports9 : Array (List (Fin 24)) := #[
  [2, 7, 8, 17, 19],
  [2, 7, 10, 13, 23],
  [2, 8, 9, 11, 16],
  [2, 8, 9, 14, 16],
  [2, 8, 10, 11, 16],
  [2, 8, 10, 16, 23],
  [2, 8, 12, 15, 18],
  [2, 8, 13, 16, 18],
  [2, 8, 13, 16, 23],
  [2, 8, 13, 18, 19],
  [2, 8, 14, 16, 22],
  [2, 8, 15, 18, 22],
  [2, 8, 15, 20, 21],
  [2, 8, 15, 21, 22],
  [2, 8, 16, 18, 22],
  [2, 8, 17, 18, 19]
]

private def baseSupports10 : Array (List (Fin 24)) := #[
  [2, 8, 20, 21, 22],
  [2, 9, 11, 13, 23],
  [2, 9, 11, 16, 23],
  [2, 10, 11, 16, 23],
  [2, 13, 16, 18, 19],
  [2, 15, 20, 21, 22],
  [3, 4, 5, 7, 17],
  [3, 4, 5, 17, 18],
  [3, 4, 7, 10, 19],
  [3, 4, 7, 17, 19],
  [3, 4, 10, 13, 19],
  [3, 4, 10, 13, 23],
  [3, 4, 10, 14, 16],
  [3, 4, 10, 14, 22],
  [3, 4, 10, 16, 23],
  [3, 4, 12, 15, 21]
]

private def baseSupports11 : Array (List (Fin 24)) := #[
  [3, 4, 12, 17, 18],
  [3, 4, 12, 17, 21],
  [3, 4, 13, 17, 19],
  [3, 4, 13, 17, 21],
  [3, 4, 13, 21, 23],
  [3, 4, 14, 16, 23],
  [3, 4, 14, 21, 22],
  [3, 4, 14, 21, 23],
  [3, 4, 15, 20, 21],
  [3, 5, 7, 17, 18],
  [3, 7, 8, 10, 20],
  [3, 7, 8, 12, 15],
  [3, 7, 8, 15, 20],
  [3, 7, 10, 12, 15],
  [3, 7, 10, 12, 18],
  [3, 7, 10, 15, 20]
]

private def baseSupports12 : Array (List (Fin 24)) := #[
  [3, 7, 10, 17, 18],
  [3, 7, 10, 17, 19],
  [3, 8, 10, 20, 21],
  [3, 10, 12, 15, 21],
  [3, 10, 12, 17, 18],
  [3, 10, 12, 17, 21],
  [3, 10, 13, 16, 21],
  [3, 10, 13, 16, 23],
  [3, 10, 13, 17, 19],
  [3, 10, 13, 17, 21],
  [3, 10, 14, 16, 21],
  [3, 10, 14, 21, 22],
  [3, 10, 15, 20, 21],
  [3, 13, 16, 21, 23],
  [3, 14, 16, 21, 23],
  [4, 5, 6, 11, 13]
]

private def baseSupports13 : Array (List (Fin 24)) := #[
  [4, 5, 6, 13, 19],
  [4, 5, 6, 17, 18],
  [4, 5, 6, 17, 19],
  [4, 5, 7, 17, 19],
  [4, 6, 11, 13, 23],
  [4, 6, 11, 16, 23],
  [4, 7, 10, 13, 19],
  [4, 10, 11, 14, 16],
  [4, 10, 11, 16, 23],
  [4, 12, 15, 20, 21],
  [5, 6, 11, 12, 15],
  [5, 6, 11, 12, 18],
  [5, 6, 11, 13, 19],
  [5, 6, 11, 17, 18],
  [5, 6, 11, 17, 19],
  [5, 9, 11, 13, 23]
]

private def baseSupports14 : Array (List (Fin 24)) := #[
  [5, 9, 11, 14, 16],
  [5, 9, 11, 14, 22],
  [5, 9, 11, 16, 23],
  [5, 9, 11, 21, 22],
  [5, 9, 12, 15, 20],
  [5, 9, 12, 18, 20],
  [5, 9, 13, 19, 23],
  [5, 9, 14, 16, 22],
  [5, 9, 16, 22, 23],
  [5, 9, 17, 18, 19],
  [5, 9, 18, 19, 20],
  [5, 9, 19, 20, 22],
  [5, 9, 19, 22, 23],
  [5, 9, 20, 21, 22],
  [5, 11, 12, 15, 20],
  [5, 11, 12, 18, 19]
]

private def baseSupports15 : Array (List (Fin 24)) := #[
  [5, 11, 12, 19, 20],
  [5, 11, 13, 19, 23],
  [5, 11, 14, 16, 23],
  [5, 11, 14, 22, 23],
  [5, 11, 17, 18, 19],
  [5, 11, 19, 20, 22],
  [5, 11, 19, 22, 23],
  [5, 11, 20, 21, 22],
  [5, 12, 18, 19, 20],
  [5, 14, 16, 22, 23],
  [6, 11, 12, 15, 20],
  [6, 11, 12, 17, 18],
  [6, 11, 12, 17, 19],
  [6, 11, 12, 19, 20],
  [6, 11, 13, 19, 23],
  [6, 11, 14, 16, 23]
]

private def baseSupports16 : Array (List (Fin 24)) := #[
  [6, 11, 14, 20, 22],
  [6, 11, 14, 20, 23],
  [6, 11, 19, 20, 23],
  [6, 11, 20, 21, 22],
  [6, 12, 14, 20, 23],
  [6, 12, 17, 19, 23],
  [6, 12, 19, 20, 23],
  [6, 14, 20, 21, 22],
  [7, 8, 10, 14, 16],
  [7, 8, 10, 14, 22],
  [7, 8, 10, 16, 23],
  [7, 8, 10, 20, 21],
  [7, 8, 10, 21, 22],
  [7, 8, 12, 15, 18],
  [7, 8, 13, 16, 21],
  [7, 8, 13, 16, 23]
]

private def baseSupports17 : Array (List (Fin 24)) := #[
  [7, 8, 13, 17, 18],
  [7, 8, 13, 17, 19],
  [7, 8, 13, 18, 21],
  [7, 8, 14, 16, 22],
  [7, 8, 15, 18, 21],
  [7, 8, 15, 20, 21],
  [7, 8, 16, 21, 22],
  [7, 10, 12, 15, 18],
  [7, 10, 13, 16, 21],
  [7, 10, 13, 16, 23],
  [7, 10, 13, 17, 19],
  [7, 10, 13, 17, 21],
  [7, 10, 14, 16, 21],
  [7, 10, 14, 21, 22],
  [7, 10, 15, 18, 21],
  [7, 10, 15, 20, 21]
]

private def baseSupports18 : Array (List (Fin 24)) := #[
  [7, 10, 17, 18, 21],
  [7, 13, 17, 18, 21],
  [7, 14, 16, 21, 22],
  [8, 9, 11, 14, 16],
  [8, 9, 11, 14, 22],
  [8, 10, 11, 14, 16],
  [8, 10, 11, 14, 22],
  [8, 13, 16, 18, 21],
  [8, 13, 17, 18, 19],
  [8, 15, 18, 21, 22],
  [8, 16, 18, 21, 22],
  [9, 12, 15, 18, 20],
  [9, 16, 19, 22, 23],
  [9, 18, 19, 20, 22],
  [10, 12, 15, 18, 21],
  [10, 12, 17, 18, 21]
]

private def baseSupports19 : Array (List (Fin 24)) := #[
  [11, 12, 17, 18, 19],
  [11, 14, 20, 22, 23],
  [11, 19, 20, 22, 23]
]

private def baseSupports : Array (Array (List (Fin 24))) := #[baseSupports0, baseSupports1, baseSupports2, baseSupports3, baseSupports4, baseSupports5, baseSupports6, baseSupports7, baseSupports8, baseSupports9, baseSupports10, baseSupports11, baseSupports12, baseSupports13, baseSupports14, baseSupports15, baseSupports16, baseSupports17, baseSupports18, baseSupports19]

private def basePoleTransitions0_0 : List LocalCertificate := [
  .blocked ![-56275705, 1794642753, -65791073, -12810688, 123274991654] 12 14,
  .blocked ![124954057, 4574324695, -119002615, -525505304, -86309377942] 13 12,
  .edge 306 12 11,
  .blocked ![-29795817, -1473096519, -4636069, -85612452, -29827852490] 12 13,
  .blocked ![15636105, -753398551, -2769183, -4943570, 1659484622] 13 12,
  .blocked ![143549945, 5746091697, -151919777, -635490142, -88403075194] 13 12,
  .blocked ![17344375, 537341703, 49345577, -962503838, 58264133014] 12 19,
  .blocked ![-2998866, -99228600, -1077649, -7021563, -1077830624] 12 13,
  .blocked ![4902085, -361187626, -11195179, -5721559, 18138848232] 12 15,
  .blocked ![-13942966, -553973296, 12968576, 85108495, 6766369721] 12 13,
  .blocked ![23875653, 922740831, -18533444, -73544817, -10070741110] 13 12,
  .blocked ![3624351, 158661356, -3689277, -16434287, -2747610148] 13 12,
  .blocked ![-1326543, -44336421, 45484, -15255633, 153411950] 12 14,
  .edge 301 12 9,
  .blocked ![-5736831, -120092202, -335297, -11140761, -4243816600] 12 13,
  .blocked ![21368604, 1633216025, -46705665, -144941523, 3872406806] 13 12,
  .blocked ![23531564, -16971711, 47062231, -644690329, 13197046640] 13 12,
  .blocked ![-1019102, -198795612, 1690859, -7756019, -6844311224] 12 13,
  .blocked ![59238095, -2715858264, 946063, -14108755, -13225673692] 14 12,
  .blocked ![-29978704, -1550298370, 25324210, 401326253, -9078569201] 12 13,
  .blocked ![-29415434, -570440810, 71740235, 403077493, 87085089044] 12 13,
  .blocked ![-12056995, 261036188, 5060329, 18486395, 1726847044] 12 13,
  .blocked ![-27001254, -2136656334, -13705595, 354231511, -82926619992] 12 13,
  .blocked ![33275655, -1723171196, -8156293, 111000105, -10862665788] 14 12
]

private def basePoleTransitions0_1 : List LocalCertificate := [
  .blocked ![21736995, -608220064, -2353087, 7474795, 6332723508] 13 12,
  .blocked ![-20133728, -760682382, 1789982, 344476729, -7477294289] 12 13,
  .blocked ![-58291186, -2693297196, 135227797, 609146963, 86486565128] 12 13,
  .blocked ![-117601591, -2779058436, 145240597, 465335807, -771833452] 12 13,
  .blocked ![-32279534, -1040030004, -44685637, 694236397, -51531118328] 12 13,
  .blocked ![-5958617, -833661036, -48758965, 667573177, -17901909692] 12 13,
  .blocked ![7137256, 35330516, -2406887, 10111607, 8849280112] 13 12,
  .blocked ![9010508, 381812114, -11762040, -121446509, -5767878317] 13 12,
  .blocked ![9015493, 270488708, -6481751, -89065121, 1540124456] 13 12,
  .blocked ![-427269, 520499476, -24972377, -150936427, -35032499268] 13 12,
  .blocked ![26241621, 321199580, 3227657, -123636989, 35037367500] 13 12,
  .blocked ![130731441, -268659241, 32037321, -222674736, -200972053654] 14 12,
  .blocked ![20066877, -227960565, 34442005, -360558640, -7591232126] 13 12,
  .blocked ![-41873691, 231067971, -35192795, -45454824, 48390865394] 12 14,
  .blocked ![27860605, -1352856149, -5796859, -9157008, 4428705698] 13 12,
  .edge 300 12 9,
  .blocked ![11879349, 184220211, -32957069, -188242074, -41253907726] 13 12,
  .blocked ![83432567, -3899401823, -15879209, -31912704, 7720960134] 13 12,
  .blocked ![-1304964, -3577704, 519385, -36571999, 2942343508] 12 14,
  .blocked ![25652169, -1226965713, -4372343, -17276416, 3808244074] 13 12,
  .blocked ![-31787007, 1498478055, 5516653, 8967708, -3677261398] 12 13,
  .blocked ![-5447679, -324722147, 51779987, -577883612, 50215175700] 12 19,
  .blocked ![2314941, 517015179, -89136050, -424116351, -61059495694] 13 12,
  .edge 298 12 8
]

private def basePoleTransitions0_2 : List LocalCertificate := [
  .blocked ![-3134481, -119879379, 17933480, -450808299, 21875652514] 12 19,
  .blocked ![1901219, -680338879, -30816599, 278212212, 8795068066] 12 15,
  .blocked ![128196, 467016564, 11502235, 15507549, -14434201744] 15 12,
  .blocked ![456375, -47543763, 8901236, 180478257, 3626550442] 12 13,
  .edge 126 12 1,
  .blocked ![-1975521, -1118859351, 50656592, 301655277, 69192224758] 12 13,
  .blocked ![2523261, 517103799, -3299948, 360234531, -29933153050] 22 12,
  .blocked ![15903060, -312453871, 48134631, -516112266, 10399710899] 12 18,
  .blocked ![55153578, 755784262, -135904719, -793834593, -180567240812] 13 12,
  .blocked ![105876147, -4100069183, -11885034, -65572494, -21144122726] 13 12,
  .blocked ![28841106, -433647174, 65396785, -863972069, 3195848328] 13 12,
  .blocked ![9473359, -332182157, 4641928, -63728114, -340323068] 13 12,
  .blocked ![-79578884, 3246945628, 1520559, 5873937, 6203278528] 12 13,
  .blocked ![-18495006, -275515206, 49207945, 254248339, 63150427992] 12 13,
  .blocked ![-34557149, 1380535766, 10839973, -49190672, 8794257797] 12 13,
  .blocked ![3284246, 276022186, -18455847, -107962857, -24298220228] 13 12,
  .blocked ![-51653994, 2208923406, 9981995, -113739079, 4769042328] 12 14,
  .blocked ![-2861502, -289090744, 48191207, -94131469, 38797501322] 12 13,
  .blocked ![-4078513, 459323362, 50046581, -500379544, 14300122309] 12 19,
  .blocked ![4905988, 2682452548, -129403971, -757676541, -169408026464] 13 12,
  .blocked ![-5692036, 944827676, 63347019, -826012395, 5664071552] 13 12,
  .blocked ![-737381, -436143646, 20154907, 127734862, 27013424753] 12 13,
  .blocked ![25731398, 5010407301, -150509021, -371525917, 71308232030] 13 12,
  .blocked ![19758556, -14210427, 39517427, -541357373, 11084593456] 13 12
]

private def basePoleTransitions0_3 : List LocalCertificate := [
  .blocked ![-51298456, -1665859866, -18827243, -119084527, -17199604012] 12 13,
  .edge 165 12 2,
  .blocked ![-23482841, -1581335681, 17222161, 537415625, -31248527279] 12 13,
  .blocked ![5097356, 234077168, -755467, 4752185, 2738225328] 13 12,
  .blocked ![10915234, 5996730143, -61571506, -302649093, -60140885610] 13 12,
  .blocked ![-27090960, -1062810804, -936633, -226797245, -7838346668] 12 14,
  .blocked ![22917078, -615527071, 5169914, -502785067, 61129458418] 12 18,
  .blocked ![-24289914, -620364079, -1800976, -50825909, -18994181718] 12 13,
  .blocked ![-7078379, -257614429, -3606051, 176517285, -6941965541] 12 13,
  .blocked ![89717936, 2977242966, 30485083, 201685967, 31038280532] 13 12,
  .edge 297 12 8,
  .blocked ![-15776936, -522353766, -5297623, -45592187, -5221664012] 12 13,
  .edge 125 12 1,
  .blocked ![-2346652, -73133372, -731521, -5346119, -984669904] 12 13,
  .blocked ![-5182387, -162924487, -1282588, -88295600, -3215593] 12 14,
  .blocked ![7636727, -13197388, -231007, -169472210, 17646975593] 13 12,
  .blocked ![-30589482, -584630873, -4413155, -75200194, -26281889322] 12 13,
  .blocked ![3752574, 54547625, 397583, -11086166, 4420257750] 13 12,
  .blocked ![-5874100, 4293081, -11751041, 160946831, -3294609424] 12 13,
  .blocked ![25257254, 2443570359, -52927688, -109062172, 32841761978] 13 12,
  .blocked ![18014194, 4993606863, -104496361, -315772523, 15228495490] 13 12,
  .blocked ![7683788, -5503047, 15366559, -210504529, 4310464496] 13 12,
  .blocked ![17468668, -12537891, 34939355, -478622933, 9797895088] 13 12,
  .blocked ![-17182396, -245135956, 6907467, -29558187, -25914882592] 12 13
]

private def basePoleTransitions0_4 : List LocalCertificate := [
  .blocked ![-26318186, -1545841094, 13115335, 350516235, -26632968250] 12 13,
  .blocked ![-13948223, -1581171486, 16764327, 325658776, -9452047345] 12 13,
  .blocked ![39237792, -1883229146, 34387537, 246350231, 65338167180] 12 13,
  .blocked ![-41775468, -460989470, -4848821, 190496537, -54471282240] 12 13,
  .blocked ![-21206402, -756380712, -9988711, 398273341, -17749132634] 12 13,
  .blocked ![-16433711, -772834698, -10845805, 422401636, -10020540881] 12 13,
  .blocked ![1956108, 692788, -227591, 5357351, 3018854016] 13 12,
  .blocked ![-191156, -2168556, -12703, 756703, -252989792] 12 13,
  .blocked ![-11637003, -150006410, -1072571, 57029462, -15041404365] 12 13,
  .blocked ![-18362415, 319281662, -49017782, 523401602, -6839895693] 12 13,
  .blocked ![80876532, -1040842612, 170187841, 566571813, -27943172648] 14 12,
  .blocked ![-5761096, 3918942268, 36659281, -105680970, -133659511260] 18 12,
  .blocked ![-1587408, 30751644, -4631565, 70004639, -1091890972] 18 12,
  .blocked ![6942238, 109729984, 21672249, -214167862, -5350117722] 13 12,
  .blocked ![-13545268, -1499943748, -49746051, -66444549, 63750389744] 12 22,
  .blocked ![-11970384, 74924100, -15291243, -705739255, 16710258332] 12 14,
  .blocked ![13046977, -1618991974, 15857831, -273500208, 52803237327] 12 18,
  .blocked ![-53709260, 4358197724, -66493747, -438555627, -110819670168] 13 12,
  .blocked ![3369648, -1117283316, 3727839, -544840997, 45934296628] 12 18,
  .blocked ![-2719878, -29173448, 2304227, -523426193, 11138128146] 12 14,
  .blocked ![-1407, -7733750, -109477, 588424, 266658879] 12 21,
  .blocked ![1491644, 2954881772, 40873569, -40079337, -105445083088] 22 12,
  .blocked ![-1115996, -527029964, -6439401, -157434255, 21979547152] 12 22,
  .blocked ![-1013509, -167429498, -1386089, -177617326, 9442215053] 12 20
]

private def basePoleTransitions0_5 : List LocalCertificate := [
  .blocked ![17585190, -312318488, 47762453, -552732823, 7591413742] 13 12,
  .blocked ![14170445, -314853198, 36894563, -399075328, 7636105827] 12 18,
  .blocked ![-67930412, 4859880580, -92376045, -543594387, -117149100368] 13 12,
  .blocked ![15223516, -104938916, 45519741, -599802285, 2595011488] 13 12,
  .blocked ![293681, -22399574, 364339, 3368572, 539857135] 12 13,
  .blocked ![490042, -187608752, -3180423, 115774545, 4512233146] 12 13,
  .blocked ![-74188489, -497786018, 1957978, 168449381, 99811483860] 12 13,
  .edge 305 12 11,
  .blocked ![3846638, 1498874340, -15709783, 53624519, 55208003752] 13 12,
  .edge 263 12 6,
  .blocked ![-3508501, -521896657, 537857, 253910983, -23456587069] 12 13,
  .blocked ![70018852, 3003251872, -28691733, -51734921, 9647990704] 13 12,
  .blocked ![-125615193, -1546962184, 91731003, 388308781, 58087730516] 12 13,
  .blocked ![-7138200, 62949084, 3819313, -244495715, 21847994268] 12 22,
  .blocked ![10314729, -1066369856, -12578907, 574088819, -67293056540] 23 12,
  .blocked ![12429873, 1487457992, 4908939, 64234513, 20445676748] 13 12,
  .blocked ![-20587249, -776155303, 1113383, 361615519, -8375817823] 12 13,
  .blocked ![108790382, 3973398660, -37237987, -109711909, -13410352472] 13 12,
  .blocked ![-88360803, -1494323752, 115526385, 332612095, -23116667428] 12 13,
  .blocked ![-12660422, -432630660, 11621527, -405898511, 14965603112] 12 16,
  .blocked ![-2239761, -725191136, -38509077, 464700149, -5387365460] 12 13,
  .blocked ![2757268, 189393140, 3420787, 9681509, -2080400528] 15 12,
  .blocked ![-7142647, -258430711, 3042980, -27156254, 1980588293] 12 13,
  .blocked ![5113231, 140890636, -3404453, -55372339, 1717855720] 13 12
]

private def basePoleTransitions0_6 : List LocalCertificate := [
  .blocked ![-50404065, -1666244936, 25849551, 75377057, 2784987892] 12 13,
  .blocked ![10210437, 477059792, -1358451, 221357107, -10482127900] 16 12,
  .blocked ![-19599124, -727719833, 1049953, 338740430, -7341555879] 12 13,
  .blocked ![18457414, 3154765076, -32602087, 86397871, 99409928904] 13 12,
  .blocked ![-100237763, -1514949184, 108422933, 350931391, 2166367836] 12 13,
  .blocked ![-3818178, -1014815148, 11381117, -77335909, -34131305928] 12 13,
  .blocked ![-572831, -801497680, -36402711, 498324331, -14255078372] 12 13,
  .blocked ![1254197, 349201204, -2807848, 12951244, 11434525820] 13 12,
  .blocked ![-17624706, -1082924358, 6429955, 234266683, -22652567646] 12 13,
  .blocked ![28444621, 673197188, -19406351, -251889017, 3763482008] 13 12,
  .blocked ![1377221, -14434712, -1334781, -6672687, -1253144132] 13 12,
  .blocked ![3028263, 1065748104, 6286873, -143562317, 30740533092] 13 12,
  .blocked ![-23618338, -889806764, 1429805, 406096299, -9328508808] 12 13,
  .blocked ![-4472735, -177559852, -296747, 84494659, -1882122184] 12 13,
  .blocked ![31251454, 655531004, -34608473, -99790111, 5683149928] 13 12,
  .blocked ![-45262, 183101932, 11588963, -154175675, 2340761864] 13 12,
  .blocked ![-19149971, -543684028, 12304945, 180205063, -5294693416] 12 13,
  .edge 249 12 5,
  .edge 206 12 3,
  .edge 290 12 7,
  .blocked ![-12053352, -53557836, 7872875, -404700241, 29906530740] 12 19,
  .blocked ![-3378130, -365129788, -26673333, 252038854, 7105824546] 12 15,
  .blocked ![30833060, 1058058644, 55834619, 73826013, -73145803728] 22 12,
  .blocked ![-15553704, -51636108, 7864643, -404988793, 35927539764] 12 22
]

private def basePoleTransitions0_7 : List LocalCertificate := [
  .blocked ![32639894, -374989937, -27120928, 293617328, -55798894769] 23 12,
  .blocked ![-94520816, 2310933248, 105445935, 559528515, 111921502400] 12 13,
  .blocked ![20680584, 150735708, -8654159, 632943709, -51097801572] 22 12,
  .blocked ![-3464568, -84872018, 11385597, -582439913, 19187676746] 12 19,
  .blocked ![2960174, -544463615, -39713566, 383529332, -3378778763] 17 12,
  .blocked ![-772636, 2950694612, 146864459, 419364813, -58366331088] 15 12,
  .blocked ![2197324, -224186084, -20732711, 317978415, -6304526448] 19 12,
  .blocked ![-1554454, -227504903, -4097779, -296360071, 12604972153] 12 15,
  .blocked ![10720488, -44464353, 5090731, -257934908, -12559371207] 13 12,
  .blocked ![7503104, -512353109, -37335775, 365452994, -11422797755] 19 12,
  .blocked ![-116723756, 2406250436, 107928843, 627646581, 147260757104] 12 13,
  .blocked ![835044, -616538844, -51707081, 675466585, -4332237408] 12 13,
  .blocked ![12621660, -281567250, -13487057, -43620893, -16040634066] 13 12,
  .blocked ![4148708, -604772708, -47965537, 566797865, -8074736216] 19 12,
  .blocked ![-14664871, -743734177, 963617, 351779209, -16757322985] 12 13,
  .blocked ![65868132, 3722595584, -36499289, -10679853, 45860908720] 13 12,
  .blocked ![-19386884, -1041863558, 115004093, 177516236, -117540928240] 12 13,
  .blocked ![-7893520, -505111332, 9342121, -241072115, -954856244] 12 16,
  .blocked ![-5809418, -278540804, -30810567, 218216390, 19523284302] 12 21,
  .blocked ![18264268, 1050880748, 26038165, 57512915, -23366526704] 16 12,
  .blocked ![-5362820, -292104296, 2047123, 45970895, -4578961592] 12 13,
  .blocked ![23913571, 1218964609, -13553675, -543342061, 37375497637] 13 12,
  .blocked ![-93229972, -5282864160, 24744741, -29900423, -38051632368] 12 13,
  .blocked ![17120640, 1046662628, -491929, 315315435, -8539819324] 16 12
]

private def basePoleTransitions0_8 : List LocalCertificate := [
  .blocked ![-1613143, -66132913, -1214143, 103094377, -3049970809] 12 13,
  .blocked ![12086473, 608156335, 8539633, -313526791, 5982557479] 13 12,
  .blocked ![-50021972, -2858705716, -33652067, -94529269, 26413961104] 12 16,
  .blocked ![7783748, 462568612, 5148743, 86954545, -6765902416] 16 12,
  .blocked ![1789417, 130465159, 1064302, 118262828, -5167906349] 16 12,
  .blocked ![13752566, 728626390, -3527421, -201904409, 13316642646] 13 12,
  .blocked ![14692413, 740347653, 8309956, -375890019, 9009342247] 13 12,
  .blocked ![-84172660, -4726344836, 106225157, 113297659, -118063437808] 12 13,
  .blocked ![2460332, 229928668, -32221543, 382840855, 16028050976] 13 12,
  .blocked ![33171686, 1775751718, -14307047, -410095751, 34625041870] 13 12,
  .blocked ![14566916, 727466164, 10319381, -400270205, 8033743928] 13 12,
  .blocked ![-911496, 82717084, -10797481, 551504019, -10965586708] 18 12,
  .blocked ![10551478, 515328040, 37689243, -350146906, -20135233626] 21 12,
  .blocked ![-23093796, -1347617108, -69465391, -133835937, 66010703312] 12 20,
  .blocked ![1510132, 79752268, 5038557, -25539145, -3480724824] 21 12,
  .blocked ![214856, 18633292, 284971, 26217679, -1222813172] 20 12,
  .blocked ![314020, 31856868, 142435, 57260309, -2248879520] 19 12,
  .blocked ![-10808276, -422519524, -44851051, 790271435, 10105491632] 12 13,
  .blocked ![208676271, 1162016813, 1868307, -458398860, -285962699602] 14 12,
  .blocked ![43202327, -552092691, 72516371, -721912844, -21755529114] 14 12,
  .blocked ![-18689448, -510541254, -8060293, -40250625, -2484144404] 12 14,
  .blocked ![64254885, -2979753017, -1774131, -16434820, -9568209926] 14 12,
  .blocked ![-60508735, -1066152553, 65813513, -443895716, 117368653910] 12 16,
  .blocked ![-27490287, -1648796121, -29290501, -238799310, -65713598486] 12 14
]

private def basePoleTransitions0_9 : List LocalCertificate := [
  .blocked ![89250375, -5643747571, -3523593, 33403540, 22097174942] 12 15,
  .blocked ![-27368439, -1090320849, -1143305, -220166274, -9077676382] 12 14,
  .blocked ![55740825, -2786423357, -11772471, 84435500, -6173113166] 14 12,
  .blocked ![-2507385, 243750549, 863027, 4809240, 860889262] 15 12,
  .blocked ![-22943579, -1057808111, 84425311, -685280668, 75378729268] 12 16,
  .blocked ![-71454354, -2305558692, -37683479, -224625225, -33941014792] 12 14,
  .blocked ![-54838803, -8137384157, -6004185, 413121500, 259323183082] 12 16,
  .blocked ![-23012706, -763617708, -5726131, -113062965, -5201417288] 12 14,
  .blocked ![2776119, -1558861699, -72706779, 699745732, 14684551706] 12 15,
  .blocked ![10608306, 412772328, 5340941, 26867775, 1880370208] 14 12,
  .blocked ![1966303, 68268985, -429532, 15497027, -376815396] 14 12,
  .blocked ![4285705, 388073980, -8713421, 58352408, -16768361747] 16 12,
  .blocked ![12595047, 116147535, 7686878, 66281325, 18989724898] 14 12,
  .blocked ![9310989, 258472785, 72238, 66727299, 2534383250] 14 12,
  .blocked ![19022052, -748154047, 77888247, -717374796, 14281584041] 12 16,
  .edge 69 12 0,
  .blocked ![146465925, -6376683131, -3751548, -52989060, -31581469238] 14 12,
  .blocked ![17959774, -1020343596, 54745965, -672162901, -21597737288] 14 12,
  .blocked ![18608485, -807310529, 2311858, -32010620, -3358374932] 14 12,
  .blocked ![-5355630, 229162868, 28319, 742105, 724083144] 12 14,
  .edge 68 12 0,
  .blocked ![-7229375, 316706066, 2106103, -14798240, 2009381543] 12 14,
  .blocked ![-47536200, 1644697082, -10330969, -109627055, -35443515564] 15 12,
  .blocked ![-9349788, 392200166, 1762937, -19628333, 665143968] 12 14
]

private def basePoleTransitions0_10 : List LocalCertificate := [
  .blocked ![10727114, 114617756, 76037199, -413350727, 68002990312] 12 19,
  .blocked ![-11104789, 565646074, 80784281, -725733328, 21275910673] 12 16,
  .edge 289 12 7,
  .blocked ![-20978538, 647755940, 54524609, -661550153, -16183918440] 12 14,
  .edge 296 12 8,
  .blocked ![-6487797, 57562823, -8583543, 88362108, 4464498644] 12 14,
  .edge 205 12 3,
  .blocked ![-22978713, 661017289, 349653, 20995860, 12936068350] 12 14,
  .blocked ![-18817413, 200785077, -30351055, 295768662, 8845949206] 12 14,
  .blocked ![-761891, -18843809, -2730329, 26729452, 685391806] 12 14,
  .blocked ![29305551, -1153378983, 471373, -772110, -3577456090] 14 12,
  .edge 124 12 1,
  .blocked ![4718915, -163455134, -1935715, 13385264, -2482205063] 14 12,
  .blocked ![35325447, -1860100431, 1956725, 38432790, 15245360230] 12 15,
  .blocked ![25244049, -1087795281, -4841165, 50897034, -1938059758] 14 12,
  .blocked ![3081669, 225469569, -36691001, 253082604, -32784302668] 19 12,
  .blocked ![205379, -49659059, -2946199, 27755492, 159674326] 12 15,
  .edge 295 12 8,
  .blocked ![2020857, -619053837, -29999557, 295059276, 6298574278] 12 15,
  .edge 164 12 2,
  .blocked ![-5588274, 165704621, -26119290, 211636701, -10239109087] 18 12,
  .blocked ![819673, -36569430, -886313, 7547776, -379703337] 14 12,
  .blocked ![45732621, -1909032553, 1058151, 7939185, -1039550770] 14 12,
  .blocked ![7788473, -328428667, -1093645, 11772623, -685117876] 14 12
]

private def basePoleTransitions0_11 : List LocalCertificate := [
  .blocked ![-15003049, 635405326, 3163865, -31325704, 1741402273] 12 14,
  .blocked ![-1875635, 142089302, 24494707, -201055532, 9829685759] 12 19,
  .blocked ![26756533, -766084640, 83508280, -782617168, 6564315799] 12 16,
  .blocked ![-156037992, -4622826086, -74292181, -408127185, -45645957076] 12 14,
  .blocked ![150348, -7705131934, -5423133, 287617040, 181003963880] 12 16,
  .blocked ![-13133672, -496304358, -1386133, -92988049, -3928853716] 12 14,
  .blocked ![-16446434, -268101982, -51895469, 509073648, 13331177486] 12 14,
  .blocked ![47992824, 1686955714, 23039095, 115651595, 7816788828] 14 12,
  .blocked ![52295122, 2067442606, 1375201, 420182045, 15717696466] 14 12,
  .blocked ![-11487305, 3348710374, -33541727, 221487872, -73782835271] 16 12,
  .blocked ![66697488, -586635406, 29929319, 269923465, 79661427684] 12 17,
  .blocked ![37782876, 1445916070, 1411357, 299634791, 12239899440] 14 12,
  .blocked ![35479892, 1168276322, 11574407, 156870907, 10473866576] 14 12,
  .blocked ![7014917, 1649396138, 23309591, -275344448, -41759185861] 16 12,
  .blocked ![-41108760, -1797257942, -19985453, -85938325, 1573147644] 12 14,
  .blocked ![18365088, 659699030, 6805901, 69325213, 3722666460] 14 12,
  .blocked ![4823833, 109254070, 838801, 32037758, 2956219855] 14 12,
  .blocked ![-16905818, 743276354, -64533081, 636280331, -3937578954] 16 12,
  .blocked ![-18766199, 756913866, -58402073, 540575872, -9764679321] 16 12,
  .blocked ![109535184, -2908244194, 47765873, 515742295, 176474680284] 12 18,
  .blocked ![-1179948, 230243210, -39134101, 478114537, 13840979520] 16 12,
  .blocked ![-5492037, 150789680, -3360244, -13769807, -8454879735] 18 12,
  .blocked ![-10226097, 222999250, 4959211, -166107322, -20314686855] 21 12,
  .blocked ![13626519, -226863506, 35115689, -309257571, 3475344857] 14 12
]

private def basePoleTransitions0_12 : List LocalCertificate := [
  .blocked ![2941663, 54100806, 9286897, -91287680, -2528915535] 14 12,
  .blocked ![-17231676, 2608212928, -5981524, -161259855, -78243710500] 18 12,
  .blocked ![6931870, 114442996, 21668178, -212011121, -5544324958] 14 12,
  .blocked ![11599657, -1137668662, 14257415, -38510984, 33007563463] 12 18,
  .blocked ![328181, -570945374, -8514629, 127102676, 18073482683] 12 21,
  .blocked ![7698559, -276637818, 17381713, -139394624, 6686672913] 12 18,
  .blocked ![41784898, 248598121, -1074401, -79197196, -58012589861] 16 12,
  .blocked ![-84289758, -404067044, 513395, 198221445, 120021466136] 12 16,
  .blocked ![156790104, 1007137666, 1498125, -349429600, -218011953056] 16 12,
  .blocked ![12488146, 1065767052, -17154757, 367803053, 13162638728] 15 12,
  .blocked ![6727788, 796450316, 56107659, -544622936, -12703797106] 15 12,
  .blocked ![-30215478, -2806122308, -25365465, -129836215, -11591313416] 12 15,
  .blocked ![35450242, 1076208478, -15602981, 274464299, -22598492234] 16 12,
  .blocked ![-7037210, 31483829, 5638564, -38238356, 9444065861] 12 16,
  .blocked ![-5259426, -4820568592, -46005645, -349620845, -90922923160] 12 15,
  .blocked ![-24636582, -2233149356, -4554147, -289175587, -14336418788] 12 15,
  .blocked ![37883246, 1354318196, -20141659, 373946611, -17866152712] 16 12,
  .blocked ![-2085994, 274689089, 21414890, -197917460, 1619622101] 12 16,
  .blocked ![-129526086, -6826130804, -58784025, -163813375, 57088756024] 12 16,
  .blocked ![-7969890, -806053612, -26060691, 185916139, 2809950008] 12 15,
  .blocked ![8685292, 337302145, -3059369, 72123551, -4047279671] 16 12,
  .blocked ![-5935990, 492401404, -8807217, 219615193, 24475556040] 12 21,
  .blocked ![-15035702, 715770473, 60298261, -537687644, 17294839007] 12 16,
  .blocked ![74877882, -5153101140, -53374345, -592178495, -219739879112] 23 12
]

private def basePoleTransitions0_13 : List LocalCertificate := [
  .blocked ![-2582174, -86492692, 42905171, -523399659, -14643557816] 12 16,
  .blocked ![-30751058, 1976161286, 43700257, -45241103, 78457366478] 12 23,
  .blocked ![-15409774, 634909132, 77134619, -754163251, 9426214984] 12 16,
  .blocked ![16324656, -20709869, 1580876, -77466279, -26289455107] 21 12,
  .blocked ![-273434, -91525327, -6681746, 63729484, 779329757] 12 15,
  .blocked ![-60703674, 232664902, 5397170, 182284995, 97183717640] 12 23,
  .blocked ![-2710154, -326029400, -24129238, 236750977, 5580131286] 12 15,
  .blocked ![24511894, -372617857, -22366250, 115763950, -38214160705] 23 12,
  .blocked ![2196986, -429963389, -30732094, 279862976, -1961872817] 17 12,
  .blocked ![5951884, -302942299, -20821928, 172490137, -8495068969] 19 12,
  .blocked ![6812354, 418460794, -6591861, 136310719, 2168326362] 16 12,
  .blocked ![20073568, 984433798, 63843481, -646267024, -31715358068] 16 12,
  .blocked ![-58589652, -3342986122, -29040935, -93368310, 20584847056] 12 16,
  .blocked ![1354382, 99211152, -6674540, 94606585, 2885751754] 16 12,
  .blocked ![6858226, 404403586, -984521, 66101159, -403405574] 16 12,
  .blocked ![21259994, 1201606334, 14368769, -14332301, -9222560278] 16 12,
  .blocked ![1650658, 285229538, -63166809, 807886511, 28700746122] 12 21,
  .blocked ![7976142, 380179012, 29045762, -303077223, -14285001934] 21 12,
  .blocked ![-1126909, 109820979, -3605699, -5038306, 4086298706] 13 14,
  .blocked ![35085, 638769, 87871, -1549774, 78296242] 13 18,
  .blocked ![638435, -717632691, 9435431, -22536964, -28761609938] 14 13,
  .blocked ![870795, -42430657, -193293, -291098, 159081074] 13 15,
  .blocked ![-2629827, -766229745, -2269135, 418280794, -42250527688] 20 13,
  .blocked ![55412763, 3526961205, 76608415, 593589564, 159284062622] 14 13
]

private def basePoleTransitions0_14 : List LocalCertificate := [
  .blocked ![-12062709, 597614495, 1986435, 3061798, -1434301966] 15 13,
  .edge 262 13 6,
  .blocked ![655425, -30898147, -103191, -899150, 151521014] 13 15,
  .blocked ![1241325, -63561721, -232623, -515000, 97360442] 13 15,
  .blocked ![-9308495, -297515367, -22543753, 465025162, -27257828066] 19 13,
  .blocked ![28397285, 738368541, 51318019, 262778474, 38489426318] 14 13,
  .blocked ![-3202885, 85169787, 5689213, 8061998, -6126715294] 15 13,
  .blocked ![-4347365, -136462341, -10272179, 192476866, -12074016418] 19 13,
  .blocked ![-663435, -34981879, -2594541, 44305714, -2181639622] 19 13,
  .blocked ![2375795, -27127022, -1763863, 2087977, 4162477304] 13 15,
  .blocked ![-5178228, -118001982, -7641784, -213212469, -2627600981] 13 14,
  .blocked ![7721703, -16371532, -167871, -172532666, 18047503601] 13 20,
  .blocked ![-14647809, -128271674, -9260387, -79013527, -22530967728] 13 14,
  .edge 248 13 5,
  .blocked ![-8108332, 109770525, -21854405, 249909284, -5058661723] 18 13,
  .edge 67 13 0,
  .blocked ![-8907019, 483441735, -1494230, -1897522, 2236986614] 13 14,
  .blocked ![-1066240, 95799525, -3908463, 46203109, 2389564736] 13 14,
  .blocked ![-454125, 37772659, 738092, -10094790, 395954292] 13 14,
  .blocked ![3352825, -286984048, 980191, -5140315, -4587205604] 14 13,
  .edge 261 13 6,
  .blocked ![2640303, -158814062, -519211, 12376134, -996202389] 14 13,
  .blocked ![11026221, -350318792, 862579, 16184513, 6081284028] 13 15,
  .blocked ![2549925, -215924008, -1107269, 19048425, -3009253524] 14 13
]

private def basePoleTransitions0_15 : List LocalCertificate := [
  .blocked ![-19508444, -572143050, -41947528, 464167897, -43567280135] 19 13,
  .blocked ![-887521, -313016226, -22558103, 274961462, -7535148457] 19 13,
  .edge 303 13 10,
  .blocked ![975905, -76299548, -5451013, 69584257, 149263484] 14 13,
  .edge 304 13 11,
  .blocked ![-4773213, 84532488, -12984928, 138741898, -1969425253] 17 13,
  .blocked ![79401819, -1091702019, 179091239, 612480276, -19737284786] 14 13,
  .blocked ![-4429111, 216493811, 935434, 1413606, -756023666] 15 13,
  .blocked ![-4091355, 78983571, -11896055, 179531276, -2777609054] 15 13,
  .blocked ![-454935, 22382337, 109742, 11254, -76527664] 15 13,
  .blocked ![13274915, -650235883, -2899273, -4548156, 2282199486] 13 15,
  .blocked ![-1262769, 9721233, -1951389, -80694892, 1589383790] 13 14,
  .blocked ![8151516, -394099269, -1312982, -6608752, 1425135577] 13 15,
  .blocked ![-82871373, 3969273477, 11782951, 7823556, -13173499426] 15 13,
  .blocked ![8070255, -391395351, -1351309, -8492780, 1454121206] 13 15,
  .blocked ![-2632557, -18101697, 435133, -524528952, 9718406564] 13 14,
  .blocked ![822746, -156635059, -11123162, 107109348, -763074923] 14 13,
  .blocked ![-490801, 751558529, 51190017, 166519632, -8766983122] 14 13,
  .blocked ![956125, -141560225, -10186733, 138641472, -1453850946] 14 13,
  .blocked ![-1268421, -123254616, -7544203, -292828188, 6287473243] 13 14,
  .blocked ![17713956, -318445125, 48744361, -558859490, 8099219577] 13 18,
  .blocked ![1171771, -31145039, 2210158, -24474062, 402811762] 13 15,
  .blocked ![-101677033, 4480030157, -12925314, -79571094, -11508737326] 13 14,
  .blocked ![-683935, 55216637, 2436784, -31623974, 253393340] 13 14
]

private def basePoleTransitions0_16 : List LocalCertificate := [
  .blocked ![33041199, -1516859466, -1939523, 101490772, 2935111953] 14 13,
  .blocked ![3699571, -583395734, -41829507, 523968828, -5125860863] 14 13,
  .blocked ![-5836103, 109846314, -15915394, 166907062, -2079264005] 16 13,
  .blocked ![50486282, -913595841, 116347411, 380933147, -21404849830] 14 13,
  .blocked ![-284548, -9323526, 1691461, 2381852, -1864539280] 20 13,
  .blocked ![-2590820, 49559301, -7528183, 113690385, -1777794408] 18 13,
  .blocked ![-1344990, 14167070, -1793971, 34094096, -1818219470] 18 13,
  .edge 217 13 4,
  .blocked ![-6766275, 113858253, -10597059, -478436435, 12094659811] 13 14,
  .blocked ![11564559, -28479092, -263351, -256552298, 26843954705] 13 18,
  .blocked ![-88494846, 575103443, -37493116, -346567163, -103254358530] 17 13,
  .blocked ![6693210, -27533393, 1069924, -77022935, 12375670694] 13 18,
  .blocked ![-966791, 10376019, 1915499, -361746581, 8061464047] 13 14,
  .blocked ![6661781, -15752028, -261533, -147531118, 15541979915] 13 20,
  .edge 302 13 10,
  .edge 299 13 9,
  .blocked ![2903901, -6818612, -102917, -66571942, 6835739907] 13 20,
  .blocked ![11388976, -215070525, 31470959, -361005689, 4819463116] 13 16,
  .blocked ![6359309, -109757592, 15671989, -177974038, 3459159755] 13 18,
  .blocked ![-24815802, 91314041, 831923, -75293471, -38550491010] 18 13,
  .blocked ![15260, -1675481, 297359, -3652781, -96674992] 13 16,
  .blocked ![29940753, -169526134, 9914243, -44740916, 42099554895] 13 18,
  .blocked ![4684575, -13736294, -801119, 22211816, 7537620177] 13 21,
  .blocked ![659019, -12579606, 1899414, -27592546, 423576257] 13 18
]

private def basePoleTransitions0_17 : List LocalCertificate := [
  .blocked ![2900197, -53355986, 7702068, -82460170, 1181143335] 13 17,
  .blocked ![-51301976, 850156828, -105544599, -362617230, 11024228500] 13 14,
  .blocked ![2423090, -46522768, 7072251, -106700782, 1649384314] 13 18,
  .blocked ![1147251, -16267266, 1460745, 61475588, -1181777491] 14 13,
  .blocked ![1713131, -11883874, -1885179, 333051276, -5992637467] 14 13,
  .blocked ![-10601191, 196364282, -28589637, 327286476, -4770791737] 18 13,
  .blocked ![770354, 396626523, -370083, -194938416, 21096459865] 13 20,
  .edge 66 13 0,
  .blocked ![1497588, 120664886, -13929621, -19596092, 15409436720] 13 20,
  .edge 260 13 6,
  .blocked ![-9720, 6044564, 229089, -3645452, 168761042] 13 19,
  .edge 65 13 0,
  .blocked ![1391385, 603729021, 747937, -369165365, 33843310617] 13 20,
  .blocked ![-950238, -600043429, -1794012, 301681036, -30384373909] 20 13,
  .blocked ![-11888253, 5116371416, 63841533, 441632191, 108804295076] 15 13,
  .blocked ![74655, -362941624, -2662143, 84562795, -13496486908] 23 13,
  .blocked ![1891213, 112255143, 9923383, -609154877, 19209913559] 13 19,
  .blocked ![1160382, -249936667, -17768670, 174578380, -1579510903] 17 13,
  .blocked ![-357559, 41103424, 2787875, 7971325, -1018874644] 15 13,
  .blocked ![135715, -42612744, -3079487, 43432303, -745720324] 19 13,
  .blocked ![2214333, -105308210, -6097041, -306050971, 12566689426] 13 15,
  .blocked ![32892, -804158175, 10308563, -132787018, -30154233873] 21 13,
  .blocked ![937322, -325075169, -16855017, 209083976, -6125035639] 19 13,
  .blocked ![-1933663, 4492567336, -17779057, 244222261, 156976745996] 13 23
]

private def basePoleTransitions0_18 : List LocalCertificate := [
  .blocked ![121415, -6985976, -2666215, 33291571, 533040356] 16 13,
  .blocked ![1733529, -1711401288, -15907769, 190456237, -53255807268] 23 13,
  .blocked ![2251573, -598749604, -42992153, 534439457, -7834980248] 19 13,
  .blocked ![1721688, -87921597, 11424353, -583369402, 10297553829] 13 15,
  .blocked ![663110, -137800783, -10051938, 96986284, -704711619] 17 13,
  .blocked ![-19018610, 2905507774, 142753789, 457867878, -26827657368] 15 13,
  .blocked ![404290, -105475508, -9112463, 125547054, -1394041794] 18 13,
  .blocked ![4519086, -552523413, -14750728, -535469272, 12570126891] 13 15,
  .blocked ![662486, -133406419, -9449494, 83696436, -512398767] 13 15,
  .blocked ![-2038224, 486720159, 39678689, -493572058, 5004297537] 13 18,
  .blocked ![221143, -5522679, 1394849, -74056447, 1540921265] 13 18,
  .blocked ![1278836, 71280182, -12539997, 814756, 11908378560] 13 20,
  .blocked ![-12949684, -674871758, 117614393, 186803836, -119223381040] 20 13,
  .blocked ![312890, 35720788, -6717709, 76192510, 3444480146] 13 21,
  .blocked ![3673695, 66724429, -8464997, -571495095, 30200260993] 13 20,
  .blocked ![1473997, 2773307, 1394647, -329062693, 11420325211] 13 19,
  .blocked ![-1290767, -167152135, 31664062, -396596497, -14784330917] 21 13,
  .blocked ![954542, -34988488, 8246787, -366009398, 6327422766] 13 18,
  .blocked ![-9017228, 222631341, -24908501, 235631780, -532911339] 15 14,
  .blocked ![67748289, 4854405867, 87545513, 746738760, 216624910882] 14 17,
  .blocked ![-8060226, 414645632, 251313, 534760, 239379692] 15 14,
  .blocked ![-3939085, 274556409, -13586493, 171307768, 5542858190] 15 14,
  .blocked ![-930150, 52253606, 488793, -4228400, 42239978] 15 14,
  .blocked ![12296775, -708700459, -1201677, -7672040, -2360611282] 14 15
]

private def basePoleTransitions0_19 : List LocalCertificate := [
  .blocked ![-29147793, -1926777351, -40133677, -258891384, -87930412094] 17 14,
  .blocked ![15542550, -820902413, -2712864, 19759700, -532426769] 14 15,
  .blocked ![4499085, 14456743, 2503409, 21852680, 6313199354] 14 17,
  .blocked ![9796275, -560132071, -2267313, 9719800, -1431781498] 14 15,
  .blocked ![-32150037, -885282297, -63188027, 192615888, -56595528436] 17 14,
  .blocked ![2061366, -328257571, -23266710, 216354940, -798764839] 14 15,
  .blocked ![42734079, 362178281, 26195825, 227821000, 65860399614] 14 17,
  .blocked ![4216845, -197034377, -13930941, 160749704, 3822111118] 14 15,
  .blocked ![-8125359, -70558440, -5101057, -42310692, -12542032223] 17 14,
  .blocked ![9791164, -529640025, 31439457, -366881044, -8799770753] 14 15,
  .blocked ![2655340, -113117573, 2369101, -23053700, -921389] 14 15,
  .blocked ![-63710235, 2465717549, -6740608, -68896160, -19389409638] 15 14,
  .blocked ![149975, -15189027, 1909194, -23344040, -687909916] 14 15,
  .blocked ![25459815, -973943722, 393029, 56095420, 8639739969] 14 15,
  .blocked ![11705643, -331118534, -23357243, 318021692, 13091860617] 14 15,
  .blocked ![-13935723, 237988077, -36876313, 323250432, -4279127144] 17 14,
  .blocked ![260026, -23943113, -1111406, 10277140, -42793445] 14 15,
  .blocked ![60329967, -2738307951, 2045933, 28901160, 7784494750] 14 15,
  .blocked ![1551095, -85385419, -1329867, 13272344, 105923362] 14 15,
  .blocked ![-11589897, 542372052, 1112785, -19199436, -1392842773] 15 14,
  .blocked ![-564663, 111527202, 7906567, -72101148, 467290991] 15 14,
  .blocked ![-4386053, 177880906, -2104571, 15624508, -699234071] 15 14,
  .blocked ![-18283877, 342385848, -48842212, 435733268, -4632399031] 16 14,
  .blocked ![-5160926, 109409438, -16136819, 152409360, -364788430] 16 14
]

private def basePoleTransitions0_20 : List LocalCertificate := [
  .blocked ![120492108, -802789774, 54251867, 478054840, 137879877000] 14 17,
  .blocked ![-368470, 54566294, -9760383, 118623056, 3427020538] 16 14,
  .blocked ![-48197481, 315578846, -20680795, -203993828, -55561932279] 17 14,
  .blocked ![-22580523, 69767842, 4686907, -275500108, -31797402789] 17 14,
  .blocked ![219753, -86321006, 15722371, -194671708, -6015609129] 14 16,
  .blocked ![-340129, 6151142, -868431, 7603100, -102286415] 17 14,
  .blocked ![-1003394, 1348197471, -22965919, 536582276, 43051520093] 15 17,
  .blocked ![-647334, 125290879, 9625290, -89578060, 324546211] 15 16,
  .blocked ![14211624, -7091074414, -68818275, -573851000, -167159682016] 17 15,
  .blocked ![-462060, -7408444, 10049673, -120620192, -3338889334] 15 16,
  .blocked ![-5914458, 2802495365, 33518676, 151843996, 64087925909] 15 17,
  .blocked ![-969078, 198283343, 14057430, -127827020, 881080187] 15 17,
  .blocked ![1110314, 88876513, -26482379, 331445916, 10643791751] 16 15,
  .blocked ![-2029786, 412859729, 29524654, -269177716, 1754937597] 15 17,
  .blocked ![-2050864, -277184154, 52626121, -678365384, -23827305572] 17 16
]

private def basePoleTransitions1_0 : List LocalCertificate := [
  .blocked ![-186597430, -3109279, 28051710, -4077200, -13058091230] 0 2,
  .blocked ![63685385, -2123872, -176090970, 1671895, 3843514645] 2 0,
  .blocked ![679268135, 20445008, -518079045, 27540745, 43888355320] 1 0,
  .blocked ![-82509935, -1200338, 40280970, -349270, -2966747545] 0 2,
  .blocked ![-99271415, -7357757, 70692105, -1760830, -14614863655] 0 2,
  .blocked ![305727775, -1669570, -399582650, 7275597, 20092641971] 2 0,
  .blocked ![137028905, 8743665, -315051375, 11983169, 7007762522] 1 0,
  .blocked ![-232714905, -2765835, 212586780, 4175834, 1599667077] 0 2,
  .blocked ![868971115, 2367325, -12203045, 19854262, 44526879611] 2 0,
  .blocked ![194526709, 1387904, -289339160, 6880779, 12268710371] 2 0,
  .blocked ![-65227263, 8868, 77372238, -716423, -2833151175] 0 2,
  .blocked ![-45922813, 556791, 108357689, -1128356, -3559409477] 0 2,
  .blocked ![60364824, -2438550, 29077863, -7489151, -3941144427] 0 1,
  .blocked ![-676401115, -15527797, 521444693, -29927506, -34636976495] 0 1,
  .blocked ![255307041, 1857351, -117660267, 659794, 5711724777] 2 0,
  .blocked ![521325750, -1374685, -604396150, 12276728, 34545330654] 2 0,
  .blocked ![502679610, 13181155, -294572250, 17669428, 33257478214] 2 0,
  .blocked ![-8940365, 57775, 34367640, 1526602, 2699928881] 0 2,
  .blocked ![47178845, -1466050, 14928865, 1192086, 273753733] 0 1,
  .blocked ![173678601, 8996624, -13517185, 7890791, 11474634474] 1 0,
  .blocked ![-133430237, 381562, 175549662, -1632602, -5980652875] 0 2,
  .blocked ![-81233239, -951669, 154680977, -1842518, -7861680551] 0 2,
  .blocked ![-374059747, -9463378, 253605126, -10974082, -20860332569] 0 2,
  .blocked ![-297853505, -11003039, 224830991, -11020422, -23069511565] 0 2
]

private def basePoleTransitions1_1 : List LocalCertificate := [
  .blocked ![13468238, -366925, -4459431, -70588, -567044864] 0 1,
  .blocked ![-252875445, 2057965, 320808125, -5395721, -16761649348] 0 2,
  .blocked ![-21319421, 58841, 26557996, -368782, -1160134663] 0 2,
  .blocked ![361876315, -1468875, -392831645, 8552942, 22885309451] 2 0,
  .blocked ![-120131005, -2475015, 137687700, 29946, -344322127] 0 2,
  .blocked ![17618875, 212213, -6390517, 576226, 902538111] 2 0,
  .blocked ![202405, -14825, 1506910, 73094, 107917307] 0 2,
  .blocked ![-229678522, -211778, 282510437, -3337787, -10632332015] 0 2,
  .blocked ![335545, 762711, 33932041, 438278, -548859115] 0 4,
  .blocked ![-109230113, 204033, 148084243, -1414138, -5282106985] 0 2,
  .blocked ![-398950415, -5874977, 242633713, -8928346, -14391484195] 0 2,
  .blocked ![987814480, 6599839, -663995010, 22451894, 67228994672] 2 0,
  .blocked ![239685935, 8702699, -250651785, 11789119, 14891611102] 1 0,
  .blocked ![-308902500, -4606959, 132738330, -2249644, -12926319312] 0 2,
  .blocked ![514722260, -9080041, 95265000, 12510724, 12282567052] 0 1,
  .blocked ![621020293, 15812944, -564506085, 24530603, 39931613402] 2 0,
  .blocked ![-66273082, -1138954, 24043752, -200167, -2293887440] 0 2,
  .blocked ![-46746634, -1454675, 71686417, -988433, -5257280966] 0 2,
  .blocked ![97717101, 2026980, -58391913, 1827301, 4629114402] 2 0,
  .blocked ![-527765255, -12771614, 406105821, -23011207, -28256731090] 0 1,
  .blocked ![78387884, 1479299, -39542583, 408656, 3451586698] 2 0,
  .blocked ![-12002479, 5581121, -63314015, 4782649, -1949730462] 1 0,
  .blocked ![57279534, -2658429, -128072334, 7007647, 13581092544] 5 0,
  .blocked ![751368718, 29859, -329170679, 17401295, 42069060194] 2 0
]

private def basePoleTransitions1_2 : List LocalCertificate := [
  .blocked ![16536921, 4676625, -134663223, 8796841, 4891939602] 1 0,
  .blocked ![370882365, 7757237, -257601403, 15609261, 18993291050] 1 0,
  .blocked ![-734735208, -3719988, 179037321, -9135572, -26747462226] 0 2,
  .blocked ![28763277, 2298870, -129516591, 8040202, 7467950094] 1 0,
  .blocked ![467259340, 11142789, -341369501, 20907377, 23615300630] 1 0,
  .blocked ![-47699134, -591099, -1907467, 153369, -373381598] 0 2,
  .blocked ![49002567, 1228347, -39821394, 2442883, 2699483424] 1 0,
  .blocked ![398290317, 6365268, -314430245, 12360459, 26365740074] 2 0,
  .blocked ![442090876, -1025891, -414378126, 17514748, 42758775536] 2 0,
  .blocked ![111998972, -5781903, 154883504, 2968996, -4243680476] 0 1,
  .blocked ![480921872, 11976893, -344995746, 12912200, 24679574488] 2 0,
  .blocked ![-180362120, 1133169, 13354964, -5328568, -5756953700] 0 2,
  .blocked ![-41928964, 1337075, -19042437, -1331512, -670510586] 1 0,
  .blocked ![108417421, 2473504, -79604829, 3017131, 5941457738] 2 0,
  .blocked ![409683005, 11400312, -479362213, 13038811, 34591635130] 2 0,
  .blocked ![13407116, 771683, -50345655, 744608, 3488515978] 2 0,
  .blocked ![419174500, 9184219, -274814151, 11362792, 20730305930] 2 0,
  .edge 207 0 13,
  .blocked ![-607269935, -4947033, 326521627, -18527449, -32874056650] 0 2,
  .blocked ![-329776504, 2333604, 235299089, -12648092, -27613908674] 0 2,
  .blocked ![-378303540, -5033392, 180868073, -10536176, -16684192450] 0 2,
  .blocked ![-552042415, -10543533, 226990052, -13726829, -18126905180] 0 2,
  .blocked ![-41313210, -3287953, -129695230, -673888, -3391565394] 2 0,
  .blocked ![-39409495, 1360657, -86022255, 1945857, -3563995494] 1 0
]

private def basePoleTransitions1_3 : List LocalCertificate := [
  .blocked ![-82762600, -684661, 123359670, 3975204, 5378018092] 0 2,
  .blocked ![182183270, -27222397, 268468450, 6146688, -27929494226] 0 1,
  .blocked ![-261895233, -47289136, -1043853085, -19495183, -19566964632] 0 1,
  .blocked ![187684691, 9152378, 213645054, -2157834, 3477550885] 1 0,
  .blocked ![32273807, 12791499, 175674389, -251516, 13157654983] 1 0,
  .blocked ![122990059, -990620, -10972467, -5970441, -700099582] 4 0,
  .edge 186 0 20,
  .blocked ![1057711, -63410, -220182, -13386, -109147183] 0 1,
  .blocked ![127743329, -21701911, 133891465, -16260935, 12816370314] 0 1,
  .blocked ![350923591, 7016189, -256024916, -13144238, -14320601707] 2 0,
  .blocked ![-619619243, -12355719, -1676371721, -12919444, -12878621251] 2 0,
  .blocked ![31815253, -99075, -16328739, -1539507, -751875374] 2 0,
  .blocked ![-320401065, 16968079, -662913041, 11547711, -16446898778] 1 0,
  .blocked ![-262893731, -5260121, 449842792, 14226990, 15355128575] 0 2,
  .blocked ![305046064, -6178330, -107611247, -17234561, -3322767157] 4 0,
  .blocked ![-279119207, -33153459, -996016637, -27349588, 5758734257] 4 0,
  .blocked ![2449685, 48921, 1914887, -28916, -33586019] 0 4,
  .blocked ![487039844, -5436070, -46919467, -22596441, -5615366537] 0 1,
  .blocked ![-113199342, -35277853, -575564530, -16967716, -7372879050] 0 1,
  .blocked ![51391803, -219388, -118445278, -3049954, -4668771531] 2 0,
  .blocked ![-70144062, 4571983, -146345834, -1916912, 4679367018] 2 0,
  .blocked ![47612396, 620949, -90456378, -2279760, -3918483796] 2 0,
  .blocked ![-161928530, 18974773, -270846142, -1686468, 13748464514] 1 0,
  .blocked ![-14994623, 359425, 13262276, 469518, 1245153779] 1 0
]

private def basePoleTransitions1_4 : List LocalCertificate := [
  .blocked ![-18433809, -23632366, -512122162, -14610634, -10032431919] 4 0,
  .blocked ![-41007128, -5499131, -150575194, -3778635, -123582367] 4 0,
  .blocked ![85890457, -3199530, 6267346, -1066222, -6680340481] 0 1,
  .blocked ![233343503, -11549530, -42983066, -4640118, -19495993259] 0 1,
  .blocked ![-122859119, -6236301, 125023344, 2813442, 7823273863] 0 1,
  .blocked ![180649610, 17161614, 607129544, 14348551, -1927065323] 0 4,
  .blocked ![-99665983, -1997757, 404397008, 9363094, 10014513691] 0 2,
  .blocked ![-128183135, -4562589, 322835856, 7431774, 10491601123] 0 2,
  .blocked ![162936983, 14412789, 442084664, 10475689, -3015593720] 0 4,
  .blocked ![195828655, -28548341, 244821815, -22210561, 19302274782] 0 1,
  .blocked ![1234466260, 40324483, 114958830, -32124132, -18114319216] 1 0,
  .blocked ![-682077260, 48077937, -1396727780, -18915448, 49223135276] 2 0,
  .blocked ![6040609, -82637, 2377773, -294303, 89018642] 0 1,
  .blocked ![-133770915, 12059969, -246063115, 1222029, 3688366202] 1 0,
  .blocked ![-1681060, -22601407, 427073610, 11793108, -12541698416] 0 2,
  .blocked ![1012574377, 7935700, 257307339, -38662623, 1095605114] 2 0,
  .edge 168 0 19,
  .blocked ![104179992, 590993, 62987767, -1245610, -3096051018] 0 5,
  .blocked ![368423053, 3575860, -17870169, -22409787, 10196119106] 10 0,
  .blocked ![-37710121, 11101535, -83481497, 7021639, -7273259442] 1 0,
  .blocked ![-96540541, 13638395, -125306549, 10133059, -8528210058] 1 0,
  .blocked ![-978532324, -19548330, -326392909, 18993886, 21278859634] 5 0,
  .blocked ![-383111229, 9427115, -229945933, 16498611, -3329862298] 1 0,
  .blocked ![-774001711, -5311365, -318883492, 20409499, 9901129108] 1 0
]

private def basePoleTransitions1_5 : List LocalCertificate := [
  .blocked ![410099168, 34453667, -98347534, -358840, -19380612088] 1 0,
  .blocked ![-297219146, 21358887, -604303634, -7476454, 20522649248] 2 0,
  .blocked ![-222612188, 13926819, -422418998, -5253964, 15081659480] 2 0,
  .blocked ![-86586128, 17027663, -333612326, -3982440, 7489206888] 1 0,
  .edge 166 0 17,
  .blocked ![331876243, 20536425, 27524920, 936233, -16710785452] 1 0,
  .blocked ![130577250, 3798115, 65184850, 2710348, 9450124314] 1 0,
  .edge 148 0 16,
  .edge 146 0 16,
  .blocked ![-49391185, -96730, 323755, -1131198, -2479997369] 0 6,
  .blocked ![-24042903, 15862400, 541765400, 2761367, -439921377] 0 4,
  .blocked ![-16098147, -1534662, -53959398, 529708, 83535015] 4 0,
  .blocked ![-407939, -1850421, -34479863, 136982, -1531382371] 0 1,
  .blocked ![-436854573, 2651586, 54278994, 19182122, 889035729] 0 4,
  .edge 139 0 23,
  .blocked ![-11753943, 1089585, 999891, 236018, 1931894229] 1 0,
  .blocked ![-304371815, 5811120, 338383800, -3430841, -20876799953] 0 4,
  .blocked ![56457945, -1190535, -93802320, 3466544, 7402617807] 4 0,
  .blocked ![186357215, 536805, 1981955, 4254514, 9497610847] 8 0,
  .blocked ![-60357745, 947685, 10703520, 4462726, 2275252553] 1 0,
  .blocked ![1032169765, 2617155, -7208715, 23377042, 52889647981] 11 0,
  .blocked ![-151161315, -399405, 905115, -3508958, -7824318399] 0 11,
  .blocked ![-122968431, 2071968, 60721272, 5543359, 209019639] 0 4,
  .blocked ![-9291557, 2683836, 138360508, 1213697, -2647830043] 0 4
]

private def basePoleTransitions1_6 : List LocalCertificate := [
  .blocked ![-7599523, -265641, -17085955, 218766, 427846981] 4 0,
  .blocked ![-439114593, 4319049, 53811843, 18826454, 3992410719] 1 0,
  .blocked ![-303005850, 14148095, 616497050, -1769056, -20126602458] 0 4,
  .edge 136 0 13,
  .blocked ![13601425, -241630, -5090475, 332734, 463806137] 4 0,
  .blocked ![63167705, 2085480, 5759130, 4923702, 9012703211] 1 0,
  .blocked ![106111045, -1187210, 341705, 3045126, 2838585293] 4 0,
  .blocked ![-1563163, 45350, 50401, -13818, 31251421] 1 0,
  .blocked ![-138177033, 15851258, 531815882, 7696562, -185754339] 0 4,
  .blocked ![-10964229, 2856313, 156867139, 1445398, -3347858301] 0 4,
  .blocked ![-9839567, 510045, -6512441, 225002, 1276877141] 1 0,
  .blocked ![-41531719, 2593220, 4101448, 1179654, 4471320007] 1 0,
  .blocked ![-199520015, 3958995, 263072160, -6011214, -18377855177] 0 4,
  .blocked ![51989465, -6435945, -335849215, -2277278, 7932295921] 4 0,
  .blocked ![-65901655, 476415, 45779435, -2576702, -5586715211] 0 11,
  .blocked ![-80709110, -616470, -3283215, -4009068, -6144034424] 0 9,
  .blocked ![45367109, -9608517, -490532887, -4826630, 9244124725] 4 0,
  .edge 132 0 23,
  .blocked ![157952844, -1341471, -176766054, 8086940, 18381233328] 5 0,
  .blocked ![281213228, -2054073, -50404924, 6646648, 11992299508] 6 0,
  .blocked ![-759674628, -2004459, 57926994, 12731668, -22948291248] 0 10,
  .blocked ![780034340, -7502567, 1601264, 21845236, 23052303492] 6 0,
  .blocked ![-173060964, 1227945, 2434038, -3252092, -5137795176] 0 6,
  .blocked ![-389017728, -2667102, -124041558, 16535917, 948086796] 1 0
]

private def basePoleTransitions1_7 : List LocalCertificate := [
  .edge 130 0 13,
  .blocked ![-11391920, 58803, -17258867, 296766, 1028221874] 5 0,
  .blocked ![-359348976, -4091997, 47486181, 17504468, -11023268142] 0 10,
  .blocked ![52592556, -1293393, -138183192, 7861987, 12674467284] 5 0,
  .blocked ![733403968, -3484989, -278127827, 13799111, 41867654474] 11 0,
  .blocked ![-34612796, 277818, 25969435, -1397742, -3026534830] 0 5,
  .blocked ![614657028, -1122504, -29336403, -278344, 18420909846] 10 0,
  .blocked ![96626192, 382269, 58698743, -3723591, -2283084626] 0 1,
  .edge 128 0 13,
  .blocked ![563884492, -5802789, 30867928, 16507988, 14518939004] 0 1,
  .blocked ![53973316, -427965, -36344282, 2057828, 4393789664] 6 0,
  .blocked ![124182844, -1258030, 661297, 3710112, 3666567606] 6 0,
  .edge 127 0 19,
  .blocked ![489739924, -3806712, -353375087, 18959048, 41671871054] 11 0,
  .blocked ![425570598, 50033395, 1471493650, 16246312, 33755283894] 0 4,
  .blocked ![-124530072, -7259117, -218782298, 361252, -4754291268] 4 0,
  .blocked ![-10455388, -2394187, -44184596, -51672, -2463990020] 0 1,
  .blocked ![-138682904, 1047213, 18363642, 6730044, 1042911796] 0 4,
  .blocked ![70709090, -24548659, 17892358, 12500760, -40503337742] 0 7,
  .blocked ![-61576648, 4162985, 3956626, 534828, 6618263284] 1 0,
  .blocked ![203257635, 15538, 17571202, -8789390, -452503647] 4 0,
  .blocked ![5179789, 4377893, 43898679, -926384, 5699413961] 1 0,
  .blocked ![3477914, -634425, -5999263, -48554, -835769552] 0 1,
  .blocked ![-54027089, 1107190, 6360398, 2157954, 1570122317] 1 0
]

private def basePoleTransitions1_8 : List LocalCertificate := [
  .blocked ![396547229, -6529737, -153950688, -21693654, -5435768725] 4 0,
  .blocked ![-461138513, -29050101, -1420952003, -25109872, -1264871197] 4 0,
  .blocked ![164164954, 3277368, 197399695, -765334, -1012211116] 0 4,
  .blocked ![535207601, -5635893, -69059676, -24914886, -6678758017] 0 1,
  .blocked ![-234724901, 1705023, -3189371, 9873656, 2770364711] 1 0,
  .blocked ![4825003, -2082683, -59353112, -1652138, -1456467779] 4 0,
  .blocked ![-64396282, -2552331, -188057038, -3955208, 1934358886] 4 0,
  .blocked ![2895152, -117945, 939146, -21572, -221176676] 0 1,
  .blocked ![20183471, -1075280, -1625182, -367206, -1687867323] 0 1,
  .blocked ![-31461163, 2186010, 19002386, 1009318, 2925078319] 1 0,
  .blocked ![-39091489, -4503843, -209583088, -4932626, -529804583] 4 0,
  .blocked ![1341431612, 8414981, 354477554, -52246732, 2782810832] 8 0,
  .blocked ![-448977044, 17899863, -1065017276, -38222536, 63573902132] 7 0,
  .blocked ![115123916, -694497, 95139476, -674216, -4172360012] 0 5,
  .blocked ![362361388, 5627369, -57474134, -23133468, 11195906928] 7 0,
  .blocked ![-263418128, -2203359, -44442545, 11741198, -2261826490] 0 8,
  .blocked ![1035187060, 2549790, 453726547, -29712730, -10133321134] 0 1,
  .blocked ![60873524, -850373, 72377786, 942756, -3710592552] 0 7,
  .blocked ![-280331815, -8122642, -138301470, -5821517, -20282102171] 0 2,
  .blocked ![249978715, 7461961, -187831365, 10048991, 16176226778] 2 0,
  .edge 109 0 22,
  .blocked ![-15698005, -6442222, 62792775, 99418, -9407737661] 0 2,
  .blocked ![-255288019, -7623808, 196602120, -10337069, -16490446901] 0 2,
  .blocked ![47393297, 1379000, 9640038, -116373, 1352888005] 2 0
]

private def basePoleTransitions1_9 : List LocalCertificate := [
  .blocked ![30899321, 2964158, -9128988, 494677, 5093836909] 2 0,
  .blocked ![-155998731, -4657236, 118307883, -6235951, -10009056762] 0 2,
  .blocked ![-9766490, -303227, 7438266, -391177, -648420985] 0 2,
  .blocked ![-6189839, -1426811, 8046543, -329246, -2719381483] 0 2,
  .blocked ![-61543719, -1883504, 112228760, -3504185, -3577515889] 0 2,
  .blocked ![108310371, 3184254, -55910946, -6508415, -8683521033] 2 0,
  .blocked ![-255953079, -1928722, -190923138, -5705153, -10936857531] 2 0,
  .blocked ![-138838911, -4195215, 194749653, -2674675, -1889284434] 0 2,
  .blocked ![235132245, 4759529, -157388371, 9728439, 12041638856] 2 0,
  .blocked ![81803523, -1875267, 204858129, 11211758, 17501901159] 0 2,
  .blocked ![-88649715, -2767104, 220288488, -10295885, -11355566133] 0 2,
  .blocked ![-273788793, -5934304, 226958424, -11917031, -14283202047] 0 2,
  .blocked ![70876896, 1072173, 21807177, -447593, 3860304] 0 3,
  .blocked ![-478171821, -10105047, 351384621, -18839912, -22882450107] 0 2,
  .blocked ![-441757977, -13113893, 228470945, -16143161, -29221364920] 0 2,
  .edge 102 0 21,
  .blocked ![-104633891, 5558174, -152819487, -2783210, 4297335557] 2 0,
  .blocked ![-71014952, -2099903, 17913606, -3994088, -7376558512] 0 2,
  .blocked ![59021065, 2647398, -51908227, 2264318, 5063386897] 2 0,
  .blocked ![4565659, -210350, 13020087, 660730, 882836915] 0 2,
  .blocked ![-681988139, -20263436, 394215501, -21835979, -39202554232] 0 2,
  .blocked ![-241363412, -9139945, 171997518, -9057293, -18522814573] 0 2,
  .blocked ![51878867, -2918761, 43605717, -1350850, -7550646593] 0 2,
  .blocked ![-129917467, -5554291, 103050843, -5303746, -11468743019] 0 2
]

private def basePoleTransitions1_10 : List LocalCertificate := [
  .blocked ![-175419333, -5252627, 194072753, 1274395, 3112688264] 0 2,
  .blocked ![357398595, 5691589, -67381111, 12469849, 17273233046] 2 0,
  .blocked ![50282499, -2121739, 181862121, 10542870, 16205302503] 0 2,
  .blocked ![34016835, -149003, 38809897, 3264002, 4899762883] 9 0,
  .blocked ![647597613, 12455483, -262364697, 16152276, 21200211195] 2 0,
  .blocked ![-408704215, -12261721, 394899765, -17800451, -25908500558] 0 2,
  .blocked ![151665540, 4426563, -1417650, -2956732, -545443056] 2 0,
  .blocked ![-138036530, 7479004, -203330205, -3682111, 5871554402] 2 0,
  .blocked ![-15167770, -453703, 13068120, -556018, -850387244] 0 2,
  .blocked ![48659045, 951443, -32284395, 2017333, 2444861314] 2 0,
  .blocked ![2434340, -1450417, 27030510, 795148, -719410496] 0 2,
  .blocked ![-69172047, -2090388, 84592443, -4182667, -5628040806] 0 2,
  .blocked ![-260852021, -6404141, 210844062, -11075920, -14746818184] 0 2,
  .blocked ![40053850, 345637, 14266317, -324851, -528641134] 0 3,
  .blocked ![-46958213, -1110056, 34824933, -1857901, -2467213546] 0 2,
  .blocked ![41869893, 1351809, -152743227, 9222185, 10515134010] 2 0,
  .blocked ![312552963, 6380057, -215156851, 13011849, 16042160474] 2 0,
  .blocked ![-362095890, -6085197, -76328889, 4576319, 3396199494] 3 0,
  .blocked ![144177927, 2937759, -97927557, 5922439, 7310829414] 2 0,
  .blocked ![131973042, 2556999, -56715477, 3434099, 4469306574] 2 0,
  .blocked ![366369556, 10901719, -248458314, 9002836, 15836511248] 2 0,
  .blocked ![-64974523, 3684279, -100456889, -1700333, 2969973854] 2 0,
  .blocked ![-175142740, 9308801, -254775846, -4571860, 7365525808] 2 0,
  .blocked ![29150864, 1663859, -40258374, 701624, 2079311416] 2 0
]

private def basePoleTransitions1_11 : List LocalCertificate := [
  .blocked ![-500654833, -9503362, 200755347, -12402223, -16092436574] 0 2,
  .blocked ![567012153, 10938655, -231883925, 14042783, 18406083958] 2 0,
  .blocked ![66671929, 1828275, 180151225, -914459, 5727577182] 0 2,
  .blocked ![453277940, 13252409, -58688070, -13197756, -9856560008] 2 0,
  .blocked ![-118516625, 10733882, -225382635, -3467828, 10999268591] 2 0,
  .blocked ![-9054895, -284146, 31454955, 428349, 1348212622] 0 2,
  .blocked ![43508355, -8555503, 51434915, 2954007, -11028057574] 0 2,
  .blocked ![402740, -371827, 6451410, 175188, -236291576] 0 2,
  .blocked ![920008103, 26406116, 648497145, -22612197, 9178318402] 2 0,
  .blocked ![2304004, 20082443, 142021110, -7323281, 30520160591] 8 0,
  .blocked ![110071921, -630809, 51003465, -1329432, -4676539147] 0 5,
  .edge 97 0 12,
  .blocked ![327822681, 9729641, -268899155, -10776635, -15738096674] 2 0,
  .blocked ![-356407407, 2807393, -877693915, 306075, -11562330172] 2 0,
  .blocked ![-368068479, -7354703, -10097115, 9056944, 10024215981] 0 2,
  .blocked ![16015599, 1101407, -67862725, -1060173, -2109973726] 2 0,
  .blocked ![-985881201, -13265249, -589496565, 18774238, 13066833609] 4 0,
  .blocked ![350728552, 10562393, -526264090, -12827224, -25908190640] 2 0,
  .blocked ![-155594864, 11792489, -311492370, -3715187, 10957450145] 2 0,
  .blocked ![-86874808, 4693321, -111384090, -995020, 6179519788] 2 0,
  .blocked ![21846376, 4020617, -143989370, -2718408, -1723222752] 2 0,
  .edge 94 0 18,
  .blocked ![221966664, 9307560, -419801480, -9615151, -16481959091] 2 0,
  .blocked ![300477950, 8737673, 34968960, -8347002, -3725325116] 2 0
]

private def basePoleTransitions1_12 : List LocalCertificate := [
  .blocked ![-336936615, 24620591, -680740255, -7711599, 22341050138] 2 0,
  .blocked ![-30835780, -5346511, 79352130, 3063684, -1966014368] 0 2,
  .blocked ![-869530, 1705499, -32361420, -834306, 924170212] 2 0,
  .blocked ![-938186821, -5662288, -512151315, 15338811, 23040924070] 5 0,
  .blocked ![953669133, 15471325, 339513265, -20410827, -18293925902] 0 5,
  .blocked ![206497736, -16638995, 446091230, 5494896, -14510007144] 0 2,
  .blocked ![-384230519, -11132560, -190352200, -7966761, -27804072257] 0 8,
  .blocked ![149795964, 4340289, 74053626, 3122908, 10860739392] 8 0,
  .blocked ![61558709, 1776046, 30459753, 1278902, 4443260893] 8 0,
  .blocked ![-399059748, -11727609, -28405866, -26592884, -51578557944] 0 9,
  .blocked ![-88270685, 5566274, -3688673, -4551286, 5809211739] 3 0,
  .edge 75 0 14,
  .blocked ![-311799537, -8862528, -329954712, 12523793, 969067689] 4 0,
  .blocked ![-14935817, -8853712, -48905736, 2510905, -13723701343] 0 8,
  .blocked ![-14710485, 679311, -11257539, 342062, 1838524023] 5 0,
  .edge 72 0 12,
  .blocked ![-16909059, -338448, -163418472, 16425955, 19566764523] 5 0,
  .blocked ![404874459, 4290768, 163908584, 10886789, 18127929725] 8 0,
  .blocked ![-160553253, -1726851, -89916015, -1630682, -3954186273] 3 0,
  .blocked ![424385013, 4350891, 27626487, 26955986, 37716775521] 5 0,
  .blocked ![164604597, 1842504, 163051728, -5968541, -5144851101] 0 4,
  .blocked ![486903868, 14344757, -1756222, 36387068, 67815513904] 9 0,
  .blocked ![337427401, -1883002, 109696509, 10901662, 6912146801] 0 3,
  .edge 71 0 17
]

private def basePoleTransitions1_13 : List LocalCertificate := [
  .blocked ![29824009, 648590, 2050477, 1950270, 3373935825] 9 0,
  .edge 70 0 17,
  .blocked ![527913609, 5471583, 92662843, 27246722, 39350585461] 8 0,
  .blocked ![-186846804, -5096631, -417045174, 31236716, 29990360688] 5 0,
  .blocked ![368693276, -4888274, 105908153, 12859975, 3302583294] 0 3,
  .blocked ![-173673900, 1092711, -107936634, -26588, 3502598448] 3 0,
  .blocked ![141949284, -2565957, 7962006, 8360428, 4130843808] 0 3,
  .blocked ![61290864, 32367, 58145685, -2074199, -2983585830] 0 5,
  .blocked ![-180660408, -2112981, -268186737, 16170959, 17229212934] 5 0,
  .blocked ![-48561676, 550831, -18412186, -1230156, -46115568] 3 0,
  .blocked ![-977538268, -27932495, -883845350, 22966708, -17158217704] 4 0,
  .blocked ![16035731, -18709010, -86561175, 6754664, -27626113457] 0 7,
  .blocked ![-81432992, 1418951, -53877870, 519532, 4024618748] 5 0,
  .blocked ![120614036, -16837631, 2104970, 4713204, -27416681976] 0 7,
  .blocked ![51011737, 7320611, 77035305, -3379892, 9431921585] 8 0,
  .blocked ![-1029353757, -11334669, -835375345, 17457772, 8254571123] 4 0,
  .blocked ![-146464184, 4805321, -85023770, 96084, 10519316172] 7 0,
  .blocked ![-930211276, 3699847, -681401890, 10588716, 27760345920] 5 0,
  .blocked ![-99929855, -5868604, -204737090, -1813497, -7802346451] 2 1,
  .edge 61 1 22,
  .blocked ![-104757670, 1018403, 457235010, 20731464, 37128060202] 1 2,
  .blocked ![1074407870, -12206251, 132881170, 25631352, 34708683286] 6 1,
  .blocked ![-158752361, -28700320, -633860150, -11825271, -11863218949] 4 1,
  .blocked ![113199847, 5576512, 131536698, -1327383, 2068738235] 1 4
]

private def basePoleTransitions1_14 : List LocalCertificate := [
  .blocked ![-30807891, 9442352, 245931598, -1475517, 4942798761] 1 2,
  .blocked ![590356924, -5019878, -47992797, -29276811, -3848563027] 3 1,
  .blocked ![-576056660, 8532067, 469093328, -36760161, 11331290465] 3 1,
  .blocked ![296196376, -3309323, -115965537, -473256, -3579479278] 2 1,
  .blocked ![152945071, -12633754, -30903890, -7201971, 12535011803] 4 1,
  .blocked ![134029709, 4285666, -61355134, -8884785, -12190532807] 1 5,
  .blocked ![-724362557, -4885426, -449816954, -16212399, -31965555673] 1 8,
  .blocked ![176492116, -1515090, -64817073, -10499983, -5249693135] 2 1,
  .blocked ![-759379670, 7671632, -353714878, -7049057, -38927284209] 1 11,
  .blocked ![170419642, -2016518, 241186291, 14940432, 24470258336] 11 1,
  .blocked ![91586254, -1881982, -31189733, -5265081, -1070575141] 3 1,
  .blocked ![-323051633, -21218434, -375996566, -22034241, -6194939707] 3 1,
  .blocked ![194808043, 2884434, 53823016, -1159419, 188181107] 2 1,
  .blocked ![536672492, -4830202, -74633053, -21817839, -4054853231] 2 1,
  .blocked ![-69817086, -39337649, -704243490, -17532188, -4483962530] 4 1,
  .blocked ![89178046, -607851, -364958146, -16830480, -29969251378] 2 1,
  .blocked ![-762050038, 16630067, 124733134, -18829008, -19411296878] 1 4,
  .blocked ![81199182, -784727, -338055246, -15503012, -27450199118] 2 1,
  .blocked ![-236506930, 2783753, -2929262, -6763428, -6181836686] 1 4,
  .blocked ![4998196, -50675, -16107307, -707112, -1279620886] 2 1,
  .blocked ![-23898326, -28777974, -621814561, -17812161, -12283491493] 3 1,
  .blocked ![-286512202, -27137269, -537914036, -19996035, -9509012453] 3 1,
  .blocked ![208937960, -4195091, -129631769, -22008, -3459699182] 2 1,
  .blocked ![576089864, -6650821, -250453559, 2932608, -7408775162] 2 1
]

private def basePoleTransitions1_15 : List LocalCertificate := [
  .edge 42 1 15,
  .blocked ![418104980, 17137012, 391520902, 20489813, 12389003481] 1 3,
  .blocked ![93916146, -2909606, 209802459, 14553480, 23113230312] 11 1,
  .blocked ![98411570, -1252262, 187453723, 12605012, 18815524644] 1 2,
  .blocked ![379216734, 17716870, 315914085, 15383661, 4698156945] 1 3,
  .edge 29 1 14,
  .blocked ![507942824, 20436617, 160530306, -20430882, -19693761968] 1 5,
  .blocked ![-1358068152, 18892351, -72832054, -32680518, -41610388680] 1 6,
  .blocked ![695375306, -5848933, 168221232, -26703102, 13721230828] 10 1,
  .blocked ![-908371450, 10572291, -43737278, -24592970, -25543202488] 1 6,
  .blocked ![504691156, -5723135, 33355473, 10604088, 13799830514] 6 1,
  .blocked ![608245949, 4653746, 162030669, -23723136, 252214102] 2 1,
  .blocked ![-650003781, -11329529, 14267594, -42622764, 2671800336] 3 1,
  .blocked ![115151156, 1244139, 19968521, -608100, -120276854] 2 1,
  .blocked ![210076264, -598139, 120992379, -31778748, 1107667598] 3 1,
  .edge 23 1 16,
  .blocked ![-347446337, 16105298, -45815460, 6567902, -23143394936] 1 11,
  .blocked ![-465109460, -7702338, -93629681, 5634726, 3917707226] 1 2,
  .blocked ![-569336922, 5447402, -98191657, 8502554, -12945783094] 1 10,
  .blocked ![-487753529, -4926396, -94710119, 6249048, 350518262] 1 2,
  .blocked ![195468958, 34985767, 103103468, -8878022, -40196293116] 1 6,
  .blocked ![-1149405838, 11447571, -50688542, -33674882, -30181066456] 1 2,
  .blocked ![-332693348, 7483595, -4003429, -11396184, -13854017242] 1 6,
  .blocked ![-324837932, 3827865, -12809191, -9751336, -9256937918] 1 6
]

private def basePoleTransitions1_16 : List LocalCertificate := [
  .blocked ![-1195597264, -15760481, -123507959, -24086964, 2564289658] 3 1,
  .edge 22 1 18,
  .blocked ![-101662286, -18309969, -404810690, -7540748, -7598901810] 4 1,
  .blocked ![223360166, 11070485, 265837614, -2407032, 4506509206] 1 4,
  .blocked ![462374762, 48649427, 1537737934, 6640272, 50139682162] 1 2,
  .blocked ![48445778, -411529, -2491884, -2352426, -198335336] 4 1,
  .edge 19 1 21,
  .blocked ![120258198, -1311171, -135902506, -4580424, -9106096842] 2 1,
  .blocked ![2337860, 486026, 10698459, 215685, 201903661] 1 4,
  .blocked ![207143018, 37384811, 825502084, 15426345, 15448509727] 1 4,
  .blocked ![-11396842, -546463, -12858057, 131130, -200755952] 4 1,
  .blocked ![-129798652, 1113890, 11736745, 6253635, 867420451] 1 4,
  .blocked ![-119552868, 2615246, 40359847, 6846241, 1158161713] 1 4,
  .blocked ![7311160, 29993372, 280375182, 23445953, -12355205939] 1 4,
  .blocked ![-559806916, -11185762, -30807985, 13512726, 14969098474] 5 1,
  .blocked ![-292574500, 2592494, 63053879, 13740861, 4385521597] 1 2,
  .blocked ![-243764284, 4543586, 74893169, 13334955, 2682813163] 1 4,
  .blocked ![8166118, 9512837, 204502130, 5839124, 3972209170] 1 4,
  .blocked ![13728806, 3427685, 63035026, 1781112, 596501638] 1 4,
  .blocked ![-264492154, 4551221, 362885362, 10827216, 22672210846] 1 2,
  .blocked ![-242658490, 2703317, 300032722, 8991948, 20088089866] 1 2,
  .blocked ![13481834, 18513203, 400367782, 11435835, 7916979961] 1 4,
  .blocked ![162035360, 10687056, 78793576, 1984499, -7367632497] 1 4,
  .blocked ![-36050594, -225983, -9527568, 1404198, -74893372] 1 8
]

private def basePoleTransitions1_17 : List LocalCertificate := [
  .edge 11 1 22,
  .blocked ![-673220068, -16722082, -162534693, 14773230, 12815397442] 5 1,
  .blocked ![-527622446, 4089703, -148545312, 27325482, -9506142148] 1 10,
  .blocked ![-803222822, -6253793, -210778377, 30169980, -282965842] 1 2,
  .blocked ![-273210356, -10412410, -61498173, 2674574, 9323525650] 5 1,
  .edge 10 1 18,
  .blocked ![-133649996, -12112025, -341718950, -4393246, -10318136984] 3 1,
  .blocked ![131059626, 6989621, 202257734, 146436, 5764752330] 1 3,
  .blocked ![-65727338, 3566323, 69317654, -1797660, -281887954] 1 4,
  .blocked ![493606178, -4205121, -67994334, -25443632, -5481198214] 3 1,
  .blocked ![-930891730, 10986677, -3422654, -26966208, -23882507618] 1 4,
  .blocked ![167525074, -1894595, -2941708, 2827512, 3373230686] 4 1,
  .blocked ![-24598707, -34492, -3244468, 1060173, 55777395] 1 3,
  .blocked ![9596999, -20511130, -508409990, -499281, -10019134859] 4 1,
  .blocked ![8512606, 1964301, 49604779, -358734, 931680080] 1 4,
  .blocked ![410611784, -3638803, -50499797, -17714436, -2983939082] 4 1,
  .blocked ![-189923191, 3100998, 66467592, 11052589, 3429887999] 1 3,
  .blocked ![534693687, 8880174, 380617802, 16067951, 21362704997] 1 3,
  .blocked ![-215464312, -2105754, -105899185, -2529078, -6014532842] 1 8,
  .blocked ![-325964018, 2947974, 37534293, 12608060, 1704711532] 1 4,
  .blocked ![239211283, -2562474, -40410806, -10321797, -1953952087] 4 1,
  .blocked ![-13851938, 24053213, 652426502, 21093992, 21472756726] 1 3,
  .blocked ![486636818, -5208481, 15123862, 14117352, 12754140466] 4 1,
  .blocked ![-117598186, 2522015, 30848272, -2275488, -1928094494] 1 4
]

private def basePoleTransitions1_18 : List LocalCertificate := [
  .blocked ![-106300174, 1250630, -220337, -2982252, -2682868676] 1 4,
  .blocked ![223420304, -20403559, -484981601, -9715596, -10597620938] 4 1,
  .blocked ![318058646, 9484302, 361876177, 20816492, 20108809116] 1 3,
  .blocked ![-653436268, -4099357, -172697278, 25451962, -1353520264] 1 3,
  .blocked ![1065521548, -10826891, 47507182, 30932822, 28216563976] 6 1,
  .blocked ![-180879596, 1260240, -15787583, -2861418, -3931910434] 1 6,
  .blocked ![154003744, -1869355, 2795647, 5730412, 4530518406] 5 1,
  .blocked ![466820944, 3393951, 129597289, -20107956, 275818682] 3 1,
  .blocked ![-550022444, -116778, -100798253, 7633662, -6090949774] 1 8,
  .blocked ![-22688112, 232639, -983463, -667348, -603936934] 1 6,
  .blocked ![-11814190, -74321, -3127934, 460000, -24653686] 1 8,
  .blocked ![-342632222, -44639561, -1214761978, -11780568, -33290635774] 4 1,
  .blocked ![47082734, 3200933, 89319475, -115614, 2325527824] 1 4,
  .blocked ![460361974, -3992531, -60372706, -21998064, -4321299250] 4 1,
  .blocked ![-160625570, 122701, -12545941, 6924210, 533690576] 1 4,
  .blocked ![-408876236, 5523738, 105947405, 20707306, 5354477574] 1 4,
  .blocked ![-28052538, 7406101, 193192818, 5575928, 5755566374] 1 4,
  .blocked ![-583625604, -3660842, -154239531, 22730474, -1209739858] 1 8,
  .blocked ![-301169263, -8499882, -470724070, -1224949, -23766936075] 2 8,
  .blocked ![-52091807, -1535318, 36059082, 3864555, 5561536061] 5 2,
  .blocked ![329549561, 3349998, 235610442, 7284027, 15279029029] 8 2,
  .edge 7 2 21,
  .blocked ![-277002520, 3663903, 106267564, -12594467, -1161809497] 3 2,
  .blocked ![-107300282, 1306003, -251390136, -14324472, -23982985006] 2 11
]

private def basePoleTransitions1_19 : List LocalCertificate := [
  .blocked ![-1671061, -47944, -1201866, 42129, -15783653] 4 2,
  .blocked ![100260253, -3080601, -120858474, 6310866, -2742237238] 2 3,
  .blocked ![-178625903, -2826764, -54028686, 1093599, -263943547] 3 2,
  .blocked ![515720252, -6872965, -331011420, 19148715, -8548587251] 2 3,
  .blocked ![-162105927, -4756198, 73254202, 10674355, 14099456821] 5 2,
  .blocked ![419676273, 3571914, 267441706, 9969511, 18206077897] 8 2,
  .blocked ![-1288119, -23366, -172326, 22755, 21741957] 3 2,
  .blocked ![163713426, -2031404, 283410148, 18622021, 28536145333] 9 2,
  .blocked ![662837487, 10116406, 188403894, -3504621, 748414713] 2 3,
  .edge 5 2 20,
  .blocked ![631728722, -407787, 130914520, 20784361, 16977509555] 2 3,
  .blocked ![51576066, -2001851, 220980264, 13738080, 22425589302] 11 2,
  .blocked ![81168322, -1015227, 119675624, 8559908, 12471901642] 6 2,
  .blocked ![1058631054, 2649451, -136646136, 14443809, -7169909793] 2 3,
  .blocked ![127412688, -2205568, 253228752, 17179815, 26117753811] 9 2,
  .blocked ![-640709578, -18531787, -191447568, 25499742, 16126171156] 5 2,
  .blocked ![628757227, -2769285, 19305026, 23047148, 12637145392] 2 3,
  .blocked ![-483579760, -8304223, -98782476, 6209946, 4452755596] 3 2,
  .blocked ![203731258, -2667581, -7985328, 11528754, 6499174220] 2 3,
  .blocked ![728173703, 8262587, 114623418, 379908, -943420256] 2 3,
  .blocked ![-554390355, -9337214, -111775118, 6699478, 4856218828] 3 2,
  .blocked ![-1025399782, -643983, -72993752, -25748642, -13600257676] 3 2,
  .blocked ![-121026542, -3470713, -89984560, 2949194, -1385146340] 4 2,
  .blocked ![-264561338, -15002547, -767414240, 6450661, -34462798665] 2 8
]

private def basePoleTransitions1_20 : List LocalCertificate := [
  .blocked ![-488813786, -9523427, -17546160, 11909196, 13457398154] 5 2,
  .edge 3 2 20,
  .blocked ![-727628678, -20462765, -509934720, 17730765, -6616615261] 4 2,
  .blocked ![-648349248, -12770336, -33948880, 15796103, 17261480147] 5 2,
  .edge 2 2 15,
  .blocked ![-1320838382, -29316857, -323185200, 32182026, 21173957852] 5 2,
  .blocked ![-232328971, -6646109, -202419386, 4631539, -5102683513] 3 8,
  .blocked ![319420815, 874308, 116937934, 9430003, 10532134693] 6 3,
  .blocked ![-198973502, -2461459, -110274360, -2209488, -5744909482] 3 8,
  .blocked ![438496310, -5725061, 25295432, 26185304, 17405622354] 5 3,
  .blocked ![277269251, 11267314, 306711246, -11904549, 4670145313] 3 4,
  .blocked ![-475566147, -5096574, -248206910, -6784643, -14065636577] 3 8,
  .blocked ![-812833798, 1121713, -232222328, -30394688, -28225474114] 3 6,
  .blocked ![-290537828, 6236843, 30956692, -22021418, -12572496204] 3 5,
  .blocked ![793260622, 24532169, 727064720, -19331212, 16639551322] 8 4
]
private def baseTransitions0 : Array (List LocalCertificate) := #[
  (basePoleTransitions0_0 ++ basePoleTransitions0_1 ++ basePoleTransitions0_2 ++ basePoleTransitions0_3 ++ basePoleTransitions0_4 ++ basePoleTransitions0_5 ++ basePoleTransitions0_6 ++ basePoleTransitions0_7 ++ basePoleTransitions0_8 ++ basePoleTransitions0_9 ++ basePoleTransitions0_10 ++ basePoleTransitions0_11 ++ basePoleTransitions0_12 ++ basePoleTransitions0_13 ++ basePoleTransitions0_14 ++ basePoleTransitions0_15 ++ basePoleTransitions0_16 ++ basePoleTransitions0_17 ++ basePoleTransitions0_18 ++ basePoleTransitions0_19 ++ basePoleTransitions0_20),
  (basePoleTransitions1_0 ++ basePoleTransitions1_1 ++ basePoleTransitions1_2 ++ basePoleTransitions1_3 ++ basePoleTransitions1_4 ++ basePoleTransitions1_5 ++ basePoleTransitions1_6 ++ basePoleTransitions1_7 ++ basePoleTransitions1_8 ++ basePoleTransitions1_9 ++ basePoleTransitions1_10 ++ basePoleTransitions1_11 ++ basePoleTransitions1_12 ++ basePoleTransitions1_13 ++ basePoleTransitions1_14 ++ basePoleTransitions1_15 ++ basePoleTransitions1_16 ++ basePoleTransitions1_17 ++ basePoleTransitions1_18 ++ basePoleTransitions1_19 ++ basePoleTransitions1_20),
  [.edge 95 0 12, .edge 17 1 12, .edge 6 3 20, .edge 4 5 20, .edge 1 15 2],
  [.edge 100 0 15, .edge 20 1 21, .edge 8 3 21, .edge 4 8 15, .edge 1 20 2],
  [.edge 100 0 8, .edge 14 1 4, .edge 6 3 5, .edge 3 15 8, .edge 2 20 5],
  [.edge 108 0 21, .edge 45 1 15, .edge 9 5 21, .edge 6 11 15, .edge 1 20 2],
  [.edge 105 0 9, .edge 45 1 11, .edge 4 5 3, .edge 5 15 11, .edge 2 20 3],
  [.edge 111 0 22, .edge 63 1 22, .edge 9 8 20, .edge 8 11 20, .edge 1 21 2],
  [.edge 112 0 22, .edge 20 1 3, .edge 9 8 11, .edge 7 20 11, .edge 3 21 3],
  [.edge 108 0 5, .edge 49 1 6, .edge 8 11 8, .edge 7 20 8, .edge 5 21 5],
  [.edge 167 0 17, .edge 22 3 6, .edge 18 4 12, .edge 13 5 12, .edge 1 18 1],
  [.edge 173 0 14, .edge 30 3 14, .edge 21 4 21, .edge 16 10 21, .edge 1 22 1],
  [.edge 175 0 21, .edge 32 3 20, .edge 17 4 5, .edge 14 12 20, .edge 13 15 18],
  [.edge 176 0 17, .edge 33 3 17, .edge 18 4 5, .edge 10 12 5, .edge 12 18 15],
  [.edge 184 0 21, .edge 32 3 12, .edge 4 4 1, .edge 15 15 21, .edge 12 20 12],
  [.edge 184 0 15, .edge 35 3 12, .edge 20 4 8, .edge 16 20 22, .edge 14 21 15]
]

private def baseTransitions1 : Array (List LocalCertificate) := #[
  [.edge 182 0 14, .edge 40 3 14, .edge 21 4 10, .edge 11 21 10, .edge 15 22 20],
  [.edge 95 0 1, .edge 43 3 6, .edge 12 5 4, .edge 2 12 1, .edge 18 15 18],
  [.edge 96 0 1, .edge 44 3 6, .edge 13 5 4, .edge 10 12 4, .edge 17 18 15],
  [.edge 194 0 20, .edge 62 3 22, .edge 21 8 22, .edge 20 10 20, .edge 1 21 1],
  [.edge 194 0 10, .edge 8 3 1, .edge 15 8 4, .edge 19 20 10, .edge 3 21 1],
  [.edge 203 0 14, .edge 62 3 8, .edge 16 10 4, .edge 11 21 4, .edge 19 22 8],
  [.edge 209 0 17, .edge 44 4 12, .edge 27 5 17, .edge 10 6 3, .edge 1 18 1],
  [.edge 213 0 23, .edge 46 4 14, .edge 31 6 14, .edge 26 11 23, .edge 1 16 1],
  [.edge 208 0 5, .edge 56 4 23, .edge 36 6 17, .edge 28 13 17, .edge 25 19 23],
  [.edge 212 0 11, .edge 56 4 19, .edge 38 6 21, .edge 26 13 16, .edge 24 23 19],
  [.edge 213 0 11, .edge 57 4 14, .edge 39 6 14, .edge 25 16 13, .edge 23 23 11],
  [.edge 209 0 5, .edge 54 4 12, .edge 33 6 12, .edge 22 17 5, .edge 28 18 19],
  [.edge 210 0 5, .edge 60 4 23, .edge 36 6 13, .edge 24 17 13, .edge 27 19 18],
  [.edge 215 0 16, .edge 64 4 22, .edge 31 10 16, .edge 30 11 22, .edge 1 14 1],
  [.edge 173 0 3, .edge 64 4 11, .edge 40 10 21, .edge 11 14 3, .edge 29 22 11],
  [.edge 215 0 10, .edge 46 4 6, .edge 39 11 23, .edge 23 14 6, .edge 29 16 10]
]

private def baseTransitions2 : Array (List LocalCertificate) := #[
  [.edge 217 0 21, .edge 53 4 6, .edge 14 12 3, .edge 35 15 21, .edge 12 20 3],
  [.edge 176 0 3, .edge 54 4 6, .edge 27 12 6, .edge 13 17 3, .edge 34 18 21],
  [.edge 177 0 3, .edge 67 4 23, .edge 37 12 13, .edge 35 17 20, .edge 33 21 18],
  [.edge 217 0 15, .edge 65 4 14, .edge 15 12 3, .edge 34 20 17, .edge 32 21 15],
  [.edge 178 0 3, .edge 68 4 23, .edge 28 13 6, .edge 24 17 6, .edge 37 19 21],
  [.edge 179 0 3, .edge 69 4 23, .edge 34 13 12, .edge 38 17 23, .edge 36 21 19],
  [.edge 180 0 3, .edge 69 4 17, .edge 41 13 14, .edge 25 21 6, .edge 37 23 17],
  [.edge 181 0 3, .edge 57 4 6, .edge 26 14 6, .edge 41 16 21, .edge 31 23 11],
  [.edge 182 0 3, .edge 59 4 6, .edge 16 14 3, .edge 30 21 10, .edge 41 22 23],
  [.edge 183 0 3, .edge 66 4 12, .edge 38 14 13, .edge 39 21 16, .edge 40 23 22],
  [.edge 218 0 12, .edge 48 5 20, .edge 45 6 20, .edge 43 11 12, .edge 1 15 1],
  [.edge 218 0 11, .edge 53 5 20, .edge 17 6 3, .edge 42 12 11, .edge 44 15 18],
  [.edge 219 0 11, .edge 54 5 17, .edge 18 6 3, .edge 22 12 4, .edge 43 18 15],
  [.edge 238 0 12, .edge 48 5 6, .edge 6 11 1, .edge 5 15 1, .edge 42 20 6],
  [.edge 255 0 23, .edge 31 6 4, .edge 57 11 23, .edge 23 14 4, .edge 47 16 22],
  [.edge 256 0 20, .edge 64 6 10, .edge 59 11 21, .edge 50 14 21, .edge 46 22 16]
]

private def baseTransitions3 : Array (List LocalCertificate) := #[
  [.edge 250 0 12, .edge 45 6 5, .edge 53 11 12, .edge 49 15 21, .edge 42 20 5],
  [.edge 259 0 22, .edge 9 6 1, .edge 58 11 14, .edge 50 20 22, .edge 48 21 15],
  [.edge 259 0 20, .edge 63 6 8, .edge 59 11 14, .edge 47 21 14, .edge 49 22 20],
  [.edge 260 0 23, .edge 65 6 21, .edge 58 12 21, .edge 53 14 15, .edge 52 20 23],
  [.edge 260 0 20, .edge 66 6 21, .edge 57 12 16, .edge 55 14 17, .edge 51 23 20],
  [.edge 250 0 11, .edge 32 6 4, .edge 48 12 11, .edge 51 15 14, .edge 43 20 5],
  [.edge 251 0 11, .edge 33 6 4, .edge 27 12 4, .edge 44 17 5, .edge 55 18 23],
  [.edge 261 0 19, .edge 67 6 21, .edge 60 12 19, .edge 52 17 14, .edge 54 23 18],
  [.edge 254 0 11, .edge 68 6 17, .edge 60 13 17, .edge 25 19 4, .edge 24 23 4],
  [.edge 255 0 11, .edge 39 6 4, .edge 26 14 4, .edge 52 16 12, .edge 46 23 11],
  [.edge 263 0 22, .edge 65 6 12, .edge 49 14 11, .edge 59 20 22, .edge 51 21 12],
  [.edge 263 0 20, .edge 40 6 4, .edge 50 14 11, .edge 47 21 11, .edge 58 22 20],
  [.edge 261 0 12, .edge 68 6 13, .edge 56 17 13, .edge 55 19 12, .edge 28 23 4],
  [.edge 294 0 14, .edge 64 8 14, .edge 63 10 21, .edge 62 11 21, .edge 1 22 1],
  [.edge 268 0 7, .edge 21 8 3, .edge 63 10 11, .edge 61 21 11, .edge 19 22 3],
  [.edge 111 0 1, .edge 50 8 6, .edge 62 11 10, .edge 61 21 10, .edge 7 22 1]
]

private def baseTransitions4 : Array (List LocalCertificate) := #[
  [.edge 294 0 8, .edge 47 10 6, .edge 30 11 4, .edge 61 14 8, .edge 29 22 4],
  [.edge 0 0 13, .edge 58 12 6, .edge 35 14 4, .edge 66 20 23, .edge 51 21 6],
  [.edge 0 0 13, .edge 41 12 4, .edge 67 14 17, .edge 52 21 6, .edge 65 23 20],
  [.edge 0 0 13, .edge 69 12 13, .edge 66 17 14, .edge 55 21 6, .edge 34 23 4],
  [.edge 0 0 12, .edge 60 13 6, .edge 56 17 6, .edge 69 19 21, .edge 36 23 4],
  [.edge 0 0 12, .edge 67 13 12, .edge 38 17 4, .edge 68 21 19, .edge 37 23 4],
  [.edge 135 1 19, .edge 101 2 18, .edge 74 5 18, .edge 71 7 9, .edge 1 17 0],
  [.edge 138 1 19, .edge 106 2 18, .edge 84 5 19, .edge 70 9 7, .edge 1 17 0],
  [.edge 140 1 18, .edge 97 2 3, .edge 76 7 15, .edge 73 8 18, .edge 1 12 0],
  [.edge 140 1 8, .edge 98 2 3, .edge 85 7 15, .edge 74 12 17, .edge 72 18 8],
  [.edge 143 1 8, .edge 101 2 5, .edge 93 7 19, .edge 73 17 12, .edge 70 18 5],
  [.edge 147 1 16, .edge 110 2 22, .edge 82 8 16, .edge 77 9 22, .edge 1 14 0],
  [.edge 150 1 18, .edge 99 2 3, .edge 85 8 18, .edge 78 12 20, .edge 72 15 7],
  [.edge 154 1 16, .edge 110 2 9, .edge 88 8 16, .edge 79 14 20, .edge 75 22 9],
  [.edge 156 1 21, .edge 100 2 3, .edge 90 8 22, .edge 79 15 22, .edge 76 20 12],
  [.edge 160 1 21, .edge 112 2 21, .edge 90 8 15, .edge 77 20 14, .edge 78 22 15]
]

private def baseTransitions5 : Array (List LocalCertificate) := #[
  [.edge 137 1 5, .edge 115 2 23, .edge 86 9 16, .edge 84 13 17, .edge 81 19 23],
  [.edge 161 1 11, .edge 115 2 19, .edge 87 9 16, .edge 83 13 16, .edge 80 23 19],
  [.edge 147 1 8, .edge 116 2 22, .edge 88 9 22, .edge 83 14 23, .edge 75 16 8],
  [.edge 162 1 11, .edge 119 2 19, .edge 87 9 13, .edge 81 16 13, .edge 82 23 14],
  [.edge 138 1 5, .edge 120 2 18, .edge 93 9 18, .edge 80 17 13, .edge 71 19 5],
  [.edge 150 1 8, .edge 114 2 9, .edge 89 12 22, .edge 73 15 7, .edge 76 18 8],
  [.edge 164 1 18, .edge 124 2 23, .edge 91 13 18, .edge 80 16 9, .edge 87 19 23],
  [.edge 152 1 8, .edge 124 2 19, .edge 83 13 9, .edge 81 16 9, .edge 86 23 19],
  [.edge 154 1 8, .edge 116 2 9, .edge 92 14 18, .edge 77 16 8, .edge 82 22 9],
  [.edge 155 1 8, .edge 125 2 20, .edge 92 15 16, .edge 90 18 20, .edge 85 22 12],
  [.edge 165 1 21, .edge 125 2 18, .edge 79 15 8, .edge 89 20 18, .edge 78 22 8],
  [.edge 164 1 13, .edge 126 2 22, .edge 93 16 17, .edge 86 18 13, .edge 92 19 22],
  [.edge 158 1 8, .edge 126 2 19, .edge 89 16 15, .edge 88 18 14, .edge 91 22 19],
  [.edge 159 1 8, .edge 120 2 9, .edge 91 17 16, .edge 84 18 9, .edge 74 19 7],
  [.edge 185 1 17, .edge 101 3 17, .edge 98 5 12, .edge 96 7 12, .edge 1 18 0],
  [.edge 17 1 0, .edge 103 3 9, .edge 99 5 8, .edge 2 12 0, .edge 96 15 18]
]

private def baseTransitions6 : Array (List LocalCertificate) := #[
  [.edge 18 1 0, .edge 104 3 9, .edge 98 5 7, .edge 94 12 7, .edge 95 18 15],
  [.edge 187 1 15, .edge 72 3 2, .edge 99 7 15, .edge 98 8 18, .edge 1 12 0],
  [.edge 190 1 10, .edge 73 3 2, .edge 96 7 5, .edge 94 12 5, .edge 97 18 8],
  [.edge 187 1 7, .edge 76 3 2, .edge 95 8 5, .edge 100 12 20, .edge 97 15 7],
  [.edge 188 1 7, .edge 78 3 2, .edge 4 8 0, .edge 3 15 0, .edge 99 20 12],
  [.edge 185 1 3, .edge 74 5 2, .edge 106 7 9, .edge 94 17 3, .edge 70 18 2],
  [.edge 227 1 22, .edge 113 5 22, .edge 108 9 20, .edge 107 11 20, .edge 1 21 0],
  [.edge 228 1 20, .edge 114 5 18, .edge 95 9 3, .edge 105 12 20, .edge 104 15 18],
  [.edge 229 1 20, .edge 114 5 15, .edge 96 9 3, .edge 106 12 17, .edge 103 18 15],
  [.edge 228 1 12, .edge 117 5 18, .edge 6 9 0, .edge 107 15 21, .edge 103 20 12],
  [.edge 233 1 19, .edge 120 5 19, .edge 101 9 7, .edge 104 17 12, .edge 71 18 2],
  [.edge 237 1 22, .edge 123 5 22, .edge 108 9 11, .edge 102 20 11, .edge 105 21 15],
  [.edge 247 1 22, .edge 9 5 0, .edge 107 11 9, .edge 102 20 9, .edge 5 21 0],
  [.edge 292 1 14, .edge 113 8 21, .edge 111 9 21, .edge 110 11 14, .edge 1 22 0],
  [.edge 292 1 11, .edge 116 8 16, .edge 77 9 2, .edge 109 14 11, .edge 75 22 2],
  [.edge 63 1 0, .edge 113 8 9, .edge 112 11 20, .edge 109 21 9, .edge 7 22 0]
]

private def baseTransitions7 : Array (List LocalCertificate) := #[
  [.edge 160 1 2, .edge 123 8 9, .edge 111 20 11, .edge 79 21 2, .edge 8 22 0],
  [.edge 227 1 5, .edge 111 9 8, .edge 123 11 20, .edge 109 21 8, .edge 102 22 5],
  [.edge 299 1 20, .edge 85 9 2, .edge 117 12 20, .edge 104 15 5, .edge 103 18 5],
  [.edge 230 1 5, .edge 124 9 16, .edge 119 13 16, .edge 81 19 2, .edge 80 23 2],
  [.edge 231 1 5, .edge 88 9 2, .edge 118 14 19, .edge 110 16 8, .edge 82 22 2],
  [.edge 299 1 12, .edge 125 9 22, .edge 122 15 22, .edge 105 18 5, .edge 114 20 12],
  [.edge 300 1 23, .edge 126 9 18, .edge 121 16 18, .edge 116 19 14, .edge 119 22 23],
  [.edge 300 1 22, .edge 124 9 13, .edge 115 16 13, .edge 83 19 2, .edge 118 23 22],
  [.edge 233 1 5, .edge 93 9 2, .edge 121 17 22, .edge 84 18 2, .edge 106 19 5],
  [.edge 301 1 20, .edge 126 9 16, .edge 118 18 16, .edge 122 19 20, .edge 120 22 17],
  [.edge 301 1 19, .edge 125 9 15, .edge 123 18 21, .edge 121 20 19, .edge 117 22 15],
  [.edge 237 1 5, .edge 112 9 8, .edge 113 20 11, .edge 122 21 18, .edge 107 22 5],
  [.edge 0 1 12, .edge 119 13 9, .edge 115 16 9, .edge 87 19 2, .edge 86 23 2],
  [.edge 0 1 12, .edge 122 15 9, .edge 90 18 2, .edge 89 20 2, .edge 117 22 9],
  [.edge 0 1 12, .edge 121 16 9, .edge 118 18 9, .edge 92 19 2, .edge 91 22 2],
  [.edge 211 2 17, .edge 135 4 17, .edge 131 5 13, .edge 129 7 13, .edge 1 19 0]
]

private def baseTransitions8 : Array (List LocalCertificate) := #[
  [.edge 207 2 6, .edge 136 4 9, .edge 134 5 23, .edge 129 11 19, .edge 1 13 0],
  [.edge 208 2 6, .edge 137 4 9, .edge 131 5 7, .edge 127 13 7, .edge 128 19 11],
  [.edge 214 2 19, .edge 145 4 23, .edge 133 7 23, .edge 131 10 19, .edge 1 13 0],
  [.edge 214 2 10, .edge 141 4 8, .edge 129 7 5, .edge 127 13 5, .edge 130 19 10],
  [.edge 216 2 16, .edge 163 4 16, .edge 134 10 13, .edge 133 11 13, .edge 1 23 0],
  [.edge 171 2 3, .edge 145 4 7, .edge 134 10 11, .edge 132 13 11, .edge 130 23 7],
  [.edge 212 2 6, .edge 161 4 9, .edge 133 11 10, .edge 132 13 10, .edge 128 23 5],
  [.edge 211 2 4, .edge 144 5 8, .edge 138 7 9, .edge 127 17 4, .edge 70 19 1],
  [.edge 223 2 23, .edge 161 5 23, .edge 128 9 4, .edge 137 11 19, .edge 1 13 0],
  [.edge 230 2 23, .edge 80 5 1, .edge 129 9 4, .edge 138 13 17, .edge 136 19 11],
  [.edge 233 2 18, .edge 84 5 1, .edge 135 9 7, .edge 137 17 13, .edge 71 19 1],
  [.edge 266 2 16, .edge 149 7 16, .edge 145 8 13, .edge 142 10 13, .edge 1 23 0],
  [.edge 269 2 15, .edge 150 7 15, .edge 73 8 1, .edge 143 12 17, .edge 72 18 1],
  [.edge 273 2 17, .edge 153 7 18, .edge 131 8 4, .edge 144 13 17, .edge 142 19 23],
  [.edge 271 2 16, .edge 152 7 16, .edge 145 8 10, .edge 139 13 10, .edge 141 23 19],
  [.edge 272 2 13, .edge 159 7 19, .edge 74 8 1, .edge 140 17 12, .edge 144 18 19]
]

private def baseTransitions9 : Array (List LocalCertificate) := #[
  [.edge 273 2 13, .edge 159 7 18, .edge 135 8 5, .edge 141 17 13, .edge 143 19 18],
  [.edge 281 2 16, .edge 133 7 4, .edge 142 10 8, .edge 139 13 8, .edge 130 23 4],
  [.edge 291 2 14, .edge 162 8 23, .edge 148 9 10, .edge 147 11 14, .edge 1 16 0],
  [.edge 291 2 11, .edge 82 8 1, .edge 154 9 22, .edge 146 14 11, .edge 75 16 1],
  [.edge 293 2 14, .edge 163 8 23, .edge 146 10 9, .edge 149 11 23, .edge 1 16 0],
  [.edge 266 2 7, .edge 163 8 11, .edge 152 10 13, .edge 139 16 7, .edge 148 23 11],
  [.edge 269 2 7, .edge 85 8 1, .edge 155 12 22, .edge 140 15 7, .edge 76 18 1],
  [.edge 295 2 21, .edge 164 8 19, .edge 158 13 22, .edge 153 16 19, .edge 152 18 23],
  [.edge 271 2 7, .edge 87 8 1, .edge 149 13 10, .edge 142 16 7, .edge 151 23 18],
  [.edge 296 2 17, .edge 164 8 16, .edge 159 13 17, .edge 141 18 7, .edge 151 19 16],
  [.edge 275 2 7, .edge 88 8 1, .edge 158 14 18, .edge 77 16 1, .edge 147 22 9],
  [.edge 297 2 21, .edge 89 8 1, .edge 158 15 16, .edge 157 18 21, .edge 150 22 12],
  [.edge 277 2 7, .edge 165 8 22, .edge 160 15 22, .edge 157 20 22, .edge 78 21 1],
  [.edge 297 2 18, .edge 165 8 20, .edge 160 15 20, .edge 155 21 18, .edge 156 22 20],
  [.edge 298 2 21, .edge 92 8 1, .edge 155 16 15, .edge 154 18 14, .edge 151 22 13],
  [.edge 296 2 13, .edge 93 8 1, .edge 153 17 13, .edge 144 18 7, .edge 143 19 7]
]

private def baseTransitions10 : Array (List LocalCertificate) := #[
  [.edge 112 2 1, .edge 165 8 15, .edge 157 20 15, .edge 79 21 1, .edge 156 22 15],
  [.edge 223 2 5, .edge 134 9 4, .edge 81 11 1, .edge 162 13 16, .edge 136 23 5],
  [.edge 226 2 5, .edge 163 9 10, .edge 83 11 1, .edge 161 16 13, .edge 146 23 8],
  [.edge 216 2 4, .edge 162 10 9, .edge 149 11 8, .edge 132 16 4, .edge 148 23 8],
  [.edge 0 2 12, .edge 91 13 1, .edge 153 16 8, .edge 86 18 1, .edge 151 19 8],
  [.edge 0 2 12, .edge 160 15 8, .edge 157 20 8, .edge 90 21 1, .edge 156 22 8],
  [.edge 211 3 19, .edge 185 4 18, .edge 169 5 19, .edge 167 7 18, .edge 1 17 0],
  [.edge 209 3 6, .edge 185 4 7, .edge 176 5 12, .edge 10 17 0, .edge 166 18 7],
  [.edge 214 3 13, .edge 193 4 17, .edge 170 7 13, .edge 169 10 17, .edge 1 19 0],
  [.edge 211 3 5, .edge 193 4 10, .edge 178 7 13, .edge 168 17 10, .edge 166 19 5],
  [.edge 214 3 7, .edge 200 4 17, .edge 178 10 17, .edge 168 13 7, .edge 171 19 23],
  [.edge 133 3 2, .edge 199 4 16, .edge 180 10 21, .edge 174 13 16, .edge 170 23 19],
  [.edge 215 3 11, .edge 202 4 21, .edge 181 10 23, .edge 174 14 23, .edge 173 16 22],
  [.edge 30 3 0, .edge 203 4 21, .edge 182 10 21, .edge 11 14 0, .edge 172 22 16],
  [.edge 216 3 11, .edge 199 4 13, .edge 181 10 14, .edge 171 16 13, .edge 172 23 14],
  [.edge 217 3 20, .edge 195 4 10, .edge 184 12 20, .edge 177 15 17, .edge 12 21 0]
]

private def baseTransitions11 : Array (List LocalCertificate) := #[
  [.edge 33 3 0, .edge 196 4 10, .edge 167 12 5, .edge 13 17 0, .edge 177 18 21],
  [.edge 34 3 0, .edge 197 4 10, .edge 179 12 13, .edge 175 17 15, .edge 176 21 18],
  [.edge 36 3 0, .edge 200 4 10, .edge 169 13 7, .edge 170 17 10, .edge 179 19 21],
  [.edge 37 3 0, .edge 201 4 10, .edge 177 13 12, .edge 180 17 23, .edge 178 21 19],
  [.edge 38 3 0, .edge 205 4 16, .edge 183 13 14, .edge 171 21 10, .edge 179 23 17],
  [.edge 39 3 0, .edge 206 4 21, .edge 174 14 10, .edge 183 16 21, .edge 172 23 10],
  [.edge 40 3 0, .edge 203 4 10, .edge 16 14 0, .edge 173 21 10, .edge 183 22 23],
  [.edge 41 3 0, .edge 206 4 16, .edge 180 14 13, .edge 181 21 16, .edge 182 23 22],
  [.edge 217 3 12, .edge 204 4 10, .edge 15 15 0, .edge 175 20 12, .edge 14 21 0],
  [.edge 101 3 1, .edge 192 5 10, .edge 167 7 4, .edge 94 17 1, .edge 166 18 4],
  [.edge 267 3 21, .edge 194 7 21, .edge 191 8 15, .edge 188 10 15, .edge 1 20 0],
  [.edge 269 3 18, .edge 99 7 1, .edge 189 8 10, .edge 188 12 20, .edge 97 15 1],
  [.edge 277 3 21, .edge 100 7 1, .edge 191 8 10, .edge 186 15 10, .edge 187 20 12],
  [.edge 279 3 18, .edge 195 7 21, .edge 187 10 8, .edge 191 12 20, .edge 190 15 18],
  [.edge 279 3 15, .edge 196 7 17, .edge 98 10 1, .edge 192 12 17, .edge 189 18 15],
  [.edge 287 3 21, .edge 204 7 21, .edge 188 10 8, .edge 186 15 8, .edge 189 20 12]
]

private def baseTransitions12 : Array (List LocalCertificate) := #[
  [.edge 288 3 21, .edge 196 7 12, .edge 185 10 5, .edge 190 17 12, .edge 193 18 19],
  [.edge 282 3 13, .edge 200 7 13, .edge 169 10 4, .edge 168 17 4, .edge 192 19 18],
  [.edge 267 3 7, .edge 204 8 15, .edge 20 10 0, .edge 19 20 0, .edge 186 21 7],
  [.edge 302 3 18, .edge 175 10 4, .edge 204 12 20, .edge 197 15 17, .edge 189 21 7],
  [.edge 303 3 21, .edge 176 10 4, .edge 192 12 7, .edge 190 17 7, .edge 197 18 21],
  [.edge 303 3 18, .edge 177 10 4, .edge 201 12 13, .edge 195 17 15, .edge 196 21 18],
  [.edge 280 3 7, .edge 205 10 23, .edge 202 13 14, .edge 201 16 17, .edge 199 21 23],
  [.edge 281 3 7, .edge 205 10 21, .edge 174 13 4, .edge 171 16 4, .edge 198 23 21],
  [.edge 282 3 7, .edge 178 10 4, .edge 193 13 7, .edge 170 17 4, .edge 201 19 21],
  [.edge 283 3 7, .edge 179 10 4, .edge 197 13 12, .edge 198 17 16, .edge 200 21 19],
  [.edge 284 3 7, .edge 206 10 23, .edge 198 14 13, .edge 203 16 22, .edge 172 21 4],
  [.edge 285 3 7, .edge 182 10 4, .edge 21 14 0, .edge 173 21 4, .edge 202 22 16],
  [.edge 287 3 7, .edge 184 10 4, .edge 194 15 8, .edge 195 20 12, .edge 191 21 7],
  [.edge 0 3 12, .edge 206 13 14, .edge 180 16 4, .edge 199 21 10, .edge 198 23 10],
  [.edge 0 3 12, .edge 205 14 13, .edge 183 16 4, .edge 181 21 4, .edge 202 23 10],
  [.edge 220 4 19, .edge 212 5 23, .edge 128 6 2, .edge 208 11 19, .edge 1 13 0]
]

private def baseTransitions13 : Array (List LocalCertificate) := #[
  [.edge 220 4 11, .edge 24 5 0, .edge 129 6 2, .edge 210 13 17, .edge 207 19 11],
  [.edge 221 4 11, .edge 27 5 0, .edge 167 6 3, .edge 22 17 0, .edge 210 18 19],
  [.edge 222 4 11, .edge 28 5 0, .edge 211 6 7, .edge 208 17 13, .edge 209 19 18],
  [.edge 135 4 2, .edge 169 5 3, .edge 210 7 6, .edge 127 17 2, .edge 166 19 3],
  [.edge 254 4 19, .edge 134 6 2, .edge 25 11 0, .edge 213 13 16, .edge 207 23 5],
  [.edge 255 4 14, .edge 216 6 10, .edge 26 11 0, .edge 212 16 13, .edge 23 23 0],
  [.edge 282 4 17, .edge 170 7 3, .edge 131 10 2, .edge 168 13 3, .edge 130 19 2],
  [.edge 293 4 8, .edge 31 10 0, .edge 172 11 3, .edge 216 14 23, .edge 29 16 0],
  [.edge 163 4 2, .edge 213 10 6, .edge 174 11 3, .edge 132 16 2, .edge 215 23 14],
  [.edge 0 4 13, .edge 184 12 3, .edge 35 15 0, .edge 175 20 3, .edge 32 21 0],
  [.edge 250 5 20, .edge 238 6 20, .edge 43 11 0, .edge 42 12 0, .edge 219 15 18],
  [.edge 251 5 17, .edge 239 6 19, .edge 44 11 0, .edge 221 12 17, .edge 218 18 15],
  [.edge 254 5 23, .edge 241 6 23, .edge 208 11 4, .edge 222 13 17, .edge 207 19 4],
  [.edge 251 5 12, .edge 244 6 19, .edge 209 11 4, .edge 219 17 12, .edge 222 18 19],
  [.edge 252 5 12, .edge 244 6 18, .edge 210 11 4, .edge 220 17 13, .edge 221 19 18],
  [.edge 161 5 2, .edge 241 9 19, .edge 230 11 19, .edge 226 13 16, .edge 136 23 2]
]

private def baseTransitions14 : Array (List LocalCertificate) := #[
  [.edge 291 5 8, .edge 242 9 23, .edge 231 11 22, .edge 226 14 23, .edge 225 16 22],
  [.edge 292 5 8, .edge 243 9 23, .edge 231 11 16, .edge 227 14 21, .edge 224 22 16],
  [.edge 162 5 2, .edge 242 9 14, .edge 232 11 22, .edge 223 16 13, .edge 224 23 14],
  [.edge 113 5 1, .edge 247 9 20, .edge 237 11 20, .edge 225 21 14, .edge 102 22 1],
  [.edge 299 5 18, .edge 238 9 11, .edge 105 12 1, .edge 229 15 18, .edge 103 20 1],
  [.edge 299 5 15, .edge 248 9 19, .edge 234 12 19, .edge 228 18 15, .edge 104 20 1],
  [.edge 115 5 1, .edge 241 9 11, .edge 236 13 22, .edge 223 19 11, .edge 137 23 2],
  [.edge 116 5 1, .edge 249 9 23, .edge 232 14 23, .edge 225 16 11, .edge 224 22 11],
  [.edge 300 5 19, .edge 249 9 14, .edge 236 16 19, .edge 226 22 11, .edge 231 23 14],
  [.edge 120 5 1, .edge 244 9 11, .edge 234 17 20, .edge 138 18 2, .edge 106 19 1],
  [.edge 301 5 22, .edge 248 9 12, .edge 235 18 22, .edge 229 19 12, .edge 233 20 17],
  [.edge 301 5 18, .edge 245 9 11, .edge 237 19 21, .edge 236 20 23, .edge 234 22 18],
  [.edge 300 5 16, .edge 246 9 11, .edge 232 19 16, .edge 230 22 13, .edge 235 23 20],
  [.edge 123 5 1, .edge 247 9 11, .edge 227 20 11, .edge 235 21 19, .edge 107 22 1],
  [.edge 250 5 6, .edge 228 11 9, .edge 45 12 0, .edge 240 15 19, .edge 218 20 6],
  [.edge 304 5 17, .edge 248 11 20, .edge 244 12 17, .edge 240 18 20, .edge 219 19 6]
]

private def baseTransitions15 : Array (List LocalCertificate) := #[
  [.edge 253 5 6, .edge 248 11 18, .edge 245 12 22, .edge 238 19 15, .edge 239 20 18],
  [.edge 254 5 6, .edge 230 11 9, .edge 246 13 22, .edge 223 19 9, .edge 220 23 6],
  [.edge 255 5 6, .edge 249 11 22, .edge 226 14 9, .edge 243 16 22, .edge 224 23 9],
  [.edge 305 5 20, .edge 249 11 16, .edge 246 14 19, .edge 242 22 16, .edge 225 23 9],
  [.edge 304 5 12, .edge 233 11 9, .edge 239 17 12, .edge 222 18 6, .edge 221 19 6],
  [.edge 306 5 23, .edge 235 11 9, .edge 247 19 21, .edge 246 20 23, .edge 240 22 12],
  [.edge 306 5 20, .edge 236 11 9, .edge 243 19 14, .edge 241 22 13, .edge 245 23 20],
  [.edge 259 5 6, .edge 237 11 9, .edge 227 20 9, .edge 245 21 19, .edge 108 22 1],
  [.edge 0 5 13, .edge 234 12 9, .edge 240 18 11, .edge 229 19 9, .edge 239 20 11],
  [.edge 0 5 12, .edge 232 14 9, .edge 243 16 11, .edge 242 22 11, .edge 231 23 9],
  [.edge 238 6 5, .edge 53 11 0, .edge 48 12 0, .edge 253 15 19, .edge 218 20 5],
  [.edge 304 6 19, .edge 54 11 0, .edge 221 12 5, .edge 219 17 5, .edge 252 18 19],
  [.edge 304 6 18, .edge 261 11 23, .edge 222 12 5, .edge 253 17 20, .edge 251 19 18],
  [.edge 240 6 5, .edge 262 11 23, .edge 258 12 23, .edge 250 19 15, .edge 252 20 17],
  [.edge 241 6 5, .edge 56 11 0, .edge 258 13 20, .edge 212 19 4, .edge 220 23 5],
  [.edge 242 6 5, .edge 57 11 0, .edge 213 14 4, .edge 257 16 20, .edge 46 23 0]
]

private def baseTransitions16 : Array (List LocalCertificate) := #[
  [.edge 305 6 23, .edge 263 11 21, .edge 259 14 21, .edge 47 20 0, .edge 257 22 23],
  [.edge 305 6 22, .edge 260 11 12, .edge 258 14 19, .edge 255 20 16, .edge 256 23 22],
  [.edge 306 6 22, .edge 262 11 12, .edge 257 19 14, .edge 254 20 13, .edge 253 23 12],
  [.edge 247 6 5, .edge 263 11 14, .edge 50 20 0, .edge 256 21 14, .edge 49 22 0],
  [.edge 0 6 13, .edge 257 12 11, .edge 262 14 19, .edge 52 20 0, .edge 51 23 0],
  [.edge 0 6 13, .edge 60 12 0, .edge 262 17 20, .edge 55 19 0, .edge 252 23 11],
  [.edge 0 6 13, .edge 258 12 11, .edge 260 19 14, .edge 261 20 17, .edge 253 23 11],
  [.edge 0 6 12, .edge 259 14 11, .edge 59 20 0, .edge 256 21 11, .edge 58 22 0],
  [.edge 293 7 11, .edge 284 8 21, .edge 275 10 22, .edge 266 14 23, .edge 265 16 22],
  [.edge 294 7 11, .edge 285 8 21, .edge 275 10 16, .edge 268 14 21, .edge 264 22 16],
  [.edge 149 7 2, .edge 281 8 13, .edge 271 10 13, .edge 139 16 2, .edge 264 23 14],
  [.edge 194 7 3, .edge 287 8 15, .edge 277 10 15, .edge 268 20 22, .edge 186 21 3],
  [.edge 62 7 0, .edge 285 8 14, .edge 278 10 16, .edge 265 21 14, .edge 267 22 20],
  [.edge 150 7 2, .edge 279 8 10, .edge 276 12 21, .edge 140 15 2, .edge 187 18 3],
  [.edge 295 7 18, .edge 280 8 10, .edge 278 13 22, .edge 274 16 18, .edge 271 21 23],
  [.edge 152 7 2, .edge 281 8 10, .edge 266 13 10, .edge 142 16 2, .edge 270 23 21]
]

private def baseTransitions17 : Array (List LocalCertificate) := #[
  [.edge 296 7 19, .edge 289 8 21, .edge 143 13 2, .edge 274 17 21, .edge 273 18 19],
  [.edge 296 7 18, .edge 282 8 10, .edge 144 13 2, .edge 141 17 2, .edge 272 19 18],
  [.edge 295 7 16, .edge 289 8 17, .edge 276 13 15, .edge 270 18 16, .edge 272 21 17],
  [.edge 154 7 2, .edge 290 8 21, .edge 278 14 21, .edge 265 16 10, .edge 264 22 10],
  [.edge 297 7 22, .edge 286 8 10, .edge 274 15 13, .edge 277 18 20, .edge 269 21 12],
  [.edge 156 7 2, .edge 287 8 10, .edge 267 15 10, .edge 276 20 18, .edge 188 21 3],
  [.edge 298 7 18, .edge 290 8 14, .edge 268 16 10, .edge 275 21 14, .edge 270 22 13],
  [.edge 302 7 21, .edge 269 10 8, .edge 286 12 21, .edge 190 15 3, .edge 189 18 3],
  [.edge 198 7 3, .edge 270 10 8, .edge 284 13 14, .edge 283 16 17, .edge 281 21 23],
  [.edge 199 7 3, .edge 271 10 8, .edge 266 13 8, .edge 145 16 2, .edge 280 23 21],
  [.edge 200 7 3, .edge 273 10 8, .edge 193 13 3, .edge 214 17 4, .edge 283 19 21],
  [.edge 201 7 3, .edge 289 10 18, .edge 288 13 18, .edge 280 17 16, .edge 282 21 19],
  [.edge 202 7 3, .edge 290 10 22, .edge 280 14 13, .edge 285 16 22, .edge 264 21 8],
  [.edge 203 7 3, .edge 290 10 16, .edge 268 14 8, .edge 265 21 8, .edge 284 22 16],
  [.edge 302 7 12, .edge 276 10 8, .edge 288 15 17, .edge 287 18 20, .edge 279 21 12],
  [.edge 204 7 3, .edge 277 10 8, .edge 267 15 8, .edge 286 20 18, .edge 191 21 3]
]

private def baseTransitions18 : Array (List LocalCertificate) := #[
  [.edge 303 7 12, .edge 289 10 13, .edge 286 17 15, .edge 283 18 13, .edge 192 21 3],
  [.edge 0 7 12, .edge 288 13 10, .edge 274 17 8, .edge 283 18 10, .edge 272 21 8],
  [.edge 0 7 12, .edge 278 14 8, .edge 285 16 10, .edge 275 21 8, .edge 284 22 10],
  [.edge 224 8 5, .edge 293 9 10, .edge 147 11 2, .edge 146 14 2, .edge 292 16 22],
  [.edge 225 8 5, .edge 294 9 10, .edge 110 11 1, .edge 109 14 1, .edge 291 22 16],
  [.edge 215 8 4, .edge 291 10 9, .edge 264 11 7, .edge 148 14 2, .edge 294 16 22],
  [.edge 64 8 0, .edge 292 10 9, .edge 265 11 7, .edge 61 14 0, .edge 293 22 16],
  [.edge 0 8 12, .edge 298 13 22, .edge 274 16 7, .edge 270 18 7, .edge 151 21 2],
  [.edge 0 8 12, .edge 159 13 2, .edge 153 17 2, .edge 273 18 7, .edge 272 19 7],
  [.edge 0 8 12, .edge 298 15 16, .edge 157 18 2, .edge 155 21 2, .edge 276 22 7],
  [.edge 0 8 12, .edge 297 16 15, .edge 278 18 7, .edge 158 21 2, .edge 295 22 13],
  [.edge 0 9 13, .edge 117 12 1, .edge 229 15 5, .edge 228 18 5, .edge 114 20 1],
  [.edge 0 9 12, .edge 236 16 5, .edge 232 19 5, .edge 119 22 1, .edge 118 23 1],
  [.edge 0 9 12, .edge 235 18 5, .edge 122 19 1, .edge 121 20 1, .edge 234 22 5],
  [.edge 0 10 13, .edge 286 12 7, .edge 303 15 17, .edge 195 18 3, .edge 279 21 7],
  [.edge 0 10 13, .edge 288 12 7, .edge 302 17 15, .edge 197 18 3, .edge 196 21 3]
]

private def baseTransitions19 : Array (List LocalCertificate) := #[
  [.edge 0 11 13, .edge 244 12 5, .edge 239 17 5, .edge 252 18 6, .edge 251 19 6],
  [.edge 0 11 12, .edge 306 14 19, .edge 243 20 5, .edge 257 22 6, .edge 256 23 6],
  [.edge 0 11 12, .edge 305 19 14, .edge 246 20 5, .edge 258 22 6, .edge 245 23 5]
]

private def baseTransitions : Array (Array (List LocalCertificate)) := #[baseTransitions0, baseTransitions1, baseTransitions2, baseTransitions3, baseTransitions4, baseTransitions5, baseTransitions6, baseTransitions7, baseTransitions8, baseTransitions9, baseTransitions10, baseTransitions11, baseTransitions12, baseTransitions13, baseTransitions14, baseTransitions15, baseTransitions16, baseTransitions17, baseTransitions18, baseTransitions19]


private def baseLookup (a : Array (Array α)) (s : ℕ) (fallback : α) : α :=
  (a.getD (s / 16) #[]).getD (s % 16) fallback
private def baseVertexData (s : ℕ) : ℕ × (Fin 5 → ℤ) :=
  baseLookup baseVertices s (1, 0)

private def baseLayer (s : ℕ) : ℕ := baseLookup baseLayers s 0

private def baseSupportData (s : ℕ) : List (Fin 24) := baseLookup baseSupports s []

private def baseSupport (s : ℕ) : List (Fin 24) :=
  (List.finRange 24).filter (baseSupportData s).contains

private theorem mem_baseSupport (s : ℕ) (i : Fin 24) :
    i ∈ baseSupport s ↔ (baseSupportData s).contains i = true := by
  simp only [baseSupport, List.mem_filter, List.mem_finRange, true_and]

private def baseDot (i : Fin 24) (v : Fin 5 → ℤ) : ℤ :=
  let a := baseData i
  a 0 * v 0 + (a 1 * v 1 + (a 2 * v 2 + (a 3 * v 3 + a 4 * v 4)))

private def basePointCheck (s : ℕ) : Bool :=
  let (d, v) := baseVertexData s
  decide (0 < d) &&
    (decide (5 < baseLayer s) || decide (v 4 < (d : ℤ))) &&
    (List.finRange 24).all fun i =>
      if (baseSupportData s).contains i then decide (baseDot i v = (d : ℤ))
      else decide (baseDot i v < (d : ℤ))

private def checkPairs (test : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => test a b && checkPairs test as bs

private theorem checked_pair {test : α → β → Bool} {as : List α} {bs : List β}
    (h : checkPairs test as bs = true) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, test a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons a₀ as ih =>
    cases bs with
    | nil => simp [checkPairs] at h
    | cons b bs =>
      rw [checkPairs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with he | hm
      · exact ⟨b, List.mem_cons_self, he.symm ▸ h.1⟩
      · obtain ⟨b', hb', ht⟩ := ih h.2 hm
        exact ⟨b', List.mem_cons_of_mem _ hb', ht⟩

private def baseLocalTest (s : ℕ) (q : List (Fin 24)) : LocalCertificate → Bool
  | .edge z i j =>
    ((q.all (baseSupportData z.val).contains) &&
      (baseSupportData s).contains i && !(baseSupportData z.val).contains i) &&
      ((baseSupportData z.val).contains j && !(baseSupportData s).contains j) &&
      decide (baseLayer z.val ≤ baseLayer s + 1)
  | .blocked v i j =>
    ((q.all fun k => decide (baseDot k v = 0)) &&
      (baseSupportData s).contains i && (baseSupportData s).contains j) &&
      (decide (baseDot i v < 0) && decide (0 < baseDot j v))

private def baseLocalCheck (s : ℕ) : Bool :=
  checkPairs (baseLocalTest s) ((baseSupport s).sublistsLen 4) (baseLookup baseTransitions s [])

private def baseCheck (s : ℕ) : Bool := basePointCheck s && baseLocalCheck s

private noncomputable def basePoint (s : ℕ) : Point 5 :=
  ((baseVertexData s).1 : ℝ)⁻¹ • fun j => ((baseVertexData s).2 j : ℝ)

private theorem baseDot_cast (i : Fin 24) (v : Fin 5 → ℤ) :
    (baseDot i v : ℝ) = baseRow i (fun j => (v j : ℝ)) := by
  simp only [baseDot, Int.cast_add, Int.cast_mul, baseRow_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero] <;> rfl

private theorem basePoint_facts (s : ℕ) (h : basePointCheck s = true) :
    basePoint s ∈ region baseRow ∧
    (∀ i, i ∈ baseSupport s ↔ i ∈ tight baseRow (basePoint s)) ∧
    (baseLayer s ≤ 5 → basePoint s 4 < 1) := by
  simp only [basePointCheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hd : 0 < ((baseVertexData s).1 : ℝ) := by exact_mod_cast h.1.1
  have hr (i : Fin 24) :
      baseRow i (basePoint s) = (baseDot i (baseVertexData s).2 : ℝ) / (baseVertexData s).1 := by
    rw [basePoint, map_smul, smul_eq_mul, ← baseDot_cast, div_eq_inv_mul]
  have ht (i : Fin 24) := List.all_eq_true.mp h.2 i (List.mem_finRange i)
  have he (i : Fin 24) (hi : i ∈ baseSupport s) : baseRow i (basePoint s) = 1 := by
    rw [mem_baseSupport] at hi
    have ht' := ht i
    simp only [hi, if_true, decide_eq_true_eq] at ht'
    rw [hr, div_eq_iff hd.ne', one_mul]
    exact_mod_cast ht'
  have hl (i : Fin 24) (hi : i ∉ baseSupport s) : baseRow i (basePoint s) < 1 := by
    have hn : (baseSupportData s).contains i = false :=
      Bool.eq_false_of_not_eq_true (fun he => hi ((mem_baseSupport s i).mpr he))
    have ht' := ht i
    simp only [hn, Bool.false_eq_true, if_false, decide_eq_true_eq] at ht'
    rw [hr, div_lt_iff₀ hd, one_mul]
    exact_mod_cast ht'
  refine ⟨fun i => ?_, fun i => ⟨he i, fun hi => ?_⟩, fun hle => ?_⟩
  · by_cases hi : i ∈ baseSupport s
    · exact (he i hi).le
    · exact (hl i hi).le
  · by_contra hn
    exact (hl i hn).ne hi
  · have hv := h.1.2.resolve_left (not_lt_of_ge hle)
    change ((baseVertexData s).1 : ℝ)⁻¹ * ((baseVertexData s).2 4 : ℝ) < 1
    rw [← div_eq_inv_mul, div_lt_iff₀ hd, one_mul]
    exact_mod_cast hv

private theorem quartet_in_support {s : ℕ} {K : Finset (Fin 24)} (hc : K.card = 4)
    (hK : (K : Set (Fin 24)) ⊆ tight baseRow (basePoint s))
    (ht : ∀ i, i ∈ baseSupport s ↔ i ∈ tight baseRow (basePoint s)) :
    ∃ q ∈ (baseSupport s).sublistsLen 4, ∀ i, i ∈ q ↔ i ∈ K := by
  let q := (baseSupport s).filter (fun i => decide (i ∈ K))
  have hm (i : Fin 24) : i ∈ q ↔ i ∈ K := by
    simp only [q, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hi => (ht i).mpr (hK hi)
  have hq : q.toFinset = K := by
    ext i
    simpa only [List.mem_toFinset] using hm i
  have hn : q.Nodup := ((List.nodup_finRange 24).filter _).filter _
  have hlen : q.length = 4 := by rw [← List.toFinset_card_of_nodup hn, hq, hc]
  exact ⟨q, List.mem_sublistsLen.mpr ⟨List.filter_sublist, hlen⟩, hm⟩

private theorem basePoint_zero : basePoint 0 = baseSpindle.pole false := by
  have h : baseVertexData 0 = (1, ![0, 0, 0, 0, -1]) := by rfl
  change basePoint 0 = basePole false
  funext j
  fin_cases j <;> norm_num [basePoint, h, basePole]

private theorem baseStep_checked (checked : ∀ s < 307, baseCheck s = true)
    {s : ℕ} (hs : s < 307) {y : Point 5} (hy : y ∈ (region baseRow).extremePoints ℝ)
    (he : Step baseRow (basePoint s) y) :
    ∃ z < 307, y = basePoint z ∧ baseLayer z ≤ baseLayer s + 1 := by
  by_cases hxy : basePoint s = y
  · exact ⟨s, hs, hxy.symm, Nat.le_succ _⟩
  have checkPoint (t : ℕ) (ht : t < 307) := (Bool.and_eq_true_iff.mp (checked t ht)).1
  have hlocal := (Bool.and_eq_true_iff.mp (checked s hs)).2
  have facts (t : ℕ) (ht : t < 307) := basePoint_facts t (checkPoint t ht)
  have tight_of (t : ℕ) (ht : t < 307) (i : Fin 24)
      (hi : (baseSupportData t).contains i = true) : i ∈ tight baseRow (basePoint t) :=
    ((facts t ht).2.1 i).mp ((mem_baseSupport t i).mpr hi)
  have lt_of (t : ℕ) (ht : t < 307) (i : Fin 24)
      (hi : (!(baseSupportData t).contains i) = true) : baseRow i (basePoint t) < 1 := by
    apply lt_of_le_of_ne ((facts t ht).1 i)
    intro he
    have hi' := (mem_baseSupport t i).mp (((facts t ht).2.1 i).mpr he)
    rw [hi'] at hi <;> cases hi
  obtain ⟨K, hK, hxK, hyK, hdim⟩ := step_four hxy he
  obtain ⟨q, hq, hqK⟩ := quartet_in_support hK hxK (facts s hs).2.1
  obtain ⟨c, _, hc⟩ := checked_pair hlocal hq
  cases c with
  | edge z i j =>
    simp only [baseLocalTest, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨hqz, hsi⟩, hzi⟩, ⟨hzj, hsj⟩⟩, hl⟩
    have hzK : (K : Set (Fin 24)) ⊆ tight baseRow (basePoint z.val) :=
      fun k hk => tight_of z.val z.isLt k
        (List.all_eq_true.mp hqz k ((hqK k).mpr hk))
    have hh := bounded_edge_endpoint
      (facts s hs).1 (facts z.val z.isLt).1 hy hxK hyK hzK hdim.le
      (tight_of s hs i hsi) (tight_of z.val z.isLt j hzj)
      (lt_of z.val z.isLt i hzi) (lt_of s hs j hsj)
    exact ⟨z.val, z.isLt, hh.resolve_left (Ne.symm hxy), hl⟩
  | blocked v i j =>
    simp only [baseLocalTest, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hqv, hsi⟩, hsj⟩, ⟨hil, hju⟩⟩
    have hv : (fun k : Fin 5 => (v k : ℝ)) ∈ commonKernel baseRow (K : Set (Fin 24)) := by
      apply mem_commonKernel.mpr
      intro k hk
      rw [← baseDot_cast]
      have he := List.all_eq_true.mp hqv k ((hqK k).mpr hk)
      exact_mod_cast (of_decide_eq_true he)
    have hi : baseRow i (fun k : Fin 5 => (v k : ℝ)) < 0 := by
      rw [← baseDot_cast]
      exact_mod_cast hil
    have hj : 0 < baseRow j (fun k : Fin 5 => (v k : ℝ)) := by
      rw [← baseDot_cast]
      exact_mod_cast hju
    exact (hxy (blocked_direction hxK hyK hy.1 hdim.le hv
      (tight_of s hs i hsi) (tight_of s hs j hsj) hi hj).symm).elim

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_0 :
    ((List.range' 0 1).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_1 :
    ((List.range' 1 1).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_2 :
    ((List.range' 2 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_14 :
    ((List.range' 14 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_26 :
    ((List.range' 26 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_38 :
    ((List.range' 38 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_50 :
    ((List.range' 50 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_62 :
    ((List.range' 62 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_74 :
    ((List.range' 74 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_86 :
    ((List.range' 86 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_98 :
    ((List.range' 98 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_110 :
    ((List.range' 110 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_122 :
    ((List.range' 122 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_134 :
    ((List.range' 134 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_146 :
    ((List.range' 146 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_158 :
    ((List.range' 158 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_170 :
    ((List.range' 170 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_182 :
    ((List.range' 182 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_194 :
    ((List.range' 194 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_206 :
    ((List.range' 206 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_218 :
    ((List.range' 218 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_230 :
    ((List.range' 230 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_242 :
    ((List.range' 242 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_254 :
    ((List.range' 254 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_266 :
    ((List.range' 266 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_278 :
    ((List.range' 278 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_290 :
    ((List.range' 290 12).all baseCheck) = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem baseChecked_302 :
    ((List.range' 302 5).all baseCheck) = true := by decide +kernel

private theorem baseChecked (s : ℕ) (hs : s < 307) : baseCheck s = true := by
  by_cases h146 : s < 146
  ·
    by_cases h62 : s < 62
    ·
      by_cases h14 : s < 14
      ·
        by_cases h1 : s < 1
        ·
          exact List.all_eq_true.mp baseChecked_0 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h2 : s < 2
          ·
            exact List.all_eq_true.mp baseChecked_1 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_2 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      ·
        by_cases h38 : s < 38
        ·
          by_cases h26 : s < 26
          ·
            exact List.all_eq_true.mp baseChecked_14 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_26 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h50 : s < 50
          ·
            exact List.all_eq_true.mp baseChecked_38 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_50 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    ·
      by_cases h98 : s < 98
      ·
        by_cases h74 : s < 74
        ·
          exact List.all_eq_true.mp baseChecked_62 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h86 : s < 86
          ·
            exact List.all_eq_true.mp baseChecked_74 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_86 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      ·
        by_cases h122 : s < 122
        ·
          by_cases h110 : s < 110
          ·
            exact List.all_eq_true.mp baseChecked_98 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_110 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h134 : s < 134
          ·
            exact List.all_eq_true.mp baseChecked_122 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_134 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  ·
    by_cases h230 : s < 230
    ·
      by_cases h182 : s < 182
      ·
        by_cases h158 : s < 158
        ·
          exact List.all_eq_true.mp baseChecked_146 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h170 : s < 170
          ·
            exact List.all_eq_true.mp baseChecked_158 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_170 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      ·
        by_cases h206 : s < 206
        ·
          by_cases h194 : s < 194
          ·
            exact List.all_eq_true.mp baseChecked_182 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_194 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h218 : s < 218
          ·
            exact List.all_eq_true.mp baseChecked_206 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_218 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    ·
      by_cases h266 : s < 266
      ·
        by_cases h242 : s < 242
        ·
          exact List.all_eq_true.mp baseChecked_230 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h254 : s < 254
          ·
            exact List.all_eq_true.mp baseChecked_242 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_254 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      ·
        by_cases h290 : s < 290
        ·
          by_cases h278 : s < 278
          ·
            exact List.all_eq_true.mp baseChecked_266 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_278 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
        ·
          by_cases h302 : s < 302
          ·
            exact List.all_eq_true.mp baseChecked_290 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
          ·
            exact List.all_eq_true.mp baseChecked_302 _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

-- The layer of each extreme point reached is bounded by its index in the path.
private theorem base_width : ¬ Chain baseSpindle.rows 5 (baseSpindle.pole false)
    (baseSpindle.pole true) := by
  intro hc
  obtain ⟨p, hp₀, hp₅, hm, he⟩ := chain_on_extreme baseSpindle.bounded
    (exposedPoints_subset_extremePoints (baseSpindle.pole_exposed false))
    (exposedPoints_subset_extremePoints (baseSpindle.pole_exposed true)) hc
  have hpath (t : Fin 6) : ∃ s < 307, p t = basePoint s ∧ baseLayer s ≤ t.val := by
    induction t using Fin.induction with
    | zero => exact ⟨0, by decide, hp₀.trans basePoint_zero.symm, by decide⟩
    | succ t ih =>
      obtain ⟨s, hs, hps, hl⟩ := ih
      have hstep := he t
      rw [hps] at hstep
      obtain ⟨z, hz, hpz, hlz⟩ := baseStep_checked baseChecked hs (hm t.succ) hstep
      exact ⟨z, hz, hpz, hlz.trans (Nat.add_le_add_right hl 1)⟩
  obtain ⟨s, hs, hps, hle⟩ := hpath (Fin.last 5)
  have hv := (basePoint_facts s (Bool.and_eq_true_iff.mp (baseChecked s hs)).1).2.2 hle
  rw [← hps, hp₅] at hv
  exact (lt_irrefl (1 : ℝ)) hv

end HirschCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2502_05199.main) := by
  open HirschCounterexample in
  intro h
  obtain ⟨T, hT⟩ := lift_iterate baseSpindle base_width 14 (by decide)
  exact contradict_diameter T hT (by rw [liftIndex_card]) h
