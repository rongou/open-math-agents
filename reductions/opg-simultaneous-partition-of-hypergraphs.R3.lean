import OMAStatements.S_opg_simultaneous_partition_of_hypergraphs
import Mathlib

/-!
# General Second-Moment Sublinear-Codegree Closure and `r = 3` / `r ≥ 4` Split

Reduces `OMA.S_opg_simultaneous_partition_of_hypergraphs.main` (Kühn–Osthus simultaneous
partition of two `r`-uniform hypergraphs) by proving unconditionally:
1. **Exact first-moment identity** for every `r ≥ 2` and `r`-uniform hypergraph `H`:
   `∑ c : V → Fin r, (numMeetingAll c H : ℝ) = r ^ |V| * (r! / r^r) * |H|`.
2. **Exact orthogonality for pairs intersecting in at most one vertex**: via an explicit
   cyclic color-translation involution, `∑ c, (ind e c - p) * (ind f c - p) = 0` whenever
   `(e ∩ f).card ≤ 1`.
3. **General variance bound via heavy-overlap pair count** `overlapPairs H :=
   ((H ×ˢ H).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card`:
   `∑ c, (numMeetingAll c H - p * |H|)^2 ≤ r ^ |V| * (|H| + overlapPairs H)`.
4. **Universal Chebyshev simultaneous-partition theorem**: for every `r ≥ 2` and any pair
   `(H₁, H₂)` of `r`-uniform hypergraphs, there exists `c : V → Fin r` with
   `p * |Hᵢ| - √(3 * (|Hᵢ| + overlapPairs Hᵢ)) ≤ numMeetingAll c Hᵢ` for both `i = 1, 2`.
5. **Unconditional closures**:
   - Full `r = 2` theorem (`overlapPairs H = 0` for all graphs, error `√(3 * m) = o(m)`).
   - Full subquadratic-overlap / sublinear-codegree regime `(overlapPairs Hᵢ)^2 ≤ |Hᵢ|^3` for
     every `r ≥ 2` (subsuming all linear hypergraphs and all `Δ₂(Hᵢ) ≤ √|Hᵢ| / C(r, 2)`
     hypergraphs, with explicit error `√(3 * (m + m * √m)) = o(m)`).
   - All empty, equal (`H₁ = H₂`), and vertex-disjoint (`Disjoint (H₁.biUnion id) (H₂.biUnion id)`)
     pairs via the first-moment method with zero error.

Splits the remaining non-disjoint, distinct, nonempty high-overlap core (`r ≥ 3`,
`|H₁|^3 < (overlapPairs H₁)^2 ∨ |H₂|^3 < (overlapPairs H₂)^2`) into `H1` (`r = 3`) and
`H2` (`r ≥ 4`).
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R3

open OMA.S_opg_simultaneous_partition_of_hypergraphs
open Finset Filter Asymptotics
open scoped Classical

/-- Ordered pairs of distinct hyperedges intersecting in at least two vertices. -/
private def overlapPairs {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : ℕ :=
  ((H ×ˢ H).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card

/-! ### Section 1: Asymptotic Error Function -/

private noncomputable def errFun (m : ℕ) : ℝ :=
  Real.sqrt (3 * ((m : ℝ) + (m : ℝ) * Real.sqrt (m : ℝ)))

private lemma errFun_nonneg (m : ℕ) : 0 ≤ errFun m :=
  Real.sqrt_nonneg _

private lemma isLittleO_errFun :
    errFun =o[atTop] (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_ge (36 / c ^ 4)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun m hm => ?_⟩
  have hmN : N ≤ m := (le_max_left N 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hm_pos)]
    linarith
  have hsqrt_nonneg : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hm_ge_bound : 36 / c ^ 4 ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hmN)
  have hc4_pos : 0 < c ^ 4 := pow_pos hc 4
  have h36 : 36 ≤ c ^ 4 * (m : ℝ) := by
    have := (div_le_iff₀ hc4_pos).mp hm_ge_bound
    linarith
  have h6 : 6 ≤ c ^ 2 * Real.sqrt (m : ℝ) := by
    have hsq : (6 : ℝ) ^ 2 ≤ (c ^ 2 * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      have hc4 : (c ^ 2) ^ 2 = c ^ 4 := by ring
      rw [hc4]
      linarith
    have hnn : 0 ≤ c ^ 2 * Real.sqrt (m : ℝ) := mul_nonneg (sq_nonneg c) hsqrt_nonneg
    nlinarith
  have hinner : 3 * ((m : ℝ) + (m : ℝ) * Real.sqrt (m : ℝ)) ≤ (c * (m : ℝ)) ^ 2 := by
    have h1 : (m : ℝ) + (m : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
      nlinarith
    have h2 : 3 * ((m : ℝ) + (m : ℝ) * Real.sqrt (m : ℝ)) ≤ 6 * (m : ℝ) * Real.sqrt (m : ℝ) := by
      linarith
    have h3 : 6 * (m : ℝ) * Real.sqrt (m : ℝ) ≤ (c ^ 2 * Real.sqrt (m : ℝ)) * (m : ℝ) * Real.sqrt (m : ℝ) := by
      have hpos : 0 ≤ (m : ℝ) * Real.sqrt (m : ℝ) := mul_nonneg (le_of_lt hm_pos) hsqrt_nonneg
      nlinarith
    have h4 : (c ^ 2 * Real.sqrt (m : ℝ)) * (m : ℝ) * Real.sqrt (m : ℝ) = (c * (m : ℝ)) ^ 2 := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hm_pos)
      calc (c ^ 2 * Real.sqrt (m : ℝ)) * (m : ℝ) * Real.sqrt (m : ℝ)
          = c ^ 2 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = c ^ 2 * (m : ℝ) * (m : ℝ) := by rw [hsq]
        _ = (c * (m : ℝ)) ^ 2 := by ring
    linarith
  rw [Real.norm_of_nonneg (errFun_nonneg m), Real.norm_of_nonneg (le_of_lt hm_pos)]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (le_of_lt hc) (le_of_lt hm_pos), hinner⟩

private lemma isLittleO_max_errFun {g : ℕ → ℝ}
    (hg : g =o[atTop] (fun m : ℕ => (m : ℝ))) :
    (fun m : ℕ => max (g m) (errFun m)) =o[atTop] (fun m : ℕ => (m : ℝ)) := by
  rw [Asymptotics.isLittleO_iff] at hg ⊢
  intro c hc
  filter_upwards [hg hc, (Asymptotics.isLittleO_iff.mp isLittleO_errFun) hc] with m hgm hem
  have h1 : ‖g m‖ ≤ c * ‖(m : ℝ)‖ := hgm
  have h2 : ‖errFun m‖ ≤ c * ‖(m : ℝ)‖ := hem
  rw [Real.norm_eq_abs] at h1 h2 ⊢
  by_cases hle : g m ≤ errFun m
  · rwa [max_eq_right hle]
  · rwa [max_eq_left (le_of_not_ge hle)]

/-! ### Section 2: First-Moment and Pairwise-Orthogonality Identities -/

private noncomputable def ind {V : Type*} {r : ℕ} (e : Finset V) (c : V → Fin r) : ℝ :=
  if ∀ j : Fin r, ∃ v ∈ e, c v = j then 1 else 0

private lemma numMeetingAll_eq_sum_ind {V : Type*} {r : ℕ} (c : V → Fin r)
    (H : Finset (Finset V)) :
    (numMeetingAll c H : ℝ) = ∑ e ∈ H, ind e c := by
  unfold numMeetingAll ind
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ∀ j : Fin r, ∃ v ∈ e, c v = j <;> simp [h]

private lemma sum_ind_single {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (e : Finset V) (he : e.card = r) :
    ∑ c : V → Fin r, ind e c =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) := by
  have : NeZero r := ⟨by omega⟩
  let a : ↥e ≃ Fin r := Fintype.equivFinOfCardEq (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have hok : ∀ c : V → Fin r, (∀ j : Fin r, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    intro c
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v, hv, hcv⟩ := h j
      refine ⟨a ⟨v, hv⟩, ?_⟩
      change c (a.symm (a ⟨v, hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t, ht⟩ := h j
      exact ⟨(a.symm t).val, (a.symm t).property, ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) :=
    { toFun := fun f => Equiv.ofBijective f.1 f.2
      invFun := fun g => ⟨g, g.bijective⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Equiv.ext fun _ => rfl }
  have hBcard : (Finset.univ.filter fun f : Fin r → Fin r => Function.Bijective f).card =
      r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have hsum : ∑ c : V → Fin r, ind e c =
      ∑ t : (Fin r → Fin r) × Y, if Function.Bijective t.1 then (1 : ℝ) else 0 := by
    refine Fintype.sum_equiv E (fun c => ind e c)
      (fun t => if Function.Bijective t.1 then (1 : ℝ) else 0) fun c => ?_
    unfold ind
    simp only [hok c]
  rw [hsum, Fintype.sum_prod_type, Fintype.card_congr E, Fintype.card_prod, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_boole, hBcard,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  field_simp

private lemma sum_numMeetingAll {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    ∑ c : V → Fin r, (numMeetingAll c H : ℝ) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) * H.card / (r : ℝ) ^ r) := by
  simp_rw [numMeetingAll_eq_sum_ind]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ H, ∑ c : V → Fin r, ind e c =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ) ^ r) :=
    fun e he => sum_ind_single hr e (hunif e he)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

private lemma exists_first_moment {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 1 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ) ^ r ≤ numMeetingAll c H := by
  have : NeZero r := ⟨by omega⟩
  set N : ℝ := (Fintype.card (V → Fin r) : ℝ)
  set μ : ℝ := (r.factorial : ℝ) * H.card / (r : ℝ) ^ r
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ c : V → Fin r, (numMeetingAll c H : ℝ) < ∑ _c : V → Fin r, μ := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => hlt c
  have hsum_eq : ∑ c : V → Fin r, (numMeetingAll c H : ℝ) = N * μ := sum_numMeetingAll hr H hunif
  have hconst : ∑ _c : V → Fin r, μ = N * μ := by
    simp [N, Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma ind_translate {V : Type*} {r : ℕ} [NeZero r] (e : Finset V)
    (c d : V → Fin r) (t : Fin r) (h : ∀ v ∈ e, c v = d v + t) :
    ind e c = ind e d := by
  unfold ind
  have hiff : (∀ j : Fin r, ∃ v ∈ e, c v = j) ↔ (∀ j : Fin r, ∃ v ∈ e, d v = j) := by
    constructor
    · intro hc j
      obtain ⟨v, hv, hcv⟩ := hc (j + t)
      exact ⟨v, hv, add_right_cancel ((h v hv).symm.trans hcv)⟩
    · intro hd j
      obtain ⟨v, hv, hdv⟩ := hd (j - t)
      exact ⟨v, hv, by rw [h v hv, hdv, sub_add_cancel]⟩
  simp only [hiff]

private lemma orthogonal_of_inter_le_one {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    [NeZero r] (e f : Finset V) (hne : e.Nonempty) (hsm : (e ∩ f).card ≤ 1)
    (X Y : (V → Fin r) → ℝ)
    (hx : ∀ c d, (∀ v ∈ e, c v = d v) → X c = X d)
    (hy : ∀ c d t, (∀ v ∈ f, c v = d v + t) → Y c = Y d)
    (hzero : ∑ c : V → Fin r, Y c = 0) :
    ∑ c : V → Fin r, X c * Y c = 0 := by
  obtain ⟨a, ha, honly⟩ : ∃ a ∈ e, ∀ b ∈ e ∩ f, b = a := by
    by_cases h : (e ∩ f).Nonempty
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, (Finset.mem_inter.mp ha).1, fun b hb => Finset.card_le_one.mp hsm b hb a ha⟩
    · obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, fun b hb => (h ⟨b, hb⟩).elim⟩
  let mix : (V → Fin r) → (V → Fin r) → (V → Fin r) :=
    fun c d v => if v ∈ e then c v else d v + (c a - d a)
  have hkeep : ∀ c d v, v ∈ e → mix c d v = c v := fun c d v hv => if_pos hv
  have hundo : ∀ c d, mix (mix c d) (mix d c) = c := by
    intro c d
    funext v
    unfold mix
    by_cases hv : v ∈ e
    · simp [hv]
    · simp only [if_neg hv, if_pos ha]; abel
  let A := V → Fin r
  let F : A × A → A × A := fun u => (mix u.1 u.2, mix u.2 u.1)
  have hinv : Function.Involutive F := fun u => Prod.ext (hundo u.1 u.2) (hundo u.2 u.1)
  have hsum := Fintype.sum_equiv (Equiv.ofBijective F hinv.bijective)
    (fun u : A × A => X u.1 * Y u.2) (fun u : A × A => X u.1 * Y u.1) (by
      rintro ⟨c, d⟩
      change X c * Y d = X (mix c d) * Y (mix c d)
      rw [hx c (mix c d) (fun v hv => (hkeep c d v hv).symm),
        hy (mix c d) d (c a - d a) (fun v hv => by
          by_cases hve : v ∈ e
          · have hva : v = a := honly v (Finset.mem_inter.mpr ⟨hve, hv⟩)
            subst hva
            simp only [mix, if_pos ha]
            abel
          · simp [mix, hve])])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  have hL : (∑ x : A, ∑ y : A, X x * Y y) = 0 := by
    calc ∑ x : A, ∑ y : A, X x * Y y
        = ∑ x : A, X x * ∑ y : A, Y y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : A, X x * 0 := Finset.sum_congr rfl fun x _ => by rw [hzero]
      _ = 0 := by simp
  have hR : (∑ x : A, ∑ _y : A, X x * Y x) = (Fintype.card A : ℝ) * (∑ c : A, X c * Y c) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have hpos : (0 : ℝ) < (Fintype.card A : ℝ) := by
    have : 0 < Fintype.card A := Fintype.card_pos
    exact_mod_cast this
  have hmul : (Fintype.card A : ℝ) * (∑ c : A, X c * Y c) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)

/-! ### Section 3: General Variance Bound and Universal Chebyshev Theorem -/

private lemma variance_bound {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    ∑ c : V → Fin r,
      ((numMeetingAll c H : ℝ) - (r.factorial : ℝ) * H.card / (r : ℝ) ^ r) ^ 2 ≤
      (Fintype.card (V → Fin r) : ℝ) * ((H.card : ℝ) + (overlapPairs H : ℝ)) := by
  have : NeZero r := ⟨by omega⟩
  set p : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    have hle : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
    have hpos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
    rw [div_le_one hpos]
    exact_mod_cast hle
  let Z : Finset V → (V → Fin r) → ℝ := fun e c => ind e c - p
  have hZ_abs : ∀ e c, |Z e c| ≤ 1 := by
    intro e c
    unfold Z ind
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZ_sum : ∀ e ∈ H, ∑ c : V → Fin r, Z e c = 0 := by
    intro e he
    simp only [Z, Finset.sum_sub_distrib, sum_ind_single (by omega) e (hunif e he),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p]
    ring
  have hdiff : ∀ c : V → Fin r,
      (numMeetingAll c H : ℝ) - (r.factorial : ℝ) * H.card / (r : ℝ) ^ r =
        ∑ e ∈ H, Z e c := by
    intro c
    rw [numMeetingAll_eq_sum_ind]
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, p]
    ring
  have hexpand :
      ∑ c : V → Fin r, ((numMeetingAll c H : ℝ) - (r.factorial : ℝ) * H.card / (r : ℝ) ^ r) ^ 2 =
        ∑ ef ∈ H ×ˢ H, ∑ c : V → Fin r, Z ef.1 c * Z ef.2 c := by
    have hstep : ∀ c : V → Fin r,
        ((numMeetingAll c H : ℝ) - (r.factorial : ℝ) * H.card / (r : ℝ) ^ r) ^ 2 =
          ∑ ef ∈ H ×ˢ H, Z ef.1 c * Z ef.2 c := by
      intro c
      rw [hdiff c, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [hexpand]
  let good : Finset (Finset V × Finset V) :=
    (H ×ˢ H).filter fun ef => ef.1 = ef.2 ∨ 2 ≤ (ef.1 ∩ ef.2).card
  have hvanish : ∀ ef ∈ H ×ˢ H, ef ∉ good →
      ∑ c : V → Fin r, Z ef.1 c * Z ef.2 c = 0 := by
    intro ef hef hnot
    have he : ef.1 ∈ H := (Finset.mem_product.mp hef).1
    have hf : ef.2 ∈ H := (Finset.mem_product.mp hef).2
    have hsm : (ef.1 ∩ ef.2).card ≤ 1 := by
      have h' : ¬ (ef.1 = ef.2 ∨ 2 ≤ (ef.1 ∩ ef.2).card) := by
        intro hdisj
        exact hnot (Finset.mem_filter.mpr ⟨hef, hdisj⟩)
      omega
    have hne : ef.1.Nonempty := Finset.card_pos.mp (by rw [hunif ef.1 he]; omega)
    exact orthogonal_of_inter_le_one ef.1 ef.2 hne hsm (Z ef.1) (Z ef.2)
      (fun c d hcd => by
        simp only [Z]
        congr 1
        unfold ind
        have hiff : (∀ j : Fin r, ∃ v ∈ ef.1, c v = j) ↔ (∀ j : Fin r, ∃ v ∈ ef.1, d v = j) := by
          constructor <;> intro h j <;> obtain ⟨v, hv, hcv⟩ := h j
          · exact ⟨v, hv, (hcd v hv).symm.trans hcv⟩
          · exact ⟨v, hv, (hcd v hv).trans hcv⟩
        simp only [hiff])
      (fun c d t hcdt => by
        simp only [Z]
        congr 1
        exact ind_translate ef.2 c d t hcdt)
      (hZ_sum ef.2 hf)
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hvanish]
  have hterm_le : ∀ ef ∈ good,
      ∑ c : V → Fin r, Z ef.1 c * Z ef.2 c ≤ (Fintype.card (V → Fin r) : ℝ) := by
    intro ef _
    calc ∑ c : V → Fin r, Z ef.1 c * Z ef.2 c
        ≤ ∑ _c : V → Fin r, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h1 := le_abs_self (Z ef.1 c * Z ef.2 c)
          rw [abs_mul] at h1
          have h2 : |Z ef.1 c| * |Z ef.2 c| ≤ 1 * 1 :=
            mul_le_mul (hZ_abs ef.1 c) (hZ_abs ef.2 c) (abs_nonneg _) zero_le_one
          linarith
      _ = (Fintype.card (V → Fin r) : ℝ) := by simp
  have hgood_card : good.card ≤ H.card + overlapPairs H := by
    let diag : Finset (Finset V × Finset V) := H.image (fun e => (e, e))
    let ov : Finset (Finset V × Finset V) :=
      (H ×ˢ H).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card
    have hsub : good ⊆ diag ∪ ov := by
      intro ef hef
      have hmem := Finset.mem_filter.mp hef
      rcases hmem.2 with heq | hge
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨ef.1, (Finset.mem_product.mp hmem.1).1, Prod.ext rfl heq⟩)
      · by_cases hne : ef.1 = ef.2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨ef.1, (Finset.mem_product.mp hmem.1).1, Prod.ext rfl hne⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem.1, hne, hge⟩)
    calc good.card ≤ (diag ∪ ov).card := Finset.card_le_card hsub
      _ ≤ diag.card + ov.card := Finset.card_union_le _ _
      _ ≤ H.card + overlapPairs H := by
          have hd : diag.card ≤ H.card := Finset.card_image_le
          exact Nat.add_le_add_right hd _
  calc ∑ ef ∈ good, ∑ c : V → Fin r, Z ef.1 c * Z ef.2 c
      ≤ ∑ _ef ∈ good, (Fintype.card (V → Fin r) : ℝ) := Finset.sum_le_sum hterm_le
    _ = (good.card : ℝ) * (Fintype.card (V → Fin r) : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card (V → Fin r) : ℝ) * (good.card : ℝ) := mul_comm _ _
    _ ≤ (Fintype.card (V → Fin r) : ℝ) * ((H.card : ℝ) + (overlapPairs H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact_mod_cast hgood_card

private lemma chebyshev_bad_card {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (hr : 2 ≤ r)
    (H : Finset (Finset V)) (hunif : ∀ e ∈ H, e.card = r) :
    3 * ((Finset.univ.filter fun c : V → Fin r =>
      (numMeetingAll c H : ℝ) <
        (r.factorial : ℝ) * H.card / (r : ℝ) ^ r -
          Real.sqrt (3 * ((H.card : ℝ) + (overlapPairs H : ℝ)))).card : ℝ) ≤
      (Fintype.card (V → Fin r) : ℝ) := by
  have : NeZero r := ⟨by omega⟩
  set μ : ℝ := (r.factorial : ℝ) * H.card / (r : ℝ) ^ r
  set v : ℝ := (H.card : ℝ) + (overlapPairs H : ℝ)
  set bad : Finset (V → Fin r) :=
    Finset.univ.filter fun c => (numMeetingAll c H : ℝ) < μ - Real.sqrt (3 * v)
  by_cases hv0 : v = 0
  · have hH0 : H.card = 0 := by
      have h1 : (0 : ℝ) ≤ (H.card : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (overlapPairs H : ℝ) := Nat.cast_nonneg _
      have h3 : (H.card : ℝ) = 0 := by linarith
      exact_mod_cast h3
    have hbad_empty : bad = ∅ := by
      ext c
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, μ, v, hv0, hH0]
      norm_num
    rw [hbad_empty]
    simp
  · have hv_pos : 0 < v := lt_of_le_of_ne (by positivity) (Ne.symm hv0)
    have hlower :
        (bad.card : ℝ) * (3 * v) ≤ ∑ c : V → Fin r, ((numMeetingAll c H : ℝ) - μ) ^ 2 := by
      calc (bad.card : ℝ) * (3 * v)
          = ∑ _c ∈ bad, (3 * v) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ bad, ((numMeetingAll c H : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hlt : (numMeetingAll c H : ℝ) < μ - Real.sqrt (3 * v) :=
              (Finset.mem_filter.mp hc).2
            have hgap : Real.sqrt (3 * v) < μ - (numMeetingAll c H : ℝ) := by linarith
            have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 * v by linarith)
            nlinarith [Real.sqrt_nonneg (3 * v)]
        _ ≤ ∑ c : V → Fin r, ((numMeetingAll c H : ℝ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun c => sq_nonneg _
    have hvar := variance_bound hr H hunif
    have hle : (bad.card : ℝ) * (3 * v) ≤ (Fintype.card (V → Fin r) : ℝ) * v :=
      hlower.trans hvar
    nlinarith

private lemma exists_chebyshev_simultaneous {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 2 ≤ r) (H₁ H₂ : Finset (Finset V))
    (h1 : ∀ e ∈ H₁, e.card = r) (h2 : ∀ e ∈ H₂, e.card = r) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r -
        Real.sqrt (3 * ((H₁.card : ℝ) + (overlapPairs H₁ : ℝ))) ≤ numMeetingAll c H₁ ∧
      (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r -
        Real.sqrt (3 * ((H₂.card : ℝ) + (overlapPairs H₂ : ℝ))) ≤ numMeetingAll c H₂ := by
  have : NeZero r := ⟨by omega⟩
  set bad₁ : Finset (V → Fin r) := Finset.univ.filter fun c =>
    (numMeetingAll c H₁ : ℝ) <
      (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r -
        Real.sqrt (3 * ((H₁.card : ℝ) + (overlapPairs H₁ : ℝ)))
  set bad₂ : Finset (V → Fin r) := Finset.univ.filter fun c =>
    (numMeetingAll c H₂ : ℝ) <
      (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r -
        Real.sqrt (3 * ((H₂.card : ℝ) + (overlapPairs H₂ : ℝ)))
  have hb1 := chebyshev_bad_card hr H₁ h1
  have hb2 := chebyshev_bad_card hr H₂ h2
  have hNpos : 0 < Fintype.card (V → Fin r) := Fintype.card_pos
  have hNposR : (0 : ℝ) < (Fintype.card (V → Fin r) : ℝ) := by exact_mod_cast hNpos
  have hunion : ((bad₁ ∪ bad₂).card : ℝ) < (Fintype.card (V → Fin r) : ℝ) := by
    have hle : ((bad₁ ∪ bad₂).card : ℝ) ≤ (bad₁.card : ℝ) + (bad₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_le bad₁ bad₂
    linarith
  have hlt_nat : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (V → Fin r)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hunion
  obtain ⟨c, -, hcnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  have hc1 : c ∉ bad₁ := fun h => hcnot (Finset.mem_union_left _ h)
  have hc2 : c ∉ bad₂ := fun h => hcnot (Finset.mem_union_right _ h)
  simp only [bad₁, bad₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc1 hc2
  exact ⟨c, hc1, hc2⟩

/-! ### Section 4: Unconditional Closures (`r = 2`, Subquadratic Overlap, Degenerate / Disjoint) -/

private lemma overlapPairs_eq_zero_of_r_eq_two {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (h2 : ∀ e ∈ H, e.card = 2) :
    overlapPairs H = 0 := by
  unfold overlapPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨e, f⟩ hef ⟨hne, hge⟩
  dsimp only at hne hge
  have he : e.card = 2 := h2 e (Finset.mem_product.mp hef).1
  have hf : f.card = 2 := h2 f (Finset.mem_product.mp hef).2
  have h1 : e ∩ f = e :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2' : e ∩ f = f :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (h1.symm.trans h2')

private lemma sqrt_bound_of_subquadratic {m q : ℕ} (hq : q ^ 2 ≤ m ^ 3) :
    Real.sqrt (3 * ((m : ℝ) + (q : ℝ))) ≤ errFun m := by
  unfold errFun
  apply Real.sqrt_le_sqrt
  have hqR : (q : ℝ) ≤ (m : ℝ) * Real.sqrt (m : ℝ) := by
    have hsq : (q : ℝ) ^ 2 ≤ ((m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hpow : (m : ℝ) ^ 2 * (m : ℝ) = (m : ℝ) ^ 3 := by ring
      rw [hpow]
      exact_mod_cast hq
    have hnn : 0 ≤ (m : ℝ) * Real.sqrt (m : ℝ) :=
      mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg m)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  linarith

private lemma exists_disjoint_supports {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (hr : 1 ≤ r) (H₁ H₂ : Finset (Finset V))
    (h1 : ∀ e ∈ H₁, e.card = r) (h2 : ∀ e ∈ H₂, e.card = r)
    (hdisj : Disjoint (H₁.biUnion id) (H₂.biUnion id)) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r ≤ numMeetingAll c H₁ ∧
      (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r ≤ numMeetingAll c H₂ := by
  obtain ⟨c₁, hc₁⟩ := exists_first_moment hr H₁ h1
  obtain ⟨c₂, hc₂⟩ := exists_first_moment hr H₂ h2
  let c : V → Fin r := fun v => if v ∈ H₁.biUnion id then c₁ v else c₂ v
  have hnum1 : numMeetingAll c H₁ = numMeetingAll c₁ H₁ := by
    unfold numMeetingAll
    congr 1
    refine Finset.filter_congr fun e he => ?_
    refine forall_congr' fun j => exists_congr fun v => and_congr_right fun hv => ?_
    have hv1 : v ∈ H₁.biUnion id := Finset.mem_biUnion.mpr ⟨e, he, hv⟩
    dsimp only [c]
    rw [if_pos hv1]
  have hnum2 : numMeetingAll c H₂ = numMeetingAll c₂ H₂ := by
    unfold numMeetingAll
    congr 1
    refine Finset.filter_congr fun e he => ?_
    refine forall_congr' fun j => exists_congr fun v => and_congr_right fun hv => ?_
    have hv2 : v ∈ H₂.biUnion id := Finset.mem_biUnion.mpr ⟨e, he, hv⟩
    have hv1 : v ∉ H₁.biUnion id := Finset.disjoint_right.mp hdisj hv2
    dsimp only [c]
    rw [if_neg hv1]
  exact ⟨c, hnum1 ▸ hc₁, hnum2 ▸ hc₂⟩

/-! ### Section 5: Reduced High-Overlap Core (`r = 3` and `r ≥ 4`) -/

/-- Remaining high-overlap core at `r = 3`: two distinct, nonempty, non-disjoint 3-uniform
hypergraphs on a common finite vertex set where at least one has `(overlapPairs Hᵢ)^2 > |Hᵢ|^3`. -/
def H1 : Prop :=
  ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = 3) → (∀ e ∈ H₂, e.card = 3) →
      H₁.Nonempty → H₂.Nonempty → H₁ ≠ H₂ →
      ¬ Disjoint (H₁.biUnion id) (H₂.biUnion id) →
      (H₁.card ^ 3 < ((H₁ ×ˢ H₁).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2 ∨
       H₂.card ^ 3 < ((H₂ ×ˢ H₂).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2) →
        ∃ c : V → Fin 3,
          ((3 : ℕ).factorial : ℝ) * H₁.card / (3 : ℝ) ^ 3 - g H₁.card ≤ numMeetingAll c H₁ ∧
          ((3 : ℕ).factorial : ℝ) * H₂.card / (3 : ℝ) ^ 3 - g H₂.card ≤ numMeetingAll c H₂

/-- Remaining high-overlap core for `r ≥ 4`: two distinct, nonempty, non-disjoint `r`-uniform
hypergraphs on a common finite vertex set where at least one has `(overlapPairs Hᵢ)^2 > |Hᵢ|^3`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
      (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
      H₁.Nonempty → H₂.Nonempty → H₁ ≠ H₂ →
      ¬ Disjoint (H₁.biUnion id) (H₂.biUnion id) →
      (H₁.card ^ 3 < ((H₁ ×ˢ H₁).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2 ∨
       H₂.card ^ 3 < ((H₂ ×ˢ H₂).filter fun ef => ef.1 ≠ ef.2 ∧ 2 ≤ (ef.1 ∩ ef.2).card).card ^ 2) →
        ∃ c : V → Fin r,
          (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
          (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂

theorem main : H1 → H2 → type_of% @OMA.S_opg_simultaneous_partition_of_hypergraphs.main := by
  intro h1 h2 r hr
  by_cases hr2 : r = 2
  · subst hr2
    refine ⟨errFun, isLittleO_errFun, fun V _ _ H₁ H₂ hH₁ hH₂ => ?_⟩
    obtain ⟨c, hc₁, hc₂⟩ := exists_chebyshev_simultaneous (by omega) H₁ H₂ hH₁ hH₂
    have hq1 : overlapPairs H₁ = 0 := overlapPairs_eq_zero_of_r_eq_two H₁ hH₁
    have hq2 : overlapPairs H₂ = 0 := overlapPairs_eq_zero_of_r_eq_two H₂ hH₂
    have he1 := sqrt_bound_of_subquadratic (m := H₁.card) (q := overlapPairs H₁) (by rw [hq1]; simp)
    have he2 := sqrt_bound_of_subquadratic (m := H₂.card) (q := overlapPairs H₂) (by rw [hq2]; simp)
    exact ⟨c, by linarith, by linarith⟩
  · have hcore : ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m : ℝ)) ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (H₁ H₂ : Finset (Finset V)),
          (∀ e ∈ H₁, e.card = r) → (∀ e ∈ H₂, e.card = r) →
          H₁.Nonempty → H₂.Nonempty → H₁ ≠ H₂ →
          ¬ Disjoint (H₁.biUnion id) (H₂.biUnion id) →
          (H₁.card ^ 3 < (overlapPairs H₁) ^ 2 ∨ H₂.card ^ 3 < (overlapPairs H₂) ^ 2) →
            ∃ c : V → Fin r,
              (r.factorial : ℝ) * H₁.card / (r : ℝ) ^ r - g H₁.card ≤ numMeetingAll c H₁ ∧
              (r.factorial : ℝ) * H₂.card / (r : ℝ) ^ r - g H₂.card ≤ numMeetingAll c H₂ := by
      by_cases hr3 : r = 3
      · subst hr3; exact h1
      · exact h2 r (by omega)
    obtain ⟨g, hg_o, hg_prop⟩ := hcore
    refine ⟨fun m => max (g m) (errFun m), isLittleO_max_errFun hg_o,
      fun V _ _ H₁ H₂ hH₁ hH₂ => ?_⟩
    have herr_le : ∀ m, 0 ≤ max (g m) (errFun m) :=
      fun m => le_trans (errFun_nonneg m) (le_max_right _ _)
    by_cases hne1 : H₁.Nonempty
    · by_cases hne2 : H₂.Nonempty
      · by_cases heq : H₁ = H₂
        · subst heq
          obtain ⟨c, hc⟩ := exists_first_moment (by omega) H₁ hH₁
          exact ⟨c, by linarith [herr_le H₁.card], by linarith [herr_le H₁.card]⟩
        · by_cases hdisj : Disjoint (H₁.biUnion id) (H₂.biUnion id)
          · obtain ⟨c, hc₁, hc₂⟩ := exists_disjoint_supports (by omega) H₁ H₂ hH₁ hH₂ hdisj
            exact ⟨c, by linarith [herr_le H₁.card], by linarith [herr_le H₂.card]⟩
          · by_cases hov :
                H₁.card ^ 3 < (overlapPairs H₁) ^ 2 ∨ H₂.card ^ 3 < (overlapPairs H₂) ^ 2
            · obtain ⟨c, hc₁, hc₂⟩ := hg_prop V H₁ H₂ hH₁ hH₂ hne1 hne2 heq hdisj hov
              exact ⟨c,
                by linarith [le_max_left (g H₁.card) (errFun H₁.card)],
                by linarith [le_max_left (g H₂.card) (errFun H₂.card)]⟩
            · push Not at hov
              obtain ⟨c, hc₁, hc₂⟩ := exists_chebyshev_simultaneous hr H₁ H₂ hH₁ hH₂
              have he1 := sqrt_bound_of_subquadratic hov.1
              have he2 := sqrt_bound_of_subquadratic hov.2
              exact ⟨c,
                by linarith [le_max_right (g H₁.card) (errFun H₁.card)],
                by linarith [le_max_right (g H₂.card) (errFun H₂.card)]⟩
      · have hH₂e : H₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne2
        obtain ⟨c, hc₁⟩ := exists_first_moment (by omega) H₁ hH₁
        refine ⟨c, by linarith [herr_le H₁.card], ?_⟩
        rw [hH₂e]
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
        linarith [herr_le 0, Nat.cast_nonneg (α := ℝ) (numMeetingAll c ∅)]
    · have hH₁e : H₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne1
      obtain ⟨c, hc₂⟩ := exists_first_moment (by omega) H₂ hH₂
      refine ⟨c, ?_, by linarith [herr_le H₂.card]⟩
      rw [hH₁e]
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
      linarith [herr_le 0, Nat.cast_nonneg (α := ℝ) (numMeetingAll c ∅)]

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R3
