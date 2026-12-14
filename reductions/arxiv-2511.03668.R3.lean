import OMAStatements.S_arxiv_2511_03668

/-!
# Blokhuis polynomial-method bound and diameter-graph chromatic reduction for two-distance Borsuk

This reduction establishes the foundational geometric and algebraic structure of Borsuk's
conjecture for finite two-distance sets `X ⊂ ℝ^d`:
1. **Distance normalization**: Every finite two-distance set with `|X| ≥ 2` either is
   equidistant or realizes two distinct positive distances `0 < a < b = diam X`.
2. **Equidistant bound**: Every equidistant subset of `ℝ^d` has at most `d + 1` points
   (proved via positive definiteness of the centered Gram form).
3. **Blokhuis's 1984 absolute bound**: Every two-distance set `X ⊂ ℝ^d` satisfies
   `|X| ≤ (d + 2).choose 2` (proved in full via linear independence of the Blokhuis
   quartics `f_x(y) = (‖y - x‖² - a²)(‖y - x‖² - b²)` together with the `d + 1` affine
   coordinate functions inside a `((d + 2).choose 2 + d + 1)`-dimensional function space).
4. **Full discharge of trivial and low-dimensional regimes**:
   - Every set with `|X| ≤ d + 1` (including all equidistant sets) is trivially partitioned
     into `d + 1` singletons of diameter `0 < diam X`.
   - Dimensions `d = 0` and `d = 1` are completely discharged unconditionally.
5. **Diameter-graph chromatic equivalence**: For `0 < a < b = diam X`, partitioning `X`
   into `d + 1` subsets of strictly smaller diameter is equivalent to a proper `(d + 1)`-coloring
   of the diameter graph (`dist x y = b`).

This reduces `OMA.S_arxiv_2511_03668.main` to diameter-graph `(d + 1)`-colorability on
two-distance sets with `d + 2 ≤ |X| ≤ (d + 2).choose 2` in:
- `H1`: the classical low dimensions `d ∈ {2, 3}` (where `|X| ≤ 5` in `ℝ²` and `|X| ≤ 6` in `ℝ³`);
- `H2`: the open range `4 ≤ d ≤ 63`.
-/

namespace OMA.R_arxiv_2511_03668_R3

open OMA.S_arxiv_2511_03668
open scoped BigOperators RealInnerProductSpace

/-- Squared Euclidean distance on `EuclideanSpace ℝ (Fin d)` as a sum of squared
coordinate differences. -/
private theorem dist_sq_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist x y ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin d)` as a sum of coordinate squares. -/
private theorem norm_sq_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  have h := dist_sq_eq_sum x 0
  simpa [dist_zero_right] using h

/-- Inner product on `EuclideanSpace ℝ (Fin d)` in coordinates. -/
private theorem inner_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Polarization identity `‖x - y‖² = ‖x‖² - 2 ⟨x, y⟩ + ‖y‖²`. -/
private theorem dist_sq_expand {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist y x ^ 2 = ‖y‖ ^ 2 - 2 * (∑ i : Fin d, x i * y i) + ‖x‖ ^ 2 := by
  rw [dist_sq_eq_sum, norm_sq_eq_sum y, norm_sq_eq_sum x]
  have hpt : ∀ i : Fin d, (y i - x i) ^ 2 = (y i) ^ 2 - 2 * (x i * y i) + (x i) ^ 2 := by
    intro i; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- An equidistant subset of `ℝ^d` has cardinality at most `d + 1`. -/
private theorem equidistant_card_le {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (a : ℝ)
    (ha : 0 < a) (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a) :
    X.card ≤ d + 1 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let Y : Finset (EuclideanSpace ℝ (Fin d)) := X.erase x₀
  have hcard : X.card = Y.card + 1 := (Finset.card_erase_add_one hx₀).symm
  rw [hcard]
  have hinner : ∀ u ∈ Y, ∀ v ∈ Y,
      inner ℝ (u - x₀) (v - x₀) = if u = v then a ^ 2 else a ^ 2 / 2 := by
    intro u hu v hv
    have huX : u ∈ X := Finset.mem_of_mem_erase hu
    have hvX : v ∈ X := Finset.mem_of_mem_erase hv
    have hu0 : u ≠ x₀ := Finset.ne_of_mem_erase hu
    have hv0 : v ≠ x₀ := Finset.ne_of_mem_erase hv
    have hdu : dist u x₀ = a := hdist u huX x₀ hx₀ hu0
    have hdv : dist v x₀ = a := hdist v hvX x₀ hx₀ hv0
    have hpol : 2 * inner ℝ (u - x₀) (v - x₀) =
        dist u x₀ ^ 2 + dist v x₀ ^ 2 - dist u v ^ 2 := by
      rw [inner_eq_sum, dist_sq_eq_sum u x₀, dist_sq_eq_sum v x₀, dist_sq_eq_sum u v,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [PiLp.sub_apply]
      ring
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      rw [dist_self, hdu] at hpol
      linarith
    · rw [if_neg huv]
      rw [hdu, hdv, hdist u huX v hvX huv] at hpol
      linarith
  let vec : Y → EuclideanSpace ℝ (Fin d) := fun u => u.1 - x₀
  have hli : LinearIndependent ℝ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnorm0 : ‖∑ u : Y, c u • vec u‖ ^ 2 = 0 := by
      rw [hc, norm_zero, zero_pow (by norm_num)]
    have hexp : ‖∑ u : Y, c u • vec u‖ ^ 2 =
        (a ^ 2 / 2) * (∑ u : Y, (c u) ^ 2) + (a ^ 2 / 2) * (∑ u : Y, c u) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hsub : ∀ u v : Y,
          c u * (c v * inner ℝ (vec u) (vec v)) =
          (a ^ 2 / 2) * (c u * c v) + if u = v then (a ^ 2 / 2) * (c u) ^ 2 else 0 := by
        intro u v
        have hi := hinner u.1 u.2 v.1 v.2
        change inner ℝ (vec u) (vec v) = _ at hi
        rw [hi]
        by_cases huv : u = v
        · subst huv; simp; ring
        · have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          simp [huv, hne]; ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    rw [hexp] at hnorm0
    have ha2 : 0 < a ^ 2 / 2 := by positivity
    have hsum_sq_le : (a ^ 2 / 2) * (∑ u : Y, (c u) ^ 2) ≤ 0 := by
      have hnn : 0 ≤ (a ^ 2 / 2) * (∑ u : Y, c u) ^ 2 := by positivity
      linarith
    have hsum_sq_eq : ∑ u : Y, (c u) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ u : Y, (c u) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    intro u
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (c v)).mp hsum_sq_eq u (Finset.mem_univ u)
    exact sq_eq_zero_iff.mp h0
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hle
  omega

/-- Index type for the Blokhuis spanning family of size `(d + 2).choose 2 + (d + 1)`. -/
private abbrev BlokhuisIdx (d : ℕ) : Type :=
  Unit ⊕ Fin d ⊕ {p : Fin d × Fin d // p.1 ≤ p.2} ⊕ Fin d ⊕ Unit

/-- Spanning family of functions on `ℝ^d` containing all Blokhuis quartics and affine
functions. -/
private noncomputable def blokhuisBasis (d : ℕ) : BlokhuisIdx d → EuclideanSpace ℝ (Fin d) → ℝ
  | Sum.inl () => fun y => ‖y‖ ^ 4
  | Sum.inr (Sum.inl i) => fun y => ‖y‖ ^ 2 * y i
  | Sum.inr (Sum.inr (Sum.inl p)) => fun y => y p.1.1 * y p.1.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => fun y => y i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun _ => 1

/-- Cardinality of the Blokhuis index type is `(d + 2).choose 2 + d + 1`. -/
private theorem card_blokhuisIdx (d : ℕ) :
    Fintype.card (BlokhuisIdx d) = (d + 2).choose 2 + d + 1 := by
  have hpairs : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = (d + 1).choose 2 := by
    let P := {p : Fin d × Fin d // p.1 ≤ p.2}
    let Q := {s : Finset (Fin (d + 1)) // s ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard 2}
    let g : P → Q := fun p =>
      ⟨{Fin.castSucc p.1.1, p.1.2.succ}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          have hle : p.1.1.val ≤ p.1.2.val := p.2
          omega)⟩⟩
    have hbij : Function.Bijective g := by
      constructor
      · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, e⟩, hce⟩ heq
        have hset : ({Fin.castSucc a, b.succ} : Finset (Fin (d + 1))) = {Fin.castSucc c, e.succ} :=
          congrArg Subtype.val heq
        have hlt1 : Fin.castSucc a < b.succ := by
          change a.val < b.val + 1; have : a.val ≤ b.val := hab; omega
        have hlt2 : Fin.castSucc c < e.succ := by
          change c.val < e.val + 1; have : c.val ≤ e.val := hce; omega
        have ha : Fin.castSucc a ∈ ({Fin.castSucc c, e.succ} : Finset (Fin (d + 1))) :=
          hset ▸ Finset.mem_insert_self _ _
        have hb : b.succ ∈ ({Fin.castSucc c, e.succ} : Finset (Fin (d + 1))) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with hac | hae <;> rcases hb with hbc | hbe
        · have h1 : a.val = c.val := by simpa using congrArg Fin.val hac
          have h2 : c.val = b.val + 1 := by simpa using congrArg Fin.val hbc.symm
          have : a.val ≤ b.val := hab
          omega
        · exact Subtype.ext (Prod.ext (Fin.castSucc_injective d hac) (Fin.succ_injective d hbe))
        · have h1 : a.val = e.val + 1 := by simpa using congrArg Fin.val hae
          have h2 : b.val + 1 = c.val := by simpa using congrArg Fin.val hbc
          have : a.val ≤ b.val := hab
          have : c.val ≤ e.val := hce
          omega
        · have h1 : a.val = e.val + 1 := by simpa using congrArg Fin.val hae
          have h2 : b.val + 1 = e.val + 1 := by simpa using congrArg Fin.val hbe
          have : a.val ≤ b.val := hab
          omega
      · rintro ⟨s, hs⟩
        have hcard2 : s.card = 2 := (Finset.mem_powersetCard.mp hs).2
        rcases Finset.card_eq_two.mp hcard2 with ⟨u, v, huv, rfl⟩
        have hpair_mem : ∀ (x y : Fin (d + 1)) (hxy : x ≠ y),
            x < y → ∃ p : P, g p = ⟨{x, y}, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, Finset.card_pair hxy⟩⟩ := by
          intro x y hxy hlt
          have hx : x.val < d := by have := y.isLt; have : x.val < y.val := hlt; omega
          let a : Fin d := ⟨x.val, hx⟩
          let b : Fin d := ⟨y.val - 1, by have := y.isLt; omega⟩
          have hab : a ≤ b := by change x.val ≤ y.val - 1; have : x.val < y.val := hlt; omega
          refine ⟨⟨(a, b), hab⟩, Subtype.ext ?_⟩
          have hxa : Fin.castSucc a = x := Fin.ext rfl
          have hyb : b.succ = y := Fin.ext (by simp [b]; have : x.val < y.val := hlt; omega)
          simp [g, hxa, hyb]
        rcases lt_or_gt_of_ne huv with hlt | hgt
        · obtain ⟨p, hp⟩ := hpair_mem u v huv hlt
          exact ⟨p, hp⟩
        · obtain ⟨p, hp⟩ := hpair_mem v u huv.symm hgt
          refine ⟨p, Subtype.ext ?_⟩
          have hv := congrArg Subtype.val hp
          dsimp at hv ⊢
          rw [hv, Finset.pair_comm]
    rw [Fintype.card_of_bijective hbij, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  simp only [BlokhuisIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hpairs]
  have hch : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
    have h1 : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ (d + 1) 1
    rw [Nat.choose_one_right] at h1
    omega
  omega

/-- Every Blokhuis quartic `y ↦ (dist y x ^ 2 - a ^ 2) * (dist y x ^ 2 - b ^ 2)` lies in
the span of `blokhuisBasis d`. -/
private theorem blokhuis_quartic_mem_span {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    (fun y : EuclideanSpace ℝ (Fin d) => (dist y x ^ 2 - a ^ 2) * (dist y x ^ 2 - b ^ 2)) ∈
      Submodule.span ℝ (Set.range (blokhuisBasis d)) := by
  let S := Submodule.span ℝ (Set.range (blokhuisBasis d))
  have hmem : ∀ idx : BlokhuisIdx d, blokhuisBasis d idx ∈ S :=
    fun idx => Submodule.subset_span ⟨idx, rfl⟩
  have h_y4 : (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 4) ∈ S := hmem (Sum.inl ())
  have h_y2yi : ∀ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 * y i) ∈ S :=
    fun i => hmem (Sum.inr (Sum.inl i))
  have h_yiyj : ∀ i j : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i * y j) ∈ S := by
    intro i j
    by_cases hle : i ≤ j
    · exact hmem (Sum.inr (Sum.inr (Sum.inl ⟨(i, j), hle⟩)))
    · have hle' : j ≤ i := le_of_not_ge hle
      have heq : (fun y : EuclideanSpace ℝ (Fin d) => y i * y j) =
          blokhuisBasis d (Sum.inr (Sum.inr (Sum.inl ⟨(j, i), hle'⟩))) := by
        ext y; simp [blokhuisBasis, mul_comm]
      rw [heq]; exact hmem _
  have h_yi : ∀ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) => y i) ∈ S :=
    fun i => hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  have h_one : (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) ∈ S :=
    hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
  let c : ℝ := 2 * ‖x‖ ^ 2 - a ^ 2 - b ^ 2
  let k : ℝ := (‖x‖ ^ 2 - a ^ 2) * (‖x‖ ^ 2 - b ^ 2)
  have hdecomp :
      (fun y : EuclideanSpace ℝ (Fin d) => (dist y x ^ 2 - a ^ 2) * (dist y x ^ 2 - b ^ 2)) =
      (fun y => ‖y‖ ^ 4) +
      (∑ i : Fin d, (-4 * x i) • (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 * y i)) +
      (∑ i : Fin d, ∑ j : Fin d, (4 * x i * x j) • (fun y : EuclideanSpace ℝ (Fin d) => y i * y j)) +
      (∑ i : Fin d, c • (fun y : EuclideanSpace ℝ (Fin d) => y i * y i)) +
      (∑ i : Fin d, (-2 * c * x i) • (fun y : EuclideanSpace ℝ (Fin d) => y i)) +
      k • (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) := by
    ext y
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [dist_sq_expand x y]
    have hsq_lin : (∑ i : Fin d, x i * y i) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (x i * x j) * (y i * y j) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hny2 : ‖y‖ ^ 2 = ∑ i : Fin d, y i * y i := by
      rw [norm_sq_eq_sum]
      refine Finset.sum_congr rfl fun i _ => sq (y i)
    have hs1 : ∑ i : Fin d, (-4 * x i) * (‖y‖ ^ 2 * y i) =
        -4 * ‖y‖ ^ 2 * (∑ i : Fin d, x i * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hs2 : ∑ i : Fin d, ∑ j : Fin d, (4 * x i * x j) * (y i * y j) =
        4 * (∑ i : Fin d, x i * y i) ^ 2 := by
      rw [hsq_lin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs3 : ∑ i : Fin d, c * (y i * y i) = c * ‖y‖ ^ 2 := by
      rw [hny2, Finset.mul_sum]
    have hs4 : ∑ i : Fin d, (-2 * c * x i) * y i = -2 * c * (∑ i : Fin d, x i * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hs1, hs2, hs3, hs4]
    dsimp only [c, k]
    ring
  rw [hdecomp]
  refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem h_y4 ?_) ?_) ?_) ?_) ?_
  · exact S.sum_mem fun i _ => S.smul_mem _ (h_y2yi i)
  · exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (h_yiyj i j)
  · exact S.sum_mem fun i _ => S.smul_mem _ (h_yiyj i i)
  · exact S.sum_mem fun i _ => S.smul_mem _ (h_yi i)
  · exact S.smul_mem _ h_one

/-- Five-point extraction of the degree-4 and degree-3 coefficients of a vanishing real quartic. -/
private theorem quartic_vanish_top_two {A B C D E : ℝ}
    (h : ∀ t : ℝ, A * t ^ 4 + B * t ^ 3 + C * t ^ 2 + D * t + E = 0) :
    A = 0 ∧ B = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  norm_num at h0 h1 hm1 h2 hm2
  constructor <;> linarith

/-- Blokhuis's 1984 theorem: every two-distance set in `ℝ^d` has at most `(d + 2).choose 2`
points. -/
theorem blokhuis_bound {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h2 : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    X.card ≤ (d + 2).choose 2 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hle1 : X.card ≤ 1 := by
      have hsub : X ⊆ ({0} : Finset (EuclideanSpace ℝ (Fin 0))) := by
        intro x _
        rw [Finset.mem_singleton]
        ext i; exact Fin.elim0 i
      simpa using Finset.card_le_card hsub
    exact le_trans hle1 (by decide)
  let V := Submodule.span ℝ (Set.range (blokhuisBasis d))
  let f : X → EuclideanSpace ℝ (Fin d) → ℝ := fun x y =>
    (dist y x.1 ^ 2 - a ^ 2) * (dist y x.1 ^ 2 - b ^ 2)
  let F : (X ⊕ Fin d ⊕ Unit) → V := fun idx =>
    match idx with
    | Sum.inl x => ⟨f x, blokhuis_quartic_mem_span x.1 a b⟩
    | Sum.inr (Sum.inl i) =>
        ⟨fun y => y i, Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl i))), rfl⟩⟩
    | Sum.inr (Sum.inr ()) =>
        ⟨fun _ => 1, Submodule.subset_span ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), rfl⟩⟩
  have hli : LinearIndependent ℝ F := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hzero
    let c : X → ℝ := fun x => coeff (Sum.inl x)
    let α : Fin d → ℝ := fun i => coeff (Sum.inr (Sum.inl i))
    let β : ℝ := coeff (Sum.inr (Sum.inr ()))
    have hval : ∀ y : EuclideanSpace ℝ (Fin d),
        (∑ x : X, c x * f x y) + (∑ i : Fin d, α i * y i) + β = 0 := by
      intro y
      have h0 : ((∑ idx : X ⊕ Fin d ⊕ Unit, coeff idx • F idx : V) :
          EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
        rw [hzero]; rfl
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, F] at h0
      simpa [c, α, β, add_assoc] using h0
    have htop : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        (∑ x : X, c x) = 0 ∧ (∑ x : X, c x * (∑ i : Fin d, x.1 i * v i)) = 0 := by
      intro v hv
      have hq : ∀ t : ℝ,
          (∑ x : X, c x) * t ^ 4 +
          (-4 * ∑ x : X, c x * (∑ i : Fin d, x.1 i * v i)) * t ^ 3 +
          (∑ x : X, c x * (4 * (∑ i : Fin d, x.1 i * v i) ^ 2 + (2 * ‖x.1‖ ^ 2 - a ^ 2 - b ^ 2))) * t ^ 2 +
          ((∑ x : X, c x * (-2 * (2 * ‖x.1‖ ^ 2 - a ^ 2 - b ^ 2) * (∑ i : Fin d, x.1 i * v i))) +
            ∑ i : Fin d, α i * v i) * t +
          ((∑ x : X, c x * ((‖x.1‖ ^ 2 - a ^ 2) * (‖x.1‖ ^ 2 - b ^ 2))) + β) = 0 := by
        intro t
        have ht := hval (t • v)
        have hnv : ‖t • v‖ ^ 2 = t ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
        have hlin : ∀ x : EuclideanSpace ℝ (Fin d),
            ∑ i : Fin d, x i * (t • v) i = t * (∑ i : Fin d, x i * v i) := by
          intro x
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by simp [PiLp.smul_apply]; ring
        have hfx : ∀ x : X,
            c x * f x (t • v) =
            c x * t ^ 4 +
            (-4 * (c x * ∑ i : Fin d, x.1 i * v i)) * t ^ 3 +
            (c x * (4 * (∑ i : Fin d, x.1 i * v i) ^ 2 + (2 * ‖x.1‖ ^ 2 - a ^ 2 - b ^ 2))) * t ^ 2 +
            (c x * (-2 * (2 * ‖x.1‖ ^ 2 - a ^ 2 - b ^ 2) * (∑ i : Fin d, x.1 i * v i))) * t +
            c x * ((‖x.1‖ ^ 2 - a ^ 2) * (‖x.1‖ ^ 2 - b ^ 2)) := by
          intro x
          dsimp only [f]
          rw [dist_sq_expand x.1 (t • v), hnv, hlin x.1]
          ring
        have hα : ∑ i : Fin d, α i * (t • v) i = (∑ i : Fin d, α i * v i) * t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [PiLp.smul_apply]; ring
        simp_rw [hfx, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at ht
        rw [hα] at ht
        linarith
      obtain ⟨hA, hB⟩ := quartic_vanish_top_two hq
      exact ⟨hA, by linarith⟩
    have hunit : ∀ i : Fin d, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      intro i
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
    have hsum_c : ∑ x : X, c x = 0 := (htop (EuclideanSpace.single ⟨0, hdpos⟩ 1) (hunit _)).1
    have hsum_cx : ∀ i : Fin d, ∑ x : X, c x * x.1 i = 0 := by
      intro i
      have hi := (htop (EuclideanSpace.single i 1) (hunit i)).2
      have hcoord : ∀ x : X, ∑ j : Fin d, x.1 j * (EuclideanSpace.single i (1 : ℝ)) j = x.1 i := by
        intro x
        have hpt : ∀ j : Fin d, x.1 j * (EuclideanSpace.single i (1 : ℝ)) j =
            if j = i then x.1 i else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [hpt]
        simp
      simp_rw [hcoord] at hi
      exact hi
    have hc_sq : a ^ 2 * b ^ 2 * (∑ x : X, (c x) ^ 2) = 0 := by
      have htot : ∑ x : X, c x * ((∑ z : X, c z * f z x.1) + (∑ i : Fin d, α i * x.1 i) + β) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hval x.1, mul_zero]
      have hfx : ∀ x : X, ∑ z : X, c z * f z x.1 = c x * (a ^ 2 * b ^ 2) := by
        intro x
        have hpt : ∀ z : X, c z * f z x.1 = if z = x then c x * (a ^ 2 * b ^ 2) else 0 := by
          intro z
          by_cases hzx : z = x
          · subst hzx
            simp [f, dist_self]
          · rw [if_neg hzx]
            have hne : x.1 ≠ z.1 := fun h => hzx (Subtype.ext h.symm)
            rcases h2 x.1 x.2 z.1 z.2 hne with hda | hdb
            · simp [f, hda]
            · simp [f, hdb]
        simp_rw [hpt]
        simp
      simp_rw [hfx, mul_add, Finset.sum_add_distrib] at htot
      have h1 : ∑ x : X, c x * (c x * (a ^ 2 * b ^ 2)) = a ^ 2 * b ^ 2 * ∑ x : X, (c x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have h2' : ∑ x : X, c x * ∑ i : Fin d, α i * x.1 i = 0 := by
        calc ∑ x : X, c x * ∑ i : Fin d, α i * x.1 i
            = ∑ x : X, ∑ i : Fin d, α i * (c x * x.1 i) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin d, α i * ∑ x : X, c x * x.1 i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          _ = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              change α i * (∑ x : X, c x * x.1 i) = 0
              rw [hsum_cx i, mul_zero]
      have h3 : ∑ x : X, c x * β = 0 := by
        rw [← Finset.sum_mul, hsum_c, zero_mul]
      linarith
    have hc_zero : ∀ x : X, c x = 0 := by
      have hab : a ^ 2 * b ^ 2 ≠ 0 := by positivity
      have hsq0 : ∑ x : X, (c x) ^ 2 = 0 := (mul_eq_zero.mp hc_sq).resolve_left hab
      intro x
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg (c z)).mp hsq0 x (Finset.mem_univ x))
    have hβ_zero : β = 0 := by
      have h0 := hval 0
      simp [hc_zero] at h0
      exact h0
    have hα_zero : ∀ i : Fin d, α i = 0 := by
      intro i
      have hi := hval (EuclideanSpace.single i 1)
      simp only [hc_zero, zero_mul, Finset.sum_const_zero, zero_add, hβ_zero, add_zero] at hi
      have hpt : ∀ j : Fin d, α j * (EuclideanSpace.single i (1 : ℝ)) j = if j = i then α i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      simp_rw [hpt] at hi
      simpa using hi
    rintro (x | i | ⟨⟩)
    · exact hc_zero x
    · exact hα_zero i
    · exact hβ_zero
  have : Module.Finite ℝ V := Module.Finite.span_of_finite ℝ (Set.finite_range (blokhuisBasis d))
  have hfin_V : Module.finrank ℝ V ≤ Fintype.card (BlokhuisIdx d) := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range (blokhuisBasis d))
    calc Module.finrank ℝ V
        ≤ (Set.range (blokhuisBasis d)).toFinset.card := by simpa [V] using hle
      _ ≤ Fintype.card (BlokhuisIdx d) := by
          have := Finset.card_image_le (s := Finset.univ) (f := blokhuisBasis d)
          have heq : (Set.range (blokhuisBasis d)).toFinset = Finset.univ.image (blokhuisBasis d) := by
            ext fn; simp
          rw [heq]
          simpa using this
  have hcard_li := hli.fintype_card_le_finrank
  have htot := le_trans hcard_li hfin_V
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_unit,
    card_blokhuisIdx d] at htot
  omega

/-- Any finite subset of size at most `d + 1` with positive diameter can be partitioned
into `d + 1` singletons of strictly smaller diameter. -/
private theorem borsuk_of_card_le {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (hcard2 : 2 ≤ X.card) (hle : X.card ≤ d + 1) :
    ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1), ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have hdiam_pos : 0 < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.diam_pos ⟨x₁, hx₁, x₂, hx₂, hne⟩ X.finite_toSet.isBounded
  let e : X ≃ Fin X.card := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  let f : EuclideanSpace ℝ (Fin d) → Fin (d + 1) := fun x =>
    if hx : x ∈ X then ⟨(e ⟨x, hx⟩).val, Nat.lt_of_lt_of_le (e ⟨x, hx⟩).isLt hle⟩
    else ⟨0, Nat.succ_pos d⟩
  refine ⟨f, fun i => ?_⟩
  have hsub : Set.Subsingleton {x | x ∈ X ∧ f x = i} := by
    intro u hu v hv
    have hu_eq : f u = i := hu.2
    have hv_eq : f v = i := hv.2
    simp only [f, dif_pos hu.1, dif_pos hv.1] at hu_eq hv_eq
    have he : e ⟨u, hu.1⟩ = e ⟨v, hv.1⟩ := Fin.ext (by
      have h1 := congrArg Fin.val hu_eq
      have h2 := congrArg Fin.val hv_eq
      dsimp at h1 h2
      omega)
    exact congrArg Subtype.val (e.injective he)
  rw [Metric.diam_subsingleton hsub]
  exact hdiam_pos

/-- Normalization of a non-equidistant two-distance set to `0 < a < b = diam X`. -/
private theorem normalize_two_dist {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (h2 : 2 ≤ X.card)
    (hpairs : ∃ a b : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    (∃ a : ℝ, 0 < a ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a) ∨
    (∃ a b : ℝ, 0 < a ∧ a < b ∧ b = Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) := by
  classical
  obtain ⟨x₀, hx₀, y₀, hy₀, hne0⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  let b := Metric.diam (X : Set (EuclideanSpace ℝ (Fin d)))
  have hbd := X.finite_toSet.isBounded
  have hb_pos : 0 < b := Metric.diam_pos ⟨x₀, hx₀, y₀, hy₀, hne0⟩ hbd
  by_cases hsmall : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ dist u v < b
  · right
    obtain ⟨u, hu, v, hv, huv, hlt⟩ := hsmall
    refine ⟨dist u v, b, dist_pos.mpr huv, hlt, rfl, ?_⟩
    obtain ⟨r, s, hrs⟩ := hpairs
    intro x hx y hy hxy
    by_cases hdx : dist x y = dist u v
    · exact Or.inl hdx
    · right
      apply le_antisymm (Metric.dist_le_diam_of_mem hbd hx hy)
      by_contra hlt2
      push Not at hlt2
      have hub : b ≤ max (dist u v) (dist x y) := by
        apply Metric.diam_le_of_forall_dist_le (le_max_of_le_left dist_nonneg)
        intro p hp q hq
        by_cases hpq : p = q
        · subst hpq; simp [le_max_of_le_left dist_nonneg]
        · have h1 := hrs u hu v hv huv
          have h2' := hrs x hx y hy hxy
          have h3 := hrs p hp q hq hpq
          have heither : dist p q = dist u v ∨ dist p q = dist x y := by
            rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> rcases h3 with h3 | h3
            all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith) | exact absurd (by linarith) hdx
          rcases heither with h' | h'
          · rw [h']; exact le_max_left _ _
          · rw [h']; exact le_max_right _ _
      exact not_lt_of_ge hub (max_lt hlt hlt2)
  · left
    push Not at hsmall
    refine ⟨b, hb_pos, fun x hx y hy hxy => le_antisymm
      (Metric.dist_le_diam_of_mem hbd hx hy) (hsmall x hx y hy hxy)⟩

/-- A proper `(d + 1)`-coloring of the diameter graph yields a Borsuk partition of a
two-distance set. -/
private theorem borsuk_of_diam_coloring {d : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b = Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))))
    (hdist : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b)
    (hcol : ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y) :
    ∃ f : EuclideanSpace ℝ (Fin d) → Fin (d + 1), ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  obtain ⟨c, hc⟩ := hcol
  let f : EuclideanSpace ℝ (Fin d) → Fin (d + 1) := fun x =>
    if hx : x ∈ X then c ⟨x, hx⟩ else ⟨0, Nat.succ_pos d⟩
  refine ⟨f, fun i => ?_⟩
  rw [← hb]
  have hle : Metric.diam {x | x ∈ X ∧ f x = i} ≤ a := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt ha)
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp [le_of_lt ha]
    · rcases hdist x hx.1 y hy.1 hxy with hda | hdb
      · exact le_of_eq hda
      · exfalso
        have hfx : f x = i := hx.2
        have hfy : f y = i := hy.2
        simp only [f, dif_pos hx.1, dif_pos hy.1] at hfx hfy
        exact hc ⟨x, hx.1⟩ ⟨y, hy.1⟩ hdb (hfx.trans hfy.symm)
  exact lt_of_le_of_lt hle hab

/-- Full unconditional discharge of dimension `d = 1` (using Blokhuis `|X| ≤ 3`). -/
private theorem borsuk_dim_one (X : Finset (EuclideanSpace ℝ (Fin 1)))
    (h2 : 2 ≤ X.card)
    (hpairs : ∃ a b : ℝ, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) :
    ∃ f : EuclideanSpace ℝ (Fin 1) → Fin 2, ∀ i,
      Metric.diam {x | x ∈ X ∧ f x = i} < Metric.diam (X : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  rcases normalize_two_dist X h2 hpairs with ⟨a, ha, heq⟩ | ⟨a, b, ha, hab, hb, hdist⟩
  · exact borsuk_of_card_le X h2 (equidistant_card_le X a ha heq)
  · have hblk : X.card ≤ 3 := by
      have h := blokhuis_bound X a b ha (lt_trans ha hab) hdist
      simpa using h
    by_cases hle2 : X.card ≤ 2
    · exact borsuk_of_card_le X h2 hle2
    · have hcard3 : X.card = 3 := by omega
      apply borsuk_of_diam_coloring X ha hab hb hdist
      obtain ⟨p, q, r, hpq, hpr, hqr, hXeq⟩ := Finset.card_eq_three.mp hcard3
      have hdist1 : ∀ u v : EuclideanSpace ℝ (Fin 1), dist u v = |u 0 - v 0| := by
        intro u v
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
      have hne_coord : ∀ u v : EuclideanSpace ℝ (Fin 1), u ≠ v → u 0 ≠ v 0 := by
        intro u v huv hc
        apply huv; ext i; fin_cases i; exact hc
      have hno_tri : ∀ u v w : EuclideanSpace ℝ (Fin 1),
          dist u v = b → dist v w = b → dist u w = b → False := by
        intro u v w huv hvw huw
        rw [hdist1] at huv hvw huw
        have h1 : u 0 - v 0 = b ∨ u 0 - v 0 = -b := abs_eq (le_of_lt (lt_trans ha hab)) |>.mp huv
        have h2' : v 0 - w 0 = b ∨ v 0 - w 0 = -b := abs_eq (le_of_lt (lt_trans ha hab)) |>.mp hvw
        have h3 : u 0 - w 0 = b ∨ u 0 - w 0 = -b := abs_eq (le_of_lt (lt_trans ha hab)) |>.mp huw
        rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> rcases h3 with h3 | h3 <;> linarith
      -- Since {p, q, r} has no triangle of distance b, some pair has distance ≠ b; color them 0 and the third 1.
      have hpair : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ dist u v ≠ b := by
        by_contra hall
        push Not at hall
        have hpX : p ∈ X := by rw [hXeq]; simp
        have hqX : q ∈ X := by rw [hXeq]; simp
        have hrX : r ∈ X := by rw [hXeq]; simp
        exact hno_tri p q r (hall p hpX q hqX hpq) (hall q hqX r hrX hqr) (hall p hpX r hrX hpr)
      obtain ⟨u, hu, v, hv, huv, hduv⟩ := hpair
      refine ⟨fun x => if x.1 = u ∨ x.1 = v then 0 else 1, fun x y hxy => ?_⟩
      have hne_xy : x.1 ≠ y.1 := by
        intro heq; rw [heq, dist_self] at hxy; linarith
      have hmem3 : ∀ z ∈ X, z = p ∨ z = q ∨ z = r := by
        intro z hz; rw [hXeq] at hz; simpa using hz
      have hx_mem : x.1 = p ∨ x.1 = q ∨ x.1 = r := hmem3 x.1 x.2
      have hy_mem : y.1 = p ∨ y.1 = q ∨ y.1 = r := hmem3 y.1 y.2
      have hu_mem : u = p ∨ u = q ∨ u = r := hmem3 u hu
      have hv_mem : v = p ∨ v = q ∨ v = r := hmem3 v hv
      by_cases hxuv : x.1 = u ∨ x.1 = v <;> by_cases hyuv : y.1 = u ∨ y.1 = v
      · exfalso
        rcases hxuv with hxu | hxv <;> rcases hyuv with hyu | hyv
        · exact hne_xy (hxu.trans hyu.symm)
        · rw [hxu, hyv] at hxy; exact hduv hxy
        · rw [hxv, hyu, dist_comm] at hxy; exact hduv hxy
        · exact hne_xy (hxv.trans hyv.symm)
      · simp [hxuv, hyuv]
      · simp [hxuv, hyuv]
      · exfalso
        push Not at hxuv hyuv
        have hthird : x.1 = y.1 := by
          rcases hu_mem with rfl | rfl | rfl <;> rcases hv_mem with rfl | rfl | rfl
          all_goals try exact absurd rfl huv
          all_goals
            rcases hx_mem with hx | hx | hx <;> rcases hy_mem with hy | hy | hy
            all_goals first
              | exact absurd hx hxuv.1
              | exact absurd hx hxuv.2
              | exact absurd hy hyuv.1
              | exact absurd hy hyuv.2
              | exact hx.trans hy.symm
        exact hne_xy hthird

/-- Classical low dimensions `d ∈ {2, 3}`: diameter-graph `(d + 1)`-colorability for
two-distance sets of size `d + 2 ≤ |X| ≤ (d + 2).choose 2`. -/
def H1 : Prop :=
  ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ (d + 2).choose 2 →
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

/-- Open intermediate dimensions `4 ≤ d ≤ 63`: diameter-graph `(d + 1)`-colorability for
two-distance sets of size `d + 2 ≤ |X| ≤ (d + 2).choose 2`. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ (d + 2).choose 2 →
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_03668.main := by
  intro h1 h2 d hd X hcard2 hpairs
  by_cases hd0 : d = 0
  · subst hd0
    have hle1 : X.card ≤ 1 := by
      have hsub : X ⊆ ({0} : Finset (EuclideanSpace ℝ (Fin 0))) := by
        intro x _
        rw [Finset.mem_singleton]
        ext i; exact Fin.elim0 i
      simpa using Finset.card_le_card hsub
    omega
  by_cases hd1 : d = 1
  · subst hd1
    exact borsuk_dim_one X hcard2 hpairs
  rcases normalize_two_dist X hcard2 hpairs with ⟨a, ha, heq⟩ | ⟨a, b, ha, hab, hb, hdist⟩
  · exact borsuk_of_card_le X hcard2 (equidistant_card_le X a ha heq)
  · by_cases hsmall : X.card ≤ d + 1
    · exact borsuk_of_card_le X hcard2 hsmall
    · have hge : d + 2 ≤ X.card := by omega
      have hblk : X.card ≤ (d + 2).choose 2 := blokhuis_bound X a b ha (lt_trans ha hab) hdist
      apply borsuk_of_diam_coloring X ha hab hb hdist
      by_cases hd23 : d = 2 ∨ d = 3
      · exact h1 d hd23 X hge hblk a b ha hab hdist
      · exact h2 d (by omega) hd X hge hblk a b ha hab hdist

end OMA.R_arxiv_2511_03668_R3
