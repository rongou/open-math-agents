import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1
import Mathlib

/-
A sparse criterion for the existence of the diagonal Ramsey growth constant.
Credit: @Eloitor

Write A(k) = log R(k) / k. Only values at 3^b * 2^a enter the hypotheses.
The dyadic rays may initially have different limits. A one-sided comparison
infinitely often between adjacent rays orders their limits. The tails of the
rays are dense on the logarithmic circle, so monotonicity of R interpolates
between them. We supply both exponential bounds unconditionally.

The link to problem 162 comes from its zero-density case. The limit here
is the existence part of Erdős problem 77 (https://www.erdosproblems.com/77).
The two remaining conditions are necessary as well: convergence along the
whole sequence gives a common limit on all rays, hence the comparison.
-/

open Filter Topology SimpleGraph Finset

namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1

/-- Each fixed dyadic ray has a growth rate, with no uniformity in b. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ l : ℝ, Tendsto (fun a : ℕ =>
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a)) atTop (𝓝 l)

/-- On each ray arbitrarily large samples lose arbitrarily little in
normalized logarithmic growth under tripling. -/
def H2 : Prop :=
  ∀ b : ℕ, ∀ ε : ℝ, 0 < ε → ∃ᶠ a : ℕ in atTop,
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a) ≤
    Real.log (diagonalRamsey (3^(b+1) * 2^a)) / ((3:ℝ)^(b+1) * 2^a) + ε

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos1029.erdos_1029.R1.lean#L24-L70 (via LTS Wiki)
lemma forcesClique_mono {n m k : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose (k : ℕ) :
    ∀ G : SimpleGraph (Fin ((k + k).choose k)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  classical
  intro G hG
  let c (s : Finset (Fin ((k + k).choose k))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_diagonalRamsey_iff (n k : ℕ) :
    n < diagonalRamsey k ↔
      ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k := by
  classical
  have heq : diagonalRamsey k = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [diagonalRamsey, classicalRamsey, graphRamsey,
      not_and_or, not_cliqueFree_iff_top_isContained]
  have hmem : diagonalRamsey k ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose k⟩
  have hiff : diagonalRamsey k ≤ n ↔
      ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) :=
    ⟨fun hn ↦ forcesClique_mono hn hmem, fun hn ↦ heq.trans_le (Nat.sInf_le hn)⟩
  rw [← not_le, hiff]
  simp

lemma ramsey_mono : Monotone diagonalRamsey := by
  intro m n h
  by_contra! hlt
  obtain ⟨G, hG, hc⟩ := (lt_diagonalRamsey_iff _ _).mp hlt
  exact (lt_irrefl _) ((lt_diagonalRamsey_iff _ n).mpr
    ⟨G, hG.mono h, hc.mono h⟩)

lemma ramsey_pos {k : ℕ} (hk : 0 < k) : 0 < diagonalRamsey k := by
  apply (lt_diagonalRamsey_iff _ _).mpr
  exact ⟨⊥, cliqueFree_of_card_lt (by simpa using hk), cliqueFree_of_card_lt (by simpa using hk)⟩

lemma ramsey_upper (k : ℕ) : diagonalRamsey k ≤ 4 ^ k := by
  have h : diagonalRamsey k ≤ (k + k).choose k := by
    by_contra! h
    obtain ⟨G, hG⟩ := (lt_diagonalRamsey_iff _ _).mp h
    exact forcesClique_choose k G hG
  exact h.trans ((Nat.choose_le_two_pow _ _).trans_eq (by rw [pow_add, ← mul_pow]; rfl))

/-- Count all Boolean colourings, including freely coloured loops. Specifying
one colour on a set E of edges removes exactly E.card binary choices. -/
lemma prescribed_card {α : Type} [Fintype α] [DecidableEq α] (E : Finset α) (b : Bool) :
    (Fintype.piFinset (fun e : α => if e ∈ E then {b} else (univ : Finset Bool))).card *
      2 ^ E.card = 2 ^ Fintype.card α := by
  rw [Fintype.card_piFinset]
  have h (e : α) : (if e ∈ E then {b} else (univ : Finset Bool)).card =
      if e ∈ E then 1 else 2 := by split <;> simp
  simp only [h, prod_ite (fun _ => (1:ℕ)) (fun _ => 2), prod_const_one, one_mul,
    prod_const, ← pow_add]
  have hc := card_filter_add_card_filter_not (s := univ) (fun e => e ∈ E)
  rw [filter_mem_eq_inter, univ_inter, card_univ, add_comm] at hc
  rw [hc]

lemma ramsey_union_bound (n k : ℕ) (h : n.choose k * 2 < 2 ^ k.choose 2) :
    n < diagonalRamsey k := by
  classical
  let edges (S : Finset (Fin n)) := S.sym2 \ S.image Sym2.diag
  have he (S : Finset (Fin n)) (hs : S.card = k) : (edges S).card = k.choose 2 := by
    have hsub : S.image Sym2.diag ⊆ S.sym2 := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact mk_mem_sym2_iff.mpr ⟨hx, hx⟩
    unfold edges
    rw [card_sdiff_of_subset hsub, card_sym2,
      card_image_of_injective _ Sym2.diag_injective, hs, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + k.choose 2 - k = k.choose 2
    omega
  let I := (univ : Finset (Fin n)).powersetCard k ×ˢ (univ : Finset Bool)
  let bad (p : Finset (Fin n) × Bool) :=
    Fintype.piFinset (fun e : Sym2 (Fin n) =>
      if e ∈ edges p.1 then {p.2} else (univ : Finset Bool))
  let M := 2 ^ Fintype.card (Sym2 (Fin n))
  have hbad : (I.biUnion bad).card < M := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℕ) ≤ 2 ^ k.choose 2 by simp)
    calc
      _ ≤ (∑ p ∈ I, (bad p).card) * 2 ^ k.choose 2 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ _p ∈ I, M := by
        rw [sum_mul]
        refine sum_congr rfl fun p hp => ?_
        have hpk := (mem_powersetCard.mp (mem_product.mp hp).1).2
        rw [← he p.1 hpk]
        exact prescribed_card _ _
      _ = n.choose k * 2 * M := by simp [I]
      _ < M * 2 ^ k.choose 2 := by rw [mul_comm M]; exact Nat.mul_lt_mul_of_pos_right h (by unfold M; positivity)
  have hne : ¬ (univ : Finset (Sym2 (Fin n) → Bool)) ⊆ I.biUnion bad := by
    intro hs
    apply hbad.not_ge
    simpa [M, Fintype.card_fun] using card_le_card hs
  obtain ⟨c, _, hc⟩ := not_subset.mp hne
  let G (b : Bool) := SimpleGraph.fromRel (fun x y : Fin n => c s(x,y) = b)
  have free (b : Bool) : (G b).CliqueFree k := by
    intro S hS
    apply hc
    refine mem_biUnion.mpr ⟨(S, b), mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hS.card_eq⟩, mem_univ _⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro e
    change c e ∈ if e ∈ edges S then {b} else (univ : Finset Bool)
    split
    · rename_i he
      obtain ⟨hin, hout⟩ := mem_sdiff.mp he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp hin
        have hxy : x ≠ y := by
          rintro rfl
          exact hout (mem_image.mpr ⟨x, hx, rfl⟩)
        have hadj := hS.isClique hx hy hxy
        have hswap : c s(y,x) = c s(x,y) := by rw [Sym2.eq_swap]
        simpa [G, SimpleGraph.fromRel_adj, hswap, hxy] using hadj
    · exact mem_univ _
  apply (lt_diagonalRamsey_iff n k).mpr
  refine ⟨G true, free true, ?_⟩
  rw [show (G true)ᶜ = G false from
    (OMA.R_Erdos162_erdos_162_R1_H2_R1.colourGraph_compl c).symm]
  exact free false

lemma ramsey_lower (m : ℕ) (hm : 1 ≤ m) : 2 ^ m < diagonalRamsey (2*m+2) := by
  apply ramsey_union_bound
  refine lt_of_le_of_lt (Nat.mul_le_mul_right 2 (Nat.choose_le_pow _ _)) ?_
  rw [← pow_mul, ← pow_succ, Nat.choose_two_right]
  apply pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
  rw [show 2*m+2-1 = 2*m+1 by omega, Nat.lt_div_iff_mul_lt (by decide : 0 < 2)]
  norm_num
  rw [Nat.lt_sub_iff_add_lt]
  nlinarith

/-- The order on the logarithmic circle is infinite by prime factorization. -/
lemma log_three_order :
    addOrderOf (Real.log 3 : AddCircle (Real.log 2)) = 0 := by
  let x : AddCircle (Real.log 2) := ↑(Real.log 3)
  by_contra hn
  have hn' : 0 < addOrderOf x := Nat.pos_of_ne_zero hn
  have h := addOrderOf_nsmul_eq_zero x
  change addOrderOf x • (↑(Real.log 3) : AddCircle (Real.log 2)) = 0 at h
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_of_pos_iff _
    (Real.log_pos (by norm_num)) (by
      rw [nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hn') (Real.log_pos (by norm_num)))] at h
  obtain ⟨m, hm⟩ := h
  rw [nsmul_eq_mul, nsmul_eq_mul, ← Real.log_pow, ← Real.log_pow] at hm
  have he : (2:ℝ) ^ m = 3 ^ addOrderOf x := Real.log_injOn_pos
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) hm
  have he' : (2:ℕ) ^ m = 3 ^ addOrderOf x := by exact_mod_cast he
  have hd : 3 ∣ (2:ℕ) ^ m := by rw [he']; exact dvd_pow_self 3 hn'.ne'
  exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Every tail of the family of rays supplies scales in any positive interval. -/
lemma dense_scales (x y : ℝ) (hx : 0 < x) (hxy : x < y) (B : ℕ) :
    ∃ b z : ℕ, B ≤ b ∧ x < (3:ℝ)^b / 2^z ∧ (3:ℝ)^b / 2^z < y := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : Fact (0 < Real.log 2) := ⟨hp⟩
  let a : AddCircle (Real.log 2) := ↑(Real.log 3)
  have hd : DenseRange (fun n : ℕ => n • a) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr log_three_order)
  have hd' : Dense ((fun t : ℝ => (↑t : AddCircle (Real.log 2))) ⁻¹'
      Set.range (fun n : ℕ => n • a)) :=
    QuotientAddGroup.dense_preimage_mk.mpr hd
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log y / Real.log 3)
  let K := max B N
  have hy : Real.log y < (K:ℝ) * Real.log 3 :=
    (div_lt_iff₀ h3).mp (hN.trans_le (by exact_mod_cast le_max_right B N))
  obtain ⟨t, ⟨n, hn⟩, htx, hty⟩ := hd'.exists_between
    (sub_lt_sub_right (Real.log_lt_log hx hxy) ((K:ℝ) * Real.log 3))
  have ht : t < 0 := by linarith
  change n • (↑(Real.log 3) : AddCircle (Real.log 2)) = ↑t at hn
  rw [← AddCircle.coe_nsmul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_of_pos_iff _ hp (by rw [nsmul_eq_mul]; nlinarith)] at hn
  obtain ⟨z, hz⟩ := hn
  simp only [nsmul_eq_mul] at hz
  refine ⟨K+n, z, (le_max_left _ _).trans (Nat.le_add_right _ _), ?_, ?_⟩
  · apply (Real.log_lt_log_iff hx (by positivity)).mp
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_add]
    linarith
  · apply (Real.log_lt_log_iff (by positivity) (hx.trans hxy)).mp
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_add]
    linarith

lemma bracket {l : ℕ → ℝ} {x L : ℝ} (hx : 0 < x) (hl : Tendsto l atTop (𝓝 L))
    {S : Set ℝ} (hS : S ∈ 𝓝 (x * L)) :
    (∃ b z : ℕ, (3:ℝ)^b / 2^z < x ∧ (3:ℝ)^b / 2^z * l b ∈ S) ∧
    (∃ b z : ℕ, x < (3:ℝ)^b / 2^z ∧ (3:ℝ)^b / 2^z * l b ∈ S) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => p.1 * p.2) (x,L) := by fun_prop
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hc.preimage_mem_nhds hS)
  obtain ⟨r, s, ⟨hr, hs⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU (Ioi_mem_nhds hx))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (show ∀ᶠ b in atTop, l b ∈ V from hl hV)
  have hr' : max r (x/2) < x := max_lt hr (half_lt_self hx)
  obtain ⟨b, z, hb, h1, h2⟩ := dense_scales _ _ (lt_max_of_lt_right (half_pos hx)) hr' B
  obtain ⟨c, w, hc', h3, h4⟩ := dense_scales _ _ hx hs B
  constructor
  · have hu := (hsub ⟨(le_max_left _ _).trans_lt h1, h2.trans hs⟩).1
    exact ⟨b, z, h2, hUV (a := ((3:ℝ)^b / 2^z, l b)) ⟨hu, hB b hb⟩⟩
  · have hu := (hsub ⟨hr.trans h3, h4⟩).1
    exact ⟨c, w, h3, hUV (a := ((3:ℝ)^c / 2^w, l c)) ⟨hu, hB c hc'⟩⟩

/-- Move a fixed ray to the scale of a varying dyadic block. -/
lemma shifted_ray {A : ℕ → ℝ} {l : ℕ → ℝ}
    (h : ∀ b : ℕ, Tendsto (fun a : ℕ => A (3^b * 2^a) / ((3:ℝ)^b * 2^a))
      atTop (𝓝 (l b))) {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) (b z : ℕ) :
    Tendsto (fun i => A (3^b * 2^(p i-z)) / (2:ℝ)^p i) atTop
      (𝓝 ((3:ℝ)^b / 2^z * l b)) := by
  have ht := ((h b).comp ((tendsto_sub_atTop_nat z).comp hp)).const_mul ((3:ℝ)^b / 2^z)
  refine ht.congr' ?_
  filter_upwards [hp.eventually (eventually_ge_atTop z)] with i hi
  change (3:ℝ)^b / 2^z * (A (3^b * 2^(p i-z)) / (3^b * 2^(p i-z))) = _
  rw [show (2:ℝ)^p i = 2^(p i-z) * 2^z by rw [← pow_add, Nat.sub_add_cancel hi]]
  field_simp

lemma scale_eq (b z p : ℕ) (hz : z ≤ p) :
    ((3^b * 2^(p-z) : ℕ) : ℝ) / 2^p = (3:ℝ)^b / 2^z := by
  push_cast
  rw [show (2:ℝ)^p = 2^(p-z) * 2^z by rw [← pow_add, Nat.sub_add_cancel hz]]
  field_simp

lemma block_limit {A : ℕ → ℝ} {l : ℕ → ℝ} {L x : ℝ} (hA : Monotone A)
    (h : ∀ b : ℕ, Tendsto (fun a : ℕ => A (3^b * 2^a) / ((3:ℝ)^b * 2^a))
      atTop (𝓝 (l b))) (hl : Tendsto l atTop (𝓝 L))
    {p u : ℕ → ℕ} (hp : Tendsto p atTop atTop) (hx : 0 < x)
    (hu : Tendsto (fun i => (u i : ℝ) / 2^p i) atTop (𝓝 x)) :
    Tendsto (fun i => A (u i) / (2:ℝ)^p i) atTop (𝓝 (x * L)) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨b, z, hs, ht⟩ := (bracket hx hl (Ioi_mem_nhds hy)).1
    filter_upwards [hu.eventually (Ioi_mem_nhds hs), hp.eventually (eventually_ge_atTop z),
      (shifted_ray h hp b z).eventually (Ioi_mem_nhds (Set.mem_Ioi.mp ht))] with i hi hz hi'
    have hle : 3^b * 2^(p i-z) ≤ u i := by
      have hh := (scale_eq b z (p i) hz).trans_lt (Set.mem_Ioi.mp hi)
      exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp hh).le
    exact (Set.mem_Ioi.mp hi').trans_le (div_le_div_of_nonneg_right (hA hle) (by positivity))
  · intro y hy
    obtain ⟨b, z, hs, ht⟩ := (bracket hx hl (Iio_mem_nhds hy)).2
    filter_upwards [hu.eventually (Iio_mem_nhds hs), hp.eventually (eventually_ge_atTop z),
      (shifted_ray h hp b z).eventually (Iio_mem_nhds (Set.mem_Iio.mp ht))] with i hi hz hi'
    have hle : u i ≤ 3^b * 2^(p i-z) := by
      have hh := (Set.mem_Iio.mp hi).trans_eq (scale_eq b z (p i) hz).symm
      exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).mp hh).le
    exact (div_le_div_of_nonneg_right (hA hle) (by positivity)).trans_lt (Set.mem_Iio.mp hi')

/-- Interpolation only needs monotonicity of the numerator and convergence
of the sequence of ray limits. -/
lemma interpolate {A : ℕ → ℝ} {l : ℕ → ℝ} {L : ℝ} (hA : Monotone A)
    (h : ∀ b : ℕ, Tendsto (fun a : ℕ => A (3^b * 2^a) / ((3:ℝ)^b * 2^a))
      atTop (𝓝 (l b))) (hl : Tendsto l atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => A n / (n:ℝ)) atTop (𝓝 L) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  let p (i : ℕ) := Nat.log 2 (u i)
  have hp : Tendsto p atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop (2^k))] with i hi
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  let v (i : ℕ) := (u i : ℝ) / 2^p i
  have hv : ∀ᶠ i in atTop, v i ∈ Set.Icc (1:ℝ) 2 := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    constructor
    · apply (one_le_div (by positivity : 0 < (2:ℝ)^p i)).mpr
      exact_mod_cast Nat.pow_log_le_self 2 hi.ne'
    · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^p i)).mpr
      have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u i)
      rw [pow_succ'] at ht
      exact_mod_cast ht.le
  obtain ⟨x, hx, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq' hv.frequently
  have hx0 : 0 < x := zero_lt_one.trans_le hx.1
  refine ⟨φ, ?_⟩
  have hblock := block_limit hA h hl (p := p ∘ φ) (u := u ∘ φ)
    (hp.comp hφ.tendsto_atTop) hx0 ht
  have hd := hblock.div ht hx0.ne'
  rw [mul_div_cancel_left₀ _ hx0.ne'] at hd
  refine hd.congr fun i => ?_
  exact div_div_div_cancel_right₀ (by positivity : (2:ℝ)^p (φ i) ≠ 0) _ _

lemma log_ramsey_mono : Monotone (fun k : ℕ => Real.log (diagonalRamsey k)) := by
  intro k j h
  by_cases hk : 0 < diagonalRamsey k
  · exact Real.log_le_log (by exact_mod_cast hk) (by exact_mod_cast ramsey_mono h)
  · simp only [Nat.eq_zero_of_not_pos hk, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _

lemma log_ramsey_le (k : ℕ) (hk : 0 < k) :
    Real.log (diagonalRamsey k) / (k:ℝ) ≤ Real.log 4 := by
  apply (div_le_iff₀ (by exact_mod_cast hk : 0 < (k:ℝ))).mpr
  rw [mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast ramsey_pos hk) (by exact_mod_cast ramsey_upper k)

lemma log_limit (h₁ : H1) (h₂ : H2) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => Real.log (diagonalRamsey k) / (k:ℝ)) atTop (𝓝 L) := by
  unfold H1 at h₁
  choose l hl using h₁
  have hmono : Monotone l := by
    apply monotone_nat_of_le_succ
    intro b
    by_contra! hlt
    let ε := (l b - l (b+1))/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    have hle := le_of_tendsto_of_tendsto_of_frequently (hl b)
      ((hl (b+1)).add_const ε) (h₂ b ε hε)
    unfold ε at hle
    linarith
  have hbdd : BddAbove (Set.range l) := by
    refine ⟨Real.log 4, ?_⟩
    rintro _ ⟨b, rfl⟩
    apply le_of_tendsto (hl b)
    refine Eventually.of_forall fun a => ?_
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      log_ramsey_le (3^b * 2^a) (by positivity)
  exact ⟨_, interpolate log_ramsey_mono hl (tendsto_atTop_ciSup hmono hbdd)⟩

/-- The counting argument gives the classical lower bound on any possible rate. -/
lemma log_limit_lower {L : ℝ}
    (h : Tendsto (fun k : ℕ => Real.log (diagonalRamsey k) / (k:ℝ)) atTop (𝓝 L)) :
    Real.log 2 ≤ L * 2 := by
  have he : Tendsto (fun m : ℕ => 2*m+2) atTop atTop :=
    tendsto_atTop_mono (fun m => show id m ≤ 2*m+2 by simp only [id]; omega) tendsto_id
  have hr : Tendsto (fun m : ℕ => ((2*m+2 : ℕ):ℝ) / m) atTop (𝓝 2) := by
    have hi : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hr' := (hi.const_mul 2).const_add 2
    rw [mul_zero, add_zero] at hr'
    refine hr'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (m:ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  apply ge_of_tendsto ((h.comp he).mul hr)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he' : ((2*m+2 : ℕ):ℝ) ≠ 0 := by positivity
  change Real.log 2 ≤ Real.log (diagonalRamsey (2*m+2)) / ((2*m+2 : ℕ):ℝ) *
    (((2*m+2 : ℕ):ℝ) / m)
  rw [div_mul_div_cancel₀ he', le_div_iff₀ hm', mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast (ramsey_lower m hm).le)

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1_H2_R1.H1 := by
  intro h₁ h₂
  obtain ⟨L, hL⟩ := log_limit h₁ h₂
  have hp : 0 < L := by
    linarith [log_limit_lower hL, Real.log_pos (by norm_num : (1:ℝ) < 2)]
  refine ⟨Real.exp L, Real.one_lt_exp_iff.mpr hp, hL.rexp.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Real.rpow_def_of_pos (by exact_mod_cast ramsey_pos hk), one_div, div_eq_mul_inv]

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1
