import FormalConjectures.ErdosProblems.«712»

-- Credit: @mt211211

/-!
# A signed shadow sieve series for Erdős 712

At index j use k-subsets of a prescribed ground set. For each family of these
blocks only its size and its r-shadow size enter the signed binomial sum.
One sign test gives the next digit. After J digits the absolute error is at most
(3/4)^J. The formula is computationally expensive even for small parameters.
-/

open Filter Topology Finset

namespace ShadowSeries

def sieve (n k r m : ℕ) : ℤ :=
  ∑ B ∈ ((univ : Finset (Fin n)).powersetCard k).powerset,
    let d := (B.biUnion fun S ↦ S.powersetCard r).card
    (-1 : ℤ) ^ B.card * (if d ≤ m then ((n.choose r - d).choose (m - d) : ℤ) else 0)

def sizeAt (r j : ℕ) : ℕ := 4 * r ^ 2 * 2 ^ j

def bit (k r j a : ℕ) : ℕ :=
  let n := sizeAt r j
  let m := (2 * a + 3 ^ j) * n.choose r / (2 * 4 ^ j) + 1
  if 0 < sieve n k r m then 1 else 0

def numerator (k r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let a := numerator k r j
    4 * a + 3 ^ j * bit k r j a

noncomputable def term (k r j : ℕ) : ℝ :=
  (3 : ℝ)^j * bit k r j (numerator k r j) / 4^(j+1)

end ShadowSeries

noncomputable def OMA.answer (k r : ℕ) : ℝ := ∑' j, ShadowSeries.term k r j

namespace ShadowSeries

open Hypergraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8e040d093265c19173e946b0f35eb20f4f9075ef/proofs/Erdos712.erdos_712.variants.limit_exists.lean
-- Adapted the finite supremum lemma and vertex-deletion argument.
open scoped Classical in
lemma ex_le {n r b : ℕ} {P : Finset (Finset (Fin n)) → Prop} :
    Hypergraph.extremalNumber n r P ≤ b ↔
      ∀ H ⊆ (univ : Finset (Fin n)).powersetCard r, P H → H.card ≤ b :=
  ⟨fun h H h1 h2 => (le_sup (f := card) (by rw [mem_filter, mem_powerset]; exact ⟨h1, h2⟩)).trans h,
    fun h => Finset.sup_le fun H hH => by rw [mem_filter, mem_powerset] at hH; exact h H hH.1 hH.2⟩

lemma admissible {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hu : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hf : ¬ H.ContainsCompleteHypergraph r k) :
    H.card ≤ cliqueExtremalNumber n r k :=
  ex_le.mp (le_refl (cliqueExtremalNumber n r k)) H hu hf

open scoped Classical in
lemma sieve_count (n k r m : ℕ) :
    sieve n k r m =
      ((((univ : Finset (Fin n)).powersetCard r).powersetCard m).filter
        (fun H ↦ ¬ H.ContainsCompleteHypergraph r k)).card := by
  classical
  let R := (univ : Finset (Fin n)).powersetCard r
  let K := (univ : Finset (Fin n)).powersetCard k
  let D := fun B : Finset (Finset (Fin n)) ↦ B.biUnion fun S ↦ S.powersetCard r
  let M := R.powersetCard m
  have count (B : Finset (Finset (Fin n))) :
      (if (D B).card ≤ m then ((n.choose r - (D B).card).choose (m - (D B).card) : ℤ)
        else 0) = ((M.filter (D B ⊆ ·)).card : ℤ) := by
    have hs : D B ⊆ R := biUnion_subset.mpr fun S _ ↦ powersetCard_mono (subset_univ S)
    split_ifs with h
    · rw [show M = R.powersetCard m from rfl, card_filter_powersetCard_subset _ _ _ hs h]
      simp [R]
    · have he : M.filter (D B ⊆ ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        exact fun H hH hsub ↦ h ((card_le_card hsub).trans_eq (mem_powersetCard.mp hH).2)
      simp [he]
  have hsum : sieve n k r m = ∑ B ∈ K.powerset, ∑ H ∈ M,
      if D B ⊆ H then (-1 : ℤ) ^ B.card else 0 := by
    apply sum_congr rfl
    intro B _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact congrArg (· * (-1 : ℤ) ^ B.card) (count B)
  rw [hsum, sum_comm]
  change _ = ((M.filter (fun H ↦ ¬ H.ContainsCompleteHypergraph r k)).card : ℤ)
  rw [← sum_boole]
  apply sum_congr rfl
  intro H _
  let C := K.filter fun S ↦ S.powersetCard r ⊆ H
  have he : K.powerset.filter (fun B ↦ D B ⊆ H) = C.powerset := by
    ext B
    simp only [mem_filter, mem_powerset, C, D, Finset.subset_iff]
    grind
  have hc : C = ∅ ↔ ¬ H.ContainsCompleteHypergraph r k := by
    simp [C, K, filter_eq_empty_iff, Finset.ContainsCompleteHypergraph]
  rw [← sum_filter, he, sum_powerset_neg_one_pow_card, if_congr hc rfl rfl]

lemma sieve_test (n k r t : ℕ) :
    0 < sieve n k r (t+1) ↔ t < cliqueExtremalNumber n r k := by
  classical
  rw [sieve_count, Int.natCast_pos, card_pos]
  constructor
  · rintro ⟨H, hH⟩
    rw [mem_filter, mem_powersetCard] at hH
    exact lt_of_lt_of_le (by omega : t < H.card) (admissible hH.1.1 hH.2)
  · intro ht
    by_contra hn
    apply ht.not_ge
    apply ex_le.mpr
    intro H hu hf
    by_contra! hbig
    obtain ⟨G, hG, hc⟩ := exists_subset_card_eq (show t+1 ≤ H.card from hbig)
    apply hn
    refine ⟨G, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hG.trans hu, hc⟩, ?_⟩⟩
    rintro ⟨S, hS, h⟩
    exact hf ⟨S, hS, h.trans hG⟩

/-- Pulling back edges along a vertex map cannot create a k-clique. -/
lemma pullback_free {n r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k)
    {H : Finset (Finset (Fin n))} (hu : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hf : ¬ H.ContainsCompleteHypergraph r k)
    (p : Fin (n+1) → Fin n) (G : Finset (Finset (Fin (n+1))))
    (hp : ∀ e ∈ G, e.image p ∈ H) : ¬ G.ContainsCompleteHypergraph r k := by
  rintro ⟨S, hS, hG⟩
  have hi : Set.InjOn p (S : Set (Fin (n+1))) := by
    intro x hx y hy he
    have hxy : ({x,y} : Finset _) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨T, ht, hts, hc⟩ := exists_subsuperset_card_eq hxy
      ((card_insert_le x {y}).trans (by simpa using hr)) (by omega : r ≤ S.card)
    have hc' := (mem_powersetCard.mp (hu (hp T (hG (mem_powersetCard.mpr ⟨hts, hc⟩))))).2
    exact card_image_iff.mp (hc'.trans hc.symm) (ht (by simp : x ∈ ({x,y} : Finset _)))
      (ht (by simp : y ∈ ({x,y} : Finset _))) he
  refine hf ⟨S.image p, (card_image_of_injOn hi).trans hS, ?_⟩
  intro T hT
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  obtain ⟨U, hU, rfl⟩ := subset_image_iff.mp hsub
  rw [card_image_of_injOn (hi.mono (coe_subset.mpr hU))] at hcard
  exact hp U (hG (mem_powersetCard.mpr ⟨hU, hcard⟩))

lemma clone_vertex {n r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k)
    {H : Finset (Finset (Fin n))} (hu : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hf : ¬ H.ContainsCompleteHypergraph r k) (v : Fin n) :
    H.card + (H.filter (v ∈ ·)).card ≤ cliqueExtremalNumber (n+1) r k := by
  classical
  let p : Fin (n+1) → Fin n := Fin.cases v id
  let f : Fin n → Fin (n+1) := Fin.succ
  let g : Fin n → Fin (n+1) := fun x ↦ if x = v then 0 else x.succ
  have hpf : Function.LeftInverse p f := by intro x; simp [f, p]
  have hpg : Function.LeftInverse p g := by
    intro x
    by_cases h : x = v <;> simp [g, p, h]
  let A := H.image (fun e ↦ e.image f)
  let B := (H.filter (v ∈ ·)).image (fun e ↦ e.image g)
  have hi {u : Fin n → Fin (n+1)} (h : Function.LeftInverse p u) :
      Function.LeftInverse (Finset.image p) (Finset.image u) := by
    intro e
    rw [Finset.image_image, show p ∘ u = id from funext h, Finset.image_id]
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨u, _, rfl⟩ := mem_image.mp he
    obtain ⟨w, hw, hw'⟩ := mem_image.mp he'
    have hz : (0 : Fin (n+1)) ∈ u.image f :=
      hw' ▸ mem_image.mpr ⟨v, (mem_filter.mp hw).2, by simp [g]⟩
    simp [f] at hz
  have hc : (A ∪ B).card = H.card + (H.filter (v ∈ ·)).card := by
    rw [card_union_of_disjoint hd, card_image_of_injective _ (hi hpf).injective,
      card_image_of_injective _ (hi hpg).injective]
  rw [← hc]
  refine admissible ?_ (pullback_free hr hk hu hf p _ ?_)
  · intro e he
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_union.mp he with ha | hb
    · obtain ⟨u, hu', rfl⟩ := mem_image.mp ha
      exact (card_image_of_injective _ hpf.injective).trans (mem_powersetCard.mp (hu hu')).2
    · obtain ⟨u, hu', rfl⟩ := mem_image.mp hb
      exact (card_image_of_injective _ hpg.injective).trans
        (mem_powersetCard.mp (hu (mem_filter.mp hu').1)).2
  · intro e he
    rcases mem_union.mp he with ha | hb
    · obtain ⟨u, hu', rfl⟩ := mem_image.mp ha
      rwa [hi hpf u]
    · obtain ⟨u, hu', rfl⟩ := mem_image.mp hb
      rw [hi hpg u]
      exact (mem_filter.mp hu').1

noncomputable def density (r k n : ℕ) : ℝ :=
  (cliqueExtremalNumber n r k : ℝ) / n.choose r

lemma density_le_one (r k n : ℕ) : density r k n ≤ 1 := by
  have he : cliqueExtremalNumber n r k ≤ n.choose r :=
    ex_le.mpr fun H h _ ↦ (card_le_card h).trans_eq (by simp)
  unfold density
  exact div_le_one_of_le₀ (by exact_mod_cast he) (by positivity)

lemma deletion (r k n : ℕ) (hn : r ≤ n) : density r k (n+1) ≤ density r k n := by
  let ex (m : ℕ) := cliqueExtremalNumber m r k
  have hc : 0 < n + 1 - r := by omega
  have hk : ex (n + 1) * (n + 1 - r) ≤ (n + 1) * ex n := by
    rw [← Nat.le_div_iff_mul_le hc]
    refine ex_le.2 fun H h1 h2 => (Nat.le_div_iff_mul_le hc).2 ?_
    have hs : ∑ v : Fin (n + 1), (H.filter fun e => v ∉ e).card = H.card * (n + 1 - r) := by
      simp_rw [card_filter]
      rw [sum_comm, card_eq_sum_ones, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [← card_filter, show (univ.filter fun v : Fin (n + 1) => v ∉ e) = eᶜ by ext; simp,
        card_compl, Fintype.card_fin, (mem_powersetCard.1 (h1 he)).2, one_mul]
    rw [← hs]
    refine (sum_le_sum fun v _ => (?_ : (H.filter fun e => v ∉ e).card ≤ ex n)).trans_eq (by simp)
    let f := v.succAboveEmb
    let G := ((univ : Finset (Fin n)).powersetCard r).filter (·.map f ∈ H)
    have hsub : (H.filter fun e => v ∉ e) ⊆ G.image (·.map f) := fun e he => by
      rw [mem_filter] at he
      obtain ⟨u, -, rfl⟩ := subset_map_iff.1
        (show e ⊆ (univ : Finset (Fin n)).map f from fun x hx => by
          obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq (fun h : x = v => he.2 (h ▸ hx))
          exact mem_map.2 ⟨z, mem_univ _, hz⟩)
      exact mem_image.2 ⟨u, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
        by simpa using (mem_powersetCard.1 (h1 he.1)).2⟩, he.1⟩, rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans (ex_le.1 le_rfl G (filter_subset _ _) ?_))
    rintro ⟨S, hS, hSG⟩
    refine h2 ⟨S.map f, by rw [card_map, hS], fun T hT => ?_⟩
    rw [mem_powersetCard] at hT
    obtain ⟨U, hU, rfl⟩ := subset_map_iff.1 hT.1
    rw [card_map] at hT
    exact (mem_filter.1 (hSG (mem_powersetCard.2 ⟨hU, hT.2⟩))).2
  have h1 : ex (n + 1) * n.choose r * (n + 1 - r) ≤ ex n * (n + 1).choose r * (n + 1 - r) := by
    nlinarith [Nat.mul_le_mul_right (n.choose r) hk, Nat.choose_mul_succ_eq n r]
  unfold density
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega))
    (by exact_mod_cast Nat.choose_pos hn)]
  exact_mod_cast Nat.le_of_mul_le_mul_right h1 hc

lemma clone_sum {n r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) :
    (n+r) * cliqueExtremalNumber n r k ≤ n * cliqueExtremalNumber (n+1) r k := by
  classical
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by omega : 0 < n+r)]
  apply ex_le.mpr
  intro H hu hf
  rw [Nat.le_div_iff_mul_le (by omega : 0 < n+r)]
  have hs : ∑ v : Fin n, (H.filter (v ∈ ·)).card = H.card * r := by
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ H, r := by
        apply sum_congr rfl
        intro e he
        rw [← card_filter]
        simpa using (mem_powersetCard.mp (hu he)).2
      _ = _ := by simp
  have hb := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ ↦ clone_vertex hr hk hu hf v
  rw [sum_add_distrib, hs, sum_const, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at hb
  rwa [mul_add, mul_comm H.card n]

lemma corrected_step {n r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) (hn : r ≤ n) :
    density r k n - (r : ℝ)^2 / n ≤ density r k (n+1) - (r : ℝ)^2 / (n+1 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcp : (0 : ℝ) < ((n+1).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ n+1 by omega)
  have hrel := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq n r)
  push_cast [Nat.cast_sub (show r ≤ n+1 by omega)] at hrel
  have hh : ((n : ℝ)+r) * cliqueExtremalNumber n r k ≤
      (n : ℝ) * cliqueExtremalNumber (n+1) r k := by exact_mod_cast clone_sum (n := n) hr hk
  have hb : density r k n * (n+r : ℝ) * ((n:ℝ)+1-r) ≤
      density r k (n+1) * n * ((n:ℝ)+1) := by
    unfold density
    field_simp
    linarith only [congrArg (fun x : ℝ ↦ x * (cliqueExtremalNumber n r k : ℝ) * (n+r : ℝ)) hrel,
      mul_le_mul_of_nonneg_right hh (show 0 ≤ (n.choose r : ℝ)*((n:ℝ)+1) by positivity)]
  have hnn : 0 ≤ density r k n := by unfold density; positivity
  field_simp
  nlinarith only [hb, mul_nonneg hnn (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right (density_le_one r k n) (sq_nonneg (r:ℝ))]

lemma enclose {r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) :
    ∃ y : ℝ, Tendsto (density r k) atTop (𝓝 y) ∧ y ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ n : ℕ, r ≤ n → density r k n - (r:ℝ)^2 / n ≤ y ∧ y ≤ density r k n := by
  let b := fun i : ℕ ↦ density r k (i+r)
  have h0 : ∀ i, 0 ≤ b i := fun i ↦ by unfold b density; positivity
  have hd : BddBelow (Set.range b) := ⟨0, by rintro _ ⟨i, rfl⟩; exact h0 i⟩
  let y := ⨅ i, b i
  have ht : Tendsto (density r k) atTop (𝓝 y) := by
    rw [← tendsto_add_atTop_iff_nat r]
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun i => by
      simpa only [b, Nat.succ_add] using deletion r k (i+r) (by omega)) hd
  refine ⟨y, ht, ⟨le_ciInf h0, (ciInf_le hd 0).trans (density_le_one _ _ _)⟩, ?_⟩
  intro n hn
  have hc := ht.sub (tendsto_const_div_atTop_nhds_zero_nat ((r:ℝ)^2))
  rw [sub_zero] at hc
  constructor
  · apply ge_of_tendsto hc
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      apply ih.trans
      simpa only [Nat.cast_add, Nat.cast_one] using corrected_step hr hk (hn.trans hm)
  · apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (deletion r k m (hn.trans hm)).trans ih

def threshold (k r j a : ℕ) : Prop :=
  0 < sieve (sizeAt r j) k r
    ((2 * a + 3^j) * (sizeAt r j).choose r / (2 * 4^j) + 1)

lemma size_ge (r j : ℕ) (hr : 2 ≤ r) : r ≤ sizeAt r j := by
  have h : 1 ≤ 2^j := Nat.one_le_pow _ _ (by decide)
  exact le_trans (by nlinarith : r ≤ 4 * r^2) (Nat.le_mul_of_pos_right _ h)

lemma cost_bound (r j : ℕ) (hr : 2 ≤ r) :
    (r:ℝ)^2 / sizeAt r j ≤ (3/4:ℝ)^j / 4 := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  calc
    _ = (1/2:ℝ)^j / 4 := by
      unfold sizeAt
      push_cast
      rw [div_pow, one_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

lemma threshold_iff (k r j a : ℕ) (hr : 2 ≤ r) :
    threshold k r j a ↔ (a:ℝ)/4^j + (3/4:ℝ)^j / 2 < density r k (sizeAt r j) := by
  have hc : (0:ℝ) < ((sizeAt r j).choose r : ℝ) := by
    exact_mod_cast Nat.choose_pos (size_ge r j hr)
  have he : (a:ℝ)/4^j + (3/4:ℝ)^j / 2 = (2 * a + 3^j : ℝ) / (2 * 4^j) := by
    rw [div_pow]
    field_simp
  rw [threshold, sieve_test, Nat.div_lt_iff_lt_mul (by positivity), he, density,
    div_lt_div_iff₀ (by positivity) hc]
  norm_cast

lemma partial_eq (k r j : ℕ) :
    ∑ i ∈ range j, term k r i = (numerator k r j : ℝ)/4^j := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    rw [sum_range_succ, ih, numerator, term]
    push_cast
    rw [pow_succ (4:ℝ)]
    field_simp

lemma digits_correct {k r : ℕ} (hr : 2 ≤ r) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ n : ℕ, r ≤ n → density r k n - (r:ℝ)^2 / n ≤ y ∧ y ≤ density r k n)
    (j : ℕ) : y ∈ Set.Icc (∑ i ∈ range j, term k r i)
      ((∑ i ∈ range j, term k r i) + (3/4:ℝ)^j) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    rw [Set.mem_Icc, partial_eq] at ih
    rw [Set.mem_Icc, sum_range_succ, partial_eq, pow_succ]
    have hb' := hb (sizeAt r j) (size_ge r j hr)
    have hc := cost_bound r j hr
    have hw : (0:ℝ) ≤ (3/4:ℝ)^j := by positivity
    have he : term k r j =
        (3/4:ℝ)^j / 4 * bit k r j (numerator k r j) := by
      rw [term, pow_succ, div_pow]
      ring
    rw [he]
    by_cases h : threshold k r j (numerator k r j)
    · have hbit : bit k r j (numerator k r j) = 1 := if_pos h
      rw [hbit, Nat.cast_one, mul_one]
      have ht := (threshold_iff _ _ _ _ hr).mp h
      constructor <;> linarith
    · have hbit : bit k r j (numerator k r j) = 0 := if_neg h
      rw [hbit, Nat.cast_zero, mul_zero]
      have ht := le_of_not_gt (mt (threshold_iff _ _ _ _ hr).mpr h)
      constructor <;> linarith

/-- The arithmetic series gives the limit, with an explicit bound for every truncation. -/
theorem certified (k r : ℕ) (hr : 2 ≤ r) (hk : r ≤ k) :
    Tendsto (density r k) atTop (𝓝 (OMA.answer k r)) ∧
    ∀ j : ℕ, 0 ≤ OMA.answer k r - ∑ i ∈ range j, term k r i ∧
      OMA.answer k r - (∑ i ∈ range j, term k r i) ≤ (3/4:ℝ)^j := by
  obtain ⟨y, ht, hy, hb⟩ := enclose hr hk
  have hd := digits_correct hr hy hb
  have hs : HasSum (term k r) y := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by unfold term; positivity) y).mpr
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num : (3/4:ℝ) < 1)
    have hl := (tendsto_const_nhds (x := y)).sub hz
    rw [sub_zero] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun j ↦ sub_le_iff_le_add.mpr (hd j).2) (fun j ↦ (hd j).1)
  rw [show OMA.answer k r = y from hs.tsum_eq]
  refine ⟨ht, fun j ↦ ⟨sub_nonneg.mpr (hd j).1, ?_⟩⟩
  exact sub_le_iff_le_add'.mpr (hd j).2

end ShadowSeries

theorem OMA.solution : Erdos712.erdos_712.answer = OMA.answer → type_of% @Erdos712.erdos_712 := by
  intro h
  rw [h]
  intro k r hr hk
  exact (ShadowSeries.certified k r hr.le hk.le).1
