import OMAStatements.S_oeis_a342676
import Mathlib

/-!
# A342676: base-10 lunar primes have density 9/10

Numbers ending in 0 (other than 0 and 90) are lunar products `90 ⊙ (n/10)`, so a(n)/n ≤ 9/10 + o(1).
For the lower bound, let T(n) be the set of positions of digits ≥ 5 (a uniform random subset).
If n = r ⊙ s with r, s ≠ 9 and n has a digit 9, then T(n) = T(r) + T(s); either T(n) is a translate of a
nontrivial sumset (rare by the Shitov-style Chernoff count below, taken from the merged base-2 proof
of oeis-a342678), or one factor has a single digit ≥ 5, which forces every digit ≥ 5 of n to be paired
with a nonzero digit at a fixed offset (rare by a block count), or n has no digit 9 (rare).
-/


namespace LM

open Finset

lemma sum_powerset_split (U V : Finset ℕ) (hUV : U ⊆ V) (F : Finset ℕ → ℝ) :
    ∑ S ∈ V.powerset, F S = ∑ R ∈ U.powerset, ∑ S' ∈ (V \ U).powerset, F (R ∪ S') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun x _ => x.1 ∪ x.2) (fun S _ => (S ∩ U, S \ U)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product, mem_powerset] at hx ⊢
    exact union_subset (hx.1.trans hUV) (hx.2.trans sdiff_subset)
  · intro S hS
    simp only [mem_product, mem_powerset] at hS ⊢
    exact ⟨inter_subset_right, sdiff_subset_sdiff hS subset_rfl⟩
  · intro x hx
    simp only [mem_product, mem_powerset] at hx
    obtain ⟨h1, h2⟩ := hx
    have hd : Disjoint x.1 x.2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have := h2 hy2
      simp only [mem_sdiff] at this
      exact this.2 (h1 hy1)
    ext1
    · ext y; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact h
        · exact absurd hy (by have := h2 h; simp only [mem_sdiff] at this; exact this.2)
      · intro h; exact ⟨Or.inl h, h1 h⟩
    · ext y; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hy⟩
        · exact absurd (h1 h) hy
        · exact h
      · intro h; exact ⟨Or.inr h, by have := h2 h; simp only [mem_sdiff] at this; exact this.2⟩
  · intro S hS
    simp only [mem_powerset] at hS
    ext y
    by_cases hy : y ∈ U <;> simp [hy]
  · intro x _; rfl


lemma FL (U : ℕ → Finset ℕ) (g : ℕ → Finset ℕ → ℝ) (P : Finset ℕ) :
    ∀ V : Finset ℕ, (∀ b ∈ P, U b ⊆ V) → (P : Set ℕ).PairwiseDisjoint U →
    ∑ S ∈ V.powerset, ∏ b ∈ P, g b (S ∩ U b) =
      2 ^ V.card * ∏ b ∈ P, ((∑ R ∈ (U b).powerset, g b R) / 2 ^ (U b).card) := by
  induction P using Finset.induction_on with
  | empty => intro V _ _; simp [Finset.sum_const, Finset.card_powerset]
  | insert j P hj ih =>
    intro V hV hdis
    have hUj : U j ⊆ V := hV j (mem_insert_self _ _)
    have hdis' : (P : Set ℕ).PairwiseDisjoint U := hdis.subset (by simp)
    have hP : ∀ i ∈ P, U i ⊆ V \ U j := by
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hd : Disjoint (U i) (U j) :=
        hdis (by simp [hi]) (by simp) hne
      intro y hy
      simp only [mem_sdiff]
      exact ⟨hV i (mem_insert_of_mem hi) hy, fun h => Finset.disjoint_left.mp hd hy h⟩
    rw [sum_powerset_split (U j) V hUj]
    have step : ∀ R ∈ (U j).powerset, ∑ S' ∈ (V \ U j).powerset,
        ∏ b ∈ insert j P, g b ((R ∪ S') ∩ U b) =
        g j R * ∑ S' ∈ (V \ U j).powerset, ∏ b ∈ P, g b (S' ∩ U b) := by
      intro R hR
      rw [mem_powerset] at hR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro S' hS'
      rw [mem_powerset] at hS'
      rw [prod_insert hj]
      have e1 : (R ∪ S') ∩ U j = R := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact h
          · have := hS' h; simp only [mem_sdiff] at this; exact absurd hy this.2
        · intro h; exact ⟨Or.inl h, hR h⟩
      rw [e1]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      have hd : Disjoint (U i) (U j) := hdis (by simp [hi]) (by simp) hne
      have e2 : (R ∪ S') ∩ U i = S' ∩ U i := by
        ext y
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨h | h, hy⟩
          · exact absurd (hR h) (fun h' => Finset.disjoint_left.mp hd hy h')
          · exact ⟨h, hy⟩
        · rintro ⟨h, hy⟩; exact ⟨Or.inr h, hy⟩
      rw [e2]
    rw [Finset.sum_congr rfl step, ← Finset.sum_mul, ih (V \ U j) hP hdis', prod_insert hj]
    have hc : (V \ U j).card + (U j).card = V.card := by
      rw [Finset.card_sdiff_of_subset hUj]; have := Finset.card_le_card hUj; omega
    have : (2:ℝ) ^ V.card = 2 ^ (V \ U j).card * 2 ^ (U j).card := by
      rw [← pow_add, hc]
    rw [this]
    have h2 : (0:ℝ) < 2 ^ (U j).card := by positivity
    field_simp


def blk (T : Finset ℕ) (b : ℕ) : Finset ℕ := T.image (fun t => b + t)

def cntP (T P S : Finset ℕ) : ℕ := (P.filter (fun b => blk T b ⊆ S)).card

lemma card_blk (T : Finset ℕ) (b : ℕ) : (blk T b).card = T.card :=
  Finset.card_image_of_injective _ (fun x y h => by simpa using h)

lemma sum_ite_sub (U : Finset ℕ) (θ : ℝ) :
    ∑ R ∈ U.powerset, (if U ⊆ R then θ else (1:ℝ)) = 2 ^ U.card + (θ - 1) := by
  have : ∀ R ∈ U.powerset, (if U ⊆ R then θ else (1:ℝ)) = 1 + (θ - 1) * (if R = U then 1 else 0) := by
    intro R hR
    rw [mem_powerset] at hR
    by_cases h : R = U
    · subst h; simp
    · have : ¬ U ⊆ R := fun h' => h (subset_antisymm hR h')
      simp [h, this]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.card_powerset]

lemma mgf_class (T P : Finset ℕ) (M : ℕ) (θ : ℝ)
    (hsep : ∀ b ∈ P, ∀ b' ∈ P, b ≠ b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t')
    (hP : ∀ b ∈ P, ∀ t ∈ T, b + t < M) :
    ∑ S ∈ (range M).powerset, θ ^ cntP T P S =
      2 ^ M * (1 + (θ - 1) / 2 ^ T.card) ^ P.card := by
  have h1 : ∀ S ∈ (range M).powerset, θ ^ cntP T P S =
      ∏ b ∈ P, (fun b R => if blk T b ⊆ R then θ else (1:ℝ)) b (S ∩ blk T b) := by
    intro S _
    simp only [cntP]
    have e : ∀ b ∈ P, (if blk T b ⊆ S ∩ blk T b then θ else (1:ℝ)) = if blk T b ⊆ S then θ else 1 := by
      intro b _; simp [subset_inter_iff]
    rw [Finset.prod_congr rfl e, Finset.prod_ite]
    simp
  rw [Finset.sum_congr rfl h1]
  have hdis : (P : Set ℕ).PairwiseDisjoint (blk T) := by
    intro b hb b' hb' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [blk, mem_image] at hy hy'
    obtain ⟨t, ht, rfl⟩ := hy
    obtain ⟨t', ht', h'⟩ := hy'
    exact hsep b hb b' hb' hne t ht t' ht' h'.symm
  have hsub : ∀ b ∈ P, blk T b ⊆ range M := by
    intro b hb y hy
    simp only [blk, mem_image] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact mem_range.2 (hP b hb t ht)
  rw [FL (blk T) (fun b R => if blk T b ⊆ R then θ else (1:ℝ)) P (range M) hsub hdis]
  simp only [card_range, card_blk, sum_ite_sub, Finset.prod_const]
  congr 2
  field_simp


lemma color_exists (T : Finset ℕ) (N : ℕ) : ∃ col : ℕ → ℕ, (∀ b, col b < T.card * T.card + 1) ∧
    ∀ b < N, ∀ b' < N, b ≠ b' → col b = col b' → ∀ t ∈ T, ∀ t' ∈ T, b + t ≠ b' + t' := by
  induction N with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.succ_pos _, fun b hb => by omega⟩
  | succ N ih =>
    obtain ⟨col, hcol, hprop⟩ := ih
    set F : Finset ℕ := (T ×ˢ T).image (fun p => col (N + p.1 - p.2)) with hF
    have hFc : F.card < (range (T.card * T.card + 1)).card := by
      rw [card_range]
      calc F.card ≤ (T ×ˢ T).card := Finset.card_image_le
        _ = T.card * T.card := by rw [Finset.card_product]
        _ < _ := by omega
    obtain ⟨c, hc, hcF⟩ := Finset.exists_mem_notMem_of_card_lt_card hFc
    rw [mem_range] at hc
    refine ⟨Function.update col N c, ?_, ?_⟩
    · intro b
      by_cases h : b = N
      · subst h; simpa using hc
      · rw [Function.update_of_ne h]; exact hcol b
    · intro b hb b' hb' hne hcc t ht t' ht'
      by_cases h1 : b = N
      · subst h1
        have h2 : b' < b := by omega
        rw [Function.update_self, Function.update_of_ne (by omega)] at hcc
        intro heq
        apply hcF
        rw [hF, mem_image]
        refine ⟨(t, t'), mem_product.2 ⟨ht, ht'⟩, ?_⟩
        simp only
        have : b + t - t' = b' := by omega
        rw [this, hcc]
      · by_cases h2 : b' = N
        · subst h2
          have h3 : b < b' := by omega
          rw [Function.update_self, Function.update_of_ne h1] at hcc
          intro heq
          apply hcF
          rw [hF, mem_image]
          refine ⟨(t', t), mem_product.2 ⟨ht', ht⟩, ?_⟩
          simp only
          have : b' + t' - t = b := by omega
          rw [this, hcc]
        · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hcc
          exact hprop b (by omega) b' (by omega) hne hcc t ht t' ht'


def Nc (T : Finset ℕ) (M : ℕ) (S : Finset ℕ) : ℕ := ((range M).filter (fun b => blk T b ⊆ S)).card

lemma chernoff (T : Finset ℕ) (M a v g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) / 2 ^ T.card ≤ z ^ a) :
    ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) ≤
      ((T.card * T.card + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (T.card * T.card + 1)))) := by
  set D := T.card * T.card + 1 with hD
  obtain ⟨col, hcolD, hcol⟩ := color_exists T M
  set P : ℕ → Finset ℕ := fun c => (range M).filter (fun b => col b = c ∧ ∀ t ∈ T, b + t < M) with hPdef
  set e := g * M / (v * D) with he
  have hDpos : 0 < D := Nat.succ_pos _
  -- decomposition of Nc
  have hN : ∀ S ∈ (range M).powerset, Nc T M S = ∑ c ∈ range D, cntP T (P c) S := by
    intro S hS
    rw [mem_powerset] at hS
    unfold Nc
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)]
    · refine Finset.sum_congr rfl ?_
      intro c _
      unfold cntP
      congr 1
      ext b
      simp only [mem_filter, hPdef, mem_range]
      constructor
      · rintro ⟨⟨hb, hs⟩, hc⟩
        refine ⟨⟨hb, hc, ?_⟩, hs⟩
        intro t ht
        have : b + t ∈ blk T b := mem_image.2 ⟨t, ht, rfl⟩
        exact mem_range.1 (hS (hs this))
      · rintro ⟨⟨hb, hc, _⟩, hs⟩
        exact ⟨⟨hb, hs⟩, hc⟩
    · intro b _
      exact mem_range.2 (hcolD b)
  have hsum : ∑ c ∈ range D, (P c).card ≤ M := by
    have h1 : (range M).card = ∑ c ∈ range D, ((range M).filter (fun b => col b = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := col) (t := range D)
        (fun b _ => mem_range.2 (hcolD b))
    rw [card_range] at h1
    rw [h1]
    refine Finset.sum_le_sum (fun c _ => Finset.card_le_card ?_)
    intro b hb
    simp only [hPdef, mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  have hsub : ((range M).powerset.filter (fun S => M ≤ v * Nc T M S)) ⊆
      (range D).biUnion (fun c => (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)) := by
    intro S hS
    rw [mem_filter] at hS
    by_contra hcon
    simp only [mem_biUnion, mem_filter, not_exists, not_and, not_le, mem_range] at hcon
    have hc : ∀ c ∈ range D, (a * v + g) * cntP T (P c) S + 1 ≤ a * (P c).card + e := by
      intro c hc
      exact hcon c (mem_range.1 hc) hS.1
    have h2 := Finset.sum_le_sum hc
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← hN S hS.1] at h2
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h2
    have h3 : (a * v + g) * M ≤ v * ((a * v + g) * Nc T M S) := by
      calc (a * v + g) * M ≤ (a * v + g) * (v * Nc T M S) := Nat.mul_le_mul_left _ hS.2
        _ = v * ((a * v + g) * Nc T M S) := by ring
    have h4 : e * (v * D) ≤ g * M := Nat.div_mul_le_self _ _
    have h5 : v * (a * M + D * e) ≤ v * ((a * v + g) * Nc T M S) := by
      calc v * (a * M + D * e) = a * v * M + e * (v * D) := by ring
        _ ≤ a * v * M + g * M := by omega
        _ = (a * v + g) * M := by ring
        _ ≤ _ := h3
    have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
    have h7 : a * ∑ c ∈ range D, (P c).card ≤ a * M := Nat.mul_le_mul_left _ hsum
    omega
  -- per-class bound
  have hclass : ∀ c ∈ range D, ((((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) ≤
        2 ^ M / z ^ e := by
    intro c _
    have hz0 : 0 < z := by linarith
    have hm := mgf_class T (P c) M (z ^ (a * v + g))
      (by
        intro b hb b' hb' hne t ht t' ht'
        simp only [hPdef, mem_filter] at hb hb'
        exact hcol b (mem_range.1 hb.1) b' (mem_range.1 hb'.1) hne (hb.2.1.trans hb'.2.1.symm) t ht t' ht')
      (by
        intro b hb t ht
        simp only [hPdef, mem_filter] at hb
        exact hb.2.2 t ht)
    set n := (P c).card
    set Bad := (range M).powerset.filter (fun S => a * n + e ≤ (a * v + g) * cntP T (P c) S)
    have h1 : (Bad.card : ℝ) * z ^ (a * n + e) ≤ ∑ S ∈ (range M).powerset, (z ^ (a * v + g)) ^ cntP T (P c) S := by
      calc (Bad.card : ℝ) * z ^ (a * n + e) = ∑ S ∈ Bad, z ^ (a * n + e) := by simp
        _ ≤ ∑ S ∈ Bad, (z ^ (a * v + g)) ^ cntP T (P c) S := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          rw [mem_filter] at hS
          rw [← pow_mul]
          exact pow_le_pow_right₀ hz1 hS.2
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun S _ _ => by positivity)
    rw [hm] at h1
    have hq0 : 0 ≤ 1 + (z ^ (a * v + g) - 1) / 2 ^ T.card := by
      have : 1 ≤ z ^ (a * v + g) := one_le_pow₀ hz1
      have : 0 ≤ (z ^ (a * v + g) - 1) / 2 ^ T.card := by
        apply div_nonneg <;> [linarith; positivity]
      linarith
    have h2 : (1 + (z ^ (a * v + g) - 1) / 2 ^ T.card) ^ n ≤ (z ^ a) ^ n := pow_le_pow_left₀ hq0 hz n
    have h3 : (Bad.card : ℝ) * z ^ (a * n + e) ≤ 2 ^ M * (z ^ a) ^ n :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hzn : (0:ℝ) < z ^ e := by positivity
    rw [le_div_iff₀ hzn]
    have : z ^ (a * n + e) = (z ^ a) ^ n * z ^ e := by rw [pow_add, pow_mul]
    rw [this] at h3
    have hpos : (0:ℝ) < (z ^ a) ^ n := by positivity
    nlinarith
  calc ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ)
      ≤ ((((range D).biUnion (fun c => (range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ c ∈ range D, ((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ c ∈ range D, ((((range M).powerset.filter
        (fun S => a * (P c).card + e ≤ (a * v + g) * cntP T (P c) S)).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ c ∈ range D, (2 ^ M / z ^ e : ℝ) := Finset.sum_le_sum hclass
    _ = _ := by simp


noncomputable def rho (x : ℝ) (v : ℕ) : ℝ := (1 + x) / x ^ ((v : ℝ)⁻¹)

lemma rho_pow (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) : (rho x v) ^ v = (1 + x) ^ v / x := by
  unfold rho
  rw [div_pow, Real.rpow_inv_natCast_pow hx.le (by omega)]

lemma rho_lt (x : ℝ) (v : ℕ) (hx : 0 < x) (hv : 1 ≤ v) (c : ℝ) (hc : 0 < c)
    (h : (1 + x) ^ v < c ^ v * x) : rho x v < c := by
  have h1 : (rho x v) ^ v < c ^ v := by
    rw [rho_pow x v hx hv, div_lt_iff₀ hx]; exact h
  have h0 : 0 ≤ rho x v := by unfold rho; positivity
  exact lt_of_pow_lt_pow_left₀ v hc.le h1

lemma small_count (M v : ℕ) (hv : 1 ≤ v) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) ≤ (rho x v) ^ M := by
  have hsum : ∑ A ∈ (range M).powerset, x ^ A.card = (1 + x) ^ M := by
    have := Finset.sum_pow_mul_eq_add_pow x 1 (range M)
    simpa [add_comm] using this
  have h1 : (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) * x ^ ((M : ℝ) / v) ≤
      (1 + x) ^ M := by
    calc (((range M).powerset.filter (fun A => v * A.card ≤ M)).card : ℝ) * x ^ ((M : ℝ) / v)
        = ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ ((M : ℝ) / v) := by simp
      _ ≤ ∑ A ∈ (range M).powerset.filter (fun A => v * A.card ≤ M), x ^ A.card := by
        refine Finset.sum_le_sum (fun A hA => ?_)
        rw [mem_filter] at hA
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
        have hv' : (0:ℝ) < v := by exact_mod_cast hv
        rw [le_div_iff₀ hv']
        have : ((v * A.card : ℕ) : ℝ) ≤ M := by exact_mod_cast hA.2
        push_cast at this; linarith [mul_comm (A.card : ℝ) (v : ℝ)]
      _ ≤ ∑ A ∈ (range M).powerset, x ^ A.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := hsum
  have hpos : 0 < x ^ ((M : ℝ) / v) := Real.rpow_pos_of_pos hx0 _
  have : (rho x v) ^ M = (1 + x) ^ M / x ^ ((M : ℝ) / v) := by
    unfold rho
    rw [div_pow, ← Real.rpow_natCast (x ^ ((v : ℝ)⁻¹)), ← Real.rpow_mul hx0.le]
    congr 2
    rw [div_eq_inv_mul]
  rw [this, le_div_iff₀ hpos]
  exact h1


def BadS (M k v : ℕ) : Finset (Finset ℕ) :=
  (range M).powerset.filter (fun S => ∃ T ∈ powersetCard k (range M), M ≤ v * Nc T M S)

lemma bad_card (M k v a g : ℕ) (z : ℝ) (hz1 : 1 ≤ z) (hv : 1 ≤ v) (hg : 1 ≤ g)
    (hz : 1 + (z ^ (a * v + g) - 1) / 2 ^ k ≤ z ^ a) :
    ((BadS M k v).card : ℝ) ≤
      (M.choose k : ℝ) * (((k * k + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (k * k + 1))))) := by
  have hsub : BadS M k v ⊆ (powersetCard k (range M)).biUnion
      (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S)) := by
    intro S hS
    simp only [BadS, mem_filter] at hS
    obtain ⟨h1, T, hT, hM⟩ := hS
    simp only [mem_biUnion, mem_filter]
    exact ⟨T, hT, h1, hM⟩
  calc ((BadS M k v).card : ℝ)
      ≤ (((powersetCard k (range M)).biUnion
      (fun T => (range M).powerset.filter (fun S => M ≤ v * Nc T M S))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ T ∈ powersetCard k (range M),
      ((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ T ∈ powersetCard k (range M),
      ((((range M).powerset.filter (fun S => M ≤ v * Nc T M S)).card : ℕ) : ℝ) := by
        push_cast; rfl
    _ ≤ ∑ T ∈ powersetCard k (range M),
      (((k * k + 1 : ℕ) : ℝ) * (2 ^ M / z ^ (g * M / (v * (k * k + 1))))) := by
        refine Finset.sum_le_sum (fun T hT => ?_)
        have hTk : T.card = k := (mem_powersetCard.1 hT).2
        have := chernoff T M a v g z hz1 hv hg (by rw [hTk]; exact hz)
        rw [hTk] at this
        exact this
    _ = _ := by
        rw [Finset.sum_const, card_powersetCard, card_range]; simp

def IsSum (S : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, 0 ∈ A ∧ 0 ∈ B ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ S = Finset.image₂ (· + ·) A B

lemma sub_of_sum {S A B : Finset ℕ} (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hS : S = Finset.image₂ (· + ·) A B) : A ⊆ S ∧ B ⊆ S := by
  subst hS
  constructor
  · intro a ha
    have := Finset.mem_image₂_of_mem (f := (· + ·)) ha h0B
    simpa using this
  · intro b hb
    have := Finset.mem_image₂_of_mem (f := (· + ·)) h0A hb
    simpa using this

lemma sizes {S A B : Finset ℕ} {M k v : ℕ} (hS : S ∈ (range M).powerset) (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hSum : S = Finset.image₂ (· + ·) A B) (hA : k ≤ A.card) (hnb : S ∉ BadS M k v) :
    v * B.card < M := by
  obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
  have hSr : S ⊆ range M := mem_powerset.1 hS
  obtain ⟨T, hTA, hTk⟩ := Finset.exists_subset_card_eq hA
  have hT : T ∈ powersetCard k (range M) :=
    mem_powersetCard.2 ⟨(hTA.trans hAS).trans hSr, hTk⟩
  have hlt : ¬ M ≤ v * Nc T M S := by
    intro h; exact hnb (by simp only [BadS, mem_filter]; exact ⟨hS, T, hT, h⟩)
  have hB : B.card ≤ Nc T M S := by
    unfold Nc
    apply Finset.card_le_card
    intro b hb
    rw [mem_filter]
    refine ⟨mem_range.2 ?_, ?_⟩
    · exact mem_range.1 (hSr (hBS hb))
    · intro y hy
      simp only [blk, mem_image] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      rw [hSum]
      have := Finset.mem_image₂_of_mem (f := (· + ·)) (hTA ht) hb
      rw [add_comm]; exact this
  have : v * B.card ≤ v * Nc T M S := Nat.mul_le_mul_left _ hB
  omega


lemma small3_card (M : ℕ) (hM : 1 ≤ M) :
    ((range M).powerset.filter (fun A => A.card ≤ 3)).card ≤ 4 * M ^ 3 := by
  have hsub : (range M).powerset.filter (fun A => A.card ≤ 3) ⊆
      (range 4).biUnion (fun i => powersetCard i (range M)) := by
    intro A hA
    rw [mem_filter, mem_powerset] at hA
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨A.card, by omega, hA.1, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  simp only [card_powersetCard, card_range, Finset.sum_range_succ, Finset.sum_range_zero]
  have h0 : M.choose 0 = 1 := by simp
  have h1 : M.choose 1 ≤ M ^ 3 := (Nat.choose_le_pow M 1).trans (by
    calc M ^ 1 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by omega))
  have h2 : M.choose 2 ≤ M ^ 3 := (Nat.choose_le_pow M 2).trans (Nat.pow_le_pow_right hM (by omega))
  have h3 : M.choose 3 ≤ M ^ 3 := Nat.choose_le_pow M 3
  have h4 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

open Classical in
noncomputable def SumSets (M : ℕ) : Finset (Finset ℕ) := (range M).powerset.filter IsSum

lemma sumsets_card (M : ℕ) (hM : 1 ≤ M) :
    ((SumSets M).card : ℝ) ≤ ((BadS M 2 3).card : ℝ) + ((BadS M 4 12).card : ℝ) +
      8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M + ((rho (1 / 11) 12) ^ M) ^ 2 := by
  set X1 := (range M).powerset.filter (fun A => A.card ≤ 3) with hX1
  set Y1 := (range M).powerset.filter (fun A => 3 * A.card ≤ M) with hY1
  set Y2 := (range M).powerset.filter (fun A => 12 * A.card ≤ M) with hY2
  set Pp : Finset (Finset ℕ × Finset ℕ) := X1 ×ˢ Y1 ∪ Y1 ×ˢ X1 ∪ Y2 ×ˢ Y2 with hPp
  have hsub : SumSets M ⊆ (BadS M 2 3 ∪ BadS M 4 12) ∪
      Pp.image (fun p => Finset.image₂ (· + ·) p.1 p.2) := by
    intro S hS
    classical
    simp only [SumSets, mem_filter] at hS
    obtain ⟨hS1, A, B, h0A, h0B, hA, hB, hSum⟩ := hS
    by_cases hb1 : S ∈ BadS M 2 3
    · simp [hb1]
    by_cases hb2 : S ∈ BadS M 4 12
    · simp [hb2]
    rw [mem_union, mem_union]
    right
    obtain ⟨hAS, hBS⟩ := sub_of_sum h0A h0B hSum
    have hSr : S ⊆ range M := mem_powerset.1 hS1
    have hSum' : S = Finset.image₂ (· + ·) B A := by
      rw [hSum]; exact Finset.image₂_comm (fun a b => add_comm a b)
    have hAm : A ∈ (range M).powerset := mem_powerset.2 (hAS.trans hSr)
    have hBm : B ∈ (range M).powerset := mem_powerset.2 (hBS.trans hSr)
    rw [mem_image]
    refine ⟨(A, B), ?_, hSum.symm⟩
    rw [hPp]
    by_cases hA3 : A.card ≤ 3
    · have := sizes hS1 h0A h0B hSum hA hb1
      simp only [mem_union, mem_product, hX1, hY1, mem_filter]
      exact Or.inl (Or.inl ⟨⟨hAm, hA3⟩, hBm, by omega⟩)
    · by_cases hB3 : B.card ≤ 3
      · have := sizes hS1 h0B h0A hSum' hB hb1
        simp only [mem_union, mem_product, hX1, hY1, mem_filter]
        exact Or.inl (Or.inr ⟨⟨hAm, by omega⟩, hBm, hB3⟩)
      · have h1 := sizes hS1 h0A h0B hSum (by omega) hb2
        have h2 := sizes hS1 h0B h0A hSum' (by omega) hb2
        simp only [mem_union, mem_product, hY2, mem_filter]
        exact Or.inr ⟨⟨hAm, by omega⟩, hBm, by omega⟩
  have hc : (SumSets M).card ≤ (BadS M 2 3).card + (BadS M 4 12).card +
      (X1.card * Y1.card + Y1.card * X1.card + Y2.card * Y2.card) := by
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add (Finset.card_union_le _ _) ?_
    refine Finset.card_image_le.trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    refine Nat.add_le_add ((Finset.card_union_le _ _).trans ?_) ?_
    · rw [Finset.card_product, Finset.card_product]
    · rw [Finset.card_product]
  have hX : (X1.card : ℝ) ≤ 4 * (M : ℝ) ^ 3 := by exact_mod_cast small3_card M hM
  have hY1' : (Y1.card : ℝ) ≤ (rho (1 / 2) 3) ^ M :=
    small_count M 3 (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  have hY2' : (Y2.card : ℝ) ≤ (rho (1 / 11) 12) ^ M :=
    small_count M 12 (by norm_num) (1 / 11) (by norm_num) (by norm_num)
  have hc' : ((SumSets M).card : ℝ) ≤ ((BadS M 2 3).card : ℝ) + ((BadS M 4 12).card : ℝ) +
      ((X1.card : ℝ) * Y1.card + Y1.card * X1.card + Y2.card * Y2.card) := by
    exact_mod_cast hc
  have e1 : (X1.card : ℝ) * Y1.card ≤ 4 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M :=
    mul_le_mul hX hY1' (by positivity) (by positivity)
  have e2 : (Y1.card : ℝ) * X1.card ≤ 4 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M := by
    rw [mul_comm]; exact e1
  have e3 : (Y2.card : ℝ) * Y2.card ≤ ((rho (1 / 11) 12) ^ M) ^ 2 := by
    rw [sq]; exact mul_le_mul hY2' hY2' (by positivity) (by unfold rho; positivity)
  linarith


open Filter Topology in
lemma tail_tendsto (k L : ℕ) (hL : 1 ≤ L) (z : ℝ) (hz : 1 < z) (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ k * C / z ^ (M / L)) atTop (𝓝 0) := by
  set r : ℝ := z ^ ((L : ℝ)⁻¹) with hr
  have hr1 : 1 < r := Real.one_lt_rpow hz (by positivity)
  have hrL : r ^ L = z := Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hz0 : 0 < z := by linarith
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr1).mul_const (C * z)
  rw [zero_mul] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with M
    positivity
  · filter_upwards with M
    have h1 : r ^ M ≤ r ^ (L * (M / L + 1)) :=
      pow_le_pow_right₀ hr1.le (by have := Nat.lt_mul_div_succ M hL; omega)
    have h2 : r ^ (L * (M / L + 1)) = z ^ (M / L) * z := by
      rw [pow_mul, hrL, pow_succ]
    rw [h2] at h1
    have hzp : (0:ℝ) < z ^ (M / L) := by positivity
    have hrp : (0:ℝ) < r ^ M := by positivity
    rw [div_le_iff₀ hzp]
    calc (M : ℝ) ^ k * C = (M:ℝ) ^ k / r ^ M * C * r ^ M := by field_simp
      _ ≤ (M:ℝ) ^ k / r ^ M * C * (z ^ (M / L) * z) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring


lemma rho1_lt : rho (1 / 2) 3 < 19 / 10 :=
  rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)

lemma rho2_lt : rho (1 / 11) 12 < 7 / 5 :=
  rho_lt _ _ (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)

open Finset OMA.S_oeis_a342676

def D (n p : ℕ) : ℕ := n / 10 ^ p % 10

lemma D_lt (n p : ℕ) : D n p < 10 := Nat.mod_lt _ (by norm_num)

lemma getD_eq (n i : ℕ) : (Nat.digits 10 n).getD i 0 = D n i := Nat.getD_digits n i (by norm_num)

lemma D_div (n k j : ℕ) : D (n / 10 ^ k) j = D n (j + k) := by
  unfold D; rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]

lemma D_mod (n k j : ℕ) (h : j < k) : D (n % 10 ^ k) j = D n j := by
  unfold D
  have e : 10 ^ k = 10 ^ j * 10 ^ (k - j) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))

lemma D_zero (n : ℕ) : D n 0 = n % 10 := by simp [D]

lemma D_succ (n p : ℕ) : D n (p + 1) = D (n / 10) p := by
  rw [show n / 10 = n / 10 ^ 1 by norm_num, D_div]

lemma D_eq_zero {n M p : ℕ} (hn : n < 10 ^ M) (hp : M ≤ p) : D n p = 0 := by
  unfold D
  have : n < 10 ^ p := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hp)
  rw [Nat.div_eq_of_lt this]

lemma ext_D {a b : ℕ} (h : ∀ p, D a p = D b p) : a = b := by
  induction hs : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · omega
    · have h1 := h 0
      rw [D_zero, D_zero] at h1
      have h2 : a / 10 = b / 10 := by
        refine ih (a / 10 + b / 10) (by omega) (fun p => ?_) rfl
        rw [← D_succ, ← D_succ]; exact h _
      omega

lemma D_add (c X : ℕ) (hc : c < 10) (p : ℕ) :
    D (c + 10 * X) p = if p = 0 then c else D X (p - 1) := by
  cases p with
  | zero => simp [D_zero]; omega
  | succ p =>
    rw [D_succ]; simp
    congr 1; omega

lemma D_sum (c : ℕ → ℕ) (hc : ∀ k, c k < 10) (L p : ℕ) :
    D (∑ k ∈ range L, c k * 10 ^ k) p = if p < L then c p else 0 := by
  induction L generalizing c p with
  | zero => simp [D]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have : ∑ k ∈ range L, c (k + 1) * 10 ^ (k + 1) + c 0 * 10 ^ 0 =
        c 0 + 10 * ∑ k ∈ range L, c (k + 1) * 10 ^ k := by
      rw [Finset.mul_sum]; simp only [pow_succ]; ring_nf
    rw [this, D_add _ _ (hc 0)]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · omega
    · rw [ih (fun k => c (k + 1)) (fun k => hc _)]
      rw [if_pos (by omega)]; congr 1; omega
    · rw [ih (fun k => c (k + 1)) (fun k => hc _)]
      rw [if_neg (by omega)]

lemma lunarDigit_lt (r s k : ℕ) : lunarDigit r s k < 10 := by
  unfold lunarDigit
  have : (Finset.range (k + 1)).sup (fun i =>
      min ((Nat.digits 10 r).getD i 0) ((Nat.digits 10 s).getD (k - i) 0)) ≤ 9 := by
    apply Finset.sup_le
    intro i _
    rw [getD_eq]
    have := D_lt r i
    omega
  omega

lemma D_eq_zero_of_log {r i : ℕ} (h : Nat.log 10 r < i) : D r i = 0 := by
  have : r < 10 ^ (Nat.log 10 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  exact D_eq_zero this (by omega)

lemma lunarDigit_eq_zero (r s k : ℕ) (hk : Nat.log 10 r + Nat.log 10 s + 2 ≤ k) :
    lunarDigit r s k = 0 := by
  unfold lunarDigit
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro i hi
  rw [getD_eq, getD_eq]
  by_cases h : Nat.log 10 r < i
  · rw [D_eq_zero_of_log h]; simp
  · rw [D_eq_zero_of_log (show Nat.log 10 s < k - i by omega)]; simp

lemma D_mul (r s p : ℕ) : D (lunarMul r s) p = lunarDigit r s p := by
  unfold lunarMul
  rw [D_sum _ (lunarDigit_lt r s)]
  split_ifs with h
  · rfl
  · rw [lunarDigit_eq_zero]; omega

lemma ge_lunarDigit (r s p t : ℕ) (ht : 1 ≤ t) :
    t ≤ lunarDigit r s p ↔ ∃ i j, i + j = p ∧ t ≤ D r i ∧ t ≤ D s j := by
  unfold lunarDigit
  rw [Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega)]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [getD_eq, getD_eq, le_min_iff] at h
    exact ⟨i, p - i, by rw [mem_range] at hi; omega, h.1, h.2⟩
  · rintro ⟨i, j, hij, h1, h2⟩
    refine ⟨i, mem_range.2 (by omega), ?_⟩
    rw [getD_eq, getD_eq, le_min_iff]
    exact ⟨h1, by rw [show p - i = j by omega]; exact h2⟩

lemma char_mul (r s : ℕ) (t : ℕ) (ht : 1 ≤ t) (p : ℕ) :
    t ≤ D (lunarMul r s) p ↔ ∃ i j, i + j = p ∧ t ≤ D r i ∧ t ≤ D s j := by
  rw [D_mul]; exact ge_lunarDigit r s p t ht

lemma D_90 (i : ℕ) : D 90 i = if i = 1 then 9 else 0 := by
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i <;> rfl
  · rw [if_neg (by omega)]
    exact D_eq_zero (M := 2) (by norm_num) h

lemma lunarMul_90 (m : ℕ) : lunarMul 90 m = 10 * m := by
  apply ext_D
  intro p
  rw [D_mul]
  have h10 : D (10 * m) p = if p = 0 then 0 else D m (p - 1) := by
    have := D_add 0 m (by norm_num) p; simpa using this
  rw [h10]
  apply le_antisymm
  · unfold lunarDigit
    apply Finset.sup_le
    intro i hi
    rw [mem_range] at hi
    rw [getD_eq, getD_eq, D_90]
    split_ifs with h1 h2
    · omega
    · subst h1; exact min_le_right _ _
    · simp
    · simp
  · split_ifs with h0
    · exact Nat.zero_le _
    · unfold lunarDigit
      have hle := Finset.le_sup (f := fun i =>
        min ((Nat.digits 10 90).getD i 0) ((Nat.digits 10 m).getD (p - i) 0))
        (mem_range.2 (show 1 < p + 1 by omega))
      rw [getD_eq, getD_eq, D_90, if_pos rfl] at hle
      have := D_lt m (p - 1)
      refine le_trans ?_ hle
      omega

open Finset OMA.S_oeis_a342676

lemma count_chunks (B : ℕ) (hB : 0 < B) (L : ℕ) : ∀ (G : ℕ → Finset ℕ) (c : ℕ), (∀ m, (G m).card ≤ c) →
    ((range (B ^ L)).filter (fun n => ∀ m < L, n / B ^ m % B ∈ G m)).card ≤ c ^ L := by
  induction L with
  | zero =>
    intro G c _
    simp only [pow_zero]
    exact (card_filter_le _ _).trans (by simp)
  | succ L ih =>
    intro G c hG
    have hsub := ih (fun m => G (m + 1)) c (fun m => hG _)
    calc _ ≤ (G 0 ×ˢ (range (B ^ L)).filter (fun n => ∀ m < L, n / B ^ m % B ∈ G (m + 1))).card := by
          apply Finset.card_le_card_of_injOn (fun n => (n % B, n / B))
          · intro n hn
            simp only [mem_coe, mem_filter, mem_range, mem_product] at hn ⊢
            obtain ⟨hn1, hn2⟩ := hn
            refine ⟨?_, ?_, ?_⟩
            · have := hn2 0 (by omega); simpa using this
            · rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]; exact hn1
            · intro m hm
              have := hn2 (m + 1) (by omega)
              rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact this
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            rw [← Nat.mod_add_div x B, ← Nat.mod_add_div y B, hxy.1, hxy.2]
      _ = (G 0).card * _ := card_product _ _
      _ ≤ c * c ^ L := Nat.mul_le_mul (hG 0) hsub
      _ = c ^ (L + 1) := by ring

lemma card_split (M k : ℕ) (hk : k ≤ M) (Q P1 P2 : ℕ → Prop) [DecidablePred Q] [DecidablePred P1]
    [DecidablePred P2] (h : ∀ n < 10 ^ M, Q n → P1 (n % 10 ^ k) ∧ P2 (n / 10 ^ k)) :
    ((range (10 ^ M)).filter Q).card ≤
      ((range (10 ^ k)).filter P1).card * ((range (10 ^ (M - k))).filter P2).card := by
  rw [← card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n % 10 ^ k, n / 10 ^ k))
  · intro n hn
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hn ⊢
    obtain ⟨h1, h2⟩ := h n hn.1 hn.2
    refine ⟨⟨Nat.mod_lt _ (by positivity), h1⟩, ⟨?_, h2⟩⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact hn.1
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.mod_add_div x (10 ^ k), ← Nat.mod_add_div y (10 ^ k), hxy.1, hxy.2]

lemma count_no9 (M : ℕ) : ((range (10 ^ M)).filter (fun n => ∀ p < M, D n p ≠ 9)).card ≤ 9 ^ M := by
  have := count_chunks 10 (by norm_num) M (fun _ => (range 10).erase 9) 9 (fun _ => by decide)
  refine le_trans (Finset.card_le_card ?_) this
  intro n hn
  simp only [mem_filter, mem_range, mem_erase] at hn ⊢
  exact ⟨hn.1, fun m hm => ⟨hn.2 m hm, Nat.mod_lt _ (by norm_num)⟩⟩

def T (M n : ℕ) : Finset ℕ := (range M).filter (fun p => 5 ≤ D n p)

lemma mem_T {M n p : ℕ} : p ∈ T M n ↔ p < M ∧ 5 ≤ D n p := by
  simp [T]

lemma count_fiber (M : ℕ) (S : Finset ℕ) :
    ((range (10 ^ M)).filter (fun n => T M n = S)).card ≤ 5 ^ M := by
  have := count_chunks 10 (by norm_num) M (fun p => (range 10).filter (fun x => (5 ≤ x ↔ p ∈ S))) 5
    (fun p => by
      by_cases hp : p ∈ S
      · simp only [hp, iff_true]; decide
      · simp only [hp, iff_false, not_le]; decide)
  refine le_trans (Finset.card_le_card ?_) this
  intro n hn
  simp only [mem_filter, mem_range] at hn ⊢
  refine ⟨hn.1, fun m hm => ⟨Nat.mod_lt _ (by norm_num), ?_⟩⟩
  rw [← hn.2, mem_T]
  unfold D
  simp [hm]

lemma count_small (d : ℕ) : ((range (10 ^ d)).filter (fun x => ∀ j < d, D x j < 5)).card ≤ 5 ^ d := by
  have := count_chunks 10 (by norm_num) d (fun _ => range 5) 5 (fun _ => by simp)
  refine le_trans (Finset.card_le_card ?_) this
  intro n hn
  simp only [mem_filter, mem_range] at hn ⊢
  exact ⟨hn.1, hn.2⟩

def Pp (M d n : ℕ) : Prop := ∀ p < M, 5 ≤ D n p → p + d < M ∧ 1 ≤ D n (p + d)
def Pm (M d n : ℕ) : Prop := ∀ p < M, 5 ≤ D n p → d ≤ p ∧ 1 ≤ D n (p - d)

open Classical in
lemma Pp_small (M d : ℕ) (hd : d ≤ M) :
    ((range (10 ^ M)).filter (Pp M d)).card ≤ 10 ^ (M - d) * 5 ^ d := by
  have h := card_split M (M - d) (by omega) (Pp M d) (fun _ => True) (fun y => ∀ j < d, D y j < 5) ?_
  · refine h.trans (Nat.mul_le_mul ?_ ?_)
    · exact (card_filter_le _ _).trans (by simp)
    · rw [show M - (M - d) = d by omega]; exact count_small d
  · intro n _ hP
    refine ⟨trivial, fun j hj => ?_⟩
    rw [D_div]
    by_contra hc
    have := (hP (j + (M - d)) (by omega) (by omega)).1
    omega

open Classical in
lemma Pm_small (M d : ℕ) (hd : d ≤ M) :
    ((range (10 ^ M)).filter (Pm M d)).card ≤ 5 ^ d * 10 ^ (M - d) := by
  have h := card_split M d hd (Pm M d) (fun y => ∀ j < d, D y j < 5) (fun _ => True) ?_
  · refine h.trans (Nat.mul_le_mul ?_ ?_)
    · exact count_small d
    · exact (card_filter_le _ _).trans (by simp)
  · intro n _ hP
    refine ⟨fun j hj => ?_, trivial⟩
    rw [D_mod _ _ _ hj]
    by_contra hc
    have := (hP j (by
      by_contra hjM
      have := D_eq_zero (show n < 10 ^ M from by assumption) (show M ≤ j by omega)
      omega) (by omega)).1
    omega

lemma count_block (d : ℕ) (hd : 1 ≤ d) (P : ℕ → ℕ → Prop) [DecidableRel P] (c : ℕ)
    (hc : ((range 10 ×ˢ range 10).filter (fun x => P x.1 x.2)).card ≤ c) :
    ((range (10 ^ (d + 1))).filter (fun x => P (D x 0) (D x d))).card ≤ c * 10 ^ (d - 1) := by
  have h10 : 10 * 10 ^ (d - 1) = 10 ^ d := by rw [← pow_succ']; congr 1; omega
  calc _ ≤ (((range 10 ×ˢ range 10).filter (fun x => P x.1 x.2)) ×ˢ range (10 ^ (d - 1))).card := by
        apply Finset.card_le_card_of_injOn (fun x => ((x % 10, x / 10 ^ d), x / 10 % 10 ^ (d - 1)))
        · intro x hx
          simp only [mem_coe, mem_filter, mem_range, mem_product] at hx ⊢
          have htop : x / 10 ^ d < 10 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx.1
          have hD0 : D x 0 = x % 10 := D_zero x
          have hDd : D x d = x / 10 ^ d := by unfold D; exact Nat.mod_eq_of_lt htop
          rw [hD0, hDd] at hx
          exact ⟨⟨⟨Nat.mod_lt _ (by norm_num), htop⟩, hx.2⟩, Nat.mod_lt _ (by positivity)⟩
        · intro x _ y _ hxy
          simp only [Prod.mk.injEq] at hxy
          obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
          have e : ∀ z, z = z % 10 + 10 * (z / 10 % 10 ^ (d - 1) + 10 ^ (d - 1) * (z / 10 ^ d)) := by
            intro z
            have e1 : z / 10 / 10 ^ (d - 1) = z / 10 ^ d := by
              rw [Nat.div_div_eq_div_mul, h10]
            rw [← e1, Nat.mod_add_div, Nat.mod_add_div]
          rw [e x, e y, h1, h2, h3]
    _ = _ := by rw [card_product, card_range]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

lemma chunk_D (y w m j : ℕ) (hj : j < w) : D (y / (10 ^ w) ^ m % 10 ^ w) j = D y (j + w * m) := by
  rw [D_mod _ _ _ hj, ← pow_mul, D_div]

lemma blocks_gen (M d : ℕ) (hd : 1 ≤ d) (Q : ℕ → Prop) [DecidablePred Q] (P : ℕ → ℕ → Prop)
    [DecidableRel P] (hP : ((range 10 ×ˢ range 10).filter (fun x => P x.1 x.2)).card ≤ 95)
    (hQ : ∀ n < 10 ^ M, Q n → ∀ m, (d + 1) * (m + 1) ≤ M → P (D n ((d + 1) * m)) (D n (d + (d + 1) * m))) :
    20 ^ (M / (d + 1)) * ((range (10 ^ M)).filter Q).card ≤ 19 ^ (M / (d + 1)) * 10 ^ M := by
  set w := d + 1 with hw
  set K := M / w with hK
  have hkM : w * K ≤ M := Nat.mul_div_le M w
  set G := (range (10 ^ w)).filter (fun x => P (D x 0) (D x d)) with hG
  have hGc : G.card ≤ 95 * 10 ^ (d - 1) := count_block d hd P 95 hP
  have h := card_split M (w * K) hkM Q (fun x => ∀ m < K, x / (10 ^ w) ^ m % 10 ^ w ∈ G)
    (fun _ => True) ?_
  · have h1 : ((range (10 ^ (w * K))).filter (fun x => ∀ m < K, x / (10 ^ w) ^ m % 10 ^ w ∈ G)).card
        ≤ (95 * 10 ^ (d - 1)) ^ K := by
      rw [pow_mul]
      exact count_chunks (10 ^ w) (by positivity) K (fun _ => G) _ (fun _ => hGc)
    have h2 : ((range (10 ^ (M - w * K))).filter (fun _ => True)).card ≤ 10 ^ (M - w * K) :=
      (card_filter_le _ _).trans (by simp)
    have h3 := h.trans (Nat.mul_le_mul h1 h2)
    calc 20 ^ K * ((range (10 ^ M)).filter Q).card
        ≤ 20 ^ K * ((95 * 10 ^ (d - 1)) ^ K * 10 ^ (M - w * K)) := Nat.mul_le_mul_left _ h3
      _ = 19 ^ K * 10 ^ M := by
        have e1 : 20 * (95 * 10 ^ (d - 1)) = 19 * 10 ^ w := by
          rw [hw, show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
        rw [← mul_assoc, ← mul_pow, e1, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
          Nat.add_sub_cancel' hkM]
  · intro n hn hQn
    refine ⟨fun m hm => ?_, trivial⟩
    have hmK : w * (m + 1) ≤ w * K := Nat.mul_le_mul_left _ hm
    have hm1 : w * (m + 1) = w * m + w := by ring
    rw [hG, mem_filter]
    refine ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
    rw [chunk_D _ _ _ _ (by omega), chunk_D _ _ _ _ (by omega), D_mod _ _ _ (by omega),
      D_mod _ _ _ (by omega)]
    have := hQ n hn hQn m (by omega)
    simpa using this

open Finset OMA.S_oeis_a342676

lemma pos_lt {M n q : ℕ} (hn : n < 10 ^ M) (h : 1 ≤ D n q) : q < M := by
  by_contra hq
  have := D_eq_zero hn (show M ≤ q by omega)
  omega

lemma caseB (M n r s : ℕ) (hn : n < 10 ^ M)
    (hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ D n p ↔ ∃ i j, i + j = p ∧ t ≤ D r i ∧ t ≤ D s j)
    (hr : r ≠ 9) (h0 : 1 ≤ D n 0) (i0 : ℕ) (hi0 : 9 ≤ D r i0) (k0 : ℕ) (hk0 : 5 ≤ D s k0)
    (huniq : ∀ i, 5 ≤ D r i → i = i0) : ∃ d ∈ Ico 1 M, Pp M d n ∨ Pm M d n := by
  have hj : ∃ j, j ≠ i0 ∧ 1 ≤ D r j := by
    by_contra hall
    push Not at hall
    rcases Nat.eq_zero_or_pos i0 with hz | hz
    · apply hr
      apply ext_D
      intro p
      rcases Nat.eq_zero_or_pos p with hp | hp
      · subst hp; subst hz
        have := D_lt r 0
        have h9 : D 9 0 = 9 := rfl
        omega
      · have h1 := hall p (by omega)
        have h2 : D 9 p = 0 := D_eq_zero (M := 1) (by norm_num) (by omega)
        omega
    · obtain ⟨i, j, hij, h1, _⟩ := (hchar 1 le_rfl 0).1 h0
      have := hall i (by omega)
      omega
  obtain ⟨j, hji, hj1⟩ := hj
  have key : ∀ p, 5 ≤ D n p → i0 ≤ p ∧ 1 ≤ D n (j + (p - i0)) := by
    intro p hp
    obtain ⟨i, k, hik, h1, h2⟩ := (hchar 5 (by norm_num) p).1 hp
    have := huniq i h1
    subst this
    refine ⟨by omega, (hchar 1 le_rfl _).2 ⟨j, k, by omega, hj1, by omega⟩⟩
  have hp0 : 5 ≤ D n (i0 + k0) := (hchar 5 (by norm_num) _).2 ⟨i0, k0, rfl, by omega, hk0⟩
  have hq0 := (key _ hp0).2
  have hq0M := pos_lt hn hq0
  have hp0M := pos_lt hn (show 1 ≤ D n (i0 + k0) by omega)
  rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
  · refine ⟨i0 - j, mem_Ico.2 ⟨by omega, by omega⟩, Or.inr ?_⟩
    intro p _ hp
    obtain ⟨h1, h2⟩ := key p hp
    refine ⟨by omega, ?_⟩
    rw [show p - (i0 - j) = j + (p - i0) by omega]; exact h2
  · refine ⟨j - i0, mem_Ico.2 ⟨by omega, by omega⟩, Or.inl ?_⟩
    intro p _ hp
    obtain ⟨h1, h2⟩ := key p hp
    rw [show p + (j - i0) = j + (p - i0) by omega]
    exact ⟨pos_lt hn h2, h2⟩

lemma caseA (M n r s : ℕ) (hn : n < 10 ^ M)
    (hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ D n p ↔ ∃ i j, i + j = p ∧ t ≤ D r i ∧ t ≤ D s j)
    (i0 i1 j0 j1 : ℕ) (hi : i0 ≠ i1) (hj : j0 ≠ j1) (hi0 : 5 ≤ D r i0) (hi1 : 5 ≤ D r i1)
    (hj0 : 5 ≤ D s j0) (hj1 : 5 ≤ D s j1) :
    ∃ c < M, ∃ S ∈ SumSets M, T M n = S.image (· + c) := by
  have hsum : ∀ i j, 5 ≤ D r i → 5 ≤ D s j → i + j < M ∧ 5 ≤ D n (i + j) := by
    intro i j h1 h2
    have := (hchar 5 (by norm_num) (i + j)).2 ⟨i, j, rfl, h1, h2⟩
    exact ⟨pos_lt hn (by omega), this⟩
  set Tr := (range M).filter (fun i => 5 ≤ D r i) with hTr
  set Ts := (range M).filter (fun j => 5 ≤ D s j) with hTs
  have mTr : ∀ {i}, i ∈ Tr ↔ i < M ∧ 5 ≤ D r i := by intro i; simp [hTr]
  have mTs : ∀ {j}, j ∈ Ts ↔ j < M ∧ 5 ≤ D s j := by intro j; simp [hTs]
  have hTrne : Tr.Nonempty := ⟨i0, mTr.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hi0⟩⟩
  have hTsne : Ts.Nonempty := ⟨j0, mTs.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hj0⟩⟩
  set a := Tr.min' hTrne with ha
  set b := Ts.min' hTsne with hb
  have haT : a ∈ Tr := Tr.min'_mem hTrne
  have hbT : b ∈ Ts := Ts.min'_mem hTsne
  have hale : ∀ i ∈ Tr, a ≤ i := fun i hi => Tr.min'_le i hi
  have hble : ∀ j ∈ Ts, b ≤ j := fun j hj => Ts.min'_le j hj
  set A := Tr.image (· - a) with hA
  set B := Ts.image (· - b) with hB
  set S := Finset.image₂ (· + ·) A B with hS
  have hmemS : ∀ x, x ∈ S ↔ ∃ i ∈ Tr, ∃ j ∈ Ts, x = (i - a) + (j - b) := by
    intro x
    simp only [hS, hA, hB, mem_image₂, mem_image]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  have hab := hsum a b (mTr.1 haT).2 (mTs.1 hbT).2
  refine ⟨a + b, hab.1, S, ?_, ?_⟩
  · simp only [SumSets, mem_filter, mem_powerset]
    refine ⟨?_, A, B, ?_, ?_, ?_, ?_, rfl⟩
    · intro x hx
      obtain ⟨i, hi, j, hj, rfl⟩ := (hmemS x).1 hx
      have := hsum i j (mTr.1 hi).2 (mTs.1 hj).2
      exact mem_range.2 (by omega)
    · exact mem_image.2 ⟨a, haT, by simp⟩
    · exact mem_image.2 ⟨b, hbT, by simp⟩
    · have m0 : i0 ∈ Tr := mTr.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hi0⟩
      have m1 : i1 ∈ Tr := mTr.2 ⟨by have := (hsum i1 j0 hi1 hj0).1; omega, hi1⟩
      have := hale _ m0
      have := hale _ m1
      exact Finset.one_lt_card.2 ⟨i0 - a, mem_image.2 ⟨i0, m0, rfl⟩, i1 - a,
        mem_image.2 ⟨i1, m1, rfl⟩, by omega⟩
    · have m0 : j0 ∈ Ts := mTs.2 ⟨by have := (hsum i0 j0 hi0 hj0).1; omega, hj0⟩
      have m1 : j1 ∈ Ts := mTs.2 ⟨by have := (hsum i0 j1 hi0 hj1).1; omega, hj1⟩
      have := hble _ m0
      have := hble _ m1
      exact Finset.one_lt_card.2 ⟨j0 - b, mem_image.2 ⟨j0, m0, rfl⟩, j1 - b,
        mem_image.2 ⟨j1, m1, rfl⟩, by omega⟩
  · ext p
    rw [mem_T, mem_image]
    constructor
    · rintro ⟨hpM, hp⟩
      obtain ⟨i, j, hij, h1, h2⟩ := (hchar 5 (by norm_num) p).1 hp
      have hiT : i ∈ Tr := mTr.2 ⟨by omega, h1⟩
      have hjT : j ∈ Ts := mTs.2 ⟨by omega, h2⟩
      have := hale i hiT
      have := hble j hjT
      exact ⟨(i - a) + (j - b), (hmemS _).2 ⟨i, hiT, j, hjT, rfl⟩, by omega⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, j, hj, rfl⟩ := (hmemS x).1 hx
      have := hale i hi
      have := hble j hj
      have h := hsum i j (mTr.1 hi).2 (mTs.1 hj).2
      rw [show i - a + (j - b) + (a + b) = i + j by omega]
      exact h

lemma comp_bad (M n r s : ℕ) (hn : n < 10 ^ M) (hrs : lunarMul r s = n) (hr : r ≠ 9) (hs : s ≠ 9)
    (h0 : n % 10 ≠ 0) :
    (∀ p < M, D n p ≠ 9) ∨ (∃ c < M, ∃ S ∈ SumSets M, T M n = S.image (· + c)) ∨
      (∃ d ∈ Ico 1 M, Pp M d n ∨ Pm M d n) := by
  have hchar : ∀ t, 1 ≤ t → ∀ p, t ≤ D n p ↔ ∃ i j, i + j = p ∧ t ≤ D r i ∧ t ≤ D s j := by
    intro t ht p; rw [← hrs]; exact char_mul r s t ht p
  have hchar' : ∀ t, 1 ≤ t → ∀ p, t ≤ D n p ↔ ∃ i j, i + j = p ∧ t ≤ D s i ∧ t ≤ D r j := by
    intro t ht p
    rw [hchar t ht p]
    constructor
    · rintro ⟨i, j, h, h1, h2⟩; exact ⟨j, i, by omega, h2, h1⟩
    · rintro ⟨i, j, h, h1, h2⟩; exact ⟨j, i, by omega, h2, h1⟩
  have hD0 : 1 ≤ D n 0 := by rw [D_zero]; omega
  by_cases h9 : ∀ p < M, D n p ≠ 9
  · exact Or.inl h9
  push Not at h9
  obtain ⟨p0, _, hp0⟩ := h9
  obtain ⟨i0, j0, _, hi0, hj0⟩ := (hchar 9 (by norm_num) p0).1 (by omega)
  right
  by_cases hu : ∀ i, 5 ≤ D r i → i = i0
  · exact Or.inr (caseB M n r s hn hchar hr hD0 i0 hi0 j0 (by omega) hu)
  by_cases hv : ∀ j, 5 ≤ D s j → j = j0
  · exact Or.inr (caseB M n s r hn hchar' hs hD0 j0 hj0 i0 (by omega) hv)
  push Not at hu hv
  obtain ⟨i1, hi1, hi1'⟩ := hu
  obtain ⟨j1, hj1, hj1'⟩ := hv
  exact Or.inl (caseA M n r s hn hchar i0 i1 j0 j1 (Ne.symm hi1') (Ne.symm hj1') (by omega) hi1
    (by omega) hj1)

open Finset OMA.S_oeis_a342676

lemma hP_plus : ((range 10 ×ˢ range 10).filter (fun x : ℕ × ℕ => 5 ≤ x.1 → 1 ≤ x.2)).card ≤ 95 := by
  decide

lemma hP_minus : ((range 10 ×ˢ range 10).filter (fun x : ℕ × ℕ => 5 ≤ x.2 → 1 ≤ x.1)).card ≤ 95 := by
  decide

open Classical in
lemma Pp_blocks (M d : ℕ) (hd : 1 ≤ d) :
    20 ^ (M / (d + 1)) * ((range (10 ^ M)).filter (Pp M d)).card ≤ 19 ^ (M / (d + 1)) * 10 ^ M := by
  refine blocks_gen M d hd (Pp M d) (fun a b => 5 ≤ a → 1 ≤ b) hP_plus ?_
  intro n _ hQ m hm
  have e : (d + 1) * (m + 1) = (d + 1) * m + (d + 1) := by ring
  intro ha
  have := (hQ ((d + 1) * m) (by omega) ha).2
  rwa [add_comm] at this

open Classical in
lemma Pm_blocks (M d : ℕ) (hd : 1 ≤ d) :
    20 ^ (M / (d + 1)) * ((range (10 ^ M)).filter (Pm M d)).card ≤ 19 ^ (M / (d + 1)) * 10 ^ M := by
  refine blocks_gen M d hd (Pm M d) (fun a b => 5 ≤ b → 1 ≤ a) hP_minus ?_
  intro n _ hQ m hm
  have e : (d + 1) * (m + 1) = (d + 1) * m + (d + 1) := by ring
  intro hb
  have := (hQ (d + (d + 1) * m) (by omega) hb).2
  rwa [Nat.add_sub_cancel_left] at this

lemma real_small (M d : ℕ) (hd : d ≤ M) (c : ℕ) (hc : c ≤ 10 ^ (M - d) * 5 ^ d) :
    (c : ℝ) ≤ 10 ^ M * (1 / 2) ^ d := by
  have h : (c : ℝ) ≤ (10 : ℝ) ^ (M - d) * 5 ^ d := by exact_mod_cast hc
  refine h.trans (le_of_eq ?_)
  have e : (10 : ℝ) ^ M = 10 ^ (M - d) * 10 ^ d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [e, mul_assoc, ← mul_pow]; norm_num

lemma real_blocks (M K c : ℕ) (hc : 20 ^ K * c ≤ 19 ^ K * 10 ^ M) :
    (c : ℝ) ≤ 10 ^ M * (19 / 20) ^ K := by
  have h : (20 : ℝ) ^ K * c ≤ 19 ^ K * 10 ^ M := by exact_mod_cast hc
  have h20 : (0 : ℝ) < 20 ^ K := by positivity
  rw [div_pow, mul_div_assoc', le_div_iff₀ h20]
  linarith

lemma sqrt_bound (M d : ℕ) (hd : 1 ≤ d) (hdM : d < M) (c : ℕ)
    (h1 : c ≤ 10 ^ (M - d) * 5 ^ d) (h2 : 20 ^ (M / (d + 1)) * c ≤ 19 ^ (M / (d + 1)) * 10 ^ M) :
    (c : ℝ) ≤ 10 ^ M * (19 / 20) ^ (Nat.sqrt M) := by
  set s := Nat.sqrt M with hs
  by_cases hsd : s ≤ d
  · refine (real_small M d hdM.le c h1).trans ?_
    gcongr 10 ^ M * ?_
    calc ((1 : ℝ) / 2) ^ d ≤ (1 / 2) ^ s := pow_le_pow_of_le_one (by norm_num) (by norm_num) hsd
      _ ≤ (19 / 20) ^ s := pow_le_pow_left₀ (by norm_num) (by norm_num) s
  · refine (real_blocks M _ c h2).trans ?_
    gcongr 10 ^ M * ?_
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    have hs1 : 0 < s := by omega
    have hss : s * s ≤ M := Nat.sqrt_le M
    calc s ≤ M / s := (Nat.le_div_iff_mul_le hs1).2 hss
      _ ≤ M / (d + 1) := Nat.div_le_div_left (by omega) (by omega)

open Classical in
noncomputable def Bad (M : ℕ) : Finset ℕ := (range (10 ^ M)).filter (fun n =>
  (∀ p < M, D n p ≠ 9) ∨ (∃ c < M, ∃ S ∈ SumSets M, T M n = S.image (· + c)) ∨
      (∃ d ∈ Ico 1 M, Pp M d n ∨ Pm M d n))

open Classical in
lemma bad_card_le (M : ℕ) :
    ((Bad M).card : ℝ) ≤ 9 ^ M + M * (SumSets M).card * 5 ^ M +
      2 * M * (10 ^ M * (19 / 20) ^ (Nat.sqrt M)) := by
  set F1 := (range (10 ^ M)).filter (fun n => ∀ p < M, D n p ≠ 9)
  set F2 := (range M ×ˢ SumSets M).biUnion
    (fun cs => (range (10 ^ M)).filter (fun n => T M n = cs.2.image (· + cs.1)))
  set F3 := (Ico 1 M).biUnion (fun d => (range (10 ^ M)).filter (Pp M d) ∪
    (range (10 ^ M)).filter (Pm M d))
  have hsub : Bad M ⊆ F1 ∪ F2 ∪ F3 := by
    intro n hn
    simp only [Bad, mem_filter, mem_range] at hn
    obtain ⟨hn, h | ⟨c, hc, S, hS, hT⟩ | ⟨d, hd, h⟩⟩ := hn
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_range.2 hn, h⟩))
    · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨(c, S), ?_, ?_⟩))
      · exact mem_product.2 ⟨mem_range.2 hc, hS⟩
      · exact mem_filter.2 ⟨mem_range.2 hn, hT⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨d, hd, ?_⟩)
      rcases h with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 hn, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 hn, h⟩)
  have c1 : (F1.card : ℝ) ≤ 9 ^ M := by exact_mod_cast count_no9 M
  have c2 : (F2.card : ℝ) ≤ M * (SumSets M).card * 5 ^ M := by
    have : F2.card ≤ (range M ×ˢ SumSets M).card * 5 ^ M := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun cs _ => count_fiber M _)
    rw [card_product, card_range] at this
    exact_mod_cast this
  have c3 : (F3.card : ℝ) ≤ 2 * M * (10 ^ M * (19 / 20) ^ (Nat.sqrt M)) := by
    have h1 : (F3.card : ℝ) ≤ ∑ d ∈ Ico 1 M, ((((range (10 ^ M)).filter (Pp M d)).card : ℝ) +
        (((range (10 ^ M)).filter (Pm M d)).card : ℝ)) := by
      have : F3.card ≤ ∑ d ∈ Ico 1 M, (((range (10 ^ M)).filter (Pp M d)).card +
          ((range (10 ^ M)).filter (Pm M d)).card) :=
        card_biUnion_le.trans (Finset.sum_le_sum (fun d _ => card_union_le _ _))
      exact_mod_cast this
    refine h1.trans ?_
    have h2 : ∀ d ∈ Ico 1 M, ((((range (10 ^ M)).filter (Pp M d)).card : ℝ) +
        (((range (10 ^ M)).filter (Pm M d)).card : ℝ)) ≤ 2 * (10 ^ M * (19 / 20) ^ (Nat.sqrt M)) := by
      intro d hd
      rw [mem_Ico] at hd
      have a1 := sqrt_bound M d hd.1 hd.2 _ (Pp_small M d hd.2.le) (Pp_blocks M d hd.1)
      have a2 := sqrt_bound M d hd.1 hd.2 _ (by rw [mul_comm]; exact Pm_small M d hd.2.le)
        (Pm_blocks M d hd.1)
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
    have : (0 : ℝ) ≤ 10 ^ M * (19 / 20) ^ (Nat.sqrt M) := by positivity
    nlinarith
  calc ((Bad M).card : ℝ) ≤ ((F1 ∪ F2 ∪ F3).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (F1.card : ℝ) + F2.card + F3.card := by
        have := (card_union_le (F1 ∪ F2) F3).trans (Nat.add_le_add_right (card_union_le F1 F2) _)
        exact_mod_cast this
    _ ≤ _ := by linarith

open Finset OMA.S_oeis_a342676

open Filter Topology in
lemma sumsets_small_M :
    Tendsto (fun M : ℕ => (M : ℝ) * ((SumSets M).card : ℝ) / 2 ^ M) atTop (𝓝 0) := by
  set z : ℝ := 101 / 100 with hz
  have hz1 : 1 < z := by rw [hz]; norm_num
  have hc1 : 1 + (z ^ (2 * 3 + 1) - 1) / 2 ^ 2 ≤ z ^ 2 := by rw [hz]; norm_num
  have hc2 : 1 + (z ^ (1 * 12 + 1) - 1) / 2 ^ 4 ≤ z ^ 1 := by rw [hz]; norm_num
  have hT1 := tail_tendsto 3 15 (by norm_num) z hz1 5 (by norm_num)
  have hT2 := tail_tendsto 5 204 (by norm_num) z hz1 17 (by norm_num)
  have hT3 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := (19 / 20 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)).const_mul 8
  have hT4 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := (49 / 50 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hsum := ((hT1.add hT2).add hT3).add hT4
  have hsum' : Tendsto (fun M : ℕ => (M : ℝ) ^ 3 * 5 / z ^ (M / 15) + (M : ℝ) ^ 5 * 17 / z ^ (M / 204)
      + 8 * ((M : ℝ) ^ 4 * (19 / 20) ^ M) + (M : ℝ) ^ 1 * (49 / 50) ^ M) atTop (𝓝 0) := by
    simpa using hsum
  refine squeeze_zero' ?_ ?_ hsum'
  · filter_upwards with M; positivity
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have h2 : (0:ℝ) < 2 ^ M := by positivity
    have hs := sumsets_card M hM
    have b1 := bad_card M 2 3 2 1 z hz1.le (by norm_num) (by norm_num) hc1
    have b2 := bad_card M 4 12 1 1 z hz1.le (by norm_num) (by norm_num) hc2
    have e1 : 1 * M / (3 * (2 * 2 + 1)) = M / 15 := by omega
    have e2 : 1 * M / (12 * (4 * 4 + 1)) = M / 204 := by omega
    rw [e1] at b1
    rw [e2] at b2
    have hch1 : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow M 2
    have hch2 : (M.choose 4 : ℝ) ≤ (M : ℝ) ^ 4 := by exact_mod_cast Nat.choose_le_pow M 4
    have hzp1 : (0:ℝ) < z ^ (M / 15) := by positivity
    have hzp2 : (0:ℝ) < z ^ (M / 204) := by positivity
    have f1 : ((BadS M 2 3).card : ℝ) ≤ ((M : ℝ) ^ 2 * 5 / z ^ (M / 15)) * 2 ^ M := by
      refine b1.trans ?_
      push_cast
      have : (M.choose 2 : ℝ) * (5 * (2 ^ M / z ^ (M / 15))) =
          (M.choose 2 : ℝ) * 5 / z ^ (M / 15) * 2 ^ M := by
        field_simp
      rw [this]
      gcongr
    have f2 : ((BadS M 4 12).card : ℝ) ≤ ((M : ℝ) ^ 4 * 17 / z ^ (M / 204)) * 2 ^ M := by
      refine b2.trans ?_
      push_cast
      have : (M.choose 4 : ℝ) * (17 * (2 ^ M / z ^ (M / 204))) =
          (M.choose 4 : ℝ) * 17 / z ^ (M / 204) * 2 ^ M := by
        field_simp
      rw [this]
      gcongr
    have f3 : 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M ≤ 8 * ((M : ℝ) ^ 3 * (19 / 20) ^ M) * 2 ^ M := by
      have h0 : 0 ≤ rho (1 / 2) 3 := by unfold rho; positivity
      have : (rho (1 / 2) 3) ^ M ≤ (19 / 10) ^ M := pow_le_pow_left₀ h0 rho1_lt.le M
      have h19 : ((19:ℝ) / 10) ^ M = (19 / 20) ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
      rw [h19] at this
      calc 8 * (M : ℝ) ^ 3 * (rho (1 / 2) 3) ^ M ≤ 8 * (M : ℝ) ^ 3 * ((19 / 20) ^ M * 2 ^ M) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have f4 : ((rho (1 / 11) 12) ^ M) ^ 2 ≤ (49 / 50) ^ M * 2 ^ M := by
      have h0 : 0 ≤ rho (1 / 11) 12 := by unfold rho; positivity
      have h1 : (rho (1 / 11) 12) ^ 2 ≤ (7 / 5) ^ 2 := pow_le_pow_left₀ h0 rho2_lt.le 2
      have h2' : ((rho (1 / 11) 12) ^ 2) ^ M ≤ ((7 / 5 : ℝ) ^ 2) ^ M := pow_le_pow_left₀ (by positivity) h1 M
      have : ((rho (1 / 11) 12) ^ M) ^ 2 = ((rho (1 / 11) 12) ^ 2) ^ M := by ring
      rw [this]
      refine h2'.trans (le_of_eq ?_)
      rw [← mul_pow]; norm_num
    have hMr : (0 : ℝ) ≤ M := by positivity
    have key : ((SumSets M).card : ℝ) ≤ ((M : ℝ) ^ 2 * 5 / z ^ (M / 15) + (M : ℝ) ^ 4 * 17 / z ^ (M / 204)
        + 8 * ((M : ℝ) ^ 3 * (19 / 20) ^ M) + (49 / 50) ^ M) * 2 ^ M := by
      nlinarith [hs, f1, f2, f3, f4]
    rw [div_le_iff₀ h2]
    have e : ((M : ℝ) ^ 3 * 5 / z ^ (M / 15) + (M : ℝ) ^ 5 * 17 / z ^ (M / 204)
        + 8 * ((M : ℝ) ^ 4 * (19 / 20) ^ M) + (M : ℝ) ^ 1 * (49 / 50) ^ M) * 2 ^ M =
        (M : ℝ) * (((M : ℝ) ^ 2 * 5 / z ^ (M / 15) + (M : ℝ) ^ 4 * 17 / z ^ (M / 204)
        + 8 * ((M : ℝ) ^ 3 * (19 / 20) ^ M) + (49 / 50) ^ M) * 2 ^ M) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left key hMr

open Finset OMA.S_oeis_a342676

open Filter Topology in
lemma sqrt_term_small :
    Tendsto (fun M : ℕ => 2 * (M : ℝ) * (19 / 20) ^ (Nat.sqrt M)) atTop (𝓝 0) := by
  have hr : |(19 / 20 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have g2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  have g1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  have g0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
  have g : Tendsto (fun s : ℕ => 2 * ((s : ℝ) ^ 2 * (19 / 20) ^ s) + 4 * ((s : ℝ) ^ 1 * (19 / 20) ^ s)
      + 2 * ((s : ℝ) ^ 0 * (19 / 20) ^ s)) atTop (𝓝 0) := by
    have := ((g2.const_mul 2).add (g1.const_mul 4)).add (g0.const_mul 2)
    simpa using this
  have hs : Tendsto Nat.sqrt atTop atTop :=
    tendsto_atTop_atTop.2 (fun b => ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩)
  refine squeeze_zero' ?_ ?_ (g.comp hs)
  · filter_upwards with M; positivity
  · filter_upwards with M
    simp only [Function.comp]
    have h1 : M < (Nat.sqrt M + 1) * (Nat.sqrt M + 1) := Nat.lt_succ_sqrt M
    have h2 : (M : ℝ) ≤ ((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1) := by exact_mod_cast h1.le
    have h3 : (0 : ℝ) ≤ (19 / 20) ^ (Nat.sqrt M) := by positivity
    have e : 2 * ((Nat.sqrt M : ℝ) ^ 2 * (19 / 20) ^ Nat.sqrt M) + 4 * ((Nat.sqrt M : ℝ) ^ 1 *
        (19 / 20) ^ Nat.sqrt M) + 2 * ((Nat.sqrt M : ℝ) ^ 0 * (19 / 20) ^ Nat.sqrt M) =
        2 * (((Nat.sqrt M : ℝ) + 1) * ((Nat.sqrt M : ℝ) + 1)) * (19 / 20) ^ Nat.sqrt M := by ring
    rw [e]
    gcongr

noncomputable def beta (M : ℕ) : ℝ :=
  (9 / 10) ^ M + (M : ℝ) * ((SumSets M).card : ℝ) / 2 ^ M + 2 * (M : ℝ) * (19 / 20) ^ (Nat.sqrt M)

open Filter Topology in
lemma beta_tendsto : Tendsto beta atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)
  have := (h1.add sumsets_small_M).add sqrt_term_small
  simp only [zero_add] at this
  exact this

lemma bad_beta (M : ℕ) : ((Bad M).card : ℝ) ≤ beta M * 10 ^ M := by
  refine (bad_card_le M).trans (le_of_eq ?_)
  unfold beta
  have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
  have e1 : (9 : ℝ) ^ M = (9 / 10) ^ M * 10 ^ M := by rw [← mul_pow]; norm_num
  have e2 : (5 : ℝ) ^ M = 10 ^ M / 2 ^ M := by
    rw [eq_div_iff h2, ← mul_pow]; norm_num
  rw [e1, e2]
  field_simp

lemma count_nz (n : ℕ) : ((range n).filter (fun m => m % 10 ≠ 0)).card = n - (n + 9) / 10 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : n % 10 ≠ 0
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [if_neg h, ih]; omega

lemma not_prime_mul10 (n : ℕ) (h0 : n % 10 = 0) (hn0 : n ≠ 0) (hn90 : n ≠ 90) : ¬ IsLunarPrime n := by
  rintro ⟨_, _, h⟩
  have hn10 : 10 ≤ n := by omega
  have := h 90 (mem_range.2 (by omega)) (n / 10) (mem_range.2 (by omega))
    (by rw [lunarMul_90]; omega)
  omega

lemma a_upper (N : ℕ) : (a N : ℝ) ≤ 9 * (N : ℝ) / 10 + 3 := by
  set NZ := (range (N + 1)).filter (fun m => m % 10 ≠ 0) with hNZ
  have hsub : (range (N + 1)).filter IsLunarPrime ⊆ insert 0 (insert 90 NZ) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    simp only [mem_insert, hNZ, mem_filter, mem_range]
    by_contra hcon
    push Not at hcon
    exact not_prime_mul10 n (by have := hcon.2.2; omega) hcon.1 hcon.2.1 hn.2
  have h1 : a N ≤ 2 + (N - N / 10) := by
    unfold a
    calc _ ≤ (insert 0 (insert 90 NZ)).card := Finset.card_le_card hsub
      _ ≤ 2 + (N - N / 10) := by
          have c1 := Finset.card_insert_le 0 (insert 90 NZ)
          have c2 := Finset.card_insert_le 90 NZ
          have c3 := count_nz (N + 1)
          rw [← hNZ] at c3
          omega
  have h2 : 10 * (2 + (N - N / 10)) ≤ 9 * N + 30 := by omega
  have h3 : (10 : ℝ) * (a N : ℝ) ≤ 9 * N + 30 := by
    have : 10 * a N ≤ 9 * N + 30 := by omega
    exact_mod_cast this
  linarith

lemma a_lower (N M : ℕ) (hN : N < 10 ^ M) :
    9 * (N : ℝ) / 10 - 3 - ((Bad M).card : ℝ) ≤ (a N : ℝ) := by
  set NZ := (range (N + 1)).filter (fun m => m % 10 ≠ 0) with hNZ
  set Comp := NZ.filter (fun n => n ≠ 1 ∧ n ≠ 9 ∧ ¬ IsLunarPrime n) with hComp
  have hsub : NZ \ (insert 1 (insert 9 Comp)) ⊆ (range (N + 1)).filter IsLunarPrime := by
    intro n hn
    rw [mem_sdiff] at hn
    obtain ⟨hnO, hnX⟩ := hn
    rw [mem_filter]
    refine ⟨(mem_filter.1 hnO).1, ?_⟩
    by_contra hnp
    apply hnX
    simp only [mem_insert]
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h9 : n = 9
      · exact Or.inr (Or.inl h9)
      · right; right
        rw [hComp, mem_filter]
        exact ⟨hnO, h1, h9, hnp⟩
  have hbad : Comp ⊆ Bad M := by
    intro n hn
    rw [hComp, hNZ] at hn
    simp only [mem_filter, mem_range] at hn
    obtain ⟨⟨hnN, h0⟩, hn1, hn9, hnp⟩ := hn
    have hcomp : ∃ r s, lunarMul r s = n ∧ r ≠ 9 ∧ s ≠ 9 := by
      by_contra hcon
      apply hnp
      refine ⟨hn1, hn9, fun r _ s _ hrs => ?_⟩
      by_contra hh
      push Not at hh
      exact hcon ⟨r, s, hrs, hh.1, hh.2⟩
    obtain ⟨r, s, hrs, hr, hs⟩ := hcomp
    have hnM : n < 10 ^ M := by omega
    simp only [Bad, mem_filter, mem_range]
    exact ⟨hnM, comp_bad M n r s hnM hrs hr hs h0⟩
  have c1 : NZ.card ≤ (NZ \ (insert 1 (insert 9 Comp))).card + (insert 1 (insert 9 Comp)).card :=
    Finset.card_le_card_sdiff_add_card
  have c2 : (insert 1 (insert 9 Comp)).card ≤ Comp.card + 2 := by
    have := Finset.card_insert_le 1 (insert 9 Comp)
    have := Finset.card_insert_le 9 Comp
    omega
  have c3 : (NZ \ (insert 1 (insert 9 Comp))).card ≤ a N := Finset.card_le_card hsub
  have c4 : NZ.card = N - N / 10 := by
    have := count_nz (N + 1); rw [← hNZ] at this; rw [this]; omega
  have c5 : Comp.card ≤ (Bad M).card := Finset.card_le_card hbad
  have c6 : 9 * N ≤ 10 * (a N + (Bad M).card + 2) + 10 := by omega
  have c7 : (9 : ℝ) * N ≤ 10 * ((a N : ℝ) + ((Bad M).card : ℝ) + 2) + 10 := by exact_mod_cast c6
  linarith


end LM

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a342676.main := by
  show Tendsto (fun n : ℕ => (OMA.S_oeis_a342676.a n : ℝ) / n) atTop (𝓝 (9 / 10))
  have hg : Tendsto (fun N : ℕ => Nat.log 10 N + 1) atTop atTop := by
    refine tendsto_atTop_atTop.2 (fun b => ⟨10 ^ b, fun N hN => ?_⟩)
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 10) hN
    omega
  have hε := LM.beta_tendsto.comp hg
  have h1 : Tendsto (fun N : ℕ => (3 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hlow : Tendsto (fun N : ℕ => 9 / 10 - (3 : ℝ) / N -
      10 * LM.beta (Nat.log 10 N + 1)) atTop (𝓝 (9 / 10)) := by
    have := (tendsto_const_nhds (x := (9 / 10 : ℝ))).sub h1 |>.sub (hε.const_mul 10)
    simpa using this
  have hup : Tendsto (fun N : ℕ => 9 / 10 + (3 : ℝ) / N) atTop (𝓝 (9 / 10)) := by
    have := (tendsto_const_nhds (x := (9 / 10 : ℝ))).add h1
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    set M := Nat.log 10 N + 1 with hM
    have hlt : N < 10 ^ M := Nat.lt_pow_succ_log_self (by norm_num) N
    have hle : 10 ^ M ≤ 10 * N := by
      have := Nat.pow_log_le_self 10 (by omega : N ≠ 0)
      rw [hM, pow_succ]; omega
    have hlo := LM.a_lower N M hlt
    have hleR : (10 : ℝ) ^ M ≤ 10 * N := by exact_mod_cast hle
    have hb := LM.bad_beta M
    have hβ0 : 0 ≤ LM.beta M := by
      unfold LM.beta; positivity
    have hB : ((LM.Bad M).card : ℝ) ≤ 10 * LM.beta M * N := by
      calc ((LM.Bad M).card : ℝ) ≤ LM.beta M * 10 ^ M := hb
        _ ≤ LM.beta M * (10 * N) := mul_le_mul_of_nonneg_left hleR hβ0
        _ = _ := by ring
    rw [le_div_iff₀ hNr]
    have : (9 / 10 - (3 : ℝ) / N - 10 * LM.beta M) * N = 9 * N / 10 - 3 - 10 * LM.beta M * N := by
      field_simp
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hNr]
    have := LM.a_upper N
    have e : (9 / 10 + (3 : ℝ) / N) * N = 9 * N / 10 + 3 := by field_simp
    rw [e]; exact this
