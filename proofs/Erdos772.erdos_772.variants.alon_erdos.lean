import FormalConjectures.ErdosProblems.«772»

/-! Probabilistic deletion proof of the Alon–Erdős `n^(2/3)` Sidon-subset lower bound. -/

open Finset Filter Erdos772 AdditiveCombinatorics

namespace OMA.E772

private def mass (A X : Finset ℕ) (p : ℝ) : ℝ := p ^ X.card * (1 - p) ^ (A \ X).card

private lemma moment (A B : Finset ℕ) (h : B ⊆ A) (p : ℝ) :
    (∑ X ∈ A.powerset, if B ⊆ X then mass A X p else 0) = p ^ B.card := by
  classical
  let g (i : ℕ) := if i ∈ B then (0 : ℝ) else 1 - p
  have ha : (∏ i ∈ A, (p + g i)) = p ^ B.card := by
    have hf : A.filter (· ∈ B) = B := Finset.ext fun i => by simp; exact fun hi => h hi
    calc _ = ∏ i ∈ A, (if i ∈ B then p else 1) := prod_congr rfl fun i _ => by by_cases hi : i ∈ B <;> simp [g, hi]
      _ = _ := by rw [prod_ite]; simp [hf]
  rw [← ha, prod_add]
  refine sum_congr rfl fun X _ => ?_
  by_cases hBX : B ⊆ X
  · have hprod : (∏ i ∈ A \ X, g i) = (1 - p) ^ (A \ X).card :=
      (prod_congr rfl fun i hi => if_neg fun hh => (Finset.mem_sdiff.1 hi).2 (hBX hh)).trans (by simp)
    simp [hBX, mass, hprod]
  · obtain ⟨v, hv, hvX⟩ := not_subset.1 hBX
    have hprod : (∏ i ∈ A \ X, g i) = 0 := prod_eq_zero (Finset.mem_sdiff.2 ⟨h hv, hvX⟩) (if_pos hv)
    simp [hBX, hprod]

private lemma expected_count {α : Type*} (s : Finset α) (e : α → Finset ℕ) (A : Finset ℕ) (p : ℝ)
    (he : ∀ z ∈ s, e z ⊆ A) :
    (∑ X ∈ A.powerset, mass A X p * ((s.filter fun z => e z ⊆ X).card : ℝ)) = ∑ z ∈ s, p ^ (e z).card := by
  classical
  calc _ = ∑ X ∈ A.powerset, ∑ z ∈ s, if e z ⊆ X then mass A X p else 0 :=
        sum_congr rfl fun X _ => by rw [← sum_filter]; simp [mul_comm]
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun z hz => moment A _ (he z hz) p

private lemma select {α β : Type*} (A : Finset ℕ) (s : Finset α) (t : Finset β)
    (e : α → Finset ℕ) (g : β → Finset ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : ∀ i ∈ s, e i ⊆ A ∧ (e i).card = 3) (hg : ∀ i ∈ t, g i ⊆ A ∧ (g i).card = 4) :
    ∃ X ⊆ A, (A.card : ℝ) * p - s.card * p ^ 3 - t.card * p ^ 4 ≤
      (X.card : ℝ) - (s.filter fun i => e i ⊆ X).card - (t.filter fun i => g i ⊆ X).card := by
  classical
  have hnorm : (∑ X ∈ A.powerset, mass A X p) = 1 := by simpa using moment A ∅ (empty_subset _) p
  have hcard : (∑ X ∈ A.powerset, mass A X p * (X.card : ℝ)) = A.card * p := by
    have hh := expected_count A (fun z => {z}) A p (by simp)
    calc _ = ∑ X ∈ A.powerset, mass A X p * ((A.filter fun z => ({z} : Finset ℕ) ⊆ X).card : ℝ) :=
          sum_congr rfl fun X hX => by
            rw [show A.filter (fun z => ({z} : Finset ℕ) ⊆ X) = X from
              Finset.ext fun i => by simp; exact fun hi => mem_powerset.1 hX hi]
      _ = _ := by simpa using hh
  have h3 := expected_count s e A p fun i hi => (he i hi).1
  have h4 := expected_count t g A p fun i hi => (hg i hi).1
  rw [sum_congr rfl fun i hi => congrArg (p ^ ·) (he i hi).2] at h3
  rw [sum_congr rfl fun i hi => congrArg (p ^ ·) (hg i hi).2] at h4
  simp only [sum_const, nsmul_eq_mul] at h3 h4
  by_contra! h
  let v := (A.card : ℝ) * p - s.card * p ^ 3 - t.card * p ^ 4
  let sc (X : Finset ℕ) := (X.card : ℝ) - (s.filter fun i => e i ⊆ X).card - (t.filter fun i => g i ⊆ X).card
  have hw X : 0 ≤ mass A X p := mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)
  obtain ⟨X, hX, hpos⟩ : ∃ X ∈ A.powerset, 0 < mass A X p := by
    by_contra! hz; linarith [sum_nonpos hz]
  have hlt := sum_lt_sum (fun Y hY => mul_le_mul_of_nonneg_left (h Y (mem_powerset.1 hY)).le (hw Y))
    ⟨X, hX, mul_lt_mul_of_pos_left (h X (mem_powerset.1 hX)) hpos⟩
  rw [← sum_mul, hnorm, one_mul] at hlt
  simp only [sc, mul_sub, sum_sub_distrib, hcard, h3, h4] at hlt
  exact lt_irrefl v hlt

private abbrev Pair := ℕ × ℕ
private abbrev Triple := Σ _ : ℕ, Pair
private abbrev Quad := Σ _ : Pair, Pair
private def reps (A : Finset ℕ) (m : ℕ) := (antidiagonal m).filter fun z : Pair => z.1 ∈ A ∧ z.2 ∈ A
private def triP (z : Triple) : Finset ℕ := {z.1, z.2.1, z.2.2}
private def quadP (z : Quad) : Finset ℕ := {z.1.1, z.1.2, z.2.1, z.2.2}
private def triples (A : Finset ℕ) : Finset Triple :=
  (A.sigma fun x => reps A (x + x)).filter fun z => (triP z).card = 3
private def quads (A : Finset ℕ) : Finset Quad :=
  ((A.product A).sigma fun z => reps A (z.1 + z.2)).filter fun z => (quadP z).card = 4

private lemma clean {A X : Finset ℕ} (hX : X ⊆ A) :
    ∃ S ⊆ X, IsSidon (S : Set ℕ) ∧ (X.card : ℝ) -
      ((triples A).filter fun z => triP z ⊆ X).card -
      ((quads A).filter fun z => quadP z ⊆ X).card ≤ S.card := by
  classical
  let T := (triples A).filter fun z => triP z ⊆ X
  let Q := (quads A).filter fun z => quadP z ⊆ X
  let bad := T.image Sigma.fst ∪ Q.image fun z => z.1.1
  let S := X \ bad
  have hT (x a b : ℕ) (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) (h : x + x = a + b) (hn : a ≠ b) : False := by
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx; obtain ⟨ha1, _⟩ := mem_sdiff.1 ha; obtain ⟨hb1, _⟩ := mem_sdiff.1 hb
    let z : Triple := ⟨x, a, b⟩
    have hz : z ∈ T := mem_filter.2 ⟨mem_filter.2 ⟨mem_sigma.2 ⟨hX hx1, by simp [z, reps, h.symm, hX ha1, hX hb1]⟩,
      by simp [z, triP, show x ≠ a by omega, show x ≠ b by omega, hn]⟩,
      insert_subset hx1 (insert_subset ha1 (singleton_subset_iff.2 hb1))⟩
    exact hx2 (mem_union_left _ (mem_image.2 ⟨z, hz, rfl⟩))
  have hbc : bad.card ≤ T.card + Q.card := (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hsize : X.card ≤ S.card + bad.card :=
    (card_le_card fun x hx => by by_cases hb : x ∈ bad; exact mem_union_right _ hb; exact mem_union_left _ (mem_sdiff.2 ⟨hx, hb⟩)).trans (card_union_le _ _)
  refine ⟨S, sdiff_subset, fun a ha b hb c hc d hd he => by_contra fun hnot => ?_,
    by exact_mod_cast (show (X.card : ℤ) - T.card - Q.card ≤ S.card by omega)⟩
  have hab : a ≠ b := fun hh => hnot (.inl ⟨hh, by omega⟩)
  have had : a ≠ d := fun hh => hnot (.inr ⟨hh, by omega⟩)
  by_cases hac : a = c
  · subst c; exact hT a b d ha hb hd he (by omega)
  by_cases hbd : b = d
  · subst d; exact hT b a c hb ha hc he.symm hac
  obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha; obtain ⟨hb1, _⟩ := mem_sdiff.1 hb
  obtain ⟨hc1, _⟩ := mem_sdiff.1 hc; obtain ⟨hd1, _⟩ := mem_sdiff.1 hd
  let z : Quad := ⟨(a, c), b, d⟩
  have hz : z ∈ Q := mem_filter.2 ⟨mem_filter.2 ⟨mem_sigma.2 ⟨mem_product.2 ⟨hX ha1, hX hc1⟩,
    by simp [z, reps, he.symm, hX hb1, hX hd1]⟩,
    by simp [z, quadP, hac, hab, had, show c ≠ b by omega, show c ≠ d by omega, hbd]⟩,
    insert_subset ha1 (insert_subset hc1 (insert_subset hb1 (singleton_subset_iff.2 hd1)))⟩
  exact ha2 (mem_union_right _ (mem_image.2 ⟨z, hz, rfl⟩))

private lemma alon_bound (A : Finset ℕ) (k : ℕ) (hn : 1 ≤ A.card) (hk : 1 ≤ k)
    (hrep : ∀ m, sumRep A m ≤ k) :
    ∃ S ⊆ A, IsSidon (S : Set ℕ) ∧ (A.card : ℝ) ^ (2 / 3 : ℝ) / (8 * k) ≤ S.card := by
  let n := A.card
  let r : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr : 1 ≤ r := Real.one_le_rpow hn' (by norm_num)
  have h3 : r ^ 3 = n := by rw [← Real.rpow_natCast, show r = _ from rfl, ← Real.rpow_mul (by positivity)]; norm_num
  have h2 : r ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_natCast, show r = _ from rfl, ← Real.rpow_mul (by positivity)]; norm_num
  let p : ℝ := 1 / (4 * k * r)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 4 * k * r)).2 (by nlinarith [one_le_mul_of_one_le_of_one_le hk' hr])
  have hparam : (n : ℝ) ^ (2 / 3 : ℝ) / (8 * k) ≤ n * p - (n * k) * p ^ 3 - (n ^ 2 * k) * p ^ 4 := by
    have hA : (n : ℝ) * p = r ^ 2 / (4 * k) := by rw [← h3]; dsimp [p]; field_simp
    have hB : ((n : ℝ) * k) * p ^ 3 ≤ r ^ 2 / (16 * k) := by
      have eqB : ((n : ℝ) * k) * p ^ 3 = 1 / (64 * (k : ℝ) ^ 2) := by rw [← h3]; dsimp [p]; field_simp; ring
      rw [eqB, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr (n := 2)) hk']
    have hC : ((n : ℝ) ^ 2 * k) * p ^ 4 ≤ r ^ 2 / (16 * k) := by
      have eqC : ((n : ℝ) ^ 2 * k) * p ^ 4 = r ^ 2 / (256 * (k : ℝ) ^ 3) := by rw [← h3]; dsimp [p]; field_simp; ring
      rw [eqC]; refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [one_le_pow₀ hk' (n := 2)]
    rw [hA, ← h2]; linarith [show r ^ 2 / (8 * k) = r ^ 2 / (4 * k) - r ^ 2 / (16 * k) - r ^ 2 / (16 * k) by ring]
  have htv : ∀ z ∈ triples A, triP z ⊆ A ∧ (triP z).card = 3 := fun ⟨a, b, c⟩ hz => by
    obtain ⟨hz, hc⟩ := mem_filter.1 hz; obtain ⟨ha, hr⟩ := mem_sigma.1 hz
    simp only [reps, mem_filter] at hr
    exact ⟨insert_subset ha (insert_subset hr.2.1 (singleton_subset_iff.2 hr.2.2)), hc⟩
  have hqv : ∀ z ∈ quads A, quadP z ⊆ A ∧ (quadP z).card = 4 := fun ⟨⟨a, b⟩, c, d⟩ hz => by
    obtain ⟨hz, hc⟩ := mem_filter.1 hz; obtain ⟨hab, hr⟩ := mem_sigma.1 hz
    obtain ⟨ha, hb⟩ := mem_product.1 hab; simp only [reps, mem_filter] at hr
    exact ⟨insert_subset ha (insert_subset hb (insert_subset hr.2.1 (singleton_subset_iff.2 hr.2.2))), hc⟩
  obtain ⟨X, hXA, hscore⟩ := select A (triples A) (quads A) triP quadP p hp hp' htv hqv
  obtain ⟨S, hSX, hsid, hclean⟩ := clean hXA
  have htc : ((triples A).card : ℝ) ≤ n * k := by
    exact_mod_cast ((card_filter_le _ _).trans <| by
      rw [card_sigma]; exact (sum_le_sum fun a _ => by simpa [reps] using hrep (a + a)).trans (by simp [n]))
  have hqc : ((quads A).card : ℝ) ≤ (n : ℝ) ^ 2 * k := by
    exact_mod_cast ((card_filter_le _ _).trans <| by
      rw [card_sigma]; exact (sum_le_sum fun z _ => by simpa [reps] using hrep (z.1 + z.2)).trans (by simp [n, sq]))
  exact ⟨S, hSX.trans hXA, hsid, hparam.trans <|
    (sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_right htc (pow_nonneg hp 3)) _)
      (mul_le_mul_of_nonneg_right hqc (pow_nonneg hp 4))).trans (hscore.trans hclean)⟩

end OMA.E772

open OMA.E772 in
theorem OMA.solution : type_of% @Erdos772.erdos_772.variants.alon_erdos := fun k hk => by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨1 / (8 * k), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  let b := (n : ℝ) ^ (2 / 3 : ℝ) / (8 * k)
  have hb : b ≤ n := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * k)).2 <|
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)).trans (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ (8 : ℝ) * k))
  have hh : ⌈b⌉₊ ≤ H k n := le_csSup ⟨n, fun _ hr => hr.1⟩ ⟨Nat.ceil_le.2 hb, fun A hA hrep =>
    let ⟨S, hS, hsid, hsz⟩ := alon_bound A k (by omega) hk hrep
    ⟨S, hS, hsid, by rw [hA] at hsz; exact Nat.ceil_le.2 hsz⟩⟩
  calc _ = b := by dsimp [b]; ring
    _ ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    _ ≤ _ := by exact_mod_cast hh
