import OMAReductions.R_arxiv_2606_30287_R1

-- Credit: @longvvy

/-!
We use moments on a uniform slice and a mixing estimate for disjoint slices.
A putative counterexample must have a large positive coordinate. Almost all
sets through it are then good. A bad set through it leaves a complement with
positive total, so a positive fraction of its disjoint neighbours are good.
Mixing rules out even a small deficit in the star.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace SliceSums

variable {α : Type} [DecidableEq α] {U : Finset α} {r k : ℕ}

def wt (z : α → ℝ) (S : Finset α) := ∑ i ∈ S, z i
def hit (z : α → ℝ) (S : Finset α) : ℝ := if 0 ≤ wt z S then 1 else 0
def rate (U : Finset α) (k : ℕ) : ℝ := (k : ℝ) / U.card

lemma fiber {β γ : Type} (A : Finset β) (B : β → Finset γ)
    (m : ℕ) (h : ∀ a ∈ A, (B a).card = m) (f : β → γ → ℝ) :
    (𝔼 a ∈ A, 𝔼 b ∈ B a, f a b) =
    𝔼 p ∈ A.sigma B, f p.1 p.2 := by
  simp only [expect_eq_sum_div_card, card_sigma, sum_sigma]
  rw [sum_congr rfl h, sum_const, smul_eq_mul, Nat.cast_mul]
  rw [sum_congr rfl (g := fun a => (∑ b ∈ B a, f a b) / (m : ℝ))
    (fun a ha => by rw [h a ha]), ← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma draw (U : Finset α) (r : ℕ) (f : Finset α → α → ℝ) :
    (𝔼 S ∈ U.powersetCard (r+1), 𝔼 i ∈ S, f S i) =
    𝔼 T ∈ U.powersetCard r, 𝔼 i ∈ U \ T, f (insert i T) i := by
  rw [fiber _ _ (r+1) (fun S h => (mem_powersetCard.mp h).2),
    fiber _ _ (U.card-r) (fun T h => by
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      rw [card_sdiff_of_subset hs, hc])]
  apply expect_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
  · rintro ⟨S,i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at *
    obtain ⟨⟨hs,hc⟩,hi⟩ := h
    exact ⟨⟨(erase_subset _ _).trans hs, by rw [card_erase_of_mem hi,hc]; simp⟩,
      hs hi, notMem_erase _ _⟩
  · rintro ⟨T,i⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at *
    obtain ⟨⟨hs,hc⟩,hu,hi⟩ := h
    exact ⟨⟨insert_subset hu hs, by rw [card_insert_of_notMem hi,hc]⟩, mem_insert_self _ _⟩
  · rintro ⟨S,i⟩ h
    simp [insert_erase (show i ∈ S from (mem_sigma.mp h).2)]
  · rintro ⟨T,i⟩ h
    simp [show i ∉ T from (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨S,i⟩ h
    simp [insert_erase (show i ∈ S from (mem_sigma.mp h).2)]

lemma mean (hk : k ≤ U.card) (z : α → ℝ) :
    (𝔼 S ∈ U.powersetCard k, wt z S) = rate U k * wt z U := by
  cases k with
  | zero => simp [wt, rate]
  | succ r =>
    have hn : 0 < U.card := by omega
    have hp : 0 < (U.card.choose (r+1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hbin := Nat.add_one_mul_choose_eq (U.card-1) r
    rw [Nat.sub_add_cancel hn] at hbin
    have hb : (U.card : ℝ) * (U.card-1).choose r =
        (U.card.choose (r+1) : ℝ) * (↑(r+1 : ℕ) : ℝ) := by exact_mod_cast hbin
    rw [expect_eq_sum_div_card, card_powersetCard]
    have he : ∀ S ∈ U.powersetCard (r+1), wt z S = ∑ i ∈ U, if i ∈ S then z i else 0 := by
      intro S h
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp h).1]
      rfl
    rw [sum_congr rfl he, sum_comm]
    have hi : ∀ i ∈ U, (∑ S ∈ U.powersetCard (r+1), if i ∈ S then z i else 0) =
        ((U.card-1).choose r : ℝ) * z i := by
      intro i hi
      have h := card_filter_powersetCard_subset {i} U (r+1) (by simpa) (by simp)
      simp only [singleton_subset_iff, card_singleton, Nat.add_sub_cancel] at h
      rw [← sum_filter, sum_const, h, nsmul_eq_mul]
    rw [sum_congr rfl hi, ← mul_sum]
    unfold rate wt
    have hu : (0 : ℝ) < U.card := by positivity
    field_simp
    linear_combination (∑ i ∈ U, z i) * hb

lemma moment (hr : r < U.card) (z : α → ℝ) (g : ℝ → ℝ) :
    (𝔼 S ∈ U.powersetCard (r+1), wt z S * g (wt z S)) =
    ((r : ℝ)+1) / (U.card-r : ℝ) *
      𝔼 T ∈ U.powersetCard r, ∑ i ∈ U \ T, z i * g (wt z T + z i) := by
  have hd := draw U r (fun S i => z i * g (wt z S))
  calc
    _ = ((r : ℝ)+1) * 𝔼 S ∈ U.powersetCard (r+1), 𝔼 i ∈ S, z i * g (wt z S) := by
      rw [mul_expect]
      apply expect_congr rfl
      intro S h
      rw [← Nat.cast_add_one, ← (mem_powersetCard.mp h).2, card_mul_expect, ← sum_mul]
      rfl
    _ = _ := by
      rw [hd, mul_expect, mul_expect]
      apply expect_congr rfl
      intro T h
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp h
      rw [expect_eq_sum_div_card, card_sdiff_of_subset hs, hc, Nat.cast_sub hr.le,
        div_mul_eq_mul_div, mul_div_assoc]
      congr 2
      apply sum_congr rfl
      intro i hi
      rw [show wt z (insert i T) = wt z T + z i by
        unfold wt; rw [sum_insert (mem_sdiff.mp hi).2, add_comm]]

def prob (U : Finset α) (k : ℕ) (z : α → ℝ) :=
  𝔼 S ∈ U.powersetCard k, hit z S

omit [DecidableEq α] in
lemma rates (hr : r < U.card) (hs : 2*r ≤ U.card) :
    rate U r ≤ rate U (r+1) ∧
    rate U (r+1) ≤ ((r:ℝ)+1) / (U.card-r : ℝ) ∧
    ((r:ℝ)+1) / (U.card-r : ℝ) ≤ 2 * rate U (r+1) := by
  have hu : (0:ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hr
  have h : (r:ℝ) < U.card := by exact_mod_cast hr
  have h' : 2*(r:ℝ) ≤ U.card := by exact_mod_cast hs
  unfold rate
  rw [Nat.cast_add_one]
  have hd := sub_pos.mpr h
  refine ⟨by gcongr; linarith, by gcongr; simp, ?_⟩
  field_simp
  nlinarith

omit [DecidableEq α] in
lemma rate_nn (U : Finset α) (k : ℕ) : 0 ≤ rate U k := by unfold rate; positivity

lemma second (hr : r < U.card) (z : α → ℝ) :
    (𝔼 S ∈ U.powersetCard (r+1), (wt z S)^2) =
    ((r:ℝ)+1) / (U.card-r : ℝ) *
    (rate U r * wt z U * wt z U - (𝔼 T ∈ U.powersetCard r, (wt z T)^2) +
      (wt (fun i => z i ^ 2) U - rate U r * wt (fun i => z i ^ 2) U)) := by
  simp only [sq]
  rw [moment hr z (fun x => x), ← mean hr.le z, ← mean hr.le (fun i => z i * z i),
    ← expect_const (powersetCard_nonempty.mpr hr.le) (wt (fun i => z i * z i) U),
    expect_mul, ← expect_sub_distrib, ← expect_sub_distrib, ← expect_add_distrib]
  congr 1
  apply expect_congr rfl
  intro T h
  have hs := (mem_powersetCard.mp h).1
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_sdiff_eq_sub hs, wt]
  ring

lemma second_le (hs : 2*k ≤ U.card) {z : α → ℝ}
    (hz : wt (fun i => z i ^ 2) U ≤ 1) (ht : (wt z U)^2 ≤ 1) :
    (𝔼 S ∈ U.powersetCard k, (wt z S)^2) ≤ 4 * rate U k := by
  cases k with
  | zero => simp [wt, rate]
  | succ r =>
    have hr : r < U.card := by omega
    obtain ⟨_,ha,hb⟩ := rates hr (by omega)
    rw [second hr]
    have h1 : rate U r ≤ 1 := by
      unfold rate
      exact div_le_one_of_le₀ (by exact_mod_cast hr.le) (by positivity)
    have hn := rate_nn U r
    have ht' := mul_le_mul_of_nonneg_left ht hn
    have hx : 0 ≤ wt (fun i => z i ^ 2) U := sum_nonneg fun _ _ => sq_nonneg _
    have he : 0 ≤ 𝔼 S ∈ U.powersetCard r, (wt z S)^2 := expect_nonneg fun _ _ => sq_nonneg _
    apply le_trans (b := (((r:ℝ)+1) / (U.card-r : ℝ)) * 2)
    · apply mul_le_mul_of_nonneg_left _ ((rate_nn _ _).trans ha)
      nlinarith only [ht', he, h1, hz, mul_nonneg hn hx]
    · linarith

lemma fourth_step (x y : ℝ) (hy : y^2 ≤ 1) :
    y * (x + y)^3 ≤ y * x^3 + y^2 * (5*x^2 + 3) := by
  have h : 0 ≤ 2*x^2 + 3 - 3*x*y - y^2 := by nlinarith [sq_nonneg (x-y)]
  linarith only [mul_nonneg (sq_nonneg y) h]

lemma pos_step (x y M : ℝ) (hy : y ≤ M) (hM : 0 ≤ M) :
    y * max (x+y) 0 ^ 2 ≤ y * max x 0 ^ 2 + y^2 * (2*max x 0 + M) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    by_cases h : 0 ≤ x+y
    · rw [max_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left hy (sq_nonneg y)]
    · rw [max_eq_right (le_of_not_ge h)]
      have hn : 0 ≤ y*(x + 2*y) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      nlinarith only [mul_nonneg hx hn, mul_nonneg (sq_nonneg y) hM]
  · rw [max_eq_right (le_of_not_ge hx)]
    by_cases h : 0 ≤ x+y
    · rw [max_eq_left h]
      have hy' : 0 ≤ y := by linarith
      have hl : (x+y)^2 ≤ y^2 := by gcongr; linarith
      nlinarith only [mul_le_mul_of_nonneg_left hl hy', mul_le_mul_of_nonneg_left hy (sq_nonneg y)]
    · rw [max_eq_right (le_of_not_ge h)]
      nlinarith [mul_nonneg (sq_nonneg y) hM]

lemma control (hr : r < U.card) {z : α → ℝ} (h0 : wt z U = 0)
    (hz : wt (fun i => z i ^ 2) U = 1)
    (g b : ℝ → ℝ) (hg : ∀ x, 0 ≤ x * g x) (hb : ∀ x, 0 ≤ b x)
    (h : ∀ x i, i ∈ U → z i * g (x + z i) ≤ z i * g x + z i ^ 2 * b x) :
    (𝔼 S ∈ U.powersetCard (r+1), wt z S * g (wt z S)) ≤
      ((r:ℝ)+1) / (U.card-r : ℝ) * 𝔼 T ∈ U.powersetCard r, b (wt z T) := by
  rw [moment hr]
  have hd : (r:ℝ) < U.card := by exact_mod_cast hr
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (by linarith))
  apply expect_le_expect
  intro T ht
  apply le_trans (sum_le_sum (fun i hi => h (wt z T) i (mem_sdiff.mp hi).1))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sdiff_eq_sub (mem_powersetCard.mp ht).1]
  have he : (∑ i ∈ U \ T, z i ^ 2) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans hz.le
  change (wt z U - wt z T) * g _ + _ ≤ _
  rw [h0]
  nlinarith only [hg (wt z T), mul_le_mul_of_nonneg_right he (hb (wt z T))]

omit [DecidableEq α] in
lemma coord {z : α → ℝ} (hz : wt (fun i => z i ^ 2) U = 1) {i : α} (hi : i ∈ U) :
    z i ^ 2 ≤ 1 :=
  (single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) hi).trans hz.le

lemma mass (hr : r < U.card) (hs : 2*r ≤ U.card)
    (hp : rate U (r+1) ≤ 1/1000) {z : α → ℝ}
    (h0 : wt z U = 0) (hz : wt (fun i => z i ^ 2) U = 1) :
    rate U (r+1) / 100 ≤ 𝔼 S ∈ U.powersetCard (r+1), max (wt z S) 0 := by
  obtain ⟨ha,hb,hc⟩ := rates hr hs
  have hn := (rate_nn _ _).trans hb
  have ht := second_le hs hz.le (by rw [h0]; norm_num)
  have he := second hr z
  rw [h0,hz] at he
  have h2 : rate U (r+1) * (9/10) ≤ 𝔼 S ∈ U.powersetCard (r+1), (wt z S)^2 := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 9/10)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hn)
  have hf := control hr h0 hz (fun x => x^3) (fun x => 5*x^2+3)
    (fun x => by nlinarith [sq_nonneg (x^2)]) (fun x => by positivity)
    (fun x i hi => fourth_step x _ (coord hz hi))
  rw [expect_add_distrib, ← mul_expect, expect_const (powersetCard_nonempty.mpr hr.le)] at hf
  have h4 : (𝔼 S ∈ U.powersetCard (r+1), (wt z S)^4) ≤ 8 * rate U (r+1) := by
    simp only [show ∀ x : ℝ, x * x^3 = x^4 from fun x => by ring] at hf
    exact hf.trans ((mul_le_mul_of_nonneg_left (by linarith : 5 *
      (𝔼 S ∈ U.powersetCard r, (wt z S)^2) + 3 ≤ 4) hn).trans (by linarith))
  have hpoly (x : ℝ) : x^2 ≤ 20 * max x 0 - 10*x + x^4 / 100 := by
    have h : x^2 ≤ 10 * |x| + x^4/100 := by
      by_cases hx : |x| ≤ 10
      · nlinarith [sq_abs x, pow_nonneg (sq_nonneg x) 2, abs_nonneg x]
      · have h' : 100 ≤ x^2 := by nlinarith [sq_abs x]
        nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg x), abs_nonneg x]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at h; rw [max_eq_left hx]; linarith
    · rw [abs_of_nonpos hx] at h; rw [max_eq_right hx]; linarith
  have ha' := h2.trans (expect_le_expect (fun S _ => hpoly (wt z S)))
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, ← mul_expect,
      ← expect_div, mean hr z, h0] at ha'
  linarith [rate_nn U (r+1)]

lemma weak_normal (hr : r < U.card) (hs : 2*r ≤ U.card)
    (hp : rate U (r+1) ≤ 1/1000) {z : α → ℝ}
    (h0 : wt z U = 0) (hz : wt (fun i => z i ^ 2) U = 1) :
    rate U (r+1) / 40000 ≤ prob U (r+1) z := by
  have hm := mass hr hs hp h0 hz
  have ht := second_le (k := r+1) (U := U) (by
    have hu : (0:ℝ) < U.card := by exact_mod_cast Nat.zero_lt_of_lt hr
    have h := (div_le_iff₀ hu).mp hp
    have : 2*((r:ℝ)+1) ≤ U.card := by push_cast at h; linarith
    exact_mod_cast this) hz.le (by rw [h0]; norm_num)
  have h : ∀ S : Finset α, max (wt z S) 0 ≤ (wt z S)^2 / 800 + 200 * hit z S := by
    intro S
    unfold hit
    split
    · next hx => rw [max_eq_left hx]; nlinarith [sq_nonneg (wt z S - 400)]
    · next hx => rw [max_eq_right (le_of_not_ge hx)]; nlinarith
  have he := hm.trans (expect_le_expect (fun S _ => h S))
  rw [expect_add_distrib, ← expect_div, ← mul_expect] at he
  unfold prob
  linarith

lemma big_coord (hr : r < U.card) (hs : 2*r ≤ U.card)
    (hp : rate U (r+1) ≤ 1/10^40) {z : α → ℝ}
    (h0 : wt z U = 0) (hz : wt (fun i => z i ^ 2) U = 1)
    (hbad : prob U (r+1) z < rate U (r+1)) :
    ∃ i ∈ U, 1/10^8 ≤ z i := by
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := rates hr hs
  have ht := second_le hs hz.le (by rw [h0]; norm_num)
  have hm := mass hr hs (by linarith) h0 hz
  have hp' : 0 < rate U (r+1) := lt_of_le_of_lt
    (expect_nonneg (fun S _ => by unfold hit; split <;> norm_num) : 0 ≤ prob U (r+1) z) hbad
  have he := control hr h0 hz (fun x => max x 0 ^ 2) (fun x => 2*max x 0 + 1/10^8)
    (fun x => by
      rcases le_total 0 x with h|h
      · exact mul_nonneg h (sq_nonneg _)
      · rw [max_eq_right h]; simp)
    (fun x => by positivity) (fun x i hi => pos_step x _ _ (h i hi).le (by norm_num))
  have hsmall (x : ℝ) : max x 0 ≤ 10^10*x^2 + 1/10^10 := by
    rcases le_total 0 x with hx|hx
    · rw [max_eq_left hx]; nlinarith [sq_nonneg (10^10*x - 1)]
    · rw [max_eq_right hx]; positivity
  have ht' := expect_le_expect (s := U.powersetCard r) (fun S _ => hsmall (wt z S))
  have hne := powersetCard_nonempty.mpr hr.le
  rw [expect_add_distrib, ← mul_expect, expect_const hne] at ht' he
  have h3 : (𝔼 S ∈ U.powersetCard (r+1), wt z S * max (wt z S) 0 ^ 2) ≤
      rate U (r+1) / 10^7 := by
    have hle : 2*(𝔼 S ∈ U.powersetCard r, max (wt z S) 0) + 1/10^8 ≤ (1:ℝ)/20000000 := by
      linarith
    exact he.trans ((mul_le_mul_of_nonneg_left hle (hp'.le.trans hb)).trans (by linarith))
  have low (S : Finset α) :
      max (wt z S) 0 ≤ hit z S / 200 + 40000 * (wt z S * max (wt z S) 0 ^ 2) := by
    unfold hit
    split
    · next hx =>
      rw [max_eq_left hx]
      by_cases hh : wt z S ≤ 1/200
      · nlinarith only [hh, mul_nonneg hx (sq_nonneg (wt z S))]
      · nlinarith only [mul_le_mul_of_nonneg_left
          (show (1:ℝ)/40000 ≤ (wt z S)^2 by nlinarith) hx]
    · next hx => rw [max_eq_right (le_of_not_ge hx)]; simp
  have hl := hm.trans (expect_le_expect (fun S _ => low S))
  rw [expect_add_distrib, ← expect_div, ← mul_expect] at hl
  unfold prob at hbad
  linarith

omit [DecidableEq α] in
lemma normalize (hu : 0 < U.card) {z : α → ℝ} (hz : 0 ≤ wt z U) :
    (∀ i ∈ U, 0 ≤ z i) ∨ ∃ y : α → ℝ, wt y U = 0 ∧ wt (fun i => y i ^ 2) U = 1 ∧
      ∀ S ∈ U.powerset, hit y S ≤ hit z S := by
  let m := wt z U / U.card
  have hm : 0 ≤ m := div_nonneg hz (by positivity)
  let d (i : α) := z i - m
  have hd : wt d U = 0 := by
    have h : (U.card : ℝ) ≠ 0 := by positivity
    simp only [wt, d, sum_sub_distrib, sum_const, nsmul_eq_mul, m]
    field_simp
    ring
  let v := wt (fun i => d i ^ 2) U
  by_cases hv : 0 < v
  · right
    refine ⟨fun i => d i / Real.sqrt v, ?_, ?_, ?_⟩
    · unfold wt at *
      rw [← sum_div, hd, zero_div]
    · simp only [div_pow, Real.sq_sqrt hv.le, wt, ← sum_div]
      exact div_self hv.ne'
    · intro S _
      unfold hit
      split
      · next hx =>
        rw [if_pos]
        unfold wt at hx
        rw [← sum_div] at hx
        have h := (le_div_iff₀ (Real.sqrt_pos.mpr hv)).mp hx
        rw [zero_mul] at h
        exact h.trans (sum_le_sum (fun i _ => sub_le_self (z i) hm))
      · split <;> norm_num
  · left
    intro i hi
    have h : d i ^ 2 ≤ v := single_le_sum (f := fun j => d j ^ 2) (fun _ _ => sq_nonneg _) hi
    unfold d at h
    nlinarith

lemma weak (hr : r < U.card) (hs : 2*r ≤ U.card) (hp : rate U (r+1) ≤ 1/1000)
    {z : α → ℝ} (hz : 0 ≤ wt z U) : rate U (r+1) / 40000 ≤ prob U (r+1) z := by
  rcases normalize (Nat.zero_lt_of_lt hr) hz with h | ⟨y,h0,h1,he⟩
  · apply le_expect (powersetCard_nonempty.mpr hr)
    intro S hS
    have hs' : 0 ≤ wt z S := sum_nonneg fun i hi => h i ((mem_powersetCard.mp hS).1 hi)
    rw [hit, if_pos hs']
    linarith
  · exact (weak_normal hr hs hp h0 h1).trans (expect_le_expect
      (fun S hS => he S (mem_powerset.mpr (mem_powersetCard.mp hS).1)))

/-! The disjoint averaging operator contracts Lipschitz constants by coupling.
Iteration and adjointness give the same bound on the centered second moment. -/

omit [DecidableEq α] in
lemma match_sets (A B : Finset α) (h : A.card = B.card) :
    ∃ e : Equiv.Perm α, A.map e.toEmbedding = B ∧ ∀ i ∈ A, i ∈ B → e i = i := by
  classical
  let d := equivOfCardEq (card_sdiff_comm h)
  let g : A → α := fun i => if hi : i.val ∈ B then i.val
    else (d ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩).val
  have hmem (i : A) (hi : i.val ∉ B) : g i ∈ B \ A := by
    simp only [g, dif_neg hi]
    exact Subtype.property _
  have hg : Function.Injective g := by
    intro i j hij
    by_cases hi : i.val ∈ B
    · by_cases hj : j.val ∈ B
      · exact Subtype.ext (by simpa [g, hi, hj] using hij)
      · have he := (mem_sdiff.mp (hmem j hj)).2
        rw [← hij] at he
        exact (he (by simp [g, hi])).elim
    · by_cases hj : j.val ∈ B
      · have he := (mem_sdiff.mp (hmem i hi)).2
        rw [hij] at he
        exact (he (by simp [g, hj])).elim
      · simp only [g, dif_neg hi, dif_neg hj] at hij
        exact Subtype.ext (congrArg (fun x : ↥(A \ B) => x.val) (d.injective (Subtype.ext hij)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun i : A => i.val) g Subtype.val_injective hg
  refine ⟨e, eq_of_subset_of_card_le ?_ (by simp [h]), ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    change e i ∈ B
    rw [show e i = g ⟨i,hi⟩ from he ⟨i,hi⟩]
    by_cases hb : i ∈ B
    · simp [g,hb]
    · exact (mem_sdiff.mp (hmem ⟨i,hi⟩ hb)).1
  · intro i hi hb
    simpa [g,hb] using he ⟨i,hi⟩

def Lip (U : Finset α) (k : ℕ) (f : Finset α → ℝ) (L : ℝ) :=
  ∀ S ∈ U.powersetCard k, ∀ T ∈ U.powersetCard k, |f S - f T| ≤ L * (S \ T).card

def D (U : Finset α) (k : ℕ) (f : Finset α → ℝ) (T : Finset α) :=
  𝔼 S ∈ (U \ T).powersetCard k, f S

lemma couple {A B : Finset α} (ha : A ⊆ U) (hb : B ⊆ U) (hc : A.card = B.card)
    (hk : k ≤ A.card) {f : Finset α → ℝ} {L : ℝ} (hl : 0 ≤ L) (hf : Lip U k f L) :
    |(𝔼 S ∈ A.powersetCard k, f S) - (𝔼 S ∈ B.powersetCard k, f S)| ≤
      L * rate A k * (A \ B).card := by
  obtain ⟨e, he, hfix⟩ := match_sets A B hc
  have hm (S : Finset α) : S ∈ A.powersetCard k ↔ S.map e.toEmbedding ∈ B.powersetCard k := by
    rw [← he, mem_powersetCard, mem_powersetCard, map_subset_map, card_map]
  have he' : (𝔼 S ∈ A.powersetCard k, f (S.map e.toEmbedding)) =
      𝔼 S ∈ B.powersetCard k, f S := expect_equiv e.finsetCongr hm (fun _ _ => rfl)
  rw [← he', ← expect_sub_distrib]
  let w : α → ℝ := fun i => if i ∈ B then 0 else 1
  have hw (S : Finset α) : wt w S = (S \ B).card := by
    have h : S \ B = S.filter (fun i => i ∉ B) := by ext; simp
    rw [h, wt, ← sum_boole]
    simp [w]
  apply le_trans (abs_expect_le _ _)
  rw [mul_assoc, ← hw, ← mean hk w, mul_expect]
  apply expect_le_expect
  intro S hs
  obtain ⟨hh, hh'⟩ := mem_powersetCard.mp hs
  obtain ⟨hhb,hc'⟩ := mem_powersetCard.mp ((hm S).mp hs)
  apply le_trans (hf S (mem_powersetCard.mpr ⟨hh.trans ha,hh'⟩) _
    (mem_powersetCard.mpr ⟨hhb.trans hb,hc'⟩))
  rw [hw]
  apply mul_le_mul_of_nonneg_left _ hl
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨his, hin⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨his,fun hiB => hin (mem_map.mpr ⟨i,his,hfix i (hh his) hiB⟩)⟩

lemma d_lip (hk : k+r ≤ U.card) {f : Finset α → ℝ} {L q : ℝ}
    (hl : 0 ≤ L) (hf : Lip U k f L)
    (hq : (k : ℝ) / ((U.card-r : ℕ) : ℝ) ≤ q) :
    Lip U r (D U k f) (L*q) := by
  intro S hs T ht
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨hb,hd⟩ := mem_powersetCard.mp ht
  have a : (U \ S).card = U.card - r := by rw [card_sdiff_of_subset ha, hc]
  have b : (U \ T).card = U.card - r := by rw [card_sdiff_of_subset hb, hd]
  have h : (U \ S) \ (U \ T) = T \ S := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun h => ⟨by by_contra hn; exact h.2 ⟨h.1.1,hn⟩,h.1.2⟩,
      fun h => ⟨⟨hb h.1,h.2⟩, fun he => he.2 h.1⟩⟩
  apply le_trans (couple (A := U \ S) (B := U \ T) sdiff_subset sdiff_subset
    (a.trans b.symm) (by omega) hl hf)
  rw [h, card_sdiff_comm (hd.trans hc.symm), rate, a]
  gcongr

lemma dual (U : Finset α) (r k : ℕ) (f g : Finset α → ℝ) :
    (𝔼 T ∈ U.powersetCard r, D U k f T * g T) =
    𝔼 S ∈ U.powersetCard k, f S * D U r g S := by
  have h (a b : ℕ) (T : Finset α) (ht : T ∈ U.powersetCard a) :
      ((U \ T).powersetCard b).card = (U.card-a).choose b := by
    rw [card_powersetCard, card_sdiff_of_subset (mem_powersetCard.mp ht).1,
      (mem_powersetCard.mp ht).2]
  simp only [D, expect_mul, mul_expect]
  rw [fiber _ _ _ (h r k), fiber _ _ _ (h k r)]
  have sw (a b : ℕ) (S T : Finset α) (hs : S ∈ U.powersetCard a)
      (ht : T ∈ (U \ S).powersetCard b) :
      T ∈ U.powersetCard b ∧ S ∈ (U \ T).powersetCard a := by
    obtain ⟨ha,hc⟩ := mem_powersetCard.mp hs
    obtain ⟨hb,hd⟩ := mem_powersetCard.mp ht
    exact ⟨mem_powersetCard.mpr ⟨hb.trans sdiff_subset,hd⟩,mem_powersetCard.mpr
      ⟨fun i hi => mem_sdiff.mpr ⟨ha hi, fun hi' => (mem_sdiff.mp (hb hi')).2 hi⟩,hc⟩⟩
  apply expect_nbij' (fun p => ⟨p.2,p.1⟩) (fun p => ⟨p.2,p.1⟩)
  · intro p hp; exact mem_sigma.mpr (sw _ _ _ _ (mem_sigma.mp hp).1 (mem_sigma.mp hp).2)
  · intro p hp; exact mem_sigma.mpr (sw _ _ _ _ (mem_sigma.mp hp).1 (mem_sigma.mp hp).2)
  all_goals intros; rfl

def normSq (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :=
  𝔼 S ∈ U.powersetCard k, f S ^ 2

lemma centered (hk : k+r ≤ U.card) {f : Finset α → ℝ}
    (hf : (𝔼 S ∈ U.powersetCard k, f S) = 0) :
    (𝔼 T ∈ U.powersetCard r, D U k f T) = 0 := by
  have h := dual U r k f (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← hf]
  apply expect_congr rfl
  intro S hs
  have hc : r ≤ (U \ S).card := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hs).1, (mem_powersetCard.mp hs).2]
    omega
  rw [D, expect_const (powersetCard_nonempty.mpr hc), mul_one]

lemma amplify {a b c x : ℝ} (ha : 0 ≤ a) (hab : x^2 * a < b) (h : b^2 ≤ a*c) :
    x^2 * b < c := by
  have hb := lt_of_le_of_lt (mul_nonneg (sq_nonneg x) ha) hab
  by_contra! he
  nlinarith only [h, mul_le_mul_of_nonneg_left he ha, mul_lt_mul_of_pos_right hab hb]

lemma iterate_bound {q L : ℝ} (hq : 0 < q) (hk : k+r ≤ U.card)
    (hk' : (k:ℝ) / ((U.card-r : ℕ) : ℝ) ≤ q) (hr' : (r:ℝ) / ((U.card-k : ℕ) : ℝ) ≤ q)
    {f : Finset α → ℝ} (hl : 0 ≤ L) (hf : Lip U k f L)
    (hm : (𝔼 S ∈ U.powersetCard k, f S) = 0)
    (hbad : (2*q)^2 * normSq U k f < normSq U r (D U k f)) (j : ℕ) :
    normSq U k f ≤ ((1/2:ℝ)^j * L * U.card)^2 := by
  induction j generalizing k r L f with
  | zero =>
    rw [pow_zero, one_mul]
    have hne := powersetCard_nonempty.mpr (show k ≤ U.card by omega)
    apply expect_le hne
    intro S hs
    have ht : |f S| ≤ L * U.card := by
      calc
        _ = |𝔼 T ∈ U.powersetCard k, (f S - f T)| := by
          rw [expect_sub_distrib, expect_const hne, hm, sub_zero]
        _ ≤ _ := (abs_expect_le _ _).trans (expect_le hne fun T ht =>
          (hf S hs T ht).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (card_le_card (sdiff_subset.trans (mem_powersetCard.mp hs).1))) hl))
    exact (sq_le_sq.mpr (ht.trans (le_abs_self _)))
  | succ j ih =>
    have hcs := expect_mul_sq_le_sq_mul_sq (U.powersetCard k) f (D U r (D U k f))
    rw [← dual] at hcs
    simp only [← sq] at hcs
    have hn : 0 ≤ normSq U k f := expect_nonneg fun _ _ => sq_nonneg _
    have hnext : (2*q)^2 * normSq U r (D U k f) < normSq U k (D U r (D U k f)) :=
      amplify hn hbad hcs
    have b := ih (by omega) hr' hk' (mul_nonneg hl hq.le)
      (d_lip hk hl hf hk') (centered hk hm) hnext
    apply le_of_mul_le_mul_left _ (show 0 < (2*q)^2 by positivity)
    apply le_trans hbad.le
    rw [pow_succ]
    exact b.trans_eq (by ring)

lemma mixing {q : ℝ} (hq : 0 < q) (hk : k+r ≤ U.card)
    (hk' : (k:ℝ) / ((U.card-r : ℕ) : ℝ) ≤ q) (hr' : (r:ℝ) / ((U.card-k : ℕ) : ℝ) ≤ q)
    {f : Finset α → ℝ} (hf : Lip U k f 1) (hm : (𝔼 S ∈ U.powersetCard k, f S) = 0) :
    normSq U r (D U k f) ≤ (2*q)^2 * normSq U k f := by
  by_contra! hbad
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const 1).mul_const (U.card : ℝ)).pow 2
  have hh := ge_of_tendsto hlim (Filter.Eventually.of_forall
    (iterate_bound hq hk hk' hr' (by norm_num) hf hm hbad))
  norm_num at hh
  have hn : 0 ≤ normSq U k f := expect_nonneg fun _ _ => sq_nonneg _
  have hz := le_antisymm hh hn
  have hcs := expect_mul_sq_le_sq_mul_sq (U.powersetCard k) f (D U r (D U k f))
  rw [← dual] at hcs
  simp only [← sq] at hcs
  change (normSq U r (D U k f))^2 ≤ normSq U k f * _ at hcs
  rw [hz] at hbad hcs
  nlinarith

/-! Comparison of the missing portion of the star with its complement. -/

def missed (V : Finset α) (r : ℕ) (i : α) (z : α → ℝ) :=
  𝔼 T ∈ V.powersetCard r, (1 - hit z (insert i T))

def off (V : Finset α) (k : ℕ) (z : α → ℝ) (S : Finset α) :=
  hit z S - prob V k z

omit [DecidableEq α] in
lemma star_size (hr : r < U.card) :
    ((U.powersetCard (r+1)).card : ℝ) * rate U (r+1) = ((U.card-1).choose r : ℝ) := by
  rw [card_powersetCard, rate, ← mul_div_assoc]
  have hn := Nat.zero_lt_of_lt hr
  have h := Nat.add_one_mul_choose_eq (U.card-1) r
  rw [Nat.sub_add_cancel hn] at h
  rw [div_eq_iff (by positivity : (U.card : ℝ) ≠ 0), mul_comm _ (U.card : ℝ)]
  exact_mod_cast h.symm

lemma miss_nn (V : Finset α) (r : ℕ) (i : α) (z : α → ℝ) : 0 ≤ missed V r i z := by
  apply expect_nonneg
  intro T _
  unfold hit
  split <;> norm_num

lemma outside {V : Finset α} {i : α} (hi : i ∉ V) (hr : r < V.card) (z : α → ℝ)
    (hbad : prob (insert i V) (r+1) z < rate (insert i V) (r+1)) :
    prob V (r+1) z < ((r:ℝ)+1) / ((V.card-r : ℕ) : ℝ) * missed V r i z := by
  have hno {T : Finset α} {a : ℕ} (h : T ∈ V.powersetCard a) : i ∉ T :=
    fun hh => hi ((mem_powersetCard.mp h).1 hh)
  have hd : Disjoint (V.powersetCard (r+1)) ((V.powersetCard r).image (insert i)) := by
    rw [disjoint_left]
    intro S hs hm
    obtain ⟨T, _, rfl⟩ := mem_image.mp hm
    exact hno hs (mem_insert_self _ _)
  have hj : Set.InjOn (insert i) (↑(V.powersetCard r) : Set (Finset α)) := by
    intro S hs T ht he
    simpa only [erase_insert (hno hs), erase_insert (hno ht)] using congrArg (fun A => A.erase i) he
  have hi' : r < (insert i V).card := by rw [card_insert_of_notMem hi]; omega
  have hc : (0 : ℝ) < ((insert i V).powersetCard (r+1)).card := by
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr hi')
  have hx := mul_lt_mul_of_pos_left hbad hc
  unfold prob at hx
  rw [star_size hi', card_mul_expect, card_insert_of_notMem hi, Nat.add_sub_cancel,
    powersetCard_succ_insert hi, sum_union hd, sum_image hj] at hx
  have he : ((V.powersetCard (r+1)).card : ℝ) * prob V (r+1) z <
      ((V.powersetCard r).card : ℝ) * missed V r i z := by
    rw [prob, missed, card_mul_expect, card_mul_expect, sum_sub_distrib, sum_const,
      card_powersetCard, nsmul_eq_mul, mul_one]
    linarith
  rw [card_powersetCard, card_powersetCard] at he
  have ha : (0:ℝ) < (V.card.choose (r+1) : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hb : (0:ℝ) < ((V.card-r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hr
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [← mul_assoc, ← mul_div_assoc, ← Nat.cast_add_one, ← Nat.cast_mul,
    Nat.choose_succ_right_eq, Nat.cast_mul, mul_div_cancel_right₀ _ hb.ne']
  exact he

lemma off_lip (V : Finset α) (k : ℕ) (z : α → ℝ) : Lip V k (off V k z) 1 := by
  intro S hs T ht
  by_cases h : S ⊆ T
  · have he := eq_of_subset_of_card_le h
      ((mem_powersetCard.mp ht).2.trans (mem_powersetCard.mp hs).2.symm).le
    rw [he, sub_self, abs_zero]
    positivity
  · have hc : (1:ℝ) ≤ (S \ T).card := by
      have hn : (S \ T).Nonempty := by
        obtain ⟨i, ha, hb⟩ := not_subset.mp h
        exact ⟨i,mem_sdiff.mpr ⟨ha,hb⟩⟩
      exact_mod_cast hn.card_pos
    rw [one_mul]
    apply le_trans _ hc
    simp only [off, sub_sub_sub_cancel_right, hit]
    split_ifs <;> norm_num

omit [DecidableEq α] in
lemma off_var (hk : k ≤ U.card) (z : α → ℝ) :
    normSq U k (off U k z) ≤ prob U k z := by
  have he (S : Finset α) : (off U k z S)^2 =
      hit z S - 2 * prob U k z * hit z S + prob U k z ^ 2 := by
    unfold off hit
    split <;> ring
  simp only [normSq, he, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    expect_const (powersetCard_nonempty.mpr hk)]
  unfold prob
  nlinarith [sq_nonneg (𝔼 S ∈ U.powersetCard k, hit z S)]

lemma miss_bound {V : Finset α} {i : α} (hi : i ∉ V) (hs : 2*r ≤ V.card)
    {z : α → ℝ} (h0 : wt z (insert i V) = 0)
    (hz : wt (fun j => z j ^ 2) (insert i V) = 1) (hbig : 1/10^8 ≤ z i) :
    missed V r i z ≤ 10^16 * (4 * rate V r) := by
  have hcoord := coord hz (mem_insert_self _ _)
  rw [wt, sum_insert hi] at h0 hz
  have he := second_le hs (z := z) (by unfold wt; nlinarith)
    (by rw [wt, show ∑ j ∈ V, z j = - z i by linarith, neg_sq]; exact hcoord)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 10^16))
  rw [mul_expect]
  apply expect_le_expect
  intro T ht
  have h : i ∉ T := fun hh => hi ((mem_powersetCard.mp ht).1 hh)
  unfold hit
  split
  · nlinarith [sq_nonneg (wt z T)]
  · next hh =>
    rw [wt, sum_insert h] at hh
    change ¬ 0 ≤ z i + wt z T at hh
    nlinarith [sq_nonneg (wt z T + 1/10^8)]

lemma neighbors {V : Finset α} {i : α} (hi : i ∉ V) (hs : 4*(r+1) ≤ V.card)
    {p : ℝ} (hp : p ≤ 1/10^40)
    (hlo : p ≤ (↑(r+1 : ℕ) : ℝ) / ((V.card-r : ℕ) : ℝ))
    (hhi : (↑(r+1 : ℕ) : ℝ) / ((V.card-r : ℕ) : ℝ) ≤ 2*p)
    {z : α → ℝ} (h0 : wt z (insert i V) = 0)
    (hb : prob V (r+1) z ≤ p / 100000) :
    (p/100000)^2 * missed V r i z ≤ normSq V r (D V (r+1) (off V (r+1) z)) := by
  unfold missed normSq
  rw [mul_expect]
  apply expect_le_expect
  intro T ht
  obtain ⟨ha,hc⟩ := mem_powersetCard.mp ht
  have hd : (V \ T).card = V.card-r := by rw [card_sdiff_of_subset ha, hc]
  have he : r < (V \ T).card := by omega
  unfold hit
  split
  · rw [sub_self, mul_zero]; exact sq_nonneg _
  · next h =>
    have hn : i ∉ T := fun h' => hi (ha h')
    have hsum : 0 ≤ wt z (V \ T) := by
      rw [wt, sum_insert hi] at h0
      rw [wt, sum_insert hn] at h
      rw [wt, sum_sdiff_eq_sub ha]
      linarith
    have hp' : rate (V \ T) (r+1) ≤ 1/1000 := by rw [rate,hd]; linarith
    have hl := weak he (by omega) hp' hsum
    rw [rate, hd] at hl
    have hx : D V (r+1) (off V (r+1) z) T = prob (V \ T) (r+1) z - prob V (r+1) z := by
      simp only [D, off, expect_sub_distrib, expect_const (powersetCard_nonempty.mpr he), prob]
    have hp0 : 0 ≤ p := by have := rate_nn (V \ T) (r+1); rw [rate,hd] at this; linarith
    rw [sub_zero, mul_one, hx]
    gcongr
    linarith

omit [DecidableEq α] in
lemma ratio_le {a b n m : ℕ} (ha : a ≤ b) (hn : 0 < n) (hm : n ≤ 2*m) :
    (a:ℝ) / m ≤ 2 * ((b:ℝ) / n) := by
  have h : 0 < m := by omega
  have h₁ : (a:ℝ) ≤ b := by exact_mod_cast ha
  have h₂ : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hm
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) b)]

lemma no_deficit {V : Finset α} {i : α} (hi : i ∉ V) (hs : 4*(r+1) ≤ V.card)
    (hp : rate (insert i V) (r+1) ≤ 1/10^40) {z : α → ℝ}
    (h0 : wt z (insert i V) = 0) (hz : wt (fun j => z j ^ 2) (insert i V) = 1)
    (hbig : 1/10^8 ≤ z i) (hbad : prob (insert i V) (r+1) z < rate (insert i V) (r+1)) :
    False := by
  let p := rate (insert i V) (r+1)
  have hn := card_insert_of_notMem hi
  have hu : 0 < (insert i V).card := by omega
  have hp0 : 0 < p := by unfold p rate; positivity
  have hr : r < V.card := by omega
  have hq : (↑(r+1 : ℕ) : ℝ) / ((V.card-r : ℕ) : ℝ) ≤ 2*p :=
    ratio_le le_rfl hu (by omega)
  have hq' : (r:ℝ) / ((V.card-(r+1) : ℕ) : ℝ) ≤ 2*p :=
    ratio_le (by omega) hu (by omega)
  have hlo : p ≤ (↑(r+1 : ℕ) : ℝ) / ((V.card-r : ℕ) : ℝ) := by
    have : 0 < V.card-r := by omega
    unfold p rate
    gcongr
    omega
  have hh : rate V r ≤ 2*p := ratio_le (by omega) hu (by omega)
  have hnn := miss_nn V r i z
  have ht := outside hi hr z hbad
  rw [← Nat.cast_add_one] at ht
  have hsmall := ht.trans_le (mul_le_mul_of_nonneg_right hq hnn)
  have hmb := miss_bound hi (by omega : 2*r ≤ V.card) h0 hz hbig
  change p ≤ _ at hp
  have hb : prob V (r+1) z ≤ p/100000 := by
    have he : missed V r i z ≤ 1/200000 := by linarith
    exact hsmall.le.trans ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*p)).trans
      (by linarith))
  have hlow := neighbors hi hs hp hlo hq h0 hb
  have hne := powersetCard_nonempty.mpr (show r+1 ≤ V.card by omega)
  have hm : (𝔼 S ∈ V.powersetCard (r+1), off V (r+1) z S) = 0 := by
    simp only [off, expect_sub_distrib, expect_const hne, prob, sub_self]
  have hmix := mixing (by positivity : 0 < 2*p) (by omega : r+1+r ≤ V.card) hq hq'
    (off_lip _ _ z) hm
  have hcomp := (hlow.trans hmix).trans
    (mul_le_mul_of_nonneg_left (off_var (by omega : r+1 ≤ V.card) z) (sq_nonneg _))
  have haux : missed V r i z ≤ 160000000000 * prob V (r+1) z := by
    apply le_of_mul_le_mul_left _ (show 0 < (p/100000)^2 by positivity)
    exact hcomp.trans_eq (by ring)
  have hcut : 2*p ≤ 1/160000000000 := by linarith
  linarith only [haux, hsmall, mul_le_mul_of_nonneg_right hcut hnn]

lemma bound (hs : 10^46 * (r+1) ≤ U.card) (z : α → ℝ) (h0 : wt z U = 0) :
    rate U (r+1) ≤ prob U (r+1) z := by
  have hr : r < U.card := by omega
  have hu := Nat.zero_lt_of_lt hr
  have hp : rate U (r+1) ≤ 1/10^40 := by
    rw [rate, div_le_iff₀ (by positivity : (0:ℝ) < U.card)]
    have h : (10:ℝ)^46 * ↑(r+1 : ℕ) ≤ U.card := by exact_mod_cast hs
    linarith [Nat.cast_nonneg (α := ℝ) (r+1)]
  rcases normalize hu h0.ge with h | ⟨y,hy,hsq,hcomp⟩
  · apply le_expect (powersetCard_nonempty.mpr hr)
    intro S hS
    have hs' : 0 ≤ wt z S := sum_nonneg fun i hi => h i ((mem_powersetCard.mp hS).1 hi)
    rw [hit, if_pos hs']
    linarith
  · apply le_trans (b := prob U (r+1) y) _ (expect_le_expect
      (fun S hS => hcomp S (mem_powerset.mpr (mem_powersetCard.mp hS).1)))
    by_contra! hbad
    obtain ⟨i,hi,hbig⟩ := big_coord hr (by omega) hp hy hsq hbad
    have hc := card_erase_of_mem hi
    apply no_deficit (notMem_erase i U) (by omega : 4*(r+1) ≤ (U.erase i).card)
      _ _ _ hbig
    all_goals rw [insert_erase hi]; assumption

end SliceSums

open SliceSums

theorem OMA.solution : OMA.R_arxiv_2606_30287_R1.H1 := by
  rintro (_|r) n hk hs z hz
  · omega
  let U : Finset (Fin n) := univ
  have hu : U.card = n := by simp [U]
  have hr : r < U.card := by omega
  have hb := bound (U := U) (r := r) (by omega) z hz
  have he := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (U.powersetCard (r+1)).card)
  rw [prob, star_size hr, card_mul_expect, hu] at he
  unfold hit at he
  rw [sum_boole (fun S : Finset (Fin n) => 0 ≤ wt z S)] at he
  exact Nat.cast_le.mp he
