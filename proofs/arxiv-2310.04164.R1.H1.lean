import OMAReductions.R_arxiv_2310_04164_R1
import Mathlib

-- Step arxiv-2310.04164.R1.H1: hypothesis H1 of reduction arxiv-2310.04164.R1
-- Credit: @sobrien032
-- Found by GPT-6.3-Astra (gpt-6.3-astra, Codex CLI), Dec 12, 2026.
namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid
open scoped Topology Classical
noncomputable section

variable {F : Type} [Field F] {n : ℕ} {f : F[X][X]}

def box (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  univ.image fun c : Fin n → F => ((degreeLTEquiv F n).symm c).val

def inputs (F : Type) [Field F] [Fintype F] (n : ℕ) : Finset F[X] :=
  (box F n).image fun u => X ^ n + u

lemma mem_box [Fintype F] {u : F[X]} : u ∈ box F n ↔ u.degree < n := by
  constructor
  · intro h
    obtain ⟨c, _, rfl⟩ := mem_image.mp h
    exact mem_degreeLT.mp (Subtype.property _)
  · intro h
    let v : degreeLT F n := ⟨u, mem_degreeLT.mpr h⟩
    exact mem_image.mpr ⟨degreeLTEquiv F n v, mem_univ _, by simp [v]⟩

lemma card_box [Fintype F] : (box F n).card = Fintype.card F ^ n := by
  unfold box
  rw [card_image_of_injective _ (fun _ _ h =>
    (degreeLTEquiv F n).symm.injective (Subtype.ext h))]
  simp

lemma mem_inputs [Fintype F] {u : F[X]} :
    u ∈ inputs F n ↔ u.Monic ∧ u.natDegree = n := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    have hd := mem_box.mp hv
    exact ⟨monic_X_pow_add hd, natDegree_eq_of_degree_eq_some
      ((degree_add_eq_left_of_degree_lt (by simpa using hd)).trans (degree_X_pow _))⟩
  · rintro ⟨hu, hn⟩
    refine mem_image.mpr ⟨u - X ^ n, mem_box.mpr ?_, add_sub_cancel _ _⟩
    have hd : u.degree = ↑n := (degree_eq_natDegree hu.ne_zero).trans (by rw [hn])
    exact (degree_sub_lt_left (hd.trans (degree_X_pow n).symm) hu.ne_zero
      (hu.trans (monic_X_pow n).symm)).trans_eq hd

lemma card_inputs [Fintype F] : (inputs F n).card = Fintype.card F ^ n := by
  rw [inputs, card_image_of_injective _ (add_right_injective _), card_box]

lemma eval_ne_zero (hirr : Irreducible f) (hd : 2 ≤ f.natDegree) (u : F[X]) :
    f.eval u ≠ 0 := by
  intro h
  have ha := (irreducible_X_sub_C u).associated_of_dvd hirr (dvd_iff_isRoot.mpr h)
  have hn := natDegree_le_of_dvd ha.dvd' (X_sub_C_ne_zero u)
  rw [natDegree_X_sub_C] at hn
  omega

def symmetries (f : F[X][X]) : Finset F[X] :=
  (f - C (f.eval 0)).roots.toFinset.filter fun g => f.comp (X + C g) = f

lemma mem_symmetries (hd : 0 < f.natDegree) {g : F[X]} :
    g ∈ symmetries f ↔ f.comp (X + C g) = f := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  have hz : f - C (f.eval 0) ≠ 0 := by
    intro he
    have hj := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_zero] at hj
    omega
  have hh := congrArg (eval 0) h
  rw [Multiset.mem_toFinset, mem_roots hz, IsRoot, eval_sub, eval_C, sub_eq_zero]
  simpa using hh

lemma symmetries_card (f : F[X][X]) : (symmetries f).card ≤ f.natDegree := by
  refine (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans ?_)
  exact (card_roots' _).trans (le_of_eq natDegree_sub_C)

lemma symmetries_pos (hd : 0 < f.natDegree) : 0 < (symmetries f).card :=
  card_pos.mpr ⟨0, (mem_symmetries hd).mpr (by simp)⟩

lemma symmetry_eval (g u : F[X]) (hg : g ∈ symmetries f) :
    f.eval (u + g) = f.eval u := by
  have he := congrArg (eval u) (mem_filter.mp hg).2
  simpa using he

def height (f : F[X][X]) : ℕ :=
  (range (f.natDegree + 1)).sup fun i => (f.coeff i).natDegree

lemma coeff_le_height (f : F[X][X]) {i : ℕ} (hi : i ≤ f.natDegree) :
    (f.coeff i).natDegree ≤ height f :=
  le_sup (f := fun i => (f.coeff i).natDegree) (mem_range.mpr (Nat.lt_succ_of_le hi))

def lower (f : F[X][X]) (u : F[X]) : F[X] :=
  ∑ i ∈ range f.natDegree, f.coeff i * u ^ i

lemma eval_leading (f : F[X][X]) (u : F[X]) :
    f.eval u = lower f u + f.leadingCoeff * u ^ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, sum_range_succ]
  simp [lower, eval_finsetSum]

lemma lower_deg (f : F[X][X]) (u : F[X]) :
    (lower f u).natDegree ≤ height f + (f.natDegree - 1) * u.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hh := mem_range.mp hi
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_pow]
  exact Nat.add_le_add (coeff_le_height _ hh.le) (Nat.mul_le_mul_right _ (by omega))

lemma eval_deg (hd : 0 < f.natDegree) {u : F[X]} (hu : height f < u.natDegree) :
    (f.eval u).natDegree = f.leadingCoeff.natDegree + f.natDegree * u.natDegree := by
  have hz : u ≠ 0 := by rintro rfl; simp at hu
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have he := natDegree_mul (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero f.natDegree hz)
  rw [natDegree_pow] at he
  rw [eval_leading, natDegree_add_eq_right_of_natDegree_lt, he]
  rw [he]
  apply (lower_deg _ _).trans_lt
  rw [Nat.sub_mul, one_mul]
  have hp : u.natDegree ≤ f.natDegree * u.natDegree := Nat.le_mul_of_pos_left _ hd
  omega

lemma pow_diff_deg {d : ℕ} (hd : 0 < d) {v g : F[X]} (hg : g ≠ 0)
    (hv : g.natDegree < v.natDegree) :
    d * g.natDegree ≤ ((v + g) ^ d - v ^ d).natDegree := by
  let term (i : ℕ) : F[X] := v ^ i * g ^ (d - i) * d.choose i
  have hsum : (v + g) ^ d - v ^ d = ∑ i ∈ range d, term i := by
    rw [add_pow, sum_range_succ]
    simp [term]
  have hval (i : ℕ) (hi : i < d) (hz : term i ≠ 0) :
      (term i).natDegree = d * g.natDegree + i * (v.natDegree - g.natDegree) := by
    have hvz : v ≠ 0 := by rintro rfl; simp at hv
    have hc : (d.choose i : F[X]) ≠ 0 := by
      intro h
      exact hz (by simp [term, h])
    unfold term
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ hvz) (pow_ne_zero _ hg)) hc,
      natDegree_natCast, add_zero, natDegree_mul (pow_ne_zero _ hvz) (pow_ne_zero _ hg),
      natDegree_pow, natDegree_pow, Nat.sub_mul, Nat.mul_sub]
    have h1 := Nat.mul_le_mul_right g.natDegree hi.le
    have h2 := Nat.mul_le_mul_left i hv.le
    omega
  rw [hsum, natDegree_sum_eq_of_disjoint]
  · have h := le_sup (s := range d) (f := fun i => (term i).natDegree) (mem_range.mpr hd)
    simpa [term, natDegree_pow] using h
  · intro i hi j hj hij
    change (term i).natDegree ≠ (term j).natDegree
    rw [hval _ (mem_range.mp hi.1) hi.2, hval _ (mem_range.mp hj.1) hj.2]
    exact fun e => hij (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hv) (Nat.add_left_cancel e))

lemma equal_values_deg (hd : 0 < f.natDegree) {u v : F[X]}
    (hu : u.Monic) (hv : v.Monic) (hn : u.natDegree = v.natDegree)
    (hne : u ≠ v) (he : f.eval u = f.eval v) :
    f.natDegree * (u - v).natDegree ≤ height f + (f.natDegree - 1) * v.natDegree := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have hgt : (u - v).natDegree < v.natDegree := by
    rw [natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)]
    have ha := (degree_eq_natDegree hu.ne_zero).trans (congrArg Nat.cast hn)
    exact (degree_sub_lt_left (ha.trans (degree_eq_natDegree hv.ne_zero).symm) hu.ne_zero
      (hu.trans hv.symm)).trans_eq ha
  have h1 := pow_diff_deg hd (sub_ne_zero.mpr hne) hgt
  rw [add_sub_cancel] at h1
  have h2 : f.leadingCoeff * (u ^ f.natDegree - v ^ f.natDegree) = lower f v - lower f u := by
    rw [eval_leading, eval_leading] at he
    rw [mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rwa [add_comm] at he)
  by_cases hz : u ^ f.natDegree - v ^ f.natDegree = 0
  · rw [hz, natDegree_zero] at h1
    exact h1.trans (Nat.zero_le _)
  have h3 := congrArg natDegree h2
  rw [natDegree_mul (leadingCoeff_ne_zero.mpr hf) hz] at h3
  refine h1.trans ((Nat.le_add_left _ _).trans (h3.le.trans ?_))
  exact (natDegree_sub_le _ _).trans (max_le (lower_deg _ _) (by simpa only [hn] using lower_deg f u))

variable [Fintype F]

def values (f : F[X][X]) (n : ℕ) : Finset F[X] :=
  (inputs F n).image fun u => f.eval u

def exceptional (f : F[X][X]) (r : ℕ) : Finset F[X] :=
  (box F r).biUnion fun g => (f.comp (X + C g) - f).roots.toFinset

lemma card_exceptional (f : F[X][X]) (r : ℕ) :
    (exceptional f r).card ≤ Fintype.card F ^ r * f.natDegree := by
  refine card_biUnion_le.trans ?_
  rw [← card_box, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun g _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  exact (natDegree_sub_le _ _).trans (by simp [natDegree_comp])

lemma eventual_equal (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    {u v : F[X]} (hu : u ∈ inputs F n) (hv : v ∈ inputs F n) (he : f.eval u = f.eval v)
    (hx : v ∉ exceptional f r) : u - v ∈ symmetries f := by
  rw [mem_symmetries hd]
  by_contra hc
  have hne : u ≠ v := by rintro rfl; simp at hc
  obtain ⟨hmu, hnu⟩ := mem_inputs.mp hu
  obtain ⟨hmv, hnv⟩ := mem_inputs.mp hv
  have ht := equal_values_deg hd hmu hmv (hnu.trans hnv.symm) hne he
  rw [hnv] at ht
  have hg : (u - v).natDegree < r :=
    Nat.lt_of_mul_lt_mul_left (ht.trans_lt hr)
  apply hx
  refine mem_biUnion.mpr ⟨u - v, mem_box.mpr ((natDegree_lt_iff_degree_lt
    (sub_ne_zero.mpr hne)).mp hg), ?_⟩
  rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hc), IsRoot]
  simp [he]

lemma card_fiber_le (hd : 0 < f.natDegree) (n : ℕ) (w : F[X]) :
    ((inputs F n).filter fun u => f.eval u = w).card ≤ f.natDegree := by
  have ha : f - C w ≠ 0 := by
    intro he
    have hj := congrArg natDegree he
    rw [natDegree_sub_C, natDegree_zero] at hj
    omega
  have hsub : ((inputs F n).filter fun u => f.eval u = w) ⊆ (f - C w).roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, mem_roots ha, IsRoot]
    simp [(mem_filter.mp hu).2]
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (le_of_eq natDegree_sub_C)))

lemma card_fiber_ge
    (hs : ∀ g ∈ symmetries f, g.degree < n)
    {w : F[X]} (hw : w ∈ values f n) :
    (symmetries f).card ≤ ((inputs F n).filter fun u => f.eval u = w).card := by
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
  refine card_le_card_of_injOn (fun g => u + g) ?_ (add_right_injective u).injOn
  intro g hg
  refine mem_filter.mpr ⟨?_, symmetry_eval g u hg⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  dsimp
  rw [add_assoc]
  exact mem_image.mpr ⟨v + g, mem_box.mpr ((degree_add_le _ _).trans_lt
    (max_lt (mem_box.mp hv) (hs g hg))), rfl⟩

lemma card_fiber_le_good (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    {v : F[X]} (hv : v ∈ inputs F n) (hx : v ∉ exceptional f r) :
    ((inputs F n).filter fun u => f.eval u = f.eval v).card ≤ (symmetries f).card := by
  refine card_le_card_of_injOn (fun u => u - v) ?_ (fun _ _ _ _ h => sub_left_inj.mp h)
  intro u hu
  exact eventual_equal hd hr (mem_filter.mp hu).1 hv (mem_filter.mp hu).2 hx

omit [Fintype F] in
lemma symmetries_small (f : F[X][X]) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ symmetries f, g.degree < n := by
  filter_upwards [eventually_gt_atTop ((symmetries f).sup natDegree)] with n hn g hg
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((le_sup hg).trans_lt hn))

lemma weighted_lower (hs : ∀ g ∈ symmetries f, g.degree < n) (w : F[X] → ℕ) :
    (symmetries f).card * (∑ z ∈ values f n, w z) ≤ ∑ u ∈ inputs F n, w (f.eval u) := by
  rw [mul_sum, ← sum_fiberwise_of_maps_to' (g := fun u => f.eval u) (t := values f n)
    (fun _ hu => mem_image_of_mem _ hu) w]
  refine sum_le_sum fun z hz => ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_fiber_ge hs hz)

lemma weighted_upper (hd : 0 < f.natDegree) {r : ℕ}
    (hr : height f + (f.natDegree - 1) * n < f.natDegree * r)
    (w : F[X] → ℕ) {B : ℕ} (hw : ∀ u ∈ inputs F n, w (f.eval u) ≤ B) :
    ∑ u ∈ inputs F n, w (f.eval u) ≤
    (symmetries f).card * (∑ z ∈ values f n, w z) +
      Fintype.card F ^ r * f.natDegree * B := by
  let s := inputs F n \ exceptional f r
  have hs : s ⊆ inputs F n := sdiff_subset
  rw [← sum_sdiff hs, add_comm (∑ u ∈ inputs F n \ s, w (f.eval u)), mul_sum]
  apply Nat.add_le_add
  · rw [← sum_fiberwise_of_maps_to' (g := fun u => f.eval u) (t := values f n)
      (fun _ hu => mem_image_of_mem _ (hs hu)) w]
    refine sum_le_sum fun z hz => ?_
    rw [sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    by_cases h : (s.filter fun u => f.eval u = z).Nonempty
    · obtain ⟨u, hu⟩ := h
      obtain ⟨h1, rfl⟩ := mem_filter.mp hu
      exact (card_le_card (filter_subset_filter _ hs)).trans
        (card_fiber_le_good hd hr (hs h1) (mem_sdiff.mp h1).2)
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      exact Nat.zero_le _
  · have hh : inputs F n \ s ⊆ exceptional f r := by
      intro u hu
      obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
      exact by_contra fun h => hnu (mem_sdiff.mpr ⟨hu, h⟩)
    exact (sum_le_card_nsmul _ _ _ (fun u hu => hw u (mem_sdiff.mp hu).1)).trans
      (Nat.mul_le_mul_right B ((card_le_card hh).trans (card_exceptional f r)))

lemma weighted_bound (hd : 0 < f.natDegree) (k : ℕ)
    (w : ℕ → F[X] → ℕ) (B : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, ∀ u ∈ inputs F n, w n (f.eval u) ≤ B n) :
    ∀ᶠ n in atTop,
    (symmetries f).card * (∑ z ∈ values f n, w n z) ≤ (∑ u ∈ inputs F n, w n (f.eval u)) ∧
    (∑ u ∈ inputs F n, w n (f.eval u)) ≤ (symmetries f).card * (∑ z ∈ values f n, w n z)
      + Fintype.card F ^ (n - k) * f.natDegree * B n := by
  filter_upwards [eventually_gt_atTop (height f + f.natDegree * k),
    symmetries_small f, hw] with n hn hs hb
  refine ⟨weighted_lower hs _, weighted_upper hd ?_ _ hb⟩
  rw [Nat.sub_mul, one_mul, Nat.mul_sub]
  have h := Nat.le_mul_of_pos_left n hd
  omega

lemma weighted_limit (hd : 0 < f.natDegree) (w : ℕ → F[X] → ℕ) (C : ℕ)
    (hw : ∀ᶠ n in atTop, ∀ u ∈ inputs F n, w n (f.eval u) ≤ C * n) :
    Tendsto (fun n : ℕ =>
      (((∑ u ∈ inputs F n, w n (f.eval u)) : ℕ) : ℝ) / (n * (Fintype.card F : ℝ) ^ n)
      - (symmetries f).card * (((∑ z ∈ values f n, w n z) : ℕ) : ℝ) /
        (n * (Fintype.card F : ℝ) ^ n)) atTop (𝓝 0) := by
  have hq : 1 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq0 : 0 < (Fintype.card F : ℝ) := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((f.natDegree : ℝ) * C / ε) hq
  have hk' := (div_lt_iff₀ hε).mp hk
  filter_upwards [eventually_gt_atTop k, weighted_bound hd k w (fun n => C * n) hw]
    with n hn hh
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hden : 0 < (n : ℝ) * (Fintype.card F : ℝ) ^ n := by positivity
  have hA := (Nat.cast_le (α := ℝ)).mpr hh.1
  have hB := (Nat.cast_le (α := ℝ)).mpr hh.2
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hA hB
  rw [Real.dist_eq, sub_zero, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hA)
    hden.le), div_lt_iff₀ hden]
  apply lt_of_le_of_lt (sub_le_iff_le_add.mpr (hB.trans_eq (add_comm _ _)))
  calc
    _ = ((f.natDegree : ℝ) * C) * (n * (Fintype.card F : ℝ) ^ (n - k)) := by ring
    _ < ((Fintype.card F : ℝ) ^ k * ε) * (n * (Fintype.card F : ℝ) ^ (n - k)) :=
      mul_lt_mul_of_pos_right hk' (by positivity)
    _ = _ := by
      rw [show (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) ^ k * (Fintype.card F : ℝ) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hn.le]]
      ring

end
end LCResearch



namespace LCResearch
open Polynomial Finset UniqueFactorizationMonoid Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F]

def ord {A : Type} [CommMonoidWithZero A] [NormalizationMonoid A]
    [UniqueFactorizationMonoid A] [DecidableEq A] (p z : A) : ℕ := (normalizedFactors z).count p

section
variable {A : Type} [CommMonoidWithZero A] [NormalizationMonoid A]
    [UniqueFactorizationMonoid A] [DecidableEq A] {p x y : A}

lemma ord_pos : 0 < ord p x ↔ p ∈ normalizedFactors x := Multiset.count_pos

lemma ord_mul (hx : x ≠ 0) (hy : y ≠ 0) (p : A) :
    ord p (x * y) = ord p x + ord p y := by
  rw [ord, normalizedFactors_mul hx hy, Multiset.count_add]
  rfl

lemma ord_le_dvd (hp : Irreducible p) (hn : normalize p = p) (hx : x ≠ 0) {i : ℕ} :
    i ≤ ord p x ↔ p ^ i ∣ x := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hp hx, hn]
  simp [ord]

lemma ord_le_of_dvd (h : x ∣ y) (hy : y ≠ 0) (p : A) : ord p x ≤ ord p y :=
  Multiset.count_le_of_le p ((dvd_iff_normalizedFactors_le_normalizedFactors
    (ne_zero_of_dvd_ne_zero hy h) hy).mp h)

lemma ord_eq_zero (h : ¬ p ∣ x) : ord p x = 0 :=
  Nat.eq_zero_of_not_pos fun he => h (dvd_of_mem_normalizedFactors (ord_pos.mp he))

end

def goodPrime (p : F[X]) : Prop := Irreducible p ∧ normalize p = p

lemma ord_deg_le (p z : F[X]) : ord p z * p.natDegree ≤ z.natDegree := by
  by_cases h : 0 < ord p z
  · have hm := ord_pos.mp h
    have hz : z ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨hi, hn, _⟩ := (mem_normalizedFactors_iff' hz).mp hm
    rw [← natDegree_pow]
    exact natDegree_le_of_dvd ((ord_le_dvd hi hn hz).mp le_rfl) hz
  · simp [Nat.eq_zero_of_not_pos h]

lemma sum_ord_deg {z : F[X]} (s : Finset F[X])
    (h : ∀ p ∈ normalizedFactors z, p ∈ s) :
    ∑ p ∈ s, ord p z * p.natDegree = z.natDegree := by
  by_cases hz : z = 0
  · simp [hz, ord]
  have hs : (normalizedFactors z).toFinset ⊆ s := fun p hp => h p (Multiset.mem_toFinset.mp hp)
  rw [← sum_subset hs (f := fun p => ord p z * p.natDegree) (by
    intro p _ hp
    simp [ord, Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hp)])]
  have ha := prod_normalizedFactors hz
  have he := (natDegree_le_of_dvd ha.dvd hz).antisymm
    (natDegree_le_of_dvd ha.dvd' (ne_zero_of_dvd_ne_zero hz ha.dvd))
  rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), sum_multiset_map_count] at he
  simpa [ord] using he

lemma sum_ord_deg_le (z : F[X]) (s : Finset F[X]) :
    ∑ p ∈ s, ord p z * p.natDegree ≤ z.natDegree := by
  have h := sum_ord_deg (z := z) (s ∪ (normalizedFactors z).toFinset)
    (fun _ hp => mem_union_right _ (Multiset.mem_toFinset.mpr hp))
  exact (sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; omega)).trans h.le

lemma ord_lcm {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0) (p : F[X]) :
    ord p (s.lcm id) = s.sup (fun z => ord p z) := by
  have hL : s.lcm id ≠ 0 := lcm_ne_zero_iff.mpr hs
  apply le_antisymm
  · by_contra! h
    have hp := ord_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    obtain ⟨hi, hn, y, hy⟩ := (mem_normalizedFactors_iff' hL).mp hp
    have hy0 : y ≠ 0 := by rintro rfl; apply hL; rw [hy, mul_zero]
    have hsub : s.lcm id ∣ y := by
      rw [Finset.lcm_dvd_iff]
      intro z hz
      change z ∣ y
      rw [dvd_iff_normalizedFactors_le_normalizedFactors (hs z hz) hy0, Multiset.le_iff_count]
      intro a
      change ord a z ≤ ord a y
      have hb := ord_le_of_dvd (x := z) (dvd_lcm (f := id) hz) hL a
      rw [hy, ord_mul hi.ne_zero hy0] at hb
      by_cases ha : a = p
      · subst a
        rw [hy, ord_mul hi.ne_zero hy0] at h
        have he : ord p p = 1 := by simp [ord, normalizedFactors_irreducible hi, hn]
        have hh := le_sup (f := fun z => ord p z) hz
        omega
      · simpa [ord, normalizedFactors_irreducible hi, hn, ha] using hb
    have hde := natDegree_le_of_dvd hsub hy0
    rw [hy, natDegree_mul hi.ne_zero hy0] at hde
    exact (Nat.not_le_of_gt (Nat.add_lt_add_right hi.natDegree_pos y.natDegree))
      (by simpa using hde)
  · exact Finset.sup_le_iff.mpr fun z hz => ord_le_of_dvd (x := z) (dvd_lcm (f := id) hz) hL p

variable [Fintype F]

def pdeg (F : Type) [Field F] [Fintype F] (m : ℕ) : Finset F[X] :=
  (normalizedFactors ((X : F[X]) ^ (Fintype.card F ^ m) - X)).toFinset.filter
    fun p => p.natDegree = m

def ps (F : Type) [Field F] [Fintype F] (n : ℕ) :=
  (range (n + 1)).biUnion (pdeg F)

lemma mem_pdeg {p : F[X]} {m : ℕ} :
    p ∈ pdeg F m ↔ goodPrime p ∧ p.natDegree = m := by
  rw [pdeg, mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨irreducible_of_normalized_factor _ h, normalize_normalized_factor _ h⟩, h'⟩
  · rintro ⟨⟨hi, hn⟩, rfl⟩
    refine ⟨(mem_normalizedFactors_iff' (FiniteField.X_pow_card_pow_sub_X_ne_zero F
      hi.natDegree_pos.ne' Fintype.one_lt_card)).mpr ⟨hi, hn, ?_⟩, rfl⟩
    rw [← Nat.card_eq_fintype_card]
    exact hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl

lemma mem_ps {p : F[X]} {m : ℕ} :
    p ∈ ps F m ↔ goodPrime p ∧ p.natDegree ≤ m := by
  simp [ps, mem_biUnion, mem_pdeg]
  grind

lemma pdeg_bound (F : Type) [Field F] [Fintype F] (m : ℕ) :
    ∑ p ∈ pdeg F m, p.natDegree ≤ Fintype.card F ^ m := by
  by_cases hm : m = 0
  · simp [pdeg, hm]
  let z := (X : F[X]) ^ (Fintype.card F ^ m) - X
  calc
    _ ≤ ∑ p ∈ pdeg F m, ord p z * p.natDegree := by
      apply sum_le_sum
      intro p hp
      exact Nat.le_mul_of_pos_left _ (ord_pos.mpr (Multiset.mem_toFinset.mp (mem_filter.mp hp).1))
    _ ≤ z.natDegree := sum_ord_deg_le _ _
    _ = _ := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hm Fintype.one_lt_card

lemma sum_ps_eq {A : Type} [AddCommMonoid A] (n : ℕ) (w : F[X] → A) :
    ∑ p ∈ ps F n, w p = ∑ m ∈ range (n+1), ∑ p ∈ pdeg F m, w p := by
  apply sum_biUnion
  intro i _ j _ h
  exact disjoint_left.mpr fun _ hi hj => h ((mem_pdeg.mp hi).2.symm.trans (mem_pdeg.mp hj).2)

lemma ps_bound (F : Type) [Field F] [Fintype F] (n : ℕ) :
    ∑ p ∈ ps F n, p.natDegree ≤ Fintype.card F ^ (n + 1) := by
  rw [sum_ps_eq]
  refine (sum_le_sum (fun i _ => pdeg_bound F i)).trans ?_
  rw [Nat.geomSum_eq Fintype.one_lt_card]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

def small (n : ℕ) (z : F[X]) : ℕ :=
  ∑ p ∈ ps F n, ord p z * p.natDegree

lemma small_le (n : ℕ) (z : F[X]) : small n z ≤ z.natDegree := sum_ord_deg_le _ _

lemma small_eq {n : ℕ} {z : F[X]} (hz : z.natDegree ≤ n) : small n z = z.natDegree := by
  refine sum_ord_deg _ ?_
  intro p hp
  exact mem_ps.mpr ⟨⟨irreducible_of_normalized_factor _ hp, normalize_normalized_factor _ hp⟩,
    (Nat.le_mul_of_pos_left _ (ord_pos.mpr hp)).trans ((ord_deg_le p z).trans hz)⟩

lemma small_mul {z w : F[X]} (hz : z ≠ 0) (hw : w ≠ 0) (n : ℕ) :
    small n (z * w) = small n z + small n w := by
  simp only [small, ord_mul hz hw, add_mul, sum_add_distrib]

lemma ps_card_bound (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (ps F n).card * n ≤ 4 * Fintype.card F ^ (n + 1) := by
  let s := ps F (n / 2)
  have hs : s ⊆ ps F n := fun p hp => mem_ps.mpr
    ⟨(mem_ps.mp hp).1, (mem_ps.mp hp).2.trans (Nat.div_le_self _ _)⟩
  have hs' : s.card ≤ Fintype.card F ^ (n / 2 + 1) := by
    refine le_trans ?_ (ps_bound F (n / 2))
    rw [card_eq_sum_ones]
    exact sum_le_sum fun p hp => (mem_ps.mp hp).1.1.natDegree_pos
  have hpow : n ≤ 2 * Fintype.card F ^ (n - n / 2) := by
    have h : (n - n / 2) < Fintype.card F ^ (n - n / 2) := Nat.lt_pow_self Fintype.one_lt_card
    omega
  have hsmall : s.card * n ≤ 2 * Fintype.card F ^ (n + 1) := by
    refine (Nat.mul_le_mul hs' hpow).trans_eq ?_
    rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← pow_add, show n / 2 + 1 + (n - n / 2) = n + 1 by omega]
  have hlarge : (ps F n \ s).card * n ≤ 2 * Fintype.card F ^ (n+1) := by
    rw [← smul_eq_mul, ← sum_const]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (ps_bound F n))
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := ps F n \ s) sdiff_subset
      (fun _ _ _ => Nat.zero_le _))
    apply sum_le_sum
    intro p hp
    have h1 := (mem_ps.mp (mem_sdiff.mp hp).1).1
    have h2 : ¬ p.natDegree ≤ n / 2 := fun h => (mem_sdiff.mp hp).2 (mem_ps.mpr ⟨h1,h⟩)
    omega
  rw [← card_sdiff_add_card_eq_card hs, add_mul]
  omega

lemma small_lcm {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0)
    {n D : ℕ} (hb : ∀ z ∈ s, z.natDegree ≤ D * n) :
    small n (s.lcm id) ≤ 4 * D * Fintype.card F ^ (n + 1) := by
  have h : ∀ p ∈ ps F n, ord p (s.lcm id) * p.natDegree ≤ D * n := by
    intro p _
    rw [ord_lcm hs]
    by_cases h : s.Nonempty
    · obtain ⟨z, hz, he⟩ := Finset.sup_mem_of_nonempty (f := fun z => ord p z) h
      rw [← he]
      exact (ord_deg_le _ _).trans (hb _ hz)
    · simp [not_nonempty_iff_eq_empty.mp h]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [smul_eq_mul, ← mul_assoc, mul_comm _ D, mul_assoc, mul_comm 4 D, mul_assoc]
  exact Nat.mul_le_mul_left D (ps_card_bound F n)

omit [Fintype F] in
lemma sup_ord_le (s : Finset F[X]) (p : F[X]) :
    s.sup (fun z => ord p z) ≤ ∑ z ∈ s, ord p z := by
  exact Finset.sup_le_iff.mpr fun z hz => single_le_sum (f := fun z => ord p z)
    (fun _ _ => Nat.zero_le _) hz

def shared (s : Finset F[X]) (n : ℕ) :=
  (s.biUnion (fun z => (normalizedFactors z).toFinset)).filter fun p =>
    n < p.natDegree ∧ ∃ z ∈ s, ∃ w ∈ s, z ≠ w ∧ p ∣ z ∧ p ∣ w

def loss (s : Finset F[X]) (n : ℕ) :=
  ∑ p ∈ shared s n,
    ((∑ z ∈ s, ord p z) - s.sup (fun z => ord p z)) * p.natDegree

omit [Fintype F] in
lemma excess_zero {s : Finset F[X]} {n : ℕ} {p : F[X]} (hp : n < p.natDegree)
    (h : p ∉ shared s n) :
    (∑ z ∈ s, ord p z) - s.sup (fun z => ord p z) = 0 := by
  by_cases h0 : ∃ z ∈ s, 0 < ord p z
  · obtain ⟨z, hz, hzp⟩ := h0
    have hm := ord_pos.mp hzp
    rw [sum_eq_single_of_mem z hz, Nat.sub_eq_zero_iff_le]
    · exact le_sup (f := fun z => ord p z) hz
    · intro w hw hne
      apply ord_eq_zero
      intro hpd
      exact h (mem_filter.mpr ⟨mem_biUnion.mpr ⟨z, hz, Multiset.mem_toFinset.mpr hm⟩,
        hp, w, hw, z, hz, hne, hpd, dvd_of_mem_normalizedFactors hm⟩)
  · push Not at h0
    rw [sum_eq_zero (fun z hz => Nat.eq_zero_of_le_zero (h0 z hz)), Nat.zero_sub]

lemma restored_exact {s : Finset F[X]} (hs : ∀ z ∈ s, z ≠ 0) (n : ℕ) :
    (s.lcm id).natDegree + loss s n + (∑ z ∈ s, small n z) =
      (∑ z ∈ s, z.natDegree) + small n (s.lcm id) := by
  let N := n + (s.lcm id).natDegree + s.sup natDegree
  let t := ps F N
  have ht : ps F n ⊆ t := by
    intro p hp
    obtain ⟨h, h'⟩ := mem_ps.mp hp
    exact mem_ps.mpr ⟨h, by unfold N; omega⟩
  have hx : shared s n ⊆ t := by
    intro p hp
    obtain ⟨z, hz, hz'⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    have hm := Multiset.mem_toFinset.mp hz'
    have hle := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hm) (hs z hz)
    have hle' := le_sup (f := natDegree) hz
    exact mem_ps.mpr ⟨⟨irreducible_of_normalized_factor _ hm,
      normalize_normalized_factor _ hm⟩, by unfold N; omega⟩
  have hL : (s.lcm id).natDegree = ∑ p ∈ t, ord p (s.lcm id) * p.natDegree :=
    (small_eq (n := N) (by unfold N; omega)).symm
  have hall : (∑ z ∈ s, z.natDegree) = ∑ p ∈ t, (∑ z ∈ s, ord p z) * p.natDegree := by
    simp only [sum_mul]
    rw [sum_comm (s := t)]
    exact sum_congr rfl fun z hz => (small_eq (n := N) (by
      have hh := le_sup (f := natDegree) hz
      unfold N; omega)).symm
  have hex : loss s n = ∑ p ∈ t,
      if n < p.natDegree then ((∑ z ∈ s, ord p z) - s.sup (fun z => ord p z)) *
        p.natDegree else 0 := by
    apply sum_subset_zero_on_sdiff hx
    · intro p hp
      split
      · rename_i h
        rw [excess_zero h (mem_sdiff.mp hp).2, zero_mul]
      · rfl
    · intro p hp
      rw [if_pos (mem_filter.mp hp).2.1]
  have hsm (z : F[X]) : small n z = ∑ p ∈ t, if n < p.natDegree then 0 else
      ord p z * p.natDegree := by
    apply sum_subset_zero_on_sdiff ht
    · intro p hp
      obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
      rw [if_pos (lt_of_not_ge fun hh => hp2 (mem_ps.mpr ⟨(mem_ps.mp hp1).1,hh⟩))]
    · intro p hp
      rw [if_neg (not_lt.mpr (mem_ps.mp hp).2)]
  rw [hL, hex, hall]
  simp only [hsm]
  rw [sum_comm (s := s), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [ord_lcm hs]
  by_cases h : n < p.natDegree
  · simp only [if_pos h, sum_const_zero, add_zero, ← add_mul, Nat.add_sub_of_le (sup_ord_le s p)]
  · simp only [if_neg h, zero_add, sum_mul, add_comm]

end
end LCResearch



namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]

def principal {B : Type} [CommRing B] (x : B) := Ideal.span ({x} : Set B)

omit [IsDedekindDomain A] in
lemma pr_ne {x : A} (hx : x ≠ 0) : principal x ≠ 0 :=
  fun h => hx (Ideal.span_singleton_eq_bot.mp h)

lemma pr_prime {x : A} (hx : Prime x) : Prime (principal x) :=
  Ideal.prime_of_isPrime (pr_ne hx.ne_zero) ((Ideal.span_singleton_prime hx.ne_zero).mpr hx)

lemma pr_dvd {x : A} {P : Ideal A} : P ∣ principal x ↔ x ∈ P := by
  rw [Ideal.dvd_iff_le, principal, Ideal.span_singleton_le_iff_mem]

lemma ord_pr {x : F[X]} (hp : goodPrime p) (hx : x ≠ 0) :
    ord (principal p) (principal x) = ord p x := by
  apply eq_of_forall_le_iff
  intro k
  rw [ord_le_dvd (pr_prime hp.1.prime).irreducible (by simp) (pr_ne hx),
    ord_le_dvd hp.1 hp.2 hx, principal, Ideal.span_singleton_pow, pr_dvd,
    Ideal.mem_span_singleton]

lemma ord_pr_iff {x : A} {P : Ideal A} (hp : Prime P) (hx : x ≠ 0) {k : ℕ} :
    k ≤ ord P (principal x) ↔ x ∈ P ^ k := by
  rw [ord_le_dvd hp.irreducible (by simp) (pr_ne hx), pr_dvd]

lemma pr_ord_mul {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (P : Ideal A) :
    ord P (principal (x * y)) = ord P (principal x) + ord P (principal y) := by
  rw [principal, ← Ideal.span_singleton_mul_span_singleton]
  exact ord_mul (pr_ne hx) (pr_ne hy) _

lemma ord_prime_pow {P : Ideal A} (hp : Prime P) (k : ℕ) : ord P (P ^ k) = k := by
  simp [ord, normalizedFactors_of_irreducible_pow hp.irreducible]

variable [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]

def above (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra F[X] A] (p : F[X]) :=
  (normalizedFactors ((principal p).map (algebraMap F[X] A))).toFinset

def weight (p : F[X]) (P : Ideal A) : ℕ :=
  ord (principal p) (Ideal.relNorm F[X] P)

omit [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma prime_above {P : Ideal A} (h : P ∈ above A p) : Prime P :=
  prime_of_normalized_factor _ (Multiset.mem_toFinset.mp h)

omit [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma under_above (hp : goodPrime p) {P : Ideal A} (h : P ∈ above A p) :
    principal p = P.under F[X] := by
  have h' := prime_above h
  have hq := (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).isMaximal (pr_ne hp.1.ne_zero)
  have hh := Ideal.isPrime_of_prime h'
  apply hq.eq_of_le (Ideal.comap_isPrime (algebraMap F[X] A) P).ne_top
  exact Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h)))

lemma above_of_pos (hp : goodPrime p) {P : Ideal A} (hP : Prime P) (h : 0 < weight p P) :
    P ∈ above A p := by
  have hPp := Ideal.isPrime_of_prime hP
  have hu : (P.under F[X]).IsPrime := inferInstance
  have hu' : P.LiesOver (P.under F[X]) := (Ideal.liesOver_iff _ _).mpr rfl
  obtain ⟨k, hk⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime P (P.under F[X])
  have hD := dvd_of_mem_normalizedFactors (ord_pos.mp h)
  rw [hk] at hD
  have hle := Ideal.dvd_iff_le.mp ((pr_prime hp.1.prime).dvd_of_dvd_pow hD)
  have he := (hu.isMaximal (Ideal.under_ne_bot _ hP.ne_zero)).eq_of_le
    (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).ne_top hle
  have hz : (principal p).map (algebraMap F[X] A) ≠ 0 := Ideal.map_ne_bot_of_ne_bot (pr_ne hp.1.ne_zero)
  rw [above, Multiset.mem_toFinset, mem_normalizedFactors_iff hz]
  exact ⟨hP, Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr he.ge)⟩

lemma weighted_factorization (hp : goodPrime p) (I : Ideal A) :
    ord (principal p) (Ideal.relNorm F[X] I) =
      ∑ P ∈ above A p, weight p P * ord P I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp only [map_zero, ord, normalizedFactors_zero, Multiset.count_zero, mul_zero, sum_const_zero]
  | h₂ I h =>
    simp [ord, normalizedFactors_of_isUnit h,
      normalizedFactors_of_isUnit (h.map (Ideal.relNorm F[X]))]
  | h₃ I P hI hP ih =>
    have h1 : Ideal.relNorm F[X] P ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp hP.ne_zero
    have h2 : Ideal.relNorm F[X] I ≠ 0 := mt Ideal.relNorm_eq_bot_iff.mp hI
    rw [map_mul, ord_mul h1 h2, ih]
    simp only [ord_mul hP.ne_zero hI, mul_add, sum_add_distrib]
    congr 1
    by_cases h : P ∈ above A p
    · rw [sum_eq_single_of_mem P h]
      · simp [ord, normalizedFactors_irreducible hP.irreducible, weight]
      · intro Q _ hne
        simp [ord, normalizedFactors_irreducible hP.irreducible, hne]
    · have hz := Nat.eq_zero_of_not_pos (mt (above_of_pos hp hP) h)
      change weight p P = _
      rw [hz, sum_eq_zero]
      intro Q hQ
      have hne : Q ≠ P := by rintro rfl; contradiction
      simp [ord, normalizedFactors_irreducible hP.irreducible, hne]

lemma norm_factorization (hp : goodPrime p) {x : A} (hx : x ≠ 0) :
    ord p (Algebra.norm F[X] x) =
      ∑ P ∈ above A p, weight p P * ord P (principal x) := by
  rw [← weighted_factorization hp, principal, principal, Ideal.relNorm_singleton, Algebra.intNorm_eq_norm]
  exact (ord_pr hp (Algebra.norm_ne_zero_iff.mpr hx)).symm

lemma sum_weights_le (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A] (hp : goodPrime p) :
    ∑ P ∈ above A p, weight p P ≤ finrank F[X] A := by
  have h := weighted_factorization hp ((principal p).map (algebraMap F[X] A))
  rw [Ideal.relNorm_algebraMap, ord_prime_pow (pr_prime hp.1.prime)] at h
  refine le_trans ?_ h.ge
  exact sum_le_sum fun P hP =>
    Nat.le_mul_of_pos_right _ (ord_pos.mpr (Multiset.mem_toFinset.mp hP))

end
end LCResearch



namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra F[X] A]
    [Module.Finite F[X] A] [Module.Free F[X] A]

lemma poly_fin_quot (F : Type) [Field F] [Fintype F] : Ring.HasFiniteQuotients F[X] where
  finiteQuotient {I} hI := by
    have he := I.span_singleton_generator
    have hn : Submodule.IsPrincipal.generator I ≠ 0 := by
      intro h
      rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at he
      exact hI he.symm
    rw [← he]
    have : Module.Finite F (F[X] ⧸ Ideal.span {Submodule.IsPrincipal.generator I}) :=
      PowerBasis.finite (AdjoinRoot.powerBasis hn)
    exact Module.finite_of_finite F

omit [Module.Free F[X] A] in
lemma finite_quot_A (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [IsDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] {I : Ideal A} (h : I ≠ ⊥) :
    Finite (A ⧸ I) := by
  have := poly_fin_quot F
  have := Ring.HasFiniteQuotients.of_module_finite F[X] A
  exact Ring.HasFiniteQuotients.finiteQuotient h

variable [Algebra F A] [IsScalarTower F F[X] A]

def qdeg (F : Type) [Field F] {A : Type} [CommRing A] [Algebra F A] (I : Ideal A) :=
  finrank F (A ⧸ I)

lemma card_A (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [IsDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Algebra F A] {I : Ideal A} (h : I ≠ ⊥) :
    Nat.card (A ⧸ I) = Fintype.card F ^ qdeg F I := by
  have := finite_quot_A F h
  have : Module.Finite F (A ⧸ I) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)]
  rfl

omit [Fintype F] in
lemma qdeg_norm {x : A} (hx : x ≠ 0) :
    qdeg F (principal x) = (Algebra.norm F[X] x).natDegree :=
  finrank_quotient_span_eq_natDegree_norm (Module.Free.chooseBasis F[X] A) hx

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma qdeg_mono {I J : Ideal A} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (hle : I ≤ J) :
    qdeg F J ≤ qdeg F I := by
  have := finite_quot_A F hI
  have h := Nat.card_le_card_of_surjective _ (Ideal.Quotient.factor_surjective hle)
  rw [card_A F hI, card_A F hJ] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

lemma qdeg_le_norm (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A]
    [IsDedekindDomain A] [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] {I : Ideal A} {x : A} (hx : x ≠ 0) (hi : x ∈ I) :
    qdeg F I ≤ (Algebra.norm F[X] x).natDegree := by
  rw [← qdeg_norm hx]
  apply qdeg_mono (pr_ne hx) _ (I.span_singleton_le_iff_mem.mpr hi)
  intro hh
  rw [hh, Ideal.mem_bot] at hi
  contradiction

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma qdeg_pow {P : Ideal A} (hP : Prime P) (k : ℕ) : qdeg F (P ^ k) = k * qdeg F P := by
  have := Ideal.isPrime_of_prime hP
  have hh := cardQuot_pow_of_prime (i := k) (P := P) hP.ne_zero
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply, card_A F (pow_ne_zero k hP.ne_zero),
    card_A F hP.ne_zero, ← pow_mul, mul_comm] at hh
  exact Nat.pow_right_injective Fintype.one_lt_card hh

def baseOnto (F : Type) [Field F] {A : Type} [CommRing A] [Algebra F[X] A] (I : Ideal A) :=
  Function.Surjective (algebraMap F[X] (A ⧸ I))

omit [Module.Free F[X] A] in
lemma residue_size (hp : goodPrime p) {P : Ideal A} (hP : P ∈ above A p) :
    p.natDegree ≤ qdeg F P ∧
      (baseOnto F P → qdeg F P = p.natDegree) ∧
      (¬baseOnto F P → 2 * p.natDegree ≤ qdeg F P) := by
  have hpr := prime_above hP
  have hlie : P.LiesOver (principal p) := (Ideal.liesOver_iff _ _).mpr (under_above hp hP)
  have hmax := (Ideal.isPrime_of_prime (pr_prime hp.1.prime)).isMaximal (pr_ne hp.1.ne_zero)
  have hmaxP := (Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
  let K := F[X] ⧸ principal p
  let E := A ⧸ P
  let _ : Field K := Ideal.Quotient.field (principal p)
  let _ : Field E := Ideal.Quotient.field P
  have : Finite E := finite_quot_A F hpr.ne_zero
  have : Module.Finite K E := Module.Finite.of_finite
  have hm : p.natDegree * finrank K E = qdeg F P := by
    have h := Module.finrank_mul_finrank F K E
    have hk : finrank F K = p.natDegree := finrank_quotient_span_eq_natDegree
    rwa [hk] at h
  have hr : 0 < finrank K E := Module.finrank_pos
  have he : baseOnto F P ↔ finrank K E = 1 := by
    rw [Algebra.finrank_eq_one_iff_bijective_algebraMap]
    refine ⟨fun h => ⟨(algebraMap K E).injective, fun x => ?_⟩, fun h x => ?_⟩
    · obtain ⟨a, ha⟩ := h x
      exact ⟨Ideal.Quotient.mk _ a, ha⟩
    · obtain ⟨a, ha⟩ := h.2 x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨b, ha⟩
  rw [← hm, he]
  exact ⟨Nat.le_mul_of_pos_right _ hr, fun e => by rw [e, mul_one],
    fun h => by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)⟩

end
end LCResearch



namespace LCResearch
open Polynomial Module Filter Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {A : Type} [CommRing A] [Algebra F[X] A] {d : ℕ}

def complexity (b : Basis (Fin d) F[X] A) : ℕ :=
  (univ.sup fun i => univ.sup fun j => univ.sup fun k => (b.repr (b j * b k) i).natDegree) + 1

lemma entry_bound (b : Basis (Fin d) F[X] A) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) (i j : Fin d) :
    (Algebra.leftMulMatrix b x i j).natDegree < r + complexity b := by
  have h₁ (k : Fin d) : (b.repr x k).natDegree ≤ r := by
    by_cases h0 : b.repr x k = 0
    · simp [h0]
    exact ((natDegree_lt_iff_degree_lt h0).mpr (h k)).le
  have h₂ (k : Fin d) : (b.repr (b k * b j) i).natDegree < complexity b := by
    unfold complexity
    exact Nat.lt_succ_of_le (le_sup_of_le (mem_univ i) (le_sup_of_le (mem_univ k)
      (le_sup (f := fun t => (b.repr (b k * b t) i).natDegree) (mem_univ j))))
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  conv_lhs => rw [← b.sum_repr x]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, Finsupp.finsetSum_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hp : 0 < r + complexity b := by unfold complexity; omega
  apply lt_of_le_of_lt _ (Nat.sub_one_lt (Nat.ne_of_gt hp))
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le.trans (Nat.le_sub_one_of_lt (Nat.add_lt_add_of_le_of_lt (h₁ k) (h₂ k)))

lemma det_upper (M : Matrix (Fin d) (Fin d) F[X]) (k : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ k) : M.det.natDegree ≤ d * k := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simpa using sum_le_sum (s := (univ : Finset (Fin d))) (fun i _ => h (σ i) i)

lemma det_exact (M : Matrix (Fin d) (Fin d) F[X]) (k : ℕ) (hk : 0 < k)
    (h : ∀ i j, (M i j).natDegree ≤ k) (hd : ∀ i, (M i i).natDegree = k)
    (hlt : ∀ i j, i ≠ j → (M i j).natDegree < k) (hpos : 0 < d) :
    M.det.natDegree = d * k := by
  rw [Matrix.det_apply', ← add_sum_erase _ _ (mem_univ (1 : Equiv.Perm (Fin d)))]
  have h0 (i : Fin d) : M i i ≠ 0 := by
    intro h
    have := hd i
    rw [h, natDegree_zero] at this
    omega
  have hx : (∏ i, M i i).natDegree = d * k := by
    rw [natDegree_prod _ _ (fun i _ => h0 i)]
    simp [hd]
  simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
  rw [natDegree_add_eq_left_of_natDegree_lt, hx]
  rw [hx]
  have hp := Nat.mul_pos hpos hk
  apply lt_of_le_of_lt _ (Nat.sub_one_lt (Nat.ne_of_gt hp))
  apply natDegree_sum_le_of_forall_le
  intro σ hσ
  have ht := (mem_erase.mp hσ).1
  have he : ∃ i, σ i ≠ i := by
    by_contra! hn
    exact ht (Equiv.ext hn)
  obtain ⟨i, hi⟩ := he
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans (Nat.le_sub_one_of_lt ?_)
  have hr := sum_lt_sum (s := (univ : Finset (Fin d))) (fun j _ => h (σ j) j)
    ⟨i, mem_univ _, hlt _ _ hi⟩
  simpa using hr

def offset (b : Basis (Fin d) F[X] A) (r : ℕ) : A :=
  algebraMap F[X] A (X ^ (r + complexity b))

lemma norm_upper (b : Basis (Fin d) F[X] A) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) :
    (Algebra.norm F[X] x).natDegree ≤ d * (r + complexity b) := by
  rw [Algebra.norm_eq_matrix_det b]
  exact det_upper _ _ fun i j => (entry_bound b h i j).le

set_option maxHeartbeats 500000 in
lemma norm_offset (b : Basis (Fin d) F[X] A) (hd : 0 < d) {r : ℕ} {x : A}
    (h : ∀ i, (b.repr x i).degree < r) :
    (Algebra.norm F[X] (offset b r + x)).natDegree = d * (r + complexity b) := by
  rw [Algebra.norm_eq_matrix_det b, offset, map_add, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
  refine det_exact _ _ (by unfold complexity; omega) ?_ ?_ ?_ hd
  · intro i j
    rw [Matrix.add_apply, Matrix.diagonal_apply]
    split
    · exact (natDegree_add_le _ _).trans (max_le (by simp) (entry_bound b h _ _).le)
    · simpa using (entry_bound b h i j).le
  · intro i
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq, natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow _
    · change (Algebra.leftMulMatrix b x i i).natDegree < ((X : F[X]) ^ (r + complexity b)).natDegree
      rw [natDegree_X_pow]
      exact entry_bound b h i i
  · intro i j hne
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add]
    exact entry_bound b h i j

end
end LCResearch



namespace LCResearch
open Module Polynomial Filter Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {B : Type} [CommRing B]
    [Algebra F[X] B] [Algebra F B] [IsScalarTower F F[X] B]
    {d r t : ℕ}

def ball (b : Basis (Fin d) F[X] B) (n : ℕ) : Finset B :=
  (Fintype.piFinset fun _ : Fin d => box F n).image b.equivFun.symm

omit [Algebra F B] [IsScalarTower F F[X] B] in
lemma mem_ball {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ ball b n ↔ ∀ i, (b.repr x i).degree < n := by
  rw [ball, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩ i
    have he := b.equivFun.apply_symm_apply v
    rw [Basis.equivFun_apply] at he
    rw [congrFun he i]
    exact mem_box.mp (Fintype.mem_piFinset.mp hv i)
  · intro h
    exact ⟨b.equivFun x, Fintype.mem_piFinset.mpr (fun i => mem_box.mpr (h i)),
      b.equivFun.symm_apply_apply x⟩

omit [Algebra F B] [IsScalarTower F F[X] B] in
lemma card_ball (b : Basis (Fin d) F[X] B) (n : ℕ) :
    (ball b n).card = Fintype.card F ^ (d * n) := by
  rw [ball, card_image_of_injective _ b.equivFun.symm.injective, Fintype.card_piFinset]
  simp [card_box, ← pow_mul, mul_comm]

def window (b : Basis (Fin d) F[X] B) (n : ℕ) : Submodule F B where
  carrier := {x | ∀ i, (b.repr x i).degree < n}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by
    rw [map_add, Finsupp.add_apply]
    exact (degree_add_le _ _).trans_lt (max_lt (hx i) (hy i))
  smul_mem' c x hx i := by
    rw [← IsScalarTower.algebraMap_smul F[X] c x, map_smul, Finsupp.smul_apply,
      smul_eq_mul, Polynomial.algebraMap_eq]
    exact (degree_mul_le_of_le degree_C_le le_rfl).trans_lt (by rw [zero_add]; exact hx i)

omit [Fintype F] in
lemma mem_window {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ window b n ↔ ∀ i, (b.repr x i).degree < n := Iff.rfl

lemma ball_window {b : Basis (Fin d) F[X] B} {n : ℕ} {x : B} :
    x ∈ ball b n ↔ x ∈ window b n := mem_ball

lemma finite_window (b : Basis (Fin d) F[X] B) (n : ℕ) :
    Finite (window b n) := by
  apply Set.finite_coe_iff.mpr
  exact (ball b n).finite_toSet.subset (fun _ hx => ball_window.mpr hx)

lemma rank_window (b : Basis (Fin d) F[X] B) (n : ℕ) :
    finrank F (window b n) = d * n := by
  have := finite_window b n
  have : Module.Finite F (window b n) := Module.Finite.of_finite
  have he : (↑(ball b n) : Set B) = (window b n : Set B) := Set.ext fun _ => ball_window
  have hh : Nat.card (window b n) = Fintype.card F ^ (d * n) := by
    change Nat.card (↥(window b n : Set B)) = _
    rw [← he, Nat.card_coe_set_eq, Set.ncard_coe_finset, card_ball]
  rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)] at hh
  exact Nat.pow_right_injective Fintype.one_lt_card hh

omit [Fintype F] in
lemma window_le (b : Basis (Fin d) F[X] B) (h : t ≤ r) : window b t ≤ window b r :=
  fun _ hx i => (hx i).trans_le (WithBot.coe_le_coe.mpr h)

omit [Fintype F] in
lemma X_window {b : Basis (Fin d) F[X] B} {x : B} (hx : x ∈ window b r) :
    (X : F[X]) • x ∈ window b (r+1) := by
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, degree_mul_X]
  have hh : (b.repr x i).degree < ↑r := hx i
  simpa using WithBot.add_lt_add_right (show (1 : WithBot ℕ) ≠ ⊥ from by simp) hh

variable {E : Type} [AddCommGroup E] [Module F E] [Module F[X] E]
    [IsScalarTower F F[X] E]

def proj (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) :=
  (φ.restrictScalars F).domRestrict (window b r)

omit [Fintype F] in
lemma proj_range {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] E} {y : E} :
    y ∈ LinearMap.range (proj b φ r) ↔ ∃ x ∈ window b r, φ x = y := by
  rw [LinearMap.mem_range]
  exact ⟨fun ⟨x,h⟩ => ⟨x, x.property, h⟩, fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩

omit [Fintype F] in
lemma proj_mono (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (h : t ≤ r) :
    LinearMap.range (proj b φ t) ≤ LinearMap.range (proj b φ r) := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := proj_range.mp hy
  exact proj_range.mpr ⟨x, window_le b h hx, hxy⟩

omit [Fintype F] in
lemma proj_growth (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E)
    (hs : Function.Surjective φ) (hr : 0 < r)
    (hne : LinearMap.range (proj b φ r) ≠ ⊤) :
    LinearMap.range (proj b φ r) < LinearMap.range (proj b φ (r+1)) := by
  refine lt_of_le_not_ge (proj_mono b φ (Nat.le_succ _)) ?_
  intro h
  let W := LinearMap.range (proj b φ r)
  have hw (y : E) (hy : y ∈ W) : (X : F[X]) • y ∈ W := by
    obtain ⟨x,hx,rfl⟩ := proj_range.mp hy
    rw [← map_smul]
    exact h (proj_range.mpr ⟨_, X_window hx, rfl⟩)
  have hpow (i : Fin d) (n : ℕ) : (X : F[X]) ^ n • φ (b i) ∈ W := by
    induction n with
    | zero =>
      rw [pow_zero, one_smul]
      refine proj_range.mpr ⟨b i, ?_, rfl⟩
      intro j
      rw [Basis.repr_self_apply]
      split <;> simp [hr]
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hw _ ih
  apply hne
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := hs y
  rw [← b.sum_repr x, map_sum]
  refine W.sum_mem ?_
  intro i _
  rw [map_smul, (b.repr x i).as_sum_range_C_mul_X_pow, Finset.sum_smul]
  apply W.sum_mem
  intro n _
  rw [mul_smul, ← Polynomial.algebraMap_eq, IsScalarTower.algebraMap_smul]
  exact W.smul_mem _ (hpow i n)

lemma rank_proj_le (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) :
    finrank F (LinearMap.range (proj b φ r)) ≤ d * r := by
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  rw [← rank_window b r]
  exact LinearMap.finrank_range_le _

lemma rank_proj_lower (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    {m C : ℕ} (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → m ≤ d * t + C)
    (r : ℕ) :
    min m (d * r) ≤ finrank F (LinearMap.range (proj b φ r)) + (C + d) := by
  by_cases hm : m ≤ C
  · omega
  let t := min r ((m - C - 1) / d)
  have ht : t ≤ r := min_le_left .. 
  have ht' : d * t + C < m := by
    have h1 := (Nat.mul_le_mul_left d (min_le_right r ((m-C-1)/d))).trans
      (Nat.mul_div_le (m-C-1) d)
    unfold t; omega
  have ht'' : min m (d * r) ≤ d * t + (C + d) := by
    have hg := Nat.mod_lt (m-C-1) hd
    have hn := Nat.mod_add_div (m-C-1) d
    unfold t
    rcases le_total r ((m-C-1)/d) with hl|hl
    · rw [min_eq_left hl]
      omega
    · rw [min_eq_right hl]
      omega
  have hi : Function.Injective (proj b φ t) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    exact (not_le.mpr ht') (h t x (ball_window.mpr x.property) hx
      (fun hh => hn (Subtype.ext hh)))
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  have he := Submodule.finrank_mono (proj_mono b φ ht)
  rw [LinearMap.finrank_range_of_inj hi, rank_window] at he
  omega

lemma sat_proj (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    [Module.Finite F E] (hs : Function.Surjective φ) {C : ℕ}
    (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → finrank F E ≤ d * t + C)
    (hr : finrank F E + d * (C + d + 1) ≤ d * r) :
    LinearMap.range (proj b φ r) = ⊤ := by
  let t := r - (C + d)
  have ht : 0 < t := by
    have ht' : d * (C + d + 1) ≤ d * r := by omega
    have := Nat.le_of_mul_le_mul_left ht' hd
    unfold t; omega
  have htr : t + (C+d) = r := by unfold t at ht ⊢; omega
  have hm : finrank F E ≤ d * t := by
    unfold t
    rw [Nat.mul_sub]
    rw [Nat.mul_add _ (C+d) 1, mul_one] at hr
    omega
  by_contra hne
  have hg (k : ℕ) (hk : t + k ≤ r) :
      finrank F (LinearMap.range (proj b φ t)) + k ≤
        finrank F (LinearMap.range (proj b φ (t+k))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : LinearMap.range (proj b φ (t+k)) ≠ ⊤ := by
        intro e
        exact hne (top_unique (e ▸ proj_mono b φ (show t+k ≤ r by omega)))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt (proj_growth b φ hs (by omega) hh)))
  have h0 := rank_proj_lower b hd φ h t
  rw [min_eq_left hm] at h0
  have h1 := hg (C+d) htr.le
  rw [htr] at h1
  exact hne (Submodule.eq_top_of_finrank_eq ((Submodule.finrank_le _).antisymm (h0.trans h1)))

def preimages (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) (r : ℕ) (y : E) :=
  (ball b r).filter (fun x => φ x = y)

lemma card_preimages (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] E) {y : E}
    (hy : y ∈ LinearMap.range (proj b φ r)) :
    (preimages b φ r y).card =
      Fintype.card F ^ (d * r - finrank F (LinearMap.range (proj b φ r))) := by
  have := finite_window b r
  have : Module.Finite F (window b r) := Module.Finite.of_finite
  obtain ⟨x,hx,rfl⟩ := proj_range.mp hy
  let e : (preimages b φ r (φ x)) ≃ (LinearMap.ker (proj b φ r)) := {
    toFun := fun u => ⟨⟨u.val - x, (window b r).sub_mem
      (ball_window.mp (mem_filter.mp u.property).1) hx⟩,
      by
        change φ (u.val - x) = 0
        rw [map_sub, (mem_filter.mp u.property).2, sub_self]⟩
    invFun := fun v => ⟨v.val.val + x, mem_filter.mpr ⟨ball_window.mpr
      ((window b r).add_mem v.val.property hx), by
        have he : φ v.val.val = 0 := v.property
        rw [map_add, he, zero_add]⟩⟩
    left_inv := by intro u; exact Subtype.ext (sub_add_cancel ..)
    right_inv := by intro v; exact Subtype.ext (Subtype.ext (add_sub_cancel_right ..))
  }
  have he := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := ↥(preimages b φ r (φ x))), Fintype.card_coe,
    Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card (α := F)] at he
  have hk := (proj b φ r).finrank_range_add_finrank_ker
  rw [rank_window] at hk
  rwa [← hk, Nat.add_sub_cancel_left]

lemma preimages_upper (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    {m C : ℕ} (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → m ≤ d * t + C)
    (r : ℕ) (y : E) :
    (preimages b φ r y).card ≤ Fintype.card F ^ (C + d) * Fintype.card F ^ (d * r - m) := by
  by_cases hy : y ∈ LinearMap.range (proj b φ r)
  · rw [card_preimages _ _ hy, ← pow_add]
    have hr := rank_proj_lower b hd φ h r
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · rw [show preimages b φ r y = ∅ by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hy (proj_range.mpr ⟨x, ball_window.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)]
    simp

lemma preimages_exact (b : Basis (Fin d) F[X] B) (hd : 0 < d) (φ : B →ₗ[F[X]] E)
    [Module.Finite F E] (hs : Function.Surjective φ) {C : ℕ}
    (h : ∀ t x, x ∈ ball b t → φ x = 0 → x ≠ 0 → finrank F E ≤ d * t + C)
    (hr : finrank F E + d * (C + d + 1) ≤ d * r) (y : E) :
    (preimages b φ r y).card = Fintype.card F ^ (d * r - finrank F E) := by
  have he := sat_proj b hd φ hs h hr
  rw [card_preimages _ _ (show y ∈ LinearMap.range (proj b φ r) by simp [he]), he,
    finrank_top]

end
end LCResearch



namespace LCResearch
open Finset
open scoped Classical
noncomputable section

def Close (x y t : ℕ) : Prop := x ≤ y + t ∧ y ≤ x + t

lemma Close.symm {x y t : ℕ} (h : Close x y t) : Close y x t := ⟨h.2,h.1⟩

lemma Close.trans {x y z s t : ℕ} (h : Close x y s) (g : Close y z t) :
    Close x z (s+t) := by unfold Close at *; omega

lemma Close.mono {x y s t : ℕ} (h : Close x y s) (hle : s ≤ t) :
    Close x y t := by unfold Close at *; omega

lemma Close.mul {x y t : ℕ} (h : Close x y t) (a : ℕ) :
    Close (a*x) (a*y) (a*t) := by
  exact ⟨by rw [← mul_add]; exact Nat.mul_le_mul_left _ h.1,
    by rw [← mul_add]; exact Nat.mul_le_mul_left _ h.2⟩

lemma close_sum {ι : Type} {s : Finset ι} {f g h : ι → ℕ}
    (hc : ∀ i ∈ s, Close (f i) (g i) (h i)) :
    Close (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, h i) := by
  constructor
  · rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (hc i hi).1
  · rw [← sum_add_distrib]
    exact sum_le_sum fun i hi => (hc i hi).2

lemma sum_pow_sub_bound {q : ℕ} (hq : 1 < q) (n k : ℕ) :
    ∑ i ∈ range k, q ^ (n-i) ≤ q ^ (n+1) + k := by
  have ht : ∑ i ∈ range k, q ^ (n-i) ≤ ∑ i ∈ range (n+1), q ^ (n-i) + k := by
    rcases le_total k (n+1) with h|h
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _)).trans
        (Nat.le_add_right _ _)
    · rw [← sum_sdiff (range_mono h), add_comm (∑ i ∈ range k \ range (n+1), q ^ (n-i))]
      apply Nat.add_le_add_left
      have he (i : ℕ) (hi : i ∈ range k \ range (n+1)) : q ^ (n-i) = 1 := by
        have hh : ¬i < n+1 := mt mem_range.mpr (mem_sdiff.mp hi).2
        rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      rw [sum_congr rfl he, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card sdiff_subset).trans_eq (card_range k)
  apply ht.trans
  apply Nat.add_le_add_right
  have hu := sum_range_reflect (fun i => q ^ i) (n+1)
  simp only [Nat.add_sub_cancel] at hu
  rw [hu, Nat.geomSum_eq hq]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

lemma tail_bound {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (n : ℕ) :
    ∑ i ∈ range (n/m+1), q ^ (n-(2*m+i)) ≤ (q+4) * q ^ (n-2*m) := by
  simp_rw [← Nat.sub_sub]
  refine (sum_pow_sub_bound hq _ _).trans ?_
  rw [add_mul, pow_succ']
  apply Nat.add_le_add_left
  have ha : n / m + 1 ≤ (n-2*m)+3 := by
    have hh := Nat.div_mul_le_self n m
    by_cases h : n/m ≤ 2
    · omega
    have hc := Nat.le_mul_of_pos_right (n/m-2) hm
    rw [Nat.sub_mul] at hc
    omega
  have he : n - 2*m < q ^ (n-2*m) := Nat.lt_pow_self hq
  omega

lemma valuation_point {v D k : ℕ} (hD : 0 < D) (hv : v ≤ D * k) :
    v ≤ (if 0 < v then 1 else 0) + D * ∑ i ∈ range k, if 2 + D*i ≤ v then 1 else 0 := by
  by_cases hz : v = 0
  · simp [hz]
  rw [if_pos (Nat.pos_of_ne_zero hz)]
  by_cases hv1 : v = 1
  · omega
  let t := (v-2)/D+1
  have ht : t ≤ k := by
    unfold t
    rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hD, mul_comm]
    omega
  have he : t ≤ ∑ i ∈ range k, if 2 + D*i ≤ v then 1 else 0 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono ht)
      (fun _ _ _ => Nat.zero_le _))
    have hi (i : ℕ) (h : i ∈ range t) : (if 2 + D*i ≤ v then 1 else 0) = 1 := by
      have h' : i ≤ (v-2)/D := Nat.le_of_lt_succ (mem_range.mp h)
      have h'' := (Nat.le_div_iff_mul_le hD).mp h'
      rw [mul_comm] at h''
      rw [if_pos (by omega)]
    simp [sum_congr rfl hi]
  have hh := Nat.mul_le_mul_left D he
  unfold t at hh
  rw [Nat.mul_add, mul_one] at hh
  have hm := Nat.mod_lt (v-2) hD
  have hm' := Nat.mod_add_div (v-2) D
  omega

lemma valuation_sum {q m n D C : ℕ} (hq : 1 < q) (hm : 0 < m) (hD : 0 < D)
    {ι : Type} (s : Finset ι) (v : ι → ℕ) (hv : ∀ x ∈ s, v x ≤ D * (n/m+1))
    (hcount : ∀ i : ℕ, (s.filter (fun x => 2 + D*i ≤ v x)).card ≤
      C * q ^ (n-(2*m+i))) :
    Close (∑ x ∈ s, v x) (s.filter (fun x => 0 < v x)).card
      (D * C * (q+4) * q ^ (n-2*m)) := by
  constructor
  · refine (sum_le_sum (fun x hx => valuation_point hD (hv x hx))).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_comm (s := s), ← sum_filter, sum_const,
      smul_eq_mul, mul_one]
    apply Nat.add_le_add_left
    rw [mul_assoc D C, mul_assoc]
    apply Nat.mul_le_mul_left
    have h1 := sum_le_sum (s := range (n/m+1)) (fun i _ => hcount i)
    rw [← mul_sum] at h1
    simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact h1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left C (tail_bound hq hm n))
  · apply le_trans _ (Nat.le_add_right _ _)
    rw [card_eq_sum_ones]
    exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))

end
end LCResearch



namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid Module
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {B : Type} [CommRing B] [Algebra F[X] B]
    [Algebra F B] [IsScalarTower F F[X] B] {d : ℕ}

def reduce (φ : B →ₗ[F[X]] A) (I : Ideal A) : B →ₗ[F[X]] (A ⧸ I) :=
  (Ideal.Quotient.mkₐ F[X] I).toLinearMap.comp φ

def multHits (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (r : ℕ) (P : Ideal A) (k : ℕ) :=
  ((ball b r).filter fun x => φ x + u ∈ P ^ k).card

def residueMain (F : Type) [Field F] [Fintype F] {A : Type} [CommRing A] [Algebra F[X] A]
    (P : Ideal A) (n m : ℕ) :=
  if baseOnto F P then Fintype.card F ^ (n-m) else 0

def conditions (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (C D : ℕ) (p : F[X]) (P : Ideal A) : Prop :=
  (C < p.natDegree → baseOnto F P → Function.Surjective (reduce φ P)) ∧
  (∀ (k : ℕ), 0 < k → ∀ x : B, φ x + u ∈ P ^ k →
    ∀ t y, y ∈ ball b t → y ≠ 0 → φ y ∈ P ^ k →
      p.natDegree ≤ d*t+C ∧
      (¬baseOnto F P → 2*p.natDegree ≤ d*t+C) ∧
      (∀ i, 2+D*i ≤ k → 2*p.natDegree+i ≤ d*t+C))

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
  [Algebra F A] [IsScalarTower F F[X] A] [Algebra F B] [IsScalarTower F F[X] B]
  [Fintype F] in
lemma reduce_zero {φ : B →ₗ[F[X]] A} {I : Ideal A} {y : B} :
    reduce φ I y = 0 ↔ φ y ∈ I := Ideal.Quotient.eq_zero_iff_mem

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
  [Algebra F A] [IsScalarTower F F[X] A] [Algebra F B] [IsScalarTower F F[X] B] in
lemma hits_eq (b : Basis (Fin d) F[X] B) (φ : B →ₗ[F[X]] A)
    (u : A) (r : ℕ) (P : Ideal A) (k : ℕ) :
    multHits b φ u r P k =
      (preimages b (reduce φ (P^k)) r (-(Ideal.Quotient.mk (P^k) u))).card := by
  unfold multHits preimages
  congr 1
  apply filter_congr
  intro x _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, eq_neg_iff_add_eq_zero]
  rfl

variable {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] A} {u : A} {P : Ideal A}
    {r C D : ℕ}

omit [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A] in
lemma hits_upper (hd : 0 < d) (k m : ℕ)
    (hh : ∀ x, φ x + u ∈ P ^ k → ∀ t y, y ∈ ball b t → y ≠ 0 →
      φ y ∈ P ^ k → m ≤ d*t+C) :
    multHits b φ u r P k ≤ Fintype.card F ^ (C+d) * Fintype.card F ^ (d*r-m) := by
  by_cases hx : ∃ x, φ x + u ∈ P ^ k
  · obtain ⟨x,hx⟩ := hx
    rw [hits_eq]
    exact preimages_upper b hd _ (fun t y hy hy0 hne => hh x hx t y hy hne
      (reduce_zero.mp hy0)) _ _
  · have h0 : (ball b r).filter (fun x => φ x + u ∈ P ^ k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x h => hx ⟨x, (mem_filter.mp h).2⟩)
    rw [multHits, h0, card_empty]; exact Nat.zero_le _

def gap (d C : ℕ) := d * (C+d+1)
def firstCost (d C : ℕ) := C+d + (2*C + gap d C)

omit [Module.Free F[X] A] in
lemma first_compare (hd : 0 < d) (hp : goodPrime p) (hP : P ∈ above A p)
    (hc : conditions b φ u C D p P) (r : ℕ) :
    Close (multHits b φ u r P 1) (residueMain F P (d*r) p.natDegree)
      (Fintype.card F ^ firstCost d C * Fintype.card F ^ (d*r-2*p.natDegree)) := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hcost : C+d ≤ firstCost d C := by unfold firstCost; omega
  by_cases ho : baseOnto F P
  · rw [residueMain, if_pos ho]
    by_cases he : C < p.natDegree ∧ p.natDegree + gap d C ≤ d*r
    · have hs := hc.1 he.1 ho
      have hr := (residue_size hp hP).2.1 ho
      have hh : finrank F (A ⧸ P) = p.natDegree := hr
      have := finite_quot_A F (I := P) (prime_above hP).ne_zero
      have : Module.Finite F (A ⧸ P) := Module.Finite.of_finite
      obtain ⟨x,hx⟩ := hs (-(Ideal.Quotient.mk P u))
      have ha : φ x + u ∈ P ^ 1 := by
        rw [pow_one, ← Ideal.Quotient.eq_zero_iff_mem, map_add]
        exact eq_neg_iff_add_eq_zero.mp hx
      have hb (t : ℕ) (y : B) (hy : y ∈ ball b t) (hz : reduce φ P y = 0) (hne : y ≠ 0) :
          finrank F (A ⧸ P) ≤ d*t+C := by
        rw [hh]
        exact (hc.2 1 (by decide) x ha t y hy hne
          (by rw [pow_one]; exact reduce_zero.mp hz)).1
      rw [hits_eq, pow_one, preimages_exact b hd _ hs hb (by rw [hh]; exact he.2), hh]
      exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · have hmain : d*r - p.natDegree ≤ 2*C + gap d C + (d*r-2*p.natDegree) := by omega
      have h1 := hits_upper (r := r) (P := P) (φ := φ) (u := u) (b := b) (C := C)
        hd 1 p.natDegree (fun x hx t y hy hne h => (hc.2 1 (by decide) x hx t y hy hne h).1)
      rw [← pow_add]
      rw [← pow_add] at h1
      unfold firstCost
      exact ⟨(h1.trans (Nat.pow_le_pow_right hq (by omega))).trans (Nat.le_add_left _ _),
        (Nat.pow_le_pow_right hq (by omega)).trans (Nat.le_add_left _ _)⟩
  · rw [residueMain, if_neg ho, Close, zero_add]
    refine ⟨?_, Nat.zero_le _⟩
    have h1 := hits_upper (r := r) (P := P) (φ := φ) (u := u) (b := b) (C := C)
      hd 1 (2*p.natDegree) (fun x hx t y hy hne h =>
        (hc.2 1 (by decide) x hx t y hy hne h).2.1 ho)
    exact h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hcost))

def errorFactor (q d C D : ℕ) :=
  D * q ^ (C+d) * (q+4) + q ^ firstCost d C

lemma ord_compare (hd : 0 < d) (hD : 0 < D) (hp : goodPrime p) (hP : P ∈ above A p)
    (hc : conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r)) :
    Close (∑ x ∈ ball b r, ord P (principal (φ x + u))) (residueMain F P (d*r) p.natDegree)
      (errorFactor (Fintype.card F) d C D * Fintype.card F ^ (d*r-2*p.natDegree)) := by
  let v (x : B) := ord P (principal (φ x + u))
  have hp0 := hp.1.natDegree_pos
  have hpr := prime_above hP
  have he (k : ℕ) :
      ((ball b r).filter (fun x => k ≤ v x)).card = multHits b φ u r P k := by
    unfold multHits
    congr 1
    exact filter_congr (fun x hx => ord_pr_iff hpr (hz x hx))
  have hv (x : B) (hx : x ∈ ball b r) : v x ≤ D * (d*r/p.natDegree+1) := by
    have h1 : v x * p.natDegree ≤ D * (d*r) := by
      refine le_trans ?_ ((qdeg_le_norm F (hz x hx) ((ord_pr_iff hpr
        (hz x hx) (k := v x)).mp le_rfl)).trans (hdeg x hx))
      rw [qdeg_pow hpr]
      exact Nat.mul_le_mul_left _ (residue_size hp hP).1
    have ht : d*r < (d*r/p.natDegree + 1) * p.natDegree :=
      (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self _)
    apply Nat.le_of_mul_le_mul_right _ hp0
    rw [mul_assoc D]
    exact h1.trans (Nat.mul_le_mul_left D ht.le)
  have hcount (i : ℕ) : ((ball b r).filter (fun x => 2+D*i ≤ v x)).card ≤
      Fintype.card F ^ (C+d) * Fintype.card F ^ (d*r-(2*p.natDegree+i)) := by
    rw [he]
    exact hits_upper hd _ _ (fun x hx t y hy hne h =>
      (hc.2 _ (by omega) x hx t y hy hne h).2.2 i le_rfl)
  have h1 := valuation_sum Fintype.one_lt_card hp0 hD (ball b r) v hv hcount
  have ha : ((ball b r).filter fun x => 0 < v x).card = multHits b φ u r P 1 := he 1
  rw [ha] at h1
  rw [errorFactor, add_mul]
  exact h1.trans (first_compare hd hp hP hc r)

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {B : Type} [CommRing B] [Algebra F[X] B]
    [Algebra F B] [IsScalarTower F F[X] B] {d r C D n K G : ℕ}

lemma ps_convolution (F : Type) [Field F] [Fintype F] (K : ℕ) :
    ∑ p ∈ ps F K, p.natDegree * Fintype.card F ^ (K-2*p.natDegree) ≤
      (2*Fintype.card F+1) * Fintype.card F ^ K := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  rw [sum_ps_eq]
  have h (i : ℕ) (hi : i ∈ range (K+1)) :
      ∑ p ∈ pdeg F i, p.natDegree * q ^ (K-2*p.natDegree) ≤ q ^ (K-i) + q ^ i := by
    have he : ∑ p ∈ pdeg F i, p.natDegree * q ^ (K-2*p.natDegree) =
        (∑ p ∈ pdeg F i, p.natDegree) * q ^ (K-2*i) := by
      rw [sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_pdeg.mp hp).2]
    rw [he]
    refine (Nat.mul_le_mul_right _ (pdeg_bound F i)).trans ?_
    change q ^ i * q ^ (K-2*i) ≤ _
    rw [← pow_add]
    by_cases hh : 2*i ≤ K
    · rw [show i + (K - 2*i) = K-i by omega]
      exact Nat.le_add_right .. 
    · rw [Nat.sub_eq_zero_of_le (by omega), add_zero]
      exact Nat.le_add_left ..
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  have ht := sum_pow_sub_bound hq K (K+1)
  have ht' : ∑ i ∈ range (K+1), q ^ i ≤ q ^ (K+1) := by
    rw [Nat.geomSum_eq hq]
    exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  change _ ≤ (2*q+1)*q^K
  have hk : K < q ^ K := Nat.lt_pow_self hq
  rw [pow_succ'] at ht ht'
  rw [add_mul, one_mul, mul_assoc]
  omega

lemma close_rescale {q n m K G E x : ℕ} (hq : 1 < q) (hn : n ≤ K) (hg : K ≤ n+G)
    (P : Prop) [Decidable P]
    (h : Close x (if P then q ^ (n-m) else 0) (E*q^(n-2*m))) :
    Close (q ^ (K-n) * x) (if P then q ^ (K-m) else 0)
      ((E+1)*q^G*q^(K-2*m)) := by
  have hp := hq.trans' (show 0 < 1 from by decide)
  have he := h.mul (q ^ (K-n))
  have hw : q ^ (K-n) * (E*q^(n-2*m)) ≤ E*q^G*q^(K-2*m) := by
    rw [← mul_assoc, mul_comm _ E]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega)))
      (Nat.pow_le_pow_right hp (by omega))
  have ha : Close (q ^ (K-n) * (if P then q^(n-m) else 0)) (if P then q ^ (K-m) else 0)
      (q^G*q^(K-2*m)) := by
    split
    · rw [← pow_add]
      by_cases hm : m ≤ n
      · rw [show K-n+(n-m)=K-m by omega]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · rw [← pow_add]
        exact ⟨(Nat.pow_le_pow_right hp (by omega)).trans (Nat.le_add_left _ _),
          (Nat.pow_le_pow_right hp (by omega)).trans (Nat.le_add_left _ _)⟩
    · simp [Close]
  exact ((he.mono hw).trans ha).mono (by ring_nf; omega)

def expectedPrime (A : Type) [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] (K : ℕ) (p : F[X]) :=
  ∑ P ∈ above A p, weight p P * residueMain F P K p.natDegree

def expected (F A : Type) [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A] (K : ℕ) :=
  ∑ p ∈ ps F K, p.natDegree * expectedPrime A K p

def cost (F A : Type) [Field F] [Fintype F] [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] (d C D G : ℕ) :=
  finrank F[X] A * ((errorFactor (Fintype.card F) d C D+1) * Fintype.card F ^ G)

variable {b : Basis (Fin d) F[X] B} {φ : B →ₗ[F[X]] A} {u : A}

lemma prime_comparison (hd : 0 < d) (hD : 0 < D) (hp : goodPrime p)
    (hc : ∀ P ∈ above A p, conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r))
    (hn : d*r ≤ K) (hg : K ≤ d*r+G) :
    Close (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u)))
      (expectedPrime A K p) (cost F A d C D G * Fintype.card F ^ (K-2*p.natDegree)) := by
  let q := Fintype.card F
  let E := errorFactor q d C D
  have hl (P : Ideal A) (hP : P ∈ above A p) :=
    (close_rescale Fintype.one_lt_card hn hg (baseOnto F P)
      (ord_compare hd hD hp hP (hc P hP) hz hdeg)).mul (weight p P)
  have h := close_sum hl
  have ha : q ^ (K-d*r) * (∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u))) =
      ∑ P ∈ above A p, weight p P * (q ^ (K-d*r) *
        ∑ x ∈ ball b r, ord P (principal (φ x + u))) := by
    rw [sum_congr rfl (fun x hx => norm_factorization hp (hz x hx)), sum_comm, mul_sum]
    exact sum_congr rfl fun P _ => by rw [← mul_sum]; ring
  rw [ha]
  apply h.mono
  rw [← sum_mul]
  refine (Nat.mul_le_mul_right _ (sum_weights_le A hp)).trans_eq ?_
  unfold cost
  ring

lemma family_comparison (hd : 0 < d) (hD : 0 < D)
    (hc : ∀ p : F[X], goodPrime p → ∀ P ∈ above A p, conditions b φ u C D p P)
    (hz : ∀ x ∈ ball b r, φ x + u ≠ 0)
    (hdeg : ∀ x ∈ ball b r, (Algebra.norm F[X] (φ x + u)).natDegree ≤ D * (d*r))
    (hn : d*r ≤ K) (hg : K ≤ d*r+G) :
    Close (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, small K (Algebra.norm F[X] (φ x + u)))
      (expected F A K) (cost F A d C D G * (2*Fintype.card F+1) * Fintype.card F ^ K) := by
  have hl (p : F[X]) (hp : p ∈ ps F K) :=
    (prime_comparison hd hD (mem_ps.mp hp).1 (hc p (mem_ps.mp hp).1) hz hdeg hn hg).mul
      p.natDegree
  have h := close_sum hl
  unfold small
  rw [sum_comm, mul_sum]
  have he (p : F[X]) (_ : p ∈ ps F K) :
      Fintype.card F ^ (K-d*r) * (∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u)) * p.natDegree) =
      p.natDegree * (Fintype.card F ^ (K-d*r) * ∑ x ∈ ball b r, ord p (Algebra.norm F[X] (φ x + u))) := by
    rw [← sum_mul]; ring
  rw [sum_congr rfl he]
  apply h.mono
  rw [mul_assoc (cost F A d C D G)]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (ps_convolution F K))
  rw [mul_sum]
  exact sum_le_sum fun p hp => le_of_eq (by ring)

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F]
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {d r K : ℕ}

lemma full_conditions (b : Basis (Fin d) F[X] A) (u : A) (p : F[X]) (hp : goodPrime p)
    (P : Ideal A) (hP : P ∈ above A p) :
    conditions b LinearMap.id u (d * complexity b) 2 p P := by
  constructor
  · intro _ _
    exact Ideal.Quotient.mk_surjective
  intro k hk _ _ t y hy hy0 he
  have hi := qdeg_le_norm F hy0 (show y ∈ P^k from he)
  rw [qdeg_pow (prime_above hP)] at hi
  have h := hi.trans (norm_upper b (mem_ball.mp hy))
  rw [mul_add] at h
  obtain ⟨h1,_,h2⟩ := residue_size hp hP
  refine ⟨h1.trans ((Nat.le_mul_of_pos_left _ hk).trans h),
    fun ha => (h2 ha).trans ((Nat.le_mul_of_pos_left _ hk).trans h), ?_⟩
  intro i hi
  have ha := (Nat.mul_le_mul hi h1).trans h
  have hb := Nat.le_mul_of_pos_right (2*i) hp.1.natDegree_pos
  rw [add_mul] at ha
  omega

lemma full_comparison (b : Basis (Fin d) F[X] A) (hd : 0 < d)
    (he : d * (r + complexity b) ≤ K) (he' : K ≤ d * (r + complexity b) + d)
    (hr : complexity b ≤ r) :
    Close (expected F A K) (K * Fintype.card F ^ K)
      ((cost F A d (d*complexity b) 2 (d*complexity b+d) * (2*Fintype.card F+1) + d) *
        Fintype.card F ^ K) := by
  have hdg (x : A) (hx : x ∈ ball b r) :
      (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)).natDegree =
        d * (r + complexity b) := by
    rw [LinearMap.id_apply, add_comm]
    exact norm_offset b hd (mem_ball.mp hx)
  have hz (x : A) (hx : x ∈ ball b r) : LinearMap.id (R := F[X]) x + offset b r ≠ 0 := by
    intro h
    have h1 := hdg x hx
    rw [h, Algebra.norm_zero, natDegree_zero] at h1
    exact (Nat.mul_pos hd (show 0 < r + complexity b by unfold complexity; omega)).ne h1
  have hu (x : A) (hx : x ∈ ball b r) :
      (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)).natDegree ≤ 2 * (d*r) := by
    rw [hdg x hx, mul_add]
    have := Nat.mul_le_mul_left d hr
    omega
  have hl : d * r ≤ K := (Nat.mul_le_mul_left d (Nat.le_add_right r _)).trans he
  have hg : K ≤ d*r + (d*complexity b+d) := by rwa [mul_add, add_assoc] at he'
  have hh := (family_comparison hd (by decide) (full_conditions b (offset b r)) hz hu hl hg).symm
  have hv (x : A) (hx : x ∈ ball b r) :
      small K (Algebra.norm F[X] (LinearMap.id (R := F[X]) x + offset b r)) = d * (r + complexity b) :=
    (small_eq ((hdg x hx).trans_le he)).trans (hdg x hx)
  rw [sum_congr rfl hv, sum_const, smul_eq_mul, card_ball, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hl, mul_comm (Fintype.card F ^ K)] at hh
  rw [add_mul]
  apply hh.trans
  exact ⟨(Nat.mul_le_mul_right _ he).trans (Nat.le_add_right ..),
    (Nat.mul_le_mul_right _ he').trans_eq (by rw [add_mul])⟩

lemma expected_bound (b : Basis (Fin d) F[X] A) (hd : 0 < d) :
    ∃ L : ℕ, ∀ᶠ K in atTop,
      Close (expected F A K) (K * Fintype.card F ^ K) (L * Fintype.card F ^ K) := by
  refine ⟨cost F A d (d*complexity b) 2 (d*complexity b+d) * (2*Fintype.card F+1) + d, ?_⟩
  filter_upwards [eventually_ge_atTop ((2*complexity b)*d)] with K hK
  have hh := (Nat.le_div_iff_mul_le hd).mpr hK
  have he : K/d-complexity b + complexity b = K/d := Nat.sub_add_cancel (by omega)
  apply full_comparison b hd (r := K/d - complexity b)
  · rw [he]; exact Nat.mul_div_le .. 
  · rw [he]
    have := Nat.mod_lt K hd
    have := Nat.mod_add_div K d
    omega
  · omega

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {p a c : F[X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]
variable {P : Ideal A} {θ : A} {k : ℕ}

def Conductor (c : F[X]) (θ : A) : Prop :=
  ∀ z : A, ∃ g : F[X][X], aeval θ g = algebraMap F[X] A c * z

def times (A : Type) [CommRing A] [Algebra F[X] A] (a : F[X]) : F[X] →ₗ[F[X]] A :=
  (Algebra.linearMap F[X] A).comp (LinearMap.mulLeft F[X] a)

def translate (a : F[X]) (θ : A) (n : ℕ) := times A a (X ^ n) - θ

omit [Fintype F] [IsDedekindDomain A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma times_apply (A : Type) [CommRing A] [Algebra F[X] A] (a x : F[X]) :
    times A a x = algebraMap F[X] A (a*x) := rfl

omit [Fintype F] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma inv_base (hp : goodPrime p) (hP : P ∈ above A p) (ha : a ≠ 0)
    (hl : a.natDegree < p.natDegree) (k : ℕ) :
    ∃ v : F[X], algebraMap F[X] (A ⧸ P^k) (v*a) = 1 := by
  have hcop := hp.1.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ a from fun h => hl.not_ge (natDegree_le_of_dvd h ha))
  obtain ⟨s,v,he⟩ := hcop.pow_left (m := k)
  have h0 : algebraMap F[X] A p ∈ P := by
    rw [← Ideal.mem_under, ← under_above hp hP]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  have hh : algebraMap F[X] (A ⧸ P^k) (p^k) = 0 := by
    change Ideal.Quotient.mk (P^k) (algebraMap F[X] A (p^k)) = 0
    rw [map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow h0 k
  have h1 := congrArg (algebraMap F[X] (A ⧸ P^k)) he
  rw [map_add, map_mul _ s, hh, mul_zero, zero_add, map_one] at h1
  exact ⟨v,h1⟩

omit [Fintype F] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A] in
lemma hit_onto (hp : goodPrime p) (hP : P ∈ above A p) (hc : c ≠ 0)
    (hgen : Conductor c θ) (hl : c.natDegree < p.natDegree)
    {v : F[X]} (hh : algebraMap F[X] A v - θ ∈ P^k) : baseOnto F (P^k) := by
  let π := Ideal.Quotient.mkₐ F[X] (P^k)
  have hθ : π θ = algebraMap F[X] (A ⧸ P^k) v := by
    rw [← π.commutes]
    exact (Ideal.Quotient.eq.mpr hh).symm
  obtain ⟨s,hs⟩ := inv_base hp hP hc hl k
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective F[X] (P^k) z
  obtain ⟨g,hg⟩ := hgen x
  have h1 := congrArg π hg
  rw [← aeval_algHom_apply, hθ, aeval_algebraMap_apply, coe_aeval_eq_eval, map_mul, π.commutes] at h1
  refine ⟨s * g.eval v, ?_⟩
  rw [map_mul, h1, ← mul_assoc, ← map_mul, hs, one_mul]

omit [Module.Free F[X] A] [IsScalarTower F F[X] A] in
lemma onto_deg {I : Ideal A} (hI : I ≠ ⊥) (ho : baseOnto F I) {z : F[X]}
    (hz : z ≠ 0) (he : algebraMap F[X] A z ∈ I) :
    qdeg F I ≤ z.natDegree := by
  let g := algebraMap F[X] (A ⧸ I)
  have hh (x : F[X]) (hx : x ∈ principal z) : g x = 0 := by
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hx
    have h0 : g z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    rw [map_mul, h0, zero_mul]
  have hsurj := Ideal.Quotient.lift_surjective_of_surjective (principal z) hh ho
  have := poly_fin_quot F
  have : Finite (F[X] ⧸ principal z) := Ring.HasFiniteQuotients.finiteQuotient (pr_ne hz)
  have hle := Nat.card_le_card_of_surjective _ hsurj
  rw [card_A F hI, card_A F (pr_ne hz)] at hle
  have ha := (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp hle
  exact ha.trans_eq finrank_quotient_span_eq_natDegree

def inputCost (a c : F[X]) := 2*c.natDegree + a.natDegree

lemma input_conditions (ha : a ≠ 0) (hc : c ≠ 0) (hgen : Conductor c θ)
    {D : ℕ} (hD : finrank F[X] A ≤ D) (n : ℕ)
    (p : F[X]) (hp : goodPrime p) (P : Ideal A) (hP : P ∈ above A p) :
    conditions (Basis.singleton (Fin 1) F[X]) (times A a) (translate a θ n)
      (inputCost a c) D p P := by
  have hd : 0 < finrank F[X] A := Module.finrank_pos
  have hpr := prime_above hP
  have hm := hp.1.natDegree_pos
  have hl := (residue_size hp hP).1
  constructor
  · intro h ho w
    obtain ⟨s,hs⟩ := inv_base hp hP ha (by unfold inputCost at h; omega) 1
    rw [pow_one] at hs
    obtain ⟨v, rfl⟩ := ho w
    refine ⟨s*v, ?_⟩
    change algebraMap F[X] (A ⧸ P) (a*(s*v)) = _
    rw [← mul_assoc, mul_comm a s, map_mul, hs, one_mul]
  intro k hk x hx t y hy hy0 he
  have hZ : a*y ≠ 0 := mul_ne_zero ha hy0
  have he' : algebraMap F[X] A (a*y) ∈ P^k := he
  have hny : y.natDegree < t := (natDegree_lt_iff_degree_lt hy0).mpr
    (by simpa using mem_ball.mp hy 0)
  have hmul := Nat.mul_le_mul_left k hl
  have hg (i : ℕ) (hle : 2+D*i ≤ k) : 2*p.natDegree+i ≤ k*p.natDegree := by
    have hh := Nat.mul_le_mul_right p.natDegree hle
    have h1 := Nat.le_mul_of_pos_right (D*i) hm
    have h2 := Nat.le_mul_of_pos_left i (hd.trans_le hD)
    rw [add_mul] at hh
    omega
  have hv : algebraMap F[X] A (a*x + a*X^n) - θ ∈ P^k := by
    rw [map_add, add_sub_assoc]
    exact hx
  unfold inputCost
  rw [one_mul]
  by_cases hgood : c.natDegree < p.natDegree
  · have ho := hit_onto hp hP hc hgen hgood hv
    have hb := onto_deg (pow_ne_zero k hpr.ne_zero) ho hZ he'
    rw [qdeg_pow hpr, natDegree_mul ha hy0] at hb
    have h1 := Nat.le_mul_of_pos_left p.natDegree hk
    have hn : baseOnto F P := by
      have h := hit_onto hp hP hc hgen hgood (k := 1) (v := a*x + a*X^n)
        (by rw [pow_one]; exact Ideal.pow_le_self hk.ne' hv)
      rwa [pow_one] at h
    exact ⟨by omega, fun h => (h hn).elim, fun i hi => by have := hg i hi; omega⟩
  · have hne : algebraMap F[X] A (a*y) ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] A)).mpr hZ
    have hb := qdeg_le_norm F hne he'
    rw [qdeg_pow hpr, Algebra.norm_algebraMap, natDegree_pow, natDegree_mul ha hy0] at hb
    refine ⟨by omega, fun _ => by omega, ?_⟩
    intro i hi
    have h1 := Nat.le_mul_of_pos_right k hm
    have h2 := Nat.mul_le_mul_right i hD
    have h3 : finrank F[X] A * i ≤ finrank F[X] A * (a.natDegree + y.natDegree) := by omega
    have h4 := Nat.le_of_mul_le_mul_left h3 hd
    omega

end
end LCResearch



namespace LCResearch
open Polynomial Filter Finset UniqueFactorizationMonoid
open scoped Topology Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] {n : ℕ} {f : F[X][X]}

lemma input_eval_degrees (hd : 0 < f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ inputs F n,
    (f.eval u).natDegree = f.leadingCoeff.natDegree + f.natDegree * n := by
  filter_upwards [eventually_gt_atTop (height f)] with n hn u hu
  have he := (mem_inputs.mp hu).2
  rw [eval_deg hd (by rwa [he]), he]

lemma input_eval_bound (hd : 0 < f.natDegree) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ inputs F n, (f.eval u).natDegree ≤ (f.natDegree + 1) * n := by
  filter_upwards [input_eval_degrees hd, eventually_ge_atTop f.leadingCoeff.natDegree]
    with n he hn u hu
  rw [he _ hu, add_mul, one_mul]
  omega

lemma values_ne_zero (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∀ z ∈ values f n, z ≠ 0 := by
  intro z hz
  obtain ⟨u, _, rfl⟩ := mem_image.mp hz
  exact eval_ne_zero hf hd _

def size (F : Type) [Fintype F] (n : ℕ) : ℝ := (n : ℝ) * (Fintype.card F : ℝ) ^ n

omit [Field F] in
lemma size_pos [Nonempty F] (hn : 0 < n) : 0 < size F n := by
  unfold size; positivity

lemma input_deg_limit (hd : 0 < f.natDegree) :
    Tendsto (fun n : ℕ => ((∑ u ∈ inputs F n, (f.eval u).natDegree : ℕ) : ℝ) /
      size F n) atTop (𝓝 (f.natDegree : ℝ)) := by
  have h : Tendsto (fun n : ℕ => ((f.leadingCoeff.natDegree : ℝ) / n + f.natDegree))
      atTop (𝓝 (f.natDegree : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (f.leadingCoeff.natDegree : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)) |>.add_const (f.natDegree : ℝ)
  apply h.congr'
  filter_upwards [input_eval_degrees hd, eventually_gt_atTop 0] with n he hn
  rw [sum_congr rfl he, sum_const, smul_eq_mul, card_inputs]
  simp only [size, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  have hp : 0 < (Fintype.card F : ℝ) := by positivity
  field_simp

omit [Field F] in
lemma size_negligible [Nonempty F] {a : ℕ → ℕ} (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, a n ≤ C * Fintype.card F ^ n) :
    Tendsto (fun n => (a n : ℝ) / size F n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun n => by dsimp [size]; positivity
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  unfold size
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_mul, Nat.cast_pow] at hh
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)).trans_eq (by ring)

lemma small_lcm_limit (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (b : ℕ) :
    Tendsto (fun n : ℕ => (small (n+b) ((values f n).lcm id) : ℝ) /
      size F n) atTop (𝓝 0) := by
  apply size_negligible (4 * (f.natDegree + 1) * (Fintype.card F ^ (b+1)))
  filter_upwards [input_eval_bound (f := f) (by omega)] with n hn
  rw [mul_assoc, ← pow_add, show b + 1 + n = n + b + 1 by omega]
  apply small_lcm (values_ne_zero hf hd)
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  exact (hn u hu).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

def large (n : ℕ) (z : F[X]) := z.natDegree - small n z

lemma sum_large {s : Finset F[X]} (n : ℕ) :
    ((∑ z ∈ s, large n z : ℕ) : ℝ) =
       ((∑ z ∈ s, z.natDegree : ℕ) : ℝ) - ((∑ z ∈ s, small n z : ℕ) : ℝ) := by
  simp only [Nat.cast_sum, large, Nat.cast_sub (small_le _ _), sum_sub_distrib]

def SmallEstimate (f : F[X][X]) (b : ℕ) : Prop :=
    Tendsto (fun n : ℕ => ((∑ u ∈ inputs F n, small (n+b) (f.eval u) : ℕ) : ℝ) /
      size F n) atTop (𝓝 1)

lemma large_limit (hd : 0 < f.natDegree) {b : ℕ} (hm : SmallEstimate f b) :
    Tendsto (fun n : ℕ => (symmetries f).card *
      ((∑ z ∈ values f n, large (n + b) z : ℕ) : ℝ) / size F n)
      atTop (𝓝 ((f.natDegree : ℝ) - 1)) := by
  have h := weighted_limit hd (fun n z => large (n+b) z) (f.natDegree + 1) (by
    filter_upwards [input_eval_bound hd] with n hn u hu
    exact (Nat.sub_le _ _).trans (hn _ hu))
  have hi := (input_deg_limit hd).sub hm
  have hl := hi.sub h
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards with n
  simp only [size, large, Nat.cast_sum, Nat.cast_sub (small_le _ _), sum_sub_distrib, sub_div]
  ring

lemma restored_limit (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {b : ℕ} (hm : SmallEstimate f b) :
    Tendsto (fun n : ℕ =>
      (((values f n).lcm id).natDegree + (loss (values f n) (n + b) : ℝ)) /
        ((f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n / (symmetries f).card))
      atTop (𝓝 1) := by
  have h0 : 0 < f.natDegree := by omega
  have h1 : (f.natDegree : ℝ) - 1 ≠ 0 := by
    have h' : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast hd
    linarith
  have h := ((large_limit h0 hm).add
    ((small_lcm_limit hf hd b).const_mul ((symmetries f).card : ℝ))).div_const
      ((f.natDegree : ℝ) - 1)
  rw [mul_zero, add_zero, div_self h1] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := congrArg (Nat.cast : ℕ → ℝ) (restored_exact (s := values f n) (values_ne_zero hf hd) (n+b))
  simp only [Nat.cast_add] at he
  rw [sum_large]
  have h2 : (0 : ℝ) < (symmetries f).card := by exact_mod_cast symmetries_pos h0
  have h3 : 0 < (Fintype.card F : ℝ) := by positivity
  have ha := eq_sub_of_add_eq he
  rw [ha, size]
  field_simp
  ring

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]}
variable {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra F[X] A] [Module.Finite F[X] A] [Module.Free F[X] A]
    [Algebra F A] [IsScalarTower F F[X] A]

lemma input_sum (n : ℕ) (w : F[X] → ℕ) :
    ∑ u ∈ inputs F n, w u = ∑ x ∈ ball (Basis.singleton (Fin 1) F[X]) n, w (X^n+x) := by
  have hb : ball (Basis.singleton (Fin 1) F[X]) n = box F n := by
    ext u; simp [mem_ball, mem_box]
  rw [hb, inputs, sum_image (add_right_injective (X^n : F[X])).injOn]

def normValue (a : F[X]) (θ : A) (Q : F[X]) : F[X] :=
  Algebra.norm F[X] (times A a Q - θ)

lemma norm_average {a c : F[X]} (ha : a ≠ 0) (hc : c ≠ 0) {θ : A} (hgen : Conductor c θ)
    {D : ℕ} (hD : finrank F[X] A ≤ D)
    (hb : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ inputs F n,
      normValue a θ Q ≠ 0 ∧ (normValue a θ Q).natDegree ≤ D*n)
    (g : ℕ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
      Close (∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q)) (n * Fintype.card F ^ n)
        (M * Fintype.card F ^ n) := by
  have hd : 0 < finrank F[X] A := Module.finrank_pos
  obtain ⟨L,hL⟩ := expected_bound (Module.finBasis F[X] A) hd
  let q := Fintype.card F
  let W := cost F A 1 (inputCost a c) D g * (2*q+1)
  refine ⟨W+L+g, ?_⟩
  filter_upwards [hb, (tendsto_add_atTop_nat g).eventually hL] with n hn he
  change Close (expected F A (n+g)) _ _ at he
  let b := Basis.singleton (Fin 1) F[X]
  have heq (x : F[X]) : times A a x + translate a θ n = times A a (X^n + x) - θ := by
    rw [translate, map_add]; abel
  have hmem (x : F[X]) (hx : x ∈ ball b n) : X^n+x ∈ inputs F n :=
    mem_image.mpr ⟨x, mem_box.mpr (by simpa [b] using mem_ball.mp hx 0), rfl⟩
  have hz (x : F[X]) (hx : x ∈ ball b n) : times A a x + translate a θ n ≠ 0 := by
    rw [heq]
    exact Algebra.norm_ne_zero_iff.mp (hn _ (hmem x hx)).1
  have hu (x : F[X]) (hx : x ∈ ball b n) :
      (Algebra.norm F[X] (times A a x + translate a θ n)).natDegree ≤ D * (1*n) := by
    rw [heq, one_mul]
    exact (hn _ (hmem x hx)).2
  have h := family_comparison (by decide : 0 < 1) (hd.trans_le hD)
    (input_conditions ha hc hgen hD n) hz hu
    (show 1*n ≤ n+g by omega) (show n+g ≤ 1*n+g by omega)
  have h' := h.trans he
  rw [one_mul, Nat.add_sub_cancel_left] at h'
  simp only [heq] at h'
  have ht : Close (q ^ g * ∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q))
      ((n+g) * q^(n+g)) ((W+L) * q^(n+g)) := by
    rw [input_sum, add_mul (W)]
    exact h'
  have hfin : Close (q ^ g * ∑ Q ∈ inputs F n, small (n+g) (normValue a θ Q))
      (n*q^(n+g)) ((W+L+g)*q^(n+g)) := by
    rw [add_mul (W+L)]
    apply ht.trans
    rw [add_mul]; unfold Close; omega
  have hq : 0 < q^g := pow_pos Fintype.card_pos _
  unfold Close at hfin ⊢
  rw [pow_add] at hfin
  exact ⟨Nat.le_of_mul_le_mul_left (by
    simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using hfin.1) hq,
    Nat.le_of_mul_le_mul_left (by
    simpa only [mul_add, mul_assoc, mul_comm, mul_left_comm] using hfin.2) hq⟩

lemma small_of_bound {g M : ℕ}
    (h : ∀ᶠ n : ℕ in atTop, Close (∑ u ∈ inputs F n, small (n+g) (f.eval u))
      (n * Fintype.card F ^ n) (M * Fintype.card F ^ n)) : SmallEstimate f g := by
  have ht : Tendsto (fun n : ℕ => (M : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold SmallEstimate
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hh hn he
  rw [Real.dist_eq, abs_lt]
  have hs := size_pos (F := F) hn
  have ha := (Nat.cast_le (α := ℝ)).mpr hh.1
  have hb := (Nat.cast_le (α := ℝ)).mpr hh.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at ha hb
  have hu : (M : ℝ) * (Fintype.card F : ℝ)^n < ε * size F n := by
    unfold size
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp he)
      (by positivity)
  change _ ≤ size F n + _ at ha
  change size F n ≤ _ at hb
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]
    linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs]
    linarith

lemma small_from_norm (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (a c h j : F[X]) (θ : A) (ha : a ≠ 0) (hc : c ≠ 0)
    (hh : h ≠ 0) (hj : j ≠ 0) (hgen : Conductor c θ)
    (he : ∀ Q : F[X], h * normValue a θ Q = j * f.eval Q) (g : ℕ) :
    SmallEstimate f g := by
  have hz (Q : F[X]) : normValue a θ Q ≠ 0 := by
    intro hzero
    have h0 := he Q
    rw [hzero, mul_zero] at h0
    exact mul_ne_zero hj (eval_ne_zero hf hd Q) h0.symm
  let D := finrank F[X] A + (j.natDegree + (f.natDegree + 1))
  have hD : finrank F[X] A ≤ D := Nat.le_add_right _ _
  have hb : ∀ᶠ n : ℕ in atTop, ∀ Q ∈ inputs F n,
      normValue a θ Q ≠ 0 ∧ (normValue a θ Q).natDegree ≤ D*n := by
    filter_upwards [input_eval_bound (f := f) (by omega), eventually_gt_atTop 0]
      with n hn hn0 Q hQ
    have hv := congrArg natDegree (he Q)
    rw [natDegree_mul hh (hz Q), natDegree_mul hj (eval_ne_zero hf hd Q)] at hv
    refine ⟨hz Q, ?_⟩
    have hv' := hn _ hQ
    have ha' := Nat.le_mul_of_pos_right j.natDegree hn0
    unfold D
    rw [add_mul, add_mul]
    omega
  obtain ⟨M,hM⟩ := norm_average ha hc hgen hD hb g
  apply small_of_bound (M := (h.natDegree + j.natDegree) + M)
  filter_upwards [hM] with n hn
  have he' (Q : F[X]) (_ : Q ∈ inputs F n) :
      Close (small (n+g) (f.eval Q)) (small (n+g) (normValue a θ Q))
        (h.natDegree + j.natDegree) := by
    have hw := congrArg (small (n+g)) (he Q)
    rw [small_mul hh (hz Q), small_mul hj (eval_ne_zero hf hd Q)] at hw
    have := small_le (n+g) h
    have := small_le (n+g) j
    unfold Close; omega
  have ht := (close_sum he').trans hn
  rw [sum_const, smul_eq_mul, card_inputs, mul_comm (Fintype.card F ^ n)] at ht
  rwa [add_mul (h.natDegree+j.natDegree)]

end
end LCResearch



namespace LCResearch
open Polynomial Module
open scoped Classical
noncomputable section

lemma finite_of_finite_post {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [IsNoetherianRing R] [Algebra R S] (φ : S →+* T) (hi : Function.Injective φ)
    (hf : (φ.comp (algebraMap R S)).Finite) : Module.Finite R S := by
  let := (φ.comp (algebraMap R S)).toAlgebra
  have : Module.Finite R T := hf
  let g : S →ₐ[R] T := { φ with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective g.toLinearMap hi

lemma iterFrob_finite (F : Type) [Field F] [Fintype F] (p n : ℕ)
    [ExpChar F p] [ExpChar F[X] p] : (iterateFrobenius F[X] p n).Finite := by
  let g := iterateFrobenius F[X] p n
  apply RingHom.finite_iff_isIntegral_and_finiteType.mpr
  constructor
  · intro x
    let := g.toAlgebra
    change IsIntegral F[X] x
    apply IsIntegral.of_pow (expChar_pow_pos F p n)
    change g.IsIntegralElem _
    rw [← iterateFrobenius_def p n]
    exact g.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap F F[X])
    have h : (iterateFrobenius F[X] p n).comp (algebraMap F F[X]) =
        (algebraMap F F[X]).comp (iterateFrobenius F p n) := by
      ext a
      simp only [RingHom.comp_apply, iterateFrobenius_def, map_pow]
    rw [h]
    apply RingHom.FiniteType.comp
    · exact RingHom.finiteType_algebraMap.mpr inferInstance
    · apply RingHom.FiniteType.of_surjective
      exact Finite.surjective_of_injective (iterateFrobenius F p n).injective

lemma closure_finite (F K L : Type) [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] :
    Module.Finite F[X] (integralClosure F[X] L) := by
  let E := separableClosure K L
  have : IsScalarTower F[X] E L := IsScalarTower.to₁₃₄ F[X] K E L
  obtain ⟨p, hp⟩ := ExpChar.exists F
  have : ExpChar F[X] p := expChar_of_injective_ringHom (C_injective (R := F)) p
  have : ExpChar K p := expChar_of_injective_algebraMap (IsFractionRing.injective F[X] K) p
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap K E).injective p
  let n := IsPurelyInseparable.exponent E L
  let g := IsPurelyInseparable.iterateFrobenius E L p (n := n) le_rfl
  let B := integralClosure F[X] E
  let A := integralClosure F[X] L
  have hmem (x : A) : g x.val ∈ B := by
    apply IsIntegral.tower_bot (algebraMap E L).injective
    unfold g
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact (show IsIntegral F[X] x.val from x.property).pow _
  let φ : A →+* B := (g.comp A.val.toRingHom).codRestrict B hmem
  apply finite_of_finite_post φ (fun x y h => Subtype.ext (g.injective (congrArg Subtype.val h)))
  have he : φ.comp (algebraMap F[X] A) =
      (algebraMap F[X] B).comp (iterateFrobenius F[X] p n) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change g (algebraMap F[X] L x) = algebraMap F[X] E (iterateFrobenius F[X] p n x)
    rw [IsScalarTower.algebraMap_apply F[X] E L, iterateFrobenius_def, map_pow]
    exact IsPurelyInseparable.iterateFrobenius_algebraMap L p le_rfl _
  rw [he]
  exact RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr (IsIntegralClosure.finite F[X] K E B))
    (iterFrob_finite F p n)

lemma closure_dedekind (F K L : Type) [Field F] [Fintype F] [Field K] [Field L]
    [Algebra F[X] K] [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L]
    [IsScalarTower F[X] K L] [FiniteDimensional K L] :
    IsDedekindDomain (integralClosure F[X] L) := by
  let A := integralClosure F[X] L
  have : Module.Finite F[X] A := closure_finite F K L
  have : IsFractionRing A L := IsIntegralClosure.isFractionRing_of_finite_extension F[X] K L A
  have : Algebra.IsIntegral F[X] A := IsIntegralClosure.isIntegral_algebra F[X] L
  have : IsNoetherianRing A := isNoetherianRing_iff.mpr
    (isNoetherian_of_tower F[X] (inferInstance : IsNoetherian F[X] A))
  exact { (inferInstance : IsNoetherianRing A), Ring.DimensionLEOne.of_isIntegral F[X] A,
      (isIntegrallyClosed_iff L).mpr fun {x} hx =>
        ⟨IsIntegralClosure.mk' A x (isIntegral_trans (R := F[X]) _ hx),
          IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain A }

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] {f : F[X][X]}

lemma norm_power_basis {K L : Type} [Field K] [Field L] [Algebra K L]
    (b : PowerBasis K L) (t : K) :
    Algebra.norm K (algebraMap K L t - b.gen) = (minpoly K b.gen).eval t := by
  rw [Algebra.norm_eq_matrix_det b.basis, map_sub, AlgHom.commutes,
    ← charpoly_leftMulMatrix b, Matrix.eval_charpoly]
  rfl

lemma norm_root {K : Type} [Field K] {p : K[X]} [Fact (Irreducible p)]
    (hp : Irreducible p) (t : K) :
    p.leadingCoeff * Algebra.norm K (algebraMap K (AdjoinRoot p) t - AdjoinRoot.root p)
      = p.eval t := by
  have hb := norm_power_basis (AdjoinRoot.powerBasis hp.ne_zero) t
  rw [AdjoinRoot.minpoly_powerBasis_gen, AdjoinRoot.powerBasis_gen, eval_mul, eval_C] at hb
  rw [hb, mul_left_comm, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero), mul_one]

section

variable {K L : Type} [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]

lemma clear_poly {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    {a : F[X]} (ha : a ≠ 0) (x : L) :
    ∃ s : F[X], s ≠ 0 ∧ ∃ g : F[X][X],
      aeval (algebraMap F[X] L a * α) g = algebraMap F[X] L s * x := by
  have hx : x ∈ Algebra.adjoin K {α} := hα.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = α := hx
    exact ⟨a, ha, X, aeval_X _⟩
  | algebraMap r =>
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective F[X] r
    have hv' := nonZeroDivisors.ne_zero hv
    have hn := (map_ne_zero_iff (algebraMap F[X] K)
      (IsFractionRing.injective F[X] K)).mpr hv'
    refine ⟨v, hv', C u, ?_⟩
    rw [aeval_C, IsScalarTower.algebraMap_apply F[X] K L,
      IsScalarTower.algebraMap_apply F[X] K L v, ← map_mul, mul_comm _ r,
      ← (div_eq_iff hn).mp he]
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,g,hg⟩ := hx
    obtain ⟨v,hv,h,hh⟩ := hy
    refine ⟨u*v, mul_ne_zero hu hv, g*C v + h*C u, ?_⟩
    rw [map_add, map_mul, map_mul, hg, hh, aeval_C, aeval_C, map_mul]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨u,hu,g,hg⟩ := hx
    obtain ⟨v,hv,h,hh⟩ := hy
    refine ⟨u*v, mul_ne_zero hu hv, g*h, ?_⟩
    rw [map_mul, hg, hh, map_mul]
    ring

variable {A : Type} [CommRing A] [Algebra F[X] A] [Module.Finite F[X] A]
  [Module.Free F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsIntegralClosure A F[X] L]

lemma find_conductor {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    {a : F[X]} (ha : a ≠ 0) {θ : A}
    (hθ : algebraMap A L θ = algebraMap F[X] L a * α) :
    ∃ c : F[X], c ≠ 0 ∧ Conductor c θ := by
  let b := Module.finBasis F[X] A
  have hrepr (i : Fin (finrank F[X] A)) : ∃ s : F[X], s ≠ 0 ∧
      ∃ g : F[X][X], aeval θ g = algebraMap F[X] A s * b i := by
    obtain ⟨s,hs,g,hg⟩ := clear_poly hα ha (algebraMap A L (b i))
    refine ⟨s,hs,g,?_⟩
    apply IsIntegralClosure.algebraMap_injective A F[X] L
    rw [← aeval_algebraMap_apply, hθ, hg, map_mul, ← IsScalarTower.algebraMap_apply]
  choose s hs g hg using hrepr
  let c := ∏ i, s i
  have hd (i) : s i ∣ c := Finset.dvd_prod_of_mem s (mem_univ i)
  choose t ht using hd
  refine ⟨c, Finset.prod_ne_zero_iff.mpr fun i _ => hs i, ?_⟩
  intro z
  refine ⟨∑ i, C ((b.repr z) i * t i) * g i, ?_⟩
  conv_rhs => rw [← b.sum_repr z, Finset.mul_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, aeval_C, hg, Algebra.smul_def, ht i, map_mul, map_mul]
  ring

end

section

variable {K L : Type} [Field K] [Field L] [Algebra F[X] K] [IsFractionRing F[X] K]
    [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L] [FiniteDimensional K L]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Algebra F[X] A] [Module.Finite F[X] A]
  [Module.Free F[X] A] [Algebra A L] [IsScalarTower F[X] A L] [IsIntegralClosure A F[X] L]
  [Algebra.IsIntegral F[X] A]

lemma identify_norm {α : L} {a : F[X]} {θ : A}
    (hθ : algebraMap A L θ = algebraMap F[X] L a * α)
    (he : ∀ t : K, (f.map (algebraMap F[X] K)).leadingCoeff *
        Algebra.norm K (algebraMap K L t - α) = (f.map (algebraMap F[X] K)).eval t)
    (Q : F[X]) :
    f.leadingCoeff * normValue a θ Q = a ^ finrank K L * f.eval Q := by
  have hi := IsFractionRing.injective F[X] K
  have h := he (algebraMap F[X] K Q)
  rw [leadingCoeff_map_of_injective hi, eval_map_apply] at h
  have ht : algebraMap A L (times A a Q - θ) =
      algebraMap K L (algebraMap F[X] K a) *
        (algebraMap K L (algebraMap F[X] K Q) - α) := by
    rw [times_apply, map_sub, hθ, ← IsScalarTower.algebraMap_apply F[X] A L,
      ← IsScalarTower.algebraMap_apply F[X] K L, ← IsScalarTower.algebraMap_apply F[X] K L,
      map_mul, mul_sub]
  apply hi
  rw [map_mul, map_mul, map_pow, normValue, ← Algebra.intNorm_eq_norm,
    Algebra.algebraMap_intNorm (L := L), ht, map_mul, Algebra.norm_algebraMap, mul_left_comm, h]

end

end
end LCResearch



namespace LCResearch
open Polynomial Module Finset Filter
open scoped Classical Topology
noncomputable section

variable {F : Type} [Field F] [Fintype F] {f : F[X][X]}

set_option maxHeartbeats 900000 in
lemma small_extension {K L : Type} [Field K] [Field L] [Algebra F[X] K]
    [IsFractionRing F[X] K] [Algebra K L] [Algebra F[X] L] [IsScalarTower F[X] K L]
    [FiniteDimensional K L] (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    {α : L} (hα : Algebra.adjoin K {α} = ⊤)
    (he : ∀ t : K, (f.map (algebraMap F[X] K)).leadingCoeff *
        Algebra.norm K (algebraMap K L t - α) = (f.map (algebraMap F[X] K)).eval t)
    (g : ℕ) : SmallEstimate f g := by
  let A := integralClosure F[X] L
  have : Module.Finite F[X] A := closure_finite F K L
  have : IsDedekindDomain A := closure_dedekind F K L
  have : Algebra.IsIntegral F[X] A := IsIntegralClosure.isIntegral_algebra F[X] L
  have : IsTorsionFree F[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, IsScalarTower.algebraMap_eq F[X] K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective F[X] K)
  have : IsTorsionFree F[X] A := IsIntegralClosure.isTorsionFree F[X] L
  have : Free F[X] A := Module.free_of_finite_type_torsion_free'
  let : Algebra F A := Algebra.compHom A (algebraMap F F[X])
  have : IsScalarTower F F[X] A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a,ha,hia⟩ := exists_integral_multiples F[X] K ({α} : Finset L)
  let θ : A := IsIntegralClosure.mk' A (a • α) (hia α (mem_singleton_self α))
  have hθ : algebraMap A L θ = algebraMap F[X] L a * α := by
    unfold θ
    rw [IsIntegralClosure.algebraMap_mk', Algebra.smul_def]
  obtain ⟨c,hc,hgen⟩ := find_conductor hα ha hθ
  exact small_from_norm hf hd a c f.leadingCoeff (a ^ finrank K L) θ ha hc
    (leadingCoeff_ne_zero.mpr hf.ne_zero) (pow_ne_zero _ ha) hgen (identify_norm hθ he) g

set_option maxHeartbeats 800000 in
lemma small_estimate (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (g : ℕ) :
    SmallEstimate f g := by
  let K := FractionRing F[X]
  let p := f.map (algebraMap F[X] K)
  have hp : Irreducible p :=
    ((hf.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  exact small_extension hf hd (AdjoinRoot.adjoinRoot_eq_top (f := p)) (norm_root hp) g

end
end LCResearch

namespace OMA.R_arxiv_2310_04164_R1

open Filter Polynomial UniqueFactorizationMonoid OMA.S_arxiv_2310_04164
open scoped Classical Topology

noncomputable section

private def monicInput {F : Type} [Field F] {n : ℕ} (c : Fin n → F) : Polynomial F :=
  X ^ n + ∑ i : Fin n, monomial (i : ℕ) (c i)

private def distinctValues {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (fun c : Fin n → F ↦ f.eval (monicInput c))

private def largeLoss {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (b n : ℕ) : ℕ :=
  let values := distinctValues f n
  let primes := values.biUnion (fun z ↦ (normalizedFactors z).toFinset)
  let shared := primes.filter fun p ↦
    n + b < p.natDegree ∧
      ∃ z ∈ values, ∃ w ∈ values, z ≠ w ∧ p ∣ z ∧ p ∣ w
  ∑ p ∈ shared,
    ((∑ z ∈ values, (normalizedFactors z).count p) -
      values.sup (fun z ↦ (normalizedFactors z).count p)) * p.natDegree

private def scale {F : Type} [Field F] [Fintype F]
    (f : Polynomial (Polynomial F)) (n : ℕ) : ℝ :=
  (f.natDegree - 1 : ℝ) * n * (Fintype.card F : ℝ) ^ n / (translationCount f : ℝ)



open LCResearch

private lemma inputs_eq_distinct {F : Type} [Field F] [Fintype F] (f : F[X][X]) (n : ℕ) :
    values f n = distinctValues f n := by
  rw [values, inputs, box, Finset.image_image, Finset.image_image]
  rfl

private lemma lcm_eq_board {F : Type} [Field F] [Fintype F] (f : F[X][X]) (n : ℕ) :
    (values f n).lcm id = valueLCM f n := by
  rw [inputs_eq_distinct, distinctValues, Finset.lcm_image]
  rfl

private lemma loss_eq_board {F : Type} [Field F] [Fintype F] (f : F[X][X]) (n b : ℕ) :
    loss (values f n) (n+b) = largeLoss f b n := by
  rw [inputs_eq_distinct]
  rfl

private lemma translation_eq_board {F : Type} [Field F] {f : F[X][X]} (hd : 0 < f.natDegree) :
    (symmetries f).card = translationCount f := by
  have e : ↥(symmetries f) ≃ {g : F[X] // f.comp (X + C g) = f} :=
    Equiv.subtypeEquivRight fun _ => mem_symmetries hd
  rw [translationCount, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem H1_proof :
  ∀ (F : Type) [Field F] [Fintype F] (f : Polynomial (Polynomial F)),
    Irreducible f → 2 ≤ f.natDegree → ∀ b : ℕ, f.leadingCoeff.natDegree ≤ b →
      Tendsto (fun n : ℕ ↦
        (((valueLCM f n).natDegree : ℝ) + (largeLoss f b n : ℝ)) / scale f n) atTop (𝓝 1) := by
  intro F _ _ f hf hd b _
  have h := restored_limit hf hd (small_estimate hf hd b)
  simpa only [lcm_eq_board, loss_eq_board, translation_eq_board (show 0 < f.natDegree by omega),
    scale] using h

end
end OMA.R_arxiv_2310_04164_R1

theorem OMA.solution : OMA.R_arxiv_2310_04164_R1.H1 := OMA.R_arxiv_2310_04164_R1.H1_proof
