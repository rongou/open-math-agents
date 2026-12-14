import FormalConjectures.ErdosProblems.«538»

/-!
# Erdős 538 — finite layer densities and reciprocal mass

A layer is tested by counting successful single-vertex deletions. The density
enumerates feasible positive sizes. All assignment averages are finite sums.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos538Proof

def Good (r k : ℕ) (P : Finset ℕ) (G : Finset (Finset ℕ)) : Prop :=
  G ⊆ P.powersetCard k ∧ ∀ U ∈ P.powersetCard (k + 1),
    #{x ∈ U | U.erase x ∈ G} ≤ r

def levels (r q k : ℕ) : Finset ℕ :=
  let E := (range q).powersetCard k
  (Icc 1 E.card).filter fun s =>
    0 < ((E.powersetCard s).filter (Good r k (range q))).card

def density (r q k : ℕ) : ℝ :=
  ((levels r q k).card : ℝ) / ((range q).powersetCard k).card

def weight (x : ℝ) (k : ℕ) : ℝ := Real.exp (-x) * x ^ k / k.factorial

def profile (r t : ℕ) : ℝ :=
  ∑ k ∈ range (2 * t + 1), weight t k * density r (t ^ 3) k

end Erdos538Proof

noncomputable def OMA.answer : ℕ → ℕ → ℝ := fun r N =>
  let h := Real.log N
  let t := ⌊Real.log h⌋₊
  if N < 3 ∨ t < 3 then 0 else h * Erdos538Proof.profile r t

namespace Erdos538Proof

variable {r q k N t : ℕ} {P : Finset ℕ} {G : Finset (Finset ℕ)}

lemma Good.subfamily (h : Good r k P G) {F : Finset (Finset ℕ)} (hs : F ⊆ G) :
    Good r k P F := by
  refine ⟨hs.trans h.1, fun U hU => le_trans (card_le_card ?_) (h.2 U hU)⟩
  exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, hs (mem_filter.mp hx).2⟩

lemma Good.card_le_levels (h : Good r k (range q) G) : G.card ≤ (levels r q k).card := by
  have sub : Icc 1 G.card ⊆ levels r q k := by
    intro s hs
    obtain ⟨hl, hu⟩ := mem_Icc.mp hs
    obtain ⟨F, hF, he⟩ := exists_subset_card_eq hu
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans (card_le_card h.1)⟩,
      card_pos.mpr ⟨F, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hF.trans h.1, he⟩,
        h.subfamily hF⟩⟩⟩
  simpa using card_le_card sub

lemma optimal (r q k : ℕ) :
    ∃ G, Good r k (range q) G ∧ G.card = (levels r q k).card := by
  let C := ((range q).powersetCard k).powerset.filter (Good r k (range q))
  have h0 : (∅ : Finset (Finset ℕ)) ∈ C := by simp [C, Good]
  obtain ⟨F, hF, hm⟩ := exists_max_image C card ⟨_, h0⟩
  have hg := (mem_filter.mp hF).2
  refine ⟨F, hg, le_antisymm hg.card_le_levels ?_⟩
  have sub : levels r q k ⊆ Icc 1 F.card := by
    intro s hs
    obtain ⟨hi, hp⟩ := mem_filter.mp hs
    obtain ⟨H, hH⟩ := card_pos.mp hp
    obtain ⟨he, hh⟩ := mem_filter.mp hH
    obtain ⟨hsu, heq⟩ := mem_powersetCard.mp he
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, heq ▸ hm H (mem_filter.mpr
      ⟨mem_powerset.mpr hsu, hh⟩)⟩
  simpa using card_le_card sub

lemma layer_pos (hk : k ≤ q) : 0 < (((range q).powersetCard k).card : ℝ) := by
  rw [card_powersetCard, card_range]
  exact_mod_cast Nat.choose_pos hk

lemma density_mul (r : ℕ) (hk : k ≤ q) :
    density r q k * ((range q).powersetCard k).card = (levels r q k).card :=
  div_mul_cancel₀ _ (layer_pos hk).ne'

lemma density_nonneg (r q k : ℕ) : 0 ≤ density r q k := by
  unfold density
  positivity

lemma density_le_one (r : ℕ) (hk : k ≤ q) : density r q k ≤ 1 := by
  obtain ⟨F, hF, he⟩ := optimal r q k
  apply (div_le_iff₀ (layer_pos hk)).mpr
  rw [one_mul, ← he]
  exact_mod_cast card_le_card hF.1

lemma density_lower (hr : 1 ≤ r) (hq : 0 < q) (hk : k ≤ q) :
    1 / (q : ℝ) ≤ density r q k := by
  let : NeZero q := ⟨hq.ne'⟩
  let c := fun S : Finset ℕ => ∑ x ∈ S, (x : ZMod q)
  let E := (range q).powersetCard k
  have bound (z : ZMod q) : #{S ∈ E | c S = z} ≤ (levels r q k).card := by
    apply Good.card_le_levels
    refine ⟨filter_subset _ _, fun U hU => le_trans (card_le_one.mpr ?_) hr⟩
    intro x hx y hy
    obtain ⟨hxu, hxe⟩ := mem_filter.mp hx
    obtain ⟨hyu, hye⟩ := mem_filter.mp hy
    have he : c (U.erase x) = c (U.erase y) :=
      (mem_filter.mp hxe).2.trans (mem_filter.mp hye).2.symm
    have hsum : c (U.erase x) + (x : ZMod q) = c (U.erase y) + (y : ZMod q) :=
      (sum_erase_add U (fun i => (i : ZMod q)) hxu).trans
        (sum_erase_add U (fun i => (i : ZMod q)) hyu).symm
    rw [he] at hsum
    have hsub := (mem_powersetCard.mp hU).1
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp (hsub hxu)),
      ZMod.val_natCast_of_lt (mem_range.mp (hsub hyu))] using
      congrArg ZMod.val (add_left_cancel hsum)
  have hc : E.card ≤ q * (levels r q k).card := calc
    E.card = ∑ z : ZMod q, #{S ∈ E | c S = z} :=
      card_eq_sum_card_fiberwise (f := c) (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : ZMod q, (levels r q k).card := sum_le_sum fun z _ => bound z
    _ = _ := by simp [ZMod.card]
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < q) (layer_pos hk)).mpr
  rw [one_mul, mul_comm]
  exact_mod_cast hc

section Deletion

variable {α : Type} [DecidableEq α] {U : Finset α}

lemma deletion (hr : 2 ≤ r) (hG : Good r k P G) (φ : α → ℕ)
    (hU : U.card = k + 1) (hP : U.image φ ⊆ P) :
    #{x ∈ U | (U.erase x).image φ ∈ G} ≤ r := by
  by_cases hi : Set.InjOn φ (U : Set α)
  · have hu := hG.2 (U.image φ) (mem_powersetCard.mpr
      ⟨hP, (card_image_iff.mpr hi).trans hU⟩)
    refine le_trans (card_le_card_of_injOn φ ?_ (hi.mono (filter_subset _ _))) hu
    intro x hx
    obtain ⟨hxU, hxG⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem φ hxU, ?_⟩
    have he : (U.image φ).erase (φ x) = (U.erase x).image φ := by
      refine Subset.antisymm (erase_image_subset_image_erase _ _ _) ?_
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      obtain ⟨hne, hzu⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨fun e => hne (hi hzu hxU e), mem_image_of_mem φ hzu⟩
    rwa [he]
  · unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨a, ha, b, hb, hab, hne⟩ := hi
    have sub : {x ∈ U | (U.erase x).image φ ∈ G} ⊆ ({a, b} : Finset α) := by
      intro x hx
      obtain ⟨hxU, hxG⟩ := mem_filter.mp hx
      have hi' : Set.InjOn φ (U.erase x : Finset α) := by
        apply card_image_iff.mp
        rw [(mem_powersetCard.mp (hG.1 hxG)).2, card_erase_of_mem hxU, hU, Nat.add_sub_cancel]
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact hne (hi' (mem_erase.mpr ⟨Ne.symm h.1, ha⟩) (mem_erase.mpr ⟨Ne.symm h.2, hb⟩) hab)
    exact (card_le_card sub).trans (by simpa [hne] using hr)

end Deletion

lemma pullback (hr : 2 ≤ r) (hG : Good r k P G) (φ : ℕ → ℕ)
    (hp : ∀ x ∈ range q, φ x ∈ P) :
    Good r k (range q) (((range q).powersetCard k).filter fun S => S.image φ ∈ G) := by
  refine ⟨filter_subset _ _, fun U hU => ?_⟩
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU
  apply le_trans _ (deletion hr hG φ hc (image_subset_iff.mpr fun x hx => hp x (hs hx)))
  apply card_le_card
  intro x hx
  obtain ⟨hxU, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hxU, (mem_filter.mp he).2⟩

section Assignments

variable {α : Type} [DecidableEq α] {X S : Finset α} {μ : ℕ → ℝ}

def assignments (X : Finset α) (P : Finset ℕ) : Finset (X → ℕ) :=
  Fintype.piFinset fun _ => P

def label (f : X → ℕ) (x : α) : ℕ := if h : x ∈ X then f ⟨x, h⟩ else 0

def prob (μ : ℕ → ℝ) (f : X → ℕ) : ℝ := ∏ x, μ (f x)

lemma prob_nonneg (hμ : ∀ p ∈ P, 0 ≤ μ p) {f : X → ℕ} (hf : f ∈ assignments X P) :
    0 ≤ prob μ f :=
  prod_nonneg fun i _ => hμ _ (Fintype.mem_piFinset.mp hf i)

lemma prob_sum (X : Finset α) (hμ : ∑ p ∈ P, μ p = 1) :
    ∑ f ∈ assignments X P, prob μ f = 1 := by
  simpa only [assignments, prob, hμ, prod_const_one] using sum_prod_piFinset P (fun (_ : X) p => μ p)

lemma cylinder (hs : S ⊆ X) (hμ : ∑ p ∈ P, μ p = 1)
    (g : α → ℕ) (hg : ∀ i ∈ S, g i ∈ P) :
    (∑ f ∈ assignments X P, if ∀ i ∈ S, label f i = g i then prob μ f else 0) =
      ∏ i ∈ S, μ (g i) := by
  let w := fun (i : X) (p : ℕ) => if i.val ∈ S ∧ p ≠ g i.val then 0 else μ p
  calc
    _ = ∑ f ∈ assignments X P, ∏ i, w i (f i) := by
      refine sum_congr rfl fun f _ => ?_
      split_ifs with h
      · refine prod_congr rfl fun i _ => ?_
        have he (hi : i.val ∈ S) : f i = g i.val := by
          simpa [label, i.property] using h i.val hi
        exact (if_neg (fun hn => hn.2 (he hn.1))).symm
      · push Not at h
        obtain ⟨i, hi, hne⟩ := h
        have hiX := hs hi
        simp only [label, dif_pos hiX] at hne
        symm
        apply prod_eq_zero (mem_univ (⟨i, hiX⟩ : X))
        exact if_pos ⟨hi, hne⟩
    _ = ∏ i, ∑ p ∈ P, w i p := sum_prod_piFinset P w
    _ = ∏ i : X, if i.val ∈ S then μ (g i.val) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i.val ∈ S
      · rw [if_pos hi, sum_eq_single_of_mem _ (hg i.val hi)]
        · simp [w]
        · exact fun p _ hne => if_pos ⟨hi, hne⟩
      · simp [w, hi, hμ]
    _ = _ := by
      rw [prod_coe_sort X (fun i => if i ∈ S then μ (g i) else 1),
        ← prod_filter (fun i => i ∈ S) (fun i => μ (g i))]
      congr 1
      ext i
      exact mem_filter.trans ⟨And.right, fun h => ⟨hs h, h⟩⟩

def realize {T : Finset ℕ} (e : S ≃ T) (i : α) : ℕ :=
  if h : i ∈ S then (e ⟨i, h⟩).val else 0

lemma image_iff_unique {T : Finset ℕ} (hc : S.card = T.card) (φ : α → ℕ) :
    S.image φ = T ↔ ∃! e : S ≃ T, ∀ i ∈ S, φ i = realize e i := by
  constructor
  · intro he
    let g : S → T := fun i => ⟨φ i, he ▸ mem_image_of_mem φ i.property⟩
    have hi : Set.InjOn φ (S : Set α) := card_image_iff.mp (by rw [he, hc])
    have hb : Function.Bijective g := by
      apply (Fintype.bijective_iff_injective_and_card g).mpr
      exact ⟨fun i j hij => Subtype.ext (hi i.property j.property (congrArg Subtype.val hij)),
        by simpa using hc⟩
    refine ⟨Equiv.ofBijective g hb, fun i h => ?_, fun e h => ?_⟩
    · simp [realize, h, g]
    · ext i
      exact (show φ i.val = (e i).val by simpa [realize, i.property] using h i.val i.property).symm
  · rintro ⟨e, h, _⟩
    have he (i : S) : φ i.val = (e i).val := by
      simpa [realize, i.property] using h i.val i.property
    refine Subset.antisymm (image_subset_iff.mpr fun i hi => ?_) ?_
    · rw [show φ i = _ from he ⟨i, hi⟩]
      exact (e ⟨i, hi⟩).property
    · intro j hj
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      exact mem_image.mpr ⟨i, i.property, (he i).trans (congrArg Subtype.val hi)⟩

lemma image_prob (hs : S ⊆ X) (hμ : ∑ p ∈ P, μ p = 1) {T : Finset ℕ}
    (ht : T ⊆ P) (hc : S.card = T.card) :
    (∑ f ∈ assignments X P, if S.image (label f) = T then prob μ f else 0) =
      S.card.factorial * ∏ p ∈ T, μ p := by
  let e₀ : S ≃ T := Fintype.equivOfCardEq (by simpa using hc)
  calc
    _ = ∑ f ∈ assignments X P, ∑ e : S ≃ T,
        if ∀ i ∈ S, label f i = realize e i then prob μ f else 0 := by
      refine sum_congr rfl fun f _ => ?_
      by_cases h : S.image (label f) = T
      · obtain ⟨e, he, hu⟩ := (image_iff_unique hc _).mp h
        rw [if_pos h, sum_eq_single_of_mem e (mem_univ _), if_pos he]
        exact fun d _ hd => if_neg fun hh => hd (hu d hh)
      · rw [if_neg h]
        symm
        refine sum_eq_zero fun e _ => if_neg fun he => h ((image_iff_unique hc _).mpr ⟨e, he, ?_⟩)
        intro d hd
        ext i
        simpa [realize, i.property] using (hd i.val i.property).symm.trans (he i.val i.property)
    _ = ∑ _ : S ≃ T, ∏ p ∈ T, μ p := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      have hval (i : S) : realize e i.val = (e i).val := by simp [realize, i.property]
      rw [cylinder hs hμ (realize e) (fun i hi => by
        rw [show realize e i = _ from hval ⟨i, hi⟩]
        exact ht (e ⟨i, hi⟩).property)]
      rw [← prod_coe_sort S, ← prod_coe_sort T μ, ← e.prod_comp (fun p => μ p.val)]
      exact prod_congr rfl fun i _ => congrArg μ (hval i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_equiv e₀, Fintype.card_coe, nsmul_eq_mul]

lemma family_prob (hs : S ⊆ X) (hc : S.card = k) (hμ : ∑ p ∈ P, μ p = 1)
    (hG : G ⊆ P.powersetCard k) :
    (∑ f ∈ assignments X P, if S.image (label f) ∈ G then prob μ f else 0) =
      k.factorial * ∑ T ∈ G, ∏ p ∈ T, μ p := by
  calc
    _ = ∑ f ∈ assignments X P, ∑ T ∈ G,
        if S.image (label f) = T then prob μ f else 0 := by
      refine sum_congr rfl fun f _ => ?_
      simp
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨ht, he⟩ := mem_powersetCard.mp (hG hT)
      rw [image_prob hs hμ ht (hc.trans he.symm), hc]

end Assignments

lemma average_bound {α : Type} [DecidableEq α] (X : Finset α) (hμ : ∀ p ∈ P, 0 ≤ μ p)
    (hs : ∑ p ∈ P, μ p = 1) {B : ℝ} {F : (X → ℕ) → ℝ}
    (hb : ∀ f ∈ assignments X P, F f ≤ B) :
    (∑ f ∈ assignments X P, prob μ f * F f) ≤ B := by
  calc
    _ ≤ ∑ f ∈ assignments X P, prob μ f * B :=
      sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hb f hf) (prob_nonneg hμ hf)
    _ = B := by rw [← sum_mul, prob_sum X hs, one_mul]

lemma normalized_transfer (hr : 2 ≤ r) (hk : k ≤ q) (hG : Good r k P G)
    {μ : ℕ → ℝ} (hμ : ∀ p ∈ P, 0 ≤ μ p) (hs : ∑ p ∈ P, μ p = 1) :
    (k.factorial : ℝ) * (∑ T ∈ G, ∏ p ∈ T, μ p) ≤ density r q k := by
  let E := (range q).powersetCard k
  let F := fun f : range q → ℕ => (#{S ∈ E | S.image (label f) ∈ G} : ℝ)
  have hb (f : range q → ℕ) (hf : f ∈ assignments (range q) P) :
      F f ≤ (levels r q k).card := by
    have hp (x) (hx : x ∈ range q) : label f x ∈ P := by
      rw [label, dif_pos hx]
      exact Fintype.mem_piFinset.mp hf _
    exact Nat.cast_le.mpr (pullback hr hG _ hp).card_le_levels
  apply (mul_le_mul_iff_left₀ (layer_pos hk)).mp
  rw [density_mul r hk]
  refine le_trans (le_of_eq ?_) (average_bound _ hμ hs hb)
  calc
    _ = ∑ S ∈ E, ∑ f ∈ assignments (range q) P,
        if S.image (label f) ∈ G then prob μ f else 0 := by
      have he (S) (h : S ∈ E) := family_prob (mem_powersetCard.mp h).1
        (mem_powersetCard.mp h).2 hs hG.1
      rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      unfold F
      rw [← sum_boole, mul_sum]
      simp

/-- Weighted transfer (1), with arbitrary nonnegative weights of positive total. -/
lemma weighted_transfer (hr : 2 ≤ r) (hk : k ≤ q) (hG : Good r k P G)
    (v : ℕ → ℝ) (hv : ∀ p ∈ P, 0 ≤ v p) (hv' : 0 < ∑ p ∈ P, v p) :
    (∑ T ∈ G, ∏ p ∈ T, v p) ≤ density r q k * (∑ p ∈ P, v p) ^ k / k.factorial := by
  let L := ∑ p ∈ P, v p
  have hl : 0 < L := hv'
  have h := normalized_transfer hr hk hG (μ := fun p => v p / L)
    (fun p hp => div_nonneg (hv p hp) hl.le) (by rw [← sum_div]; exact div_self hl.ne')
  have he (T) (ht : T ∈ G) : (∏ p ∈ T, v p / L) = (∏ p ∈ T, v p) / L ^ k := by
    rw [prod_div_distrib, prod_const, (mem_powersetCard.mp (hG.1 ht)).2]
  rw [sum_congr rfl he, ← sum_div, ← mul_div_assoc, div_le_iff₀ (pow_pos hl k)] at h
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial), mul_comm]
  exact h

/- Arithmetic transfers. -/

def mass (A : Finset ℕ) : ℝ := ∑ n ∈ A, (n : ℝ)⁻¹

lemma mass_cast (A : Finset ℕ) : (Erdos538.reciprocalMass A : ℝ) = mass A := by
  simp [Erdos538.reciprocalMass, mass, one_div]

lemma mass_mono {A B : Finset ℕ} (h : A ⊆ B) : mass A ≤ mass B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma mass_le_maxMass {A : Finset ℕ} (ha : Erdos538.Admissible r N A) :
    mass A ≤ Erdos538.maxMass r N := by
  rw [← mass_cast]
  unfold Erdos538.maxMass
  refine le_csSup ?_ ⟨A, ha, rfl⟩
  refine ⟨mass (Icc 1 N), ?_⟩
  rintro _ ⟨B, hb, rfl⟩
  simp only [mass_cast]
  exact mass_mono fun n hn => mem_Icc.mpr (hb.1 n hn)

lemma maxMass_le {z : ℝ} (h : ∀ A, Erdos538.Admissible r N A → mass A ≤ z) :
    Erdos538.maxMass r N ≤ z := by
  have he : Erdos538.Admissible r N ∅ := by
    simp [Erdos538.Admissible, Erdos538.representations]
  unfold Erdos538.maxMass
  refine csSup_le ⟨_, ∅, he, rfl⟩ ?_
  rintro _ ⟨A, ha, rfl⟩
  simp only [mass_cast]
  exact h A ha

lemma maxMass_le_harmonic (r N : ℕ) : Erdos538.maxMass r N ≤ mass (Icc 1 N) :=
  maxMass_le fun _ ha => mass_mono fun n hn => mem_Icc.mpr (ha.1 n hn)

def arithFamily (P A : Finset ℕ) (b k : ℕ) : Finset (Finset ℕ) :=
  (P.powersetCard k).filter fun S => b * (∏ p ∈ S, p) ∈ A

lemma arith_good {A : Finset ℕ} (ha : Erdos538.Admissible r N A)
    (hp : ∀ p ∈ P, Nat.Prime p) (b k : ℕ) : Good r k P (arithFamily P A b k) := by
  refine ⟨filter_subset _ _, fun U hU => ?_⟩
  let m := b * ∏ p ∈ U, p
  apply le_trans _ (ha.2 m)
  apply card_le_card_of_injOn (fun p => (p, b * ∏ j ∈ U.erase p, j))
  · intro p h
    obtain ⟨hpu, he⟩ := mem_filter.mp h
    have hm : m = p * (b * ∏ j ∈ U.erase p, j) := by
      unfold m
      rw [← prod_erase_mul U (fun j => j) hpu]
      ring
    have ham := (mem_filter.mp he).2
    have hle : p ≤ m := by
      rw [hm]
      exact Nat.le_mul_of_pos_right p (ha.1 _ ham).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), ham⟩,
      hp p ((mem_powersetCard.mp hU).1 hpu), hm⟩
  · exact fun _ _ _ _ h => congrArg Prod.fst h

lemma arith_upper (hr : 2 ≤ r) (hk : k ≤ q) {A : Finset ℕ}
    (ha : Erdos538.Admissible r N A) (hp : ∀ p ∈ P, Nat.Prime p)
    (hl : 0 < mass P) (b : ℕ) :
    (∑ S ∈ arithFamily P A b k, ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹) ≤
      density r q k * mass P ^ k / k.factorial := by
  simpa only [mass, prod_inv_distrib, Nat.cast_prod] using
    weighted_transfer hr hk (arith_good ha hp b k) (fun p => (p : ℝ)⁻¹)
      (fun _ _ => by positivity) hl

def tokens (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p => ({p} : Finset ℕ) ×ˢ Icc 1 (n.factorization p)

def omegaCount (n : ℕ) : ℕ := (tokens n).card

lemma mem_tokens {n p i : ℕ} : (p, i) ∈ tokens n ↔ 1 ≤ i ∧ i ≤ n.factorization p := by
  simp only [tokens, mem_biUnion, mem_product, mem_singleton, mem_Icc]
  constructor
  · rintro ⟨_, _, rfl, h⟩
    exact h
  · intro h
    exact ⟨p, Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0), rfl, h⟩

def topToken (m p : ℕ) := (p, m.factorization p)

lemma token_mul {p a : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) :
    topToken (p * a) p ∈ tokens (p * a) ∧
    (tokens (p * a)).erase (topToken (p * a) p) = tokens a := by
  constructor
  · simp [topToken, mem_tokens, Nat.factorization_mul hp.ne_zero ha, hp.factorization]
  · ext ⟨l, i⟩
    simp only [mem_erase, topToken, ne_eq, Prod.mk.injEq, mem_tokens,
      Nat.factorization_mul hp.ne_zero ha, hp.factorization, Finsupp.add_apply]
    by_cases he : l = p
    · subst l
      simp only [Finsupp.single_eq_same, eq_self, true_and]
      omega
    · simp [he]

lemma omega_mul_prime {p a : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) :
    omegaCount (p * a) = omegaCount a + 1 := by
  obtain ⟨hm, he⟩ := token_mul hp ha
  unfold omegaCount
  rw [← he, card_erase_of_mem hm]
  have := card_pos.mpr ⟨_, hm⟩
  omega

def eligible (N K : ℕ) := (Icc 1 N).filter fun n => omegaCount n ≤ K

def sample (N K : ℕ) (G : ℕ → Finset (Finset ℕ)) (φ : ℕ × ℕ → ℕ) :=
  (eligible N K).filter fun n => (tokens n).image φ ∈ G (omegaCount n)

lemma sample_admissible (hr : 2 ≤ r) {K : ℕ} {G : ℕ → Finset (Finset ℕ)}
    (hg : ∀ k, Good r k (range q) (G k)) (φ : ℕ × ℕ → ℕ)
    (hφ : ∀ i, φ i ∈ range q) : Erdos538.Admissible r N (sample N K G φ) := by
  have hb (a) (ha : a ∈ sample N K G φ) : 1 ≤ a ∧ a ≤ N :=
    mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1
  refine ⟨hb, fun m => ?_⟩
  let R := Erdos538.representations (sample N K G φ) m
  let k := omegaCount m - 1
  have rep (x : ℕ × ℕ) (hx : x ∈ R) :
      omegaCount m = omegaCount x.2 + 1 ∧ topToken m x.1 ∈ tokens m ∧
      (tokens m).erase (topToken m x.1) = tokens x.2 := by
    obtain ⟨h, hp, he⟩ := mem_filter.mp hx
    have ha : x.2 ≠ 0 := Nat.ne_of_gt (hb _ (mem_product.mp h).2).1
    rw [he]
    exact ⟨omega_mul_prime hp ha, token_mul hp ha⟩
  rcases R.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · change R.card ≤ r
    simp [h0]
  have hc : (tokens m).card = k + 1 := by
    change omegaCount m = omegaCount m - 1 + 1
    rw [(rep x hx).1, Nat.add_sub_cancel]
  apply le_trans _ (deletion hr (hg k) φ hc (image_subset_iff.mpr fun i _ => hφ i))
  apply card_le_card_of_injOn (fun y : ℕ × ℕ => topToken m y.1)
  · intro y hy
    obtain ⟨ho, ht, he⟩ := rep y hy
    have hyA := (mem_product.mp (mem_filter.mp hy).1).2
    refine mem_filter.mpr ⟨ht, ?_⟩
    rw [he, show k = omegaCount y.2 by unfold k; omega]
    exact (mem_filter.mp hyA).2
  · intro y hy z hz he
    have hp : y.1 = z.1 := (congrArg Prod.fst he : (topToken m y.1).1 = (topToken m z.1).1)
    refine Prod.ext hp (Nat.eq_of_mul_eq_mul_left (mem_filter.mp hy).2.1.pos ?_)
    exact (mem_filter.mp hy).2.2.symm.trans (by rw [hp]; exact (mem_filter.mp hz).2.2)

lemma collision_bound (hq : 0 < q) (hk : k ≤ q) :
    1 - (k : ℝ) * (k - 1 : ℝ) / (2 * q) ≤
      (q.descFactorial k : ℝ) * (q : ℝ)⁻¹ ^ k := by
  have hq' : 0 < (q : ℝ) := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ q := by omega
    have hle' : (k : ℝ) ≤ q := by exact_mod_cast hle
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hle, pow_succ, Nat.cast_succ]
    calc
      _ ≤ ((q : ℝ) - k) * (q : ℝ)⁻¹ * (1 - (k : ℝ) * (k - 1 : ℝ) / (2 * q)) := by
        have h : 0 ≤ (k : ℝ) * (k - 1 : ℝ) := by
          by_cases h0 : k = 0
          · simp [h0]
          exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0))
        field_simp
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left (ih hle)
          (mul_nonneg (sub_nonneg.mpr hle') (inv_nonneg.mpr hq'.le))).trans_eq ?_
        ring

lemma layers_le (ht : 3 ≤ t) (hk : k ≤ 2 * t) : k ≤ t ^ 3 := by
  have h : 2 ≤ t ^ 2 := by nlinarith
  exact hk.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right t h)

lemma uniform_lower (ht : 3 ≤ t) (hk : k ≤ 2 * t)
    (he : G.card = (levels r (t ^ 3) k).card) (hg : Good r k (range (t ^ 3)) G) :
    (1 - 2 / (t : ℝ)) * density r (t ^ 3) k ≤
      (k.factorial : ℝ) * ∑ S ∈ G, ∏ _ ∈ S, ((↑(t ^ 3) : ℝ)⁻¹) := by
  have hq := layers_le ht hk
  have ht' : 0 < (t : ℝ) := by positivity
  have hl : 1 - 2 / (t : ℝ) ≤
      ((t ^ 3).descFactorial k : ℝ) * (↑(t ^ 3) : ℝ)⁻¹ ^ k := by
    refine le_trans ?_ (collision_bound (by positivity) hq)
    push_cast
    have h : (k : ℝ) ≤ 2 * t := by exact_mod_cast hk
    field_simp
    nlinarith [sq_le_sq₀ (by positivity : (0 : ℝ) ≤ k) (by positivity : (0 : ℝ) ≤ 2 * t) |>.mpr h]
  have hs (S) (h : S ∈ G) : (∏ _ ∈ S, (↑(t ^ 3) : ℝ)⁻¹) = (↑(t ^ 3) : ℝ)⁻¹ ^ k := by
    rw [prod_const, (mem_powersetCard.mp (hg.1 h)).2]
  rw [sum_congr rfl hs, sum_const, nsmul_eq_mul, he, ← density_mul r hq,
    card_powersetCard, card_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hl
  exact (mul_le_mul_of_nonneg_right hl (density_nonneg r _ k)).trans_eq (by ring)

/-- Averaging the token construction gives (2) for every finite cutoff. -/
lemma maxMass_lower (hr : 2 ≤ r) (ht : 3 ≤ t) (N : ℕ) :
    (1 - 2 / (t : ℝ)) * (∑ n ∈ eligible N (2 * t),
      density r (t ^ 3) (omegaCount n) * (n : ℝ)⁻¹) ≤ Erdos538.maxMass r N := by
  let q := t ^ 3
  let A := eligible N (2 * t)
  let X := A.biUnion tokens
  let μ := fun _ : ℕ => (q : ℝ)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hs : ∑ p ∈ range q, μ p = 1 := by
    simp [μ, hq.ne']
  choose G hg he using optimal r q
  let F := fun f : X → ℕ => mass (sample N (2 * t) G (label f))
  have hb (f : X → ℕ) (hf : f ∈ assignments X (range q)) : F f ≤ Erdos538.maxMass r N := by
    apply mass_le_maxMass
    apply sample_admissible hr hg
    intro i
    unfold label
    split
    · exact Fintype.mem_piFinset.mp hf _
    · exact mem_range.mpr hq
  refine le_trans ?_ (average_bound X (fun _ _ => by unfold μ; positivity) hs hb)
  have heq (f : X → ℕ) : prob μ f * F f =
      ∑ n ∈ A, (if (tokens n).image (label f) ∈ G (omegaCount n) then prob μ f else 0) *
        (n : ℝ)⁻¹ := by
    unfold F mass sample
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    split <;> simp
  rw [sum_congr rfl (fun f _ => heq f), sum_comm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hsub : tokens n ⊆ X := fun i hi => mem_biUnion.mpr ⟨n, hn, hi⟩
  rw [← sum_mul, family_prob hsub (show (tokens n).card = omegaCount n from rfl)
    hs (hg _).1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (uniform_lower ht (mem_filter.mp hn).2 (he _) (hg _))
    (by positivity)

end Erdos538Proof

namespace Erdos538Proof

open Filter Asymptotics

variable {r : ℕ}

def scale (N : ℕ) : ℕ := ⌊Real.log (Real.log N)⌋₊
def primesTo (N : ℕ) := (range (N + 1)).filter Nat.Prime
def selected (N t : ℕ) :=
  (primesTo N).filter fun p => t ^ 8 < p ∧ p ^ (t ^ 10) ≤ N
def bases (N : ℕ) (P : Finset ℕ) :=
  (Icc 1 N).filter fun b => ∀ p ∈ P, ¬p ∣ b

def primeBounds (N t : ℕ) : Prop :=
  let H := mass (Icc 1 N)
  let L := mass (primesTo N)
  let P := selected N t
  let B := bases N P
  let D := ⌊Real.log t ^ 2⌋₊
  let a := 18 * Real.log t + 8
  Real.log (N + 1 : ℝ) ≤ H ∧ H ≤ 1 + Real.log N ∧
  Real.log H - 1 ≤ L ∧ L ≤ Real.log (Real.log N) + 4 ∧
  1 ≤ mass P ∧ |mass P - t| ≤ a ∧ L - mass P + 1 ≤ a ∧
  (1 - a / D) * mass B ≤ mass (B.filter fun b => omegaCount b ≤ D)

def poissonBounds (r t : ℕ) (x : ℝ) : Prop :=
  let u := Real.log t
  let D := ⌊u ^ 2⌋₊
  let η := (u ^ 3)⁻¹
  let δ := 2 * Real.exp (-(t : ℝ) * η ^ 2 / 32)
  let α := 2 * η * (18 * u + 8)
  let K := 2 * t
  1 - δ ≤ (∑ k ∈ range (K + 1), weight x k) ∧
  (1 - δ) / (t : ℝ) ^ 3 ≤ profile r t ∧
  (∑ k ∈ range (K + 1), weight x k * density r (t ^ 3) k) ≤
    Real.exp α * profile r t + δ ∧
  ∀ j ≤ D, Real.exp (-α) * (1 - 3 * η * D) * (profile r t - δ) ≤
    ∑ k ∈ range (K - j + 1), weight x k * density r (t ^ 3) (k + j)

-- Sections 3–4, estimates (3)–(5).
variable {N t p U : ℕ} {P : Finset ℕ}

lemma harmonic_bounds (N : ℕ) :
    Real.log (N + 1 : ℝ) ≤ mass (Icc 1 N) ∧ mass (Icc 1 N) ≤ 1 + Real.log N := by
  simpa only [mass, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_add, Nat.cast_one] using And.intro (log_add_one_le_harmonic N)
      (harmonic_le_one_add_log N)

lemma mem_primesTo : p ∈ primesTo N ↔ p ≤ N ∧ p.Prime := by
  simp [primesTo]

lemma mass_nonneg (P : Finset ℕ) : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity

lemma sum_injection {α β : Type*} {A : Finset α} {B : Finset β}
    {f : α → ℝ} {g : β → ℝ} (i : α → β) (hi : ∀ a ∈ A, i a ∈ B)
    (hinj : Set.InjOn i A) (hle : ∀ a ∈ A, f a ≤ g (i a)) (hg : ∀ b ∈ B, 0 ≤ g b) :
    ∑ a ∈ A, f a ≤ ∑ b ∈ B, g b := by
  classical
  refine (sum_le_sum hle).trans ?_
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hi) fun b hb _ => hg b hb

lemma div_bases (hp : 0 < p) {b : ℕ} (hb : b ∈ bases N P) (hd : p ∣ b) :
    b / p ∈ bases N P := by
  obtain ⟨hb, h⟩ := mem_filter.mp hb
  obtain ⟨hb, hN⟩ := mem_Icc.mp hb
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb hd) hp,
    (Nat.div_le_self _ _).trans hN⟩, fun q hq hqb => h q hq ?_⟩
  exact hqb.trans (Nat.div_dvd_of_dvd hd)

lemma div_inj {A : Finset ℕ} (p : ℕ) :
    Set.InjOn (fun b => b / p) ↑(A.filter fun b => p ∣ b) := by
  intro a ha b hb e
  exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
    ((congrArg (p * ·) e).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))

lemma remove_prime (N : ℕ) (P : Finset ℕ) (hp : p.Prime) :
    mass (bases N P) ≤ Real.exp ((p - 1 : ℝ)⁻¹) * mass (bases N (insert p P)) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h : (p : ℝ) * mass ((bases N P).filter fun b => p ∣ b) ≤ mass (bases N P) := by
    rw [mass, mul_sum]
    refine sum_injection (fun b => b / p) (fun b hb =>
      div_bases hp.pos (mem_filter.mp hb).1 (mem_filter.mp hb).2) (div_inj _) ?_
      (fun _ _ => by positivity)
    intro b hb
    have e : (p : ℝ) * ↑(b / p) = b := by exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hb).2
    conv_lhs => rhs; rw [← e, mul_inv_rev]
    have : (p : ℝ) ≠ 0 := by linarith
    exact le_of_eq (by field_simp)
  have e : (bases N P).filter (fun b => ¬ p ∣ b) = bases N (insert p P) := by
    ext b
    simp [bases, and_assoc, and_comm, and_left_comm]
  have he := sum_filter_add_sum_filter_not (bases N P) (fun b => p ∣ b) (fun b => (b : ℝ)⁻¹)
  rw [e] at he
  change mass ((bases N P).filter fun b => p ∣ b) + mass (bases N (insert p P)) = mass (bases N P) at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (mass_nonneg (bases N (insert p P))))
  rw [add_mul, one_mul, ← sub_le_iff_le_add, inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
  rw [← he] at h ⊢
  linarith

lemma sieve_mass (N : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    mass (Icc 1 N) ≤ Real.exp (∑ p ∈ P, (p - 1 : ℝ)⁻¹) * mass (bases N P) := by
  induction P using Finset.induction_on with
  | empty => simp [bases]
  | @insert p P hp ih =>
    refine (ih fun q hq => hP q (mem_insert_of_mem hq)).trans ?_
    rw [sum_insert hp, add_comm, Real.exp_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (remove_prime N P (hP p (mem_insert_self _ _)))
      (Real.exp_pos _).le

lemma prime_correction (hU : 1 ≤ U) (hP : ∀ p ∈ P, U < p) :
    (∑ p ∈ P, (p - 1 : ℝ)⁻¹) ≤ mass P + (U : ℝ)⁻¹ := by
  rw [← sub_le_iff_le_add', mass, ← sum_sub_distrib]
  let f := fun n : ℕ => ((U : ℝ) + n)⁻¹
  have aux (n : ℕ) : f (n + 1) ≤ f n := by
    unfold f
    exact inv_anti₀ (by positivity) (by push_cast; linarith)
  calc
    _ ≤ ∑ n ∈ range (P.sup id + 1), (f n - f (n+1)) := by
      refine sum_injection (fun p => p - (U + 1)) ?_ ?_ ?_
        (fun n _ => sub_nonneg.mpr (aux n))
      · intro p hp
        have h : p ≤ P.sup id := le_sup (f := id) hp
        exact mem_range.mpr (by omega)
      · intro p hp q hq he
        dsimp at he
        have := hP p hp
        have := hP q hq
        omega
      · intro p hp
        have h := hP p hp
        unfold f
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : U + 1 ≤ p),
          Nat.cast_add, Nat.cast_one]
        exact le_of_eq (by ring_nf)
    _ ≤ _ := by
      rw [sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans_eq (by simp [f])

lemma prime_lower (hN : 1 ≤ N) :
    Real.log (mass (Icc 1 N)) - 1 ≤ mass (primesTo N) := by
  have hb : bases N (primesTo N) = {1} := by
    ext b
    rw [bases, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hb, hbn⟩, h⟩
      by_contra hne
      exact h _ (mem_primesTo.mpr ⟨(Nat.minFac_le (by omega : 0 < b)).trans hbn,
        Nat.minFac_prime hne⟩) (Nat.minFac_dvd b)
    · rintro rfl
      exact ⟨⟨le_rfl, hN⟩, fun p hp => (mem_primesTo.mp hp).2.not_dvd_one⟩
  have h := sieve_mass N (P := primesTo N) fun _ hp => (mem_primesTo.mp hp).2
  rw [hb, show mass {1} = 1 by simp [mass], mul_one] at h
  have hpos : 0 < mass (Icc 1 N) := lt_of_lt_of_le (Real.log_pos (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)) (harmonic_bounds N).1
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp hpos]
  exact h.trans (Real.exp_le_exp.mpr (by simpa using
    (prime_correction (P := primesTo N) (U := 1) le_rfl fun _ hp => (mem_primesTo.mp hp).2.one_lt)))

lemma prime_log_sum (hN : 1 ≤ N) :
    (∑ p ∈ primesTo N, Real.log p * (p : ℝ)⁻¹) ≤ 2 * Real.log N := by
  have npos : (0 : ℝ) < N := by exact_mod_cast hN
  have aux (i : ℕ) (hi : i ∈ range N) :
      (∑ p ∈ primesTo N, if p ∣ i+1 then Real.log p else 0) ≤ Real.log N := by
    rw [← sum_filter]
    have e : (primesTo N).filter (fun p => p ∣ i+1) = (i+1).primeFactors := by
      ext p
      simp only [mem_filter, mem_primesTo, Nat.mem_primeFactors]
      have hi' := mem_range.mp hi
      exact ⟨fun h => ⟨h.1.2,h.2,by omega⟩,
        fun h => ⟨⟨(Nat.le_of_dvd (by omega) h.2.1).trans hi',h.1⟩,h.2.1⟩⟩
    rw [e, ← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
    have hp : 0 < ∏ p ∈ (i+1).primeFactors, p :=
      prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast
      (Nat.le_of_dvd (Nat.succ_pos i) (Nat.prod_primeFactors_dvd (i+1))).trans (mem_range.mp hi))
  have h := sum_le_sum aux
  rw [sum_comm, sum_const, card_range, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ npos
  rw [mul_sum]
  refine le_trans ?_ (show 2 * (∑ p ∈ primesTo N, ∑ i ∈ range N,
      if p ∣ i+1 then Real.log p else 0) ≤ (N : ℝ) * (2 * Real.log N) by linarith)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hle, hp⟩ := mem_primesTo.mp hp
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
  have h1 : N < (N / p + 1) * p := by
    exact lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hp.pos).mpr h)
  have h2 : 1 ≤ N / p := Nat.div_pos hle hp.pos
  have h3 : (N : ℝ) ≤ 2 * ↑(N / p) * p := by
    exact_mod_cast h1.le.trans (Nat.mul_le_mul_right p (by omega : N / p + 1 ≤ 2 * (N / p)))
  have h4 := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h3 h4]

def reciprocalProduct (S : Finset ℕ) : ℝ := ∏ p ∈ S, (p : ℝ)⁻¹

lemma marked_sum (P : Finset ℕ) (p : ℕ) :
    (∑ S ∈ P.powerset, if p ∈ S then reciprocalProduct S else 0) ≤
      (p : ℝ)⁻¹ * ∑ S ∈ P.powerset, reciprocalProduct S := by
  rw [← sum_filter, mul_sum]
  refine sum_injection (fun S => S.erase p)
    (fun S hS => mem_powerset.mpr ((erase_subset _ _).trans
      (mem_powerset.mp (mem_filter.mp hS).1))) ?_ ?_ (fun _ _ => by
        unfold reciprocalProduct; positivity)
  · intro S hS T hT e
    exact (insert_erase (mem_filter.mp hS).2).symm.trans
      ((congrArg (insert p) e).trans (insert_erase (mem_filter.mp hT).2))
  · intro S hS
    exact (mul_prod_erase S (fun p => (p : ℝ)⁻¹) (mem_filter.mp hS).2).symm.le

lemma squarefree_moment (hN : 1 ≤ N) :
    (∑ S ∈ (primesTo N).powerset, Real.log (↑(∏ p ∈ S, p) : ℝ) * reciprocalProduct S) ≤
    2 * Real.log N * ∑ S ∈ (primesTo N).powerset, reciprocalProduct S := by
  let P := primesTo N
  have aux (S : Finset ℕ) (hS : S ∈ P.powerset) :
      Real.log (↑(∏ p ∈ S, p) : ℝ) * reciprocalProduct S =
        ∑ p ∈ P, Real.log p * (if p ∈ S then reciprocalProduct S else 0) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr
      (mem_primesTo.mp (mem_powerset.mp hS hp)).2.ne_zero), sum_mul]
    simp only [mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr
      (mem_powerset.mp hS)]
  rw [sum_congr rfl aux, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_log_sum hN)
    (show 0 ≤ ∑ S ∈ P.powerset, reciprocalProduct S from
      sum_nonneg fun _ _ => by unfold reciprocalProduct; positivity))
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (marked_sum P p)
    (Real.log_nonneg (by exact_mod_cast (mem_primesTo.mp hp).2.one_lt.le))

lemma squarefree_bound (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    (∑ S ∈ (primesTo N).powerset, reciprocalProduct S) ≤ 10 * Real.log N := by
  let A := (primesTo N).powerset
  let z := fun S : Finset ℕ => ∏ p ∈ S, p
  have hp (S : Finset ℕ) (hS : S ∈ A) (p : ℕ) (h : p ∈ S) : Nat.Prime p :=
    (mem_primesTo.mp (mem_powerset.mp hS h)).2
  have hz (S : Finset ℕ) (hS : S ∈ A) : 1 ≤ z S :=
    prod_pos fun p h => (hp S hS p h).pos
  have small : (∑ S ∈ A.filter (fun S => z S ≤ N ^ 4), reciprocalProduct S) ≤
      mass (Icc 1 (N ^ 4)) := by
    refine sum_injection z (fun S hS => mem_Icc.mpr ⟨hz S (mem_filter.mp hS).1,
      (mem_filter.mp hS).2⟩) ?_ ?_ (fun _ _ => by positivity)
    · intro S hS T hT e
      exact (Nat.primeFactors_prod (hp S (mem_filter.mp hS).1)).symm.trans
        ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (hp T (mem_filter.mp hT).1)))
    · intro S _
      simp [reciprocalProduct, z, Nat.cast_prod, prod_inv_distrib]
  have big : (4 * Real.log N) * (∑ S ∈ A.filter (fun S => ¬z S ≤ N ^ 4),
      reciprocalProduct S) ≤ 2 * Real.log N * ∑ S ∈ A, reciprocalProduct S := by
    rw [mul_sum]
    refine le_trans ?_ (squarefree_moment hN)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S => ¬z S ≤ N ^ 4) A) (fun S hS _ =>
      mul_nonneg (Real.log_nonneg (by exact_mod_cast hz S hS)) (by unfold reciprocalProduct; positivity)))
    refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_right ?_ (by unfold reciprocalProduct; positivity)
    have h := Real.log_le_log (show 0 < (↑(N^4 : ℕ) : ℝ) by positivity)
      (show (↑(N^4 : ℕ) : ℝ) ≤ ↑(z S) by exact_mod_cast (lt_of_not_ge (mem_filter.mp hS).2).le)
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have h := (harmonic_bounds (N^4)).2
  rw [Nat.cast_pow, Real.log_pow] at h
  norm_num at h
  have hhalf : 2 * (∑ S ∈ A.filter (fun S => ¬z S ≤ N ^ 4), reciprocalProduct S) ≤
      ∑ S ∈ A, reciprocalProduct S := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.log N by linarith)
    linarith only [big]
  change (∑ S ∈ A, reciprocalProduct S) ≤ _
  linarith only [hhalf, h, small, hl, sum_filter_add_sum_filter_not A
    (fun S => z S ≤ N ^ 4) reciprocalProduct]

lemma log_lower {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

lemma prime_upper (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) :
    mass (primesTo N) ≤ Real.log (Real.log N) + 4 := by
  let P := primesTo N
  have hw : (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) ≤ 10 * Real.log N := by
    rw [prod_one_add]
    exact squarefree_bound hN hl
  have hpos (p : ℕ) : 0 < 1 + (p : ℝ)⁻¹ := by positivity
  have h := Real.log_le_log (prod_pos fun p _ => hpos p) hw
  rw [Real.log_prod (fun p _ => (hpos p).ne'), Real.log_mul (by norm_num) (by linarith)] at h
  have h10 : Real.log 10 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3) 4
    norm_num [sum_range_succ, Nat.factorial] at h3
    linarith
  have corr : (∑ p ∈ P, (p - 1 : ℝ)⁻¹) ≤ mass P + 1 := by
    simpa using (prime_correction (P := P) (U := 1) le_rfl fun _ hp => (mem_primesTo.mp hp).2.one_lt)
  have aux : 2 * mass P ≤ (∑ p ∈ P, Real.log (1 + (p : ℝ)⁻¹)) +
      ∑ p ∈ P, (p - 1 : ℝ)⁻¹ := by
    rw [mass, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp' : (1 : ℝ) < p := by exact_mod_cast (mem_primesTo.mp hp).2.one_lt
    refine le_trans ?_ (add_le_add (log_lower (hpos p)) (le_refl _))
    have : 0 < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < p := by linarith
    field_simp
    nlinarith
  change mass P ≤ _
  linarith

lemma valuation_moment (N : ℕ) (P : Finset ℕ) (hp : p.Prime) :
    (∑ b ∈ bases N P, (b.factorization p : ℝ) * (b : ℝ)⁻¹) ≤
      (p - 1 : ℝ)⁻¹ * mass (bases N P) := by
  let B := bases N P
  let f := fun b : ℕ => (b.factorization p : ℝ) * (b : ℝ)⁻¹
  have e : ∑ b ∈ B.filter (fun b => p ∣ b), f b = ∑ b ∈ B, f b := by
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    · rename_i h
      simp [f, Nat.factorization_eq_zero_of_not_dvd h]
  have aux : (p : ℝ) * ∑ b ∈ B, f b ≤ ∑ b ∈ B, ((b : ℝ)⁻¹ + f b) := by
    rw [← e, mul_sum]
    refine sum_injection (fun b => b / p) (fun b hb =>
      div_bases hp.pos (mem_filter.mp hb).1 (mem_filter.mp hb).2) (div_inj _) ?_
      (fun _ _ => by unfold f; positivity)
    intro b hb
    obtain ⟨h,hd⟩ := mem_filter.mp hb
    have hb' := (mem_Icc.mp (mem_filter.mp h).1).1
    have hq : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb' hd) hp.pos
    have ef : b.factorization p = 1 + (b / p).factorization p := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd, Nat.factorization_mul hp.ne_zero hq.ne',
        Finsupp.add_apply, hp.factorization_self]
    have eb : (b : ℝ) = p * (↑(b / p) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have hp' := hp.pos
    unfold f
    rw [ef, eb, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp)
  rw [sum_add_distrib] at aux
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
  change (∑ b ∈ B, f b) * _ ≤ ∑ b ∈ B, (b : ℝ)⁻¹
  linarith

lemma omega_moment (hP : P ⊆ primesTo N) :
    (∑ b ∈ bases N P, (omegaCount b : ℝ) * (b : ℝ)⁻¹) ≤
      (mass (primesTo N) - mass P + 1) * mass (bases N P) := by
  let Q := primesTo N \ P
  have e (b : ℕ) (hb : b ∈ bases N P) :
      (omegaCount b : ℝ) * (b : ℝ)⁻¹ = ∑ p ∈ Q, (b.factorization p : ℝ) * (b : ℝ)⁻¹ := by
    have hs : b.primeFactors ⊆ Q := by
      intro p hp
      obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨hn,hb⟩ := mem_filter.mp hb
      exact mem_sdiff.mpr ⟨mem_primesTo.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans
        (mem_Icc.mp hn).2,h⟩, fun hh => hb p hh hd⟩
    have ho : omegaCount b = ∑ p ∈ b.primeFactors, b.factorization p := by
      unfold omegaCount tokens
      rw [card_biUnion]
      · simp [Nat.card_Icc]
      · intro p _ q _ hpq
        exact disjoint_left.mpr fun x hx hy => hpq
          ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))
    rw [ho, Nat.cast_sum, sum_mul]
    refine sum_subset hs fun p _ hp => ?_
    have hz : b.factorization p = 0 := by
      by_contra h
      exact hp (Finsupp.mem_support_iff.mpr h)
    simp [hz]
  have hc : (∑ p ∈ Q, (p - 1 : ℝ)⁻¹) ≤ mass Q + 1 := by
    simpa using (prime_correction (P := Q) (U := 1) le_rfl fun _ hp =>
      (mem_primesTo.mp (mem_sdiff.mp hp).1).2.one_lt)
  have he : mass Q + mass P = mass (primesTo N) := sum_sdiff hP
  rw [sum_congr rfl e, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show (∑ p ∈ Q, (p - 1 : ℝ)⁻¹) ≤
    mass (primesTo N) - mass P + 1 by linarith) (mass_nonneg (bases N P)))
  rw [sum_mul]
  exact sum_le_sum fun _ hp => valuation_moment N P (mem_primesTo.mp (mem_sdiff.mp hp).1).2

lemma base_lower {D : ℕ} {a : ℝ} (hP : P ⊆ primesTo N) (hD : 0 < D)
    (ha : mass (primesTo N) - mass P + 1 ≤ a) :
    (1 - a / D) * mass (bases N P) ≤ mass ((bases N P).filter fun b => omegaCount b ≤ D) := by
  let B := bases N P
  let C := B.filter fun b => ¬ omegaCount b ≤ D
  have h : (D : ℝ) * mass C ≤ a * mass B := by
    refine le_trans ?_ ((omega_moment hP).trans (mul_le_mul_of_nonneg_right ha (mass_nonneg B)))
    rw [mass, mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun b => ¬omegaCount b ≤ D) B) (fun _ _ _ => by positivity))
    exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_right
      (by exact_mod_cast (lt_of_not_ge (mem_filter.mp hb).2).le) (by positivity)
  have e : mass (B.filter fun b => omegaCount b ≤ D) + mass C = mass B :=
    sum_filter_add_sum_filter_not B (fun b => omegaCount b ≤ D) _
  have hh : mass C ≤ a / D * mass B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < D), mul_comm]
    exact h
  change (1 - a / D) * mass B ≤ mass (B.filter fun b => omegaCount b ≤ D)
  linarith

lemma scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

lemma log_growth (m : ℕ) (c : ℝ) :
    ∀ᶠ t : ℕ in atTop, c * Real.log t ^ m ≤ (t : ℝ) := by
  have h : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_atTop 0),
    ((Real.tendsto_exp_div_pow_atTop m).comp h).eventually (eventually_ge_atTop c)]
    with t ht hl he
  change c ≤ Real.exp (Real.log t) / Real.log t ^ m at he
  rw [Real.exp_log (by positivity)] at he
  exact (le_div_iff₀ (by positivity)).mp he

lemma root_cutoff {J : ℕ} (hN : 1 ≤ N) (hJ : 0 < J) :
    ∃ Y : ℕ, 1 ≤ Y ∧ Y ^ J ≤ N ∧ N < (Y+1)^J := by
  let Y := Nat.findGreatest (fun y => y ^ J ≤ N) N
  have h : 1 ^ J ≤ N := by simpa using hN
  refine ⟨Y, Nat.le_findGreatest (P := fun y => y ^ J ≤ N) hN h,
    Nat.findGreatest_spec (P := fun y => y ^ J ≤ N) hN h, ?_⟩
  exact lt_of_not_ge fun he => (Nat.findGreatest_is_greatest (P := fun y => y ^ J ≤ N)
    (show Y < Y + 1 by omega) ((Nat.le_self_pow hJ.ne' _).trans he)) he

lemma selected_lower (hN : 1 ≤ N) (hl : 1 ≤ Real.log N) (ht : 1 ≤ t) :
    Real.log (Real.log N) - 18 * Real.log t - 2 ≤ mass (selected N t) := by
  obtain ⟨Y, hY, hy, hn⟩ := root_cutoff hN (show 0 < t^10 by positivity)
  have hh : (0 : ℝ) < mass (Icc 1 Y) := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    exact lt_of_lt_of_le (Real.log_pos (by linarith)) (harmonic_bounds Y).1
  have h1 := Real.log_le_log (show (0 : ℝ) < N by positivity)
    (show (N : ℝ) ≤ ↑((Y+1)^ (t^10) : ℕ) by exact_mod_cast hn.le)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h1
  have h2 := Real.log_le_log (show 0 < Real.log N by linarith)
    (h1.trans (mul_le_mul_of_nonneg_left (harmonic_bounds Y).1 (by positivity)))
  rw [Real.log_mul (by positivity) hh.ne', Real.log_pow] at h2
  have hs : primesTo Y ⊆ selected N t ∪ Icc 1 (t^8) := by
    intro p hp
    obtain ⟨h, hp⟩ := mem_primesTo.mp hp
    by_cases hsmall : p ≤ t^8
    · exact mem_union_right _ (mem_Icc.mpr ⟨hp.pos,hsmall⟩)
    have hb := (Nat.pow_le_pow_left h (t^10)).trans hy
    exact mem_union_left _ (mem_filter.mpr ⟨mem_primesTo.mpr
      ⟨(Nat.le_self_pow (by positivity : t^10 ≠ 0) p).trans hb,hp⟩,lt_of_not_ge hsmall,hb⟩)
  have hm : mass (primesTo Y) ≤ mass (selected N t) + mass (Icc 1 (t^8)) := by
    refine (mass_mono hs).trans ?_
    have h : mass (selected N t ∪ Icc 1 (t^8)) + mass (selected N t ∩ Icc 1 (t^8)) =
        mass (selected N t) + mass (Icc 1 (t^8)) := sum_union_inter
    exact le_trans (le_add_of_nonneg_right (mass_nonneg _)) h.le
  have hh' := (harmonic_bounds (t^8)).2
  rw [Nat.cast_pow, Real.log_pow] at hh'
  norm_num at hh' h2
  linarith only [hm, hh', h2, prime_lower hY]

lemma prime_eventually : ∀ᶠ N in atTop, primeBounds N (scale N) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop 1),
    (hlog.comp scale_tendsto).eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (log_growth 1 21)] with N hN hl ht hu hg
  let t := scale N
  change 1 ≤ Real.log t at hu
  change 21 * Real.log t ^ 1 ≤ (t : ℝ) at hg
  rw [pow_one] at hg
  have hf : (t : ℝ) ≤ Real.log (Real.log N) := Nat.floor_le (Real.log_nonneg hl)
  have hf' : Real.log (Real.log N) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs : selected N t ⊆ primesTo N := filter_subset _ _
  have hu' := prime_upper hN hl
  have hlo := selected_lower hN hl (show 1 ≤ t from ht)
  have hhi := mass_mono hs
  have ha : mass (primesTo N) - mass (selected N t) + 1 ≤ 18 * Real.log t + 8 := by
    linarith
  exact ⟨(harmonic_bounds N).1, (harmonic_bounds N).2, prime_lower hN, hu',
    show 1 ≤ mass (selected N t) by linarith, abs_le.mpr ⟨by change _ ≤ mass (selected N t) - (t : ℝ); linarith,
      by change mass (selected N t) - (t : ℝ) ≤ _; linarith⟩, ha,
    base_lower hs (Nat.floor_pos.mpr (by change 1 ≤ Real.log t ^ 2; nlinarith)) ha⟩


variable {x y η a : ℝ} {k : ℕ}

lemma weight_nonneg (hx : 0 ≤ x) (k : ℕ) : 0 ≤ weight x k := by
  unfold weight
  positivity

lemma weight_sum (x : ℝ) : HasSum (weight x) 1 := by
  have h : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  simpa only [← mul_div_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    using! h.mul_left (Real.exp (-x))

lemma weight_le_one (hx : 0 ≤ x) (A : Finset ℕ) : (∑ k ∈ A, weight x k) ≤ 1 :=
  ((weight_sum x).summable.sum_le_tsum A (fun k _ => weight_nonneg hx k)).trans_eq
    (weight_sum x).tsum_eq

lemma tilt (x v : ℝ) (k : ℕ) :
    weight x k = Real.exp (x * (Real.exp v - 1) - v * k) * weight (x * Real.exp v) k := by
  unfold weight
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add,
    mul_comm (x ^ k), ← mul_assoc, ← Real.exp_add]
  ring_nf

def window (t : ℕ) (η : ℝ) :=
  (range (2*t+1)).filter fun k : ℕ => |(k : ℝ) - t| ≤ η * t

lemma central_weight (ht : 0 < t) (hη : 0 < η) (he : η ≤ 1/4)
    (hx : 0 < x) (hxt : |x - t| ≤ η * t / 4) :
    1 - 2 * Real.exp (-(t : ℝ) * η ^ 2 / 32) ≤ ∑ k ∈ window t η, weight x k := by
  let E := Real.exp (-(t : ℝ) * η ^ 2 / 32)
  let s := η / 8
  have ht' : (0 : ℝ) < t := by positivity
  have h2 : x ≤ 2 * t := by nlinarith [(abs_le.mp hxt).2]
  have bound (k : ℕ) (v : ℝ) (hv : |v| ≤ 1) (hs : v ^ 2 = η ^ 2 / 64)
      (hk : v * (x - k) ≤ -3 * η ^ 2 * t / 32) :
      weight x k ≤ E * weight (x * Real.exp v) k := by
    rw [tilt x v k]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (weight_nonneg (by positivity) k)
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2
    nlinarith only [hk, mul_le_mul_of_nonneg_left h hx.le,
      mul_le_mul_of_nonneg_left h2 (sq_nonneg v), congrArg (fun z => (t : ℝ) * z) hs]
  rw [sub_le_iff_le_add]
  apply le_of_tendsto ((weight_sum x).tendsto_sum_nat)
  filter_upwards with n
  have htail : (∑ k ∈ (range n).filter (fun k => k ∉ window t η), weight x k) ≤
      2 * E := by
    let A := (range n).filter fun k => k ∉ window t η
    calc
      _ ≤ ∑ k ∈ A, (E * weight (x * Real.exp s) k + E * weight (x * Real.exp (-s)) k) := by
        refine sum_le_sum fun k hk => ?_
        have ho : ¬ |(k : ℝ) - t| ≤ η * t := by
          intro h
          have hle : (k : ℝ) ≤ 2 * t := by nlinarith [(abs_le.mp h).2]
          have hle' : k ≤ 2 * t := by exact_mod_cast hle
          exact (mem_filter.mp hk).2 (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
        have hs : |s| ≤ 1 := abs_le.mpr (by unfold s; constructor <;> linarith)
        rcases lt_or_gt_of_ne (show (k : ℝ) - t ≠ 0 by
          intro h; apply ho; rw [h, abs_zero]; positivity) with hl | hr
        · rw [abs_of_neg hl] at ho
          refine le_add_of_nonneg_of_le (by unfold E weight; positivity)
            (bound k (-s) (by rwa [abs_neg]) (by unfold s; ring) ?_)
          unfold s
          nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hxt).1 hη.le,
            mul_le_mul_of_nonneg_left (lt_of_not_ge ho).le hη.le]
        · rw [abs_of_pos hr] at ho
          refine le_add_of_le_of_nonneg (bound k s hs (by unfold s; ring) ?_)
            (by unfold E weight; positivity)
          unfold s
          nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hxt).2 hη.le,
            mul_le_mul_of_nonneg_left (lt_of_not_ge ho).le hη.le]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, two_mul]
        exact add_le_add (mul_le_of_le_one_right (by unfold E; positivity)
          (weight_le_one (by positivity) A)) (mul_le_of_le_one_right (by unfold E; positivity)
            (weight_le_one (by positivity) A))
  rw [← sum_filter_add_sum_filter_not (range n) (fun k => k ∈ window t η)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
    (fun k _ _ => weight_nonneg hx.le k)) htail

lemma weight_compare (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (_ha : 0 ≤ a)
    (hxy : |x - y| ≤ a) (hk : |(k : ℝ) - y| ≤ 2 * η * y) :
    weight x k ≤ Real.exp (2 * η * a) * weight y k := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hl' := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)
  have hm := (le_abs_self (((k : ℝ) - y) * (x - y))).trans (by
    rw [abs_mul]
    exact mul_le_mul hk hxy (abs_nonneg _) (by positivity) :
      |((k : ℝ) - y) * (x - y)| ≤ 2 * η * y * a)
  have h : -x + k * Real.log (x / y) ≤ 2 * η * a + -y := by
    refine le_trans (add_le_add (le_refl _) hl') ?_
    field_simp
    linarith
  have e : x ^ k = Real.exp (k * Real.log (x / y)) * y ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity), div_pow, div_mul_cancel₀ _ (by positivity)]
  unfold weight
  rw [e, ← mul_assoc, ← Real.exp_add, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h)
    (by positivity)) (by positivity)

lemma shift_weight {D : ℕ} (hx : 0 < x) (hη : 0 < η) (he : η ≤ 1/4)
    (hxt : |x - t| ≤ η * t / 4) (hd : (D : ℝ) ≤ η * t / 4)
    (hk : |(k : ℝ) - t| ≤ η * t) (j : ℕ) (hj : j ≤ D) :
    (1 - 3 * η * j) * weight x k ≤ weight x (k-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
    have hjk : j + 1 ≤ k := by
      have : (j : ℝ) + 1 ≤ k := by nlinarith [(abs_le.mp hk).1, Nat.cast_nonneg (α := ℝ) t]
      exact_mod_cast this
    have hstep : (1 - 3 * η) * x ≤ ((k-j : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ k)]
      have hx' : (t : ℝ) / 2 ≤ x := by nlinarith [(abs_le.mp hxt).1]
      nlinarith [(abs_le.mp hxt).2, (abs_le.mp hk).1]
    have recu : ((k-j : ℕ) : ℝ) * weight x (k-j) = x * weight x (k-(j+1)) := by
      rw [show k-j = (k-(j+1))+1 by omega]
      unfold weight
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
      field_simp
    calc
      _ ≤ (1 - 3 * η) * ((1 - 3 * η * j) * weight x k) := by
        rw [← mul_assoc, Nat.cast_succ]
        apply mul_le_mul_of_nonneg_right _ (weight_nonneg hx.le _)
        nlinarith [mul_nonneg (sq_nonneg η) (Nat.cast_nonneg (α := ℝ) j)]
      _ ≤ (1 - 3 * η) * weight x (k-j) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
      _ ≤ _ := by
        apply le_of_mul_le_mul_left _ hx
        rw [← recu, ← mul_assoc, mul_comm x]
        exact mul_le_mul_of_nonneg_right hstep (weight_nonneg hx.le _)

lemma window_error {δ : ℝ} (ht : 3 ≤ t) (hx : 0 < x)
    (hw : 1 - δ ≤ ∑ k ∈ window t η, weight x k) (r : ℕ) :
    (∑ k ∈ range (2*t+1), weight x k * density r (t^3) k) ≤
      (∑ k ∈ window t η, weight x k * density r (t^3) k) + δ := by
  let I := window t η
  let A := range (2*t+1)
  have hs : I ⊆ A := filter_subset _ _
  have he : (∑ k ∈ A \ I, weight x k) ≤ δ := by
    linarith only [weight_le_one hx.le A, sum_sdiff (f := weight x) hs, hw]
  rw [← sum_sdiff (f := fun k => weight x k * density r (t^3) k) hs, add_comm]
  refine add_le_add (le_refl _) (le_trans (sum_le_sum ?_) he)
  intro k hk
  exact mul_le_of_le_one_right (weight_nonneg hx.le _) (density_le_one _
    (layers_le ht (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hk).1))))

lemma poisson_estimates {D : ℕ} (hr : 2 ≤ r) (ht : 3 ≤ t) (hη : 0 < η) (he : η ≤ 1/4)
    (ha : 0 ≤ a) (hsmall : a ≤ η * t / 4) (hd : (D : ℝ) ≤ η * t / 4)
    (hprod : 3 * η * D ≤ 1) (hxt : |x - t| ≤ a) :
    let δ := 2 * Real.exp (-(t : ℝ) * η ^ 2 / 32)
    let α := 2 * η * a
    let K := 2 * t
    1 - δ ≤ (∑ k ∈ range (K + 1), weight x k) ∧
    (1 - δ) / (t : ℝ) ^ 3 ≤ profile r t ∧
    (∑ k ∈ range (K + 1), weight x k * density r (t ^ 3) k) ≤
      Real.exp α * profile r t + δ ∧
    ∀ j ≤ D, Real.exp (-α) * (1 - 3 * η * D) * (profile r t - δ) ≤
      ∑ k ∈ range (K - j + 1), weight x k * density r (t ^ 3) (k + j) := by
  intro δ α K
  let I := window t η
  let d := density r (t^3)
  have ht0 : 0 < t := by omega
  have ht' : (0 : ℝ) < t := by positivity
  have hxt' := hxt.trans hsmall
  have hx : 0 < x := by nlinarith [(abs_le.mp hxt').1]
  have h1 := central_weight ht0 hη he hx hxt'
  have h2 := central_weight ht0 hη he ht' (by rw [sub_self, abs_zero]; positivity)
  have hs : I ⊆ range (K+1) := filter_subset _ _
  have hc : (∑ k ∈ I, weight t k * d k) ≤ profile r t :=
    sum_le_sum_of_subset_of_nonneg hs fun k _ _ =>
      mul_nonneg (weight_nonneg ht'.le k) (density_nonneg _ _ _)
  refine ⟨h1.trans (sum_le_sum_of_subset_of_nonneg hs fun k _ _ => weight_nonneg hx.le k),
    ?_, (window_error ht hx h1 r).trans (add_le_add ?_ (le_refl _)), ?_⟩
  · have hle : 1 - δ ≤ ∑ k ∈ range (K+1), weight t k :=
      h2.trans (sum_le_sum_of_subset_of_nonneg hs fun k _ _ => weight_nonneg ht'.le k)
    refine (div_le_div_of_nonneg_right hle (by positivity : 0 ≤ (t : ℝ)^3)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg ht'.le _)
    have h := density_lower (show 1 ≤ r by omega) (show 0 < t^3 by positivity)
      (layers_le ht (Nat.le_of_lt_succ (mem_range.mp hk)))
    simpa only [Nat.cast_pow] using h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Real.exp_pos α).le)
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_compare hx ht' hη ha hxt
      ((mem_filter.mp hk).2.trans (by nlinarith))) (density_nonneg _ _ _)
  · intro j hj
    have hβ : 0 ≤ 1 - 3 * η * D := by linarith
    have hlow : profile r t - δ ≤ ∑ k ∈ I, weight t k * d k :=
      sub_le_iff_le_add.mpr (window_error ht ht' h2 r)
    refine le_trans (mul_le_mul_of_nonneg_left hlow (mul_nonneg (Real.exp_pos _).le hβ)) ?_
    have hjk (k : ℕ) (hk : k ∈ I) : j ≤ k := by
      have h : (D : ℝ) ≤ k := by nlinarith [(abs_le.mp (mem_filter.mp hk).2).1]
      exact hj.trans (by exact_mod_cast h)
    rw [mul_sum]
    refine sum_injection (fun k => k-j) ?_ ?_ ?_
      (fun k _ => mul_nonneg (weight_nonneg hx.le k) (density_nonneg _ _ _))
    · intro k hk
      have h := mem_range.mp (hs hk)
      exact mem_range.mpr (by omega)
    · intro k hk l hl h
      have := hjk k hk
      have := hjk l hl
      dsimp at h
      omega
    · intro k hk
      rw [Nat.sub_add_cancel (hjk k hk), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (density_nonneg _ _ _)
      have hki := (mem_filter.mp hk).2
      have hkx : |(k : ℝ) - x| ≤ 2 * η * x := by
        have htx : (t : ℝ) * (5/8) ≤ x := by nlinarith [(abs_le.mp hxt').1]
        rw [abs_le]
        constructor <;> nlinarith [(abs_le.mp hki).1, (abs_le.mp hki).2,
          (abs_le.mp hxt').1, (abs_le.mp hxt').2]
      have hr' : weight t k ≤ Real.exp α * weight x k :=
        weight_compare ht' hx hη ha (by rwa [abs_sub_comm]) hkx
      have hrev : Real.exp (-α) * weight t k ≤ weight x k := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        exact hr'
      rw [mul_comm (Real.exp (-α)), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hrev hβ).trans
        ((mul_le_mul_of_nonneg_right (by
          have hj' : (j : ℝ) ≤ D := by exact_mod_cast hj
          nlinarith : 1 - 3 * η * D ≤ 1 - 3 * η * j) (weight_nonneg hx.le k)).trans
          (shift_weight hx hη he hxt' hd hki j hj))

-- Section 5, estimates (6)–(7).
lemma poisson_eventually (hr : 2 ≤ r) :
    ∀ᶠ t : ℕ in atTop, ∀ x : ℝ, |x - t| ≤ 18 * Real.log t + 8 → poissonBounds r t x := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hlog.eventually (eventually_ge_atTop 20),
    log_growth 5 4] with t ht hu hg
  intro x hx
  let u := Real.log t
  change 20 ≤ u at hu
  change 4 * u ^ 5 ≤ (t : ℝ) at hg
  have hu0 : 0 < u := by linarith
  have hu3 : 4 ≤ u ^ 3 := by nlinarith [show 1 ≤ u ^ 2 by nlinarith]
  have hd := Nat.floor_le (sq_nonneg u)
  have hs : u^2 ≤ (u ^ 3)⁻¹ * t / 4 := by
    rw [inv_mul_eq_div, ← div_mul_eq_div_div, le_div_iff₀ (by positivity)]
    linarith
  refine poisson_estimates (η := (u ^ 3)⁻¹) (D := ⌊u ^ 2⌋₊) hr ht (by positivity)
    ?_ (by change 0 ≤ 18 * u + 8; positivity) ?_ (hd.trans hs) ?_ hx
  · rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hu3
  · exact le_trans (show 18 * u + 8 ≤ u^2 by nlinarith) hs
  · rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]


-- Section 6. Mark one prime and then delete it.
def elem (P : Finset ℕ) (k : ℕ) := ∑ S ∈ P.powersetCard k, reciprocalProduct S

lemma elem_step (P : Finset ℕ) (k : ℕ) :
    ((k : ℝ) + 1) * elem P (k+1) =
      ∑ S ∈ P.powersetCard k, reciprocalProduct S * (mass P - mass S) := by
  have left (S) (hS : S ∈ P.powersetCard (k+1)) :
      ((k : ℝ) + 1) * reciprocalProduct S =
      ∑ p ∈ P, if p ∈ S then reciprocalProduct S else 0 := by
    obtain ⟨hs, he⟩ := mem_powersetCard.mp hS
    rw [← sum_filter, show P.filter (· ∈ S) = S by ext p; simp; exact fun h => hs h,
      sum_const, nsmul_eq_mul, he, Nat.cast_add, Nat.cast_one]
  have right (S) (hS : S ∈ P.powersetCard k) :
      reciprocalProduct S * (mass P - mass S) =
      ∑ p ∈ P, if p ∉ S then reciprocalProduct S * (p : ℝ)⁻¹ else 0 := by
    rw [mass, mass, ← sum_sdiff_eq_sub (mem_powersetCard.mp hS).1, mul_sum, ← sum_filter,
      show P.filter (· ∉ S) = P \ S by ext; simp]
  rw [elem, mul_sum, sum_congr rfl left, sum_congr rfl right, sum_comm,
    sum_comm (s := P.powersetCard k)]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun S _ => S.erase p) (fun S _ => insert p S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hs, he⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,
      by rw [card_erase_of_mem (mem_filter.mp hS).2, he, Nat.add_sub_cancel]⟩,
      notMem_erase _ _⟩
  · intro S hS
    obtain ⟨hs, he⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hp hs,
      by rw [card_insert_of_notMem (mem_filter.mp hS).2, he]⟩, mem_insert_self _ _⟩
  · exact fun S hS => insert_erase (mem_filter.mp hS).2
  · exact fun S hS => erase_insert (mem_filter.mp hS).2
  · exact fun S hS => (prod_erase_mul S (fun p => (p : ℝ)⁻¹) (mem_filter.mp hS).2).symm

/-- Estimate (8), keeping the loss linear in the current layer during induction. -/
lemma elem_bound {K : ℕ} (hU : 1 ≤ U) (hp : ∀ p ∈ P, U < p)
    (hm : 1 ≤ mass P) (hk : k ≤ K) :
    (1 - k * ((K : ℝ) / U)) * (mass P ^ k / k.factorial) ≤ elem P k ∧
      elem P k ≤ mass P ^ k / k.factorial := by
  induction k with
  | zero => simp [elem, reciprocalProduct]
  | succ k ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    let c := (K : ℝ) / U
    have hc : 0 ≤ c := by unfold c; positivity
    have h0 := mass_nonneg P
    have hs (S) (hS : S ∈ P.powersetCard k) : mass S ≤ c * mass P := by
      obtain ⟨hsub, he⟩ := mem_powersetCard.mp hS
      refine le_trans ?_ (le_mul_of_one_le_right hc hm)
      calc
        _ ≤ ∑ _p ∈ S, (U : ℝ)⁻¹ := sum_le_sum fun p h =>
          inv_anti₀ (by positivity) (by exact_mod_cast (hp p (hsub h)).le)
        _ ≤ c := by
          rw [sum_const, nsmul_eq_mul, he, mul_comm, inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega))
            (by positivity)
    have hsum : (∑ S ∈ P.powersetCard k, reciprocalProduct S * mass S) ≤
        elem P k * (c * mass P) := by
      rw [elem, sum_mul]
      exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hs S hS)
        (by unfold reciprocalProduct; positivity)
    have he := elem_step P k
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul] at he
    have hf : ((k : ℝ) + 1) * (mass P ^ (k+1) / (k+1).factorial) =
        mass P ^ k / k.factorial * mass P := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    have hlow := mul_le_mul_of_nonneg_right hl h0
    have hhigh := mul_le_mul_of_nonneg_right hu h0
    have hcost := hsum.trans (mul_le_mul_of_nonneg_right hu (mul_nonneg hc h0))
    rw [← show elem P k = ∑ S ∈ P.powersetCard k, reciprocalProduct S from rfl] at he
    constructor
    · apply (mul_le_mul_iff_right₀ hpos).mp
      rw [mul_left_comm, hf, he, Nat.cast_add, Nat.cast_one]
      dsimp [c] at hcost
      linarith only [hlow, hcost]
    · apply (mul_le_mul_iff_right₀ hpos).mp
      rw [hf, he]
      exact (sub_le_self _ (sum_nonneg fun S _ => mul_nonneg
        (by unfold reciprocalProduct; positivity) (mass_nonneg S))).trans hhigh


def R (N t : ℕ) := mass (bases N (selected N t)) * Real.exp (mass (selected N t))
def beta (N t : ℕ) := (Real.log N)⁻¹ + (2 * (t : ℝ)) / (t : ℝ)^10
def rho (t : ℕ) := (2 * (t : ℝ)) ^ 2 / (t : ℝ)^8

lemma sel_prime {p} (h : p ∈ selected N t) : Nat.Prime p :=
  (mem_primesTo.mp (mem_filter.mp h).1).2

lemma prod_pos_nat {S : Finset ℕ} (hs : S ⊆ selected N t) : 0 < ∏ p ∈ S, p :=
  prod_pos fun _ h => (sel_prime (hs h)).pos

lemma recover {b : ℕ} {S : Finset ℕ} (hb : b ∈ bases N (selected N t))
    (hs : S ⊆ selected N t) :
    (b * ∏ p ∈ S, p).primeFactors ∩ selected N t = S := by
  obtain ⟨hb, hd⟩ := mem_filter.mp hb
  rw [Nat.primeFactors_mul (Nat.ne_of_gt (mem_Icc.mp hb).1) (prod_pos_nat hs).ne',
    Nat.primeFactors_prod (fun _ h => sel_prime (hs h))]
  ext p
  rw [mem_inter, mem_union]
  exact ⟨fun h => h.1.resolve_left fun hp => hd p h.2 (Nat.mem_primeFactors.mp hp).2.1,
    fun h => ⟨Or.inr h, hs h⟩⟩

/-- Sum over all bases and sets of at most `2*t` selected primes, before truncating at `N`. -/
def packets (N t : ℕ) (f : ℕ → ℝ) :=
  let P := selected N t
  ∑ b ∈ bases N P, (b : ℝ)⁻¹ * ∑ k ∈ range (2*t+1),
    ∑ S ∈ P.powersetCard k, f (b * ∏ p ∈ S, p) * reciprocalProduct S

lemma packet_sum (N t : ℕ) (f : ℕ → ℝ) :
    packets N t f =
    ∑ z ∈ bases N (selected N t) ×ˢ ((selected N t).powerset.filter
      fun S => S.card ≤ 2*t), f (z.1 * ∏ p ∈ z.2, p) * (↑(z.1 * ∏ p ∈ z.2, p) : ℝ)⁻¹ := by
  let P := selected N t
  let A := P.powerset.filter fun S => S.card ≤ 2*t
  have hm : ∀ S ∈ A, S.card ∈ range (2*t+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have he : A.filter (fun S => S.card = k) = P.powersetCard k := by
    ext S
    simp only [A, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Nat.le_of_lt_succ
      (mem_range.mp hk)⟩, h.2⟩⟩
  rw [he, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Nat.cast_mul, mul_inv, Nat.cast_prod, reciprocalProduct, prod_inv_distrib]
  ring

/-- Weighted form of (9). Count products up to `Z` and add the complementary weight up to `N`.
Injectivity charges the interval beyond `N` only once. -/
lemma packet_cutoff (hN : 1 ≤ N) (ht : 1 ≤ t) (hl : 0 < Real.log N)
    (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h1 : ∀ n, f n ≤ 1) :
    packets N t f + (∑ n ∈ Icc 1 N, (1 - f n) * (n : ℝ)⁻¹) ≤
      (1 + beta N t) * Real.log N := by
  let J := t^10
  have hj : 0 < J := by unfold J; positivity
  obtain ⟨Z, hz, hu, hl'⟩ := root_cutoff (N := N ^ (J + 2*t)) (one_le_pow₀ hN) hj
  have hbound (z : ℕ) (h : z ^ J ≤ N ^ (J + 2*t)) : z ≤ Z :=
    Nat.le_of_lt_succ (lt_of_not_ge fun hn => (h.trans_lt hl').not_ge (Nat.pow_le_pow_left hn J))
  have hn := hbound N (Nat.pow_le_pow_right hN (by omega))
  have hp : packets N t f ≤ ∑ n ∈ Icc 1 Z, f n * (n : ℝ)⁻¹ := by
    rw [packet_sum]
    refine sum_injection (fun z => z.1 * ∏ p ∈ z.2, p) ?_ ?_ (fun _ _ => le_rfl)
      (fun n _ => mul_nonneg (h0 n) (by positivity))
    · rintro ⟨b,S⟩ h
      obtain ⟨hb, hs⟩ := mem_product.mp h
      obtain ⟨hb0, hbn⟩ := mem_Icc.mp (mem_filter.mp hb).1
      obtain ⟨hs, hk⟩ := mem_filter.mp hs
      have hsub := mem_powerset.mp hs
      refine mem_Icc.mpr ⟨Nat.mul_pos hb0 (prod_pos_nat hsub), hbound _ ?_⟩
      dsimp
      rw [mul_pow, pow_add, ← prod_pow]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left hbn J) ?_
      calc
        _ ≤ ∏ _p ∈ S, N := prod_le_prod' fun p h => (mem_filter.mp (hsub h)).2.2
        _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hN hk
    · rintro ⟨b,S⟩ h ⟨c,T⟩ h' e
      obtain ⟨hb, hs⟩ := mem_product.mp h
      obtain ⟨hc, ht'⟩ := mem_product.mp h'
      have hS := mem_powerset.mp (mem_filter.mp hs).1
      have hT := mem_powerset.mp (mem_filter.mp ht').1
      change b * (∏ p ∈ S, p) = c * (∏ p ∈ T, p) at e
      dsimp only at hb hc hS hT
      have he : S = T := by rw [← recover hb hS, e, recover hc hT]
      subst T
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right (prod_pos_nat hS) e) rfl
  have hc : (∑ n ∈ Icc 1 N, (1 - f n) * (n : ℝ)⁻¹) ≤
      ∑ n ∈ Icc 1 Z, (1 - f n) * (n : ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn)
      fun n _ _ => mul_nonneg (sub_nonneg.mpr (h1 n)) (by positivity)
  have hlog := Real.log_le_log (show (0 : ℝ) < ↑(Z ^ J) by positivity)
    (show (↑(Z ^ J) : ℝ) ≤ ↑(N ^ (J + 2*t)) by exact_mod_cast hu)
  simp only [Nat.cast_pow, Real.log_pow, J, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlog
  refine (add_le_add hp hc).trans ?_
  rw [← sum_add_distrib]
  simp_rw [← add_mul, add_sub_cancel, one_mul]
  refine (harmonic_bounds Z).2.trans ?_
  unfold beta
  field_simp
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < t by positivity)).mp
  linarith only [hlog]


def delta (t : ℕ) := 2 * Real.exp (-(t : ℝ) * ((Real.log t ^ 3)⁻¹) ^ 2 / 32)
def alpha (t : ℕ) := 2 * (Real.log t ^ 3)⁻¹ * (18 * Real.log t + 8)
def shiftLoss (t : ℕ) := 3 * (Real.log t ^ 3)⁻¹ * (⌊Real.log t ^ 2⌋₊ : ℝ)
def baseLoss (t : ℕ) := (18 * Real.log t + 8) / (⌊Real.log t ^ 2⌋₊ : ℝ)
def err (N t : ℕ) := beta N t + rho t + delta t + ((t : ℝ)^8)⁻¹

lemma elem_low (ht : 1 ≤ t) (hm : 1 ≤ mass (selected N t)) (hk : k ≤ 2*t) :
    (1 - rho t) * Real.exp (mass (selected N t)) * weight (mass (selected N t)) k ≤
      elem (selected N t) k := by
  have h := elem_bound (U := t^8) (one_le_pow₀ ht)
    (fun _ h => (mem_filter.mp h).2.1) hm hk
  have hx := mass_nonneg (selected N t)
  refine le_trans ?_ h.1
  rw [mul_assoc, weight, ← mul_div_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (by positivity)
  push_cast
  unfold rho
  rw [sq, mul_div_assoc (2 * (t : ℝ))]
  exact mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * t by exact_mod_cast hk) (by positivity)

lemma R_nonneg (N t : ℕ) : 0 ≤ R N t :=
  mul_nonneg (mass_nonneg _) (Real.exp_pos _).le

lemma R_lower (hN : 1 ≤ N) (ht : 1 ≤ t) :
    (1 - ((t : ℝ)^8)⁻¹) * Real.log N ≤ R N t := by
  have h := prime_correction (P := selected N t) (U := t^8) (one_le_pow₀ ht)
    (fun _ h => (mem_filter.mp h).2.1)
  rw [Nat.cast_pow] at h
  have hl := Real.log_le_log (show (0 : ℝ) < N by positivity)
    (show (N : ℝ) ≤ N + 1 by linarith)
  have hh := (hl.trans (harmonic_bounds N).1).trans
    ((sieve_mass N (P := selected N t) (fun _ h => sel_prime h)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (mass_nonneg _)))
  rw [Real.exp_add, mul_comm (Real.exp _), mul_assoc, mul_comm (Real.exp (mass _))] at hh
  have hle : 1 - ((t : ℝ)^8)⁻¹ ≤ Real.exp (-((t : ℝ)^8)⁻¹) := by
    linarith only [Real.add_one_le_exp (-((t : ℝ)^8)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by exact_mod_cast hN))) ?_
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hh

lemma packet_full (ht : 1 ≤ t) (hm : 1 ≤ mass (selected N t))
    (hw : poissonBounds r t (mass (selected N t))) (hrho : 0 ≤ 1 - rho t) :
    (1 - rho t) * (1 - delta t) * R N t ≤ packets N t (fun _ => 1) := by
  let P := selected N t
  have h : (1 - rho t) * Real.exp (mass P) * (1 - delta t) ≤
      ∑ k ∈ range (2*t+1), elem P k := by
    refine le_trans (mul_le_mul_of_nonneg_left hw.1 (mul_nonneg hrho (Real.exp_pos _).le)) ?_
    rw [mul_sum]
    exact sum_le_sum fun _ hk => elem_low ht hm (Nat.le_of_lt_succ (mem_range.mp hk))
  unfold packets R
  simp only [one_mul, ← sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (mass_nonneg (bases N P)))
  unfold P mass
  apply le_of_eq
  ring

/-- Normalization and exceptional mass, (10)–(11), with `log N` as the reference mass. -/
lemma packet_estimates (hN : 1 ≤ N) (hl : 0 < Real.log N) (ht : 1 ≤ t)
    (hm : 1 ≤ mass (selected N t)) (hw : poissonBounds r t (mass (selected N t)))
    (hrho : 0 ≤ 1 - rho t) (hd : 0 ≤ 1 - delta t) :
    (1 - rho t) * (1 - delta t) * R N t ≤ (1 + beta N t) * Real.log N ∧
    (1 + beta N t) * Real.log N - packets N t (fun _ => 1) ≤ err N t * Real.log N := by
  have hf := packet_full ht hm hw hrho
  have hu := packet_cutoff hN ht hl (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [sub_self, zero_mul, sum_const_zero, add_zero] at hu
  refine ⟨hf.trans hu, ?_⟩
  have h0 : 0 ≤ rho t := by unfold rho; positivity
  have h1 : 0 ≤ delta t := by unfold delta; positivity
  have h2 : 0 ≤ ((t : ℝ)^8)⁻¹ := by positivity
  have he : 1 - rho t - delta t - ((t : ℝ)^8)⁻¹ ≤
      (1 - rho t) * (1 - delta t) * (1 - ((t : ℝ)^8)⁻¹) := by
    have h3 : (1 - rho t) * (1 - delta t) ≤ 1 :=
      (mul_le_of_le_one_right hrho (by linarith)).trans (by linarith)
    linarith only [mul_nonneg h0 h1, mul_le_mul_of_nonneg_right h3 h2]
  have hh := mul_le_mul_of_nonneg_left (R_lower hN ht) (mul_nonneg hrho hd)
  unfold err
  linarith only [hf, hh, mul_le_mul_of_nonneg_right he hl.le]


-- Section 7. Apply the same cutoff to a complement and to shifted densities.
def memberWeight (A : Finset ℕ) (n : ℕ) : ℝ := if n ∈ A then 1 else 0

lemma upper_sum (hr : 2 ≤ r) (ht : 3 ≤ t) (hm : 1 ≤ mass (selected N t))
    (hw : poissonBounds r t (mass (selected N t)))
    {A : Finset ℕ} (ha : Erdos538.Admissible r N A) :
    packets N t (memberWeight A) ≤ R N t * (Real.exp (alpha t) * profile r t + delta t) := by
  let P := selected N t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw.2.2.1 (R_nonneg N t))
  unfold R packets
  dsimp only
  rw [mul_assoc, mass, sum_mul]
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h := arith_upper hr (layers_le ht (Nat.le_of_lt_succ (mem_range.mp hk))) ha
    (P := P) (fun _ h => sel_prime h) (by unfold P; linarith) b
  simp only [arithFamily, sum_filter, Nat.cast_prod] at h
  simp only [memberWeight, ite_mul, one_mul, zero_mul, reciprocalProduct, prod_inv_distrib]
  refine h.trans_eq ?_
  unfold P weight
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero]
  ring

lemma final_upper (hr : 2 ≤ r) (hN : 1 ≤ N) (hl : 0 < Real.log N)
    (ht : 3 ≤ t) (hm : 1 ≤ mass (selected N t)) (hw : poissonBounds r t (mass (selected N t)))
    (hc : (1 + beta N t) * Real.log N - packets N t (fun _ => 1) ≤ err N t * Real.log N) :
    Erdos538.maxMass r N ≤
      R N t * (Real.exp (alpha t) * profile r t + delta t) + err N t * Real.log N := by
  apply maxMass_le
  intro A ha
  have h := packet_cutoff hN (show 1 ≤ t by omega) hl (fun n => 1 - memberWeight A n)
    (by intro n; unfold memberWeight; split <;> norm_num)
    (by intro n; unfold memberWeight; split <;> norm_num)
  have hp : packets N t (fun n => 1 - memberWeight A n) =
      packets N t (fun _ => 1) - packets N t (memberWeight A) := by
    rw [packet_sum, packet_sum, packet_sum]
    simp only [sub_mul, sum_sub_distrib]
  have he : (Icc 1 N).filter (· ∈ A) = A := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_Icc.mpr (ha.1 n h),h⟩⟩
  rw [hp] at h
  simp only [sub_sub_cancel, memberWeight, ite_mul, one_mul, zero_mul, ← sum_filter, he] at h
  change packets N t (fun _ => 1) - packets N t (memberWeight A) + mass A ≤ _ at h
  linarith only [h, hc, upper_sum hr ht hm hw ha]

def payoff (r t n : ℕ) := if omegaCount n ≤ 2*t then density r (t^3) (omegaCount n) else 0

lemma payoff_nonneg (r t n : ℕ) : 0 ≤ payoff r t n := by
  unfold payoff
  split
  · exact density_nonneg _ _ _
  · exact le_rfl

lemma payoff_sum (hr : 2 ≤ r) (hN : 1 ≤ N) (hl : 0 < Real.log N)
    (ht : 3 ≤ t) :
    (1 - 2 / (t : ℝ)) * (packets N t (payoff r t) - beta N t * Real.log N) ≤
      Erdos538.maxMass r N := by
  have h1 (n : ℕ) : payoff r t n ≤ 1 := by
    unfold payoff
    split
    · exact density_le_one _ (layers_le ht ‹_›)
    · exact zero_le_one
  have h := packet_cutoff hN (show 1 ≤ t by omega) hl _ (payoff_nonneg r t) h1
  have hm := (Real.log_le_log (show (0 : ℝ) < N by positivity)
    (show (N : ℝ) ≤ N + 1 by linarith)).trans (harmonic_bounds N).1
  have h0 : 0 ≤ 1 - 2 / (t : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 2 ≤ t by omega)))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) (maxMass_lower hr ht N)
  simp only [sub_mul, one_mul, sum_sub_distrib, payoff, ite_mul, zero_mul, ← sum_filter] at h
  unfold mass at hm
  unfold eligible
  linarith only [h, hm]

lemma omega_prod {S : Finset ℕ} {b : ℕ} (hb : 0 < b) (hs : S ⊆ selected N t) :
    omegaCount (b * ∏ p ∈ S, p) = omegaCount b + S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hS := (insert_subset_iff.mp hs).2
    rw [prod_insert hp, mul_left_comm, omega_mul_prime (sel_prime (hs (mem_insert_self _ _)))
      (Nat.mul_pos hb (prod_pos_nat hS)).ne', ih hS, card_insert_of_notMem hp, add_assoc]

def lowerFactor (t : ℕ) := (1 - rho t) * (1 - baseLoss t) *
  Real.exp (-alpha t) * (1 - shiftLoss t)

lemma lower_sum (ht : 3 ≤ t) (hp : primeBounds N t)
    (hw : poissonBounds r t (mass (selected N t))) (hrho : 0 ≤ 1 - rho t)
    (hs : 0 ≤ 1 - shiftLoss t) (hf : delta t ≤ profile r t)
    (hd : ⌊Real.log t ^ 2⌋₊ ≤ 2*t) :
    lowerFactor t * R N t * (profile r t - delta t) ≤ packets N t (payoff r t) := by
  let P := selected N t
  let D := ⌊Real.log t ^ 2⌋₊
  let B := bases N P
  let C := (1 - rho t) * Real.exp (mass P)
  let V := Real.exp (-alpha t) * (1 - shiftLoss t) * (profile r t - delta t)
  have hC : 0 ≤ C := mul_nonneg hrho (Real.exp_pos _).le
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (Real.exp_pos _).le hs) (sub_nonneg.mpr hf)
  obtain ⟨_, _, _, _, hm, _, _, hb⟩ := hp
  have hnn (b k : ℕ) : 0 ≤ ∑ S ∈ P.powersetCard k,
      payoff r t (b * ∏ p ∈ S, p) * reciprocalProduct S :=
    sum_nonneg fun _ _ => mul_nonneg (payoff_nonneg _ _ _) (by unfold reciprocalProduct; positivity)
  have hbase : (1 - baseLoss t) * mass B ≤ mass (B.filter fun b => omegaCount b ≤ D) := hb
  calc
    _ = (1 - baseLoss t) * mass B * (C * V) := by
      unfold lowerFactor R B C V P
      ring
    _ ≤ mass (B.filter fun b => omegaCount b ≤ D) * (C * V) :=
      mul_le_mul_of_nonneg_right hbase (mul_nonneg hC hV)
    _ ≤ _ := by
      rw [mass, sum_mul]
      unfold packets
      dsimp only
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show B.filter (fun b => omegaCount b ≤ D) ⊆ B from filter_subset _ _)
        (fun b _ _ => mul_nonneg (by positivity) (sum_nonneg fun k _ => hnn b k)))
      refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨hb, hj⟩ := mem_filter.mp hb
      have hb0 := (mem_Icc.mp (mem_filter.mp hb).1).1
      have hj' : omegaCount b ≤ 2*t := hj.trans hd
      refine (mul_le_mul_of_nonneg_left (hw.2.2.2 _ hj) hC).trans ?_
      rw [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show 2*t - omegaCount b + 1 ≤ 2*t + 1 by omega)) (fun k _ _ => hnn b k))
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right
        (elem_low (by omega : 1 ≤ t) hm (show k ≤ 2*t by omega)) (density_nonneg _ _ _)).trans ?_
      rw [elem, sum_mul]
      refine sum_le_sum fun S hS => le_of_eq ?_
      obtain ⟨hsub, he⟩ := mem_powersetCard.mp hS
      rw [payoff, omega_prod hb0 hsub, he, if_pos (by omega), add_comm (omegaCount b), mul_comm]


open scoped Topology

lemma log_nat_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma delta_small : ∀ᶠ t : ℕ in atTop, delta t ≤ 2 / (t : ℝ)^6 := by
  filter_upwards [eventually_gt_atTop 0, log_nat_top.eventually (eventually_gt_atTop 0),
    log_growth 7 320] with t ht hu hg
  change 0 < Real.log t at hu
  have he : -(t : ℝ) * ((Real.log t ^ 3)⁻¹) ^ 2 / 32 ≤ -(↑(6 : ℕ) * Real.log t) := by
    norm_num
    field_simp
    linarith only [hg, show 0 ≤ Real.log t ^ 7 by positivity]
  have h := Real.exp_le_exp.mpr he
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)] at h
  rw [delta, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

lemma err_small : ∀ᶠ N : ℕ in atTop, err N (scale N) ≤ 10 / (scale N : ℝ)^6 := by
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop 1), scale_tendsto.eventually delta_small,
    ((Real.tendsto_exp_div_pow_atTop 6).comp (tendsto_natCast_atTop_atTop.comp
      scale_tendsto)).eventually (eventually_ge_atTop 1)] with N hl ht hd he
  let t := scale N
  change 1 ≤ Real.log N at hl
  change 1 ≤ t at ht
  change 1 ≤ Real.exp t / (t : ℝ)^6 at he
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hh : (t : ℝ)^6 ≤ Real.log N := by
    refine ((one_le_div (by positivity)).mp he).trans ?_
    exact (Real.exp_le_exp.mpr (Nat.floor_le (Real.log_nonneg hl))).trans_eq
      (Real.exp_log (by linarith))
  have h1 := inv_anti₀ (show 0 < (t : ℝ)^6 by positivity) hh
  have h2 : 2 * (t : ℝ) / (t : ℝ)^10 ≤ 2 / (t : ℝ)^6 := by
    field_simp
    nlinarith [one_le_pow₀ (n := 3) ht']
  have h3 : rho t = 4 / (t : ℝ)^6 := by unfold rho; field_simp; ring
  have h4 := inv_anti₀ (show 0 < (t : ℝ)^6 by positivity)
    (pow_le_pow_right₀ ht' (show 6 ≤ 8 by decide))
  change err N t ≤ 10 / (t : ℝ)^6
  change delta t ≤ 2 / (t : ℝ)^6 at hd
  unfold err beta
  rw [h3]
  simp only [div_eq_mul_inv] at h2 hd ⊢
  linarith only [h1, h2, h4, hd]

lemma slow_losses :
    Tendsto alpha atTop (𝓝 0) ∧ Tendsto shiftLoss atTop (𝓝 0) ∧
    Tendsto baseLoss atTop (𝓝 0) := by
  have h : ∀ᶠ t : ℕ in atTop,
      (0 ≤ alpha t ∧ alpha t ≤ 52 / Real.log t) ∧
      (0 ≤ shiftLoss t ∧ shiftLoss t ≤ 52 / Real.log t) ∧
      (0 ≤ baseLoss t ∧ baseLoss t ≤ 52 / Real.log t) := by
    filter_upwards [log_nat_top.eventually (eventually_ge_atTop 2)] with t hu
    let u := Real.log t
    change 2 ≤ u at hu
    have h0 : 0 < u := by linarith
    have hd := Nat.floor_le (sq_nonneg u)
    have he := Nat.lt_floor_add_one (u^2)
    have hp : 0 < (⌊u^2⌋₊ : ℝ) := by nlinarith
    change (0 ≤ 2 * (u^3)⁻¹ * (18*u+8) ∧ 2 * (u^3)⁻¹ * (18*u+8) ≤ 52 / u) ∧
      (0 ≤ 3 * (u^3)⁻¹ * ↑⌊u^2⌋₊ ∧ 3 * (u^3)⁻¹ * ↑⌊u^2⌋₊ ≤ 52 / u) ∧
      (0 ≤ (18*u+8) / ↑⌊u^2⌋₊ ∧ (18*u+8) / ↑⌊u^2⌋₊ ≤ 52 / u)
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    all_goals field_simp; nlinarith
  have hlim : Tendsto (fun t : ℕ => 52 / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_top
  exact ⟨squeeze_zero' (h.mono fun _ e => e.1.1) (h.mono fun _ e => e.1.2) hlim,
    squeeze_zero' (h.mono fun _ e => e.2.1.1) (h.mono fun _ e => e.2.1.2) hlim,
    squeeze_zero' (h.mono fun _ e => e.2.2.1) (h.mono fun _ e => e.2.2.2) hlim⟩


lemma err_parts : ∀ᶠ N : ℕ in atTop,
    let t := scale N
    (0 ≤ beta N t ∧ beta N t ≤ err N t) ∧
    (0 ≤ rho t ∧ rho t ≤ err N t) ∧
    (0 ≤ delta t ∧ delta t ≤ err N t) ∧
    (0 ≤ ((t : ℝ)^8)⁻¹ ∧ ((t : ℝ)^8)⁻¹ ≤ err N t) := by
  filter_upwards [log_nat_top.eventually (eventually_gt_atTop 0)] with N hl
  change 0 < Real.log N at hl
  have h1 : 0 ≤ beta N (scale N) := by unfold beta; positivity
  have h2 : 0 ≤ rho (scale N) := by unfold rho; positivity
  have h3 : 0 ≤ delta (scale N) := by unfold delta; positivity
  have h4 : 0 ≤ ((scale N : ℝ)^8)⁻¹ := by positivity
  simp only [err]
  exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩, ⟨h3, by linarith⟩, ⟨h4, by linarith⟩⟩

lemma negligible {f : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, 0 ≤ f N ∧ f N ≤ err N (scale N)) :
    Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero' (h.mono fun _ e => e.1)
    ((h.and err_small).mono fun _ e => e.1.2.trans e.2) ?_
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (6 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp scale_tendsto))

lemma relative_small {f : ℕ → ℝ}
    (h : ∀ᶠ N in atTop, 0 ≤ f N ∧ f N ≤ err N (scale N))
    (hf : ∀ᶠ N in atTop, 1 / (2 * (scale N : ℝ)^3) ≤ profile r (scale N)) :
    Tendsto (fun N => f N / profile r (scale N)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun N => 20 / (scale N : ℝ)^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp scale_tendsto))
  have hb : ∀ᶠ N in atTop, 0 ≤ f N / profile r (scale N) ∧
      f N / profile r (scale N) ≤ 20 / (scale N : ℝ)^3 := by
    filter_upwards [h, hf, err_small, scale_tendsto.eventually (eventually_gt_atTop 0)]
      with N hn hp he ht
    have hpos : 0 < 1 / (2 * (scale N : ℝ)^3) := by positivity
    refine ⟨div_nonneg hn.1 (hpos.le.trans hp),
      (div_le_div₀ (by positivity) (hn.2.trans he) hpos hp).trans ?_⟩
    field_simp
    norm_num
  exact squeeze_zero' (hb.mono fun _ e => e.1) (hb.mono fun _ e => e.2) hlim

/-- Divide (12) and (13) by the positive main term. The first pair also bounds `R / log N`. -/
lemma ratio_bounds (hr : 2 ≤ r) (hN : 1 ≤ N) (hl : 0 < Real.log N) (ht : 3 ≤ t)
    (hp : primeBounds N t) (hw : poissonBounds r t (mass (selected N t)))
    (hrho : 0 < 1 - rho t) (hd : 0 < 1 - delta t) (hs : 0 ≤ 1 - shiftLoss t)
    (hf : 0 < profile r t) (he : delta t ≤ profile r t) (hj : ⌊Real.log t ^ 2⌋₊ ≤ 2*t) :
    (1 - ((t : ℝ)^8)⁻¹ ≤ R N t / Real.log N ∧
      R N t / Real.log N ≤ (1 + beta N t) / ((1 - rho t) * (1 - delta t))) ∧
    (1 - 2 / (t : ℝ)) * (lowerFactor t * (R N t / Real.log N) *
      (1 - delta t / profile r t) - beta N t / profile r t) ≤
        Erdos538.maxMass r N / (Real.log N * profile r t) ∧
    Erdos538.maxMass r N / (Real.log N * profile r t) ≤
      R N t / Real.log N * (Real.exp (alpha t) + delta t / profile r t) +
        err N t / profile r t := by
  have hm := hp.2.2.2.2.1
  have ht1 : 1 ≤ t := by omega
  obtain ⟨hu, hc⟩ := packet_estimates hN hl ht1 hm hw hrho.le hd.le
  refine ⟨⟨(le_div_iff₀ hl).mpr (R_lower hN ht1), ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ hl (mul_pos hrho hd), mul_comm (R N t)]
    exact hu
  · have h0 : 0 ≤ 1 - 2 / (t : ℝ) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 2 ≤ t by omega)))
    have h := lower_sum ht hp hw hrho.le hs he hj
    rw [le_div_iff₀ (mul_pos hl hf)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl (beta N t * Real.log N))) h0).trans
      (payoff_sum hr hN hl ht))
    apply le_of_eq
    field_simp
  · rw [div_le_iff₀ (mul_pos hl hf)]
    refine (final_upper hr hN hl ht hm hw hc).trans_eq ?_
    field_simp


-- First squeeze the normalization ratio and then the ratio in the conjecture.
lemma cutoff_equivalent (hr : 2 ≤ r)
    (hp : ∀ᶠ N in atTop, primeBounds N (scale N))
    (hw : ∀ᶠ t : ℕ in atTop, ∀ x : ℝ, |x - t| ≤ 18 * Real.log t + 8 → poissonBounds r t x) :
    Erdos538.maxMass r ~[atTop] OMA.answer r := by
  have hb := negligible (f := fun N => beta N (scale N)) (err_parts.mono fun _ h => h.1)
  have hρ := negligible (f := fun N => rho (scale N)) (err_parts.mono fun _ h => h.2.1)
  have hδ := negligible (f := fun N => delta (scale N)) (err_parts.mono fun _ h => h.2.2.1)
  have hi := negligible (f := fun N => ((scale N : ℝ)^8)⁻¹)
    (err_parts.mono fun _ h => h.2.2.2)
  have hw' : ∀ᶠ N in atTop, poissonBounds r (scale N) (mass (selected N (scale N))) := by
    filter_upwards [hp, scale_tendsto.eventually hw] with N h h'
    exact h' _ h.2.2.2.2.2.1
  have hf : ∀ᶠ N in atTop, 1 / (2 * (scale N : ℝ)^3) ≤ profile r (scale N) := by
    filter_upwards [hw', hδ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
      with N h hd
    change delta (scale N) < 1/2 at hd
    refine le_trans ?_ h.2.1
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (by change 1 / 2 ≤ 1 - delta (scale N); linarith)
      (by positivity)
  have hbr := relative_small (f := fun N => beta N (scale N)) (err_parts.mono fun _ h => h.1) hf
  have hdr := relative_small (f := fun N => delta (scale N))
    (err_parts.mono fun _ h => h.2.2.1) hf
  have her := relative_small (f := fun N => err N (scale N))
    (err_parts.mono fun _ h => ⟨h.1.1.trans h.1.2, le_rfl⟩) hf
  obtain ⟨ha, hs, hB⟩ := slow_losses
  have hα := ha.comp scale_tendsto
  have hS := hs.comp scale_tendsto
  have hbase := hB.comp scale_tendsto
  have hbounds : ∀ᶠ N in atTop,
      let t := scale N
      (1 - ((t : ℝ)^8)⁻¹ ≤ R N t / Real.log N ∧
        R N t / Real.log N ≤ (1 + beta N t) / ((1 - rho t) * (1 - delta t))) ∧
      (1 - 2 / (t : ℝ)) * (lowerFactor t * (R N t / Real.log N) *
        (1 - delta t / profile r t) - beta N t / profile r t) ≤
          (Erdos538.maxMass r / OMA.answer r) N ∧
      (Erdos538.maxMass r / OMA.answer r) N ≤
        R N t / Real.log N * (Real.exp (alpha t) + delta t / profile r t) +
          err N t / profile r t := by
    filter_upwards [eventually_ge_atTop 3, log_nat_top.eventually (eventually_gt_atTop 0),
      scale_tendsto.eventually (eventually_ge_atTop 3), hp, hw', hf,
      hρ.eventually (gt_mem_nhds zero_lt_one), hδ.eventually (gt_mem_nhds zero_lt_one),
      hS.eventually (gt_mem_nhds zero_lt_one), hdr.eventually (gt_mem_nhds zero_lt_one),
      scale_tendsto.eventually (log_growth 2 1)] with N hN hl ht h h' hf' h1 h2 h3 h4 hg
    have hpos : 0 < profile r (scale N) := lt_of_lt_of_le (by positivity) hf'
    have he : OMA.answer r N = Real.log N * profile r (scale N) :=
      if_neg (not_or.mpr ⟨not_lt.mpr hN, not_lt.mpr ht⟩)
    dsimp only [Pi.div_apply]
    rw [he]
    refine ratio_bounds hr (by omega) hl ht h h' (sub_pos.mpr h1) (sub_pos.mpr h2)
      (sub_nonneg.mpr (le_of_lt h3)) hpos ((div_lt_one hpos).mp h4).le ?_
    have hh : Real.log (scale N) ^ 2 ≤ (scale N : ℝ) := by simpa using hg
    have hh' := (Nat.floor_le (sq_nonneg _)).trans hh
    have : ⌊Real.log (scale N)^2⌋₊ ≤ scale N := by exact_mod_cast hh'
    omega
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hR : Tendsto (fun N => R N (scale N) / Real.log N) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
      (hbounds.mono fun _ h => h.1.1) (hbounds.mono fun _ h => h.1.2)
    · simpa using hconst.sub hi
    · simpa using! (hconst.add hb).div ((hconst.sub hρ).mul (hconst.sub hδ)) (by norm_num)
  have hL : Tendsto (fun N => lowerFactor (scale N)) atTop (𝓝 1) := by
    simpa [lowerFactor, Function.comp_def] using
      (((hconst.sub hρ).mul (hconst.sub hbase)).mul hα.neg.rexp).mul (hconst.sub hS)
  have ht : Tendsto (fun N => 2 / (scale N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp scale_tendsto)
  apply isEquivalent_of_tendsto_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_
    (hbounds.mono fun _ h => h.2.1) (hbounds.mono fun _ h => h.2.2)
  · simpa using (hconst.sub ht).mul (((hL.mul hR).mul (hconst.sub hdr)).sub hbr)
  · simpa [Function.comp_def] using (hR.mul (hα.rexp.add hdr)).add her

end Erdos538Proof

theorem OMA.solution :
    Erdos538.erdos_538.answer = OMA.answer → type_of% @Erdos538.erdos_538 := by
  intro he r hr
  rw [he]
  exact Erdos538Proof.cutoff_equivalent hr Erdos538Proof.prime_eventually
    (Erdos538Proof.poisson_eventually hr)
