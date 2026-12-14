import OMAStatements.S_arxiv_1807_04826
import Mathlib

/-!
# Reduction by lattice directions

For one direction, an endpoint sweep gives a cover and matching of the
same size. Taking the union of covers for several directions gives
the claimed bound whenever at most r−1 directions suffice.

The statement allows several segments on one supporting line. At matching
number one, overlapping collinear segments can be handled directly.
For families with unique supporting lines, the intersecting case is
Oliveros–O'Neill–Zerbib, arXiv:1807.04826, Theorem 3.3.
-/

namespace OMA.R_arxiv_1807_04826_R1

open OMA.S_arxiv_1807_04826

private abbrev Point := ℤ × ℤ
private abbrev Family := Finset (Finset Point)

private def segment (r : ℕ) (p d : Point) : Finset Point :=
  (Finset.range r).image (fun i : ℕ ↦ p + (i : ℤ) • d)

private def Covers (E : Family) (T : Finset Point) : Prop :=
  ∀ e ∈ E, ∃ v ∈ T, v ∈ e

private def Matches (E M : Family) : Prop :=
  M ⊆ E ∧ Set.PairwiseDisjoint (M : Set (Finset Point)) id

private def GreedyPoint (F : Family) : Prop :=
  ∃ e ∈ F, ∃ v ∈ e, ∀ f ∈ F, ¬ Disjoint e f → v ∈ f

private def FixedDirection (r : ℕ) (d : Point) (E : Family) : Prop :=
  ∀ e ∈ E, ∃ p, e = segment r p d

private def UsesDirections (r : ℕ) (E : Family) (D : Finset Point) : Prop :=
  (∀ d ∈ D, d ≠ 0) ∧
    ∀ e ∈ E, ∃ d ∈ D, ∃ p, e = segment r p d ∨ e = segment r p (-d)

private noncomputable def directionFamily (r : ℕ) (E : Family) (d : Point) : Family := by
  classical
  exact E.filter fun e ↦ ∃ p, e = segment r p d

private noncomputable def directionSum (r : ℕ) (E : Family) (D : Finset Point) : ℕ :=
  ∑ d ∈ D, nu (directionFamily r E d)

private def ZLine (p d : Point) : Set Point :=
  Set.range fun k : ℤ ↦ p + k • d

private def UniqueSupports (r : ℕ) (E : Family) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
    ∀ p q d u : Point, Int.gcd d.1 d.2 = 1 → Int.gcd u.1 u.2 = 1 →
      e = segment r p d → f = segment r q u → ZLine p d ≠ ZLine q u

private def Intersecting (E : Family) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ Disjoint e f

/-- A hereditary greedy endpoint rule gives a cover no larger than a matching. -/
def H1 : Prop :=
  ∀ (E : Family), (∀ F ⊆ E, F.Nonempty → GreedyPoint F) →
    ∃ T M, Covers E T ∧ Matches E M ∧ T.card ≤ M.card

/-- The earliest last endpoint hits every segment that meets its segment. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Point) (F : Family), 0 < r → d ≠ 0 →
    F.Nonempty → FixedDirection r d F → GreedyPoint F

/-- The published intersecting case with distinct supporting lines. -/
def H3 : Prop :=
  ∀ (r : ℕ) (E : Family), 3 ≤ r → (∀ e ∈ E, IsSeg r e) →
    E.Nonempty → Intersecting E → UniqueSupports r E → tau E ≤ r - 1

/-- The remaining families have a matching of size two and exceed the directional bound. -/
def H4 : Prop :=
  ∀ (r : ℕ) (E : Family), 3 ≤ r → (∀ e ∈ E, IsSeg r e) →
    2 ≤ nu E →
    (∀ D : Finset Point, UsesDirections r E D → (r - 1) * nu E < directionSum r E D) →
    tau E ≤ (r - 1) * nu E

theorem tau_le_cover {E : Family} {T : Finset Point} (h : Covers E T) : tau E ≤ T.card :=
  Nat.sInf_le ⟨T, rfl, h⟩

theorem matching_bound (E : Family) :
    BddAbove {k : ℕ | ∃ M ⊆ E, M.card = k ∧ Set.PairwiseDisjoint (M : Set (Finset Point)) id} := by
  refine ⟨E.card, ?_⟩
  rintro k ⟨M, hME, rfl, _⟩
  exact Finset.card_le_card hME

theorem card_le_nu {E M : Family} (h : Matches E M) : M.card ≤ nu E :=
  le_csSup (matching_bound E) ⟨M, h.1, rfl, h.2⟩

theorem matching_attained (E : Family) : ∃ M, Matches E M ∧ M.card = nu E := by
  have hn : {k : ℕ | ∃ M ⊆ E, M.card = k ∧
      Set.PairwiseDisjoint (M : Set (Finset Point)) id}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, rfl, ?_⟩
    simp [Set.PairwiseDisjoint]
  obtain ⟨M, hME, hcard, hM⟩ := Nat.sSup_mem hn (matching_bound E)
  exact ⟨M, ⟨hME, hM⟩, hcard⟩

theorem nu_le_cover {E : Family} {T : Finset Point} (hT : Covers E T) :
    nu E ≤ T.card := by
  classical
  obtain ⟨M, hM, hcard⟩ := matching_attained E
  have he (e : ↥M) : ∃ v ∈ T, v ∈ e.val := hT e.val (hM.1 e.property)
  choose point hpointT hpointE using he
  let f : ↥M → ↥T := fun e ↦ ⟨point e, hpointT e⟩
  have hinj : Function.Injective f := by
    intro e g heq
    by_contra hn
    have hne : e.val ≠ g.val := fun h ↦ hn (Subtype.ext h)
    have hdis : Disjoint e.val g.val := hM.2 e.property g.property hne
    have hsame : point e = point g := congrArg Subtype.val heq
    exact (Finset.disjoint_left.mp hdis (hpointE e)) (hsame.symm ▸ hpointE g)
  have hc := Fintype.card_le_of_injective f hinj
  simpa [hcard] using hc

theorem cover_attained (E : Family) (hn : ∀ e ∈ E, e.Nonempty) :
    ∃ T, Covers E T ∧ T.card = tau E := by
  have hcov : Covers E (E.biUnion id) := by
    intro e he
    obtain ⟨v, hv⟩ := hn e he
    exact ⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩, hv⟩
  have hne : {k : ℕ | ∃ T : Finset Point, T.card = k ∧ Covers E T}.Nonempty :=
    ⟨(E.biUnion id).card, E.biUnion id, rfl, hcov⟩
  obtain ⟨T, hcard, hT⟩ := Nat.sInf_mem hne
  exact ⟨T, hT, hcard⟩

theorem nu_mono {E F : Family} (h : E ⊆ F) : nu E ≤ nu F := by
  obtain ⟨M, hM, hcard⟩ := matching_attained E
  rw [← hcard]
  exact card_le_nu ⟨hM.1.trans h, hM.2⟩

theorem segment_nonempty {r : ℕ} (hr : 0 < r) (p d : Point) :
    (segment r p d).Nonempty :=
  ⟨p, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hr, by simp⟩⟩

theorem one_direction (greedy : H1) (endpoint : H2)
    (r : ℕ) (d : Point) (E : Family) (hr : 0 < r) (hd : d ≠ 0)
    (hE : FixedDirection r d E) : tau E = nu E := by
  obtain ⟨T, M, hT, hM, hcard⟩ := greedy E (fun F hF hn ↦
    endpoint r d F hr hd hn (fun f hf ↦ hE f (hF hf)))
  apply le_antisymm ((tau_le_cover hT).trans (hcard.trans (card_le_nu hM)))
  have hn : ∀ e ∈ E, e.Nonempty := by
    intro e he
    obtain ⟨p, rfl⟩ := hE e he
    exact segment_nonempty hr p d
  obtain ⟨U, hU, hUc⟩ := cover_attained E hn
  exact hUc ▸ nu_le_cover hU

theorem segment_reverse (r : ℕ) (p d : Point) :
    segment r p (-d) = segment r (p + ((r - 1 : ℕ) : ℤ) • (-d)) d := by
  have reflect (i : ℕ) (hi : i < r) :
      p + ((r - 1 : ℕ) : ℤ) • (-d) + ((r - 1 - i : ℕ) : ℤ) • d =
        p + (i : ℤ) • (-d) := by
    have hc : -((r - 1 : ℕ) : ℤ) + ((r - 1 - i : ℕ) : ℤ) = -(i : ℤ) := by omega
    calc
      _ = p + (-((r - 1 : ℕ) : ℤ) + ((r - 1 - i : ℕ) : ℤ)) • d := by
        rw [add_smul, neg_smul, smul_neg, add_assoc]
      _ = _ := by rw [hc, neg_smul, smul_neg]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_image.mpr ⟨r - 1 - i, Finset.mem_range.mpr (by omega), reflect i hi'⟩
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have hj : r - 1 - i < r := by omega
    refine Finset.mem_image.mpr ⟨r - 1 - i, Finset.mem_range.mpr hj, ?_⟩
    have h := reflect (r - 1 - i) hj
    rw [show r - 1 - (r - 1 - i) = i by omega] at h
    exact h.symm

theorem direction_sum_bound (greedy : H1) (endpoint : H2)
    (r : ℕ) (E : Family) (D : Finset Point) (hr : 0 < r)
    (hD : UsesDirections r E D) : tau E ≤ directionSum r E D := by
  classical
  let F := directionFamily r E
  have hfixed (d : Point) : FixedDirection r d (F d) := by
    intro e he
    simp only [F, directionFamily, Finset.mem_filter] at he
    exact he.2
  have hmemF (d : Point) (e : Finset Point) (he : e ∈ E)
      (hex : ∃ p, e = segment r p d) : e ∈ F d := by
    simp only [F, directionFamily, Finset.mem_filter]
    exact ⟨he, hex⟩
  have hsmall (d : ↥D) : ∃ T, Covers (F d) T ∧ T.card = nu (F d) := by
    have hn : ∀ e ∈ F d, e.Nonempty := by
      intro e he
      obtain ⟨p, rfl⟩ := hfixed d e he
      exact segment_nonempty hr p d
    obtain ⟨T, hT, hTc⟩ := cover_attained (F d) hn
    rw [one_direction greedy endpoint r d (F d) hr (hD.1 d d.property) (hfixed d)] at hTc
    exact ⟨T, hT, hTc⟩
  choose T hT hTc using hsmall
  let U := D.attach.biUnion T
  have hU : Covers E U := by
    intro e he
    obtain ⟨d, hd, p, hp | hp⟩ := hD.2 e he
    · obtain ⟨v, hvT, hve⟩ := hT ⟨d, hd⟩ e (hmemF d e he ⟨p, hp⟩)
      exact ⟨v, Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, hvT⟩, hve⟩
    · have hmem : e ∈ F d := hmemF d e he ⟨_, hp.trans (segment_reverse r p d)⟩
      obtain ⟨v, hvT, hve⟩ := hT ⟨d, hd⟩ e hmem
      exact ⟨v, Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, hvT⟩, hve⟩
  calc
    tau E ≤ U.card := tau_le_cover hU
    _ ≤ ∑ d ∈ D.attach, (T d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D.attach, nu (F d) := Finset.sum_le_sum fun d _ ↦ (hTc d).le
    _ = directionSum r E D := Finset.sum_attach D (fun d ↦ nu (F d))

theorem directions_bound (greedy : H1) (endpoint : H2)
    (r : ℕ) (E : Family) (D : Finset Point) (hr : 0 < r)
    (hD : UsesDirections r E D) : tau E ≤ D.card * nu E := by
  have hsub (d : Point) : directionFamily r E d ⊆ E := by
    classical
    unfold directionFamily
    exact Finset.filter_subset _ _
  calc
    tau E ≤ directionSum r E D := direction_sum_bound greedy endpoint r E D hr hD
    _ ≤ ∑ _ ∈ D, nu E :=
      Finset.sum_le_sum fun d _ ↦ nu_mono (hsub d)
    _ = D.card * nu E := by simp

theorem primitive_collinear (d e : ℤ × ℤ) (hd : Int.gcd d.1 d.2 = 1)
    (he : Int.gcd e.1 e.2 = 1) (a b : ℤ) (ha : a ≠ 0) (_hb : b ≠ 0)
    (h : a • d = b • e) : e = d ∨ e = -d := by
  have h1 : a * d.1 = b * e.1 := by
    have h' := congrArg Prod.fst h
    simpa [zsmul_eq_mul] using h'
  have h2 : a * d.2 = b * e.2 := by
    have h' := congrArg Prod.snd h
    simpa [zsmul_eq_mul] using h'
  have hab : a.natAbs = b.natAbs := by
    have h' : (a * d.1).gcd (a * d.2) = (b * e.1).gcd (b * e.2) := by rw [h1, h2]
    simpa [Int.gcd_mul_left, hd, he] using h'
  rcases Int.natAbs_eq_natAbs_iff.mp hab with h | h
  · left
    subst b
    apply Prod.ext
    · exact (mul_left_cancel₀ ha h1).symm
    · exact (mul_left_cancel₀ ha h2).symm
  · right
    subst a
    apply Prod.ext <;> simp only [Prod.fst_neg, Prod.snd_neg]
    · have h' : b * (-d.1) = b * e.1 := by simpa using h1
      exact (mul_left_cancel₀ _hb (by simpa using h')).symm
    · have h' : b * (-d.2) = b * e.2 := by simpa using h2
      exact (mul_left_cancel₀ _hb (by simpa using h')).symm

theorem zline_neg (p d : ℤ × ℤ) : ZLine p (-d) = ZLine p d := by
  ext x
  constructor <;> rintro ⟨k, rfl⟩
  · exact ⟨-k, by simp⟩
  · exact ⟨-k, by simp⟩

theorem zline_eq_of_common (p q d : ℤ × ℤ) (x : ℤ × ℤ)
    (hx : x ∈ ZLine p d) (hy : x ∈ ZLine q d) : ZLine p d = ZLine q d := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hpq : p + k • d = q + l • d := hk.trans hl.symm
  have hq : q = p + k • d - l • d := eq_sub_of_add_eq hpq.symm
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t + l - k, ?_⟩
    simp only [sub_zsmul, add_zsmul]
    rw [hq]
    abel_nf
  · rintro ⟨t, rfl⟩
    refine ⟨t + k - l, ?_⟩
    simp only [sub_zsmul, add_zsmul]
    rw [hq]
    abel_nf

theorem zline_eq_of_two_points (p q d e : ℤ × ℤ)
    (hd : Int.gcd d.1 d.2 = 1) (he : Int.gcd e.1 e.2 = 1)
    (x y : ℤ × ℤ) (hxy : x ≠ y)
    (hxp : x ∈ ZLine p d) (hyp : y ∈ ZLine p d)
    (hxq : x ∈ ZLine q e) (hyq : y ∈ ZLine q e) : ZLine p d = ZLine q e := by
  obtain ⟨k, hk⟩ := hxp
  obtain ⟨l, hl⟩ := hyp
  obtain ⟨s, hs⟩ := hxq
  obtain ⟨t, ht⟩ := hyq
  have hkl : l - k ≠ 0 := by
    intro h0
    have : l = k := by omega
    subst l
    exact hxy (hk.symm.trans hl)
  have hst : t - s ≠ 0 := by
    intro h0
    have : t = s := by omega
    subst t
    exact hxy (hs.symm.trans ht)
  have hdiff : (l - k) • d = (t - s) • e := by
    rw [sub_zsmul, sub_zsmul]
    have hx : p + k • d = q + s • e := hk.trans hs.symm
    have hy : p + l • d = q + t • e := hl.trans ht.symm
    have hq : q = p + k • d - s • e := eq_sub_of_add_eq hx.symm
    rw [hq] at hy
    abel_nf at hy
    have hz := add_left_cancel hy
    have hz' := congrArg (fun z : ℤ × ℤ ↦ z - k • d) hz
    abel_nf at hz' ⊢
    exact hz'
  rcases primitive_collinear d e hd he (l-k) (t-s) hkl hst hdiff with hde | hde
  · rw [hde] at hs ⊢
    exact zline_eq_of_common p q d x ⟨k, hk⟩ ⟨s, hs⟩
  · rw [hde, zline_neg]
    apply zline_eq_of_common p q d x ⟨k, hk⟩
    rw [← zline_neg q d, ← hde]
    exact ⟨s, hs⟩

theorem primitive_ne_zero {d : Point} (hd : Int.gcd d.1 d.2 = 1) : d ≠ 0 := by
  rintro rfl
  simp at hd

theorem segment_card (r : ℕ) (p d : Point) (hd : d ≠ 0) : (segment r p d).card = r := by
  unfold segment
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ hij
  have h := (smul_left_injective ℤ hd) (add_left_cancel hij)
  exact_mod_cast h

theorem segment_subset_zline (r : ℕ) (p d : Point) : (segment r p d : Set Point) ⊆ ZLine p d := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨(i : ℤ), rfl⟩

theorem direction_of_subset_zline (r : ℕ) (hr : 2 ≤ r) (p q d u : Point)
    (hd : Int.gcd d.1 d.2 = 1) (hu : Int.gcd u.1 u.2 = 1)
    (h : (segment r q u : Set Point) ⊆ ZLine p d) : u = d ∨ u = -d := by
  have h0 := h (show q ∈ segment r q u from
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have h1 := h (show q + u ∈ segment r q u from
    Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩)
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  change p + a • d = q at ha
  change p + b • d = q + u at hb
  have heq : (b - a) • d = (1 : ℤ) • u := by
    rw [sub_zsmul, one_smul]
    calc
      b • d - a • d = (p + b • d) - (p + a • d) := by abel
      _ = (q + u) - q := by rw [ha, hb]
      _ = u := by abel
  have hba : b - a ≠ 0 := by
    intro hz
    rw [hz, zero_smul, one_smul] at heq
    exact primitive_ne_zero hu heq.symm
  exact primitive_collinear d u hd hu (b - a) 1 hba one_ne_zero heq

theorem collinear_cover (endpoint : H2) (r : ℕ) (hr : 3 ≤ r) (E : Family)
    (hseg : ∀ g ∈ E, IsSeg r g) (hint : Intersecting E)
    (e f : Finset Point) (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    (p q d u : Point) (hd : Int.gcd d.1 d.2 = 1) (hu : Int.gcd u.1 u.2 = 1)
    (hE : e = segment r p d) (hF : f = segment r q u)
    (hline : ZLine p d = ZLine q u) : tau E ≤ r - 1 := by
  classical
  let F : Family := E.filter fun g ↦ (g : Set Point) ⊆ ZLine p d
  have hsubE : (e : Set Point) ⊆ ZLine p d := hE ▸ segment_subset_zline r p d
  have hsubF : (f : Set Point) ⊆ ZLine p d := by
    rw [hline, hF]
    exact segment_subset_zline r q u
  have heF : e ∈ F := Finset.mem_filter.mpr ⟨he, hsubE⟩
  have hfF : f ∈ F := Finset.mem_filter.mpr ⟨hf, hsubF⟩
  have hp (g : Finset Point) (hg : g ∈ F) : g ∈ E ∧ (g : Set Point) ⊆ ZLine p d :=
    Finset.mem_filter.mp hg
  have hFixed : FixedDirection r d F := by
    intro g hg
    obtain ⟨a, b, hb, hab⟩ := hseg g (hp g hg).1
    change g = segment r a b at hab
    have hinc : (segment r a b : Set Point) ⊆ ZLine p d := hab ▸ (hp g hg).2
    rcases direction_of_subset_zline r (by omega) p a d b hd hb hinc with h | h
    · exact ⟨a, hab.trans (by rw [h])⟩
    · rw [h, segment_reverse] at hab
      exact ⟨_, hab⟩
  obtain ⟨g, hg, v, _hv, hvall⟩ := endpoint r d F (by omega) (primitive_ne_zero hd)
    ⟨e, heF⟩ hFixed
  have hcommon (a : Finset Point) (ha : a ∈ F) : v ∈ a :=
    hvall a ha (hint g (hp g hg).1 a (hp a ha).1)
  have hT : Covers E (e ∩ f) := by
    intro a ha
    by_cases haF : a ∈ F
    · exact ⟨v, Finset.mem_inter.mpr ⟨hcommon e heF, hcommon f hfF⟩, hcommon a haF⟩
    · obtain ⟨pa, da, hda, hA⟩ := hseg a ha
      change a = segment r pa da at hA
      have hsubA : (a : Set Point) ⊆ ZLine pa da := hA ▸ segment_subset_zline r pa da
      obtain ⟨x, hxe, hxa⟩ := Finset.not_disjoint_iff.mp (hint e he a ha)
      obtain ⟨y, hyf, hya⟩ := Finset.not_disjoint_iff.mp (hint f hf a ha)
      have hxy : x = y := by
        by_contra hn
        have hL := zline_eq_of_two_points p pa d da hd hda x y hn
          (hsubE hxe) (hsubF hyf) (hsubA hxa) (hsubA hya)
        exact haF (Finset.mem_filter.mpr ⟨ha, hL.symm ▸ hsubA⟩)
      exact ⟨x, Finset.mem_inter.mpr ⟨hxe, hxy.symm ▸ hyf⟩, hxa⟩
  have hce : e.card = r := hE ▸ segment_card r p d (primitive_ne_zero hd)
  have hcf : f.card = r := hF ▸ segment_card r q u (primitive_ne_zero hu)
  have hlt : (e ∩ f).card < e.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro h
    have hsub : e ⊆ f := by rw [← h]; exact Finset.inter_subset_right
    exact hef (Finset.eq_of_subset_of_card_le hsub (by omega))
  exact (tau_le_cover hT).trans (by omega)

theorem one_le_nu {E : Family} (hne : E.Nonempty) : 1 ≤ nu E := by
  obtain ⟨e, he⟩ := hne
  have hm : Matches E {e} := ⟨Finset.singleton_subset_iff.mpr he, by simp [Set.PairwiseDisjoint]⟩
  simpa using card_le_nu hm

theorem intersecting_of_nu_le_one (r : ℕ) (hr : 0 < r) (E : Family)
    (hseg : ∀ e ∈ E, IsSeg r e) (hnu : nu E ≤ 1) : Intersecting E := by
  classical
  intro e he f hf hdis
  by_cases hef : e = f
  · subst f
    obtain ⟨p, d, _, rfl⟩ := hseg e he
    obtain ⟨x, hx⟩ := segment_nonempty hr p d
    exact Finset.disjoint_left.mp hdis hx hx
  · have hm : Matches E {e, f} := by
      refine ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact he
        · exact hf
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hab rfl).elim
    have hh := card_le_nu hm
    simp [hef] at hh
    omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_1807_04826.main := by
  intro greedy endpoint known remaining r hr E hseg
  classical
  by_cases hempty : E = ∅
  · have hT : Covers E ∅ := by simp [Covers, hempty]
    exact (tau_le_cover hT).trans (by simp)
  have hne := Finset.nonempty_iff_ne_empty.mpr hempty
  by_cases hsmall : nu E ≤ 1
  · have hone := one_le_nu hne
    have hint := intersecting_of_nu_le_one r (by omega) E hseg hsmall
    have hbound : tau E ≤ r - 1 := by
      by_cases huniq : UniqueSupports r E
      · exact known r E hr hseg hne hint huniq
      · unfold UniqueSupports at huniq
        push Not at huniq
        obtain ⟨e, he, f, hf, hef, p, q, d, u, hd, hu, hE, hF, hline⟩ := huniq
        exact collinear_cover endpoint r hr E hseg hint e f he hf hef p q d u hd hu hE hF hline
    simpa [show nu E = 1 by omega] using hbound
  by_cases hdir : ∃ D : Finset Point, UsesDirections r E D ∧
      directionSum r E D ≤ (r - 1) * nu E
  · obtain ⟨D, hD, hsum⟩ := hdir
    exact (direction_sum_bound greedy endpoint r E D (by omega) hD).trans hsum
  · apply remaining r E hr hseg (by omega)
    intro D hD
    exact lt_of_not_ge (fun hle ↦ hdir ⟨D, hD, hle⟩)

end OMA.R_arxiv_1807_04826_R1
