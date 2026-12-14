import FormalConjectures.Wikipedia.PierceBirkhoff

/-!
# A reduction of the plane Pierce–Birkhoff theorem to connectedness

Ultrafilters record simultaneous eventual polynomial signs on real points.
Two applications of compactness turn a local polynomial separator for each
pair of ultrafilters into the rectangular finite supremum of infima.
-/

namespace OMA.PB

open Filter Set
open scoped Topology

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

variable {n : ℕ}

def HasRepresentation (f : Point n → ℝ) : Prop :=
  ∃ (ι κ : Type) (g : ι → κ → Poly n), Finite ι ∧ Finite κ ∧
    ∀ x, f x = ⨆ i, ⨅ j, MvPolynomial.eval x (g i j)

private theorem finite_cover_of_ultrafilters {X A : Type} (T : A → Set X)
    (h : ∀ a : Ultrafilter X, ∃ i, T i ∈ a) :
    ∃ s : Finset A, ∀ x, ∃ i ∈ s, x ∈ T i := by
  let U (i : A) := {a : Ultrafilter X | T i ∈ a}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun i => ultrafilter_isOpen_basic (T i)) (fun a _ => mem_iUnion.mpr (h a))
  refine ⟨s, fun x => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ (pure x : Ultrafilter X)))
  obtain ⟨his, hx⟩ := mem_iUnion.mp hi
  exact ⟨i, his, Ultrafilter.mem_pure.mp hx⟩

theorem representation_on_of_local {f : Point n → ℝ} {S : Set (Point n)}
    (sep : ∀ α β : Ultrafilter (Point n), S ∈ α → S ∈ β → ∃ p : Poly n,
      (∀ᶠ x in α, f x ≤ MvPolynomial.eval x p) ∧
      (∀ᶠ x in β, MvPolynomial.eval x p ≤ f x)) :
    ∃ h : Point n → ℝ, HasRepresentation h ∧ ∀ x ∈ S, f x = h x := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, ⟨Unit, Unit, 0, inferInstance, inferInstance, fun _ => by simp⟩, fun _ h => h.elim⟩
  let Row := {s : Finset (Poly n) // ∀ x : ↥S, ∃ p ∈ s, MvPolynomial.eval x.val p ≤ f x.val}
  let high (s : Row) := {x : ↥S | ∀ p ∈ s.val, f x.val ≤ MvPolynomial.eval x.val p}
  have hmap (a : Ultrafilter ↥S) : S ∈ a.map Subtype.val :=
    (Ultrafilter.mem_map).mpr (Filter.univ_mem' fun x => x.2)
  have hrows (a : Ultrafilter ↥S) : ∃ s : Row, high s ∈ a := by
    let A := {p : Poly n // ∀ᶠ x : ↥S in a, f x.val ≤ MvPolynomial.eval x.val p}
    obtain ⟨t, ht⟩ := finite_cover_of_ultrafilters (fun p : A => {x : ↥S | MvPolynomial.eval x.val p.1 ≤ f x.val})
      fun b => by obtain ⟨p, hα, hβ⟩ := sep (a.map Subtype.val) (b.map Subtype.val) (hmap a) (hmap b); exact ⟨⟨p, hα⟩, hβ⟩
    let s := t.image Subtype.val
    refine ⟨⟨s, fun x => by obtain ⟨p, hp, hx⟩ := ht x; exact ⟨p.1, Finset.mem_image_of_mem _ hp, hx⟩⟩, ?_⟩
    exact (s.eventually_all).mpr fun p hp => by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp; exact q.2
  obtain ⟨t, ht⟩ := finite_cover_of_ultrafilters high hrows
  let ι := ↥t; let K (i : ι) := ↥i.1.1; let κ := (i : ι) → K i
  have hι : Nonempty ι := by obtain ⟨s, hs, _⟩ := ht ⟨x₀, hx₀⟩; exact ⟨⟨s, hs⟩⟩
  have hK (i : ι) : Nonempty (K i) := by obtain ⟨p, hp, _⟩ := i.1.2 ⟨x₀, hx₀⟩; exact ⟨⟨p, hp⟩⟩
  let d : κ := fun i => (hK i).some; have : Nonempty κ := ⟨d⟩
  let g (i : ι) (k : κ) := (k i).1
  refine ⟨fun x => ⨆ i, ⨅ j, MvPolynomial.eval x (g i j), ⟨ι, κ, g, inferInstance, inferInstance, fun _ => rfl⟩,
    fun x hx => le_antisymm ?_ ?_⟩
  · obtain ⟨s, hs, hxs⟩ := ht ⟨x, hx⟩
    exact (le_ciInf fun k : κ => hxs (k ⟨s, hs⟩).1 (k ⟨s, hs⟩).2).trans
      (le_ciSup (finite_range (fun i => ⨅ j, MvPolynomial.eval x (g i j))).bddAbove (⟨s, hs⟩ : ι))
  · refine ciSup_le fun i => ?_
    obtain ⟨p, hp, hxp⟩ := i.1.2 ⟨x, hx⟩
    exact (ciInf_le (finite_range _).bddBelow (Function.update d i ⟨p, hp⟩)).trans (by simpa [g] using hxp)

noncomputable def separatingIdeal (α β : Ultrafilter (Point n)) : Ideal (Poly n) :=
  Ideal.span {q | (∀ᶠ x in α, 0 ≤ MvPolynomial.eval x q) ∧ (∀ᶠ x in β, MvPolynomial.eval x q ≤ 0)}

theorem separatingIdeal_comm (α β : Ultrafilter (Point n)) :
    separatingIdeal α β = separatingIdeal β α := by
  suffices ∀ a b : Ultrafilter (Point n), separatingIdeal a b ≤ separatingIdeal b a from
    le_antisymm (this α β) (this β α)
  intro a b
  refine Ideal.span_le.mpr fun p hp => ?_
  have hn : -p ∈ separatingIdeal b a := Ideal.subset_span
    ⟨by simpa only [map_neg, Left.nonneg_neg_iff] using hp.2,
     by simpa only [map_neg, Left.neg_nonpos_iff] using hp.1⟩
  change p ∈ separatingIdeal b a
  simpa only [neg_neg] using (separatingIdeal b a).neg_mem hn

private theorem mem_separatingIdeal_of_zero {α β : Ultrafilter (Point n)} {p : Poly n}
    (hz : ∀ᶠ x in α, MvPolynomial.eval x p = 0) : p ∈ separatingIdeal α β := by
  rcases β.em (fun x => MvPolynomial.eval x p ≤ 0) with h | h
  · exact Ideal.subset_span ⟨hz.mono fun _ hx => hx.ge, h⟩
  · have hn : -p ∈ separatingIdeal α β := Ideal.subset_span
      ⟨hz.mono fun _ hx => by simp [hx], h.mono fun _ hx => by simpa using le_of_not_ge hx⟩
    simpa using (separatingIdeal α β).neg_mem hn

private theorem dominate_of_mem {α β : Ultrafilter (Point n)} {p : Poly n}
    (hp : p ∈ separatingIdeal α β) :
    ∃ t : Poly n, (∀ᶠ x in α, 0 ≤ MvPolynomial.eval x t) ∧
      (∀ᶠ x in β, |MvPolynomial.eval x p| ≤ -MvPolynomial.eval x t) := by
  induction hp using Submodule.span_induction with
  | mem p hp => exact ⟨p, hp.1, hp.2.mono fun _ hx => (abs_of_nonpos hx).le⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add p q _ _ ihp ihq =>
    obtain ⟨t, ht, ht'⟩ := ihp; obtain ⟨u, hu, hu'⟩ := ihq
    exact ⟨t + u, by filter_upwards [ht, hu] with x h₁ h₂; simpa using add_nonneg h₁ h₂,
      by filter_upwards [ht', hu'] with x h₁ h₂
         simp only [map_add]; linarith [abs_add_le (MvPolynomial.eval x p) (MvPolynomial.eval x q)]⟩
  | smul r p _ ih =>
    obtain ⟨t, ht, ht'⟩ := ih
    refine ⟨(1 + r ^ 2) * t,
      by filter_upwards [ht] with x hx; simp only [map_mul, map_add, map_one, map_pow]; positivity,
      ?_⟩
    filter_upwards [ht'] with x hx
    change |MvPolynomial.eval x (r * p)| ≤ _
    simp only [map_mul, map_add, map_one, map_pow, abs_mul]
    have ha : |MvPolynomial.eval x r| ≤ 1 + MvPolynomial.eval x r ^ 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (MvPolynomial.eval x r + 1 / 2)],
       by nlinarith [sq_nonneg (MvPolynomial.eval x r - 1 / 2)]⟩
    linarith [mul_le_mul ha hx (abs_nonneg _) (by positivity)]

theorem separator_of_difference_mem {α β : Ultrafilter (Point n)} {a b : Poly n}
    (hab : a - b ∈ separatingIdeal α β) :
    ∃ h : Poly n, (∀ᶠ x in α, MvPolynomial.eval x a ≤ MvPolynomial.eval x h) ∧
      (∀ᶠ x in β, MvPolynomial.eval x h ≤ MvPolynomial.eval x b) := by
  obtain ⟨t, ht, ht'⟩ := dominate_of_mem hab
  exact ⟨a + t, ht.mono fun _ hx => by simp [hx], ht'.mono fun x hx => by
    simp only [map_sub, map_add] at *; linarith [le_abs_self (MvPolynomial.eval x a - MvPolynomial.eval x b)]⟩

theorem tendsto_zero_of_mem {α β : Ultrafilter (Point n)} {p : Poly n}
    (hproper : separatingIdeal α β ≠ ⊤) (hp : p ∈ separatingIdeal α β) :
    Tendsto (fun x => MvPolynomial.eval x p) β (𝓝 0) := by
  obtain ⟨t, ht, ht'⟩ := dominate_of_mem hp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  simp only [Real.dist_eq, sub_zero]
  by_contra hn
  have hneg : ∀ᶠ x in β, MvPolynomial.eval x t ≤ -ε := by
    filter_upwards [ht', (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt] with x hx he
    linarith
  have hc : MvPolynomial.C ε ∈ separatingIdeal α β := by
    have hplus : t + MvPolynomial.C ε ∈ separatingIdeal α β := Ideal.subset_span
      ⟨ht.mono fun _ hx => by simpa using add_nonneg hx hε.le,
       hneg.mono fun _ hx => by simp only [map_add, MvPolynomial.eval_C]; linarith⟩
    simpa using (separatingIdeal α β).sub_mem hplus
      (Ideal.subset_span ⟨ht, hneg.mono fun _ hx => hx.trans (neg_nonpos.mpr hε.le)⟩)
  exact hproper ((separatingIdeal α β).eq_top_of_isUnit_mem hc (hε.ne'.isUnit.map _))

theorem difference_mem_of_region {ι : Type} [Finite ι]
    {P : ι → Set (Point n)} {g : ι → Poly n} {f : Point n → ℝ}
    (closed : ∀ i, IsClosed (P i)) (cover : ∀ x, ∃ i, x ∈ P i)
    (piece : ∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i))
    {α β : Ultrafilter (Point n)} {C : Set (Point n)} (hc : IsPreconnected C)
    (hα : C ∈ α) (hβ : C ∈ β)
    (havoid : ∀ x ∈ C, ∀ k l, g k - g l ∉ separatingIdeal α β →
      MvPolynomial.eval x (g k - g l) ≠ 0)
    {i j : ι} (hi : P i ∈ α) (hj : P j ∈ β) : g i - g j ∈ separatingIdeal α β := by
  classical
  let J := separatingIdeal α β
  let A := {k : ι // g i - g k ∈ J}; let B := {k : ι // g i - g k ∉ J}
  by_contra h
  obtain ⟨x, hx, hux, hvx⟩ := isPreconnected_closed_iff.mp hc (⋃ k : A, P k.1) (⋃ k : B, P k.1)
    (isClosed_iUnion_of_finite fun k : A => closed k.1)
    (isClosed_iUnion_of_finite fun k : B => closed k.1)
    (fun x _ => by obtain ⟨k, hk⟩ := cover x; by_cases hm : g i - g k ∈ J
                   · exact Or.inl (mem_iUnion.mpr ⟨(⟨k, hm⟩ : A), hk⟩)
                   · exact Or.inr (mem_iUnion.mpr ⟨(⟨k, hm⟩ : B), hk⟩))
    (by obtain ⟨x, hx, hix⟩ := Filter.nonempty_of_mem (inter_mem hα hi)
        exact ⟨x, hx, mem_iUnion.mpr ⟨(⟨i, by simp⟩ : A), hix⟩⟩)
    (by obtain ⟨x, hx, hjx⟩ := Filter.nonempty_of_mem (inter_mem hβ hj)
        exact ⟨x, hx, mem_iUnion.mpr ⟨(⟨j, h⟩ : B), hjx⟩⟩)
  obtain ⟨k, hk⟩ := mem_iUnion.mp hux; obtain ⟨l, hl⟩ := mem_iUnion.mp hvx
  refine havoid x hx k.1 l.1 (fun hh => l.2 (by convert J.add_mem k.2 hh using 1; abel)) ?_
  rw [map_sub, ← piece k.1 x hk, ← piece l.1 x hl, sub_self]

private theorem local_of_representation {f : Point n → ℝ} (hf : HasRepresentation f)
    (α β : Ultrafilter (Point n)) : ∃ p : Poly n,
    (∀ᶠ x in α, f x ≤ MvPolynomial.eval x p) ∧ (∀ᶠ x in β, MvPolynomial.eval x p ≤ f x) := by
  classical
  obtain ⟨ι, κ, g, hι, hκ, h⟩ := hf
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, Eventually.of_forall fun x => by simp [h, iSup_of_empty'],
      Eventually.of_forall fun x => by simp [h, iSup_of_empty']⟩
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨0, Eventually.of_forall fun x => by simp [h], Eventually.of_forall fun x => by simp [h]⟩
  obtain ⟨i, hi'⟩ := (Ultrafilter.eventually_exists_iff (f := α)).mp <| Eventually.of_forall fun x => by
    obtain ⟨i, hm⟩ := exists_eq_ciSup_of_finite (f := fun i => ⨅ j, MvPolynomial.eval x (g i j))
    exact ⟨i, fun j => (h x ▸ hm ▸ ciInf_le (finite_range _).bddBelow j)⟩
  obtain ⟨j, hj'⟩ := (Ultrafilter.eventually_exists_iff (f := β)).mp <| Eventually.of_forall fun x => by
    obtain ⟨j, hm⟩ := exists_eq_ciInf_of_finite (f := fun j => MvPolynomial.eval x (g i j))
    exact ⟨j, hm ▸ h x ▸ le_ciSup (finite_range (fun i => ⨅ j, MvPolynomial.eval x (g i j))).bddAbove i⟩
  exact ⟨g i j, hi'.mono fun _ hx => hx j, hj'⟩

private theorem same_strict_sign {α β : Ultrafilter (Point n)} {p : Poly n}
    (hp : p ∉ separatingIdeal α β) :
    ((∀ᶠ x in α, 0 < MvPolynomial.eval x p) ∧ (∀ᶠ x in β, 0 < MvPolynomial.eval x p)) ∨
    ((∀ᶠ x in α, MvPolynomial.eval x p < 0) ∧ (∀ᶠ x in β, MvPolynomial.eval x p < 0)) := by
  have pos {a b : Ultrafilter (Point n)} (hab : p ∉ separatingIdeal a b)
      (h : ∀ᶠ x in a, 0 ≤ MvPolynomial.eval x p) : ∀ᶠ x in b, 0 < MvPolynomial.eval x p := by
    by_contra hn
    exact hab (Ideal.subset_span ⟨h, (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt⟩)
  have hp' : p ∉ separatingIdeal β α := by rwa [separatingIdeal_comm β α]
  rcases α.em (fun x => 0 ≤ MvPolynomial.eval x p) with ha | ha
  · have hb := pos hp ha; exact Or.inl ⟨pos hp' (hb.mono fun _ hx => hx.le), hb⟩
  · have ha' := ha.mono fun _ => lt_of_not_ge
    refine Or.inr ⟨ha', by_contra fun hn => hp' (Ideal.subset_span
      ⟨(Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt, ha'.mono fun _ hx => hx.le⟩)⟩

def HasStripRepresentations (f : Point 2 → ℝ) (d : Fin 2) : Prop :=
  ∃ cuts : Finset ℝ, ∀ right : Set ℝ, ∃ h : Point 2 → ℝ, HasRepresentation h ∧
    ∀ x, (∀ c ∈ cuts, (c ∈ right → c < x d) ∧ (c ∉ right → x d < c)) → f x = h x

private theorem local_of_strips {f : Point 2 → ℝ} {d : Fin 2}
    (rep : HasStripRepresentations f d) {α β : Ultrafilter (Point 2)}
    (hcoord : ∀ c : ℝ, MvPolynomial.X d - MvPolynomial.C c ∉ separatingIdeal α β) :
    ∃ p : Poly 2, (∀ᶠ x in α, f x ≤ MvPolynomial.eval x p) ∧
      (∀ᶠ x in β, MvPolynomial.eval x p ≤ f x) := by
  classical
  obtain ⟨cuts, hr⟩ := rep
  let right := {c : ℝ | ∀ᶠ x : Point 2 in α, c < x d}
  have hside (c : ℝ) : (∀ᶠ x : Point 2 in α, (c ∈ right → c < x d) ∧ (c ∉ right → x d < c)) ∧
      (∀ᶠ x : Point 2 in β, (c ∈ right → c < x d) ∧ (c ∉ right → x d < c)) := by
    rcases (by simpa using same_strict_sign (hcoord c) :
        ((∀ᶠ x : Point 2 in α, c < x d) ∧ (∀ᶠ x : Point 2 in β, c < x d)) ∨
        ((∀ᶠ x : Point 2 in α, x d < c) ∧ (∀ᶠ x : Point 2 in β, x d < c))) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha.mono fun x hx => by simp [right, ha, hx], hb.mono fun x hx => by simp [right, ha, hx]⟩
    · have hcr : c ∉ right := fun h => by
        obtain ⟨x, hx, hx'⟩ := (ha.and h).exists; exact lt_asymm hx hx'
      exact ⟨ha.mono fun x hx => by simp [hcr, hx], hb.mono fun x hx => by simp [hcr, hx]⟩
  obtain ⟨h, hrep, heq⟩ := hr right
  obtain ⟨p, hpα, hpβ⟩ := local_of_representation hrep α β
  exact ⟨p, by filter_upwards [hpα, cuts.eventually_all.mpr fun c _ => (hside c).1] with x hx hs; rwa [heq x hs],
    by filter_upwards [hpβ, cuts.eventually_all.mpr fun c _ => (hside c).2] with x hx hs; rwa [heq x hs]⟩

theorem representation_of_strips {f : Point 2 → ℝ} (hf : PierceBirkhoff.IsPiecewiseMvPolynomial f)
    (strips : ∀ d : Fin 2, HasStripRepresentations f d) : HasRepresentation f := by
  classical
  obtain ⟨h, hh, hfe⟩ := representation_on_of_local (S := Set.univ) fun α β _ _ => by
    by_cases h : ∃ d : Fin 2, ∀ c : ℝ, MvPolynomial.X d - MvPolynomial.C c ∉ separatingIdeal α β
    · obtain ⟨d, hd⟩ := h; exact local_of_strips (strips d) hd
    push Not at h; choose z hz using h
    obtain ⟨ι, P, g, _, closed, _, hcover, piece⟩ := hf
    have cover (x : Point 2) : ∃ i, x ∈ P i := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (f := α)).mp (Eventually.of_forall cover)
    obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := β)).mp (Eventually.of_forall cover)
    have hdiff : g i - g j ∈ separatingIdeal α β := by
      by_cases ht : separatingIdeal α β = ⊤
      · exact ht ▸ Submodule.mem_top
      have hker : RingHom.ker (MvPolynomial.eval z) ≤ separatingIdeal α β := by
        let q := Ideal.Quotient.mk (separatingIdeal α β)
        have he : q = (q.comp MvPolynomial.C).comp (MvPolynomial.eval z) :=
          MvPolynomial.ringHom_ext (fun _ => by simp) (fun i => by simpa [q] using Ideal.Quotient.eq.mpr (hz i))
        intro p hp
        exact Ideal.Quotient.eq_zero_iff_mem.mp (by change q p = 0; rw [RingHom.congr_fun he p]; simp [RingHom.mem_ker.mp hp])
      have conv (a b : Ultrafilter (Point 2)) (he : separatingIdeal a b = separatingIdeal α β) :
          (b : Filter (Point 2)) ≤ 𝓝 z := by
        change Tendsto id b (𝓝 z)
        refine tendsto_pi_nhds.mpr fun k => ?_
        have hx : MvPolynomial.X k - MvPolynomial.C (z k) ∈ RingHom.ker (MvPolynomial.eval z) := by
          rw [RingHom.mem_ker]; simp
        have h := tendsto_zero_of_mem (α := a) (β := b) (he ▸ ht) (he ▸ hker hx)
        simpa [id_def, map_sub, sub_add_cancel] using h.add (tendsto_const_nhds (x := z k))
      let _ := Fintype.ofFinite ι
      let bad := ((Finset.univ : Finset (ι × ι)).image fun kl => g kl.1 - g kl.2).filter (· ∉ separatingIdeal α β)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| bad.eventually_all.mpr fun p hp =>
        p.continuous_eval.continuousAt.eventually_ne fun heq =>
          (Finset.mem_filter.mp hp).2 (hker (RingHom.mem_ker.mpr heq))
      exact difference_mem_of_region closed cover piece (convex_ball z r).isPreconnected
        (conv β α (separatingIdeal_comm β α) (Metric.ball_mem_nhds _ hr))
        (conv α β rfl (Metric.ball_mem_nhds _ hr))
        (fun x hx k l hkl => hball hx _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(k, l), Finset.mem_univ _, rfl⟩, hkl⟩))
        hi hj
    obtain ⟨p, hα, hβ⟩ := separator_of_difference_mem hdiff
    exact ⟨p, by filter_upwards [hi, hα] with x hx hle; rwa [piece i x hx],
      by filter_upwards [hj, hβ] with x hx hle; rwa [piece j x hx]⟩
  convert hh; ext x; exact hfe x trivial

private theorem semialgebraic_precomp {S : Set (Point n)} (hs : PierceBirkhoff.IsSemiAlgebraic S)
    (σ : Fin n → Fin n) : PierceBirkhoff.IsSemiAlgebraic ((fun x : Point n => x ∘ σ) ⁻¹' S) := by
  classical
  obtain ⟨ι, Z, T, _, rfl⟩ := hs
  exact ⟨ι, fun i => (Z i).image (MvPolynomial.rename σ),
    fun i => (T i).image (MvPolynomial.rename σ), inferInstance, by ext x; simp [MvPolynomial.eval_rename]⟩

private theorem piecewise_precomp {f : Point n → ℝ} (hf : PierceBirkhoff.IsPiecewiseMvPolynomial f)
    (σ : Fin n → Fin n) : PierceBirkhoff.IsPiecewiseMvPolynomial (fun x => f (x ∘ σ)) := by
  obtain ⟨ι, P, g, _, hc, hs, hcov, hg⟩ := hf
  exact ⟨ι, fun i => (fun x : Point n => x ∘ σ) ⁻¹' P i, fun i => MvPolynomial.rename σ (g i), inferInstance,
    fun i => (hc i).preimage (continuous_pi fun j => continuous_apply (σ j)),
    fun i => semialgebraic_precomp (hs i) σ, by rw [← preimage_iUnion, hcov, preimage_univ],
    fun i x hx => by simpa only [MvPolynomial.eval_rename] using hg i (x ∘ σ) hx⟩

theorem solution_of_plane_strips
    (strips : ∀ (f : Point 2 → ℝ), PierceBirkhoff.IsPiecewiseMvPolynomial f →
      HasStripRepresentations f 0) :
    type_of% @PierceBirkhoff.pierce_birkhoff_conjecture_dim_two := by
  intro f hf
  refine representation_of_strips hf fun d => ?_
  let σ := Equiv.swap (0 : Fin 2) d
  obtain ⟨cuts, hs⟩ := strips _ (piecewise_precomp hf σ)
  refine ⟨cuts, fun right => ?_⟩
  obtain ⟨h, ⟨ι, κ, g, hι, hκ, hg⟩, he⟩ := hs right
  refine ⟨fun x => h (x ∘ σ.symm), ⟨ι, κ, fun i j => MvPolynomial.rename σ.symm (g i j), hι, hκ,
    fun x => by simpa only [MvPolynomial.eval_rename] using hg (x ∘ σ.symm)⟩, fun x hx => ?_⟩
  have hinv : (x ∘ σ.symm) ∘ σ = x := funext fun i => by simp
  simpa only [hinv] using he (x ∘ σ.symm) (by simpa [σ] using hx)

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial.Bivariate

/-- `(deg a) • a - Y * ∂a/∂Y`, which cancels the leading term in the outer variable. -/
noncomputable def rem (a : ℝ[X][Y]) : ℝ[X][Y] :=
  (a.natDegree : ℝ[X][Y]) * a - X * derivative a

theorem natDegree_rem_lt {a : ℝ[X][Y]} (ha : a.natDegree ≠ 0) :
    (rem a).natDegree < a.natDegree := by
  by_cases h0 : rem a = 0
  · rw [h0, natDegree_zero]
    exact Nat.pos_of_ne_zero ha
  rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [rem, coeff_sub, coeff_X_mul, coeff_derivative, ← C_eq_natCast, coeff_C_mul]
  rcases hm.eq_or_lt with h | h
  · rw [h]
    push_cast
    ring
  · rw [coeff_eq_zero_of_natDegree_lt h]
    simp

theorem evalEval_rem (a : ℝ[X][Y]) (x y : ℝ) :
    (rem a).evalEval x y =
      (a.natDegree : ℝ) * a.evalEval x y - y * (derivative a).evalEval x y := by
  simp [rem, evalEval_sub, evalEval_mul, evalEval_X, evalEval_natCast]

theorem exists_closed (n : ℕ) : ∀ a : ℝ[X][Y], a.natDegree ≤ n →
    ∃ B : Finset ℝ[X][Y], a ∈ B ∧ ∀ b ∈ B, derivative b ∈ B ∧ rem b ∈ B := by
  classical
  induction n with
  | zero =>
    intro a ha
    have h0 : a.natDegree = 0 := Nat.le_zero.mp ha
    have hd : derivative a = 0 := by rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
    refine ⟨{a, 0}, by simp, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simp [hd, rem, h0]
    · simp [Finset.mem_singleton.mp hb, rem]
  | succ n ih =>
    intro a ha
    by_cases h0 : a.natDegree = 0
    · exact ih a (by omega)
    obtain ⟨B₁, h₁, c₁⟩ := ih (derivative a) (by have := natDegree_derivative_lt h0; omega)
    obtain ⟨B₂, h₂, c₂⟩ := ih (rem a) (by have := natDegree_rem_lt h0; omega)
    refine ⟨insert a (B₁ ∪ B₂), by simp, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨by simp [h₁], by simp [h₂]⟩
    rcases Finset.mem_union.mp hb with hb | hb
    · exact ⟨by simp [(c₁ b hb).1], by simp [(c₁ b hb).2]⟩
    · exact ⟨by simp [(c₂ b hb).1], by simp [(c₂ b hb).2]⟩

theorem exists_closed_finset (s : Finset ℝ[X][Y]) :
    ∃ B : Finset ℝ[X][Y], s ⊆ B ∧ ∀ b ∈ B, derivative b ∈ B ∧ rem b ∈ B := by
  classical
  choose Bf hmem hcl using fun a : ℝ[X][Y] => exists_closed a.natDegree a le_rfl
  exact ⟨s.biUnion Bf, fun a ha => Finset.mem_biUnion.mpr ⟨a, ha, hmem a⟩, fun b hb => by
    obtain ⟨a, ha, hb⟩ := Finset.mem_biUnion.mp hb
    exact ⟨Finset.mem_biUnion.mpr ⟨a, ha, (hcl a b hb).1⟩, Finset.mem_biUnion.mpr ⟨a, ha, (hcl a b hb).2⟩⟩⟩

theorem factor_split (a : ℝ[X][Y]) (ha : a ≠ 0) : ∃ u : ℝ[X], u ≠ 0 ∧
    a = C u * ((normalizedFactors a).filter fun p => p.natDegree ≠ 0).prod := by
  classical
  obtain ⟨w, hw⟩ := prod_normalizedFactors ha
  set m := normalizedFactors a
  set v := (m.filter fun p => ¬p.natDegree ≠ 0).prod * (w : ℝ[X][Y])
  have hdeg : v.natDegree = 0 := Nat.eq_zero_of_le_zero <| natDegree_mul_le.trans <| by
    rw [natDegree_coe_units, add_zero]
    refine (natDegree_multiset_prod_le _).trans (le_of_eq <| Multiset.sum_eq_zero fun d hd => ?_)
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
    simpa using (Multiset.mem_filter.mp hp).2
  have hav : a = v * (m.filter fun p => p.natDegree ≠ 0).prod := by
    rw [← hw, ← Multiset.prod_filter_mul_prod_filter_not (s := m) (fun p => p.natDegree ≠ 0)]; ring
  exact ⟨v.coeff 0, fun h0 => ha (by rw [hav, eq_C_of_natDegree_eq_zero hdeg, h0, C_0, zero_mul]),
    by rwa [← eq_C_of_natDegree_eq_zero hdeg]⟩

theorem exists_regular_product (B : Finset ℝ[X][Y]) :
    ∃ (P : ℝ[X][Y]) (Q : ℝ[X]), Q ≠ 0 ∧
      (∀ x, Q.eval x ≠ 0 → P.leadingCoeff.eval x ≠ 0 ∧
        ∀ y, P.evalEval x y = 0 → (derivative P).evalEval x y ≠ 0) ∧
      ∀ a ∈ B, a ≠ 0 → ∃ g : ℝ[X][Y], ∀ x y, Q.eval x ≠ 0 →
        (a.evalEval x y = 0 → P.evalEval x y = 0) ∧
        (P.evalEval x y = 0 → (a.evalEval x y = 0 ↔ g.evalEval x y ≠ 0)) := by
  classical
  let Fs : Finset ℝ[X][Y] := (B.biUnion fun a => (normalizedFactors a).toFinset).filter fun p => p.natDegree ≠ 0
  have hFs : ∀ p ∈ Fs, Irreducible p ∧ normalize p = p ∧ p.natDegree ≠ 0 := fun p hp => by
    obtain ⟨hp, hdeg⟩ := Finset.mem_filter.mp hp
    obtain ⟨a, _, hpa⟩ := Finset.mem_biUnion.mp hp
    have hpa' := Multiset.mem_toFinset.mp hpa
    exact ⟨irreducible_of_normalized_factor p hpa', normalize_normalized_factor p hpa', hdeg⟩
  have hmemFs : ∀ a ∈ B, ∀ p ∈ normalizedFactors a, p.natDegree ≠ 0 → p ∈ Fs := fun a ha p hp hd =>
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨a, ha, Multiset.mem_toFinset.mpr hp⟩, hd⟩
  let P : ℝ[X][Y] := ∏ p ∈ Fs, p
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hFs p hp).1.ne_zero
  have hdouble : ∀ x y, ∀ p ∈ Fs, ∀ q ∈ Fs, p ≠ q → p.evalEval x y = 0 → q.evalEval x y = 0 →
      (derivative P).evalEval x y = 0 := fun x y p hp q hq hpq hpz hqz => by
    rw [derivative_prod_finset, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [evalEval_mul, evalEval_prod]
    by_cases hip : i = p
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hpq (hip ▸ h).symm, hq⟩) hqz, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun h => hip h.symm, hp⟩) hpz, zero_mul]
  obtain ⟨R, hR0, hRreg⟩ : ∃ R : ℝ[X], R ≠ 0 ∧ ∀ x y, R.eval x ≠ 0 →
      P.leadingCoeff.eval x ≠ 0 → P.evalEval x y = 0 → (derivative P).evalEval x y ≠ 0 := by
    by_cases hdeg : P.natDegree = 0
    · refine ⟨1, one_ne_zero, fun x y _ hlc hz => (hlc ?_).elim⟩
      rw [eq_C_of_natDegree_eq_zero hdeg, evalEval_C] at hz
      rwa [leadingCoeff, hdeg]
    let K := FractionRing ℝ[X]; let φ : ℝ[X] →+* K := algebraMap ℝ[X] K
    have hφ : Function.Injective φ := IsFractionRing.injective ℝ[X] K
    have : CharZero K := charZero_of_injective_algebraMap hφ
    have hirr : ∀ p ∈ Fs, Irreducible (p.map φ) := fun p hp =>
      (((hFs p hp).1.isPrimitive (hFs p hp).2.2).irreducible_iff_irreducible_map_fraction_map).mp (hFs p hp).1
    have hsep : (P.map φ).Separable := by
      rw [Polynomial.map_prod]
      refine separable_prod' (fun p hp q hq hpq => (hirr p hp).coprime_iff_not_dvd.mpr fun hdvd => hpq ?_)
        fun p hp => (hirr p hp).separable
      have hd := ((hFs p hp).1.isPrimitive (hFs p hp).2.2).dvd_of_fraction_map_dvd_fraction_map hdvd
      exact ((hFs p hp).1.associated_of_dvd (hFs q hq).1 hd).eq_of_normalized (hFs p hp).2.1 (hFs q hq).2.1
    have hcop : IsCoprime (P.map φ) ((derivative P).map φ) := by rw [← derivative_map]; exact (separable_def _).mp hsep
    let R := resultant P (derivative P)
    have hR : R ≠ 0 := fun h0 => by
      have h := resultant_ne_zero _ _ hcop
      rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map] at h
      exact h (by rw [show resultant P (derivative P) = R from rfl, h0, map_zero])
    obtain ⟨A, A', -, -, hbez⟩ := exists_mul_add_mul_eq_C_resultant
      (m := P.natDegree) (n := (derivative P).natDegree) P (derivative P) le_rfl le_rfl (Or.inl hdeg)
    refine ⟨R, hR, fun x y hRx _ hz hz' => hRx ?_⟩
    have h := congrArg (evalEval x y) hbez
    rw [evalEval_add, evalEval_mul, evalEval_mul, hz, hz', evalEval_C, zero_mul, zero_mul, add_zero] at h
    exact h.symm
  have hu : ∀ a : ℝ[X][Y], ∃ u : ℝ[X], u ≠ 0 ∧ (a ≠ 0 →
      a = C u * ((normalizedFactors a).filter fun p => p.natDegree ≠ 0).prod) := fun a => by
    by_cases ha : a = 0
    · exact ⟨1, one_ne_zero, fun h => (h ha).elim⟩
    · obtain ⟨u, hu, h⟩ := factor_split a ha; exact ⟨u, hu, fun _ => h⟩
  choose u hu0 hua using hu
  let Q : ℝ[X] := R * P.leadingCoeff * ∏ a ∈ B, u a
  have hQ0 : Q ≠ 0 := mul_ne_zero (mul_ne_zero hR0 (leadingCoeff_ne_zero.mpr hP0))
    (Finset.prod_ne_zero_iff.mpr fun a _ => hu0 a)
  have hQ : ∀ x, Q.eval x ≠ 0 → R.eval x ≠ 0 ∧ P.leadingCoeff.eval x ≠ 0 ∧
      ∀ a ∈ B, (u a).eval x ≠ 0 := fun x hx => by
    simp only [Q, eval_mul, eval_prod] at hx
    exact ⟨fun h => hx (by simp [h]), fun h => hx (by simp [h]),
      fun a ha h => hx (by rw [Finset.prod_eq_zero ha h, mul_zero])⟩
  have hPz (x y) : P.evalEval x y = 0 ↔ ∃ p ∈ Fs, p.evalEval x y = 0 := by
    rw [evalEval_prod, Finset.prod_eq_zero_iff]
  refine ⟨P, Q, hQ0, fun x hx => ⟨(hQ x hx).2.1, fun y hz => hRreg x y (hQ x hx).1 (hQ x hx).2.1 hz⟩,
    fun a haB ha => ⟨∏ q ∈ Fs.filter (· ∉ normalizedFactors a), q, fun x y hx => ?_⟩⟩
  have hreg := hRreg x y (hQ x hx).1 (hQ x hx).2.1
  have haz : a.evalEval x y = 0 ↔ ∃ p ∈ normalizedFactors a, p.natDegree ≠ 0 ∧ p.evalEval x y = 0 := by
    conv_lhs => rw [hua a ha]
    rw [evalEval_mul, evalEval_C, evalEval_multiset_prod, mul_eq_zero, Multiset.prod_eq_zero_iff]
    simp [(hQ x hx).2.2 a haB, and_assoc]
  have hgz : (∏ q ∈ Fs.filter (· ∉ normalizedFactors a), q).evalEval x y = 0 ↔
      ∃ q ∈ Fs, q ∉ normalizedFactors a ∧ q.evalEval x y = 0 := by
    rw [evalEval_prod, Finset.prod_eq_zero_iff]; simp [and_assoc]
  refine ⟨fun hz => by obtain ⟨p, hp, hd, hpz⟩ := haz.mp hz; exact (hPz x y).mpr ⟨p, hmemFs a haB p hp hd, hpz⟩,
    fun hz => ⟨fun haz' hg => ?_, fun hg => ?_⟩⟩
  · obtain ⟨p, hp, hd, hpz⟩ := haz.mp haz'; obtain ⟨q, hq, hn, hqz⟩ := hgz.mp hg
    exact hreg hz (hdouble x y p (hmemFs a haB p hp hd) q hq (fun h => hn (h ▸ hp)) hpz hqz)
  · obtain ⟨p, hp, hpz⟩ := (hPz x y).mp hz
    by_cases hpa : p ∈ normalizedFactors a
    · exact haz.mpr ⟨p, hpa, (hFs p hp).2.2, hpz⟩
    · exact (hg (hgz.mpr ⟨p, hp, hpa, hpz⟩)).elim

theorem evalEval_eq_sum (a : ℝ[X][Y]) (x y : ℝ) :
    a.evalEval x y = ∑ i ∈ Finset.range (a.natDegree + 1), (a.coeff i).eval x * y ^ i := by
  rw [← eval₂_evalRingHom, eval₂_eq_sum_range]; rfl

theorem continuous_evalEval (a : ℝ[X][Y]) :
    Continuous fun p : ℝ × ℝ => a.evalEval p.1 p.2 := by
  simp_rw [evalEval_eq_sum]
  exact continuous_finsetSum _ fun i _ => ((a.coeff i).continuous.comp continuous_fst).mul (continuous_snd.pow i)

theorem hasDerivAt_evalEval (a : ℝ[X][Y]) (x y : ℝ) :
    HasDerivAt (fun t => a.evalEval x t) ((derivative a).evalEval x y) y := by
  simpa only [derivative_map, map_evalRingHom_eval] using (a.map (evalRingHom x)).hasDerivAt y

theorem local_root_pos {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (hd : ∀ x y, HasDerivAt (F x) (G x y) y)
    {x₀ y₀ : ℝ} (h0 : F x₀ y₀ = 0) (h1 : 0 < G x₀ y₀) :
    ∃ ε₀ > 0, ∃ δ₀ > 0,
      (∀ x, |x - x₀| < δ₀ → ∀ y y', |y - y₀| ≤ ε₀ → |y' - y₀| ≤ ε₀ →
        F x y = 0 → F x y' = 0 → y = y') ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ δ > 0, ∀ x, |x - x₀| < δ → ∃ y, |y - y₀| < ε ∧ F x y = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hG) (x₀, y₀) h1
  have hmono : ∀ x, |x - x₀| < r → StrictMonoOn (F x) (Icc (y₀ - r / 2) (y₀ + r / 2)) := fun x hx =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y _ => (hd x y).continuousAt.continuousWithinAt) fun y hy => by
      rw [interior_Icc] at hy; rw [(hd x y).deriv]
      exact hball (show (x, y) ∈ Metric.ball (x₀, y₀) r by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hx (abs_lt.mpr ⟨by linarith [hy.1, hr], by linarith [hy.2, hr]⟩))
  refine ⟨r / 2, by positivity, r, hr, fun x hx y y' hy hy' hz hz' =>
    (hmono x hx).injOn (by rw [abs_le] at hy; exact ⟨by linarith, by linarith⟩)
      (by rw [abs_le] at hy'; exact ⟨by linarith, by linarith⟩) (hz.trans hz'.symm), fun ε hε hε' => ?_⟩
  have hm := hmono x₀ (by simpa using hr)
  have hc (c : ℝ) : Continuous fun x => F x c := hF.comp (continuous_id.prodMk continuous_const)
  have hlo : F x₀ (y₀ - ε) < 0 := h0 ▸ hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhi : 0 < F x₀ (y₀ + ε) := h0 ▸ hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp <|
    ((hc (y₀ - ε)).continuousAt.eventually (gt_mem_nhds hlo)).and ((hc (y₀ + ε)).continuousAt.eventually (lt_mem_nhds hhi))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  obtain ⟨y, hy, hz⟩ := intermediate_value_Ioo (by linarith)
    (fun y _ => (hd x y).continuousAt.continuousWithinAt) (h (by rwa [Real.dist_eq]))
  exact ⟨y, abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩, hz⟩

theorem local_root {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2)
    (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) (hd : ∀ x y, HasDerivAt (F x) (G x y) y)
    {x₀ y₀ : ℝ} (h0 : F x₀ y₀ = 0) (h1 : G x₀ y₀ ≠ 0) :
    ∃ ε₀ > 0, ∃ δ₀ > 0,
      (∀ x, |x - x₀| < δ₀ → ∀ y y', |y - y₀| ≤ ε₀ → |y' - y₀| ≤ ε₀ →
        F x y = 0 → F x y' = 0 → y = y') ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ δ > 0, ∀ x, |x - x₀| < δ → ∃ y, |y - y₀| < ε ∧ F x y = 0 := by
  rcases lt_or_gt_of_ne h1 with h | h
  · simpa only [neg_eq_zero] using local_root_pos (F := fun x y => -F x y) (G := fun x y => -G x y)
      hF.neg hG.neg (fun x y => (hd x y).neg) (by simpa using h0) (by simpa using h)
  · exact local_root_pos hF hG hd h0 h

theorem roots_near (P : ℝ[X][Y]) {x₀ : ℝ} (hlc : P.leadingCoeff.eval x₀ ≠ 0) {U : Set ℝ}
    (hU : IsOpen U) (hroots : ∀ y, P.evalEval x₀ y = 0 → y ∈ U) :
    ∃ δ > 0, ∀ x, |x - x₀| < δ → ∀ y, P.evalEval x y = 0 → y ∈ U := by
  let Rv : ℝ[X][Y] := reflect P.natDegree P
  have hRv0 : Rv.evalEval x₀ 0 ≠ 0 := by
    have : Rv.evalEval x₀ 0 = P.leadingCoeff.eval x₀ := by
      change eval x₀ (eval (C 0) Rv) = _
      rw [C_0, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_natDegree]
    rwa [this]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun (continuous_evalEval Rv) continuous_const) (x₀, 0) hRv0
  have hbound : ∀ x, |x - x₀| < r → ∀ y, P.evalEval x y = 0 → |y| ≤ r⁻¹ := fun x hx y hy => by
    by_contra hlt; rw [not_le] at hlt
    have hy0 : y ≠ 0 := abs_pos.mp ((inv_pos.mpr hr).trans hlt)
    let _ := invertibleOfNonzero hy0
    have hid := eval₂_reflect_mul_pow (evalRingHom x) y P.natDegree P le_rfl
    rw [eval₂_evalRingHom, invOf_eq_inv] at hid
    have hne : Rv.evalEval x y⁻¹ ≠ 0 := hball (show (x, y⁻¹) ∈ Metric.ball (x₀, (0 : ℝ)) r by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hx (by rw [abs_inv]; exact inv_lt_of_inv_lt₀ hr hlt))
    exact mul_ne_zero hne (pow_ne_zero _ hy0) (hid.trans hy)
  obtain ⟨u, v, hu, -, hxu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton (isCompact_Icc.diff hU)
    (isOpen_ne_fun (continuous_evalEval P) continuous_const) (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩; obtain rfl : x = x₀ := hx; exact fun h => hy.2 (hroots y h))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hu x₀ (hxu rfl)
  refine ⟨min r δ₂, lt_min hr hδ₂, fun x hx y hy => by_contra fun hyU => ?_⟩
  have hyb := abs_le.mp (hbound x (hx.trans_le (min_le_left _ _)) y hy)
  exact huv (⟨hball₂ (by rw [Metric.mem_ball, Real.dist_eq]; exact hx.trans_le (min_le_right _ _)),
    hKv ⟨⟨hyb.1, hyb.2⟩, hyU⟩⟩ : (x, y) ∈ u ×ˢ v) hy

noncomputable def rts (P : ℝ[X][Y]) (x : ℝ) : Finset ℝ :=
  (P.map (evalRingHom x)).roots.toFinset

theorem mem_rts {P : ℝ[X][Y]} {x : ℝ} (h : P.leadingCoeff.eval x ≠ 0) {y : ℝ} :
    y ∈ rts P x ↔ P.evalEval x y = 0 := by
  have hne : P.map (evalRingHom x) ≠ 0 := fun h0 => h (by
    simpa [coeff_map] using congrArg (fun q : ℝ[X] => q.coeff P.natDegree) h0)
  rw [rts, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, map_evalRingHom_eval]

theorem exists_pos_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 < f i) :
    ∃ c > 0, ∀ i ∈ s, c ≤ f i := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨s.inf' hs f, (Finset.lt_inf'_iff hs).mpr h, fun i hi => Finset.inf'_le f hi⟩

theorem local_structure (P : ℝ[X][Y]) {x₀ : ℝ} (hlc : P.leadingCoeff.eval x₀ ≠ 0)
    (hsimple : ∀ y, P.evalEval x₀ y = 0 → (derivative P).evalEval x₀ y ≠ 0) {n : ℕ}
    (hn : (rts P x₀).card = n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, |x - x₀| < δ → ∃ hc : (rts P x).card = n,
      ∀ i, |(rts P x).orderEmbOfFin hc i - (rts P x₀).orderEmbOfFin hn i| < ε := by
  classical
  let e := (rts P x₀).orderEmbOfFin hn
  have hroot (i) : P.evalEval x₀ (e i) = 0 := (mem_rts hlc).mp (Finset.orderEmbOfFin_mem _ _ i)
  choose ε₀ hε₀ δ₀ hδ₀ huniq hexist using fun i =>
    local_root (continuous_evalEval P) (continuous_evalEval (derivative P))
      (hasDerivAt_evalEval P) (hroot i) (hsimple _ (hroot i))
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_pos_le Finset.univ ε₀ fun i _ => hε₀ i
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_pos_le (Finset.univ : Finset (Fin n × Fin n))
    (fun p => if p.1 < p.2 then (e p.2 - e p.1) / 2 else 1) (by
      intro p _; split_ifs with h
      · linarith [e.strictMono h]
      · exact one_pos)
  set ε' := min ε (min c₁ c₂)
  have hε'pos : 0 < ε' := lt_min hε (lt_min hc₁ hc₂)
  have hε'0 (i) : ε' ≤ ε₀ i := (min_le_right _ _).trans ((min_le_left _ _).trans (hc₁' i (Finset.mem_univ i)))
  have hgap : ∀ i j, i < j → e i + ε' ≤ e j - ε' := fun i j hij => by
    have h1 := hc₂' (i, j) (Finset.mem_univ _); simp only [hij, if_true] at h1
    have h2 : ε' ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  choose δ₁ hδ₁ hex using fun i => hexist i ε' hε'pos (hε'0 i)
  obtain ⟨δ₂, hδ₂, hnear⟩ := roots_near P hlc (U := ⋃ i, Ioo (e i - ε') (e i + ε'))
    (isOpen_iUnion fun _ => isOpen_Ioo) fun y hy => by
    obtain ⟨i, rfl⟩ : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (mem_rts hlc).mpr hy
    exact mem_iUnion.mpr ⟨i, by constructor <;> linarith⟩
  obtain ⟨δ₃, hδ₃, hlc'⟩ := Metric.eventually_nhds_iff.mp (P.leadingCoeff.continuous.continuousAt.eventually_ne hlc)
  obtain ⟨c₃, hc₃, hc₃'⟩ := exists_pos_le Finset.univ (fun i => min (δ₀ i) (δ₁ i)) fun i _ => lt_min (hδ₀ i) (hδ₁ i)
  refine ⟨min (min δ₂ δ₃) c₃, lt_min (lt_min hδ₂ hδ₃) hc₃, fun x hx => ?_⟩
  have hx₂ : |x - x₀| < δ₂ := hx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlcx := hlc' (by rw [Real.dist_eq]; exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hx₀i (i) : |x - x₀| < δ₀ i :=
    hx.trans_le ((min_le_right _ _).trans ((hc₃' i (Finset.mem_univ i)).trans (min_le_left _ _)))
  have hx₁i (i) : |x - x₀| < δ₁ i :=
    hx.trans_le ((min_le_right _ _).trans ((hc₃' i (Finset.mem_univ i)).trans (min_le_right _ _)))
  choose f hf hfz using fun i => hex i x (hx₁i i)
  have hmono : StrictMono f := fun i j hij => by
    have h1 := abs_lt.mp (hf i); have h2 := abs_lt.mp (hf j); linarith [h1.2, h2.1, hgap i j hij]
  have hmem (i) : f i ∈ rts P x := (mem_rts hlcx).mpr (hfz i)
  have himg : rts P x = Finset.univ.image f := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hy => ?_, fun ⟨i, hi⟩ => hi ▸ hmem i⟩
    have hyz := (mem_rts hlcx).mp hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hnear x hx₂ y hyz)
    exact ⟨i, huniq i x (hx₀i i) (f i) y ((hf i).le.trans (hε'0 i))
      (abs_le.mpr ⟨by linarith [hi.1, hε'0 i], by linarith [hi.2, hε'0 i]⟩) (hfz i) hyz⟩
  have hc : (rts P x).card = n := by
    rw [himg, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hc, fun i => ?_⟩
  rw [← Finset.orderEmbOfFin_unique hc hmem hmono]
  exact (hf i).trans_le (min_le_left _ _)

theorem exists_root_curves {I : Set ℝ} (hI : IsPreconnected I) (P : ℝ[X][Y])
    (hreg : ∀ x ∈ I, P.leadingCoeff.eval x ≠ 0 ∧
      ∀ y, P.evalEval x y = 0 → (derivative P).evalEval x y ≠ 0) :
    ∃ (N : ℕ) (ξ : Fin N → ℝ → ℝ), (∀ i, ContinuousOn (ξ i) I) ∧
      (∀ x ∈ I, StrictMono fun i => ξ i x) ∧
      ∀ x ∈ I, ∀ y, P.evalEval x y = 0 ↔ ∃ i, ξ i x = y := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨xb, hxb⟩
  · exact ⟨0, fun i => i.elim0, by simp, by simp, by simp⟩
  have hcard : ∀ x ∈ I, (rts P x).card = (rts P xb).card := fun x hx =>
    hI.constant (fun x₀ hx₀ => by
      obtain ⟨δ, hδ, h⟩ := local_structure P (hreg x₀ hx₀).1 (hreg x₀ hx₀).2 rfl one_pos
      exact (continuousAt_const.congr ((Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx =>
        (h x (by rwa [← Real.dist_eq])).1⟩).mono fun _ h => h.symm)).continuousWithinAt) hx hxb
  let ξ : Fin (rts P xb).card → ℝ → ℝ := fun i x =>
    if h : (rts P x).card = (rts P xb).card then (rts P x).orderEmbOfFin h i else 0
  refine ⟨(rts P xb).card, ξ, fun i x₀ hx₀ => ContinuousAt.continuousWithinAt <| Metric.continuousAt_iff.mpr fun ε hε => ?_,
    fun x hx i j hij => by simpa only [ξ, dif_pos (hcard x hx)] using ((rts P x).orderEmbOfFin (hcard x hx)).strictMono hij,
    fun x hx y => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := local_structure P (hreg x₀ hx₀).1 (hreg x₀ hx₀).2 (hcard x₀ hx₀) hε
    exact ⟨δ, hδ, fun x hx => by
      obtain ⟨hc, hclose⟩ := h x (by rwa [← Real.dist_eq])
      simpa only [Real.dist_eq, ξ, dif_pos hc, dif_pos (hcard x₀ hx₀)] using hclose i⟩
  · rw [← mem_rts (hreg x hx).1]
    constructor
    · intro hy
      obtain ⟨i, hi⟩ : y ∈ Set.range ((rts P x).orderEmbOfFin (hcard x hx)) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact ⟨i, by simp [ξ, dif_pos (hcard x hx), hi]⟩
    · rintro ⟨i, rfl⟩; simp only [ξ, dif_pos (hcard x hx)]; exact Finset.orderEmbOfFin_mem _ _ i

theorem mem_of_abs_le {α β : Ultrafilter (Point n)} {a b : Poly n}
    (hb : b ∈ separatingIdeal α β)
    (h : ∀ᶠ x in β, |MvPolynomial.eval x a| ≤ |MvPolynomial.eval x b|) :
    a ∈ separatingIdeal α β := by
  obtain ⟨t, ht, ht'⟩ := dominate_of_mem hb
  have htm : t ∈ separatingIdeal α β := Ideal.subset_span
    ⟨ht, ht'.mono fun x hx => by linarith [abs_nonneg (MvPolynomial.eval x b)]⟩
  rcases α.em (fun x => 0 ≤ MvPolynomial.eval x a) with ha | ha
  · have hg : a + t ∈ separatingIdeal α β := Ideal.subset_span
      ⟨by filter_upwards [ha, ht] with x h₁ h₂; simpa using add_nonneg h₁ h₂,
       by filter_upwards [h, ht'] with x h₁ h₂; simp only [map_add]; linarith [le_abs_self (MvPolynomial.eval x a)]⟩
    simpa using (separatingIdeal α β).sub_mem hg htm
  · have hg : -a + t ∈ separatingIdeal α β := Ideal.subset_span
      ⟨by filter_upwards [ha, ht] with x h₁ h₂; simp only [map_add, map_neg]; linarith [not_le.mp h₁],
       by filter_upwards [h, ht'] with x h₁ h₂; simp only [map_add, map_neg]; linarith [neg_abs_le (MvPolynomial.eval x a)]⟩
    simpa using (separatingIdeal α β).neg_mem ((separatingIdeal α β).sub_mem hg htm)

theorem mem_of_sub_mem {α β : Ultrafilter (Point n)} {u v : Poly n}
    (h : u - v ∈ separatingIdeal α β) (hu : ∀ᶠ x in α, 0 ≤ MvPolynomial.eval x u)
    (hv : ∀ᶠ x in β, MvPolynomial.eval x v ≤ 0) :
    u ∈ separatingIdeal α β ∧ v ∈ separatingIdeal α β := by
  have key : v ∈ separatingIdeal α β := by
    rcases β.em (fun x => |MvPolynomial.eval x v| ≤ |MvPolynomial.eval x (u - v)|) with hc | hc
    · exact mem_of_abs_le h hc
    · simpa using (separatingIdeal α β).sub_mem (Ideal.subset_span ⟨hu, by
        filter_upwards [hc, hv] with x h₁ h₂
        rw [not_le, map_sub, abs_of_nonpos h₂] at h₁
        linarith [le_abs_self (MvPolynomial.eval x u - MvPolynomial.eval x v)]⟩) h
  exact ⟨by simpa using (separatingIdeal α β).add_mem h key, key⟩

theorem mem_of_C_mul_mem {J : Ideal (Poly n)} {c : ℝ} (hc : c ≠ 0) {p : Poly n}
    (h : MvPolynomial.C c * p ∈ J) : p ∈ J := by
  convert J.mul_mem_left (MvPolynomial.C c⁻¹) h using 1
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

theorem crit_above {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a < b)
    (h0 : f a = 0) (h1 : 0 < f' a) (h2 : f b < 0) : ∃ c ∈ Ioo a b, f' c = 0 ∧ 0 < f c := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    fun t _ => (hf t).continuousAt.continuousWithinAt
  have hright : ∀ᶠ t in 𝓝[>] a, 0 < slope f a t :=
    ((hasDerivAt_iff_tendsto_slope.mp (hf a)).eventually (lt_mem_nhds h1)).filter_mono
      (nhdsWithin_mono a fun _ ht => ne_of_gt ht)
  obtain ⟨t, hts, hta, htb⟩ := (hright.and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field, h0, sub_zero] at hts
  have hfc : 0 < f c := ((div_pos_iff_of_pos_right (sub_pos.mpr hta)).mp hts).trans_le (hmax ⟨hta.le, htb.le⟩)
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 fun h => by linarith [h ▸ h0],
    lt_of_le_of_ne hc.2 fun h => by linarith [h ▸ h2]⟩
  exact ⟨c, hc', (hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)).hasDerivAt_eq_zero (hf c), hfc⟩

theorem crit_below {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {a b : ℝ} (hab : a < b)
    (h0 : f b = 0) (h1 : 0 < f' b) (h2 : 0 < f a) : ∃ c ∈ Ioo a b, f' c = 0 ∧ f c < 0 := by
  obtain ⟨c, hc, hc0, hcpos⟩ := crit_above (f := fun t => -f (-t)) (f' := fun t => f' (-t))
    (fun t => by
      have h : HasDerivAt (fun t => -f (-t)) (-(f' (-t) * -1)) t := ((hf (-t)).comp t (hasDerivAt_neg t)).neg
      simpa using h)
    (neg_lt_neg hab) (by simp [h0]) (by simpa using h1) (by simpa using h2)
  exact ⟨-c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, hc0, by simpa using hcpos⟩

theorem root_Ioc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (ha : 0 < f a)
    (hb : f b ≤ 0) : ∃ c ∈ Ioc a b, f c = 0 := by
  obtain ⟨c, hc, h⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb, ha.le⟩
  exact ⟨c, ⟨lt_of_le_of_ne hc.1 fun h' => ha.ne' (h' ▸ h), hc.2⟩, h⟩

theorem root_Ico {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (ha : f a ≤ 0)
    (hb : 0 < f b) : ∃ c ∈ Ico a b, f c = 0 := by
  obtain ⟨c, hc, h⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha, hb.le⟩
  exact ⟨c, ⟨hc.1, lt_of_le_of_ne hc.2 fun h' => hb.ne' (h' ▸ h)⟩, h⟩

def stripSet (I : Set ℝ) : Set (Point 2) := {z | z 0 ∈ I}

noncomputable abbrev toMv : ℝ[X][Y] ≃ₐ[ℝ] Poly 2 := Polynomial.Bivariate.equivMvPolynomial ℝ

theorem eval_toMv (z : Point 2) (a : ℝ[X][Y]) :
    MvPolynomial.eval z (toMv a) = a.evalEval (z 0) (z 1) :=
  RingHom.congr_fun (show (MvPolynomial.eval z).comp (toMv : ℝ[X][Y] ≃ₐ[ℝ] Poly 2).toAlgHom.toRingHom =
    evalEvalRingHom (z 0) (z 1) by ext <;> simp [toMv]) a

theorem toMv_rem (a : ℝ[X][Y]) : toMv (rem a) =
    MvPolynomial.C (a.natDegree : ℝ) * toMv a - MvPolynomial.X 1 * toMv (derivative a) := by
  simp [rem, toMv]

theorem mem_of_deriv_rem {J : Ideal (Poly 2)} {a : ℝ[X][Y]} (h0 : a.natDegree ≠ 0)
    (h1 : toMv (derivative a) ∈ J) (h2 : toMv (rem a) ∈ J) : toMv a ∈ J := by
  apply mem_of_C_mul_mem (Nat.cast_ne_zero.mpr h0)
  have h3 := J.add_mem h2 (J.mul_mem_left (MvPolynomial.X 1) h1)
  rw [toMv_rem] at h3; simpa using h3

structure StripData (I : Set ℝ) (B : Finset ℝ[X][Y]) where
  N : ℕ
  ξ : Fin N → ℝ → ℝ
  mono : ∀ x ∈ I, StrictMono fun i => ξ i x
  cont : ∀ i, ContinuousOn (ξ i) I
  zeros : ∀ a ∈ B, a ≠ 0 → ∀ x ∈ I, ∀ y, a.evalEval x y = 0 → ∃ i, ξ i x = y
  inv : ∀ a ∈ B, ∀ i, (∀ x ∈ I, a.evalEval x (ξ i x) = 0) ∨
    (∀ x ∈ I, 0 < a.evalEval x (ξ i x)) ∨ (∀ x ∈ I, a.evalEval x (ξ i x) < 0)

namespace StripData

variable {I : Set ℝ} {B : Finset ℝ[X][Y]} (st : StripData I B)

include st in
theorem lt_of_lt {i j : Fin st.N} {x : ℝ} (hx : x ∈ I) (h : st.ξ i x < st.ξ j x) :
    ∀ x' ∈ I, st.ξ i x' < st.ξ j x' := fun x' hx' =>
  (st.mono x' hx').lt_iff_lt.mpr ((st.mono x hx).lt_iff_lt.mp h)

theorem root_curve {a : ℝ[X][Y]} (ha : a ∈ B) {i : Fin st.N} {x : ℝ} (hx : x ∈ I)
    (h : a.evalEval x (st.ξ i x) = 0) : ∀ x' ∈ I, a.evalEval x' (st.ξ i x') = 0 := by
  rcases st.inv a ha i with h0 | hp | hn
  · exact h0
  · exact absurd h (hp x hx).ne'
  · exact absurd h (hn x hx).ne

theorem sign_curve {a : ℝ[X][Y]} (ha : a ∈ B) {i : Fin st.N} {x : ℝ} (hx : x ∈ I) {s : ℝ}
    (h : 0 < s * a.evalEval x (st.ξ i x)) : ∀ x' ∈ I, 0 < s * a.evalEval x' (st.ξ i x') := fun x' hx' => by
  rcases st.inv a ha i with h0 | hp | hn
  · rw [h0 x hx, mul_zero] at h; exact absurd h (lt_irrefl _)
  · exact mul_pos (pos_of_mul_pos_left h (hp x hx).le) (hp x' hx')
  · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left h (hn x hx).le) (hn x' hx')

theorem band_sign {α β : Ultrafilter (Point 2)} (hα : stripSet I ∈ α) (hβ : stripSet I ∈ β)
    {r : ℝ[X][Y]} (hr : r ∈ B) (hr0 : r ≠ 0) (hrJ : toMv r ∉ separatingIdeal α β)
    (IH : ∀ i, (∀ x ∈ I, r.evalEval x (st.ξ i x) = 0) → (∀ᶠ z : Point 2 in α, z 1 ≤ st.ξ i (z 0)) →
      (∀ᶠ z : Point 2 in β, st.ξ i (z 0) ≤ z 1) → toMv r ∈ separatingIdeal α β)
    {j : Fin st.N} (hjα : ∀ᶠ z : Point 2 in α, z 1 < st.ξ j (z 0)) (hjβ : ∀ᶠ z : Point 2 in β, st.ξ j (z 0) < z 1)
    {t : ℝ} (ht : ∀ x ∈ I, 0 < t * r.evalEval x (st.ξ j x)) :
    (∀ᶠ z : Point 2 in α, 0 < t * r.evalEval (z 0) (z 1)) ∧ (∀ᶠ z : Point 2 in β, 0 < t * r.evalEval (z 0) (z 1)) := by
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem hα
  have ht0 : t ≠ 0 := by rintro rfl; simpa using ht _ hz₀
  have hcont (x : ℝ) : Continuous fun y => t * r.evalEval x y :=
    continuous_const.mul ((continuous_evalEval r).comp (continuous_const.prodMk continuous_id))
  constructor <;> refine by_contra fun hn => ?_
  · have hle := (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt
    have hex : ∀ᶠ z : Point 2 in α, ∃ k, z 1 ≤ st.ξ k (z 0) ∧ st.ξ k (z 0) < st.ξ j (z 0) ∧
        r.evalEval (z 0) (st.ξ k (z 0)) = 0 := by
      filter_upwards [hle, hjα, hα] with z hz hlt hzI
      obtain ⟨c, hc, hc0⟩ := root_Ico (hcont (z 0)) hlt.le hz (ht _ hzI)
      have hc0' := (mul_eq_zero.mp hc0).resolve_left ht0
      obtain ⟨k, rfl⟩ := st.zeros r hr hr0 _ hzI c hc0'
      exact ⟨k, hc.1, hc.2, hc0'⟩
    obtain ⟨k, hk⟩ := (Ultrafilter.eventually_exists_iff (f := α)).mp hex
    obtain ⟨z₁, hz₁, hz₁I⟩ := (hk.and hα).exists
    exact hrJ (IH k (st.root_curve hr hz₁I hz₁.2.2) (hk.mono fun _ h => h.1)
      (by filter_upwards [hjβ, hβ] with z hz hzI; exact ((st.lt_of_lt hz₁I hz₁.2.1 _ hzI).trans hz).le))
  · have hle := (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt
    have hex : ∀ᶠ z : Point 2 in β, ∃ k, st.ξ j (z 0) < st.ξ k (z 0) ∧ st.ξ k (z 0) ≤ z 1 ∧
        r.evalEval (z 0) (st.ξ k (z 0)) = 0 := by
      filter_upwards [hle, hjβ, hβ] with z hz hlt hzI
      obtain ⟨c, hc, hc0⟩ := root_Ioc (hcont (z 0)) hlt.le (ht _ hzI) hz
      have hc0' := (mul_eq_zero.mp hc0).resolve_left ht0
      obtain ⟨k, rfl⟩ := st.zeros r hr hr0 _ hzI c hc0'
      exact ⟨k, hc.1, hc.2, hc0'⟩
    obtain ⟨k, hk⟩ := (Ultrafilter.eventually_exists_iff (f := β)).mp hex
    obtain ⟨z₁, hz₁, hz₁I⟩ := (hk.and hβ).exists
    exact hrJ (IH k (st.root_curve hr hz₁I hz₁.2.2)
      (by filter_upwards [hjα, hα] with z hz hzI; exact (hz.trans (st.lt_of_lt hz₁I hz₁.1 _ hzI)).le)
      (hk.mono fun _ h => h.2.1))

theorem claim_simple {α β : Ultrafilter (Point 2)} (hα : stripSet I ∈ α) (hβ : stripSet I ∈ β)
    {a : ℝ[X][Y]} (ha' : derivative a ∈ B) (hr : rem a ∈ B) (h0 : a.natDegree ≠ 0)
    (IHa' : ∀ i, (∀ x ∈ I, (derivative a).evalEval x (st.ξ i x) = 0) →
      (∀ᶠ z : Point 2 in α, z 1 ≤ st.ξ i (z 0)) → (∀ᶠ z : Point 2 in β, st.ξ i (z 0) ≤ z 1) →
      toMv (derivative a) ∈ separatingIdeal α β)
    (IHr : ∀ i, (∀ x ∈ I, (rem a).evalEval x (st.ξ i x) = 0) →
      (∀ᶠ z : Point 2 in α, z 1 ≤ st.ξ i (z 0)) → (∀ᶠ z : Point 2 in β, st.ξ i (z 0) ≤ z 1) →
      toMv (rem a) ∈ separatingIdeal α β)
    {i : Fin st.N} (hroot : ∀ x ∈ I, a.evalEval x (st.ξ i x) = 0)
    (hαlt : ∀ᶠ z : Point 2 in α, z 1 < st.ξ i (z 0)) (hβlt : ∀ᶠ z : Point 2 in β, st.ξ i (z 0) < z 1)
    {s : ℝ} (hs : ∀ x ∈ I, 0 < s * (derivative a).evalEval x (st.ξ i x)) :
    toMv a ∈ separatingIdeal α β := by
  obtain ⟨z₀, hz₀⟩ := Filter.nonempty_of_mem hα
  have hd : (0 : ℝ) < a.natDegree := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hs0 : s ≠ 0 := by rintro rfl; simpa using hs _ hz₀
  have hda0 : derivative a ≠ 0 := fun h => by simpa [h] using hs _ hz₀
  have hder (x : ℝ) (y : ℝ) := (hasDerivAt_evalEval a x y).const_mul s
  by_cases hgood : (∀ᶠ z : Point 2 in α, s * a.evalEval (z 0) (z 1) ≤ 0) ∧
      (∀ᶠ z : Point 2 in β, 0 ≤ s * a.evalEval (z 0) (z 1))
  · refine mem_of_C_mul_mem (neg_ne_zero.mpr hs0) <| Ideal.subset_span
      ⟨hgood.1.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; linarith,
       hgood.2.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; linarith⟩
  rw [not_and_or] at hgood
  rcases hgood with hbad | hbad
  · have hpos := (Ultrafilter.eventually_not.mpr hbad).mono fun _ => lt_of_not_ge
    have hcrit : ∀ᶠ z : Point 2 in α, ∃ j, z 1 < st.ξ j (z 0) ∧ st.ξ j (z 0) < st.ξ i (z 0) ∧
        (derivative a).evalEval (z 0) (st.ξ j (z 0)) = 0 ∧ s * a.evalEval (z 0) (st.ξ j (z 0)) < 0 := by
      filter_upwards [hpos, hαlt, hα] with z hz hlt hzI
      obtain ⟨c, hc, hc0, hcneg⟩ := crit_below (hder (z 0)) hlt (by rw [hroot _ hzI, mul_zero]) (hs _ hzI) hz
      have hc0' := (mul_eq_zero.mp hc0).resolve_left hs0
      obtain ⟨j, rfl⟩ := st.zeros _ ha' hda0 _ hzI c hc0'
      exact ⟨j, hc.1, hc.2, hc0', hcneg⟩
    obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := α)).mp hcrit
    obtain ⟨z₁, hz₁, hz₁I⟩ := (hj.and hα).exists
    have hjα : ∀ᶠ z : Point 2 in α, z 1 < st.ξ j (z 0) := hj.mono fun _ h => h.1
    have hjβ : ∀ᶠ z : Point 2 in β, st.ξ j (z 0) < z 1 := by
      filter_upwards [hβlt, hβ] with z hz hzI; exact (st.lt_of_lt hz₁I hz₁.2.1 _ hzI).trans hz
    have hmem' := IHa' j (st.root_curve ha' hz₁I hz₁.2.2.1) (hjα.mono fun _ h => h.le) (hjβ.mono fun _ h => h.le)
    by_cases hrJ : toMv (rem a) ∈ separatingIdeal α β
    · exact mem_of_deriv_rem h0 hmem' hrJ
    have hrsign : ∀ x ∈ I, 0 < -s * (rem a).evalEval x (st.ξ j x) := st.sign_curve hr hz₁I
      (by rw [evalEval_rem, hz₁.2.2.1, mul_zero, sub_zero]; nlinarith [hz₁.2.2.2])
    obtain ⟨-, hrβ⟩ := st.band_sign hα hβ hr (fun h => by simpa [h] using hrsign _ hz₁I) hrJ IHr hjα hjβ hrsign
    have hsub : MvPolynomial.C (s * a.natDegree) * toMv a - MvPolynomial.C s * toMv (rem a) ∈ separatingIdeal α β := by
      convert Ideal.mul_mem_left _ (MvPolynomial.C s * MvPolynomial.X 1) hmem' using 1; rw [toMv_rem, map_mul]; ring
    exact mem_of_C_mul_mem (mul_ne_zero hs0 hd.ne') (mem_of_sub_mem hsub
      (hpos.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; nlinarith)
      (hrβ.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; linarith)).1
  · have hneg := (Ultrafilter.eventually_not.mpr hbad).mono fun _ => lt_of_not_ge
    have hcrit : ∀ᶠ z : Point 2 in β, ∃ j, st.ξ i (z 0) < st.ξ j (z 0) ∧ st.ξ j (z 0) < z 1 ∧
        (derivative a).evalEval (z 0) (st.ξ j (z 0)) = 0 ∧ 0 < s * a.evalEval (z 0) (st.ξ j (z 0)) := by
      filter_upwards [hneg, hβlt, hβ] with z hz hlt hzI
      obtain ⟨c, hc, hc0, hcpos⟩ := crit_above (hder (z 0)) hlt (by rw [hroot _ hzI, mul_zero]) (hs _ hzI) hz
      have hc0' := (mul_eq_zero.mp hc0).resolve_left hs0
      obtain ⟨j, rfl⟩ := st.zeros _ ha' hda0 _ hzI c hc0'
      exact ⟨j, hc.1, hc.2, hc0', hcpos⟩
    obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := β)).mp hcrit
    obtain ⟨z₁, hz₁, hz₁I⟩ := (hj.and hβ).exists
    have hjβ : ∀ᶠ z : Point 2 in β, st.ξ j (z 0) < z 1 := hj.mono fun _ h => h.2.1
    have hjα : ∀ᶠ z : Point 2 in α, z 1 < st.ξ j (z 0) := by
      filter_upwards [hαlt, hα] with z hz hzI; exact hz.trans (st.lt_of_lt hz₁I hz₁.1 _ hzI)
    have hmem' := IHa' j (st.root_curve ha' hz₁I hz₁.2.2.1) (hjα.mono fun _ h => h.le) (hjβ.mono fun _ h => h.le)
    by_cases hrJ : toMv (rem a) ∈ separatingIdeal α β
    · exact mem_of_deriv_rem h0 hmem' hrJ
    have hrsign : ∀ x ∈ I, 0 < s * (rem a).evalEval x (st.ξ j x) := st.sign_curve hr hz₁I
      (by rw [evalEval_rem, hz₁.2.2.1, mul_zero, sub_zero]; nlinarith [hz₁.2.2.2])
    obtain ⟨hrα, -⟩ := st.band_sign hα hβ hr (fun h => by simpa [h] using hrsign _ hz₁I) hrJ IHr hjα hjβ hrsign
    have hsub : MvPolynomial.C s * toMv (rem a) - MvPolynomial.C (s * a.natDegree) * toMv a ∈ separatingIdeal α β := by
      convert Ideal.mul_mem_left _ (MvPolynomial.C (-s) * MvPolynomial.X 1) hmem' using 1
      rw [toMv_rem, map_mul, map_neg]; ring
    exact mem_of_C_mul_mem (mul_ne_zero hs0 hd.ne') (mem_of_sub_mem hsub
      (hrα.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; linarith)
      (hneg.mono fun z hz => by rw [map_mul, MvPolynomial.eval_C, eval_toMv]; nlinarith)).2

theorem claim (hcl : ∀ b ∈ B, derivative b ∈ B ∧ rem b ∈ B) (d : ℕ) :
    ∀ a : ℝ[X][Y], a.natDegree ≤ d → a ∈ B → ∀ i : Fin st.N,
      (∀ x ∈ I, a.evalEval x (st.ξ i x) = 0) → ∀ α β : Ultrafilter (Point 2),
      stripSet I ∈ α → stripSet I ∈ β → (∀ᶠ z : Point 2 in α, z 1 ≤ st.ξ i (z 0)) →
      (∀ᶠ z : Point 2 in β, st.ξ i (z 0) ≤ z 1) → toMv a ∈ separatingIdeal α β := by
  induction d with
  | zero =>
    intro a hd _ i hroot α β hα _ _ _
    have h0 := Nat.le_zero.mp hd
    refine mem_separatingIdeal_of_zero ?_
    filter_upwards [hα] with z hzI
    have h := hroot _ hzI
    rw [eq_C_of_natDegree_eq_zero h0, evalEval_C] at h
    rwa [eval_toMv, eq_C_of_natDegree_eq_zero h0, evalEval_C]
  | succ d ih =>
    intro a hd ha i hroot α β hα hβ hαle hβle
    by_cases h0 : a.natDegree ≤ d
    · exact ih a h0 ha i hroot α β hα hβ hαle hβle
    have h0' : a.natDegree ≠ 0 := by omega
    have ha' := (hcl a ha).1; have hr := (hcl a ha).2
    have IHa' := fun j hj => ih (derivative a) (by have := natDegree_derivative_lt h0'; omega) ha' j hj α β hα hβ
    have IHr := fun j hj => ih (rem a) (by have := natDegree_rem_lt h0'; omega) hr j hj α β hα hβ
    rcases α.em (fun z => z 1 = st.ξ i (z 0)) with hαon | hαoff
    · exact mem_separatingIdeal_of_zero (by filter_upwards [hαon, hα] with z hz hzI; rw [eval_toMv, hz]; exact hroot _ hzI)
    rcases β.em (fun z => z 1 = st.ξ i (z 0)) with hβon | hβoff
    · rw [separatingIdeal_comm]
      exact mem_separatingIdeal_of_zero (by filter_upwards [hβon, hβ] with z hz hzI; rw [eval_toMv, hz]; exact hroot _ hzI)
    have hαlt : ∀ᶠ z : Point 2 in α, z 1 < st.ξ i (z 0) := by
      filter_upwards [hαle, hαoff] with z h1 h2; exact lt_of_le_of_ne h1 h2
    have hβlt : ∀ᶠ z : Point 2 in β, st.ξ i (z 0) < z 1 := by
      filter_upwards [hβle, hβoff] with z h1 h2; exact lt_of_le_of_ne h1 (Ne.symm h2)
    rcases st.inv _ ha' i with hM | hpos | hneg
    · exact mem_of_deriv_rem h0' (IHa' i hM hαle hβle)
        (IHr i (fun x hx => by rw [evalEval_rem, hroot x hx, hM x hx]; ring) hαle hβle)
    · exact st.claim_simple hα hβ ha' hr h0' IHa' IHr hroot hαlt hβlt (s := 1) fun x hx => by simpa using hpos x hx
    · exact st.claim_simple hα hβ ha' hr h0' IHa' IHr hroot hαlt hβlt (s := -1) fun x hx => by simpa using hneg x hx

end StripData

theorem exists_stripData {I : Set ℝ} (hI : IsPreconnected I) {B : Finset ℝ[X][Y]}
    {P : ℝ[X][Y]} {Q : ℝ[X]} (hQ : ∀ x ∈ I, Q.eval x ≠ 0)
    (hreg : ∀ x, Q.eval x ≠ 0 → P.leadingCoeff.eval x ≠ 0 ∧
      ∀ y, P.evalEval x y = 0 → (derivative P).evalEval x y ≠ 0)
    (hfac : ∀ a ∈ B, a ≠ 0 → ∃ g : ℝ[X][Y], ∀ x y, Q.eval x ≠ 0 →
      (a.evalEval x y = 0 → P.evalEval x y = 0) ∧
      (P.evalEval x y = 0 → (a.evalEval x y = 0 ↔ g.evalEval x y ≠ 0))) :
    Nonempty (StripData I B) := by
  obtain ⟨N, ξ, hcont, hmono, hzero⟩ := exists_root_curves hI P fun x hx => hreg x (hQ x hx)
  have hcurve (a : ℝ[X][Y]) (i : Fin N) : ContinuousOn (fun x => a.evalEval x (ξ i x)) I :=
    (continuous_evalEval a).comp_continuousOn (continuousOn_id.prodMk (hcont i))
  refine ⟨⟨N, ξ, hmono, hcont, fun a ha ha0 x hx y hy => ?_, fun a ha i => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hfac a ha ha0
    exact (hzero x hx y).mp ((hg x y (hQ x hx)).1 hy)
  · by_cases ha0 : a = 0
    · exact Or.inl fun x _ => by rw [ha0, evalEval_zero]
    obtain ⟨g, hg⟩ := hfac a ha ha0
    have hiff : ∀ x ∈ I, (a.evalEval x (ξ i x) = 0 ↔ g.evalEval x (ξ i x) ≠ 0) := fun x hx =>
      (hg x _ (hQ x hx)).2 ((hzero x hx _).mpr ⟨i, rfl⟩)
    have hdich : (∀ x ∈ I, a.evalEval x (ξ i x) = 0) ∨ ∀ x ∈ I, a.evalEval x (ξ i x) ≠ 0 := by
      by_contra hcon; simp only [not_or, not_forall, Classical.not_not] at hcon
      obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := hcon
      have hg₁ : g.evalEval x₁ (ξ i x₁) = 0 := by_contra fun h => h₁ ((hiff x₁ hx₁).mpr h)
      obtain ⟨x, hx, hx0⟩ := hI.intermediate_value₂ hx₂ hx₁ (((hcurve a i).pow 2).sub ((hcurve g i).pow 2))
        (continuousOn_const (c := 0))
        (by dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [h₂]; nlinarith [sq_nonneg (g.evalEval x₂ (ξ i x₂))])
        (by dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [hg₁]; nlinarith [sq_nonneg (a.evalEval x₁ (ξ i x₁))])
      dsimp only [Pi.sub_apply, Pi.pow_apply] at hx0
      by_cases hax : a.evalEval x (ξ i x) = 0
      · exact (hiff x hx).mp hax (by rw [hax] at hx0; nlinarith [sq_nonneg (g.evalEval x (ξ i x))])
      · have hgx : g.evalEval x (ξ i x) = 0 := by_contra fun h => hax ((hiff x hx).mpr h)
        exact hax (by rw [hgx] at hx0; nlinarith [sq_nonneg (a.evalEval x (ξ i x))])
    rcases hdich with h | h
    · exact Or.inl h
    · refine Or.inr (by_contra fun hcon => ?_)
      simp only [not_or, not_forall, not_lt] at hcon
      obtain ⟨⟨x₁, hx₁, h₁⟩, ⟨x₂, hx₂, h₂⟩⟩ := hcon
      obtain ⟨x, hx, hx0⟩ := hI.intermediate_value₂ hx₁ hx₂ (hcurve a i) continuousOn_const h₁ h₂
      exact h x hx hx0

theorem isPreconnected_region {I : Set ℝ} (hI : IsPreconnected I) {κ : Type} (Lo Hi : Finset κ)
    (ξ : κ → ℝ → ℝ) (hcont : ∀ k, ContinuousOn (ξ k) I)
    (hlt : ∀ l ∈ Lo, ∀ h ∈ Hi, ∀ x ∈ I, ξ l x < ξ h x) :
    IsPreconnected {z : Point 2 | z 0 ∈ I ∧ (∀ l ∈ Lo, ξ l (z 0) < z 1) ∧ ∀ h ∈ Hi, z 1 < ξ h (z 0)} := by
  obtain ⟨m, hm, hmem⟩ : ∃ m : ℝ → ℝ, ContinuousOn m I ∧
      ∀ x ∈ I, (∀ l ∈ Lo, ξ l x < m x) ∧ ∀ h ∈ Hi, m x < ξ h x := by
    rcases Lo.eq_empty_or_nonempty with rfl | hLo
    · rcases Hi.eq_empty_or_nonempty with rfl | hHi
      · exact ⟨fun _ => 0, continuousOn_const, by simp⟩
      · exact ⟨fun x => Hi.inf' hHi (fun h => ξ h x) - 1,
          (ContinuousOn.finset_inf'_apply hHi fun h _ => hcont h).sub continuousOn_const,
          fun x _ => ⟨by simp, fun h hh => by linarith [Finset.inf'_le (fun h => ξ h x) hh]⟩⟩
    · rcases Hi.eq_empty_or_nonempty with rfl | hHi
      · exact ⟨fun x => Lo.sup' hLo (fun l => ξ l x) + 1,
          (ContinuousOn.finset_sup'_apply hLo fun l _ => hcont l).add continuousOn_const,
          fun x _ => ⟨fun l hl => by linarith [Finset.le_sup' (fun l => ξ l x) hl], by simp⟩⟩
      · refine ⟨fun x => (Lo.sup' hLo (fun l => ξ l x) + Hi.inf' hHi (fun h => ξ h x)) / 2,
          ((ContinuousOn.finset_sup'_apply hLo fun l _ => hcont l).add
            (ContinuousOn.finset_inf'_apply hHi fun h _ => hcont h)).div_const 2, fun x hx => ?_⟩
        have h1 : Lo.sup' hLo (fun l => ξ l x) < Hi.inf' hHi (fun h => ξ h x) :=
          (Finset.sup'_lt_iff hLo).mpr fun l hl => (Finset.lt_inf'_iff hHi).mpr fun h hh => hlt l hl h hh x hx
        exact ⟨fun l hl => by linarith [Finset.le_sup' (fun l => ξ l x) hl],
          fun h hh => by linarith [Finset.inf'_le (fun h => ξ h x) hh]⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨xb, hxb⟩
  · convert isPreconnected_empty; ext z; simp
  let γ : ℝ → Point 2 := fun x => ![x, m x]
  have hgraph : IsPreconnected (γ '' I) := hI.image γ (continuousOn_pi.mpr fun k => by fin_cases k; exacts [continuousOn_id, hm])
  let fib (x : ℝ) : Set (Point 2) := {z | z 0 = x ∧ (∀ l ∈ Lo, ξ l x < z 1) ∧ ∀ h ∈ Hi, z 1 < ξ h x}
  have hfib (x : ℝ) : IsPreconnected (fib x) := by
    have himg : fib x = (fun y : ℝ => (![x, y] : Point 2)) '' {y | (∀ l ∈ Lo, ξ l x < y) ∧ ∀ h ∈ Hi, y < ξ h x} := by
      ext z; constructor
      · rintro ⟨h0, h1⟩; exact ⟨z 1, h1, by ext k; fin_cases k; exacts [h0.symm, rfl]⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨rfl, hy⟩
    rw [himg]
    have hord : Set.OrdConnected {y | (∀ l ∈ Lo, ξ l x < y) ∧ ∀ h ∈ Hi, y < ξ h x} :=
      ⟨fun y₁ h₁ y₂ h₂ y hy => ⟨fun l hl => (h₁.1 l hl).trans_le hy.1, fun h hh => hy.2.trans_lt (h₂.2 h hh)⟩⟩
    exact hord.isPreconnected.image _
      (continuous_pi fun k => by fin_cases k; exacts [continuous_const, continuous_id]).continuousOn
  have hR : {z : Point 2 | z 0 ∈ I ∧ (∀ l ∈ Lo, ξ l (z 0) < z 1) ∧ ∀ h ∈ Hi, z 1 < ξ h (z 0)} =
      ⋃ x : I, (γ '' I ∪ fib x.val) := by
    ext z; constructor
    · rintro ⟨hz0, hz⟩; exact mem_iUnion.mpr ⟨⟨z 0, hz0⟩, Or.inr ⟨rfl, hz⟩⟩
    · intro hz; obtain ⟨x, ⟨x', hx', rfl⟩ | ⟨h0, h1⟩⟩ := mem_iUnion.mp hz
      · exact ⟨hx', hmem x' hx'⟩
      · change z 0 ∈ I ∧ _ ∧ _; rw [h0]; exact ⟨x.2, h1⟩
  rw [hR]
  exact isPreconnected_iUnion ⟨γ xb, mem_iInter.mpr fun _ => Or.inl (mem_image_of_mem γ hxb)⟩
    fun x => IsPreconnected.union (γ x.1) (mem_image_of_mem γ x.2) ⟨rfl, hmem x.1 x.2⟩ hgraph (hfib x.1)

theorem StripData.difference_mem {I : Set ℝ} {B : Finset ℝ[X][Y]} (st : StripData I B)
    (hI : IsPreconnected I) (hcl : ∀ b ∈ B, derivative b ∈ B ∧ rem b ∈ B)
    {ι : Type} [Finite ι] {P : ι → Set (Point 2)} {g : ι → Poly 2} {f : Point 2 → ℝ}
    (closed : ∀ i, IsClosed (P i)) (cover : ∀ x, ∃ i, x ∈ P i)
    (piece : ∀ i x, x ∈ P i → f x = MvPolynomial.eval x (g i))
    (hB : ∀ k l, toMv.symm (g k - g l) ∈ B)
    {α β : Ultrafilter (Point 2)} (hα : stripSet I ∈ α) (hβ : stripSet I ∈ β)
    {i j : ι} (hi : P i ∈ α) (hj : P j ∈ β) : g i - g j ∈ separatingIdeal α β := by
  classical
  let bad (c : Fin st.N) : Prop := ∃ k l, g k - g l ∉ separatingIdeal α β ∧
    ∀ x ∈ I, (toMv.symm (g k - g l)).evalEval x (st.ξ c x) = 0
  have hclass : ∀ c, bad c →
      ((∀ᶠ z : Point 2 in α, z 1 < st.ξ c (z 0)) ∧ ∀ᶠ z : Point 2 in β, z 1 < st.ξ c (z 0)) ∨
      ((∀ᶠ z : Point 2 in α, st.ξ c (z 0) < z 1) ∧ ∀ᶠ z : Point 2 in β, st.ξ c (z 0) < z 1) := by
    rintro c ⟨k, l, hkl, hroot⟩
    have h1 : ¬((∀ᶠ z : Point 2 in α, z 1 ≤ st.ξ c (z 0)) ∧ ∀ᶠ z : Point 2 in β, st.ξ c (z 0) ≤ z 1) := by
      rintro ⟨ha, hb⟩; exact hkl (by simpa using st.claim hcl _ _ le_rfl (hB k l) c hroot α β hα hβ ha hb)
    have h2 : ¬((∀ᶠ z : Point 2 in β, z 1 ≤ st.ξ c (z 0)) ∧ ∀ᶠ z : Point 2 in α, st.ξ c (z 0) ≤ z 1) := by
      rintro ⟨hb, ha⟩; exact hkl (by rw [separatingIdeal_comm]; simpa using st.claim hcl _ _ le_rfl (hB k l) c hroot β α hβ hα hb ha)
    rcases α.em (fun z : Point 2 => z 1 ≤ st.ξ c (z 0)) with ha | ha
    · have hb : ∀ᶠ z : Point 2 in β, z 1 < st.ξ c (z 0) :=
        by_contra fun hn => h1 ⟨ha, (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt⟩
      exact Or.inl ⟨by_contra fun hn => h2 ⟨hb.mono fun _ h => h.le,
        (Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt⟩, hb⟩
    · have ha' : ∀ᶠ z : Point 2 in α, st.ξ c (z 0) < z 1 := ha.mono fun _ => lt_of_not_ge
      exact Or.inr ⟨ha', by_contra fun hn => h2 ⟨(Ultrafilter.eventually_not.mpr hn).mono fun _ => le_of_not_gt,
        ha'.mono fun _ h => h.le⟩⟩
  let Lo := Finset.univ.filter fun c => bad c ∧ ∀ᶠ z : Point 2 in α, st.ξ c (z 0) < z 1
  let Hi := Finset.univ.filter fun c => bad c ∧ ∀ᶠ z : Point 2 in α, z 1 < st.ξ c (z 0)
  have hLo : ∀ l ∈ Lo, (∀ᶠ z : Point 2 in α, st.ξ l (z 0) < z 1) ∧ ∀ᶠ z : Point 2 in β, st.ξ l (z 0) < z 1 := fun l hl => by
    obtain ⟨hbad, hl'⟩ := (Finset.mem_filter.mp hl).2
    rcases hclass l hbad with h | h
    · obtain ⟨z, h1, h2⟩ := (h.1.and hl').exists; exact absurd h1 (lt_asymm h2)
    · exact ⟨hl', h.2⟩
  have hHi : ∀ h ∈ Hi, (∀ᶠ z : Point 2 in α, z 1 < st.ξ h (z 0)) ∧ ∀ᶠ z : Point 2 in β, z 1 < st.ξ h (z 0) := fun h hh => by
    obtain ⟨hbad, hh'⟩ := (Finset.mem_filter.mp hh).2
    rcases hclass h hbad with h' | h'
    · exact ⟨hh', h'.2⟩
    · obtain ⟨z, h1, h2⟩ := (h'.1.and hh').exists; exact absurd h1 (lt_asymm h2)
  have hmemC (γ : Ultrafilter (Point 2)) (hγ : stripSet I ∈ γ)
      (hL : ∀ l ∈ Lo, ∀ᶠ z : Point 2 in γ, st.ξ l (z 0) < z 1)
      (hH : ∀ h ∈ Hi, ∀ᶠ z : Point 2 in γ, z 1 < st.ξ h (z 0)) :
      {z : Point 2 | z 0 ∈ I ∧ (∀ l ∈ Lo, st.ξ l (z 0) < z 1) ∧ ∀ h ∈ Hi, z 1 < st.ξ h (z 0)} ∈ γ := by
    filter_upwards [hγ, Lo.eventually_all.mpr hL, Hi.eventually_all.mpr hH] with z hz h1 h2 using ⟨hz, h1, h2⟩
  have hlt : ∀ l ∈ Lo, ∀ h ∈ Hi, ∀ x ∈ I, st.ξ l x < st.ξ h x := fun l hl h hh => by
    obtain ⟨z, ⟨hz1, hz2⟩, hzI⟩ := (((hLo l hl).1.and (hHi h hh).1).and hα).exists
    exact st.lt_of_lt hzI (hz1.trans hz2)
  refine difference_mem_of_region closed cover piece (isPreconnected_region hI Lo Hi st.ξ st.cont hlt)
    (hmemC α hα (fun l hl => (hLo l hl).1) (fun h hh => (hHi h hh).1))
    (hmemC β hβ (fun l hl => (hLo l hl).2) (fun h hh => (hHi h hh).2)) ?_ hi hj
  intro z hz k l hkl hzero
  have hne : toMv.symm (g k - g l) ≠ 0 := fun h0 => hkl (by
    have h : g k - g l = 0 := by simpa using congrArg toMv h0
    rw [h]; exact zero_mem _)
  have hz0 : (toMv.symm (g k - g l)).evalEval (z 0) (z 1) = 0 := by rw [← eval_toMv]; simpa using hzero
  obtain ⟨c, hc⟩ := st.zeros _ (hB k l) hne _ hz.1 _ hz0
  have hbad : bad c := ⟨k, l, hkl, st.root_curve (hB k l) hz.1 (hc ▸ hz0)⟩
  rcases hclass c hbad with h | h
  · exact lt_irrefl _ (hc ▸ hz.2.2 c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, h.1⟩))
  · exact lt_irrefl _ (hc ▸ hz.2.1 c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, h.1⟩))

theorem hasStripRepresentations (f : Point 2 → ℝ)
    (hf : PierceBirkhoff.IsPiecewiseMvPolynomial f) : HasStripRepresentations f 0 := by
  classical
  obtain ⟨ι, P, g, _, closed, _, hcover, piece⟩ := hf
  have cover (x : Point 2) : ∃ i, x ∈ P i := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  let _ := Fintype.ofFinite ι
  obtain ⟨B, hseed, hcl⟩ := exists_closed_finset <|
    (Finset.univ : Finset (ι × ι)).image fun kl => toMv.symm (g kl.1 - g kl.2)
  have hB (k l) : toMv.symm (g k - g l) ∈ B := hseed (Finset.mem_image.mpr ⟨(k, l), Finset.mem_univ _, rfl⟩)
  obtain ⟨Pr, Q, hQ0, hreg, hfac⟩ := exists_regular_product B
  refine ⟨Q.roots.toFinset, fun right => ?_⟩
  let I : Set ℝ := {t | ∀ c ∈ Q.roots.toFinset, (c ∈ right → c < t) ∧ (c ∉ right → t < c)}
  have hI : IsPreconnected I := Set.OrdConnected.isPreconnected ⟨fun t₁ h₁ t₂ h₂ t ht c hc =>
    ⟨fun hr => ((h₁ c hc).1 hr).trans_le ht.1, fun hr => ht.2.trans_lt ((h₂ c hc).2 hr)⟩⟩
  have hQI : ∀ x ∈ I, Q.eval x ≠ 0 := fun x hx h0 => by
    have hmem := Multiset.mem_toFinset.mpr ((mem_roots hQ0).mpr h0)
    by_cases hr : x ∈ right
    · exact lt_irrefl _ ((hx x hmem).1 hr)
    · exact lt_irrefl _ ((hx x hmem).2 hr)
  obtain ⟨st⟩ := exists_stripData hI hQI hreg hfac
  refine representation_on_of_local (S := stripSet I) fun α β hα hβ => ?_
  obtain ⟨i, hi⟩ := (Ultrafilter.eventually_exists_iff (f := α)).mp (Eventually.of_forall cover)
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := β)).mp (Eventually.of_forall cover)
  obtain ⟨p, hpα, hpβ⟩ := separator_of_difference_mem (st.difference_mem hI hcl closed cover piece hB hα hβ hi hj)
  exact ⟨p, by filter_upwards [hi, hpα] with x hx hle; rwa [piece i x hx],
    by filter_upwards [hj, hpβ] with x hx hle; rwa [piece j x hx]⟩

end OMA.PB

/-- The Pierce–Birkhoff conjecture in dimension two (Mahé's theorem). -/
theorem OMA.solution : type_of% @PierceBirkhoff.pierce_birkhoff_conjecture_dim_two :=
  OMA.PB.solution_of_plane_strips OMA.PB.hasStripRepresentations
