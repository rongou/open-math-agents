import OMAStatements.S_mo_395384

open OMA.S_mo_395384

namespace A6b

lemma nsq_nonneg {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg fun i _ => by positivity

lemma nsq_eq_zero {ι : Type} [Fintype ι] (u : ι → ℂ) : nsq u = 0 ↔ u = 0 := by
  unfold nsq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)]
  simp [funext_iff]

lemma nsq_smul {ι : Type} [Fintype ι] (c : ℂ) (u : ι → ℂ) : nsq (c • u) = ‖c‖ ^ 2 * nsq u := by
  simp [nsq, Finset.mul_sum, mul_pow]

lemma nsq_pos {ι : Type} [Fintype ι] (u : ι → ℂ) (h : u ≠ 0) : 0 < nsq u :=
  lt_of_le_of_ne (nsq_nonneg u) (fun h0 => h ((nsq_eq_zero u).1 h0.symm))

lemma one_ne {ι : Type} [Nonempty ι] : (fun _ : ι => (1 : ℂ)) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  simpa using congrFun h i

open scoped Classical in
noncomputable def kap {ι : Type} [Nonempty ι] (u : ι → ℂ) : Projectivization ℂ (ι → ℂ) :=
  if h : u ≠ 0 then Projectivization.mk ℂ u h else Projectivization.mk ℂ _ (one_ne (ι := ι))

lemma kap_mk {ι : Type} [Nonempty ι] (u : ι → ℂ) (hu : u ≠ 0) :
    kap u = Projectivization.mk ℂ u hu := by
  simp [kap, hu]

lemma kap_contOn {ι : Type} [Nonempty ι] :
    ContinuousOn (kap : (ι → ℂ) → Projectivization ℂ (ι → ℂ)) {u | u ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {u : ι → ℂ | u ≠ 0} (kap : (ι → ℂ) → Projectivization ℂ (ι → ℂ)) =
      Projectivization.mk' ℂ := by
    funext u
    exact kap_mk u.1 u.2
  rw [this]
  exact continuous_coinduced_rng

lemma kap_contAt {ι : Type} [Nonempty ι] (u : ι → ℂ) (hu : u ≠ 0) :
    ContinuousAt (kap : (ι → ℂ) → Projectivization ℂ (ι → ℂ)) u :=
  kap_contOn.continuousAt (isOpen_ne.mem_nhds hu)

lemma isCompact_cp (ι : Type) [Fintype ι] [Nonempty ι] :
    IsCompact (Set.univ : Set (Projectivization ℂ (ι → ℂ))) := by
  have hs : IsCompact (Metric.sphere (0 : ι → ℂ) 1) := isCompact_sphere 0 1
  have hc : ContinuousOn (kap : (ι → ℂ) → Projectivization ℂ (ι → ℂ))
      (Metric.sphere (0 : ι → ℂ) 1) := by
    refine kap_contOn.mono ?_
    intro u hu h0
    rw [mem_sphere_zero_iff_norm] at hu
    simp [h0] at hu
  have := hs.image_of_continuousOn hc
  convert this
  ext p
  simp only [Set.mem_univ, Set.mem_image, true_iff]
  have hv := p.rep_nonzero
  have hn : 0 < ‖p.rep‖ := norm_pos_iff.2 hv
  refine ⟨((‖p.rep‖⁻¹ : ℝ)) • p.rep, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    field_simp
  · have hw : ((‖p.rep‖⁻¹ : ℝ)) • p.rep ≠ 0 := by
      intro h0
      have := congrArg norm h0
      rw [norm_smul, norm_inv, norm_norm] at this
      simp at this
      exact hv this
    rw [kap_mk _ hw]
    conv_rhs => rw [← p.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨((‖p.rep‖⁻¹ : ℝ) : ℂ), by rw [Complex.coe_smul]⟩


lemma tt_val {A B : Type} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ) :
    (tt u w).1 = nsq u / (nsq u + nsq w) := rfl

lemma pair_pos {A B : Type} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ)
    (h : u ≠ 0 ∨ w ≠ 0) : 0 < nsq u + nsq w := by
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (nsq_pos u h) (nsq_nonneg w)
  · exact add_pos_of_nonneg_of_pos (nsq_nonneg u) (nsq_pos w h)

lemma tt_zero_iff {A B : Type} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ)
    (h : u ≠ 0 ∨ w ≠ 0) : tt u w = 0 ↔ u = 0 := by
  have hp := pair_pos u w h
  have key : tt u w = 0 ↔ nsq u / (nsq u + nsq w) = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [key, div_eq_zero_iff, nsq_eq_zero]
  simp [hp.ne']

lemma tt_one_iff {A B : Type} [Fintype A] [Fintype B] (u : A → ℂ) (w : B → ℂ)
    (h : u ≠ 0 ∨ w ≠ 0) : tt u w = 1 ↔ w = 0 := by
  have hp := pair_pos u w h
  have key : tt u w = 1 ↔ nsq u / (nsq u + nsq w) = 1 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [key, div_eq_one_iff_eq hp.ne', ← nsq_eq_zero]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

noncomputable def Psi (n m : ℕ) (u : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ) : Y n m :=
  (kap u, kap w, tt u w)

lemma psi_rel (n m : ℕ) (u : Fin (n + 1) → ℂ) (w : Fin (m + 1) → ℂ) (α β : ℂ) (hα : α ≠ 0)
    (hβ : β ≠ 0) (hab : ‖α‖ = ‖β‖) (h : u ≠ 0 ∨ w ≠ 0) :
    (collapse n m).r (Psi n m (α • u) (β • w)) (Psi n m u w) := by
  have hAp : 0 < ‖α‖ ^ 2 := by
    have := norm_pos_iff.2 hα
    positivity
  have ht : tt (α • u) (β • w) = tt u w := by
    apply Subtype.ext
    simp only [tt_val, nsq_smul, ← hab]
    rw [← mul_add, mul_div_mul_left _ _ hAp.ne']
  refine ⟨ht, ?_, ?_⟩
  · by_cases hu : u = 0
    · left
      show tt (α • u) (β • w) = 0
      rw [ht]
      exact (tt_zero_iff u w h).2 hu
    · right
      show kap (α • u) = kap u
      have : α • u ≠ 0 := smul_ne_zero hα hu
      rw [kap_mk _ this, kap_mk _ hu, Projectivization.mk_eq_mk_iff']
      exact ⟨α, rfl⟩
  · by_cases hw : w = 0
    · left
      show tt (α • u) (β • w) = 1
      rw [ht]
      exact (tt_one_iff u w h).2 hw
    · right
      show kap (β • w) = kap w
      have : β • w ≠ 0 := smul_ne_zero hβ hw
      rw [kap_mk _ this, kap_mk _ hw, Projectivization.mk_eq_mk_iff']
      exact ⟨β, rfl⟩

lemma nz_split {n m : ℕ} (v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) (hv : v ≠ 0) :
    (fun a => v (Sum.inl a)) ≠ 0 ∨ (fun b => v (Sum.inr b)) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hv
  funext i
  rcases i with a | b
  · exact congrFun hc.1 a
  · exact congrFun hc.2 b

noncomputable def phi (n m : ℕ) :
    Projectivization ℂ (Fin (n + 1) ⊕ Fin (m + 1) → ℂ) → Quotient (collapse n m) :=
  Projectivization.lift (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
      Quotient.mk (collapse n m)
        (Psi n m (fun a => v.1 (Sum.inl a)) (fun b => v.1 (Sum.inr b)))) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
    simp only at hab ⊢
    subst hab
    have ht : t ≠ 0 := by
      rintro rfl
      simp at ha
    apply Quotient.sound
    exact psi_rel n m _ _ t t ht ht rfl (nz_split b hb))

lemma phi_mk (n m : ℕ) (v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) (hv : v ≠ 0) :
    phi n m (Projectivization.mk ℂ v hv) =
      Quotient.mk (collapse n m) (Psi n m (fun a => v (Sum.inl a)) (fun b => v (Sum.inr b))) :=
  rfl

lemma phi_surj (n m : ℕ) : Function.Surjective (phi n m) := by
  intro x
  induction x using Quotient.ind with
  | _ y =>
  obtain ⟨a, b, t⟩ := y
  have ha := a.rep_nonzero
  have hb := b.rep_nonzero
  have hna := nsq_pos _ ha
  have hnb := nsq_pos _ hb
  have ht0 := t.2.1
  have ht1 := t.2.2
  set c1 : ℝ := Real.sqrt (t.1 / nsq a.rep) with hc1
  set c2 : ℝ := Real.sqrt ((1 - t.1) / nsq b.rep) with hc2
  have hc1sq : c1 ^ 2 = t.1 / nsq a.rep := Real.sq_sqrt (div_nonneg ht0 hna.le)
  have hc2sq : c2 ^ 2 = (1 - t.1) / nsq b.rep :=
    Real.sq_sqrt (div_nonneg (by linarith) hnb.le)
  set u : Fin (n + 1) → ℂ := (c1 : ℂ) • a.rep with hu
  set w : Fin (m + 1) → ℂ := (c2 : ℂ) • b.rep with hw
  have hnu : nsq u = t.1 := by
    rw [hu, nsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc1sq]
    field_simp
  have hnw : nsq w = 1 - t.1 := by
    rw [hw, nsq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hc2sq]
    field_simp
  have hpair : u ≠ 0 ∨ w ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : nsq u = 0 := (nsq_eq_zero u).2 hc.1
    have h2 : nsq w = 0 := (nsq_eq_zero w).2 hc.2
    linarith
  have htt : tt u w = t := by
    apply Subtype.ext
    rw [tt_val, hnu, hnw]
    simp
  have hv : Sum.elim u w ≠ 0 := by
    intro h0
    rcases hpair with h | h
    · exact h (funext fun i => congrFun h0 (Sum.inl i))
    · exact h (funext fun i => congrFun h0 (Sum.inr i))
  refine ⟨Projectivization.mk ℂ (Sum.elim u w) hv, ?_⟩
  rw [phi_mk]
  apply Quotient.sound
  refine ⟨htt, ?_, ?_⟩
  · by_cases h0 : t = 0
    · left
      show tt u w = 0
      rw [htt]; exact h0
    · right
      show kap u = a
      have hc1ne : (c1 : ℂ) ≠ 0 := by
        have : t.1 ≠ 0 := fun h => h0 (Subtype.ext h)
        have hpos : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm this)
        have : 0 < c1 := Real.sqrt_pos.2 (div_pos hpos hna)
        exact_mod_cast this.ne'
      have hune : u ≠ 0 := smul_ne_zero hc1ne ha
      rw [kap_mk _ hune]
      conv_rhs => rw [← a.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c1, rfl⟩
  · by_cases h1 : t = 1
    · left
      show tt u w = 1
      rw [htt]; exact h1
    · right
      show kap w = b
      have hc2ne : (c2 : ℂ) ≠ 0 := by
        have : 1 - t.1 ≠ 0 := fun h => h1 (Subtype.ext (show t.1 = 1 by linarith))
        have hpos : 0 < 1 - t.1 := lt_of_le_of_ne (by linarith) (Ne.symm this)
        have : 0 < c2 := Real.sqrt_pos.2 (div_pos hpos hnb)
        exact_mod_cast this.ne'
      have hwne : w ≠ 0 := smul_ne_zero hc2ne hb
      rw [kap_mk _ hwne]
      conv_rhs => rw [← b.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c2, rfl⟩

def uS {n m : ℕ} (v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) : Fin (n + 1) → ℂ := fun a => v (Sum.inl a)
def wS {n m : ℕ} (v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ) : Fin (m + 1) → ℂ := fun b => v (Sum.inr b)

lemma phi_cont (n m : ℕ) : Continuous (phi n m) := by
  apply continuous_coinduced_dom.2
  rw [continuous_def]
  intro O hO
  set V : Set (Y n m) := Quotient.mk (collapse n m) ⁻¹' O with hVdef
  have hV : IsOpen V := hO.preimage continuous_quotient_mk'
  have sat : ∀ x y : Y n m, (collapse n m).r x y → x ∈ V → y ∈ V := by
    intro x y hxy hx
    have : Quotient.mk (collapse n m) x = Quotient.mk (collapse n m) y := Quotient.sound hxy
    show Quotient.mk (collapse n m) y ∈ O
    rw [← this]
    exact hx
  have cu : Continuous (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => uS (n := n) (m := m) v.1) :=
    continuous_pi fun a => (continuous_apply (Sum.inl a)).comp continuous_subtype_val
  have cw : Continuous (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => wS (n := n) (m := m) v.1) :=
    continuous_pi fun a => (continuous_apply (Sum.inr a)).comp continuous_subtype_val
  have ht : Continuous (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
      tt (uS (n := n) (m := m) v.1) (wS (n := n) (m := m) v.1)) := by
    refine continuous_induced_rng.2 ?_
    have hn1 : Continuous (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
        nsq (uS (n := n) (m := m) v.1)) :=
      continuous_finsetSum _ fun i _ => (((continuous_apply i).comp cu)).norm.pow 2
    have hn2 : Continuous (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
        nsq (wS (n := n) (m := m) v.1)) :=
      continuous_finsetSum _ fun i _ => (((continuous_apply i).comp cw)).norm.pow 2
    exact hn1.div (hn1.add hn2) fun v => (pair_pos _ _ (nz_split v.1 v.2)).ne'
  rw [isOpen_iff_mem_nhds]
  intro v0 hv0
  have hmem : Psi n m (uS v0.1) (wS v0.1) ∈ V := hv0
  have hpair0 : uS (n := n) (m := m) v0.1 ≠ 0 ∨ wS (n := n) (m := m) v0.1 ≠ 0 :=
    nz_split v0.1 v0.2
  suffices hs : ∀ᶠ v in nhds v0, Psi n m (uS (n := n) (m := m) v.1) (wS (n := n) (m := m) v.1) ∈ V from
    hs
  by_cases hu0 : uS (n := n) (m := m) v0.1 = 0
  · have hw0 : wS (n := n) (m := m) v0.1 ≠ 0 := hpair0.resolve_left (fun h => h hu0)
    have h_t0 : tt (uS (n := n) (m := m) v0.1) (wS (n := n) (m := m) v0.1) = 0 :=
      (tt_zero_iff _ _ hpair0).2 hu0
    have hsat : ∀ a, (a, (kap (wS (n := n) (m := m) v0.1), (0 : Set.Icc (0 : ℝ) 1))) ∈ V :=
      fun a => sat (Psi n m (uS v0.1) (wS v0.1)) _ ⟨h_t0, Or.inl h_t0, Or.inr rfl⟩ hmem
    obtain ⟨U, N, hU, hN, hUs, hNs, hUN⟩ := generalized_tube_lemma (isCompact_cp (Fin (n + 1)))
      (isCompact_singleton (x := (kap (wS (n := n) (m := m) v0.1), (0 : Set.Icc (0 : ℝ) 1)))) hV (by
        rintro ⟨a, p⟩ ⟨-, hp⟩
        rw [Set.mem_singleton_iff] at hp
        subst hp
        exact hsat a)
    have hcont : ContinuousAt (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
        (kap (wS (n := n) (m := m) v.1),
          tt (uS (n := n) (m := m) v.1) (wS (n := n) (m := m) v.1))) v0 :=
      ((kap_contAt _ hw0).comp (f := fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => wS (n := n) (m := m) v.1) cw.continuousAt).prodMk ht.continuousAt
    have hmemN : (kap (wS (n := n) (m := m) v0.1),
        tt (uS (n := n) (m := m) v0.1) (wS (n := n) (m := m) v0.1)) ∈ N := by
      rw [h_t0]
      exact hNs (Set.mem_singleton _)
    filter_upwards [hcont.preimage_mem_nhds (hN.mem_nhds hmemN)] with v hv
    exact hUN ⟨hUs (Set.mem_univ _), hv⟩
  · by_cases hw0 : wS (n := n) (m := m) v0.1 = 0
    · have h_t1 : tt (uS (n := n) (m := m) v0.1) (wS (n := n) (m := m) v0.1) = 1 :=
        (tt_one_iff _ _ hpair0).2 hw0
      have hσ : Continuous (fun x : Projectivization ℂ (Fin (m + 1) → ℂ) ×
          (Projectivization ℂ (Fin (n + 1) → ℂ) × Set.Icc (0 : ℝ) 1) => (x.2.1, (x.1, x.2.2))) :=
        continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
      have hV2 := hV.preimage hσ
      have hsat : ∀ b, (kap (uS (n := n) (m := m) v0.1), (b, (1 : Set.Icc (0 : ℝ) 1))) ∈ V :=
        fun b => sat (Psi n m (uS v0.1) (wS v0.1)) _ ⟨h_t1, Or.inr rfl, Or.inl h_t1⟩ hmem
      obtain ⟨U, N, hU, hN, hUs, hNs, hUN⟩ := generalized_tube_lemma (isCompact_cp (Fin (m + 1)))
        (isCompact_singleton (x := (kap (uS (n := n) (m := m) v0.1), (1 : Set.Icc (0 : ℝ) 1))))
        hV2 (by
          rintro ⟨b, p⟩ ⟨-, hp⟩
          rw [Set.mem_singleton_iff] at hp
          subst hp
          exact hsat b)
      have hcont : ContinuousAt (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
          (kap (uS (n := n) (m := m) v.1),
            tt (uS (n := n) (m := m) v.1) (wS (n := n) (m := m) v.1))) v0 :=
        ((kap_contAt _ hu0).comp (f := fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => uS (n := n) (m := m) v.1) cu.continuousAt).prodMk ht.continuousAt
      have hmemN : (kap (uS (n := n) (m := m) v0.1),
          tt (uS (n := n) (m := m) v0.1) (wS (n := n) (m := m) v0.1)) ∈ N := by
        rw [h_t1]
        exact hNs (Set.mem_singleton _)
      filter_upwards [hcont.preimage_mem_nhds (hN.mem_nhds hmemN)] with v hv
      exact hUN (Set.mk_mem_prod (hUs (Set.mem_univ (kap (wS (n := n) (m := m) v.1)))) hv)
    · have hcont : ContinuousAt (fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} =>
          Psi n m (uS (n := n) (m := m) v.1) (wS (n := n) (m := m) v.1)) v0 :=
        ((kap_contAt _ hu0).comp (f := fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => uS (n := n) (m := m) v.1) cu.continuousAt).prodMk
          (((kap_contAt _ hw0).comp (f := fun v : {v : Fin (n + 1) ⊕ Fin (m + 1) → ℂ // v ≠ 0} => wS (n := n) (m := m) v.1) cw.continuousAt).prodMk ht.continuousAt)
      exact hcont.preimage_mem_nhds (hV.mem_nhds hmem)

lemma fibre_iff (n m : ℕ) (u u' : Fin (n + 1) → ℂ) (w w' : Fin (m + 1) → ℂ)
    (h : u ≠ 0 ∨ w ≠ 0) (h' : u' ≠ 0 ∨ w' ≠ 0) :
    (collapse n m).r (Psi n m u w) (Psi n m u' w') ↔
      ∃ θ c : ℂ, ‖θ‖ = 1 ∧ c ≠ 0 ∧ u' = (c * θ) • u ∧ w' = c • w := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : tt u w = tt u' w' := h1
    by_cases hu : u = 0
    · have ht0 : tt u w = 0 := (tt_zero_iff u w h).2 hu
      have hu' : u' = 0 := (tt_zero_iff u' w' h').1 (h1'.symm.trans ht0)
      have hw : w ≠ 0 := h.resolve_left (fun h => h hu)
      have hw' : w' ≠ 0 := h'.resolve_left (fun h => h hu')
      have h3' : kap w = kap w' := by
        rcases h3 with h3 | h3
        · exact absurd ((tt_one_iff u w h).1 h3) hw
        · exact h3
      have h3s := h3'.symm
      rw [kap_mk w' hw', kap_mk w hw, Projectivization.mk_eq_mk_iff'] at h3s
      obtain ⟨a, ha⟩ := h3s
      refine ⟨1, a, by simp, ?_, ?_, ha.symm⟩
      · rintro rfl
        apply hw'
        rw [← ha]
        simp
      · rw [hu, hu']
        simp
    · by_cases hw : w = 0
      · have ht1 : tt u w = 1 := (tt_one_iff u w h).2 hw
        have hw' : w' = 0 := (tt_one_iff u' w' h').1 (h1'.symm.trans ht1)
        have hu1 : u ≠ 0 := hu
        have hu' : u' ≠ 0 := h'.resolve_right (fun h => h hw')
        have h2' : kap u = kap u' := by
          rcases h2 with h2 | h2
          · exact absurd ((tt_zero_iff u w h).1 h2) hu
          · exact h2
        have h2s := h2'.symm
        rw [kap_mk u' hu', kap_mk u hu1, Projectivization.mk_eq_mk_iff'] at h2s
        obtain ⟨a, ha⟩ := h2s
        refine ⟨1, a, by simp, ?_, ?_, ?_⟩
        · rintro rfl
          apply hu'
          rw [← ha]
          simp
        · rw [← ha]
          simp
        · rw [hw, hw']
          simp
      · have hnt0 : tt u w ≠ 0 := fun h0 => hu ((tt_zero_iff u w h).1 h0)
        have hnt1 : tt u w ≠ 1 := fun h0 => hw ((tt_one_iff u w h).1 h0)
        have hu' : u' ≠ 0 := fun h0 =>
          hnt0 (h1'.trans ((tt_zero_iff u' w' h').2 h0))
        have hw' : w' ≠ 0 := fun h0 =>
          hnt1 (h1'.trans ((tt_one_iff u' w' h').2 h0))
        have h2' : kap u = kap u' := by
          rcases h2 with h2 | h2
          · exact absurd h2 hnt0
          · exact h2
        have h3' : kap w = kap w' := by
          rcases h3 with h3 | h3
          · exact absurd h3 hnt1
          · exact h3
        have h2s := h2'.symm
        have h3s := h3'.symm
        rw [kap_mk u' hu', kap_mk u hu, Projectivization.mk_eq_mk_iff'] at h2s
        rw [kap_mk w' hw', kap_mk w hw, Projectivization.mk_eq_mk_iff'] at h3s
        obtain ⟨α, hα⟩ := h2s
        obtain ⟨β, hβ⟩ := h3s
        have hα0 : α ≠ 0 := by
          rintro rfl
          apply hu'
          rw [← hα]
          simp
        have hβ0 : β ≠ 0 := by
          rintro rfl
          apply hw'
          rw [← hβ]
          simp
        have hna := nsq_pos u hu
        have hnb := nsq_pos w hw
        have hA : 0 < ‖α‖ ^ 2 := by
          have := norm_pos_iff.2 hα0
          positivity
        have hB : 0 < ‖β‖ ^ 2 := by
          have := norm_pos_iff.2 hβ0
          positivity
        have hv : (tt u w).1 = (tt u' w').1 := congrArg Subtype.val h1'
        rw [tt_val, tt_val, ← hα, ← hβ, nsq_smul, nsq_smul] at hv
        rw [div_eq_div_iff (by positivity) (by positivity)] at hv
        have hAB : ‖α‖ ^ 2 = ‖β‖ ^ 2 := by
          have : (‖α‖ ^ 2 - ‖β‖ ^ 2) * (nsq u * nsq w) = 0 := by nlinarith
          rcases mul_eq_zero.1 this with h0 | h0
          · linarith
          · exact absurd h0 (by positivity)
        have hnorm : ‖α‖ = ‖β‖ := by
          have h1 := norm_nonneg α
          have h2 := norm_nonneg β
          nlinarith
        refine ⟨α / β, β, ?_, hβ0, ?_, ?_⟩
        · rw [norm_div, hnorm]
          exact div_self (norm_pos_iff.2 hβ0).ne'
        · rw [← hα]
          congr 1
          field_simp
        · exact hβ.symm
  · rintro ⟨θ, c, hθ, hc, rfl, rfl⟩
    have hcθ : c * θ ≠ 0 := by
      refine mul_ne_zero hc ?_
      rintro rfl
      simp at hθ
    have := psi_rel n m u w (c * θ) c hcθ hc (by rw [norm_mul, hθ, mul_one]) h
    exact (collapse n m).iseqv.symm this

end A6b

open A6b in
theorem OMA.solution : type_of% @OMA.S_mo_395384.main := by
  intro n m
  refine ⟨phi n m, phi_cont n m, phi_surj n m, ?_, ?_, ?_, ?_⟩
  · intro u w hu hw h
    rw [phi_mk]
    show Quotient.mk (collapse n m) (Psi n m u w) = _
    unfold Psi
    rw [kap_mk u hu, kap_mk w hw]
  · intro u hu h b
    rw [phi_mk]
    show Quotient.mk (collapse n m) (Psi n m u 0) = _
    apply Quotient.sound
    have ht : tt u (0 : Fin (m + 1) → ℂ) = 1 := (tt_one_iff _ _ (Or.inl hu)).2 rfl
    exact ⟨ht, Or.inr (kap_mk u hu), Or.inl ht⟩
  · intro w hw h a
    rw [phi_mk]
    show Quotient.mk (collapse n m) (Psi n m 0 w) = _
    apply Quotient.sound
    have ht : tt (0 : Fin (n + 1) → ℂ) w = 0 := (tt_zero_iff _ _ (Or.inr hw)).2 rfl
    exact ⟨ht, Or.inl ht, Or.inr (kap_mk w hw)⟩
  · intro v v' hv hv'
    rw [phi_mk, phi_mk, Quotient.eq]
    rw [fibre_iff n m _ _ _ _ (nz_split v hv) (nz_split v' hv')]
    constructor
    · rintro ⟨θ, c, hθ, hc, h1, h2⟩
      refine ⟨θ, c, hθ, hc, fun a => ?_, fun b => ?_⟩
      · exact congrFun h1 a
      · exact congrFun h2 b
    · rintro ⟨θ, c, hθ, hc, h1, h2⟩
      exact ⟨θ, c, hθ, hc, funext h1, funext h2⟩
