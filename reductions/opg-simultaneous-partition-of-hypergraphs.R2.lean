import OMAStatements.S_opg_simultaneous_partition_of_hypergraphs

/-!
# Simultaneous rainbow counts via double overlaps

Source: Kühn and Osthus, Open Problem Garden, simultaneous partition of hypergraphs.
Credit: @Deldor14.

Two copies of the colour space exchange their colours off one edge. Translating
the exchanged colours aligns the shared vertex. Thus every pair of edges
meeting in at most one vertex has zero covariance, irrespective of degrees.
The second moment gives an unconditional error of 2m^(3/4) in each family
when both double-overlap counts are at most m^(3/2). More generally one
may select a colouring inside any prescribed positive-density set.

H1 concerns one random count attaining its own mean. H2 is restricted to
two families each exceeding the double-overlap threshold. A single error
function handles unrelated edge counts, including empty families.
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2
open OMA.S_opg_simultaneous_partition_of_hypergraphs Finset Filter Asymptotics
open scoped Classical
section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]
private theorem average (e : Finset V) (he : e.card = r) :
    (∑ c : V → Fin r, if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0) =
      (Fintype.card (V → Fin r) : ℝ) * ((r.factorial : ℝ) / (r : ℝ)^r) := by
  let a := Fintype.equivFinOfCardEq (α := ↥e) (by simpa using he)
  let Y := {v : V // v ∉ e} → Fin r
  let E : (V → Fin r) ≃ (Fin r → Fin r) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun x => x ∈ e) (fun _ => Fin r)).trans
      (Equiv.prodCongr (Equiv.arrowCongr a (Equiv.refl _)) (Equiv.refl _))
  have ok (c : V → Fin r) :
      (∀ j, ∃ v ∈ e, c v = j) ↔ Function.Bijective (E c).1 := by
    rw [← Finite.surjective_iff_bijective]
    constructor
    · intro h j
      obtain ⟨v,hv,eq⟩ := h j
      refine ⟨a ⟨v,hv⟩,?_⟩
      change c (a.symm (a ⟨v,hv⟩)).val = j
      rwa [a.symm_apply_apply]
    · intro h j
      obtain ⟨t,ht⟩ := h j
      exact ⟨_,(a.symm t).property,ht⟩
  let B := {f : Fin r → Fin r // Function.Bijective f}
  let D : B ≃ Equiv.Perm (Fin r) := {
    toFun := fun f => Equiv.ofBijective f.val f.property
    invFun := fun f => ⟨f,f.bijective⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Equiv.ext (fun _ => rfl) }
  have n : #{f : Fin r → Fin r | Function.Bijective f} = r.factorial := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_congr D
  have sm := Fintype.sum_equiv E
    (fun c => if (∀ j, ∃ v ∈ e, c v = j) then (1:ℝ) else 0)
    (fun t => if Function.Bijective t.1 then (1:ℝ) else 0)
    (fun c => by simp only [ok c])
  rw [sm,Fintype.sum_prod_type, Fintype.card_congr E,Fintype.card_prod,sum_comm]
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_boole,n,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have hr := NeZero.ne r
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  field_simp

/-- Transfer the second event to an independent colouring. At a shared vertex
we translate the exchanged colours so that the shared colour stays fixed. -/
private theorem orthogonal (e f : Finset V) (ne : e.Nonempty) (sm : (e ∩ f).card ≤ 1)
    (X Y : (V → Fin r) → ℝ)
    (hx : ∀ c d, (∀ v ∈ e, c v = d v) → X c = X d)
    (hy : ∀ c d t, (∀ v ∈ f, c v = d v + t) → Y c = Y d)
    (zero : ∑ c, Y c = 0) : ∑ c, X c * Y c = 0 := by
  obtain ⟨a,ha,only⟩ : ∃ a ∈ e, ∀ b ∈ e ∩ f, b = a := by
    by_cases h : (e ∩ f).Nonempty
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,(mem_inter.mp ha).1,fun b hb => card_le_one.mp sm _ hb _ ha⟩
    · obtain ⟨a,ha⟩ := ne
      exact ⟨a,ha,fun b hb => (h ⟨b,hb⟩).elim⟩
  let mix := fun (c d : V → Fin r) v => if v ∈ e then c v else d v + (c a - d a)
  have keep (c d) (v) (hv : v ∈ e) : mix c d v = c v := if_pos hv
  have undo (c d) : mix (mix c d) (mix d c) = c := by
    funext v
    unfold mix
    by_cases h : v ∈ e
    · simp [h]
    · simp only [if_neg h,if_pos ha]; abel
  let A := V → Fin r
  let F : A × A → A × A := fun u => (mix u.1 u.2,mix u.2 u.1)
  have inv : Function.Involutive F := fun u => Prod.ext (undo u.1 u.2) (undo u.2 u.1)
  have t := Fintype.sum_equiv (Equiv.ofBijective F inv.bijective)
    (fun u => X u.1 * Y u.2) (fun u => X u.1 * Y u.1) (by
      rintro ⟨c,d⟩
      change X c * Y d = X (mix c d) * Y (mix c d)
      rw [hx _ _ (keep c d),hy (mix c d) d (c a - d a)]
      intro v hv
      by_cases h : v ∈ e
      · obtain rfl : v = a := only v (mem_inter.mpr ⟨h,hv⟩)
        simp [mix,ha]
      · simp [mix,h])
  unfold A at t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at t
  simp only [← mul_sum,zero,mul_zero,sum_const_zero,sum_const,card_univ,nsmul_eq_mul] at t
  have pos : (0:ℝ) < Fintype.card (V → Fin r) := by positivity
  apply (mul_eq_zero.mp (show (Fintype.card (V → Fin r) : ℝ) * (∑ c, X c * Y c) = 0 from ?_)).resolve_left pos.ne'
  rw [mul_sum,t]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype V] [DecidableEq V] in
private theorem translate (e : Finset V) (c d : V → Fin r) (t : Fin r)
    (h : ∀ v ∈ e, c v = d v + t) :
    (∀ j, ∃ v ∈ e, c v = j) ↔ (∀ j, ∃ v ∈ e, d v = j) := by
  constructor
  · intro hc j
    obtain ⟨v,hv,he⟩ := hc (j+t)
    exact ⟨v,hv,add_right_cancel ((h v hv).symm.trans he)⟩
  · intro hd j
    obtain ⟨v,hv,he⟩ := hd (j-t)
    exact ⟨v,hv,by rw [h v hv,he,sub_add_cancel]⟩

/-- The diagonal is included in the double-overlap count. Arbitrarily many
one-vertex intersections are allowed. -/
theorem variance_bound (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r) :
    let p : ℝ := r.factorial / (r : ℝ)^r
    (∑ c : V → Fin r, ((numMeetingAll c H : ℝ) - p * H.card)^2) ≤
      (Fintype.card (V → Fin r) : ℝ) *
        ∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ) := by
  intro p
  let A := V → Fin r
  let X := fun e : Finset V => fun c : V → Fin r =>
    (if ∀ j, ∃ v ∈ e, c v = j then (1:ℝ) else 0) - p
  have hp : p ≤ 1 := by
    have hr : 0 < (r:ℝ) := by exact_mod_cast NeZero.pos r
    apply (div_le_one (by positivity : 0 < (r:ℝ)^r)).mpr
    exact_mod_cast Nat.factorial_le_pow r
  have pn : 0 ≤ p := by unfold p; positivity
  have bd (e c) : |X e c| ≤ 1 := by
    unfold X
    split <;> rw [abs_le] <;> constructor <;> linarith
  have cent (e) (he : e ∈ H) : ∑ c, X e c = 0 := by
    unfold X
    rw [sum_sub_distrib,average e (h e he),sum_const,card_univ,nsmul_eq_mul,sub_self]
  have pair (e) (he : e ∈ H) (f) (hf : f ∈ H) :
      ∑ c, X e c * X f c ≤ (if 2 ≤ (e ∩ f).card then (Fintype.card A : ℝ) else 0) := by
    split
    · calc
        _ ≤ ∑ _c : A, (1:ℝ) := by
          apply sum_le_sum
          intro c _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact (mul_le_mul (bd e c) (bd f c) (abs_nonneg _) zero_le_one).trans (by norm_num)
        _ = _ := by simp
    · next hs =>
      have ne : e.Nonempty := card_pos.mp ((h e he).symm ▸ NeZero.pos r)
      apply le_of_eq
      refine orthogonal e f ne (by omega) _ _ ?_ ?_ (cent f hf)
      · intro c d hd
        have eq := translate e c d 0 (fun v hv => by rw [hd v hv,add_zero])
        simp only [X,eq]
      · intro c d t ht
        simp only [X,translate f c d t ht]
  have expr (c : V → Fin r) : (numMeetingAll c H : ℝ) - p * H.card = ∑ e ∈ H, X e c := by
    simp [X,sum_sub_distrib,numMeetingAll,mul_comm]
  simp_rw [expr,sq,sum_mul_sum]
  rw [sum_comm]
  refine le_trans (b := ∑ e ∈ H, ∑ f ∈ H,
    if 2 ≤ (e ∩ f).card then (Fintype.card A : ℝ) else 0) ?_ ?_
  · apply sum_le_sum
    intro e he
    rw [sum_comm]
    exact sum_le_sum (pair e he)
  · rw [mul_sum]
    apply sum_le_sum
    intro e _
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
end

private theorem saving :
    (fun m : ℕ => (m:ℝ) ^ (3/4:ℝ)) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
  apply (isLittleO_iff_tendsto (fun m h => by rw [h, Real.zero_rpow (by norm_num)])).mpr
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (m:ℝ) ^ (-(1/4:ℝ)) = _
  rw [show -(1/4:ℝ) = 3/4 - 1 by norm_num,Real.rpow_sub (by positivity),Real.rpow_one]

private theorem select_near {A : Type} [Fintype A] [Nonempty A] (X : A → ℝ)
    (B : Finset A) (μ s C : ℝ) (ns : 0 ≤ s) (nc : 0 ≤ C)
    (mass : (Fintype.card A : ℝ) ≤ B.card * C^2)
    (var : ∑ a, (X a - μ)^2 ≤ (Fintype.card A : ℝ) * s^2) :
    ∃ a ∈ B, μ - C*s ≤ X a := by
  have bn : B.Nonempty := by
    by_contra hb
    rw [not_nonempty_iff_eq_empty.mp hb,card_empty,Nat.cast_zero,zero_mul] at mass
    exact (by positivity : 0 < (Fintype.card A : ℝ)).not_ge mass
  by_contra bad
  have strict : (∑ _a ∈ B, (C*s)^2) < ∑ a ∈ B, (X a - μ)^2 := by
    refine sum_lt_sum_of_nonempty bn fun a ha => ?_
    have h := lt_of_not_ge (fun hh => bad ⟨a,ha,hh⟩)
    nlinarith [mul_nonneg nc ns]
  have sub : ∑ a ∈ B, (X a - μ)^2 ≤ ∑ a, (X a - μ)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => sq_nonneg _)
  rw [sum_const,nsmul_eq_mul,mul_pow,← mul_assoc] at strict
  exact strict.not_ge (sub.trans (var.trans (mul_le_mul_of_nonneg_right mass (sq_nonneg _))))

section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} [NeZero r]

theorem near_on (H : Finset (Finset V)) (h : ∀ e ∈ H, e.card = r)
    (B : Finset (V → Fin r)) (C : ℝ) (nc : 0 ≤ C)
    (mass : (Fintype.card (V → Fin r) : ℝ) ≤ B.card * C^2)
    (sparse : (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) ≤
      ((H.card:ℝ) ^ (3/4:ℝ))^2) :
    ∃ c ∈ B, (r.factorial : ℝ) * H.card / (r : ℝ)^r - C * (H.card:ℝ) ^ (3/4:ℝ) ≤
      numMeetingAll c H := by
  have v := variance_bound H h
  dsimp only at v
  have hvar := v.trans (mul_le_mul_of_nonneg_left sparse (by positivity))
  obtain ⟨c,hc,he⟩ := select_near (fun c : V → Fin r => (numMeetingAll c H : ℝ))
    B _ _ C (by positivity) nc mass hvar
  exact ⟨c,hc,by rw [mul_div_right_comm]; exact he⟩

/-- An unconditional simultaneous estimate for sparse double overlaps.
The second family can use a completely different edge count. -/
theorem sparse_pair (H K : Finset (Finset V))
    (h : ∀ e ∈ H, e.card = r) (k : ∀ e ∈ K, e.card = r)
    (sH : (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) ≤ ((H.card:ℝ) ^ (3/4:ℝ))^2)
    (sK : (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) ≤ ((K.card:ℝ) ^ (3/4:ℝ))^2) :
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ)^r - 2 * (H.card:ℝ) ^ (3/4:ℝ) ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * K.card / (r : ℝ)^r - 2 * (K.card:ℝ) ^ (3/4:ℝ) ≤ numMeetingAll c K := by
  let B := univ.filter (fun c : V → Fin r =>
    (r.factorial : ℝ) * K.card / (r : ℝ)^r - 2 * (K.card:ℝ) ^ (3/4:ℝ) ≤ numMeetingAll c K)
  have mass : (Fintype.card (V → Fin r) : ℝ) ≤ B.card * (2:ℝ)^2 := by
    by_contra hm
    have eq : (Bᶜ.card : ℝ) + B.card = Fintype.card (V → Fin r) := by
      exact_mod_cast card_compl_add_card B
    obtain ⟨c,hc,he⟩ := near_on K k Bᶜ 2 (by norm_num) (by linarith) sK
    exact (mem_compl.mp hc) (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨c,hc,he⟩ := near_on H h B 2 (by norm_num) mass sH
  exact ⟨c,he,(mem_filter.mp hc).2⟩
end

/-- A one-family question with no overlap restriction. A uniformly positive
fraction of colourings attain the mean. The constant may depend on the rank. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
      (∀ e ∈ H, e.card = r) →
      (Fintype.card (V → Fin r) : ℝ) ≤
        (#{c : V → Fin r | (r.factorial : ℝ) * H.card / (r : ℝ)^r ≤ numMeetingAll c H} : ℝ) * C^2

/-- Only instances where BOTH families have many ordered double overlaps. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m:ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ K, e.card = r) →
    ((H.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) →
    ((K.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) →
    ∃ c : V → Fin r,
      (r.factorial : ℝ) * H.card / (r : ℝ)^r - g H.card ≤ numMeetingAll c H ∧
      (r.factorial : ℝ) * K.card / (r : ℝ)^r - g K.card ≤ numMeetingAll c K

theorem main : H1 → H2 → type_of% @OMA.S_opg_simultaneous_partition_of_hypergraphs.main := by
  intro single dense r hr
  let : NeZero r := ⟨by omega⟩
  obtain ⟨C,hC,hs⟩ := single r hr
  obtain ⟨g,hg,hd⟩ := dense r hr
  let t := fun m : ℕ => |g m| + C * (m:ℝ) ^ (3/4:ℝ)
  have tg (m) : g m ≤ t m :=
    (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  have tc (m : ℕ) : C * (m:ℝ) ^ (3/4:ℝ) ≤ t m := le_add_of_nonneg_left (abs_nonneg _)
  have tn (m) : 0 ≤ t m := le_trans (by positivity) (tc m)
  have ha : (fun m => |g m|) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
    simpa only [Real.norm_eq_abs] using hg.norm_left
  refine ⟨t,ha.add (saving.const_mul_left C),?_⟩
  intro V _ _ H K h k
  let P := fun (F : Finset (Finset V)) (c : V → Fin r) =>
    (r.factorial : ℝ) * F.card / (r : ℝ)^r - t F.card ≤ numMeetingAll c F
  have mixed (A B : Finset (Finset V)) (u : ∀ e ∈ A, e.card = r) (v : ∀ e ∈ B, e.card = r)
      (s : (∑ e ∈ A, (#{f ∈ A | 2 ≤ (e ∩ f).card} : ℝ)) ≤ ((A.card:ℝ) ^ (3/4:ℝ))^2) :
      ∃ c, P A c ∧ P B c := by
    obtain ⟨c,hc,he⟩ := near_on A u _ C hC (hs V B v) s
    exact ⟨c,(sub_le_sub_left (tc A.card) _).trans he,
      (sub_le_self _ (tn B.card)).trans (mem_filter.mp hc).2⟩
  rcases lt_or_ge (((H.card : ℝ) ^ (3/4:ℝ))^2)
    (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) with a|a
  · rcases lt_or_ge (((K.card : ℝ) ^ (3/4:ℝ))^2)
      (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) with b|b
    · obtain ⟨c,ha,hb⟩ := hd V H K h k a b
      exact ⟨c,(sub_le_sub_left (tg H.card) _).trans ha,(sub_le_sub_left (tg K.card) _).trans hb⟩
    · obtain ⟨c,ha,hb⟩ := mixed K H k h b
      exact ⟨c,hb,ha⟩
  · exact mixed H K h k a
end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2
