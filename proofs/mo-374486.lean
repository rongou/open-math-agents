import OMAStatements.S_mo_374486

namespace OMA.S_mo_374486

theorem walk_const {V E : Type} {s t : E → V} {B : Set E} (f : V → Bool)
    (hf : ∀ e ∈ B, f (s e) = f (t e)) {u v : V} (q : Walk s t B u v) : f u = f v := by
  induction q with
  | nil => rfl
  | fwd e he q ih => rw [ih, hf e he]
  | rev e he q ih => rw [ih, hf e he]

theorem transport_iso {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w z : E → K)
    (g : V → K) (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (q : Walk s t B u v) : transport z q = g v / g u * transport w q := by
  induction q with
  | nil => simp [transport, hg]
  | fwd e he q ih =>
    simp only [transport, ih, hz]
    have := hg (s e); field_simp
  | rev e he q ih =>
    simp only [transport, ih, hz]
    have := hg (s e); have := hg (t e)
    by_cases hw : w e = 0
    · simp [hw]
    · field_simp

theorem pathWeight_iso {K V E : Type} [Field K] {s t : E → V} (w z : E → K)
    (g : V → K) (hg : ∀ v, g v ≠ 0) (hz : ∀ e, z e = g (t e) * w e / g (s e))
    {u v : V} (q : Path s t u v) : pathWeight z q = g v / g u * pathWeight w q := by
  induction q with
  | nil => simp [pathWeight, hg]
  | snoc e q ih =>
    simp only [pathWeight, ih, hz]
    have := hg (s e); field_simp

theorem transport_ne {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w : E → K)
    (hw : ∀ e, w e ≠ 0 ↔ e ∈ B) {u v : V} (q : Walk s t B u v) : transport w q ≠ 0 := by
  induction q with
  | nil => simp [transport]
  | fwd e he q ih => simp only [transport]; exact mul_ne_zero ih ((hw e).2 he)
  | rev e he q ih => simp only [transport]; exact mul_ne_zero ih (inv_ne_zero ((hw e).2 he))

end OMA.S_mo_374486

open OMA.S_mo_374486 in
theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hV
  obtain ⟨hw, hB, hR⟩ := hV
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨a, ha⟩, hI⟩
    classical
    refine ⟨⟨a, ha⟩, fun v => ?_⟩
    have := hI (fun u => decide (Nonempty (Walk s t B a u))) ?_ a ha v v.2
    · simp only [decide_eq_decide] at this
      exact this.1 ⟨Walk.nil a⟩
    · intro e he
      simp only [decide_eq_decide]
      exact ⟨fun ⟨q⟩ => ⟨Walk.fwd e he q⟩, fun ⟨q⟩ => ⟨Walk.rev e he q⟩⟩
  · rintro ⟨r, hr⟩
    refine ⟨⟨r, r.2⟩, fun f hf u hu v hv => ?_⟩
    obtain ⟨q1⟩ := hr ⟨u, hu⟩
    obtain ⟨q2⟩ := hr ⟨v, hv⟩
    rw [← walk_const f hf q1, ← walk_const f hf q2]
  · intro r p hp
    classical
    let g : V → K := fun v => if h : v ∈ A then (transport w (p ⟨v, h⟩))⁻¹ else 1
    have hg : ∀ v, g v ≠ 0 := by
      intro v; simp only [g]; split_ifs
      · exact inv_ne_zero (transport_ne w hw _)
      · exact one_ne_zero
    have hgr : g r = 1 := by
      simp only [g, dif_pos r.2]
      simp [Subtype.coe_eta, hp, transport]
    refine ⟨fun e => g (t e) * w e / g (s e), ⟨⟨?_, ?_, ?_⟩, ⟨g, hg, fun e => rfl⟩, ?_⟩, ?_⟩
    · intro e; rw [← hw e]
      have := hg (t e); have := hg (s e)
      constructor
      · intro h h0; apply h; simp [h0]
      · intro h; show g (t e) * w e / g (s e) ≠ 0; exact div_ne_zero (mul_ne_zero (hg _) h) (hg _)
    · exact hB
    · intro u hu v x hx
      have key : x.sum (fun q c => c * pathWeight (fun e => g (t e) * w e / g (s e)) q)
          = g v / g u * x.sum (fun q c => c * pathWeight w q) := by
        unfold Finsupp.sum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only []
        rw [pathWeight_iso w _ g hg (fun e => rfl)]; ring
      rw [key, hR u hu v x hx, mul_zero]
    · intro v
      rw [transport_iso w _ g hg (fun e => rfl), hgr]
      simp only [g, dif_pos v.2]
      have := transport_ne w hw (p v)
      field_simp
    · rintro z ⟨⟨hz1, -, -⟩, ⟨h, hh, hz⟩, hzp⟩
      funext e
      by_cases he : e ∈ B
      · obtain ⟨hs, ht⟩ := hB e he
        have key : ∀ v : A, h v / h r = g v / g r := by
          intro v
          have h1 := hzp v
          rw [transport_iso w z h hh hz] at h1
          have h2 : transport w (p v) ≠ 0 := transport_ne w hw (p v)
          rw [hgr]; simp only [g, dif_pos v.2]
          rw [div_one]; exact eq_inv_of_mul_eq_one_left h1
        have k1 := key ⟨t e, ht⟩
        have k2 := key ⟨s e, hs⟩
        simp only at k1 k2
        rw [hz]
        have := hh (s e); have := hh (t e); have := hh r; have := hg (s e); have := hg (t e)
        rw [hgr, div_one] at k1 k2
        rw [← k1, ← k2]
        field_simp
      · have h1 : z e = 0 := by by_contra hc; exact he ((hz1 e).1 hc)
        have h2 : w e = 0 := by by_contra hc; exact he ((hw e).1 hc)
        rw [h1, h2]; simp
