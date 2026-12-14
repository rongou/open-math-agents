import OMAStatements.S_mo_238155

namespace OMA.Helper
open OMA.S_mo_238155

lemma idem_nil_zero {R : Type*} [Ring R] {e : R} (h : e * e = e) (hn : IsNilpotent e) : e = 0 := by
  obtain ⟨n, hn⟩ := hn
  have key : ∀ k : ℕ, e ^ (k+1) = e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, h]
  cases n with
  | zero => rw [pow_zero] at hn; rw [← mul_one e, hn, mul_zero]
  | succ n => rw [← key n, hn]

lemma toCOI {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (p : ι → R) (h : CompleteAt s p 1) :
    CompleteOrthogonalIdempotents (fun i : s => p i) where
  idem i := h.1 i i.2
  ortho i j hij := h.2.1 i i.2 j j.2 (fun e => hij (Subtype.ext e))
  complete := by rw [← h.2.2]; exact Finset.sum_coe_sort s p

open Classical in
lemma ofCOI {R : Type*} [Ring R] {ι : Type*} (s : Finset ι) (e : s → R)
    (h : CompleteOrthogonalIdempotents e) :
    CompleteAt s (fun i => if hi : i ∈ s then e ⟨i, hi⟩ else 0) 1 := by
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, ?_⟩
  · simp only [dif_pos hi]; exact h.idem _
  · simp only [dif_pos hi, dif_pos hj]
    exact h.ortho (show (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ from fun e => hij (congrArg Subtype.val e))
  · rw [← h.complete, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos i.2]

lemma imgComplete {R S : Type*} [Ring R] [Ring S] (q : R →+* S) {ι : Type*} (s : Finset ι)
    (p : ι → R) (hp : CompleteAt s p 1) : CompleteAt s (fun i => q (p i)) 1 := by
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨fun i hi => by rw [← map_mul, h1 i hi],
    fun i hi j hj hij => by rw [← map_mul, h2 i hi j hj hij, map_zero],
    by rw [← map_sum, h3, map_one]⟩

lemma liftFam {R S : Type*} [Ring R] [Ring S] (q : R →+* S) (hq : Function.Surjective q)
    (hn : NilKernel q) {ι : Type*} (s : Finset ι) (p : ι → S) (hp : CompleteAt s p 1) :
    ∃ a : ι → R, CompleteAt s a 1 ∧ ∀ i ∈ s, q (a i) = p i := by
  obtain ⟨e', he', hfe⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker q
    (fun x hx => hn x (RingHom.mem_ker.mp hx)) (toCOI s p hp)
    (fun i => RingHom.mem_range.mpr (hq _))
  refine ⟨_, ofCOI s e' he', fun i hi => ?_⟩
  simp only [dif_pos hi]
  exact congrFun hfe ⟨i, hi⟩

lemma liftCorner {R S : Type*} [Ring R] [Ring S] (q : R →+* S) (hq : Function.Surjective q)
    (hn : NilKernel q) (e : R) (he : e * e = e) (b : S) (hb : b * b = b)
    (hbs : Supported (q e) b) :
    ∃ a : R, a * a = a ∧ Supported e a ∧ q a = b := by
  have hqe : q e * q e = q e := by rw [← map_mul, he]
  have hO : OrthogonalIdempotents ![b, q e - b] := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact hb
      · show (q e - b) * (q e - b) = q e - b
        rw [sub_mul, mul_sub, mul_sub, hqe, hbs.1, hbs.2, hb]; abel
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show b * (q e - b) = 0
        rw [mul_sub, hbs.2, hb, sub_self]
      · show (q e - b) * b = 0
        rw [sub_mul, hbs.1, hb, sub_self]
      · exact absurd rfl hij
  obtain ⟨g, hg, hgq⟩ := OrthogonalIdempotents.lift_of_isNilpotent_ker q
    (fun x hx => hn x (RingHom.mem_ker.mp hx)) hO (fun i => RingHom.mem_range.mpr (hq _))
  have h11 : g 0 * g 0 = g 0 := hg.idem 0
  have h22 : g 1 * g 1 = g 1 := hg.idem 1
  have h12 : g 0 * g 1 = 0 := hg.ortho (by decide)
  have h21 : g 1 * g 0 = 0 := hg.ortho (by decide)
  have q1 : q (g 0) = b := congrFun hgq 0
  have q2 : q (g 1) = q e - b := congrFun hgq 1
  set a1 := g 0
  set f := g 0 + g 1 with hfdef
  have qf : q f = q e := by rw [hfdef, map_add, q1, q2]; abel
  have hfidem : f * f = f := by
    rw [hfdef, add_mul, mul_add, mul_add, h11, h22, h12, h21]; abel
  have hfa1 : f * a1 = a1 := by rw [hfdef, add_mul, h11, h21, add_zero]
  have ha1f : a1 * f = a1 := by rw [hfdef, mul_add, h11, h12, add_zero]
  set u := f * e + (1 - f) * (1 - e) with hudef
  have hqe' : IsIdempotentElem (q e) := hqe
  have hu : q u = 1 := by
    rw [hudef, map_add, map_mul, map_mul, map_sub, map_sub, map_one, qf, hqe,
      hqe'.one_sub.eq]
    abel
  have hnil : IsNilpotent (u - 1) := hn _ (by rw [map_sub, hu, map_one, sub_self])
  obtain ⟨U, hU⟩ := hnil.isUnit_add_one
  have hU' : (U : R) = u := by rw [hU]; abel
  have h1 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h2 : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hfidem, sub_self]
  have hue : f * u = u * e := by
    have l : u * e = f * e := by
      rw [hudef, add_mul, mul_assoc (1 - f), h1, mul_zero, add_zero, mul_assoc, he]
    have r : f * u = f * e := by
      rw [hudef, mul_add, ← mul_assoc f (1 - f), h2, zero_mul, add_zero, ← mul_assoc, hfidem]
    rw [l, r]
  have heq : e = (↑U⁻¹ : R) * f * ↑U := by
    rw [mul_assoc, hU', hue, ← hU', ← mul_assoc, Units.inv_mul, one_mul]
  have hqU : q (U : R) = 1 := by rw [hU', hu]
  have hqUi : q (↑U⁻¹ : R) = 1 := by
    have := congrArg q (Units.inv_mul U)
    rw [map_mul, hqU, mul_one, map_one] at this
    exact this
  refine ⟨(↑U⁻¹ : R) * a1 * ↑U, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc a1 a1, h11]
  · rw [heq]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc f a1, hfa1]
  · rw [heq]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
    rw [← mul_assoc a1 f, ha1f]
  · rw [map_mul, map_mul, hqU, hqUi, q1, one_mul, mul_one]

end OMA.Helper

open OMA.S_mo_238155 OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_238155.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ q ι s p hp
    have hc := imgComplete q s p hp
    refine ⟨hc, s.filter (fun i => q (p i) ≠ 0), fun i => Finset.mem_filter, ?_,
      Finset.card_filter_le _ _⟩
    refine ⟨fun i hi => hc.1 i (Finset.mem_filter.mp hi).1,
      fun i hi j hj hij => hc.2.1 i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij,
      ?_⟩
    rw [Finset.sum_filter_ne_zero]
    exact hc.2.2
  · intro R S _ _ q hq hn
    refine ⟨fun e he => ⟨⟨fun h => idem_nil_zero he (hn e h), fun h => by rw [h, map_zero]⟩,
      ⟨?_, ?_⟩⟩, fun ι s => ⟨?_, ?_⟩, fun ι s p hp => liftFam q hq hn s p hp⟩
    · intro H a ha hsup
      rcases H (q a) (by rw [← map_mul, ha])
        ⟨by rw [← map_mul, hsup.1], by rw [← map_mul, hsup.2]⟩ with h | h
      · exact Or.inl (idem_nil_zero ha (hn a h))
      · right
        have hea : e - a = 0 := idem_nil_zero
          (by rw [sub_mul, mul_sub, mul_sub, he, hsup.1, hsup.2, ha]; abel)
          (hn _ (by rw [map_sub, h, sub_self]))
        exact (sub_eq_zero.mp hea).symm
    · intro H b hb hsup
      obtain ⟨a, ha, hsa, hqa⟩ := liftCorner q hq hn e he b hb hsup
      rcases H a ha hsa with h | h
      · left; rw [← hqa, h, map_zero]
      · right; rw [← hqa, h]
    · rintro ⟨p, hp, hne⟩
      exact ⟨fun i => q (p i), imgComplete q s p hp,
        fun i hi h => hne i hi (idem_nil_zero (hp.1 i hi) (hn _ h))⟩
    · rintro ⟨p, hp, hne⟩
      obtain ⟨a, ha, hqa⟩ := liftFam q hq hn s p hp
      exact ⟨a, ha, fun i hi h => hne i hi (by rw [← hqa i hi, h, map_zero])⟩
  · refine ⟨(1/2, 1/2), (1/2, -(1/2)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [compose, Prod.ext_iff] <;> norm_num
