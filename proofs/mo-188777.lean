import OMAStatements.S_mo_188777

namespace OMA.P_mo_188777

open OMA.S_mo_188777

private lemma ideal_pow_succ_subset {A : Type} (R : RingData A) (I : A → Prop)
    (hIdeal : IsIdeal R I) (k : Nat) (a : A) (ha : InIdealPow R I k a) :
    ∀ d : Nat, k = d + 1 → I a := by
  induction ha with
  | zero_deg _ =>
    intro d hd
    cases hd
  | zero_elem _ =>
    intro _ _
    exact hIdeal.1
  | add_elem _ _ ihx ihy =>
    intro d hd
    exact hIdeal.2.1 _ _ (ihx d hd) (ihy d hd)
  | mul_step ha' _ _ =>
    intro _ _
    exact hIdeal.2.2 _ _ ha'

private lemma ideal_pow_invariant {G A : Type} (Gr : GroupData G) (R : RingData A)
    (act : G → A → A) (I : A → Prop)
    (hAct : IsRingAction Gr R act)
    (hIinv : ∀ g : G, ∀ a : A, I a → I (act g a))
    (d : Nat) (g : G) (a : A) (ha : InIdealPow R I d a) :
    InIdealPow R I d (act g a) := by
  induction ha with
  | zero_deg x =>
    exact InIdealPow.zero_deg (act g x)
  | zero_elem k =>
    rw [hAct.2.2.1 g]
    exact InIdealPow.zero_elem k
  | add_elem _ _ ihx ihy =>
    rw [hAct.2.2.2.2.1 g]
    exact InIdealPow.add_elem ihx ihy
  | mul_step ha' _ ihb =>
    rw [hAct.2.2.2.2.2 g]
    exact InIdealPow.mul_step (hIinv g _ ha') ihb

private lemma ideal_pow_action_unique {G A : Type} (Gr : GroupData G) (R : RingData A)
    (act : G → A → A) (I : A → Prop)
    (hAct : IsRingAction Gr R act)
    (act' : Nat → G → A → A)
    (h0 : ∀ g a, act' 0 g a = act g a)
    (hz : ∀ d g, act' d g R.zero = R.zero)
    (hadd : ∀ d g x y, act' d g (R.add x y) = R.add (act' d g x) (act' d g y))
    (hmul : ∀ d g a b, I a → InIdealPow R I d b →
      act' (d + 1) g (R.mul a b) = R.mul (act g a) (act' d g b))
    (d : Nat) (g : G) (a : A) (ha : InIdealPow R I d a) :
    act' d g a = act g a := by
  induction ha with
  | zero_deg x =>
    exact h0 g x
  | zero_elem k =>
    rw [hz k g, hAct.2.2.1 g]
  | add_elem _ _ ihx ihy =>
    rw [hadd _ g, ihx, ihy, hAct.2.2.2.2.1 g]
  | mul_step ha' hb ihb =>
    rw [hmul _ g _ _ ha' hb, ihb, hAct.2.2.2.2.2 g]

private lemma mul_swap4 (w x y z : Int) : w * x * (y * z) = w * y * (x * z) := by
  rw [Int.mul_assoc w x (y * z), ← Int.mul_assoc x y z, Int.mul_comm x y,
      Int.mul_assoc y x z, ← Int.mul_assoc w y (x * z)]

private lemma det_actVec (M : Mat2) (p q : Int × Int) :
    (actVec M p).1 * (actVec M q).2 - (actVec M p).2 * (actVec M q).1 =
      matDet M * (p.1 * q.2 - p.2 * q.1) := by
  rcases M with ⟨a, b, c, d⟩
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  unfold actVec matDet
  dsimp only
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have t1 : a * p1 * (c * q1) = c * p1 * (a * q1) := by
    rw [mul_swap4 a p1 c q1, Int.mul_comm a c, ← mul_swap4 c p1 a q1]
  have t2 : b * p2 * (d * q2) = d * p2 * (b * q2) := by
    rw [mul_swap4 b p2 d q2, Int.mul_comm b d, ← mul_swap4 d p2 b q2]
  have t3 : a * p1 * (d * q2) = a * d * (p1 * q2) := mul_swap4 a p1 d q2
  have t4 : b * p2 * (c * q1) = b * c * (p2 * q1) := mul_swap4 b p2 c q1
  have t5 : c * p1 * (b * q2) = b * c * (p1 * q2) := by
    rw [mul_swap4 c p1 b q2, Int.mul_comm c b]
  have t6 : d * p2 * (a * q1) = a * d * (p2 * q1) := by
    rw [mul_swap4 d p2 a q1, Int.mul_comm d a]
  rw [t1, t2, t3, t4, t5, t6]
  omega

private lemma actVec_ne_zero (M : Mat2) (hM : IsGL2 M) (v : Int × Int) (hv : v ≠ (0, 0)) :
    actVec M v ≠ (0, 0) := by
  intro h0
  rcases M with ⟨a, b, c, d⟩
  rcases v with ⟨v1, v2⟩
  unfold actVec at h0
  have h1 : a * v1 + b * v2 = 0 := congrArg Prod.fst h0
  have h2 : c * v1 + d * v2 = 0 := congrArg Prod.snd h0
  have hd1 : (a * d - b * c) * v1 = 0 := by
    have e1 : d * (a * v1 + b * v2) - b * (c * v1 + d * v2) = 0 := by
      rw [h1, h2, Int.mul_zero, Int.mul_zero]; rfl
    rw [Int.mul_add, Int.mul_add] at e1
    have s1 : d * (a * v1) = a * d * v1 := by rw [← Int.mul_assoc, Int.mul_comm d a]
    have s2 : d * (b * v2) = b * (d * v2) := by
      rw [← Int.mul_assoc, Int.mul_comm d b, Int.mul_assoc]
    have s3 : b * (c * v1) = b * c * v1 := by rw [← Int.mul_assoc]
    rw [s1, s2, s3] at e1
    rw [Int.sub_mul]
    omega
  have hd2 : (a * d - b * c) * v2 = 0 := by
    have e2 : a * (c * v1 + d * v2) - c * (a * v1 + b * v2) = 0 := by
      rw [h1, h2, Int.mul_zero, Int.mul_zero]; rfl
    rw [Int.mul_add, Int.mul_add] at e2
    have s1 : a * (c * v1) = c * (a * v1) := by
      rw [← Int.mul_assoc, Int.mul_comm a c, Int.mul_assoc]
    have s2 : a * (d * v2) = a * d * v2 := by rw [← Int.mul_assoc]
    have s3 : c * (b * v2) = b * c * v2 := by rw [← Int.mul_assoc, Int.mul_comm c b]
    rw [s1, s2, s3] at e2
    rw [Int.sub_mul]
    omega
  unfold IsGL2 matDet at hM
  dsimp only at hM
  rcases hM with hpos | hneg
  · rw [hpos, Int.one_mul] at hd1 hd2
    apply hv
    rw [hd1, hd2]
  · rw [hneg] at hd1 hd2
    have hv1 : v1 = 0 := by omega
    have hv2 : v2 = 0 := by omega
    apply hv
    rw [hv1, hv2]

private lemma actVec_mul (M N : Mat2) (v : Int × Int) :
    actVec (matMul M N) v = actVec M (actVec N v) := by
  rcases M with ⟨a1, b1, c1, d1⟩
  rcases N with ⟨a2, b2, c2, d2⟩
  rcases v with ⟨v1, v2⟩
  unfold actVec matMul
  dsimp only
  apply Prod.ext
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    omega

end OMA.P_mo_188777

open OMA.S_mo_188777 OMA.P_mo_188777 in
theorem OMA.solution : type_of% @OMA.S_mo_188777.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: general Rees algebra blowup and equivariant rational map pullback
    constructor
    · intro G A Gr R act I hAct hIdeal hIinv
      exact ⟨fun d a ha => ideal_pow_succ_subset R I hIdeal (d + 1) a ha d rfl,
        ideal_pow_invariant Gr R act I hAct hIinv,
        fun act' h0 hz hadd hmul =>
          ideal_pow_action_unique Gr R act I hAct act' h0 hz hadd hmul⟩
    · intro G X X' Y actX actX' actY pi U f hpi hU hf
      constructor
      · intro g x' hx'
        rw [hpi g x']
        exact hU g (pi x') hx'
      · intro g x' hx'
        rw [hpi g x']
        exact hf g (pi x') hx'
  · -- Part 2: concrete geometric blowup Bl_0(A^2) under GL_2(Z)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M hM pt hpt
      rcases pt with ⟨x, u⟩
      rcases hpt with ⟨hu, hinc⟩
      refine ⟨actVec_ne_zero M hM u hu, ?_⟩
      have hdet := det_actVec M x u
      have h0 : x.1 * u.2 - x.2 * u.1 = 0 := Int.sub_eq_zero.mpr hinc
      rw [h0, Int.mul_zero] at hdet
      unfold actBl0
      dsimp only
      exact Int.sub_eq_zero.mp hdet
    · intro M p q hpq
      unfold projEquiv at hpq ⊢
      have hdet := det_actVec M p q
      have h0 : p.1 * q.2 - p.2 * q.1 = 0 := Int.sub_eq_zero.mpr hpq
      rw [h0, Int.mul_zero] at hdet
      exact Int.sub_eq_zero.mp hdet
    · intro pt
      rcases pt with ⟨⟨x1, x2⟩, ⟨u1, u2⟩⟩
      unfold actBl0 actVec matId
      dsimp only
      simp only [Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
    · intro M N pt
      rcases pt with ⟨x, u⟩
      unfold actBl0
      dsimp only
      rw [actVec_mul, actVec_mul]
    · intro M pt
      rfl
    · intro pt hpt _
      rcases hpt with ⟨_, hinc⟩
      unfold projEquiv projBl0 piBl0
      rw [Int.mul_comm pt.2.1 pt.1.2, Int.mul_comm pt.2.2 pt.1.1, hinc]
    · intro M pt
      rfl
  · -- Part 3: concrete non-degeneracy witnesses
    refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · left; unfold matDet rotMat; decide
    · refine ⟨?_, ?_⟩
      · intro h; cases h
      · decide
    · unfold actBl0 actVec rotMat; decide
    · unfold projEquiv; decide
    · unfold actVec rotMat; decide
