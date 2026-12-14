import OMAStatements.S_mo_97074

/-
Crux: For every n : ℕ, every M : Type u with TopologicalSpace M, T2Space M,
SecondCountableTopology M, Nonempty M, ChartedSpace (Model n) M, and
IsManifold 𝓘(ℂ, Model n) ∞ M, every g : KahlerMetric (n := n) M, and
every A : Operators g, write L = A.lefschetz, Λ = A.dualLefschetz,
P = A.dolbeault, Q = A.partialBar, U = A.partialAdjoint, and
V = A.partialBarAdjoint. Then in FormEnd (n := n) M, with [X,Y] = X*Y - Y*X,
[Λ,P] = Complex.I • V, [Λ,Q] = (-Complex.I) • U,
[L,U] = Complex.I • Q, and [L,V] = (-Complex.I) • P.
The full table follows from these first-order identities, the Lefschetz
relations, the Dolbeault differential identities and the degree signs.
The rank and all 64 brackets were checked on flat polynomial forms over
ℂ, ℂ² and ℂ³ before the Lean development. The four commutator identities
and coordinate transformations for d, the Dolbeault operators, the Hodge
star, and the Lefschetz operators were also tested on 300 curved local
metrics with nonlinear holomorphic coordinate changes.
-/

namespace OMA.Mo97074

open S_mo_97074
open Filter
open scoped Manifold ContDiff BigOperators Topology

universe u v

private theorem pullback_parity {n : ℕ} (G : MetricMatrix n) (a : Coeff n) :
    pullback G (parity a) = parity (pullback G a) := by
  funext s
  change ∑ t, (minorDet G t s : ℂ) * ((-1) ^ t.card * a t) =
    (-1) ^ s.card * ∑ t, (minorDet G t s : ℂ) * a t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : s.card = t.card
  · rw [h]
    ring
  · simp [minorDet, h]

private theorem parity_sq {n : ℕ} (a : Coeff n) : parity (parity a) = a := by
  funext s
  change (-1 : ℂ) ^ s.card * ((-1) ^ s.card * a s) = a s
  rw [← mul_assoc, ← mul_pow]
  norm_num

private theorem parity_exteriorD {n : ℕ} (a : Model n → Coeff n) (x : Model n) :
    parity (exteriorD a x) = -exteriorD (fun y => parity (a y)) x := by
  funext s
  change (-1 : ℂ) ^ s.card * (∑ j ∈ s, wedgeSign {j} (s.erase j) *
    fderiv ℝ (fun y => a y (s.erase j)) x (axisVector j)) =
    -(∑ j ∈ s, wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => (-1 : ℂ) ^ (s.erase j).card * a y (s.erase j)) x (axisVector j))
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hd : fderiv ℝ (fun y => (-1 : ℂ) ^ (s.erase j).card * a y (s.erase j)) x =
      (-1 : ℂ) ^ (s.erase j).card • fderiv ℝ (fun y => a y (s.erase j)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => a y (s.erase j)) ((-1 : ℂ) ^ (s.erase j).card)) x
  rw [hd, ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.card_erase_add_one hj, pow_succ]
  ring

private theorem parity_wedgeKahler {n : ℕ} (G : MetricMatrix n) (a : Coeff n) :
    parity (wedge (kahlerForm G) a) = wedge (kahlerForm G) (parity a) := by
  funext s
  change (-1 : ℂ) ^ s.card * (∑ t ∈ s.powerset, wedgeSign t (s \ t) *
      kahlerForm G t * a (s \ t)) =
    ∑ t ∈ s.powerset, wedgeSign t (s \ t) * kahlerForm G t *
      ((-1 : ℂ) ^ (s \ t).card * a (s \ t))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t.card = 2
  · have hc := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
    rw [← hc, h, pow_add]
    norm_num
    ring
  · simp [kahlerForm, h]

private theorem parity_hodgeStar {n : ℕ} (G : MetricMatrix n) (a : Coeff n) :
    parity (hodgeStar G a) = hodgeStar G (parity a) := by
  funext s
  let t := Finset.univ \ s
  let c : ℂ := wedgeSign t s * (Real.sqrt G.det : ℂ)
  change (-1 : ℂ) ^ s.card * (c * ∑ r, (minorDet G⁻¹ t r : ℂ) * a r) =
    c * ∑ r, (minorDet G⁻¹ t r : ℂ) * ((-1 : ℂ) ^ r.card * a r)
  have hcard : t.card + s.card = n + n := by
    dsimp [t]
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin]
  have hsign : (-1 : ℂ) ^ t.card = (-1) ^ s.card := by
    apply mul_right_cancel₀ (pow_ne_zero s.card (by norm_num : (-1 : ℂ) ≠ 0))
    rw [← pow_add, hcard, pow_add, ← mul_pow, ← mul_pow]
    norm_num
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.card = t.card
  · rw [h, hsign]
    ring
  · simp [minorDet, h]

private theorem parity_add {n : ℕ} (a b : Coeff n) :
    parity (a + b) = parity a + parity b := by
  funext s
  exact mul_add _ _ _

private theorem parity_neg {n : ℕ} (a : Coeff n) : parity (-a) = -parity a := by
  funext s
  exact mul_neg _ _

private theorem parity_sub {n : ℕ} (a b : Coeff n) :
    parity (a - b) = parity a - parity b := by
  funext s
  exact mul_sub _ _ _

private theorem parity_smul {n : ℕ} (c : ℂ) (a : Coeff n) :
    parity (c • a) = c • parity a := by
  funext s
  exact mul_left_comm _ _ _

private theorem parity_pullComplexStructure {n : ℕ} (c : ℝ) (a : Coeff n) :
    parity (pullComplexStructure c a) = pullComplexStructure c (parity a) :=
  (pullback_parity _ _).symm

private theorem parity_localDolbeault {n : ℕ} (s : ℂ) (a : Model n → Coeff n)
    (x : Model n) :
    parity (localDolbeault s a x) = -localDolbeault s (fun y => parity (a y)) x := by
  simp only [localDolbeault, parity_smul, parity_add, parity_pullComplexStructure,
    parity_exteriorD, map_neg, smul_neg, ← neg_add]

private theorem hodgeStar_neg {n : ℕ} (G : MetricMatrix n) (a : Coeff n) :
    hodgeStar G (-a) = -hodgeStar G a := by
  funext s
  simp [hodgeStar, mul_neg, Finset.sum_neg_distrib]

private theorem parity_localCodifferential {n : ℕ} (G : Model n → MetricMatrix n)
    (a : Model n → Coeff n) (x : Model n) :
    parity (localCodifferential G a x) = -localCodifferential G (fun y => parity (a y)) x := by
  simp only [localCodifferential, parity_neg, parity_hodgeStar, parity_exteriorD, hodgeStar_neg]

private theorem parity_localDolbeaultAdjoint {n : ℕ} (s : ℂ) (G : Model n → MetricMatrix n)
    (a : Model n → Coeff n) (x : Model n) :
    parity (localDolbeaultAdjoint s G a x) =
      -localDolbeaultAdjoint s G (fun y => parity (a y)) x := by
  simp only [localDolbeaultAdjoint, parity_smul, parity_sub, parity_pullComplexStructure,
    parity_localCodifferential, map_neg, smul_neg]
  simp only [smul_neg, ← smul_neg (1 / 2 : ℂ), neg_sub, sub_neg_eq_add]
  congr 1
  abel

section Global

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]

private theorem transition_mem_targets {e f : Charts n M} {x : Model n}
    (hx : x ∈ (transition e f).source) :
    x ∈ e.val.target ∧ transition e f x ∈ f.val.target := by
  have h := (transition e f).map_source hx
  simp only [transition, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff] at hx
  simp only [transition, OpenPartialHomeomorph.trans_target, Set.mem_inter_iff] at h
  exact ⟨hx.1, h.1⟩

private theorem forms_ext_target {a b : Forms (n := n) M}
    (h : ∀ e x, x ∈ e.val.target → a.val e x = b.val e x) : a = b := by
  apply Subtype.ext
  funext e x
  by_cases hx : x ∈ e.val.target
  · exact h e x hx
  · exact (a.property.2.1 e x hx).trans (b.property.2.1 e x hx).symm

private noncomputable def coefficientFamily (F : Charts n M → (Model n → Coeff n) → Model n → Coeff n)
    (a : Forms (n := n) M) : ChartForms n M := by
  classical
  exact fun e x => if x ∈ e.val.target then F e (a.val e) x else 0

private theorem coefficientFamily_apply (F : Charts n M → (Model n → Coeff n) →
    Model n → Coeff n) (a : Forms (n := n) M) (e : Charts n M) (x : Model n)
    (hx : x ∈ e.val.target) : coefficientFamily F a e x = F e (a.val e) x := by
  simp [coefficientFamily, hx]

private theorem coefficientFamily_mem (F : Charts n M → (Model n → Coeff n) →
    Model n → Coeff n) (a : Forms (n := n) M)
    (hs : ∀ e s, ContDiffOn ℝ ∞ (fun x => F e (a.val e) x s) e.val.target)
    (hc : ∀ e f x, x ∈ (transition e f).source →
      F e (a.val e) x = pullback (derivativeMatrix (transition e f) x)
        (F f (a.val f) (transition e f x))) :
    coefficientFamily F a ∈ Forms (n := n) M := by
  refine ⟨?_, ?_, ?_⟩
  · intro e s
    exact (hs e s).congr (fun x hx => congrFun (coefficientFamily_apply F a e x hx) s)
  · intro e x hx
    simp [coefficientFamily, hx]
  · intro e f x hx
    obtain ⟨he, hf⟩ := transition_mem_targets hx
    rw [coefficientFamily_apply F a e x he, coefficientFamily_apply F a f _ hf]
    exact hc e f x hx

private noncomputable def parityEnd : FormEnd (n := n) M where
  toFun a := ⟨fun e x => parity (a.val e x),
    fun e s => contDiffOn_const.mul (a.property.1 e s),
    fun e x hx => by
      change parity (a.val e x) = 0
      rw [a.property.2.1 e x hx]
      funext s
      simp [parity],
    fun e f x hx => by
      rw [pullback_parity, ← a.property.2.2 e f x hx]⟩
  map_add' a b := by
    apply Subtype.ext
    funext e x s
    exact mul_add _ _ _
  map_smul' c a := by
    apply Subtype.ext
    funext e x s
    exact mul_left_comm _ _ _

private theorem grading_square {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.grading = 1 := by
  apply LinearMap.ext
  intro a
  apply forms_ext_target
  intro e x hx
  change (A.grading (A.grading a)).val e x = a.val e x
  rw [A.grading_apply _ e x hx, A.grading_apply _ e x hx, parity_sq]

private theorem grading_val {g : KahlerMetric (n := n) M} (A : Operators g)
    (a : Forms (n := n) M) (e : Charts n M) :
    (A.grading a).val e = fun x => parity (a.val e x) := by
  funext x
  by_cases hx : x ∈ e.val.target
  · exact A.grading_apply _ _ _ hx
  · rw [(A.grading a).property.2.1 e x hx, a.property.2.1 e x hx]
    funext s
    simp [parity]

private theorem grade_even {g : KahlerMetric (n := n) M} (A : Operators g)
    (T : FormEnd (n := n) M)
    (F : Charts n M → (Model n → Coeff n) → Model n → Coeff n)
    (hf : ∀ a e x, x ∈ e.val.target → (T a).val e x = F e (a.val e) x)
    (hF : ∀ e a x, parity (F e a x) = F e (fun y => parity (a y)) x) :
    A.grading * T = T * A.grading := by
  apply LinearMap.ext
  intro a
  apply forms_ext_target
  intro e x hx
  change (A.grading (T a)).val e x = (T (A.grading a)).val e x
  rw [grading_val]
  change parity ((T a).val e x) = (T (A.grading a)).val e x
  rw [hf a e x hx, hf (A.grading a) e x hx, grading_val, hF]

private theorem grade_odd {g : KahlerMetric (n := n) M} (A : Operators g)
    (T : FormEnd (n := n) M)
    (F : Charts n M → (Model n → Coeff n) → Model n → Coeff n)
    (hf : ∀ a e x, x ∈ e.val.target → (T a).val e x = F e (a.val e) x)
    (hF : ∀ e a x, parity (F e a x) = -F e (fun y => parity (a y)) x) :
    A.grading * T = -(T * A.grading) := by
  apply LinearMap.ext
  intro a
  apply forms_ext_target
  intro e x hx
  change (A.grading (T a)).val e x = -(T (A.grading a)).val e x
  rw [grading_val]
  change parity ((T a).val e x) = -(T (A.grading a)).val e x
  rw [hf a e x hx, hf (A.grading a) e x hx, grading_val, hF]

private theorem lefschetz_even {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.lefschetz = A.lefschetz * A.grading :=
  grade_even A A.lefschetz (fun e a x => wedge (kahlerForm (g.matrix e x)) (a x))
    A.lefschetz_apply (fun e a x => parity_wedgeKahler _ _)

private theorem dualLefschetz_even {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.dualLefschetz = A.dualLefschetz * A.grading := by
  apply grade_even A A.dualLefschetz
    (fun e a x => parity (hodgeStar (g.matrix e x)
      (wedge (kahlerForm (g.matrix e x)) (hodgeStar (g.matrix e x) (a x)))))
    A.dualLefschetz_apply
  intro e a x
  congr 1
  rw [parity_hodgeStar, parity_wedgeKahler, parity_hodgeStar]

private theorem dolbeault_odd {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.dolbeault = -(A.dolbeault * A.grading) :=
  grade_odd A A.dolbeault (fun _ => localDolbeault 1) A.partial_apply (fun e a x => parity_localDolbeault _ _ _)

private theorem partialBar_odd {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.partialBar = -(A.partialBar * A.grading) :=
  grade_odd A A.partialBar (fun _ => localDolbeault (-1)) A.partialBar_apply (fun e a x => parity_localDolbeault _ _ _)

private theorem partialAdjoint_odd {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.partialAdjoint = -(A.partialAdjoint * A.grading) :=
  grade_odd A A.partialAdjoint (fun e => localDolbeaultAdjoint 1 (g.matrix e)) A.partialAdjoint_apply
    (fun e a x => parity_localDolbeaultAdjoint _ _ _ _)

private theorem partialBarAdjoint_odd {g : KahlerMetric (n := n) M} (A : Operators g) :
    A.grading * A.partialBarAdjoint = -(A.partialBarAdjoint * A.grading) :=
  grade_odd A A.partialBarAdjoint (fun e => localDolbeaultAdjoint (-1) (g.matrix e)) A.partialBarAdjoint_apply
    (fun e a x => parity_localDolbeaultAdjoint _ _ _ _)

private theorem transition_contDiff [IsManifold 𝓘(ℂ, Model n) ∞ M] (e f : Charts n M) :
    ContDiffOn ℂ ∞ (transition e f) (transition e f).source := by
  have h : transition e f ∈ contDiffGroupoid ∞ 𝓘(ℂ, Model n) :=
    HasGroupoid.compatible e.property f.property
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
  simpa using h.1

end Global

section RingIdentities

variable {E : Type*} [Ring E] [Algebra ℂ E]

private def commutator (x y : E) : E := x * y - y * x
private def anticommutator (x y : E) : E := x * y + y * x

private theorem commutator_swap (x y : E) :
    commutator y x = -commutator x y := by
  unfold commutator
  abel

private theorem commutator_self (x : E) : commutator x x = 0 := sub_self _

private theorem commutator_smul (x y : E) (c : ℂ) :
    commutator x (c • y) = c • commutator x y := by
  simp only [commutator, smul_sub, mul_smul_comm, smul_mul_assoc]

private theorem commutator_zero (x : E) : commutator x 0 = 0 := by
  simp [commutator]

private theorem anticommutator_swap (x y : E) :
    anticommutator y x = anticommutator x y := add_comm _ _

private theorem anticommutator_smul (x y : E) (c : ℂ) :
    anticommutator x (c • y) = c • anticommutator x y := by
  simp only [anticommutator, smul_add, mul_smul_comm, smul_mul_assoc]

private theorem anticommutator_smul_left (x y : E) (c : ℂ) :
    anticommutator (c • x) y = c • anticommutator x y := by
  simp only [anticommutator, smul_add, mul_smul_comm, smul_mul_assoc]

private theorem anticommutator_zero (x : E) : anticommutator x 0 = 0 := by
  simp [anticommutator]

private theorem anticommutator_zero_left (x : E) : anticommutator 0 x = 0 := by
  simp [anticommutator]

private theorem commutator_anticommutator (x y z : E) :
    commutator x (anticommutator y z) =
      anticommutator (commutator x y) z + anticommutator y (commutator x z) := by
  unfold commutator anticommutator
  noncomm_ring

private theorem commutator_commutator (x y z : E) :
    commutator (commutator x y) z =
      commutator x (commutator y z) - commutator y (commutator x z) := by
  unfold commutator
  noncomm_ring

private theorem commutator_anticommutator_left (x y : E) (hy : y * y = 0) :
    commutator (anticommutator x y) y = 0 := by
  simp only [commutator, anticommutator, add_mul, mul_add, mul_assoc, hy, mul_zero, zero_add]
  rw [← mul_assoc y y x, hy, zero_mul, add_zero, sub_self]

private theorem commutator_of_anticommutator_self (x y : E)
    (hy : anticommutator y y = 0) : commutator (anticommutator x y) y = 0 := by
  apply commutator_anticommutator_left
  change y * y + y * y = 0 at hy
  rw [← two_smul ℂ, smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)] at hy
  exact hy

private theorem commutator_neg_smul (x y : E) :
    commutator x ((-Complex.I) • y) = (-Complex.I) • commutator x y :=
  commutator_smul x y _

private structure KahlerRelations (L K P Q U V : E) : Prop where
  hl : commutator (commutator L K) L = (2 : ℂ) • L
  hk : commutator (commutator L K) K = (-2 : ℂ) • K
  lp : commutator L P = 0
  lq : commutator L Q = 0
  ku : commutator K U = 0
  kv : commutator K V = 0
  kp : commutator K P = Complex.I • V
  kq : commutator K Q = (-Complex.I) • U
  lu : commutator L U = Complex.I • Q
  lv : commutator L V = (-Complex.I) • P
  pp : anticommutator P P = 0
  pq : anticommutator P Q = 0
  qq : anticommutator Q Q = 0

private theorem KahlerRelations.pv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator P V = 0 := by
  have he := commutator_anticommutator K P P
  rw [h.pp, commutator_zero, h.kp, anticommutator_smul_left, anticommutator_smul,
    anticommutator_swap P V, ← smul_add, ← two_smul ℂ] at he
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
    ((smul_eq_zero_iff_right Complex.I_ne_zero).mp he.symm)

private theorem KahlerRelations.qu {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator Q U = 0 := by
  have he := commutator_anticommutator K Q Q
  rw [h.qq, commutator_zero, h.kq, anticommutator_smul_left, anticommutator_smul,
    anticommutator_swap Q U, ← smul_add, ← two_smul ℂ] at he
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
    ((smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)).mp he.symm)

private theorem KahlerRelations.qv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator Q V = anticommutator P U := by
  have he := commutator_anticommutator K P Q
  rw [h.pq, commutator_zero, h.kp, h.kq, anticommutator_smul_left, anticommutator_smul,
    anticommutator_swap Q V, neg_smul, ← sub_eq_add_neg, ← smul_sub] at he
  exact sub_eq_zero.mp ((smul_eq_zero_iff_right Complex.I_ne_zero).mp he.symm)

private theorem KahlerRelations.uu {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator U U = 0 := by
  have he := commutator_anticommutator K Q U
  rw [h.qu, commutator_zero, h.kq, h.ku, anticommutator_zero, add_zero,
    anticommutator_smul_left] at he
  exact (smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)).mp he.symm

private theorem KahlerRelations.vv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator V V = 0 := by
  have he := commutator_anticommutator K P V
  rw [h.pv, commutator_zero, h.kp, h.kv, anticommutator_zero, add_zero,
    anticommutator_smul_left] at he
  exact (smul_eq_zero_iff_right Complex.I_ne_zero).mp he.symm

private theorem KahlerRelations.uv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator U V = 0 := by
  have he₁ := commutator_anticommutator K P U
  have he₂ := commutator_anticommutator K Q V
  rw [h.kp, h.ku, anticommutator_zero, add_zero, anticommutator_smul_left,
    anticommutator_swap U V] at he₁
  rw [h.qv, h.kq, h.kv, anticommutator_zero, add_zero, anticommutator_smul_left,
    neg_smul, he₁, eq_neg_iff_add_eq_zero, ← smul_add, ← two_smul ℂ] at he₂
  exact (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
    ((smul_eq_zero_iff_right Complex.I_ne_zero).mp he₂)

private theorem KahlerRelations.hp {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (commutator L K) P = P := by
  rw [commutator_commutator, h.kp, h.lp, commutator_zero, sub_zero, commutator_smul, h.lv,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private theorem KahlerRelations.hq {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (commutator L K) Q = Q := by
  rw [commutator_commutator, h.kq, h.lq, commutator_zero, sub_zero, commutator_smul, h.lu,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem KahlerRelations.hu {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (commutator L K) U = -U := by
  rw [commutator_commutator, h.ku, h.lu, commutator_zero, zero_sub, commutator_smul, h.kq,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private theorem KahlerRelations.hv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (commutator L K) V = -V := by
  rw [commutator_commutator, h.kv, h.lv, commutator_zero, zero_sub, commutator_smul, h.kp,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem KahlerRelations.ld {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator L (anticommutator P U) = 0 := by
  rw [commutator_anticommutator, h.lp, h.lu, anticommutator_zero_left, zero_add,
    anticommutator_smul, h.pq, smul_zero]

private theorem KahlerRelations.kd {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator K (anticommutator P U) = 0 := by
  rw [commutator_anticommutator, h.kp, h.ku, anticommutator_zero, add_zero,
    anticommutator_smul_left, anticommutator_swap U V, h.uv, smul_zero]

private theorem KahlerRelations.hd {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (commutator L K) (anticommutator P U) = 0 := by
  rw [commutator_commutator, h.ld, h.kd, commutator_zero, commutator_zero, sub_zero]

private theorem KahlerRelations.dp {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (anticommutator P U) P = 0 := by
  rw [anticommutator_swap U P]
  exact commutator_of_anticommutator_self U P h.pp

private theorem KahlerRelations.dq {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (anticommutator P U) Q = 0 := by
  rw [← h.qv, anticommutator_swap V Q]
  exact commutator_of_anticommutator_self V Q h.qq

private theorem KahlerRelations.du {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (anticommutator P U) U = 0 :=
  commutator_of_anticommutator_self P U h.uu

private theorem KahlerRelations.dv {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    commutator (anticommutator P U) V = 0 := by
  rw [← h.qv]
  exact commutator_of_anticommutator_self Q V h.vv

end RingIdentities

section Algebra

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  {g : KahlerMetric (n := n) M}

private noncomputable def oddMultiplier {E : Type*} [Ring E] [Algebra ℂ E] (t : E) :
    E →ₗ[ℂ] E :=
  let μ : E →ₗ[ℂ] E →ₗ[ℂ] E := LinearMap.mul ℂ E
  (1 / 2 : ℂ) • ((LinearMap.id : E →ₗ[ℂ] E) - (μ.flip t).comp (μ t))

private noncomputable def bracketMultiplier {E : Type*} [Ring E] [Algebra ℂ E] (t : E) :
    E →ₗ[ℂ] E →ₗ[ℂ] E :=
  let μ : E →ₗ[ℂ] E →ₗ[ℂ] E := LinearMap.mul ℂ E
  let o := oddMultiplier t
  μ - μ.flip + (2 : ℂ) • μ.flip.compl₁₂ o o

private noncomputable def oddLinear (A : Operators g) :
    FormEnd (n := n) M →ₗ[ℂ] FormEnd (n := n) M := oddMultiplier A.grading

private theorem oddLinear_apply (A : Operators g) (X : FormEnd (n := n) M) :
    oddLinear A X = oddPart A X := rfl

private noncomputable def bracketLinear (A : Operators g) :
    FormEnd (n := n) M →ₗ[ℂ] FormEnd (n := n) M →ₗ[ℂ] FormEnd (n := n) M :=
  bracketMultiplier A.grading

private theorem bracketLinear_apply (A : Operators g) (X Y : FormEnd (n := n) M) :
    bracketLinear A X Y = superBracket A X Y := rfl

-- The order is L, Λ, [L, Λ], Δ, ∂, ∂̄, ∂*, ∂̄*.
private noncomputable def generators (A : Operators g) : Fin 8 → FormEnd (n := n) M :=
  ![A.lefschetz, A.dualLefschetz,
    commutator A.lefschetz A.dualLefschetz,
    anticommutator A.dolbeault A.partialAdjoint,
    A.dolbeault, A.partialBar, A.partialAdjoint, A.partialBarAdjoint]

private abbrev Coordinates := Fin 8 → ℂ

private noncomputable def oddTable (i : Fin 8) : Coordinates :=
  if 4 ≤ i.val then Pi.single i 1 else 0

private noncomputable def bracketTable : Fin 8 → Fin 8 → Coordinates :=
  ![![0, Pi.single 2 1, Pi.single 0 (-2), 0, 0, 0, Pi.single 5 Complex.I,
        Pi.single 4 (-Complex.I)],
    ![Pi.single 2 (-1), 0, Pi.single 1 2, 0, Pi.single 7 Complex.I,
        Pi.single 6 (-Complex.I), 0, 0],
    ![Pi.single 0 2, Pi.single 1 (-2), 0, 0, Pi.single 4 1, Pi.single 5 1,
        Pi.single 6 (-1), Pi.single 7 (-1)],
    ![0, 0, 0, 0, 0, 0, 0, 0],
    ![0, Pi.single 7 (-Complex.I), Pi.single 4 (-1), 0, 0, 0, Pi.single 3 1, 0],
    ![0, Pi.single 6 Complex.I, Pi.single 5 (-1), 0, 0, 0, 0, Pi.single 3 1],
    ![Pi.single 5 (-Complex.I), 0, Pi.single 6 1, 0, Pi.single 3 1, 0, 0, 0],
    ![Pi.single 4 Complex.I, 0, Pi.single 7 1, 0, 0, Pi.single 3 1, 0, 0]]

private noncomputable def modelOdd : Coordinates →ₗ[ℂ] Coordinates :=
  Fintype.linearCombination ℂ oddTable

private noncomputable def modelBracket : Coordinates →ₗ[ℂ] Coordinates →ₗ[ℂ] Coordinates :=
  Fintype.linearCombination ℂ (fun i => Fintype.linearCombination ℂ (bracketTable i))

private noncomputable def realize (A : Operators g) : Coordinates →ₗ[ℂ] FormEnd (n := n) M :=
  Fintype.linearCombination ℂ (generators A)

private theorem realize_apply (A : Operators g) (x : Coordinates) :
    realize A x = ∑ i, x i • generators A i :=
  Fintype.linearCombination_apply _ _ _

private theorem realize_single (A : Operators g) (i : Fin 8) (c : ℂ) :
    realize A (Pi.single i c) = c • generators A i :=
  Fintype.linearCombination_apply_single _ _ _ _

private structure HasTable (A : Operators g) : Prop where
  odd : ∀ i, oddPart A (generators A i) = realize A (oddTable i)
  bracket : ∀ i j, superBracket A (generators A i) (generators A j) =
    realize A (bracketTable i j)

private theorem realize_odd (A : Operators g) (h : HasTable A) (x : Coordinates) :
    realize A (modelOdd x) = oddPart A (realize A x) := by
  simp only [modelOdd, Fintype.linearCombination_apply, map_sum, map_smul,
    ← oddLinear_apply, realize_apply A x]
  simp only [oddLinear_apply, h.odd]

private theorem realize_bracket (A : Operators g) (h : HasTable A) (x y : Coordinates) :
    realize A (modelBracket x y) = superBracket A (realize A x) (realize A y) := by
  simp only [modelBracket, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, ← bracketLinear_apply, realize_apply A x, realize_apply A y,
    map_sum, map_smul, LinearMap.map_sum₂, LinearMap.map_smul₂]
  simp only [bracketLinear_apply, h.bracket]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun i _ => by rw [mul_comm]))

private theorem generators_mem (A : Operators g) (h : HasTable A)
    (S : Submodule ℂ (FormEnd (n := n) M))
    (hS : ContainsGenerators A S ∧ ClosedUnderOperations A S) (i : Fin 8) :
    generators A i ∈ S := by
  rcases hS with ⟨⟨hp, hq, hu, hv, hl, hk⟩, -, hc⟩
  have hh := hc A.lefschetz hl A.dualLefschetz hk
  have hd := hc A.dolbeault hp A.partialAdjoint hu
  change superBracket A (generators A 0) (generators A 1) ∈ S at hh
  change superBracket A (generators A 4) (generators A 6) ∈ S at hd
  rw [h.bracket 0 1] at hh
  rw [h.bracket 4 6] at hd
  change realize A (Pi.single 2 1) ∈ S at hh
  change realize A (Pi.single 3 1) ∈ S at hd
  rw [realize_single, one_smul] at hh hd
  fin_cases i <;> assumption

private theorem range_realize (A : Operators g) (h : HasTable A) :
    (realize A).range = SUSY A := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sInf.mpr (fun S hS => ?_)
    rw [realize_apply]
    exact Submodule.sum_mem S (fun i _ => S.smul_mem _ (generators_mem A h S hS i))
  · refine sInf_le ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨Pi.single 4 1, by rw [realize_single, one_smul]; rfl⟩
      · exact ⟨Pi.single 5 1, by rw [realize_single, one_smul]; rfl⟩
      · exact ⟨Pi.single 6 1, by rw [realize_single, one_smul]; rfl⟩
      · exact ⟨Pi.single 7 1, by rw [realize_single, one_smul]; rfl⟩
      · exact ⟨Pi.single 0 1, by rw [realize_single, one_smul]; rfl⟩
      · exact ⟨Pi.single 1 1, by rw [realize_single, one_smul]; rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨modelOdd x, realize_odd A h x⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨modelBracket x y, realize_bracket A h x y⟩

private noncomputable def toSUSY (A : Operators g) (h : HasTable A)
    (inj : Function.Injective (realize A)) : Coordinates ≃ₗ[ℂ] SUSY A :=
  (LinearEquiv.ofInjective (realize A) inj).trans
    (LinearEquiv.ofEq _ _ (range_realize A h))

private theorem toSUSY_apply (A : Operators g) (h : HasTable A)
    (inj : Function.Injective (realize A)) (x : Coordinates) :
    (toSUSY A h inj x).val = realize A x := rfl

private theorem toSUSY_bracket (A : Operators g) (h : HasTable A)
    (inj : Function.Injective (realize A)) (x y : Coordinates) :
    toSUSY A h inj (modelBracket x y) =
      susyBracket A (toSUSY A h inj x) (toSUSY A h inj y) :=
  Subtype.ext (realize_bracket A h x y)

private theorem toSUSY_odd (A : Operators g) (h : HasTable A)
    (inj : Function.Injective (realize A)) (x : Coordinates) :
    toSUSY A h inj (modelOdd x) = susyOddPart A (toSUSY A h inj x) :=
  Subtype.ext (realize_odd A h x)

private theorem modelOdd_apply (x : Coordinates) (i : Fin 8) :
    modelOdd x i = if 4 ≤ i.val then x i else 0 := by
  classical
  change (Fintype.linearCombination ℂ oddTable x) i = _
  rw [Fintype.linearCombination_apply, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [oddTable]
    split <;> simp [*]
  · intro j _ hj
    by_cases hj' : 4 ≤ j.val <;> simp [oddTable, hj', Pi.single_apply, hj, Ne.symm hj]
  · simp

private theorem modelBracket_basis (i j : Fin 8) (a b : ℂ) :
    modelBracket (Pi.single i a) (Pi.single j b) = a • b • bracketTable i j := by
  simp only [modelBracket, Fintype.linearCombination_apply_single, LinearMap.smul_apply]

private theorem modelBracket_single_right (x : Coordinates) (j : Fin 8) :
    modelBracket x (Pi.single j 1) = ∑ i, x i • bracketTable i j := by
  change Fintype.linearCombination ℂ (fun i => Fintype.linearCombination ℂ (bracketTable i))
    x (Pi.single j 1) = _
  rw [Fintype.linearCombination_apply]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Fintype.linearCombination_apply_single,
    one_smul]

private theorem sum_fin8 {E : Type*} [AddCommMonoid E] (f : Fin 8 → E) :
    (∑ i, f i) = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

-- The odd generators pair to Δ. Bracketing twice pairs each of L, Λ, H to Δ.
private theorem realize_injective (A : Operators g) (h : HasTable A)
    (hD : generators A 3 ≠ 0) : Function.Injective (realize A) := by
  intro a b hab
  apply sub_eq_zero.mp
  have hx : realize A (a - b) = 0 := by rw [map_sub, hab, sub_self]
  generalize a - b = x at hx ⊢
  have killRight (y : Coordinates) (hy : realize A y = 0) (i : Fin 8) :
      realize A (modelBracket y (Pi.single i 1)) = 0 := by
    rw [realize_bracket A h, hy, ← bracketLinear_apply, map_zero, LinearMap.zero_apply]
  have ho : realize A (modelOdd x) = 0 := by
    rw [realize_odd A h, hx, ← oddLinear_apply, map_zero]
  have oddTest (i : Fin 8) := killRight _ ho i
  simp only [modelBracket_single_right, map_sum, map_smul, sum_fin8, modelOdd_apply] at oddTest
  have h4 : x 4 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [bracketTable, realize_single] using oddTest 6)
  have h5 : x 5 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [bracketTable, realize_single] using oddTest 7)
  have h6 : x 6 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [bracketTable, realize_single] using oddTest 4)
  have h7 : x 7 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [bracketTable, realize_single] using oddTest 5)
  have evenTest (i j : Fin 8) := killRight _ (killRight x hx i) j
  simp only [modelBracket_single_right x, LinearMap.map_sum₂, LinearMap.map_smul₂,
    map_sum, map_smul, sum_fin8] at evenTest
  have h0' : (x 0 * -Complex.I) • generators A 3 = 0 := by
    simpa [bracketTable, modelBracket_basis, realize_single, smul_smul, h4, h5, h6, h7]
      using evenTest 7 6
  have h1' : (x 1 * Complex.I) • generators A 3 = 0 := by
    simpa [bracketTable, modelBracket_basis, realize_single, smul_smul, h4, h5, h6, h7]
      using evenTest 4 5
  have h2 : x 2 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [bracketTable, modelBracket_basis, realize_single, h4, h5, h6, h7]
      using evenTest 4 6)
  have h0 : x 0 = 0 := (mul_eq_zero.mp ((smul_eq_zero_iff_left hD).mp h0')).resolve_right
    (neg_ne_zero.mpr Complex.I_ne_zero)
  have h1 : x 1 = 0 := (mul_eq_zero.mp ((smul_eq_zero_iff_left hD).mp h1')).resolve_right
    Complex.I_ne_zero
  have h3 : x 3 = 0 := (smul_eq_zero_iff_left hD).mp (by
    simpa [realize_apply, sum_fin8, h0, h1, h2, h4, h5, h6, h7] using hx)
  funext i
  fin_cases i <;> assumption

end Algebra


section Table

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  {g : KahlerMetric (n := n) M}

private theorem even_mul {E : Type*} [Ring E] (t x y : E)
    (hx : t * x = x * t) (hy : t * y = y * t) :
    t * (x * y) = (x * y) * t := by
  rw [← mul_assoc t, hx, mul_assoc, hy, ← mul_assoc]

private theorem odd_mul {E : Type*} [Ring E] (t x y : E)
    (hx : t * x = -(x * t)) (hy : t * y = -(y * t)) :
    t * (x * y) = (x * y) * t := by
  rw [← mul_assoc t, hx, neg_mul, mul_assoc, hy, mul_neg, neg_neg, ← mul_assoc]

private theorem half_even {E : Type*} [Ring E] [Algebra ℂ E] (t x : E) (ht : t * t = 1)
    (hx : t * x = x * t) : (1 / 2 : ℂ) • (x - t * x * t) = 0 := by
  rw [hx, mul_assoc, ht, mul_one, sub_self, smul_zero]

private theorem half_odd {E : Type*} [Ring E] [Algebra ℂ E] (t x : E) (ht : t * t = 1)
    (hx : t * x = -(x * t)) : (1 / 2 : ℂ) • (x - t * x * t) = x := by
  rw [hx, neg_mul, mul_assoc, ht, mul_one, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

private theorem bracket_even_left (A : Operators g) (x y : FormEnd (n := n) M)
    (hx : oddPart A x = 0) : superBracket A x y = commutator x y := by
  simp [superBracket, commutator, hx]

private theorem bracket_even_right (A : Operators g) (x y : FormEnd (n := n) M)
    (hy : oddPart A y = 0) : superBracket A x y = commutator x y := by
  simp [superBracket, commutator, hy]

private theorem bracket_odd_odd (A : Operators g) (x y : FormEnd (n := n) M)
    (hx : oddPart A x = x) (hy : oddPart A y = y) :
    superBracket A x y = anticommutator x y := by
  rw [superBracket, hx, hy, anticommutator, two_smul ℂ]
  abel

private theorem commutator_neg_swap {E : Type*} [Ring E] [Algebra ℂ E] {x y z : E}
    (h : commutator x y = z) : commutator y x = -z := by
  rw [commutator_swap x y, h]

private theorem commutes_sub {E : Type*} [Ring E] (t x y : E)
    (hx : t * x = x * t) (hy : t * y = y * t) :
    t * (x - y) = (x - y) * t := by
  rw [mul_sub, sub_mul, hx, hy]

private theorem commutes_add {E : Type*} [Ring E] (t x y : E)
    (hx : t * x = x * t) (hy : t * y = y * t) :
    t * (x + y) = (x + y) * t := by
  rw [mul_add, add_mul, hx, hy]

private theorem commutator_zero_swap {E : Type*} [Ring E] [Algebra ℂ E] {x y : E}
    (h : commutator x y = 0) : commutator y x = 0 := by
  rw [commutator_swap x y, h, neg_zero]

private theorem neg_scalar {E : Type*} [Ring E] [Algebra ℂ E] (c : ℂ) (x : E) :
    -(c • x) = (-c) • x := (neg_smul c x).symm

private theorem minus_one_scalar {E : Type*} [Ring E] [Algebra ℂ E] (x : E) :
    (-1 : ℂ) • x = -x := neg_one_smul ℂ x

set_option maxHeartbeats 1600000 in
private theorem hasTable_of_relations (A : Operators g)
    (h : KahlerRelations A.lefschetz A.dualLefschetz
      A.dolbeault A.partialBar A.partialAdjoint A.partialBarAdjoint) : HasTable A := by
  let L := A.lefschetz
  let K := A.dualLefschetz
  let P := A.dolbeault
  let Q := A.partialBar
  let U := A.partialAdjoint
  let V := A.partialBarAdjoint
  let H := commutator L K
  let D := anticommutator P U
  let t := A.grading
  change KahlerRelations L K P Q U V at h
  have hL : t * L = L * t := lefschetz_even A
  have hK : t * K = K * t := dualLefschetz_even A
  have hP : t * P = -(P * t) := dolbeault_odd A
  have hQ : t * Q = -(Q * t) := partialBar_odd A
  have hU : t * U = -(U * t) := partialAdjoint_odd A
  have hV : t * V = -(V * t) := partialBarAdjoint_odd A
  have hH : t * H = H * t := by
    change t * (L * K - K * L) = (L * K - K * L) * t
    exact commutes_sub t _ _ (even_mul t L K hL hK) (even_mul t K L hK hL)
  have hD : t * D = D * t := by
    change t * (P * U + U * P) = (P * U + U * P) * t
    exact commutes_add t _ _ (odd_mul t P U hP hU) (odd_mul t U P hU hP)
  have ht : t * t = 1 := grading_square A
  have oL : oddPart A L = 0 := half_even t L ht hL
  have oK : oddPart A K = 0 := half_even t K ht hK
  have oH : oddPart A H = 0 := half_even t H ht hH
  have oD : oddPart A D = 0 := half_even t D ht hD
  have oP : oddPart A P = P := half_odd t P ht hP
  have oQ : oddPart A Q = Q := half_odd t Q ht hQ
  have oU : oddPart A U = U := half_odd t U ht hU
  have oV : oddPart A V = V := half_odd t V ht hV
  have B : generators A = ![L, K, H, D, P, Q, U, V] := rfl
  constructor
  · intro i
    fin_cases i <;> simp [B, oddTable, realize_single, oL, oK, oH, oD, oP, oQ, oU, oV]
  · intro i j
    fin_cases i <;> fin_cases j
    · change superBracket A L L = realize A 0
      rw [bracket_even_left A L L oL, map_zero]
      exact commutator_self L
    · change superBracket A L K = realize A (Pi.single 2 1)
      rw [bracket_even_left A L K oL, realize_single]
      change commutator L K = (1 : ℂ) • H
      simp only [one_smul]; rfl
    · change superBracket A L H = realize A (Pi.single 0 (-2))
      rw [bracket_even_left A L H oL, realize_single]
      change commutator L H = (-2 : ℂ) • L
      rw [commutator_neg_swap h.hl]
      exact neg_scalar (2 : ℂ) L
    · change superBracket A L D = realize A 0
      rw [bracket_even_left A L D oL, map_zero]
      exact h.ld
    · change superBracket A L P = realize A 0
      rw [bracket_even_left A L P oL, map_zero]
      exact h.lp
    · change superBracket A L Q = realize A 0
      rw [bracket_even_left A L Q oL, map_zero]
      exact h.lq
    · change superBracket A L U = realize A (Pi.single 5 Complex.I)
      rw [bracket_even_left A L U oL, realize_single]
      change commutator L U = (Complex.I : ℂ) • Q
      simpa only [one_smul, minus_one_scalar] using h.lu
    · change superBracket A L V = realize A (Pi.single 4 (-Complex.I))
      rw [bracket_even_left A L V oL, realize_single]
      change commutator L V = (-Complex.I : ℂ) • P
      simpa only [one_smul, minus_one_scalar] using h.lv
    · change superBracket A K L = realize A (Pi.single 2 (-1))
      rw [bracket_even_left A K L oK, realize_single]
      change commutator K L = (-1 : ℂ) • H
      exact (commutator_swap L K).trans (minus_one_scalar H).symm
    · change superBracket A K K = realize A 0
      rw [bracket_even_left A K K oK, map_zero]
      exact commutator_self K
    · change superBracket A K H = realize A (Pi.single 1 2)
      rw [bracket_even_left A K H oK, realize_single]
      change commutator K H = (2 : ℂ) • K
      rw [commutator_neg_swap h.hk]
      exact (neg_scalar (- (2 : ℂ)) K).trans (congrArg (fun c : ℂ => c • K) (neg_neg _))
    · change superBracket A K D = realize A 0
      rw [bracket_even_left A K D oK, map_zero]
      exact h.kd
    · change superBracket A K P = realize A (Pi.single 7 Complex.I)
      rw [bracket_even_left A K P oK, realize_single]
      change commutator K P = (Complex.I : ℂ) • V
      simpa only [one_smul, minus_one_scalar] using h.kp
    · change superBracket A K Q = realize A (Pi.single 6 (-Complex.I))
      rw [bracket_even_left A K Q oK, realize_single]
      change commutator K Q = (-Complex.I : ℂ) • U
      simpa only [one_smul, minus_one_scalar] using h.kq
    · change superBracket A K U = realize A 0
      rw [bracket_even_left A K U oK, map_zero]
      exact h.ku
    · change superBracket A K V = realize A 0
      rw [bracket_even_left A K V oK, map_zero]
      exact h.kv
    · change superBracket A H L = realize A (Pi.single 0 2)
      rw [bracket_even_left A H L oH, realize_single]
      change commutator H L = (2 : ℂ) • L
      simpa only [one_smul, minus_one_scalar] using h.hl
    · change superBracket A H K = realize A (Pi.single 1 (-2))
      rw [bracket_even_left A H K oH, realize_single]
      change commutator H K = (-2 : ℂ) • K
      simpa only [one_smul, minus_one_scalar] using h.hk
    · change superBracket A H H = realize A 0
      rw [bracket_even_left A H H oH, map_zero]
      exact commutator_self H
    · change superBracket A H D = realize A 0
      rw [bracket_even_left A H D oH, map_zero]
      exact h.hd
    · change superBracket A H P = realize A (Pi.single 4 1)
      rw [bracket_even_left A H P oH, realize_single]
      change commutator H P = (1 : ℂ) • P
      simpa only [one_smul, minus_one_scalar] using h.hp
    · change superBracket A H Q = realize A (Pi.single 5 1)
      rw [bracket_even_left A H Q oH, realize_single]
      change commutator H Q = (1 : ℂ) • Q
      simpa only [one_smul, minus_one_scalar] using h.hq
    · change superBracket A H U = realize A (Pi.single 6 (-1))
      rw [bracket_even_left A H U oH, realize_single]
      change commutator H U = (-1 : ℂ) • U
      exact h.hu.trans (minus_one_scalar U).symm
    · change superBracket A H V = realize A (Pi.single 7 (-1))
      rw [bracket_even_left A H V oH, realize_single]
      change commutator H V = (-1 : ℂ) • V
      exact h.hv.trans (minus_one_scalar V).symm
    · change superBracket A D L = realize A 0
      rw [bracket_even_left A D L oD, map_zero]
      exact commutator_zero_swap h.ld
    · change superBracket A D K = realize A 0
      rw [bracket_even_left A D K oD, map_zero]
      exact commutator_zero_swap h.kd
    · change superBracket A D H = realize A 0
      rw [bracket_even_left A D H oD, map_zero]
      exact commutator_zero_swap h.hd
    · change superBracket A D D = realize A 0
      rw [bracket_even_left A D D oD, map_zero]
      exact commutator_self D
    · change superBracket A D P = realize A 0
      rw [bracket_even_left A D P oD, map_zero]
      exact h.dp
    · change superBracket A D Q = realize A 0
      rw [bracket_even_left A D Q oD, map_zero]
      exact h.dq
    · change superBracket A D U = realize A 0
      rw [bracket_even_left A D U oD, map_zero]
      exact h.du
    · change superBracket A D V = realize A 0
      rw [bracket_even_left A D V oD, map_zero]
      exact h.dv
    · change superBracket A P L = realize A 0
      rw [bracket_even_right A P L oL, map_zero]
      exact commutator_zero_swap h.lp
    · change superBracket A P K = realize A (Pi.single 7 (-Complex.I))
      rw [bracket_even_right A P K oK, realize_single]
      change commutator P K = (-Complex.I : ℂ) • V
      rw [commutator_neg_swap h.kp]
      exact neg_scalar Complex.I V
    · change superBracket A P H = realize A (Pi.single 4 (-1))
      rw [bracket_even_right A P H oH, realize_single]
      change commutator P H = (-1 : ℂ) • P
      exact (commutator_neg_swap h.hp).trans (minus_one_scalar P).symm
    · change superBracket A P D = realize A 0
      rw [bracket_even_right A P D oD, map_zero]
      exact commutator_zero_swap h.dp
    · change superBracket A P P = realize A 0
      rw [bracket_odd_odd A P P oP oP, map_zero]
      exact h.pp
    · change superBracket A P Q = realize A 0
      rw [bracket_odd_odd A P Q oP oQ, map_zero]
      exact h.pq
    · change superBracket A P U = realize A (Pi.single 3 1)
      rw [bracket_odd_odd A P U oP oU, realize_single]
      change anticommutator P U = (1 : ℂ) • D
      simp only [one_smul]; rfl
    · change superBracket A P V = realize A 0
      rw [bracket_odd_odd A P V oP oV, map_zero]
      exact h.pv
    · change superBracket A Q L = realize A 0
      rw [bracket_even_right A Q L oL, map_zero]
      exact commutator_zero_swap h.lq
    · change superBracket A Q K = realize A (Pi.single 6 Complex.I)
      rw [bracket_even_right A Q K oK, realize_single]
      change commutator Q K = (Complex.I : ℂ) • U
      rw [commutator_neg_swap h.kq]
      exact (neg_scalar (-Complex.I) U).trans (congrArg (fun c : ℂ => c • U) (neg_neg _))
    · change superBracket A Q H = realize A (Pi.single 5 (-1))
      rw [bracket_even_right A Q H oH, realize_single]
      change commutator Q H = (-1 : ℂ) • Q
      exact (commutator_neg_swap h.hq).trans (minus_one_scalar Q).symm
    · change superBracket A Q D = realize A 0
      rw [bracket_even_right A Q D oD, map_zero]
      exact commutator_zero_swap h.dq
    · change superBracket A Q P = realize A 0
      rw [bracket_odd_odd A Q P oQ oP, map_zero]
      rw [anticommutator_swap P Q]
      exact h.pq
    · change superBracket A Q Q = realize A 0
      rw [bracket_odd_odd A Q Q oQ oQ, map_zero]
      exact h.qq
    · change superBracket A Q U = realize A 0
      rw [bracket_odd_odd A Q U oQ oU, map_zero]
      exact h.qu
    · change superBracket A Q V = realize A (Pi.single 3 1)
      rw [bracket_odd_odd A Q V oQ oV, realize_single]
      change anticommutator Q V = (1 : ℂ) • D
      simpa only [one_smul, minus_one_scalar] using h.qv
    · change superBracket A U L = realize A (Pi.single 5 (-Complex.I))
      rw [bracket_even_right A U L oL, realize_single]
      change commutator U L = (-Complex.I : ℂ) • Q
      rw [commutator_neg_swap h.lu]
      exact neg_scalar Complex.I Q
    · change superBracket A U K = realize A 0
      rw [bracket_even_right A U K oK, map_zero]
      exact commutator_zero_swap h.ku
    · change superBracket A U H = realize A (Pi.single 6 1)
      rw [bracket_even_right A U H oH, realize_single]
      change commutator U H = (1 : ℂ) • U
      exact (commutator_neg_swap h.hu).trans ((neg_neg U).trans (one_smul ℂ U).symm)
    · change superBracket A U D = realize A 0
      rw [bracket_even_right A U D oD, map_zero]
      exact commutator_zero_swap h.du
    · change superBracket A U P = realize A (Pi.single 3 1)
      rw [bracket_odd_odd A U P oU oP, realize_single]
      change anticommutator U P = (1 : ℂ) • D
      rw [anticommutator_swap P U]
      simp only [one_smul]; rfl
    · change superBracket A U Q = realize A 0
      rw [bracket_odd_odd A U Q oU oQ, map_zero]
      rw [anticommutator_swap Q U]
      exact h.qu
    · change superBracket A U U = realize A 0
      rw [bracket_odd_odd A U U oU oU, map_zero]
      exact h.uu
    · change superBracket A U V = realize A 0
      rw [bracket_odd_odd A U V oU oV, map_zero]
      exact h.uv
    · change superBracket A V L = realize A (Pi.single 4 Complex.I)
      rw [bracket_even_right A V L oL, realize_single]
      change commutator V L = (Complex.I : ℂ) • P
      rw [commutator_neg_swap h.lv]
      exact (neg_scalar (-Complex.I) P).trans (congrArg (fun c : ℂ => c • P) (neg_neg _))
    · change superBracket A V K = realize A 0
      rw [bracket_even_right A V K oK, map_zero]
      exact commutator_zero_swap h.kv
    · change superBracket A V H = realize A (Pi.single 7 1)
      rw [bracket_even_right A V H oH, realize_single]
      change commutator V H = (1 : ℂ) • V
      exact (commutator_neg_swap h.hv).trans ((neg_neg V).trans (one_smul ℂ V).symm)
    · change superBracket A V D = realize A 0
      rw [bracket_even_right A V D oD, map_zero]
      exact commutator_zero_swap h.dv
    · change superBracket A V P = realize A 0
      rw [bracket_odd_odd A V P oV oP, map_zero]
      rw [anticommutator_swap P V]
      exact h.pv
    · change superBracket A V Q = realize A (Pi.single 3 1)
      rw [bracket_odd_odd A V Q oV oQ, realize_single]
      change anticommutator V Q = (1 : ℂ) • D
      rw [anticommutator_swap Q V]
      simpa only [one_smul] using h.qv
    · change superBracket A V U = realize A 0
      rw [bracket_odd_odd A V U oV oU, map_zero]
      rw [anticommutator_swap U V]
      exact h.uv
    · change superBracket A V V = realize A 0
      rw [bracket_odd_odd A V V oV oV, map_zero]
      exact h.vv

end Table

private def coordinateEquiv (n : ℕ) : Model n ≃ₗ[ℝ] (Axis n → ℝ) where
  toFun z i := coordinate i z
  invFun c j := ⟨c (Fin.castAdd n j), c (Fin.natAdd n j)⟩
  left_inv z := by
    funext j
    apply Complex.ext <;> simp only [coordinate, Fin.addCases_left, Fin.addCases_right]
  right_inv c := by
    funext i
    induction i using Fin.addCases <;> simp only [coordinate, Fin.addCases_left, Fin.addCases_right]
  map_add' z w := by
    funext i
    induction i using Fin.addCases <;> simp only [coordinate, Fin.addCases_left, Fin.addCases_right, Pi.add_apply, Complex.add_re, Complex.add_im]
  map_smul' c z := by
    funext i
    induction i using Fin.addCases <;> simp only [coordinate, Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, Complex.smul_re, Complex.smul_im, RingHom.id_apply]

private theorem coordinateEquiv_apply {n : ℕ} (z : Model n) (i : Axis n) :
    coordinateEquiv n z i = coordinate i z := rfl

private theorem coordinateEquiv_axis {n : ℕ} (i : Axis n) :
    coordinateEquiv n (axisVector i) = Pi.single i 1 := by
  funext j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [coordinateEquiv_apply, coordinate, axisVector, Fin.addCases_left, Fin.addCases_right,
      Pi.single_apply] <;> split <;> split <;> simp_all [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;> omega

private theorem metric_posDef {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (g : KahlerMetric (n := n) M) (e : Charts n M)
    (x : Model n) (hx : x ∈ e.val.target) : (g.matrix e x).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simpa [Matrix.conjTranspose_apply] using g.symmetric e x hx j i
  · intro v hv
    let z := (coordinateEquiv n).symm v
    have hz : z ≠ 0 := by
      intro h
      apply hv
      simpa [z] using congrArg (coordinateEquiv n) h
    have hcoords (i : Axis n) : coordinate i z = v i := by
      exact congrFun ((coordinateEquiv n).apply_symm_apply v) i
    simpa [metricEval, hcoords, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      using g.positive e x hx z hz

private theorem metric_det_pos {n : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (g : KahlerMetric (n := n) M) (e : Charts n M)
    (x : Model n) (hx : x ∈ e.val.target) : 0 < (g.matrix e x).det :=
  (metric_posDef g e x hx).det_pos

private theorem complexStructure_comm {n : ℕ} (L : Model n →L[ℂ] Model n) (z : Model n) :
    complexStructure (L z) = L (complexStructure z) := by
  change Complex.I • (L z) = L (Complex.I • z)
  rw [map_smul]

section Regularity

variable {n : ℕ} {S : Set (Model n)}

private theorem smooth_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Model n → Matrix ι ι ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) S := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem smooth_minor (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) (s t : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => minorDet (G x) s t) S := by
  classical
  by_cases h : t.card = s.card
  · simp only [minorDet, dif_pos h]
    exact smooth_det _ (fun i j => hG _ _)
  · simp only [minorDet, dif_neg h]
    exact contDiffOn_const

private theorem smooth_metric_inv (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0) (i j : Axis n) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) S := by
  classical
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((smooth_det G hG).inv hdet).mul (smooth_det _ fun k l => ?_)
  by_cases hk : k = j
  · subst k
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Axis n → ℝ) l) :
        ContDiffOn ℝ ∞ _ S)
  · simpa only [Matrix.updateRow_ne hk] using hG k l

private theorem smooth_hodgeStar (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0)
    (a : Model n → Coeff n) (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => hodgeStar (G x) (a x) s) S := by
  classical
  unfold hodgeStar
  dsimp only
  refine (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((smooth_det G hG).sqrt hdet))).mul ?_
  refine ContDiffOn.sum fun r _ => ?_
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (smooth_minor (fun x => (G x)⁻¹) (smooth_metric_inv G hG hdet) _ r)).mul (ha r)

private theorem smooth_pullback (A : MetricMatrix n) (a : Model n → Coeff n)
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => pullback A (a x) s) S := by
  classical
  change ContDiffOn ℝ ∞ (fun x => ∑ r, (minorDet A r s : ℂ) * a x r) S
  exact ContDiffOn.sum fun r _ => contDiffOn_const.mul (ha r)

private theorem smooth_exteriorD (hS : IsOpen S) (a : Model n → Coeff n)
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => exteriorD a x s) S := by
  classical
  unfold exteriorD
  exact ContDiffOn.sum fun j _ => contDiffOn_const.mul
    (((ha (s.erase j)).fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const)

private theorem smooth_localDolbeault (hS : IsOpen S) (sgn : ℂ) (a : Model n → Coeff n)
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => localDolbeault sgn a x s) S := by
  unfold localDolbeault
  exact contDiffOn_const.mul ((smooth_exteriorD hS a ha s).add (contDiffOn_const.mul
    (smooth_pullback _ _ (smooth_exteriorD hS _ (smooth_pullback _ a ha)) s)))

private theorem smooth_localCodifferential (hS : IsOpen S) (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0)
    (a : Model n → Coeff n) (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => localCodifferential G a x s) S := by
  unfold localCodifferential
  exact (smooth_hodgeStar G hG hdet _
    (smooth_exteriorD hS _ (smooth_hodgeStar G hG hdet a ha)) s).neg

private theorem smooth_localDolbeaultAdjoint (hS : IsOpen S) (sgn : ℂ) (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0)
    (a : Model n → Coeff n) (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => localDolbeaultAdjoint sgn G a x s) S := by
  unfold localDolbeaultAdjoint
  exact contDiffOn_const.mul ((smooth_localCodifferential hS G hG hdet a ha s).sub
    (contDiffOn_const.mul (smooth_pullback _ _
      (smooth_localCodifferential hS G hG hdet _ (smooth_pullback _ a ha)) s)))

private theorem smooth_kahlerForm (G : Model n → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => kahlerForm (G x) s) S := by
  classical
  by_cases hs : s.card = 2
  · simp only [kahlerForm, dif_pos hs]
    have he (z w : Model n) : ContDiffOn ℝ ∞ (fun x => metricEval (G x) z w) S := by
      unfold metricEval
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (contDiffOn_const.mul (hG i j)).mul contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (he _ _)
  · simp only [kahlerForm, dif_neg hs]
    exact contDiffOn_const

private theorem smooth_wedge (a b : Model n → Coeff n)
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (hb : ∀ s, ContDiffOn ℝ ∞ (fun x => b x s) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => wedge (a x) (b x) s) S := by
  classical
  exact ContDiffOn.sum fun t _ => (contDiffOn_const.mul (ha t)).mul (hb _)

end Regularity


section ScalarForms

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]

private theorem pullback_scalar (A : MetricMatrix n) (c : ℂ) :
    pullback A (Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ c) = Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ c := by
  classical
  funext s
  change (∑ t, (minorDet A t s : ℂ) * Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ c t) = _
  rw [Finset.sum_eq_single ∅]
  · by_cases hs : s = ∅
    · subst s
      simp [minorDet, Matrix.det_fin_zero]
    · have hcard : s.card ≠ (∅ : Finset (Axis n)).card := by
        simp [Finset.card_ne_zero, hs]
      rw [Pi.single_eq_of_ne hs, minorDet, dif_neg hcard, Complex.ofReal_zero, zero_mul]
  · intro t _ ht
    simp [Pi.single_eq_of_ne ht]
  · simp

private noncomputable def scalarFamily (φ : M → ℂ) : ChartForms n M := by
  classical
  exact fun e x => if x ∈ e.val.target then Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (φ (e.val.symm x)) else 0

private theorem scalarFamily_apply (φ : M → ℂ) (e : Charts n M) (x : Model n)
    (hx : x ∈ e.val.target) :
    scalarFamily (n := n) φ e x = Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (φ (e.val.symm x)) := by
  simp [scalarFamily, hx]

private noncomputable def scalarForm (φ : M → ℂ)
    (hφ : ∀ e : Charts n M, ContDiffOn ℝ ∞ (fun x => φ (e.val.symm x)) e.val.target) :
    Forms (n := n) M := by
  classical
  refine ⟨scalarFamily φ, ?_, ?_, ?_⟩
  · intro e s
    refine (show ContDiffOn ℝ ∞ (fun x => Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (φ (e.val.symm x)) s)
      e.val.target from ?_).congr ?_
    · by_cases hs : s = ∅
      · subst s
        simpa using hφ e
      · simpa [Pi.single_eq_of_ne hs] using
          (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model n => (0 : ℂ)) e.val.target)
    · intro x hx
      exact congrFun (scalarFamily_apply φ e x hx) s
  · intro e x hx
    simp [scalarFamily, hx]
  · intro e f x hx
    obtain ⟨he, hf⟩ := transition_mem_targets hx
    rw [scalarFamily_apply φ e x he, scalarFamily_apply φ f _ hf, pullback_scalar]
    change Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (φ (e.val.symm x)) =
      Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (φ (f.val.symm (f.val (e.val.symm x))))
    rw [f.val.left_inv]
    exact (show x ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source from hx).2

variable [IsManifold 𝓘(ℂ, Model n) ∞ M] [T2Space M]

private theorem exists_scalar_germ (e : Charts n M) (x : Model n)
    (hx : x ∈ e.val.target) (q : Model n → ℂ) (hq : ContDiff ℝ ∞ q) :
    ∃ (φ : M → ℂ)
      (hφ : ∀ f : Charts n M, ContDiffOn ℝ ∞ (fun y => φ (f.val.symm y)) f.val.target),
      (scalarForm φ hφ).val e =ᶠ[𝓝 x]
        (fun y => Pi.single (M := fun _ : Finset (Axis n) => ℂ) ∅ (q y)) := by
  classical
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (e.val.open_target.mem_nhds hx)
  have hclosed : Metric.closedBall x (R / 2) ⊆ e.val.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let β : ContDiffBump x := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let Q : Model n → ℂ := fun y => (β y : ℝ) • q y
  have hQ : ContDiff ℝ ∞ Q := β.contDiff.smul hq
  let φ : M → ℂ := fun p => if p ∈ e.val.source then Q (e.val p) else 0
  let K : Set M := e.val.symm '' Metric.closedBall x (R / 2)
  have hK : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (e.val.continuousOn_symm.mono hclosed)).isClosed
  have hz (p : M) (hp : p ∉ K) : φ p = 0 := by
    by_cases hs : p ∈ e.val.source
    · have hb : e.val p ∉ Metric.closedBall x (R / 2) := by
        intro hm
        exact hp ⟨e.val p, hm, e.val.left_inv hs⟩
      have ho : β (e.val p) = 0 := β.zero_of_le_dist
        (le_of_lt (lt_of_not_ge hb))
      simp [φ, hs, Q, ho]
    · simp [φ, hs]
  have hφ (f : Charts n M) :
      ContDiffOn ℝ ∞ (fun y => φ (f.val.symm y)) f.val.target := by
    intro y hy
    by_cases hh : f.val.symm y ∈ e.val.source
    · have htrans : y ∈ (transition f e).source := ⟨hy, hh⟩
      have hc : ContDiffAt ℂ ∞ (transition f e) y :=
        (transition_contDiff f e y htrans).contDiffAt
          ((transition f e).open_source.mem_nhds htrans)
      have hEq : (fun z => φ (f.val.symm z)) =ᶠ[𝓝 y] (Q ∘ transition f e) := by
        filter_upwards [(transition f e).open_source.mem_nhds htrans] with z hz
        have hz' : f.val.symm z ∈ e.val.source :=
          (show z ∈ f.val.target ∩ f.val.symm ⁻¹' e.val.source from hz).2
        simp [φ, hz', transition, Function.comp_def]
      exact ((hQ.contDiffAt.comp y (hc.restrict_scalars ℝ)).congr_of_eventuallyEq
        hEq).contDiffWithinAt
    · have hp : f.val.symm y ∉ K := by
        rintro ⟨z, hz, hp⟩
        exact hh (hp ▸ e.val.map_target (hclosed hz))
      have hf : ContinuousAt f.val.symm y :=
        (f.val.continuousOn_symm y hy).continuousAt (f.val.open_target.mem_nhds hy)
      have hEq : (fun z => φ (f.val.symm z)) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
        filter_upwards [hf.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hp)] with z hz'
        exact hz _ hz'
      have hc : ContDiffAt ℝ ∞ (fun _ : Model n => (0 : ℂ)) y := contDiffAt_const
      exact (hc.congr_of_eventuallyEq hEq).contDiffWithinAt
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [e.val.open_target.mem_nhds hx, β.eventuallyEq_one] with y hy hβ
  change scalarFamily φ e y = _
  rw [scalarFamily_apply φ e y hy]
  have hβ' : β y = 1 := hβ
  simp [φ, Q, e.val.map_target hy, e.val.right_inv hy, hβ']

end ScalarForms

section ScalarLaplacian

variable {n : ℕ}

private theorem exteriorD_congr {a b : Model n → Coeff n} {x : Model n}
    (h : a =ᶠ[𝓝 x] b) : exteriorD a x = exteriorD b x := by
  funext s
  unfold exteriorD
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh : (fun y => a y (s.erase j)) =ᶠ[𝓝 x] (fun y => b y (s.erase j)) :=
    h.mono fun y hy => congrFun hy (s.erase j)
  rw [hh.fderiv_eq (𝕜 := ℝ)]

private theorem localDolbeault_congr {a b : Model n → Coeff n} {x : Model n}
    (sgn : ℂ) (h : a =ᶠ[𝓝 x] b) : localDolbeault sgn a x = localDolbeault sgn b x := by
  rw [localDolbeault, localDolbeault, exteriorD_congr h]
  rw [exteriorD_congr (h.mono fun y hy => congrArg (pullComplexStructure 1) hy)]

private theorem localCodifferential_congr {a b : Model n → Coeff n} {x : Model n}
    (G : Model n → MetricMatrix n) (h : a =ᶠ[𝓝 x] b) :
    localCodifferential G a x = localCodifferential G b x := by
  rw [localCodifferential, localCodifferential]
  rw [exteriorD_congr (h.mono fun y hy => congrArg (hodgeStar (G y)) hy)]

private theorem localDolbeaultAdjoint_congr {a b : Model n → Coeff n} {x : Model n}
    (sgn : ℂ) (G : Model n → MetricMatrix n) (h : a =ᶠ[𝓝 x] b) :
    localDolbeaultAdjoint sgn G a x = localDolbeaultAdjoint sgn G b x := by
  rw [localDolbeaultAdjoint, localDolbeaultAdjoint, localCodifferential_congr G h]
  rw [localCodifferential_congr G (h.mono fun y hy => congrArg (pullComplexStructure 1) hy)]

private noncomputable def scalarCoeff (n : ℕ) (c : ℂ) : Coeff n := Pi.single ∅ c

private theorem hodgeStar_scalar_support (G : MetricMatrix n) (c : ℂ)
    (s : Finset (Axis n)) (hs : s ≠ Finset.univ) : hodgeStar G (scalarCoeff n c) s = 0 := by
  classical
  unfold hodgeStar
  dsimp only
  rw [Finset.sum_eq_single ∅]
  · have ht : (∅ : Finset (Axis n)).card ≠ (Finset.univ \ s).card := by
      simp only [Finset.card_empty, ne_comm, Finset.card_ne_zero]
      intro ht
      apply hs
      exact Finset.eq_univ_of_forall fun j => by
        by_contra hj
        have hm : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
        rw [Finset.card_eq_zero.mp ht.symm] at hm
        exact Finset.notMem_empty _ hm
    rw [minorDet, dif_neg ht, Complex.ofReal_zero, zero_mul, mul_zero]
  · intro r _ hr
    simp [scalarCoeff, Pi.single_eq_of_ne hr]
  · simp

private theorem localCodifferential_scalar (G : Model n → MetricMatrix n) (q : Model n → ℂ)
    (x : Model n) : localCodifferential G (fun y => scalarCoeff n (q y)) x = 0 := by
  have hD : exteriorD (fun y => hodgeStar (G y) (scalarCoeff n (q y))) x = 0 := by
    funext s
    unfold exteriorD
    apply Finset.sum_eq_zero
    intro j hj
    have hs : s.erase j ≠ Finset.univ := by
      intro hh
      exact (Finset.notMem_erase j s) (hh ▸ Finset.mem_univ j)
    simp [hodgeStar_scalar_support, hs]
  rw [localCodifferential, hD]
  funext s
  simp [hodgeStar]

private theorem localDolbeaultAdjoint_scalar (sgn : ℂ) (G : Model n → MetricMatrix n)
    (q : Model n → ℂ) (x : Model n) :
    localDolbeaultAdjoint sgn G (fun y => scalarCoeff n (q y)) x = 0 := by
  have hJ (y : Model n) : pullComplexStructure 1 (scalarCoeff n (q y)) =
      scalarCoeff n (q y) := pullback_scalar _ _
  simp only [localDolbeaultAdjoint, hJ, localCodifferential_scalar, map_zero, smul_zero, sub_zero]

private theorem half_split {V : Type*} [AddCommGroup V] [Module ℂ V] (a b : V) :
    (1 / 2 : ℂ) • (a + b) + (1 / 2 : ℂ) • (a - b) = a := by
  rw [← smul_add, show a + b + (a - b) = a + a by abel, ← two_smul ℂ, smul_smul]
  norm_num

private theorem localDolbeault_add (a : Model n → Coeff n) (x : Model n) :
    localDolbeault 1 a x + localDolbeault (-1) a x = exteriorD a x := by
  simp only [localDolbeault, one_mul, neg_mul, neg_smul, ← sub_eq_add_neg]
  exact half_split _ _

private theorem localDolbeaultAdjoint_add (G : Model n → MetricMatrix n)
    (a : Model n → Coeff n) (x : Model n) :
    localDolbeaultAdjoint 1 G a x + localDolbeaultAdjoint (-1) G a x =
      localCodifferential G a x := by
  simp only [localDolbeaultAdjoint, one_mul, neg_mul, neg_smul, sub_neg_eq_add]
  rw [add_comm]
  exact half_split _ _

end ScalarLaplacian

section ScalarTest

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M] [T2Space M]

private theorem scalarForm_germ (φ : M → ℂ)
    (hφ : ∀ e : Charts n M, ContDiffOn ℝ ∞ (fun x => φ (e.val.symm x)) e.val.target)
    (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
    (scalarForm φ hφ).val e =ᶠ[𝓝 x] (fun y => scalarCoeff n (φ (e.val.symm y))) := by
  filter_upwards [e.val.open_target.mem_nhds hx] with y hy
  exact scalarFamily_apply φ e y hy

private theorem adjoint_scalarForm_zero {g : KahlerMetric (n := n) M} (A : Operators g)
    (φ : M → ℂ)
    (hφ : ∀ e : Charts n M, ContDiffOn ℝ ∞ (fun x => φ (e.val.symm x)) e.val.target) :
    (A.partialAdjoint + A.partialBarAdjoint) (scalarForm φ hφ) = 0 := by
  apply forms_ext_target
  intro e x hx
  let a := scalarForm φ hφ
  change (A.partialAdjoint a).val e x + (A.partialBarAdjoint a).val e x = 0
  rw [A.partialAdjoint_apply _ _ _ hx, A.partialBarAdjoint_apply _ _ _ hx,
    localDolbeaultAdjoint_add, localCodifferential_congr _ (scalarForm_germ φ hφ e x hx),
    localCodifferential_scalar]

private theorem differentials_anticommutator {E : Type*} [Ring E] [Algebra ℂ E]
    {L K P Q U V : E} (h : KahlerRelations L K P Q U V) :
    anticommutator (P + Q) (U + V) = anticommutator P U + anticommutator P U := by
  calc
    _ = anticommutator P U + anticommutator P V +
      anticommutator Q U + anticommutator Q V := by unfold anticommutator; noncomm_ring
    _ = _ := by rw [h.pv, h.qu, h.qv, add_zero, add_zero]

private theorem laplacian_detects_scalar {g : KahlerMetric (n := n) M} (A : Operators g)
    (h : KahlerRelations A.lefschetz A.dualLefschetz
      A.dolbeault A.partialBar A.partialAdjoint A.partialBarAdjoint)
    (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target)
    (q : Model n → ℂ) (hq : ContDiff ℝ ∞ q)
    (hnz : localCodifferential (g.matrix e) (exteriorD (fun y => scalarCoeff n (q y))) x ≠ 0) :
    generators A 3 ≠ 0 := by
  intro hz
  obtain ⟨φ, hφ, hgerm⟩ := exists_scalar_germ e x hx q hq
  let a := scalarForm φ hφ
  let d := A.dolbeault + A.partialBar
  let δ := A.partialAdjoint + A.partialBarAdjoint
  have hδ : δ a = 0 := adjoint_scalarForm_zero A φ hφ
  have hzero : anticommutator d δ = 0 := by
    change anticommutator A.dolbeault A.partialAdjoint = 0 at hz
    exact (differentials_anticommutator h).trans (by rw [hz, add_zero])
  have hzero' := congrArg (fun T : FormEnd (n := n) M => T a) hzero
  change d (δ a) + δ (d a) = 0 at hzero'
  rw [hδ, map_zero, zero_add] at hzero'
  have heq : (d a).val e =ᶠ[𝓝 x] exteriorD (a.val e) := by
    filter_upwards [e.val.open_target.mem_nhds hx] with y hy
    change (A.dolbeault a).val e y + (A.partialBar a).val e y = _
    rw [A.partial_apply _ _ _ hy, A.partialBar_apply _ _ _ hy, localDolbeault_add]
  have hd : exteriorD (a.val e) =ᶠ[𝓝 x] exteriorD (fun y => scalarCoeff n (q y)) :=
    (eventually_eventually_nhds.2 hgerm).mono fun _ hy => exteriorD_congr hy
  have heval := congrArg (fun b : Forms (n := n) M => b.val e x) hzero'
  change (A.partialAdjoint (d a)).val e x + (A.partialBarAdjoint (d a)).val e x = 0 at heval
  rw [A.partialAdjoint_apply _ _ _ hx, A.partialBarAdjoint_apply _ _ _ hx,
    localDolbeaultAdjoint_add, localCodifferential_congr _ (heq.trans hd)] at heval
  exact hnz heval

end ScalarTest

section PrincipalSymbol

variable {n : ℕ}

private noncomputable def axisCLM (j : Axis n) : Model n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((LinearMap.proj j).comp (coordinateEquiv n).toLinearMap).toContinuousLinearMap

private theorem axisCLM_axis (j k : Axis n) :
    axisCLM j (axisVector k) = if k = j then 1 else 0 := by
  classical
  change ((coordinateEquiv n (axisVector k) j : ℝ) : ℂ) = _
  rw [coordinateEquiv_axis]
  by_cases h : k = j
  · subst k
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm h), h]

private theorem exteriorD_quadratic (j : Axis n) (x y : Model n) :
    exteriorD (fun z => scalarCoeff n (axisCLM j (z - x) ^ 2)) y =
      (Pi.single {j} (2 * axisCLM j (y - x)) : Coeff n) := by
  classical
  let F : Model n → ℂ := fun z => axisCLM j (z - x)
  have hF : HasFDerivAt F (axisCLM j) y := by
    simpa only [F, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      (axisCLM j).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  have hsq (k : Axis n) :
      fderiv ℝ (fun z => F z ^ 2) y (axisVector k) =
        2 * F y * (if k = j then 1 else 0) := by
    rw [show (fun z => F z ^ 2) = fun z => F z * F z by funext z; rw [pow_two]]
    rw [fderiv_fun_mul hF.differentiableAt hF.differentiableAt, hF.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, axisCLM_axis]
    ring
  change exteriorD (fun z => scalarCoeff n (F z ^ 2)) y = Pi.single {j} (2 * F y)
  funext s
  by_cases hs : s = {j}
  · subst s
    simpa [exteriorD, scalarCoeff, wedgeSign] using hsq j
  · rw [Pi.single_eq_of_ne hs]
    unfold exteriorD
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases h : s.erase k = ∅
    · have hs' : s = {k} := ((Finset.erase_eq_empty_iff _ _).mp h).resolve_left
        (Finset.ne_empty_of_mem hk)
      have hkj : k ≠ j := fun hh => hs (hs'.trans (congrArg (fun l : Axis n => ({l} : Finset (Axis n))) hh))
      simp [scalarCoeff, h, hsq k, hkj]
    · simp [scalarCoeff, Pi.single_eq_of_ne h]

private theorem minorDet_singletons (G : MetricMatrix n) (i j : Axis n) :
    minorDet G {i} {j} = G i j := by
  rw [minorDet, dif_pos (by simp : ({j} : Finset (Axis n)).card = ({i} : Finset (Axis n)).card)]
  change (G.submatrix (({i} : Finset (Axis n)).orderEmbOfFin (Finset.card_singleton i))
    (({j} : Finset (Axis n)).orderEmbOfFin (Finset.card_singleton j))).det = G i j
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, Finset.orderEmbOfFin_singleton,
    Finset.orderEmbOfFin_singleton]

private theorem minorDet_univ_univ (G : MetricMatrix n) :
    minorDet G Finset.univ Finset.univ = G.det := by
  classical
  rw [minorDet, dif_pos rfl]
  let E := Fintype.orderIsoFinOfCardEq (Axis n) (Finset.card_univ.symm :
    Fintype.card (Axis n) = (Finset.univ : Finset (Axis n)).card)
  exact Matrix.det_submatrix_equiv_self E.toEquiv G

private theorem hodgeStar_empty (G : MetricMatrix n) (a : Coeff n) :
    hodgeStar G a ∅ = (Real.sqrt G.det : ℂ) * ((G⁻¹).det : ℂ) * a Finset.univ := by
  classical
  unfold hodgeStar
  simp only [Finset.sdiff_empty, wedgeSign, Finset.filter_empty, Finset.card_empty,
    Finset.sum_const_zero, pow_zero, one_mul]
  rw [Finset.sum_eq_single Finset.univ]
  · rw [minorDet_univ_univ, mul_assoc]
  · intro r _ hr
    have hh : r.card ≠ (Finset.univ : Finset (Axis n)).card := by
      intro hc
      exact hr (Finset.eq_of_subset_of_card_le (Finset.subset_univ r) hc.ge)
    rw [minorDet, dif_neg hh, Complex.ofReal_zero, zero_mul]
  · simp

private theorem hodgeStar_single (G : MetricMatrix n) (j : Axis n) (s : Finset (Axis n))
    (c : ℂ) :
    hodgeStar G (Pi.single {j} c) s = hodgeStar G (Pi.single {j} (1 : ℂ)) s * c := by
  classical
  have hf (a : ℂ) :
      hodgeStar G (Pi.single {j} a) s =
        wedgeSign (Finset.univ \ s) s * (Real.sqrt G.det : ℂ) *
          (minorDet G⁻¹ (Finset.univ \ s) {j} : ℂ) * a := by
    unfold hodgeStar
    dsimp only
    rw [Finset.sum_eq_single {j}]
    · rw [Pi.single_eq_same]; ring
    · intro r _ hr
      rw [Pi.single_eq_of_ne hr, mul_zero]
    · simp
  rw [hf, hf, mul_one]

private theorem wedgeSign_ne_zero (s t : Finset (Axis n)) : wedgeSign s t ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

set_option maxHeartbeats 1600000 in
private theorem quadratic_codifferential_nonzero {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Model n) M] (g : KahlerMetric (n := n) M)
    (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) (j : Axis n) :
    localCodifferential (g.matrix e)
      (exteriorD (fun y => scalarCoeff n (axisCLM j (y - x) ^ 2))) x ≠ 0 := by
  classical
  intro hzero
  let G := g.matrix e
  let w (s : Finset (Axis n)) (z : Model n) :=
    hodgeStar (G z) (Pi.single {j} (1 : ℂ)) s
  have hw (s : Finset (Axis n)) : DifferentiableAt ℝ (w s) x := by
    have hs : ContDiffOn ℝ ∞ (w s) e.val.target :=
      smooth_hodgeStar G (g.smooth e) (fun y hy => (metric_det_pos g e y hy).ne')
        (fun _ => Pi.single {j} 1) (fun _ => contDiffOn_const) s
    exact ((hs x hx).contDiffAt (e.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  let F : Model n → ℂ := fun z => 2 * axisCLM j (z - x)
  have hFx : F x = 0 := by simp [F]
  have hF (k : Axis n) :
      fderiv ℝ F x (axisVector k) = 2 * (if k = j then 1 else 0) := by
    have h0 : HasFDerivAt (fun z => axisCLM j (z - x)) (axisCLM j) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
        (axisCLM j).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    rw [show F = fun z => 2 * axisCLM j (z - x) from rfl, fderiv_const_mul h0.differentiableAt (2 : ℂ),
      h0.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul, axisCLM_axis]
  have hFF : DifferentiableAt ℝ F x := by
    unfold F
    fun_prop
  have hext : exteriorD (fun y => hodgeStar (G y)
        (exteriorD (fun z => scalarCoeff n (axisCLM j (z - x) ^ 2)) y)) x Finset.univ =
      wedgeSign {j} (Finset.univ.erase j) * (w (Finset.univ.erase j) x * 2) := by
    change (∑ k : Axis n, wedgeSign {k} (Finset.univ.erase k) *
      fderiv ℝ (fun y => hodgeStar (G y)
        (exteriorD (fun z => scalarCoeff n (axisCLM j (z - x) ^ 2)) y)
        (Finset.univ.erase k)) x (axisVector k)) = _
    have hstar (y : Model n) (s : Finset (Axis n)) :
        hodgeStar (G y) (exteriorD (fun z => scalarCoeff n (axisCLM j (z - x) ^ 2)) y) s =
          w s y * F y := by
      rw [exteriorD_quadratic]
      exact hodgeStar_single _ _ _ _
    simp only [hstar]
    change (∑ k : Axis n, wedgeSign {k} (Finset.univ.erase k) *
      fderiv ℝ (fun y => w (Finset.univ.erase k) y * F y) x (axisVector k)) = _
    simp only [fderiv_fun_mul (hw _ ) hFF, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hFx, zero_mul, add_zero, hF]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have hpositive := metric_posDef g e x hx
  have hw' : w (Finset.univ.erase j) x ≠ 0 := by
    have hcomp : (Finset.univ : Finset (Axis n)) \ Finset.univ.erase j = {j} := by
      rw [← Finset.sdiff_singleton_eq_erase, Finset.sdiff_sdiff_self_left,
        Finset.univ_inter]
    have hd : 0 < (G x)⁻¹ j j := by
      have he := (hpositive.inv.submatrix (e := fun _ : Fin 1 => j)
        (fun a b _ => Subsingleton.elim a b)).det_pos
      simpa only [Matrix.det_fin_one, Matrix.submatrix_apply] using he
    dsimp only [w, hodgeStar]
    rw [hcomp, Finset.sum_eq_single {j}]
    · rw [minorDet_singletons, Pi.single_eq_same, mul_one]
      exact mul_ne_zero (mul_ne_zero (wedgeSign_ne_zero _ _)
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpositive.det_pos).ne')) (Complex.ofReal_ne_zero.mpr hd.ne')
    · intro r _ hr
      simp [Pi.single_eq_of_ne hr]
    · simp
  have hf := congrFun hzero (∅ : Finset (Axis n))
  change -hodgeStar (G x) (exteriorD (fun y => hodgeStar (G y)
        (exteriorD (fun z => scalarCoeff n (axisCLM j (z - x) ^ 2)) y)) x) ∅ = 0 at hf
  rw [hodgeStar_empty, hext] at hf
  exact (neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpositive.det_pos).ne')
      (Complex.ofReal_ne_zero.mpr hpositive.inv.det_pos.ne'))
    (mul_ne_zero (wedgeSign_ne_zero _ _) (mul_ne_zero hw' (by norm_num))))) hf

end PrincipalSymbol

section AlternatingCoordinates

variable {n : ℕ}

private noncomputable def axisBasis (n : ℕ) : Module.Basis (Axis n) ℝ (Model n) :=
  (Pi.basisFun ℝ (Axis n)).map (coordinateEquiv n).symm

private theorem axisBasis_apply (i : Axis n) : axisBasis n i = axisVector i := by
  apply (coordinateEquiv n).injective
  rw [coordinateEquiv_axis]
  simp [axisBasis, Pi.basisFun_apply]

private noncomputable def coordinateCLM (i : Axis n) : Model n →L[ℝ] ℝ :=
  (LinearMap.proj i ∘ₗ (coordinateEquiv n).toLinearMap).toContinuousLinearMap

private theorem coordinateCLM_apply (i : Axis n) (z : Model n) :
    coordinateCLM i z = coordinate i z := rfl

private noncomputable def coordinateRows {k : ℕ} (e : Fin k → Axis n) :
    Model n →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi (fun i => coordinateCLM (e i))

private noncomputable def realAltMinor {k : ℕ} (e : Fin k → Axis n) :
    ContinuousAlternatingMap ℝ (Model n) ℝ (Fin k) where
  toAlternatingMap := Matrix.detRowAlternating.compLinearMap (coordinateRows e).toLinearMap
  cont := by
    change Continuous (fun v : Fin k → Model n =>
      Matrix.det (Matrix.of (fun i j => coordinateRows e (v i) j)))
    apply Continuous.matrix_det
    exact continuous_pi fun i =>
      continuous_pi fun j => (coordinateCLM (e j)).continuous.comp (continuous_apply i)

private noncomputable def altMinor {k : ℕ} (e : Fin k → Axis n) :
    ContinuousAlternatingMap ℝ (Model n) ℂ (Fin k) :=
  Complex.ofRealCLM.compContinuousAlternatingMap (realAltMinor e)

private theorem altMinor_apply {k : ℕ} (e : Fin k → Axis n) (v : Fin k → Model n) :
    altMinor e v = ((Matrix.of (fun i j => coordinate i (v j)) : Matrix (Axis n) (Fin k) ℝ)
      |>.submatrix e id |>.det : ℝ) := by
  change ((Matrix.det (Matrix.of (fun i j => coordinateRows e (v i) j)) : ℝ) : ℂ) = _
  congr 1
  rw [← Matrix.det_transpose]
  rfl

private noncomputable def asAlt (k : ℕ) (a : Coeff n) :
    ContinuousAlternatingMap ℝ (Model n) ℂ (Fin k) :=
  ∑ s : Finset (Axis n), if h : s.card = k then a s • altMinor (s.orderEmbOfFin h) else 0

private theorem asAlt_axis {k : ℕ} (a : Coeff n) (s : Finset (Axis n)) (hs : s.card = k) :
    asAlt k a (fun i => axisVector (s.orderEmbOfFin hs i)) = a s := by
  classical
  rw [asAlt, ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single s]
  · rw [dif_pos hs, ContinuousAlternatingMap.smul_apply, altMinor_apply]
    have he : ((Matrix.of (fun i j => coordinate i (axisVector (s.orderEmbOfFin hs j))) :
        Matrix (Axis n) (Fin k) ℝ).submatrix (s.orderEmbOfFin hs) id) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, ← coordinateEquiv_apply,
        coordinateEquiv_axis, Pi.single_apply, Matrix.one_apply]
      exact if_congr (s.orderEmbOfFin hs).injective.eq_iff rfl rfl
    simp [he]
  · intro t ht hts
    split
    next hh =>
      rw [ContinuousAlternatingMap.smul_apply, altMinor_apply]
      have hsub : ¬ t ⊆ s := fun ht => hts (Finset.eq_of_subset_of_card_le ht (by omega))
      obtain ⟨j, hj, hjs⟩ := Finset.not_subset.mp hsub
      obtain ⟨i, hi⟩ : j ∈ Set.range (t.orderEmbOfFin hh) := by
        simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hj
      have he : ((Matrix.of (fun i j => coordinate i (axisVector (s.orderEmbOfFin hs j))) :
          Matrix (Axis n) (Fin k) ℝ).submatrix (t.orderEmbOfFin hh) id).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero i
        intro b
        have hne : j ≠ s.orderEmbOfFin hs b :=
          fun h => hjs (h.symm ▸ s.orderEmbOfFin_mem hs b)
        simp [Matrix.submatrix_apply, ← coordinateEquiv_apply, coordinateEquiv_axis,
          Pi.single_apply, hi, hne]
      simp [he]
    next => rfl
  · simp

private theorem alt_ext_axis {k : ℕ} {a b : ContinuousAlternatingMap ℝ (Model n) ℂ (Fin k)}
    (h : ∀ (s : Finset (Axis n)) (hs : s.card = k),
      a (fun i => axisVector (s.orderEmbOfFin hs i)) =
      b (fun i => axisVector (s.orderEmbOfFin hs i))) : a = b := by
  classical
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (axisBasis n).ext_alternating
  intro v hv
  let s := Finset.univ.image v
  have hs : s.card = k := by simp [s, Finset.card_image_of_injective _ hv]
  let f : Fin k ≃ s := Equiv.ofBijective (fun i => ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j hij => hv (congrArg Subtype.val hij), by
      rintro ⟨j, hj⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨i, rfl⟩⟩
  let p : Equiv.Perm (Fin k) := f.trans (s.orderIsoOfFin hs).symm.toEquiv
  have hv' (i : Fin k) : s.orderEmbOfFin hs (p i) = v i := by
    change ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm (f i))).val = v i
    rw [OrderIso.apply_symm_apply]
    rfl
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, axisBasis_apply]
  have heq : (fun i => axisVector (v i)) =
      (fun i => axisVector (s.orderEmbOfFin hs i)) ∘ p := by
    funext i
    exact congrArg axisVector (hv' i).symm
  rw [heq]
  change a.toAlternatingMap (_ ∘ p) = b.toAlternatingMap (_ ∘ p)
  rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
  exact congrArg _ (h s hs)

private noncomputable def matrixOfMap (D : Model n →L[ℝ] Model n) : MetricMatrix n :=
  fun i j => coordinate i (D (axisVector j))

private theorem asAlt_comp {k : ℕ} (D : Model n →L[ℝ] Model n) (a : Coeff n) :
    asAlt k (pullback (matrixOfMap D) a) = (asAlt k a).compContinuousLinearMap D := by
  apply alt_ext_axis
  intro s hs
  rw [asAlt_axis, ContinuousAlternatingMap.compContinuousLinearMap_apply, asAlt,
    ContinuousAlternatingMap.sum_apply]
  change (∑ t, (minorDet (matrixOfMap D) t s : ℂ) * a t) = _
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t.card = k
  · have h : s.card = t.card := hs.trans ht.symm
    rw [dif_pos ht, ContinuousAlternatingMap.smul_apply, altMinor_apply, minorDet, dif_pos h]
    change _ * a t = a t * _
    rw [mul_comm (a t)]
    congr 2
    let e : Fin k ≃ Fin t.card := finCongr ht.symm
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1

  · have h : ¬ s.card = t.card := fun h => ht (h.symm.trans hs)
    simp [ht, minorDet, h]

private theorem smooth_asAlt {k : ℕ} {a : Model n → Coeff n} {S : Set (Model n)}
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S) :
    ContDiffOn ℝ ∞ (fun x => asAlt k (a x)) S := by
  unfold asAlt
  refine ContDiffOn.sum fun s _ => ?_
  split
  · exact (ha s).smul contDiffOn_const
  · exact contDiffOn_const

private theorem orderEmb_erase {ι : Type*} [LinearOrder ι]
    {k : ℕ} (s : Finset ι) (hs : s.card = k + 1) (i : Fin (k + 1)) :
    ∃ he : (s.erase (s.orderEmbOfFin hs i)).card = k,
      (fun j => s.orderEmbOfFin hs (i.succAbove j)) =
        (s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin he := by
  classical
  refine ⟨by rw [Finset.card_erase_of_mem (s.orderEmbOfFin_mem hs i), hs]; simp, ?_⟩
  apply Finset.orderEmbOfFin_unique
  · intro j
    exact Finset.mem_erase.mpr ⟨fun h =>
      Fin.succAbove_ne i j ((s.orderEmbOfFin hs).injective h), s.orderEmbOfFin_mem hs _⟩
  · exact (s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove i)

private theorem wedgeSign_orderEmb_single {ι : Type*} [LinearOrder ι]
    {k : ℕ} (s : Finset ι) (hs : s.card = k + 1) (i : Fin (k + 1)) :
    ((s.erase (s.orderEmbOfFin hs i)).filter (· < s.orderEmbOfFin hs i)).card = i.val := by
  classical
  let f := (s.orderEmbOfFin hs).toEmbedding
  have he : (s.erase (f i)).filter (· < f i) = (Finset.Iio i).map f := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨_, hz⟩, hzlt⟩
      obtain ⟨j, rfl⟩ : z ∈ Set.range (s.orderEmbOfFin hs) := by
        simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hz
      exact ⟨j, (s.orderEmbOfFin hs).lt_iff_lt.mp hzlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      have hlt : f j < f i := (s.orderEmbOfFin hs).strictMono hj
      exact ⟨⟨hlt.ne, s.orderEmbOfFin_mem hs _⟩, hlt⟩
  change ((s.erase (f i)).filter (· < f i)).card = i.val
  rw [he, Finset.card_map, Fin.card_Iio]

private theorem exteriorD_asAlt {k : ℕ} {a : Model n → Coeff n}
    {x : Model n} (ha : DifferentiableAt ℝ (fun y => asAlt k (a y)) x)
    (s : Finset (Axis n)) (hs : s.card = k + 1) :
    exteriorD a x s = extDeriv (fun y => asAlt k (a y)) x
      (fun i => axisVector (s.orderEmbOfFin hs i)) := by
  have hsum (F : Axis n → ℂ) : (∑ j ∈ s, F j) = ∑ i, F (s.orderEmbOfFin hs i) := by
    calc
      (∑ j ∈ s, F j) = ∑ j ∈ Finset.univ.map (s.orderEmbOfFin hs).toEmbedding, F j := by simp
      _ = _ := Finset.sum_map _ _ _
  rw [extDeriv_apply ha, exteriorD, hsum]
  apply Finset.sum_congr rfl
  intro i _
  have hε : wedgeSign {s.orderEmbOfFin hs i} (s.erase (s.orderEmbOfFin hs i)) =
      (-1 : ℂ) ^ i.val := by
    unfold wedgeSign
    rw [Finset.sum_singleton, wedgeSign_orderEmb_single]
  obtain ⟨he, hh⟩ := orderEmb_erase s hs i
  have hfun : (fun y => asAlt k (a y) (i.removeNth (fun j =>
        axisVector (s.orderEmbOfFin hs j)))) =
      (fun y => a y (s.erase (s.orderEmbOfFin hs i))) := by
    funext y
    have hvec : i.removeNth (fun j => axisVector (s.orderEmbOfFin hs j)) =
        fun j => axisVector ((s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin he j) := by
      funext j
      exact congrArg axisVector (congrFun hh j)
    rw [hvec, asAlt_axis]
  rw [hfun]
  simp only [RelEmbedding.coe_toEmbedding, hε, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]



private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

private theorem smoothAt_asAlt {k : ℕ} {a : Model n → Coeff n} {x : Model n}
    (h : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    ContDiffAt ℝ ∞ (fun y => asAlt k (a y)) x := by
  unfold asAlt
  refine ContDiffAt.sum fun s _ => ?_
  split
  · exact (h s).smul contDiffAt_const
  · exact contDiffAt_const

private theorem asAlt_exteriorD {k : ℕ} {a : Model n → Coeff n}
    {x : Model n} (ha : DifferentiableAt ℝ (fun y => asAlt k (a y)) x) :
    asAlt (k + 1) (exteriorD a x) = extDeriv (fun y => asAlt k (a y)) x := by
  apply alt_ext_axis
  intro s hs
  rw [asAlt_axis, exteriorD_asAlt ha s hs]

private theorem pullback_empty (A : MetricMatrix n) (a : Coeff n) :
    pullback A a ∅ = a ∅ := by
  classical
  change (∑ t, (minorDet A t ∅ : ℂ) * a t) = _
  rw [Finset.sum_eq_single ∅]
  · simp [minorDet]
  · intro t _ ht
    have he : ¬ (∅ : Finset (Axis n)).card = t.card := by
      simpa [eq_comm, Finset.card_eq_zero] using ht
    change ¬ 0 = t.card at he
    simp [minorDet, he]
  · simp

private theorem exteriorD_natural {a b : Model n → Coeff n} {φ : Model n → Model n}
    {x : Model n} {S : Set (Model n)} (hS : IsOpen S) (hx : φ x ∈ S)
    (hb : ∀ s, ContDiffOn ℝ ∞ (fun y => b y s) S)
    (haa : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x)
    (ha : a =ᶠ[𝓝 x] fun y => pullback (derivativeMatrix φ y) (b (φ y)))
    (hφ : ContDiffAt ℝ ∞ φ x) :
    exteriorD a x = pullback (derivativeMatrix φ x) (exteriorD b (φ x)) := by
  funext s
  cases hs : s.card with
  | zero =>
    rw [Finset.card_eq_zero.mp hs, pullback_empty]
    simp [exteriorD]
  | succ k =>
    have hb' : ContDiffAt ℝ ∞ (fun y => asAlt k (b y)) (φ x) :=
      (smooth_asAlt hb (φ x) hx).contDiffAt (hS.mem_nhds hx)
    have hpb : (fun y => asAlt k (a y)) =ᶠ[𝓝 x]
        (fun y => (asAlt k (b (φ y))).compContinuousLinearMap (fderiv ℝ φ y)) :=
      ha.mono fun y hy => (congrArg (asAlt k) hy).trans (asAlt_comp _ _)
    have hp : ContDiffAt ℝ ∞ (fun y => asAlt k (a y)) x := smoothAt_asAlt haa
    rw [exteriorD_asAlt (hp.differentiableAt (by simp)) s hs, hpb.extDeriv_eq,
      extDeriv_pullback (hb'.differentiableAt (by simp)) hφ (by simpa using two_le_smooth)]
    rw [← asAlt_exteriorD (hb'.differentiableAt (by simp)), ← asAlt_comp, asAlt_axis]
    rfl

private theorem exteriorD_sq {a : Model n → Coeff n} {x : Model n}
    (h : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    exteriorD (exteriorD a) x = 0 := by
  classical
  have ha (k : ℕ) : ContDiffAt ℝ ∞ (fun y => asAlt k (a y)) x := smoothAt_asAlt h
  funext s
  match hs : s.card with
  | 0 =>
    rw [Finset.card_eq_zero.mp hs]
    simp [exteriorD]
  | 1 =>
    change (∑ j ∈ s, wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => exteriorD a y (s.erase j)) x (axisVector j)) = 0
    apply Finset.sum_eq_zero
    intro j hj
    have he : s.erase j = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hj, hs])
    rw [he]
    simp [exteriorD]
  | k + 2 =>
    have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => asAlt k (a z)) y := by
      obtain ⟨u, huo, hxu, hdu⟩ := (ha k).contDiffWithinAt (s := Set.univ) |>.contDiffOn'
        (m := 1) (le_trans (by norm_num) two_le_smooth) (by simp)
      simp at hdu
      filter_upwards [huo.mem_nhds hxu] with y hy
      exact ((hdu y hy).contDiffAt (huo.mem_nhds hy)).differentiableAt one_ne_zero
    have heq : (fun y => asAlt (k + 1) (exteriorD a y)) =ᶠ[𝓝 x]
        extDeriv (fun y => asAlt k (a y)) :=
      hnear.mono fun y hy => asAlt_exteriorD hy
    have hdiff : DifferentiableAt ℝ (fun y => asAlt (k + 1) (exteriorD a y)) x := by
      apply DifferentiableAt.congr_of_eventuallyEq _ heq
      change DifferentiableAt ℝ (fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (fun z => asAlt k (a z)) y)) x
      have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun z => asAlt k (a z))) x :=
        (ha k).fderiv_right two_le_smooth
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Model n) ℂ).differentiableAt.comp x
        (hd.differentiableAt one_ne_zero)
    rw [exteriorD_asAlt hdiff s hs, heq.extDeriv_eq, extDeriv_extDeriv_apply (ha k) (by simpa using two_le_smooth)]
    rfl

end AlternatingCoordinates


section PullbackCoordinates

variable {n : ℕ}

private theorem axisBasis_repr (z : Model n) (i : Axis n) :
    (axisBasis n).repr z i = coordinate i z := by
  simp [axisBasis, Module.Basis.map, Pi.basisFun_repr, coordinateEquiv_apply]

private theorem matrixOfMap_eq (D : Model n →L[ℝ] Model n) :
    matrixOfMap D = LinearMap.toMatrix (axisBasis n) (axisBasis n) D.toLinearMap := by
  ext i j
  simp [matrixOfMap, LinearMap.toMatrix_apply, axisBasis_repr, axisBasis_apply]

private noncomputable def mapOfMatrix (A : MetricMatrix n) : Model n →L[ℝ] Model n :=
  (Matrix.toLin (axisBasis n) (axisBasis n) A).toContinuousLinearMap

private theorem matrixOfMap_mapOfMatrix (A : MetricMatrix n) :
    matrixOfMap (mapOfMatrix A) = A := by
  rw [matrixOfMap_eq]
  exact LinearMap.toMatrix_toLin _ _ _

private theorem mapOfMatrix_matrixOfMap (D : Model n →L[ℝ] Model n) :
    mapOfMatrix (matrixOfMap D) = D := by
  rw [matrixOfMap_eq, mapOfMatrix, Matrix.toLin_toMatrix]
  rfl

private theorem matrixOfMap_comp (D E : Model n →L[ℝ] Model n) :
    matrixOfMap (D.comp E) = matrixOfMap D * matrixOfMap E := by
  simpa only [matrixOfMap_eq, ContinuousLinearMap.toLinearMap_comp] using
    LinearMap.toMatrix_comp (axisBasis n) (axisBasis n) (axisBasis n) D.toLinearMap E.toLinearMap

private theorem matrixOfMap_det (D : Model n →L[ℝ] Model n) :
    (matrixOfMap D).det = D.det := by
  rw [matrixOfMap_eq, LinearMap.det_toMatrix]

private theorem matrixOfMap_complex_det_nonneg (D : Model n →L[ℂ] Model n) :
    0 ≤ (matrixOfMap (D.restrictScalars ℝ)).det := by
  rw [matrixOfMap_det]
  change 0 ≤ LinearMap.det (D.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

private theorem pullback_mul (A B : MetricMatrix n) (a : Coeff n) :
    pullback (A * B) a = pullback B (pullback A a) := by
  funext s
  let D := mapOfMatrix A
  let E := mapOfMatrix B
  have hD : matrixOfMap D = A := matrixOfMap_mapOfMatrix A
  have hE : matrixOfMap E = B := matrixOfMap_mapOfMatrix B
  rw [← hD, ← hE, ← matrixOfMap_comp]
  rw [← asAlt_axis (k := s.card) (pullback _ a) s rfl, asAlt_comp,
    ← asAlt_axis (k := s.card) (pullback _ (pullback _ a)) s rfl, asAlt_comp, asAlt_comp]
  rfl

private theorem pullback_one (a : Coeff n) : pullback (1 : MetricMatrix n) a = a := by
  funext s
  have he : matrixOfMap (ContinuousLinearMap.id ℝ (Model n)) = 1 := by
    rw [matrixOfMap_eq]
    change LinearMap.toMatrix (axisBasis n) (axisBasis n) (LinearMap.id : Model n →ₗ[ℝ] Model n) = 1
    simp
  rw [← he, ← asAlt_axis (k := s.card) (pullback _ a) s rfl, asAlt_comp]
  exact asAlt_axis _ _ rfl

private noncomputable def complexAxisMap (n : ℕ) (c : ℝ) : Model n →L[ℝ] Model n :=
  c • (Complex.I • ContinuousLinearMap.id ℂ (Model n)).restrictScalars ℝ

private theorem complexAxisMap_apply (c : ℝ) (z : Model n) :
    complexAxisMap n c z = c • complexStructure z := rfl

private theorem complexAxisMap_matrix (c : ℝ) :
    matrixOfMap (complexAxisMap n c) =
      (fun i j => c * coordinate i (complexStructure (axisVector j))) := by
  ext i j
  change coordinate i (complexAxisMap n c (axisVector j)) = _
  rw [complexAxisMap_apply, ← coordinateEquiv_apply, map_smul]
  rfl

private theorem pullComplexStructure_commute (D : Model n →L[ℂ] Model n) (c : ℝ) (a : Coeff n) :
    pullComplexStructure c (pullback (matrixOfMap (D.restrictScalars ℝ)) a) =
      pullback (matrixOfMap (D.restrictScalars ℝ)) (pullComplexStructure c a) := by
  unfold pullComplexStructure
  rw [← complexAxisMap_matrix, ← pullback_mul, ← pullback_mul, ← matrixOfMap_comp, ← matrixOfMap_comp]
  apply congrArg (fun E : Model n →L[ℝ] Model n => pullback (matrixOfMap E) a)
  ext1 z
  change D (complexAxisMap n c z) = complexAxisMap n c (D z)
  rw [complexAxisMap_apply, complexAxisMap_apply]
  change D ((c : ℂ) • (Complex.I • z)) = (c : ℂ) • (Complex.I • D z)
  simp only [map_smul]

end PullbackCoordinates


section WedgeCoordinates

variable {n : ℕ}

private noncomputable def wedgeLeft (a : Coeff n) : Coeff n →ₗ[ℂ] Coeff n where
  toFun b := wedge a b
  map_add' b c := by
    funext s
    simp [wedge, mul_add, Finset.sum_add_distrib]
  map_smul' c b := by
    funext s
    simp [wedge, Finset.mul_sum, mul_assoc, mul_left_comm]

private noncomputable def wedgeRight (b : Coeff n) : Coeff n →ₗ[ℂ] Coeff n where
  toFun a := wedge a b
  map_add' a c := by
    funext s
    simp [wedge, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext s
    simp [wedge, Finset.mul_sum, mul_assoc, mul_left_comm]

private theorem wedge_basis (t : Finset (Axis n)) (c : ℂ) (a : Coeff n) (s : Finset (Axis n)) :
    wedge (Pi.single t c) a s =
      if t ⊆ s then wedgeSign t (s \ t) * c * a (s \ t) else 0 := by
  classical
  unfold wedge
  by_cases h : t ⊆ s
  · rw [if_pos h, Finset.sum_eq_single t]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, mul_zero, zero_mul]
    · exact fun ht => (ht (Finset.mem_powerset.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : b ≠ t := fun he => h (he ▸ Finset.mem_powerset.mp hb)
    rw [Pi.single_eq_of_ne hn, mul_zero, zero_mul]

private theorem wedge_of_degree_one (c a : Coeff n)
    (hc : ∀ t, t.card ≠ 1 → c t = 0) (s : Finset (Axis n)) :
    wedge c a s = ∑ j ∈ s, wedgeSign {j} (s.erase j) * c {j} * a (s.erase j) := by
  classical
  have hsub : s.image (fun j => ({j} : Finset (Axis n))) ⊆ s.powerset := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hj)
  have hzero : ∀ t ∈ s.powerset, t ∉ s.image (fun j => ({j} : Finset (Axis n))) →
      wedgeSign t (s \ t) * c t * a (s \ t) = 0 := by
    intro t ht hnt
    suffices t.card ≠ 1 by rw [hc t this, mul_zero, zero_mul]
    intro he
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp he
    exact hnt (Finset.mem_image.mpr ⟨j, Finset.mem_powerset.mp ht (Finset.mem_singleton_self j), rfl⟩)
  unfold wedge
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
  · simp only [Finset.sdiff_singleton_eq_erase]
  · intro i _ j _ h
    simpa using h

private noncomputable def oneCovector (c : Coeff n) : Model n →L[ℝ] ℂ :=
  ∑ i : Axis n, c {i} • Complex.ofRealCLM.comp (coordinateCLM i)

private theorem oneCovector_axis (c : Coeff n) (j : Axis n) :
    oneCovector c (axisVector j) = c {j} := by
  classical
  simp only [oneCovector, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, coordinateCLM_apply, ← coordinateEquiv_apply, coordinateEquiv_axis]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private theorem exteriorD_scalarCLM_support (q : Model n →L[ℝ] ℂ) (x : Model n)
    (t : Finset (Axis n)) (ht : t.card ≠ 1) :
    exteriorD (fun y => scalarCoeff n (q y)) x t = 0 := by
  unfold exteriorD
  apply Finset.sum_eq_zero
  intro j hj
  have he : t.erase j ≠ ∅ := by
    intro he
    have hh := Finset.card_erase_of_mem hj
    rw [he, Finset.card_empty] at hh
    exact ht (by have := Finset.card_pos.mpr ⟨j, hj⟩; omega)
  simp [scalarCoeff, Pi.single_eq_of_ne he]

private theorem exteriorD_scalarCLM_single (q : Model n →L[ℝ] ℂ) (x : Model n) (j : Axis n) :
    exteriorD (fun y => scalarCoeff n (q y)) x {j} = q (axisVector j) := by
  simp [exteriorD, scalarCoeff, wedgeSign, q.fderiv]

private theorem exteriorD_smul_const (q : Model n →L[ℝ] ℂ) (a : Coeff n) (x : Model n) :
    exteriorD (fun y => q y • a) x = wedge (exteriorD (fun y => scalarCoeff n (q y)) x) a := by
  funext s
  rw [wedge_of_degree_one _ _ (exteriorD_scalarCLM_support q x), exteriorD]
  apply Finset.sum_congr rfl
  intro j _
  rw [exteriorD_scalarCLM_single]
  change wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => q y * a (s.erase j)) x (axisVector j) = _
  rw [fderiv_mul_const q.differentiableAt, q.fderiv, mul_assoc]
  congr 1
  exact mul_comm _ _

private theorem exteriorD_scalarCLM_oneCovector (c : Coeff n) (hc : ∀ t, t.card ≠ 1 → c t = 0)
    (x : Model n) : exteriorD (fun y => scalarCoeff n (oneCovector c y)) x = c := by
  funext t
  by_cases ht : t.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ht
    rw [exteriorD_scalarCLM_single, oneCovector_axis]
  · rw [exteriorD_scalarCLM_support _ _ _ ht, hc t ht]

private theorem wedge_degree_one_pullback (A : MetricMatrix n) (c a : Coeff n)
    (hc : ∀ t, t.card ≠ 1 → c t = 0) :
    wedge (pullback A c) (pullback A a) = pullback A (wedge c a) := by
  let q := oneCovector c
  let D := mapOfMatrix A
  let p := q.comp D
  have hm (y : Model n) : derivativeMatrix D y = A := by
    change matrixOfMap (fderiv ℝ D y) = A
    rw [D.fderiv, matrixOfMap_mapOfMatrix]
  have hq (s : Finset (Axis n)) :
      ContDiff ℝ ∞ (fun y => scalarCoeff n (q y) s) := by
    by_cases hs : s = ∅ <;> simp [scalarCoeff, hs, q.contDiff, contDiff_const]
  have hp (s : Finset (Axis n)) :
      ContDiff ℝ ∞ (fun y => scalarCoeff n (p y) s) := by
    by_cases hs : s = ∅ <;> simp [scalarCoeff, hs, p.contDiff, contDiff_const]
  have he : exteriorD (fun y => scalarCoeff n (p y)) 0 = pullback A c := by
    rw [exteriorD_natural isOpen_univ (Set.mem_univ (D 0)) (fun s => (hq s).contDiffOn)
        (fun s => (hp s).contDiffAt) (.of_forall fun y => ?_) D.contDiff.contDiffAt,
      hm, exteriorD_scalarCLM_oneCovector _ hc]
    change scalarCoeff n (p y) = pullback (derivativeMatrix D y) (scalarCoeff n (q (D y)))
    rw [hm, scalarCoeff, scalarCoeff, pullback_scalar]
    rfl
  rw [← he, ← exteriorD_smul_const]
  rw [exteriorD_natural (a := fun y => p y • pullback A a) (b := fun y => q y • a) isOpen_univ (Set.mem_univ (D 0))
      (fun s => (q.contDiff.mul (contDiff_const (c := a s))).contDiffOn)
      (fun s => (p.contDiff.mul (contDiff_const (c := (pullback A a) s))).contDiffAt)
      (.of_forall fun y => ?_) D.contDiff.contDiffAt,
    hm, exteriorD_smul_const, exteriorD_scalarCLM_oneCovector _ hc]
  change p y • pullback A a = pullback (derivativeMatrix D y) (q (D y) • a)
  rw [hm, map_smul]
  rfl


private theorem wedgeSign_union_left (p q r : Finset (Axis n)) (h : Disjoint p q) :
    wedgeSign (p ∪ q) r = wedgeSign p r * wedgeSign q r := by
  unfold wedgeSign
  rw [Finset.sum_union h, pow_add]

private theorem wedgeSign_union_right (p q r : Finset (Axis n)) (h : Disjoint q r) :
    wedgeSign p (q ∪ r) = wedgeSign p q * wedgeSign p r := by
  unfold wedgeSign
  simp_rw [Finset.filter_union,
    Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [Finset.sum_add_distrib, pow_add]

private theorem wedge_basis_basis (p q : Finset (Axis n)) (u v : ℂ) :
    wedge (Pi.single p u) (Pi.single q v) =
      if Disjoint p q then Pi.single (p ∪ q) (wedgeSign p q * u * v) else 0 := by
  classical
  funext s
  rw [wedge_basis]
  by_cases hps : p ⊆ s
  · rw [if_pos hps]
    by_cases he : s \ p = q
    · have hd : Disjoint p q := he ▸ Finset.disjoint_sdiff
      have hu : p ∪ q = s := by rw [← he, Finset.union_sdiff_of_subset hps]
      rw [if_pos hd, hu, Pi.single_eq_same, he, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne he, mul_zero]
      split
      next hd =>
        have hs : s ≠ p ∪ q := fun h => he (by rw [h, Finset.union_sdiff_cancel_left hd])
        rw [Pi.single_eq_of_ne hs]
      next => rfl
  · rw [if_neg hps]
    split
    next =>
      have hs : s ≠ p ∪ q := fun h => hps (h ▸ Finset.subset_union_left)
      rw [Pi.single_eq_of_ne hs]
    next => rfl

private theorem wedge_assoc_basis (p q : Finset (Axis n)) (u v : ℂ) (a : Coeff n) :
    wedge (wedge (Pi.single p u) (Pi.single q v)) a =
      wedge (Pi.single p u) (wedge (Pi.single q v) a) := by
  classical
  funext s
  rw [wedge_basis_basis, wedge_basis, wedge_basis]
  have hsub : (p ⊆ s ∧ q ⊆ s \ p) ↔ Disjoint p q ∧ p ∪ q ⊆ s := by
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨Finset.disjoint_sdiff.mono_right hq, Finset.union_subset hp
        (hq.trans Finset.sdiff_subset)⟩
    · rintro ⟨hd, hs⟩
      exact ⟨Finset.subset_union_left.trans hs, Finset.subset_sdiff.mpr
        ⟨Finset.subset_union_right.trans hs, hd.symm⟩⟩
  by_cases hd : Disjoint p q
  · rw [if_pos hd, wedge_basis]
    by_cases hs : p ∪ q ⊆ s
    · obtain ⟨hp, hq⟩ := hsub.mpr ⟨hd, hs⟩
      rw [if_pos hs, if_pos hp, if_pos hq, wedgeSign_union_left _ _ _ hd]
      have he : s \ p = q ∪ (s \ (p ∪ q)) := by
        calc
          s \ p = q ∪ ((s \ p) \ q) := (Finset.union_sdiff_of_subset hq).symm
          _ = _ := by rw [sdiff_sdiff, Finset.sup_eq_union]
      have hdq : Disjoint q (s \ (p ∪ q)) :=
        Finset.disjoint_left.mpr (fun j hj hk => (Finset.mem_sdiff.mp hk).2
          (Finset.mem_union_right p hj))
      have hsign : wedgeSign p (s \ p) =
          wedgeSign p q * wedgeSign p (s \ (p ∪ q)) := by
        rw [he, wedgeSign_union_right _ _ _ hdq]
      rw [hsign, sdiff_sdiff, Finset.sup_eq_union]
      ring
    · rw [if_neg hs]
      by_cases hp : p ⊆ s
      · rw [if_pos hp, if_neg (fun hq => hs (hsub.mp ⟨hp, hq⟩).2), mul_zero]
      · rw [if_neg hp]
  · rw [if_neg hd]
    change (wedgeRight a) 0 s = _
    rw [map_zero]
    by_cases hp : p ⊆ s
    · rw [if_pos hp, if_neg (fun hq => hd (hsub.mp ⟨hp, hq⟩).1), mul_zero]
      rfl
    · rw [if_neg hp]
      rfl

private theorem wedge_assoc (a b c : Coeff n) :
    wedge (wedge a b) c = wedge a (wedge b c) := by
  classical
  nth_rw 1 2 [← LinearMap.sum_single_apply (fun _ => ℂ) a]
  nth_rw 1 2 [← LinearMap.sum_single_apply (fun _ => ℂ) b]
  change wedgeRight c (wedgeRight (∑ i, Pi.single i (b i)) (∑ i, Pi.single i (a i))) =
    wedgeRight (wedgeLeft (∑ i, Pi.single i (b i)) c) (∑ i, Pi.single i (a i))
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change wedgeRight c (wedgeLeft (Pi.single p (a p)) (∑ i, Pi.single i (b i))) =
    wedgeLeft (Pi.single p (a p)) (wedgeRight c (∑ i, Pi.single i (b i)))
  simp only [map_sum]
  exact Finset.sum_congr rfl fun q _ => wedge_assoc_basis p q (a p) (b q) c

private theorem wedge_empty_left (c : ℂ) (a : Coeff n) :
    wedge (scalarCoeff n c) a = c • a := by
  funext s
  simp [scalarCoeff, wedge_basis, wedgeSign]

private theorem wedge_pullback (A : MetricMatrix n) (a b : Coeff n) :
    wedge (pullback A a) (pullback A b) = pullback A (wedge a b) := by
  classical
  suffices h : ∀ t c, wedge (pullback A (Pi.single t c)) (pullback A b) =
      pullback A (wedge (Pi.single t c) b) by
    rw [← LinearMap.sum_single_apply (fun _ => ℂ) a]
    change wedgeRight (pullback A b) (pullback A _) = pullback A (wedgeRight b _)
    simp only [map_sum]
    exact Finset.sum_congr rfl (fun t _ => h t (a t))
  intro t c
  induction t using Finset.induction_on_min with
  | empty =>
    change wedge (pullback A (scalarCoeff n c)) (pullback A b) =
      pullback A (wedge (scalarCoeff n c) b)
    have hs : pullback A (scalarCoeff n c) = scalarCoeff n c := pullback_scalar A c
    rw [hs, wedge_empty_left, wedge_empty_left, map_smul]
  | insert i t hi ih =>
    have hit : Disjoint ({i} : Finset (Axis n)) t :=
      Finset.disjoint_singleton_left.mpr (fun h => (lt_irrefl i) (hi i h))
    have hsign : wedgeSign {i} t = 1 := by
      have he : t.filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun j hj => (hi j hj).not_gt)
      simp [wedgeSign, he]
    let e : Coeff n := Pi.single {i} 1
    have hel : ∀ t, t.card ≠ 1 → e t = 0 := by
      intro t h
      exact Pi.single_eq_of_ne (fun h' : t = {i} => h (by rw [h', Finset.card_singleton])) 1
    have he : wedge e (Pi.single t c) = Pi.single (insert i t) c := by
      change wedge (Pi.single {i} 1) (Pi.single t c) = _
      rw [wedge_basis_basis, if_pos hit, hsign, one_mul, one_mul, Finset.singleton_union]
    rw [← he, ← wedge_degree_one_pullback A e _ hel, wedge_assoc, ih,
      wedge_degree_one_pullback A e _ hel, ← wedge_assoc]

end WedgeCoordinates


open scoped Matrix

section StarCoordinates

variable {n : ℕ}

private theorem minorDet_transpose (A : MetricMatrix n) (s t : Finset (Axis n)) :
    minorDet Aᵀ s t = minorDet A t s := by
  unfold minorDet
  by_cases h : s.card = t.card
  · rw [dif_pos h.symm, dif_pos h]
    let e : Fin s.card ≃ Fin t.card := finCongr h
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.det_transpose]
    congr 1
  · rw [dif_neg (Ne.symm h), dif_neg h]

private noncomputable def coeffDot (a b : Coeff n) : ℂ := ∑ s, a s * b s

private theorem coeffDot_comm (a b : Coeff n) : coeffDot a b = coeffDot b a := by
  unfold coeffDot
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem coeffDot_pullback (A : MetricMatrix n) (a b : Coeff n) :
    coeffDot (pullback A a) b = coeffDot a (pullback Aᵀ b) := by
  change (∑ s, (∑ t, (minorDet A t s : ℂ) * a t) * b s) =
    ∑ t, a t * (∑ s, (minorDet Aᵀ s t : ℂ) * b s)
  simp only [Finset.sum_mul, Finset.mul_sum, minorDet_transpose]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

private theorem wedgeSign_sq (s t : Finset (Axis n)) :
    wedgeSign s t * wedgeSign s t = 1 := by
  unfold wedgeSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private theorem wedge_hodgeStar_top (G : MetricMatrix n) (a b : Coeff n) :
    wedge b (hodgeStar G a) Finset.univ =
      (Real.sqrt G.det : ℂ) * coeffDot a (pullback G⁻¹ b) := by
  rw [coeffDot_comm a _, coeffDot_pullback]
  change (∑ t ∈ Finset.univ.powerset, wedgeSign t (Finset.univ \ t) * b t *
      hodgeStar G a (Finset.univ \ t)) =
    (Real.sqrt G.det : ℂ) * ∑ t, b t * pullback (G⁻¹)ᵀ a t
  rw [Finset.mul_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hodgeStar, ← Finset.compl_eq_univ_sdiff, compl_compl]
  change wedgeSign t tᶜ * b t * (wedgeSign t tᶜ * (Real.sqrt G.det : ℂ) *
      ∑ r, (minorDet G⁻¹ t r : ℂ) * a r) =
      (Real.sqrt G.det : ℂ) * (b t * ∑ r, (minorDet (G⁻¹)ᵀ r t : ℂ) * a r)
  simp only [minorDet_transpose]
  conv_lhs =>
    rw [show ∀ x y z w : ℂ, x * y * (x * z * w) = (x * x) * (z * (y * w)) by
      intro x y z w
      ring]
  rw [wedgeSign_sq, one_mul]

private theorem wedge_top_separates {a b : Coeff n}
    (h : ∀ c, wedge c a Finset.univ = wedge c b Finset.univ) : a = b := by
  funext s
  have he := h (Pi.single sᶜ 1)
  simp only [wedge_basis, if_pos (Finset.subset_univ _), ← Finset.compl_eq_univ_sdiff,
    compl_compl, mul_one] at he
  exact mul_left_cancel₀ (wedgeSign_ne_zero _ _) he

private theorem pullback_top (A : MetricMatrix n) (a : Coeff n) :
    pullback A a Finset.univ = (A.det : ℂ) * a Finset.univ := by
  classical
  change ∑ t, (minorDet A t Finset.univ : ℂ) * a t = _
  rw [Finset.sum_eq_single Finset.univ]
  · rw [minorDet_univ_univ]
  · intro t _ ht
    have he : ¬ (Finset.univ : Finset (Axis n)).card = t.card := fun h =>
      ht (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) h.le)
    simp only [minorDet, dif_neg he, Complex.ofReal_zero, zero_mul]
  · simp

private theorem hodgeStar_pullback (G H A : MetricMatrix n) (hG : G = Aᵀ * H * A)
    (hHp : H.PosDef) (hA : 0 < A.det) (a : Coeff n) :
    hodgeStar G (pullback A a) = pullback A (hodgeStar H a) := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr hHp.det_pos.ne'
  have hGu : IsUnit G.det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hAu.mul hHu).mul hAu
  have hvol : Real.sqrt G.det = A.det * Real.sqrt H.det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show A.det * H.det * A.det = A.det ^ 2 * H.det by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le]
  have hmetric : A * G⁻¹ * Aᵀ = H⁻¹ := by
    have hmul : A * G⁻¹ * Aᵀ * H = 1 := calc
      A * G⁻¹ * Aᵀ * H = A * G⁻¹ * (Aᵀ * H * A) * A⁻¹ := by
        simp only [mul_assoc, Matrix.mul_nonsing_inv A hAu, mul_one]
      _ = 1 := by rw [← hG, mul_assoc A, Matrix.nonsing_inv_mul G hGu, mul_one,
        Matrix.mul_nonsing_inv A hAu]
    calc
      A * G⁻¹ * Aᵀ = (A * G⁻¹ * Aᵀ * H) * H⁻¹ := by
        rw [mul_assoc (A * G⁻¹ * Aᵀ), Matrix.mul_nonsing_inv H hHu, mul_one]
      _ = H⁻¹ := by rw [hmul, one_mul]
  apply wedge_top_separates
  intro c
  let b := pullback A⁻¹ c
  have hb : pullback A b = c := by
    change pullback A (pullback A⁻¹ c) = c
    rw [← pullback_mul, Matrix.nonsing_inv_mul A hAu, pullback_one]
  rw [← hb, wedge_hodgeStar_top, wedge_pullback, pullback_top, wedge_hodgeStar_top,
    coeffDot_pullback, ← pullback_mul, ← pullback_mul, ← mul_assoc, hmetric,
    hvol, Complex.ofReal_mul, mul_assoc]

end StarCoordinates

section MetricCoordinates

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M]

private theorem transition_smoothAt {e f : Charts n M} {x : Model n}
    (hx : x ∈ (transition e f).source) : ContDiffAt ℂ ∞ (transition e f) x :=
  (transition_contDiff e f x hx).contDiffAt ((transition e f).open_source.mem_nhds hx)

private theorem transition_fderiv {e f : Charts n M} {x : Model n}
    (hx : x ∈ (transition e f).source) :
    fderiv ℝ (transition e f) x = (fderiv ℂ (transition e f) x).restrictScalars ℝ := by
  have h := (transition_smoothAt hx).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  exact h.fderiv_restrictScalars (𝕜 := ℝ)

private theorem derivativeMatrix_transition {e f : Charts n M} {x : Model n}
    (hx : x ∈ (transition e f).source) :
    derivativeMatrix (transition e f) x =
      matrixOfMap ((fderiv ℂ (transition e f) x).restrictScalars ℝ) := by
  change matrixOfMap (fderiv ℝ (transition e f) x) = _
  rw [transition_fderiv hx]

private theorem metricEval_axis (G : MetricMatrix n) (i j : Axis n) :
    metricEval G (axisVector i) (axisVector j) = G i j := by
  classical
  simp [metricEval, ← coordinateEquiv_apply, coordinateEquiv_axis, Pi.single_apply,
    ite_mul, mul_ite]

private theorem metric_congruence (g : KahlerMetric (n := n) M)
    {e f : Charts n M} {x : Model n} (hx : x ∈ (transition e f).source) :
    g.matrix e x = (derivativeMatrix (transition e f) x)ᵀ *
      g.matrix f (transition e f x) * derivativeMatrix (transition e f) x := by
  ext i j
  rw [← metricEval_axis (g.matrix e x) i j,
    g.compatible e f x hx (axisVector i) (axisVector j)]
  simp only [metricEval, derivativeMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem transition_det_pos (g : KahlerMetric (n := n) M)
    {e f : Charts n M} {x : Model n} (hx : x ∈ (transition e f).source) :
    0 < (derivativeMatrix (transition e f) x).det := by
  have hnonneg := matrixOfMap_complex_det_nonneg (fderiv ℂ (transition e f) x)
  rw [← derivativeMatrix_transition hx] at hnonneg
  have hne := (metric_det_pos g e x (transition_mem_targets hx).1).ne'
  rw [metric_congruence g hx, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hne
  exact lt_of_le_of_ne hnonneg (fun h => hne (by simp [← h]))

private theorem metricEval_add_left (G : MetricMatrix n) (x y z : Model n) :
    metricEval G (x + y) z = metricEval G x z + metricEval G y z := by
  simp only [metricEval, ← coordinateEquiv_apply, map_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

private theorem metricEval_add_right (G : MetricMatrix n) (x y z : Model n) :
    metricEval G x (y + z) = metricEval G x y + metricEval G x z := by
  simp only [metricEval, ← coordinateEquiv_apply, map_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

private theorem metricEval_smul_left (G : MetricMatrix n) (c : ℝ) (x y : Model n) :
    metricEval G (c • x) y = c * metricEval G x y := by
  simp only [metricEval, ← coordinateEquiv_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

private theorem metricEval_smul_right (G : MetricMatrix n) (c : ℝ) (x y : Model n) :
    metricEval G x (c • y) = c * metricEval G x y := by
  simp only [metricEval, ← coordinateEquiv_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricEval_symm (G : MetricMatrix n) (h : ∀ i j, G i j = G j i)
    (x y : Model n) : metricEval G x y = metricEval G y x := by
  unfold metricEval
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h j i]
    ring

private theorem complexStructure_sq (z : Model n) :
    complexStructure (complexStructure z) = (-1 : ℝ) • z := by
  funext j
  simp [complexStructure, ← mul_assoc, Complex.I_mul_I, Complex.real_smul]

private theorem metricEval_complex_diagonal (G : MetricMatrix n)
    (hs : ∀ i j, G i j = G j i)
    (hh : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w)
    (z : Model n) : metricEval G (complexStructure z) z = 0 := by
  have h := hh z (complexStructure z)
  rw [complexStructure_sq, metricEval_smul_right, neg_one_mul,
    metricEval_symm G hs z (complexStructure z)] at h
  linarith

private theorem complexStructure_eq_map (z : Model n) :
    complexStructure z = complexAxisMap n 1 z := by rw [complexAxisMap_apply, one_smul]

private noncomputable def kahlerAltReal (G : MetricMatrix n)
    (hd : ∀ z, metricEval G (complexStructure z) z = 0) :
    ContinuousAlternatingMap ℝ (Model n) ℝ (Fin 2) where
  toFun v := metricEval G (complexStructure (v 0)) (v 1)
  map_update_add' v i x y := by
    classical
    fin_cases i
    · simp [Function.update, complexStructure_eq_map, map_add, metricEval_add_left]
    · simpa [Function.update] using metricEval_add_right G (complexStructure (v 0)) x y
  map_update_smul' v i c x := by
    classical
    fin_cases i
    · simp [Function.update, complexStructure_eq_map, map_smul, metricEval_smul_left]
    · simpa [Function.update] using metricEval_smul_right G c (complexStructure (v 0)) x
  map_eq_zero_of_eq' v i j he hne := by
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.zero_eta, Fin.isValue, ne_eq, not_true_eq_false]
    all_goals first | exact (hne rfl).elim | exact he ▸ hd _ | exact he.symm ▸ hd _
  cont := by
    change Continuous (fun v : Fin 2 → Model n => metricEval G (complexStructure (v 0)) (v 1))
    have hj : complexStructure (n := n) = complexAxisMap n 1 := by
      funext z
      rw [complexAxisMap_apply, one_smul]
    simp only [metricEval, ← coordinateCLM_apply, hj]
    fun_prop

private noncomputable def kahlerAlt (G : MetricMatrix n)
    (hd : ∀ z, metricEval G (complexStructure z) z = 0) :
    ContinuousAlternatingMap ℝ (Model n) ℂ (Fin 2) :=
  Complex.ofRealCLM.compContinuousAlternatingMap (kahlerAltReal G hd)

private theorem asAlt_kahler (G : MetricMatrix n)
    (hd : ∀ z, metricEval G (complexStructure z) z = 0) :
    asAlt 2 (kahlerForm G) = kahlerAlt G hd := by
  apply alt_ext_axis
  intro s hs
  rw [asAlt_axis _ _ hs]
  unfold kahlerForm
  rw [dif_pos hs]
  rfl

private theorem kahlerForm_transition (g : KahlerMetric (n := n) M)
    {e f : Charts n M} {x : Model n} (hx : x ∈ (transition e f).source) :
    kahlerForm (g.matrix e x) = pullback (derivativeMatrix (transition e f) x)
      (kahlerForm (g.matrix f (transition e f x))) := by
  funext s
  by_cases hs : s.card = 2
  · obtain ⟨he, hf⟩ := transition_mem_targets hx
    have hde := metricEval_complex_diagonal _ (g.symmetric e x he) (g.hermitian e x he)
    have hdf := metricEval_complex_diagonal _ (g.symmetric f _ hf) (g.hermitian f _ hf)
    rw [← asAlt_axis (kahlerForm (g.matrix e x)) s hs, ← asAlt_axis (pullback _ _) s hs,
      derivativeMatrix_transition hx, asAlt_comp, asAlt_kahler _ hde, asAlt_kahler _ hdf]
    let u := axisVector (s.orderEmbOfFin hs 0)
    let v := axisVector (s.orderEmbOfFin hs 1)
    let D := fderiv ℂ (transition e f) x
    change (metricEval (g.matrix e x) (complexStructure u) v : ℂ) =
      (metricEval (g.matrix f (transition e f x)) (complexStructure (D u)) (D v) : ℂ)
    rw [complexStructure_comm, g.compatible e f x hx, transition_fderiv hx]
    rfl
  · change kahlerForm (g.matrix e x) s = ∑ t, (minorDet _ t s : ℂ) * kahlerForm _ t
    rw [kahlerForm, dif_neg hs]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    by_cases ht : s.card = t.card
    · simp [kahlerForm, ← ht, hs]
    · simp [minorDet, ht]

end MetricCoordinates

section GlobalCoordinates

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M]

private noncomputable def pointwiseEnd (F : Charts n M → Model n → Coeff n →ₗ[ℂ] Coeff n)
    (hs : ∀ (a : Forms (n := n) M) e s,
      ContDiffOn ℝ ∞ (fun x => F e x (a.val e x) s) e.val.target)
    (hc : ∀ (a : Forms (n := n) M) e f x, x ∈ (transition e f).source →
      F e x (a.val e x) = pullback (derivativeMatrix (transition e f) x)
        (F f (transition e f x) (a.val f (transition e f x)))) :
    FormEnd (n := n) M where
  toFun a := ⟨fun e x => F e x (a.val e x),
    hs a, fun e x hx => by
      change F e x (a.val e x) = 0
      rw [a.property.2.1 e x hx, map_zero], hc a⟩
  map_add' a b := by
    apply Subtype.ext
    funext e x
    exact map_add (F e x) (a.val e x) (b.val e x)
  map_smul' c a := by
    apply Subtype.ext
    funext e x
    exact map_smul (F e x) c (a.val e x)

private noncomputable def jEnd (c : ℝ) : FormEnd (n := n) M :=
  pointwiseEnd (fun _ _ => pullComplexStructure c)
    (fun a e => smooth_pullback _ _ (a.property.1 e)) (by
      intro a e f x hx
      rw [a.property.2.2 e f x hx, derivativeMatrix_transition hx, pullComplexStructure_commute])

private theorem jEnd_apply (c : ℝ) (a : Forms (n := n) M) (e : Charts n M) (x : Model n) :
    (jEnd c a).val e x = pullComplexStructure c (a.val e x) := rfl

private noncomputable def starLinear (G : MetricMatrix n) : Coeff n →ₗ[ℂ] Coeff n where
  toFun := hodgeStar G
  map_add' a b := by
    funext s
    simp [hodgeStar, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext s
    simp only [hodgeStar, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [mul_left_comm _ c, ← Finset.mul_sum]

private noncomputable def starEnd (g : KahlerMetric (n := n) M) : FormEnd (n := n) M :=
  pointwiseEnd (fun e x => starLinear (g.matrix e x))
    (fun a e => smooth_hodgeStar (g.matrix e) (g.smooth e)
      (fun x hx => (metric_det_pos g e x hx).ne') _ (a.property.1 e)) (by
      intro a e f x hx
      change hodgeStar (g.matrix e x) (a.val e x) =
        pullback _ (hodgeStar (g.matrix f (transition e f x)) (a.val f (transition e f x)))
      rw [a.property.2.2 e f x hx]
      exact hodgeStar_pullback _ _ _ (metric_congruence g hx)
        (metric_posDef g f _ (transition_mem_targets hx).2) (transition_det_pos g hx) _)

private theorem starEnd_apply (g : KahlerMetric (n := n) M) (a : Forms (n := n) M)
    (e : Charts n M) (x : Model n) :
    (starEnd g a).val e x = hodgeStar (g.matrix e x) (a.val e x) := rfl

private noncomputable def lefschetzEnd (g : KahlerMetric (n := n) M) : FormEnd (n := n) M :=
  pointwiseEnd (fun e x => wedgeLeft (kahlerForm (g.matrix e x)))
    (fun a e => smooth_wedge _ _ (smooth_kahlerForm _ (g.smooth e)) (a.property.1 e)) (by
      intro a e f x hx
      change wedge (kahlerForm (g.matrix e x)) (a.val e x) =
        pullback _ (wedge (kahlerForm (g.matrix f (transition e f x))) (a.val f (transition e f x)))
      rw [kahlerForm_transition g hx, a.property.2.2 e f x hx, wedge_pullback])

private theorem lefschetzEnd_apply (g : KahlerMetric (n := n) M) (a : Forms (n := n) M)
    (e : Charts n M) (x : Model n) :
    (lefschetzEnd g a).val e x = wedge (kahlerForm (g.matrix e x)) (a.val e x) := rfl

private theorem exteriorD_add {a b : Model n → Coeff n} {x : Model n}
    (ha : ∀ s, DifferentiableAt ℝ (fun y => a y s) x)
    (hb : ∀ s, DifferentiableAt ℝ (fun y => b y s) x) :
    exteriorD (fun y => a y + b y) x = exteriorD a x + exteriorD b x := by
  funext s
  change (∑ j ∈ s, wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => a y (s.erase j) + b y (s.erase j)) x (axisVector j)) = _
  simp_rw [fderiv_fun_add (ha _) (hb _), ContinuousLinearMap.add_apply,
    mul_add, Finset.sum_add_distrib]
  rfl

private theorem exteriorD_smul (c : ℂ) (a : Model n → Coeff n) (x : Model n) :
    exteriorD (fun y => c • a y) x = c • exteriorD a x := by
  funext s
  change (∑ j ∈ s, wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => c • a y (s.erase j)) x (axisVector j)) = _
  change (∑ j ∈ s, wedgeSign {j} (s.erase j) *
      fderiv ℝ (fun y => c • a y (s.erase j)) x (axisVector j)) =
    c * (∑ j ∈ s, wedgeSign {j} (s.erase j) * fderiv ℝ (fun y => a y (s.erase j)) x (axisVector j))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : fderiv ℝ (fun y => c • a y (s.erase j)) x =
      c • fderiv ℝ (fun y => a y (s.erase j)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => a y (s.erase j)) c) x
  rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_left_comm]

private noncomputable def exteriorEnd : FormEnd (n := n) M where
  toFun a := ⟨coefficientFamily (fun _ => exteriorD) a,
    coefficientFamily_mem _ a
      (fun e => smooth_exteriorD e.val.open_target _ (a.property.1 e)) (by
      intro e f x hx
      obtain ⟨he, hf⟩ := transition_mem_targets hx
      apply exteriorD_natural f.val.open_target hf (a.property.1 f)
        (fun s => (a.property.1 e s x he).contDiffAt (e.val.open_target.mem_nhds he))
      · filter_upwards [(transition e f).open_source.mem_nhds hx] with y hy
        exact a.property.2.2 e f y hy
      · exact (transition_smoothAt hx).restrict_scalars (𝕜 := ℝ))⟩
  map_add' a b := by
    apply forms_ext_target
    intro e x hx
    change coefficientFamily (fun _ => exteriorD) (a + b) e x =
      coefficientFamily (fun _ => exteriorD) a e x + coefficientFamily (fun _ => exteriorD) b e x
    simp only [coefficientFamily_apply _ _ _ _ hx]
    apply exteriorD_add
    · intro s
      exact ((a.property.1 e s x hx).contDiffAt (e.val.open_target.mem_nhds hx)).differentiableAt (by simp)
    · intro s
      exact ((b.property.1 e s x hx).contDiffAt (e.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  map_smul' c a := by
    apply forms_ext_target
    intro e x hx
    change coefficientFamily (fun _ => exteriorD) (c • a) e x =
      c • coefficientFamily (fun _ => exteriorD) a e x
    simp only [coefficientFamily_apply _ _ _ _ hx]
    exact exteriorD_smul c _ _

private theorem exteriorEnd_apply (a : Forms (n := n) M) (e : Charts n M) (x : Model n)
    (hx : x ∈ e.val.target) : (exteriorEnd a).val e x = exteriorD (a.val e) x :=
  coefficientFamily_apply (fun _ => exteriorD) a e x hx

private noncomputable def codifferentialEnd (g : KahlerMetric (n := n) M) :
    FormEnd (n := n) M := -(starEnd g * exteriorEnd * starEnd g)

private theorem codifferentialEnd_apply (g : KahlerMetric (n := n) M)
    (a : Forms (n := n) M) (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
    (codifferentialEnd g a).val e x = localCodifferential (g.matrix e) (a.val e) x := by
  change -(starEnd g (exteriorEnd (starEnd g a))).val e x = _
  rw [starEnd_apply, exteriorEnd_apply _ _ _ hx]
  rfl

private noncomputable def dolbeaultEnd (sgn : ℂ) : FormEnd (n := n) M :=
  let d : FormEnd (n := n) M := exteriorEnd
  let j : ℝ → FormEnd (n := n) M := jEnd
  (1 / 2 : ℂ) • (d + (sgn * Complex.I) • (j (-1) * d * j 1))

private theorem dolbeaultEnd_apply (sgn : ℂ) (a : Forms (n := n) M)
    (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
    (dolbeaultEnd sgn a).val e x = localDolbeault sgn (a.val e) x := by
  change (1 / 2 : ℂ) • ((exteriorEnd a).val e x +
    (sgn * Complex.I) • (jEnd (-1) (exteriorEnd (jEnd 1 a))).val e x) = _
  rw [jEnd_apply, exteriorEnd_apply _ _ _ hx, exteriorEnd_apply _ _ _ hx]
  rfl

private noncomputable def dolbeaultAdjointEnd (g : KahlerMetric (n := n) M) (sgn : ℂ) :
    FormEnd (n := n) M :=
  (1 / 2 : ℂ) • (codifferentialEnd g -
    (sgn * Complex.I) • (jEnd (-1) * codifferentialEnd g * jEnd 1))

private theorem dolbeaultAdjointEnd_apply (g : KahlerMetric (n := n) M) (sgn : ℂ)
    (a : Forms (n := n) M) (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
    (dolbeaultAdjointEnd g sgn a).val e x = localDolbeaultAdjoint sgn (g.matrix e) (a.val e) x := by
  change (1 / 2 : ℂ) • ((codifferentialEnd g a).val e x -
    (sgn * Complex.I) • (jEnd (-1) (codifferentialEnd g (jEnd 1 a))).val e x) = _
  rw [jEnd_apply, codifferentialEnd_apply _ _ _ _ hx, codifferentialEnd_apply _ _ _ _ hx]
  rfl

private noncomputable def gluedOperators (g : KahlerMetric (n := n) M) : Operators g where
  dolbeault := dolbeaultEnd 1
  partialBar := dolbeaultEnd (-1)
  partialAdjoint := dolbeaultAdjointEnd g 1
  partialBarAdjoint := dolbeaultAdjointEnd g (-1)
  lefschetz := lefschetzEnd g
  dualLefschetz := parityEnd * starEnd g * lefschetzEnd g * starEnd g
  grading := parityEnd
  partial_apply := dolbeaultEnd_apply 1
  partialBar_apply := dolbeaultEnd_apply (-1)
  partialAdjoint_apply := dolbeaultAdjointEnd_apply g 1
  partialBarAdjoint_apply := dolbeaultAdjointEnd_apply g (-1)
  lefschetz_apply a e x _ := lefschetzEnd_apply g a e x
  dualLefschetz_apply _ _ _ _ := rfl
  grading_apply _ _ _ _ := rfl

end GlobalCoordinates

section DolbeaultCoordinates

variable {n : ℕ}

private noncomputable def exteriorAlong (D : Model n →L[ℝ] Model n)
    (a : Model n → Coeff n) (x : Model n) : Coeff n :=
  fun s => ∑ j ∈ s, wedgeSign {j} (s.erase j) *
    fderiv ℝ (fun y => a y (s.erase j)) x (D (axisVector j))

private theorem exteriorAlong_add (D E : Model n →L[ℝ] Model n)
    (a : Model n → Coeff n) (x : Model n) :
    exteriorAlong (D + E) a x = exteriorAlong D a x + exteriorAlong E a x := by
  funext s
  simp only [exteriorAlong, ContinuousLinearMap.add_apply, map_add, mul_add,
    Finset.sum_add_distrib, Pi.add_apply]

private theorem exteriorAlong_conjugate (D E : Model n →L[ℝ] Model n)
    (h : E.comp D = ContinuousLinearMap.id ℝ (Model n))
    {a : Model n → Coeff n} {x : Model n}
    (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    pullback (matrixOfMap D) (exteriorD (fun y => pullback (matrixOfMap E) (a y)) x) =
      exteriorAlong D a x := by
  classical
  set b := fun y => pullback (matrixOfMap E) (a y) with hb
  funext s
  cases hs : s.card with
  | zero =>
    rw [Finset.card_eq_zero.mp hs, pullback_empty]
    simp [exteriorD, exteriorAlong]
  | succ k =>
    have hd : DifferentiableAt ℝ (fun y => asAlt k (b y)) x := by
      apply (smoothAt_asAlt (a := b) (k := k) _).differentiableAt (by simp)
      intro t
      change ContDiffAt ℝ ∞ (fun y => ∑ r, (minorDet (matrixOfMap E) r t : ℂ) * a y r) x
      exact ContDiffAt.sum (fun r _ => contDiffAt_const.mul (ha r))
    rw [← asAlt_axis (pullback _ _) s hs, asAlt_comp, asAlt_exteriorD hd]
    let v : Fin (k + 1) → Model n := fun i => axisVector (s.orderEmbOfFin hs i)
    change extDeriv (fun y => asAlt k (b y)) x (D ∘ v) = _
    rw [extDeriv_apply hd, exteriorAlong]
    have hsum (F : Axis n → ℂ) : (∑ j ∈ s, F j) = ∑ i, F (s.orderEmbOfFin hs i) := by
      calc
        (∑ j ∈ s, F j) = ∑ j ∈ Finset.univ.map (s.orderEmbOfFin hs).toEmbedding, F j := by simp
        _ = _ := Finset.sum_map _ _ _
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    have hε : wedgeSign {s.orderEmbOfFin hs i} (s.erase (s.orderEmbOfFin hs i)) =
        (-1 : ℂ) ^ i.val := by
      unfold wedgeSign
      rw [Finset.sum_singleton, wedgeSign_orderEmb_single]
    obtain ⟨he, hh⟩ := orderEmb_erase s hs i
    have hfun : (fun y => asAlt k (b y) (i.removeNth (D ∘ v))) =
        (fun y => a y (s.erase (s.orderEmbOfFin hs i))) := by
      funext y
      rw [hb, asAlt_comp]
      have hvec : (fun j => E (i.removeNth (D ∘ v) j)) =
          fun j => axisVector ((s.erase (s.orderEmbOfFin hs i)).orderEmbOfFin he j) := by
        funext j
        change (E.comp D) (v (i.succAbove j)) = _
        rw [h]
        exact congrArg axisVector (congrFun hh j)
      change asAlt k (a y) (fun j => E (i.removeNth (D ∘ v) j)) = _
      rw [hvec, asAlt_axis]
    rw [hfun]
    simp only [RelEmbedding.coe_toEmbedding, hε, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    rfl

private noncomputable def scalarCLM (n : ℕ) (c : ℂ) : Model n →L[ℂ] Model n :=
  c • ContinuousLinearMap.id ℂ (Model n)

private noncomputable def realScalarCLM (n : ℕ) (c : ℂ) : Model n →L[ℝ] Model n :=
  (scalarCLM n c).restrictScalars ℝ

private theorem realScalarCLM_mul (c d : ℂ) :
    realScalarCLM n (c * d) = (realScalarCLM n c).comp (realScalarCLM n d) := by
  ext1 z
  exact mul_smul c d z

private theorem realScalarCLM_add (c d : ℂ) :
    realScalarCLM n (c + d) = realScalarCLM n c + realScalarCLM n d := by
  ext1 z
  exact add_smul c d z

private theorem realScalarCLM_one : realScalarCLM n 1 = ContinuousLinearMap.id ℝ (Model n) := by
  ext1 z
  exact one_smul ℂ z

private theorem realScalarCLM_eq (c : ℝ) :
    realScalarCLM n ((c : ℂ) * Complex.I) = complexAxisMap n c := by
  ext1 z
  change ((c : ℂ) * Complex.I) • z = (c : ℂ) • Complex.I • z
  exact mul_smul _ _ _

private theorem matrixOfMap_id :
    matrixOfMap (ContinuousLinearMap.id ℝ (Model n)) = 1 := by
  rw [matrixOfMap_eq]
  change LinearMap.toMatrix (axisBasis n) (axisBasis n) (LinearMap.id : Model n →ₗ[ℝ] Model n) = 1
  simp

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M]

private noncomputable def scalarPullEnd (c : ℂ) : FormEnd (n := n) M :=
  pointwiseEnd (fun _ _ => pullback (matrixOfMap (realScalarCLM n c)))
    (fun a e => smooth_pullback _ _ (a.property.1 e)) (by
      intro a e f x hx
      change pullback (matrixOfMap (realScalarCLM n c)) (a.val e x) =
        pullback _ (pullback (matrixOfMap (realScalarCLM n c)) (a.val f (transition e f x)))
      rw [a.property.2.2 e f x hx, derivativeMatrix_transition hx, ← pullback_mul, ← pullback_mul,
        ← matrixOfMap_comp, ← matrixOfMap_comp]
      apply congrArg (fun D : Model n →L[ℝ] Model n => pullback (matrixOfMap D) (a.val f (transition e f x)))
      ext1 z
      exact map_smul (fderiv ℂ (transition e f) x) c z)

private theorem scalarPullEnd_apply (c : ℂ) (a : Forms (n := n) M) (e : Charts n M) (x : Model n) :
    (scalarPullEnd c a).val e x = pullback (matrixOfMap (realScalarCLM n c)) (a.val e x) := rfl

private theorem scalarPullEnd_jEnd (c : ℝ) :
    (scalarPullEnd ((c : ℂ) * Complex.I) : FormEnd (n := n) M) = jEnd c := by
  ext1 a
  apply forms_ext_target
  intro e x _
  rw [scalarPullEnd_apply, realScalarCLM_eq, complexAxisMap_matrix, jEnd_apply]
  rfl

private theorem exteriorEnd_sq : (exteriorEnd : FormEnd (n := n) M) * exteriorEnd = 0 := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change (exteriorEnd (exteriorEnd a)).val e x = 0
  rw [exteriorEnd_apply _ _ _ hx]
  have he : (exteriorEnd a).val e =ᶠ[𝓝 x] exteriorD (a.val e) :=
    Filter.mem_of_superset (e.val.open_target.mem_nhds hx) (fun y hy => exteriorEnd_apply a e y hy)
  rw [exteriorD_congr he]
  exact exteriorD_sq (fun s => (a.property.1 e s x hx).contDiffAt (e.val.open_target.mem_nhds hx))

private theorem scalarPullEnd_inv (c : ℂ) (hc : c ≠ 0) :
    (scalarPullEnd c⁻¹ : FormEnd (n := n) M) * scalarPullEnd c = 1 := by
  ext1 a
  apply forms_ext_target
  intro e x _
  change (scalarPullEnd c⁻¹ (scalarPullEnd c a)).val e x = a.val e x
  rw [scalarPullEnd_apply, scalarPullEnd_apply, ← pullback_mul, ← matrixOfMap_comp,
    ← realScalarCLM_mul, mul_inv_cancel₀ hc, realScalarCLM_one, matrixOfMap_id, pullback_one]

private noncomputable def exteriorScaledEnd (c : ℂ) : FormEnd (n := n) M :=
  scalarPullEnd c * exteriorEnd * scalarPullEnd c⁻¹

private theorem exteriorScaledEnd_apply (c : ℂ) (hc : c ≠ 0) (a : Forms (n := n) M)
    (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
    (exteriorScaledEnd c a).val e x = exteriorAlong (realScalarCLM n c) (a.val e) x := by
  change (scalarPullEnd c (exteriorEnd (scalarPullEnd c⁻¹ a))).val e x = _
  rw [scalarPullEnd_apply, exteriorEnd_apply _ _ _ hx]
  have he : (scalarPullEnd c⁻¹ a).val e = fun y =>
      pullback (matrixOfMap (realScalarCLM n c⁻¹)) (a.val e y) := by
    funext y
    exact scalarPullEnd_apply c⁻¹ a e y
  rw [he]
  refine exteriorAlong_conjugate _ _ ?_
    (fun s => (a.property.1 e s x hx).contDiffAt (e.val.open_target.mem_nhds hx))
  rw [← realScalarCLM_mul, inv_mul_cancel₀ hc, realScalarCLM_one]

private theorem exteriorScaledEnd_sq (c : ℂ) (hc : c ≠ 0) :
    (exteriorScaledEnd c : FormEnd (n := n) M) * exteriorScaledEnd c = 0 := by
  unfold exteriorScaledEnd
  have he : (scalarPullEnd c⁻¹ : FormEnd (n := n) M) * scalarPullEnd c = 1 := scalarPullEnd_inv c hc
  calc
    _ = scalarPullEnd c * exteriorEnd * (scalarPullEnd c⁻¹ * scalarPullEnd c) *
        exteriorEnd * scalarPullEnd c⁻¹ := by noncomm_ring
    _ = _ := by rw [he, mul_one, mul_assoc (scalarPullEnd c), exteriorEnd_sq, mul_zero, zero_mul]

private theorem nonzero_one_sub_I : 1 - Complex.I ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num at he

private theorem exteriorScaledEnd_add :
    (exteriorScaledEnd (1 - Complex.I) : FormEnd (n := n) M) =
      exteriorEnd + exteriorScaledEnd (-Complex.I) := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change (exteriorScaledEnd (1 - Complex.I) a).val e x =
    (exteriorEnd a).val e x + (exteriorScaledEnd (-Complex.I) a).val e x
  rw [exteriorScaledEnd_apply _ nonzero_one_sub_I _ _ _ hx,
    exteriorScaledEnd_apply _ (neg_ne_zero.mpr Complex.I_ne_zero) _ _ _ hx,
    exteriorEnd_apply _ _ _ hx, sub_eq_add_neg, realScalarCLM_add, exteriorAlong_add, realScalarCLM_one]
  rfl

private theorem exteriorScaledEnd_neg_I :
    (exteriorScaledEnd (-Complex.I) : FormEnd (n := n) M) = jEnd (-1) * exteriorEnd * jEnd 1 := by
  have he : (-Complex.I)⁻¹ = Complex.I := by
    apply inv_eq_of_mul_eq_one_left
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  unfold exteriorScaledEnd
  rw [he, ← scalarPullEnd_jEnd (-1), ← scalarPullEnd_jEnd 1]
  simp

private theorem scaled_squares_anticommutator {E : Type*} [Ring E] [Algebra ℂ E]
    (D J : E) (hd : D * D = 0) (hj : J * J = 0) (ha : D * J + J * D = 0)
    (a b : ℂ) : anticommutator (D + a • J) (D + b • J) = 0 := by
  unfold anticommutator
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hd, hj, smul_zero, zero_add, add_zero]
  calc
    _ = (a • (D * J) + b • (D * J)) + (a • (J * D) + b • (J * D)) := by abel
    _ = _ := by rw [← add_smul, ← add_smul, ← smul_add, ha, smul_zero]

private theorem dolbeault_squares :
    anticommutator (dolbeaultEnd 1 : FormEnd (n := n) M) (dolbeaultEnd 1) = 0 ∧
    anticommutator (dolbeaultEnd 1 : FormEnd (n := n) M) (dolbeaultEnd (-1)) = 0 ∧
    anticommutator (dolbeaultEnd (-1) : FormEnd (n := n) M) (dolbeaultEnd (-1)) = 0 := by
  let D : FormEnd (n := n) M := exteriorEnd
  let J : FormEnd (n := n) M := exteriorScaledEnd (-Complex.I)
  have hd : D * D = 0 := exteriorEnd_sq
  have hj : J * J = 0 := exteriorScaledEnd_sq _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hsum : (D + J) * (D + J) = 0 := by
    change ((exteriorEnd : FormEnd (n := n) M) + exteriorScaledEnd (-Complex.I)) *
      (exteriorEnd + exteriorScaledEnd (-Complex.I)) = 0
    rw [← exteriorScaledEnd_add]
    exact exteriorScaledEnd_sq _ nonzero_one_sub_I
  have ha : D * J + J * D = 0 := by
    simpa only [add_mul, mul_add, hd, hj, zero_add, add_zero, add_comm (J * D)] using hsum
  have hp (s : ℂ) : (dolbeaultEnd s : FormEnd (n := n) M) =
      (1 / 2 : ℂ) • (D + (s * Complex.I) • J) := by
    change (1 / 2 : ℂ) • (D + (s * Complex.I) • (jEnd (-1) * exteriorEnd * jEnd 1)) =
      (1 / 2 : ℂ) • (D + (s * Complex.I) • J)
    rw [← exteriorScaledEnd_neg_I]
  have hanti (s t : ℂ) : anticommutator (dolbeaultEnd s : FormEnd (n := n) M) (dolbeaultEnd t) = 0 := by
    rw [hp, hp, anticommutator_smul_left, anticommutator_smul]
    rw [scaled_squares_anticommutator D J hd hj ha, smul_zero, smul_zero]
  exact ⟨hanti 1 1, hanti 1 (-1), hanti (-1) (-1)⟩

end DolbeaultCoordinates

section ExteriorLeibniz

variable {n : ℕ}

private theorem wedgeSign_single_swap (j : Axis n) (t : Finset (Axis n))
    (hj : j ∉ t) (ht : Even t.card) : wedgeSign {j} t = wedgeSign t {j} := by
  classical
  have he : (-1 : ℂ) ^ t.card = 1 := by
    obtain ⟨k, hk⟩ := ht
    rw [hk, ← two_mul, pow_mul]
    norm_num
  have hcount : ∑ i ∈ t, (({j} : Finset (Axis n)).filter (· < i)).card = (t.filter (j < ·)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : j < i <;> simp only [Finset.filter_singleton, if_pos, if_neg, hi,
      Finset.card_singleton, Finset.card_empty, if_false]
  have hfilter : t.filter (fun i => ¬i < j) = t.filter (fun i => j < i) := by
    apply Finset.filter_congr
    intro i hi
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    exact not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left hne.symm))
  have htotal := Finset.card_filter_add_card_filter_not (s := t) (p := fun i => i < j)
  rw [hfilter] at htotal
  rw [wedgeSign, wedgeSign, Finset.sum_singleton, hcount]
  have h := pow_add (-1 : ℂ) (t.filter (· < j)).card (t.filter (j < ·)).card
  rw [htotal, he] at h
  apply mul_left_cancel₀ (pow_ne_zero (t.filter (· < j)).card (by norm_num : (-1 : ℂ) ≠ 0))
  calc
    _ = 1 := by rw [← mul_pow]; norm_num
    _ = _ := h

private theorem exteriorD_wedge_even {a b : Model n → Coeff n} {x : Model n}
    (ha : ∀ s, DifferentiableAt ℝ (fun y => a y s) x)
    (hb : ∀ s, DifferentiableAt ℝ (fun y => b y s) x)
    (hzero : ∀ t, ¬ Even t.card → a x t = 0) :
    exteriorD (fun y => wedge (a y) (b y)) x =
      wedge (exteriorD a x) (b x) + wedge (a x) (exteriorD b x) := by
  classical
  funext s
  let u (j : Axis n) (t : Finset (Axis n)) := s.erase j \ t
  let c (j : Axis n) (t : Finset (Axis n)) :=
    wedgeSign {j} (s.erase j) * wedgeSign t (u j t)
  let da (j : Axis n) (t : Finset (Axis n)) := fderiv ℝ (fun y => a y t) x (axisVector j)
  let db (j : Axis n) (t : Finset (Axis n)) := fderiv ℝ (fun y => b y t) x (axisVector j)
  have he (j : Axis n) :
      fderiv ℝ (fun y => wedge (a y) (b y) (s.erase j)) x (axisVector j) =
      ∑ t ∈ (s.erase j).powerset, wedgeSign t (u j t) *
        (da j t * b x (u j t) + a x t * db j (u j t)) := by
    unfold wedge
    rw [fderiv_fun_sum]
    · simp only [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro t _
      have heq : (fun y => wedgeSign t (s.erase j \ t) * a y t * b y (s.erase j \ t)) =
          fun y => wedgeSign t (u j t) * (a y t * b y (u j t)) := by
        funext y
        dsimp [u]
        ring
      rw [heq, fderiv_const_mul, fderiv_fun_mul (ha t) (hb (u j t))]
      swap
      · exact (ha t).mul (hb (u j t))
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.add_apply, smul_eq_mul]
      unfold da db u
      ring
    · intro t _
      exact ((differentiableAt_const _).mul (ha t)).mul (hb _)
  have hmain : exteriorD (fun y => wedge (a y) (b y)) x s =
      (∑ j ∈ s, ∑ t ∈ (s.erase j).powerset, c j t * da j t * b x (u j t)) +
      ∑ j ∈ s, ∑ t ∈ (s.erase j).powerset, c j t * a x t * db j (u j t) := by
    unfold exteriorD
    simp_rw [he, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> apply Finset.sum_congr rfl <;>
      intro t _ <;> dsimp [c] <;> ring
  rw [hmain]
  change _ = wedge (exteriorD a x) (b x) s + wedge (a x) (exteriorD b x) s
  congr 1
  · unfold wedge exteriorD
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      obtain ⟨hj, ht⟩ := Finset.mem_sigma.mp hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hj ((Finset.mem_powerset.mp ht).trans (Finset.erase_subset _ _))),
        Finset.mem_insert_self _ _⟩
    · rintro ⟨j, t⟩ ht ⟨k, p⟩ hp heq
      have hjk := congrArg (fun q : Sigma (fun _ : Finset (Axis n) => Axis n) => q.2) heq
      change j = k at hjk
      subst k
      have htj : j ∉ t := fun h => Finset.notMem_erase j s ((Finset.mem_powerset.mp (Finset.mem_sigma.mp ht).2) h)
      have hpj : j ∉ p := fun h => Finset.notMem_erase j s ((Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2) h)
      have hi := congrArg (fun q : Sigma (fun _ : Finset (Axis n) => Axis n) => q.1.erase j) heq
      simpa [Finset.erase_insert htj, Finset.erase_insert hpj] using hi
    · rintro ⟨t, j⟩ hp
      obtain ⟨ht, hj⟩ := Finset.mem_sigma.mp hp
      refine ⟨⟨j, t.erase j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mp ht hj,
        Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.mem_powerset.mp ht))⟩, ?_⟩
      rw [Finset.insert_erase hj]
    · rintro ⟨j, t⟩ hp
      obtain ⟨hj, ht⟩ := Finset.mem_sigma.mp hp
      have hsub := Finset.mem_powerset.mp ht
      have hjt : j ∉ t := fun h => Finset.notMem_erase j s (hsub h)
      have heq : s \ insert j t = u j t := by
        ext i
        simp [u, and_left_comm, and_assoc]
      have hsplit : s.erase j = t ∪ u j t := (Finset.union_sdiff_of_subset hsub).symm
      change c j t * da j t * b x (u j t) =
        (wedgeSign (insert j t) (s \ insert j t) *
          (wedgeSign {j} ((insert j t).erase j) * da j ((insert j t).erase j))) *
          b x (s \ insert j t)
      rw [heq, Finset.erase_insert hjt, ← Finset.singleton_union,
        wedgeSign_union_left _ _ _ (Finset.disjoint_singleton_left.mpr hjt)]
      have hc : c j t = wedgeSign {j} t * wedgeSign {j} (u j t) * wedgeSign t (u j t) := by
        unfold c
        rw [show wedgeSign {j} (s.erase j) = _ from
          calc
            wedgeSign {j} (s.erase j) = wedgeSign {j} (t ∪ u j t) := congrArg (wedgeSign {j}) hsplit
            _ = _ := wedgeSign_union_right _ _ _ Finset.disjoint_sdiff]
      rw [hc]
      ring
  · unfold wedge exteriorD
    simp_rw [Finset.mul_sum, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      obtain ⟨hj, ht⟩ := Finset.mem_sigma.mp hp
      have hsub := Finset.mem_powerset.mp ht
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.erase_subset _ _)),
        Finset.mem_sdiff.mpr ⟨hj, fun h => Finset.notMem_erase j s (hsub h)⟩⟩
    · rintro ⟨j, t⟩ _ ⟨k, r⟩ _ heq
      cases heq
      rfl
    · rintro ⟨t, j⟩ h
      obtain ⟨ht, hj⟩ := Finset.mem_sigma.mp h
      obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
      exact ⟨⟨j, t⟩, Finset.mem_sigma.mpr ⟨hjs, Finset.mem_powerset.mpr (by
        intro i hi
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mp ht hi⟩
        intro he
        change i = j at he
        subst i
        exact hjt hi)⟩, rfl⟩
    · rintro ⟨j, t⟩ hp
      obtain ⟨hj, ht⟩ := Finset.mem_sigma.mp hp
      have hsub := Finset.mem_powerset.mp ht
      have hjt : j ∉ t := fun h => Finset.notMem_erase j s (hsub h)
      have hjs : j ∈ s \ t := Finset.mem_sdiff.mpr ⟨hj, hjt⟩
      have heq : (s \ t).erase j = u j t := by
        ext i
        simp [u, and_left_comm, and_assoc]
      change c j t * a x t * db j (u j t) =
        wedgeSign t (s \ t) * a x t * (wedgeSign {j} ((s \ t).erase j) * db j ((s \ t).erase j))
      by_cases heven : Even t.card
      · have hl : wedgeSign {j} (s.erase j) = wedgeSign {j} t * wedgeSign {j} (u j t) := by
          have hsplit : s.erase j = t ∪ u j t := (Finset.union_sdiff_of_subset hsub).symm
          exact (congrArg (wedgeSign {j}) hsplit).trans
            (wedgeSign_union_right _ _ _ Finset.disjoint_sdiff)
        have hr : wedgeSign t (s \ t) = wedgeSign t {j} * wedgeSign t (u j t) := by
          have hsplit : s \ t = {j} ∪ u j t := by rw [← heq, Finset.singleton_union, Finset.insert_erase hjs]
          exact (congrArg (wedgeSign t) hsplit).trans
            (wedgeSign_union_right _ _ _ (Finset.disjoint_singleton_left.mpr (by simp [← heq])))
        rw [heq, hr]
        dsimp only [c]
        rw [hl, wedgeSign_single_swap _ _ hjt heven]
        ring
      · rw [hzero t heven]
        ring

end ExteriorLeibniz

section ClosedKahlerForm

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M]

private theorem kahlerForm_j (G : MetricMatrix n)
    (hs : ∀ i j, G i j = G j i)
    (hh : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w)
    (c : ℝ) (hc : c * c = 1) :
    pullComplexStructure c (kahlerForm G) = kahlerForm G := by
  funext s
  by_cases he : s.card = 2
  · have hd := metricEval_complex_diagonal G hs hh
    unfold pullComplexStructure
    rw [← complexAxisMap_matrix,
      ← asAlt_axis (pullback _ _) s he, ← asAlt_axis (kahlerForm G) s he,
      asAlt_comp, asAlt_kahler _ hd]
    let u := axisVector (s.orderEmbOfFin he 0)
    let v := axisVector (s.orderEmbOfFin he 1)
    change (metricEval G (complexStructure (complexAxisMap n c u)) (complexAxisMap n c v) : ℂ) =
      (metricEval G (complexStructure u) v : ℂ)
    rw [complexAxisMap_apply, complexAxisMap_apply]
    have hcj : complexStructure (c • complexStructure u) = c • complexStructure (complexStructure u) := by
      simp only [complexStructure_eq_map, map_smul]
    rw [hcj, metricEval_smul_left, metricEval_smul_right, ← mul_assoc, hc, one_mul, hh]
  · change (∑ t, (minorDet _ t s : ℂ) * kahlerForm G t) = kahlerForm G s
    rw [show kahlerForm G s = 0 by simp [kahlerForm, he]]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : s.card = t.card
    · simp [kahlerForm, ← ht, he]
    · simp [minorDet, ht]

private theorem lefschetz_comm_j (g : KahlerMetric (n := n) M) (c : ℝ) (hc : c * c = 1) :
    jEnd c * lefschetzEnd g = lefschetzEnd g * jEnd c := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change (jEnd c (lefschetzEnd g a)).val e x = (lefschetzEnd g (jEnd c a)).val e x
  rw [jEnd_apply, lefschetzEnd_apply, lefschetzEnd_apply, jEnd_apply]
  have hj := kahlerForm_j _ (g.symmetric e x hx) (g.hermitian e x hx) c hc
  unfold pullComplexStructure at hj ⊢
  exact (wedge_pullback _ _ _).symm.trans (congrArg
    (fun b => wedge b (pullback _ (a.val e x))) hj)

private theorem lefschetz_comm_exterior (g : KahlerMetric (n := n) M) :
    exteriorEnd * lefschetzEnd g = lefschetzEnd g * exteriorEnd := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change (exteriorEnd (lefschetzEnd g a)).val e x = (lefschetzEnd g (exteriorEnd a)).val e x
  rw [exteriorEnd_apply _ _ _ hx, lefschetzEnd_apply, exteriorEnd_apply _ _ _ hx]
  have he : (lefschetzEnd g a).val e = fun y => wedge (kahlerForm (g.matrix e y)) (a.val e y) := by
    funext y
    exact lefschetzEnd_apply g a e y
  rw [he, exteriorD_wedge_even, g.closed e x hx]
  · change wedgeRight (a.val e x) 0 + _ = _
    rw [map_zero, zero_add]
  · intro s
    exact ((smooth_kahlerForm _ (g.smooth e) s x hx).contDiffAt
      (e.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  · intro s
    exact ((a.property.1 e s x hx).contDiffAt
      (e.val.open_target.mem_nhds hx)).differentiableAt (by simp)
  · intro s hs
    have hn : s.card ≠ 2 := fun h => hs (h ▸ (by decide : Even (2 : ℕ)))
    simp [kahlerForm, hn]

private theorem lefschetz_comm_dolbeault (g : KahlerMetric (n := n) M) (sgn : ℂ) :
    commutator (lefschetzEnd g) (dolbeaultEnd sgn) = 0 := by
  let L := lefschetzEnd g
  let D : FormEnd (n := n) M := exteriorEnd
  let J : ℝ → FormEnd (n := n) M := jEnd
  have h₀ : D * L = L * D := lefschetz_comm_exterior g
  have h₁ : J 1 * L = L * J 1 := lefschetz_comm_j g 1 (by norm_num)
  have h₂ : J (-1) * L = L * J (-1) := lefschetz_comm_j g (-1) (by norm_num)
  have h : (J (-1) * D * J 1) * L = L * (J (-1) * D * J 1) := calc
    _ = J (-1) * D * (J 1 * L) := by rw [mul_assoc]
    _ = J (-1) * (D * L) * J 1 := by rw [h₁, ← mul_assoc, ← mul_assoc]
    _ = (J (-1) * L) * D * J 1 := by rw [h₀]; noncomm_ring
    _ = _ := by rw [h₂, mul_assoc L, mul_assoc L]
  change commutator L ((1 / 2 : ℂ) • (D + (sgn * Complex.I) • (J (-1) * D * J 1))) = 0
  unfold commutator
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h₀, h, sub_self]

end ClosedKahlerForm

section HodgeIdentities

variable {n : ℕ}

private theorem wedgeSign_mul_swap (s t : Finset (Axis n)) (hst : Disjoint s t) :
    wedgeSign s t * wedgeSign t s = (-1 : ℂ) ^ (s.card * t.card) := by
  classical
  unfold wedgeSign
  rw [← pow_add]
  congr 1
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := t) (t := s), ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  calc
    (∑ j ∈ s, ∑ k ∈ t, ((if k < j then 1 else 0) + (if j < k then 1 else 0))) =
        ∑ j ∈ s, ∑ k ∈ t, 1 := by
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
      rcases lt_or_gt_of_ne (show j ≠ k from fun he => Finset.disjoint_left.mp hst hj (he ▸ hk)) with h | h
      · simp [h, h.not_gt]
      · simp [h, h.not_gt]
    _ = _ := by simp [Nat.mul_comm]

private theorem star_one_apply (a : Coeff n) (s : Finset (Axis n)) :
    hodgeStar 1 a s = wedgeSign sᶜ s * a sᶜ := by
  simp only [hodgeStar, ← Finset.compl_eq_univ_sdiff, Matrix.det_one, Real.sqrt_one,
    Complex.ofReal_one, mul_one, inv_one]
  have hh (r : Finset (Axis n)) :
      minorDet (1 : MetricMatrix n) sᶜ r = minorDet (1 : MetricMatrix n) r sᶜ := by
    simpa only [Matrix.transpose_one] using minorDet_transpose (1 : MetricMatrix n) r sᶜ |>.symm
  simp_rw [hh]
  change wedgeSign sᶜ s * (pullback (1 : MetricMatrix n) a) sᶜ = _
  rw [pullback_one]

private theorem star_one_sq (a : Coeff n) : hodgeStar 1 (hodgeStar 1 a) = parity a := by
  funext s
  rw [star_one_apply, star_one_apply, compl_compl, ← mul_assoc,
    wedgeSign_mul_swap _ _ disjoint_compl_left]
  have hc : sᶜ.card + s.card = n + n := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_add_cancel]
    simpa using Finset.card_le_univ s
  have he : (-1 : ℂ) ^ sᶜ.card = (-1) ^ s.card := by
    apply mul_right_cancel₀ (pow_ne_zero s.card (by norm_num : (-1 : ℂ) ≠ 0))
    rw [← pow_add, hc, pow_add, ← mul_pow, ← mul_pow]
    norm_num
  rw [pow_mul, he]
  rcases Nat.even_or_odd s.card with h | h
  · simp [parity, h.neg_one_pow]
  · simp [parity, h.neg_one_pow]

private theorem star_one_pullback (A : MetricMatrix n) (hA : IsUnit A.det) (a : Coeff n) :
    hodgeStar 1 (pullback A a) =
      (A.det : ℂ) • pullback Aᵀ⁻¹ (hodgeStar 1 a) := by
  have hAT : IsUnit Aᵀ.det := by simpa only [Matrix.det_transpose] using hA
  apply wedge_top_separates
  intro b
  have hvan : ∀ p q : Coeff n, wedge p (hodgeStar 1 q) Finset.univ = coeffDot q p := by
    intro p q
    rw [wedge_hodgeStar_top, Matrix.det_one, Real.sqrt_one, Complex.ofReal_one, inv_one,
      pullback_one, one_mul]
  rw [hvan, coeffDot_pullback, ← hvan (pullback Aᵀ b) a]
  have he : pullback Aᵀ⁻¹ (pullback Aᵀ b) = b := by
    rw [← pullback_mul, Matrix.mul_nonsing_inv _ hAT, pullback_one]
  nth_rw 2 [← he]
  change wedge (pullback Aᵀ b) (hodgeStar 1 a) Finset.univ =
    (wedgeLeft (pullback Aᵀ⁻¹ (pullback Aᵀ b)))
      ((A.det : ℂ) • pullback Aᵀ⁻¹ (hodgeStar 1 a)) Finset.univ
  rw [map_smul]
  change _ = (A.det : ℂ) * wedge (pullback Aᵀ⁻¹ (pullback Aᵀ b))
    (pullback Aᵀ⁻¹ (hodgeStar 1 a)) Finset.univ
  rw [wedge_pullback, pullback_top, ← mul_assoc, ← Complex.ofReal_mul]
  have hdet : A.det * Aᵀ⁻¹.det = 1 := by
    rw [← Matrix.det_transpose A, mul_comm, Matrix.det_nonsing_inv_mul_det _ hAT]
  rw [hdet, Complex.ofReal_one, one_mul]

private theorem hodgeStar_factor (G : MetricMatrix n) (a : Coeff n) :
    hodgeStar G a =
      (Real.sqrt G.det : ℂ) • hodgeStar 1 (pullback (G⁻¹)ᵀ a) := by
  funext s
  rw [Pi.smul_apply, smul_eq_mul, star_one_apply]
  simp only [hodgeStar, ← Finset.compl_eq_univ_sdiff]
  change wedgeSign sᶜ s * (Real.sqrt G.det : ℂ) * (∑ r, (minorDet G⁻¹ sᶜ r : ℂ) * a r) =
    ↑(Real.sqrt G.det) * (wedgeSign sᶜ s * ∑ r, (minorDet (G⁻¹)ᵀ r sᶜ : ℂ) * a r)
  simp only [minorDet_transpose]
  ring

private theorem hodgeStar_sq (G : MetricMatrix n) (h : G.PosDef) (a : Coeff n) :
    hodgeStar G (hodgeStar G a) = parity a := by
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr h.det_pos.ne'
  have hGi : IsUnit G⁻¹.det := (IsUnit.of_mul_eq_one _ (Matrix.det_nonsing_inv_mul_det G hGu))
  have hsym : Gᵀ = G := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have hi : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hv : (Real.sqrt G.det : ℂ) * (Real.sqrt G.det : ℂ) = (G.det : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h.det_pos.le]
  have hrec : hodgeStar 1 (pullback G⁻¹ (hodgeStar 1 (pullback G⁻¹ a))) =
      (G⁻¹.det : ℂ) • parity a := by
    rw [star_one_pullback G⁻¹ hGi, hi, Matrix.nonsing_inv_nonsing_inv _ hGu, star_one_sq,
      ← pullback_parity, ← pullback_mul, Matrix.nonsing_inv_mul _ hGu, pullback_one]
  rw [hodgeStar_factor G (hodgeStar G a), hodgeStar_factor G a, hi, map_smul]
  change (Real.sqrt G.det : ℂ) •
    starLinear 1 ((Real.sqrt G.det : ℂ) • pullback G⁻¹ (hodgeStar 1 (pullback G⁻¹ a))) = _
  rw [map_smul, smul_smul, hv]
  change (G.det : ℂ) • hodgeStar 1 (pullback G⁻¹ (hodgeStar 1 (pullback G⁻¹ a))) = _
  rw [hrec, smul_smul, mul_comm (G.det : ℂ), ← Complex.ofReal_mul,
    Matrix.det_nonsing_inv_mul_det _ hGu, Complex.ofReal_one, one_smul]

end HodgeIdentities

section HodgeDuality

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold 𝓘(ℂ, Model n) ∞ M]

private theorem starEnd_sq (g : KahlerMetric (n := n) M) :
    starEnd g * starEnd g = parityEnd := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change hodgeStar (g.matrix e x) (hodgeStar (g.matrix e x) (a.val e x)) = parity (a.val e x)
  exact hodgeStar_sq _ (metric_posDef g e x hx) _

private theorem starEnd_comm_j (g : KahlerMetric (n := n) M) (c : ℝ) (hc : c * c = 1) :
    starEnd g * jEnd c = jEnd c * starEnd g := by
  ext1 a
  apply forms_ext_target
  intro e x hx
  change (starEnd g (jEnd c a)).val e x = (jEnd c (starEnd g a)).val e x
  rw [starEnd_apply, jEnd_apply, jEnd_apply, starEnd_apply]
  unfold pullComplexStructure
  rw [← complexAxisMap_matrix]
  let D := complexAxisMap n c
  let A := matrixOfMap D
  let G := g.matrix e x
  have hG : G = Aᵀ * G * A := by
    have hisom (u v : Model n) : metricEval G u v = metricEval G (D u) (D v) := by
      dsimp [D]
      rw [complexAxisMap_apply, complexAxisMap_apply, metricEval_smul_left, metricEval_smul_right,
        ← mul_assoc, hc, one_mul, g.hermitian e x hx]
    ext i j
    rw [← metricEval_axis G i j, hisom]
    simp only [metricEval, A, matrixOfMap, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  have hnonneg : 0 ≤ A.det := by
    change 0 ≤ (matrixOfMap (complexAxisMap n c)).det
    rw [← realScalarCLM_eq]
    exact matrixOfMap_complex_det_nonneg _
  have hne := (metric_det_pos g e x hx).ne'
  change G.det ≠ 0 at hne
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hne
  have hA : 0 < A.det := lt_of_le_of_ne hnonneg (fun h => hne (by simp [← h]))
  exact hodgeStar_pullback _ _ _ hG (metric_posDef g e x hx) hA _

private theorem adjoint_conjugate_star {E : Type*} [Ring E] [Algebra ℂ E]
    (S D J K : E) (hJ : S * J = J * S) (hK : S * K = K * S) (b : ℂ) :
    (1 / 2 : ℂ) • (-(S * D * S) - b • (K * (-(S * D * S)) * J)) =
      -(S * ((1 / 2 : ℂ) • (D + (-b) • (K * D * J))) * S) := by
  have h : K * (S * D * S) * J = S * (K * D * J) * S := calc
    _ = (K * S) * D * (S * J) := by noncomm_ring
    _ = (S * K) * D * (J * S) := by rw [hJ, hK]
    _ = _ := by noncomm_ring
  simp only [mul_neg, neg_mul, smul_neg, sub_neg_eq_add, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul, h, neg_smul, neg_add, neg_neg]
  simp only [smul_add, smul_neg, neg_add, neg_neg]

private theorem dolbeaultAdjointEnd_star (g : KahlerMetric (n := n) M) (sgn : ℂ) :
    dolbeaultAdjointEnd g sgn = -(starEnd g * dolbeaultEnd (-sgn) * starEnd g) := by
  let S := starEnd g
  let D : FormEnd (n := n) M := exteriorEnd
  let J : ℝ → FormEnd (n := n) M := jEnd
  change (1 / 2 : ℂ) • (-(S * D * S) - (sgn * Complex.I) •
      (J (-1) * (-(S * D * S)) * J 1)) =
    -(S * ((1 / 2 : ℂ) • (D + ((-sgn) * Complex.I) • (J (-1) * D * J 1))) * S)
  have h₁ : S * J 1 = J 1 * S := starEnd_comm_j g 1 (by norm_num)
  have h₂ : S * J (-1) = J (-1) * S := starEnd_comm_j g (-1) (by norm_num)
  simpa only [neg_mul] using adjoint_conjugate_star S D (J 1) (J (-1)) h₁ h₂ (sgn * Complex.I)

private theorem starEnd_comm_parity (g : KahlerMetric (n := n) M) :
    starEnd g * parityEnd = parityEnd * starEnd g := by
  rw [← starEnd_sq g, mul_assoc]

private theorem star_dual_intertwines (g : KahlerMetric (n := n) M) :
    starEnd g * (gluedOperators g).dualLefschetz = lefschetzEnd g * starEnd g ∧
    (gluedOperators g).dualLefschetz * starEnd g = starEnd g * lefschetzEnd g := by
  let S := starEnd g
  let T : FormEnd (n := n) M := parityEnd
  let L := lefschetzEnd g
  have h₀ : S * S = T := starEnd_sq g
  have h₁ : T * T = 1 := grading_square (gluedOperators g)
  have h₂ : S * T = T * S := starEnd_comm_parity g
  have h₃ : T * L = L * T := lefschetz_even (gluedOperators g)
  have hst : T * S * S = 1 := by rw [mul_assoc, h₀, h₁]
  have hts : T * S * T = S := by rw [← h₂, mul_assoc, h₁, mul_one]
  change S * (T * S * L * S) = L * S ∧ T * S * L * S * S = S * L
  constructor
  · calc
      _ = S * T * S * L * S := by noncomm_ring
      _ = _ := by rw [h₂, hst, one_mul]
  · calc
      _ = T * S * (L * (S * S)) := by noncomm_ring
      _ = T * S * T * L := by rw [h₀, ← h₃]; simp only [mul_assoc]
      _ = _ := by rw [hts]

private theorem star_conjugate_comm {E : Type*} [Ring E] (S L K P : E)
    (hSK : S * K = L * S) (hKS : K * S = S * L) (hLP : L * P = P * L) :
    commutator K (-(S * P * S)) = 0 := by
  unfold commutator
  apply sub_eq_zero.mpr
  rw [mul_neg, neg_mul, neg_inj]
  calc
    _ = (K * S) * P * S := by noncomm_ring
    _ = S * (L * P) * S := by rw [hKS, mul_assoc S]
    _ = S * P * (L * S) := by rw [hLP]; noncomm_ring
    _ = _ := by rw [← hSK, ← mul_assoc]

private theorem dualLefschetz_comm_adjoint (g : KahlerMetric (n := n) M) (sgn : ℂ) :
    commutator (gluedOperators g).dualLefschetz (dolbeaultAdjointEnd g sgn) = 0 := by
  let S := starEnd g
  let L := lefschetzEnd g
  let K := (gluedOperators g).dualLefschetz
  let P : FormEnd (n := n) M := dolbeaultEnd (-sgn)
  obtain ⟨hSK, hKS⟩ : S * K = L * S ∧ K * S = S * L := star_dual_intertwines g
  have hLP : L * P = P * L := sub_eq_zero.mp (lefschetz_comm_dolbeault g (-sgn))
  rw [dolbeaultAdjointEnd_star]
  exact star_conjugate_comm S L K P hSK hKS hLP

private theorem adjoint_commutator_from_differential {E : Type*} [Ring E] [Algebra ℂ E]
    (S T L K P V : E) (hSK : S * K = L * S) (hKS : K * S = S * L)
    (hSS : S * S = T) (hTT : T * T = 1) (hTP : T * P = -(P * T))
    (hV : V = -(S * P * S)) (c : ℂ) (hKP : commutator K P = c • V) :
    commutator L V = (-c) • P := by
  have hd : S * V * S = P := calc
    _ = -((S * S) * P * (S * S)) := by rw [hV]; noncomm_ring
    _ = _ := by rw [hSS, hTP, neg_mul, neg_neg, mul_assoc P, hTT, mul_one]
  have he : commutator L V = -(S * commutator K P * S) := by
    rw [hV]
    unfold commutator
    calc
      _ = -(L * S * P * S - S * P * (S * L)) := by noncomm_ring
      _ = _ := by rw [← hSK, ← hKS]; noncomm_ring
  rw [he, hKP, mul_smul_comm, smul_mul_assoc, hd, neg_smul]

end HodgeDuality

section
open scoped BigOperators

variable {n : ℕ}

private noncomputable def create (i : Axis n) : Module.End ℂ (Coeff n) :=
  wedgeLeft (Pi.single {i} 1)

private noncomputable def annihilate (i : Axis n) : Module.End ℂ (Coeff n) where
  toFun a s := if i ∈ s then 0 else wedgeSign {i} s * a (insert i s)
  map_add' a b := by
    funext s
    by_cases h : i ∈ s <;> simp [h, mul_add]
  map_smul' c a := by
    funext s
    by_cases h : i ∈ s <;> simp [h, mul_left_comm]

private theorem create_apply (i : Axis n) (a : Coeff n) (s : Finset (Axis n)) :
    create i a s =
      if i ∈ s then wedgeSign {i} (s.erase i) * a (s.erase i) else 0 := by
  classical
  change wedge (Pi.single {i} 1) a s = _
  simp [wedge_basis, Finset.sdiff_singleton_eq_erase]

private theorem annihilate_apply (i : Axis n) (a : Coeff n) (s : Finset (Axis n)) :
    annihilate i a s = if i ∈ s then 0 else wedgeSign {i} s * a (insert i s) := rfl

private theorem create_transpose (i : Axis n) (a b : Coeff n) :
    coeffDot (create i a) b = coeffDot a (annihilate i b) := by
  classical
  unfold coeffDot
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Axis n) => i ∈ s),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Axis n) => i ∈ s)]
  have h₁ : (∑ s ∈ Finset.univ.filter (fun s : Finset (Axis n) => i ∉ s),
      create i a s * b s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp [create_apply, (Finset.mem_filter.mp hs).2]
  have h₂ : (∑ s ∈ Finset.univ.filter (fun s : Finset (Axis n) => i ∈ s),
      a s * annihilate i b s) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp [annihilate_apply, (Finset.mem_filter.mp hs).2]
  rw [h₁, h₂, add_zero, zero_add]
  apply Finset.sum_bij (fun s _ => s.erase i)
  · intro s hs
    simp
  · intro a ha b hb h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [← Finset.insert_erase ha', ← Finset.insert_erase hb', h]
  · intro s hs
    refine ⟨insert i s, by simp, ?_⟩
    simpa using (Finset.mem_filter.mp hs).2
  · intro s hs
    have hi := (Finset.mem_filter.mp hs).2
    rw [create_apply, if_pos hi, annihilate_apply, if_neg (Finset.notMem_erase _ _),
      Finset.insert_erase hi]
    ring

private theorem coeffDot_separates {a b : Coeff n} (h : ∀ c, coeffDot c a = coeffDot c b) :
    a = b := by
  classical
  funext s
  have he (p : Coeff n) : coeffDot (Pi.single s 1) p = p s := by
    unfold coeffDot
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht, zero_mul]
    · simp
  simpa only [he] using h (Pi.single s 1)

private theorem create_anticommute (i j : Axis n) :
    anticommutator (create i) (create j) = 0 := by
  classical
  apply LinearMap.ext
  intro a
  funext s
  change wedge (Pi.single {i} 1) (wedge (Pi.single {j} 1) a) s +
    wedge (Pi.single {j} 1) (wedge (Pi.single {i} 1) a) s = 0
  rw [← wedge_assoc, ← wedge_assoc, wedge_basis_basis, wedge_basis_basis]
  by_cases h : i = j
  · simp [h, wedge]
  · have hd : Disjoint ({i} : Finset (Axis n)) {j} := by simp [h]
    rw [if_pos hd, if_pos hd.symm, Finset.union_comm {j} {i}, wedge_basis, wedge_basis]
    have hh := wedgeSign_mul_swap {i} {j} hd
    simp only [Finset.card_singleton, mul_one, pow_one] at hh
    have hh' : wedgeSign {i} {j} = -wedgeSign {j} {i} := by
      calc
        _ = (wedgeSign {i} {j} * wedgeSign {j} {i}) * wedgeSign {j} {i} := by
          rw [mul_assoc, wedgeSign_sq, mul_one]
        _ = _ := by rw [hh, neg_one_mul]
    rw [hh']
    split <;> ring

private theorem annihilate_anticommute (i j : Axis n) :
    anticommutator (annihilate i) (annihilate j) = 0 := by
  apply LinearMap.ext
  intro a
  apply coeffDot_separates
  intro b
  change coeffDot b (annihilate i (annihilate j a) + annihilate j (annihilate i a)) =
    coeffDot b 0
  have hadd (p q r : Coeff n) : coeffDot p (q + r) = coeffDot p q + coeffDot p r := by
    simp [coeffDot, mul_add, Finset.sum_add_distrib]
  have he := congrArg (fun f : Module.End ℂ (Coeff n) => f b) (create_anticommute i j)
  change create i (create j b) + create j (create i b) = 0 at he
  rw [hadd, ← create_transpose, ← create_transpose, ← create_transpose, ← create_transpose]
  rw [add_comm, coeffDot_comm _ a, coeffDot_comm _ a, ← hadd, ← coeffDot_comm, he]
  simp [coeffDot]

private theorem wedgeSign_single_insert_of_lt (i j : Axis n) (s : Finset (Axis n))
    (hj : j ∉ s) :
    wedgeSign {i} (insert j s) =
      (if j < i then -1 else 1) * wedgeSign {i} s := by
  classical
  rw [← Finset.singleton_union, wedgeSign_union_right _ _ _ (by simpa)]
  congr 1
  unfold wedgeSign
  rw [Finset.sum_singleton, Finset.filter_singleton]
  split <;> simp

private theorem annihilate_create (i j : Axis n) :
    anticommutator (annihilate i) (create j) = if i = j then 1 else 0 := by
  classical
  apply LinearMap.ext
  intro a
  funext s
  change annihilate i (create j a) s + create j (annihilate i a) s =
    (if i = j then (1 : Module.End ℂ (Coeff n)) else 0) a s
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, annihilate_apply, create_apply i (annihilate i a) s]
    change _ = a s
    by_cases hi : i ∈ s
    · rw [if_pos hi, if_pos hi, annihilate_apply, if_neg (Finset.notMem_erase _ _),
        Finset.insert_erase hi, zero_add, ← mul_assoc, wedgeSign_sq, one_mul]
    · rw [if_neg hi, if_neg hi, add_zero, create_apply, if_pos (Finset.mem_insert_self _ _),
        Finset.erase_insert hi, ← mul_assoc, wedgeSign_sq, one_mul]
  · rw [if_neg hij, annihilate_apply, create_apply j (annihilate i a) s]
    change _ = 0
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      by_cases hj : j ∈ s
      · have hh : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
        simp [hj, annihilate_apply, hh]
      · simp [hj]
    · rw [if_neg hi]
      by_cases hj : j ∈ s
      · rw [if_pos hj, create_apply, if_pos (Finset.mem_insert_of_mem hj), annihilate_apply,
          if_neg (fun h => hi (Finset.mem_of_mem_erase h)), Finset.erase_insert_of_ne hij]
        have h₁ : j ∉ s.erase j := Finset.notMem_erase _ _
        have h₂ : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
        have he : wedgeSign {i} s =
            (if j < i then -1 else 1) * wedgeSign {i} (s.erase j) := by
          nth_rw 1 [← Finset.insert_erase hj]
          exact wedgeSign_single_insert_of_lt i j _ h₁
        rw [he, wedgeSign_single_insert_of_lt j i _ h₂]
        rcases lt_or_gt_of_ne hij with hp | hp <;> simp [hp, hp.not_gt] <;> ring
      · have h : j ∉ insert i s := by simp [Ne.symm hij, hj]
        simp [hj, create_apply, h]
end

section
open scoped BigOperators Matrix

variable {n : ℕ}

private theorem star_create_star (i : Axis n) :
    starLinear (1 : MetricMatrix n) * create i * starLinear 1 = annihilate i := by
  classical
  apply LinearMap.ext
  intro a
  funext s
  change hodgeStar 1 (create i (hodgeStar 1 a)) s = annihilate i a s
  rw [star_one_apply, create_apply, annihilate_apply]
  by_cases hi : i ∈ s
  · simp [hi]
  · have hc : i ∈ sᶜ := by simpa
    rw [if_neg hi, if_pos hc, star_one_apply]
    let t := sᶜ.erase i
    have ht : Disjoint t s := disjoint_compl_left.mono_left (Finset.erase_subset _ _)
    have ht' : Disjoint ({i} : Finset (Axis n)) t := by simp [t]
    have hs' : Disjoint ({i} : Finset (Axis n)) s := by simpa
    have h₁ : ({i} : Finset (Axis n)) ∪ t = sᶜ := by
      rw [Finset.singleton_union]
      exact Finset.insert_erase hc
    have h₂ : tᶜ = insert i s := by
      ext j
      simp [t, Finset.mem_erase, or_comm]
    have hcard : t.card + s.card + 1 = n + n := by
      have h := Finset.card_erase_add_one hc
      have hs := Finset.card_compl_add_card s
      simp only [Fintype.card_fin] at hs
      change t.card + 1 = sᶜ.card at h
      omega
    have hp : Even (t.card * s.card) := by
      rcases Nat.even_or_odd t.card with h | h
      · exact h.mul_right _
      · apply Even.mul_left
        exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp h; omega)
    have hw := wedgeSign_mul_swap t s ht
    rw [hp.neg_one_pow] at hw
    change wedgeSign sᶜ s * (wedgeSign {i} t * (wedgeSign tᶜ t * a tᶜ)) = _
    rw [← h₁, wedgeSign_union_left _ _ _ ht', h₂, ← Finset.singleton_union,
      wedgeSign_union_left _ _ _ hs']
    calc
      _ = wedgeSign {i} s * ((wedgeSign t s * wedgeSign s t) *
          ((wedgeSign {i} t * wedgeSign {i} t) * a ({i} ∪ s))) := by ring
      _ = _ := by rw [hw, wedgeSign_sq, one_mul, one_mul]

private noncomputable def coeffParity : Module.End ℂ (Coeff n) where
  toFun := parity
  map_add' := parity_add
  map_smul' := parity_smul

private theorem star_one_squared :
    starLinear (1 : MetricMatrix n) * starLinear 1 = coeffParity := by
  apply LinearMap.ext
  exact star_one_sq

private theorem coeffParity_sq : (coeffParity : Module.End ℂ (Coeff n)) * coeffParity = 1 := by
  apply LinearMap.ext
  exact parity_sq

private theorem parity_anticommute_create (i : Axis n) :
    (coeffParity : Module.End ℂ (Coeff n)) * create i = -(create i * coeffParity) := by
  classical
  apply LinearMap.ext
  intro a
  funext s
  change (-1 : ℂ) ^ s.card * create i a s = -create i (parity a) s
  rw [create_apply, create_apply]
  by_cases hi : i ∈ s
  · rw [if_pos hi, if_pos hi]
    change _ = -(wedgeSign {i} (s.erase i) * ((-1 : ℂ) ^ (s.erase i).card * a (s.erase i)))
    rw [← Finset.card_erase_add_one hi, pow_succ]
    ring
  · simp [hi]

private theorem star_create_pair (i j : Axis n) :
    coeffParity * starLinear (1 : MetricMatrix n) * (create i * create j) * starLinear 1 =
      annihilate j * annihilate i := by
  let T : Module.End ℂ (Coeff n) := coeffParity
  let S := starLinear (1 : MetricMatrix n)
  have hSS : S * S = T := star_one_squared
  have hTT : T * T = 1 := coeffParity_sq
  have hTS : T * S = S * T := by rw [← hSS, mul_assoc]
  have hanti := annihilate_anticommute i j
  change T * S * (create i * create j) * S = _
  calc
    _ = S * (T * create i) * create j * S := by rw [hTS]; noncomm_ring
    _ = -(S * create i * T * create j * S) := by
      have hT : T * create i = -(create i * T) := parity_anticommute_create i
      rw [hT]
      apply LinearMap.ext
      intro b
      change S (-(create i (T (create j (S b))))) = -(S (create i (T (create j (S b)))))
      exact S.map_neg _
    _ = -((S * create i * S) * (S * create j * S)) := by rw [← hSS]; noncomm_ring
    _ = _ := by
      change -(starLinear 1 * create i * starLinear 1 *
        (starLinear 1 * create j * starLinear 1)) = _
      rw [star_create_star, star_create_star]
      change annihilate i * annihilate j + annihilate j * annihilate i = 0 at hanti
      exact neg_eq_of_add_eq_zero_right hanti

private theorem comm_prod_odd {R : Type*} [Ring R] (a b c : R) :
    commutator (a * b) c = a * anticommutator b c - anticommutator a c * b := by
  unfold commutator anticommutator
  noncomm_ring

private theorem comm_pair_creation (i j k : Axis n) :
    commutator (annihilate j * annihilate i) (create k) =
      (if i = k then annihilate j else 0) - (if j = k then annihilate i else 0) := by
  rw [comm_prod_odd, annihilate_create, annihilate_create]
  split <;> split <;> simp_all

private theorem realAxis_lt_imagAxis (i j : Fin n) : i.castAdd n < j.natAdd n := by
  change i.val < n + j.val
  omega

private theorem realAxis_ne_imagAxis (i j : Fin n) : i.castAdd n ≠ j.natAdd n :=
  (realAxis_lt_imagAxis i j).ne

private theorem Jaxis_real (i : Fin n) :
    complexStructure (axisVector (i.castAdd n)) = axisVector (i.natAdd n) := by
  funext j
  simp only [complexStructure, axisVector, Fin.addCases_left, Fin.addCases_right]
  by_cases h : j = i <;> simp [Pi.single_apply, h]

private theorem Jaxis_imag (i : Fin n) :
    complexStructure (axisVector (i.natAdd n)) = -axisVector (i.castAdd n) := by
  funext j
  simp only [complexStructure, axisVector, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply]
  by_cases h : j = i <;> simp [Pi.single_apply, h, Complex.I_mul_I]

private theorem metric_one_kahler :
    kahlerForm (1 : MetricMatrix n) =
      ∑ j : Fin n, Pi.single ({j.castAdd n, j.natAdd n} : Finset (Axis n)) (1 : ℂ) := by
  classical
  funext s
  rw [Finset.sum_apply]
  by_cases hs : s.card = 2
  · let e := s.orderEmbOfFin hs
    have hlt : e 0 < e 1 := e.strictMono (by decide)
    have he : s = {e 0, e 1} := by
      have h := Finset.map_orderEmbOfFin_univ s hs
      have hf : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [hf] at h
      simpa [e] using h.symm
    rw [kahlerForm, dif_pos hs]
    change (metricEval 1 (complexStructure (axisVector (e 0))) (axisVector (e 1)) : ℂ) = _
    revert hlt he
    generalize e 0 = i
    generalize e 1 = j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hlt he
        rw [Jaxis_real, metricEval_axis, Matrix.one_apply_ne (realAxis_ne_imagAxis j i).symm,
          Complex.ofReal_zero]
        symm
        apply Finset.sum_eq_zero
        intro k _
        apply Pi.single_eq_of_ne
        intro hk
        have hk' : k.natAdd n ∈ s := hk ▸ by simp
        rw [he] at hk'
        rcases Finset.mem_insert.mp hk' with heq | heq
        · exact realAxis_ne_imagAxis i k heq.symm
        · exact realAxis_ne_imagAxis j k (Finset.mem_singleton.mp heq).symm
      · intro hlt he
        rw [Jaxis_real, metricEval_axis]
        by_cases hij : i = j
        · subst j
          rw [Matrix.one_apply_eq, Complex.ofReal_one, Finset.sum_eq_single i]
          · simp [he]
          · intro k _ hk
            apply Pi.single_eq_of_ne
            intro hh
            have hh' : k.castAdd n ∈ s := hh ▸ by simp
            rw [he] at hh'
            rcases Finset.mem_insert.mp hh' with heq | heq
            · exact hk (Fin.castAdd_injective _ _ heq)
            · exact realAxis_ne_imagAxis k i (Finset.mem_singleton.mp heq)
          · simp
        · rw [Matrix.one_apply_ne ((Fin.natAdd_injective _ _).ne hij), Complex.ofReal_zero]
          symm
          apply Finset.sum_eq_zero
          intro k _
          apply Pi.single_eq_of_ne
          intro hk
          have hki : k.castAdd n ∈ s := hk ▸ by simp
          have hkj : k.natAdd n ∈ s := hk ▸ by simp
          rw [he] at hki hkj
          have hi := (Finset.mem_insert.mp hki).resolve_right
            (fun h => realAxis_ne_imagAxis k j (Finset.mem_singleton.mp h))
          have hj := Finset.mem_singleton.mp ((Finset.mem_insert.mp hkj).resolve_left
            (fun h => realAxis_ne_imagAxis i k h.symm))
          exact hij ((Fin.castAdd_injective _ _ hi).symm.trans (Fin.natAdd_injective _ _ hj))
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hlt _
        exact ((realAxis_lt_imagAxis j i).not_gt hlt).elim
      · intro hlt he
        rw [Jaxis_imag, ← neg_one_smul ℝ (axisVector (i.castAdd n)), metricEval_smul_left,
          metricEval_axis, Matrix.one_apply_ne (realAxis_ne_imagAxis i j), mul_zero,
          Complex.ofReal_zero]
        symm
        apply Finset.sum_eq_zero
        intro k _
        apply Pi.single_eq_of_ne
        intro hk
        have hk' : k.castAdd n ∈ s := hk ▸ by simp
        rw [he] at hk'
        rcases Finset.mem_insert.mp hk' with heq | heq
        · exact realAxis_ne_imagAxis k i heq
        · exact realAxis_ne_imagAxis k j (Finset.mem_singleton.mp heq)
  · rw [kahlerForm, dif_neg hs]
    symm
    apply Finset.sum_eq_zero
    intro j _
    apply Pi.single_eq_of_ne
    intro hh
    apply hs
    rw [hh, Finset.card_insert_of_notMem, Finset.card_singleton]
    exact fun h => realAxis_ne_imagAxis j j (Finset.mem_singleton.mp h)

private noncomputable def coeffLower (G : MetricMatrix n) : Module.End ℂ (Coeff n) :=
  coeffParity * starLinear G * wedgeLeft (kahlerForm G) * starLinear G

private theorem coeffLefschetz_one :
    wedgeLeft (kahlerForm (1 : MetricMatrix n)) =
      ∑ j : Fin n, create (j.castAdd n) * create (j.natAdd n) := by
  classical
  apply LinearMap.ext
  intro a
  rw [metric_one_kahler]
  change wedgeRight a (∑ j : Fin n, Pi.single
    ({j.castAdd n, j.natAdd n} : Finset (Axis n)) (1 : ℂ)) = _
  rw [map_sum]
  simp only [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change wedge (Pi.single _ _) a = wedge (Pi.single {j.castAdd n} 1)
    (wedge (Pi.single {j.natAdd n} 1) a)
  rw [← wedge_assoc, wedge_basis_basis, if_pos (Finset.disjoint_singleton.mpr (by simpa only [Finset.mem_singleton] using realAxis_ne_imagAxis j j)), ← Finset.singleton_union]
  have he : wedgeSign {j.castAdd n} {j.natAdd n} = 1 := by
    have hn := (realAxis_lt_imagAxis j j).not_gt
    simp only [wedgeSign, Finset.sum_singleton, Finset.filter_singleton, if_neg hn,
      Finset.card_empty, pow_zero]
  rw [he, one_mul, one_mul]

private theorem coeffLower_one :
    coeffLower (1 : MetricMatrix n) =
      ∑ j : Fin n, annihilate (j.natAdd n) * annihilate (j.castAdd n) := by
  classical
  simp only [coeffLower, coeffLefschetz_one, Finset.mul_sum, Finset.sum_mul, star_create_pair]
end

section
open scoped BigOperators
variable {n : ℕ}

private theorem coeffLower_create_real (j : Fin n) :
    commutator (coeffLower (1 : MetricMatrix n)) (create (j.castAdd n)) =
      annihilate (j.natAdd n) := by
  classical
  rw [coeffLower_one]
  have h (i : Fin n) : commutator (annihilate (i.natAdd n) * annihilate (i.castAdd n))
      (create (j.castAdd n)) = if i = j then annihilate (i.natAdd n) else 0 := by
    rw [comm_pair_creation, if_neg (Ne.symm (realAxis_ne_imagAxis j i)), sub_zero]
    congr 1
    exact propext (Fin.castAdd_injective _ _).eq_iff
  rw [show ∀ (A : Fin n → Module.End ℂ (Coeff n)) B, commutator (∑ i, A i) B =
      ∑ i, commutator (A i) B by
    intro A B
    simp only [commutator, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]]
  simp only [h]
  simp

private theorem coeffLower_create_imag (j : Fin n) :
    commutator (coeffLower (1 : MetricMatrix n)) (create (j.natAdd n)) =
      -annihilate (j.castAdd n) := by
  classical
  rw [coeffLower_one]
  have h (i : Fin n) : commutator (annihilate (i.natAdd n) * annihilate (i.castAdd n))
      (create (j.natAdd n)) = -(if i = j then annihilate (i.castAdd n) else 0) := by
    rw [comm_pair_creation, if_neg (realAxis_ne_imagAxis i j), zero_sub]
    congr 2
    exact propext (Fin.natAdd_injective _ _).eq_iff
  rw [show ∀ (A : Fin n → Module.End ℂ (Coeff n)) B, commutator (∑ i, A i) B =
      ∑ i, commutator (A i) B by
    intro A B
    simp only [commutator, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]]
  simp only [h, ← Finset.sum_neg_distrib]
  simp
end

section
open scoped ContDiff BigOperators

variable {n : ℕ}

private noncomputable def localTwistedD (a : Model n → Coeff n) (x : Model n) : Coeff n :=
  pullComplexStructure (-1) (exteriorD (fun y => pullComplexStructure 1 (a y)) x)

private theorem exteriorAlong_create (D : Model n →L[ℝ] Model n) {a : Model n → Coeff n}
    {x : Model n} (ha : DifferentiableAt ℝ a x) :
    exteriorAlong D a x = ∑ j, create j (fderiv ℝ a x (D (axisVector j))) := by
  classical
  funext s
  rw [Finset.sum_apply]
  unfold exteriorAlong
  symm
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [create_apply, hj])]
  apply Finset.sum_congr rfl
  intro j hj
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Axis n) => ℂ) (s.erase j)
  have hP : fderiv ℝ (fun y => a y (s.erase j)) x = P.comp (fderiv ℝ a x) :=
    (P.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [create_apply, if_pos hj, hP]
  rfl

private theorem exteriorD_create {a : Model n → Coeff n} {x : Model n}
    (ha : DifferentiableAt ℝ a x) :
    exteriorD a x = ∑ j, create j (fderiv ℝ a x (axisVector j)) :=
  exteriorAlong_create (ContinuousLinearMap.id ℝ (Model n)) ha

private theorem localTwistedD_create {a : Model n → Coeff n} {x : Model n}
    (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    localTwistedD a x =
      ∑ j : Fin n, (-create (j.castAdd n) (fderiv ℝ a x (axisVector (j.natAdd n)))) +
      ∑ j : Fin n, create (j.natAdd n) (fderiv ℝ a x (axisVector (j.castAdd n))) := by
  have hJ : (complexAxisMap n 1).comp (complexAxisMap n (-1)) =
      ContinuousLinearMap.id ℝ (Model n) := by
    ext1 z
    change complexAxisMap n 1 (complexAxisMap n (-1) z) = z
    rw [complexAxisMap_apply (-1)]
    simp only [neg_one_smul, map_neg, complexAxisMap_apply, one_smul, complexStructure_sq, neg_neg]
  unfold localTwistedD pullComplexStructure
  rw [← complexAxisMap_matrix, ← complexAxisMap_matrix, exteriorAlong_conjugate _ _ hJ ha,
    exteriorAlong_create _ (differentiableAt_pi.mpr fun s => (ha s).differentiableAt (by simp)),
    Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _
  · rw [complexAxisMap_apply, Jaxis_real]
    simp
  · rw [complexAxisMap_apply, Jaxis_imag]
    simp

private theorem coeffCLM_fderiv (A : Module.End ℂ (Coeff n)) {a : Model n → Coeff n} {x : Model n}
    (ha : DifferentiableAt ℝ a x) :
    fderiv ℝ (fun y => A (a y)) x =
      ((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).comp (fderiv ℝ a x) :=
  (((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).hasFDerivAt.comp x ha.hasFDerivAt).fderiv

private theorem coeffCLM_fderiv_apply (A : Module.End ℂ (Coeff n)) {a : Model n → Coeff n}
    {x : Model n} (ha : DifferentiableAt ℝ a x) (z : Model n) :
    fderiv ℝ (fun y => A (a y)) x z = A (fderiv ℝ a x z) :=
  congrArg (fun D : Model n →L[ℝ] Coeff n => D z) (coeffCLM_fderiv A ha)

private theorem coeffCLM_smooth (A : Module.End ℂ (Coeff n)) {a : Model n → Coeff n}
    {x : Model n} (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    ∀ s, ContDiffAt ℝ ∞ (fun y => A (a y) s) x := by
  intro s
  have h : ContDiffAt ℝ ∞ a x := contDiffAt_pi.mpr ha
  exact (contDiffAt_pi.mp
    (((LinearMap.toContinuousLinearMap A).restrictScalars ℝ).contDiff.comp_contDiffAt x h)) s

private theorem coeffFlat_differential (a : Model n → Coeff n) (x : Model n)
    (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    let K := coeffLower (1 : MetricMatrix n)
    let S := starLinear (1 : MetricMatrix n)
    (K (exteriorD a x) - exteriorD (fun y => K (a y)) x =
      S (localTwistedD (fun y => S (a y)) x)) ∧
    (K (localTwistedD a x) - localTwistedD (fun y => K (a y)) x =
      -S (exteriorD (fun y => S (a y)) x)) := by
  dsimp only
  let K := coeffLower (1 : MetricMatrix n)
  let S := starLinear (1 : MetricMatrix n)
  have hd := differentiableAt_pi.mpr (fun s => (ha s).differentiableAt (by simp)) 
  have hk := coeffCLM_smooth K ha
  have hs := coeffCLM_smooth S ha
  have hx (j : Fin n) (b : Coeff n) :
      K (create (j.castAdd n) b) - create (j.castAdd n) (K b) =
        annihilate (j.natAdd n) b :=
    congrArg (fun A : Module.End ℂ (Coeff n) => A b) (coeffLower_create_real j)
  have hy (j : Fin n) (b : Coeff n) :
      K (create (j.natAdd n) b) - create (j.natAdd n) (K b) =
        -annihilate (j.castAdd n) b :=
    congrArg (fun A : Module.End ℂ (Coeff n) => A b) (coeffLower_create_imag j)
  have hS (j : Axis n) (b : Coeff n) : S (create j (S b)) = annihilate j b :=
    congrArg (fun A : Module.End ℂ (Coeff n) => A b) (star_create_star j)
  change (K (exteriorD a x) - exteriorD (fun y => K (a y)) x = S (localTwistedD _ x)) ∧
    (K (localTwistedD a x) - localTwistedD (fun y => K (a y)) x = -S (exteriorD _ x))
  constructor
  · rw [exteriorD_create hd, exteriorD_create (differentiableAt_pi.mpr
      fun s => (hk s).differentiableAt (by simp)), localTwistedD_create hs]
    simp only [Fin.sum_univ_add, map_add, map_sum, map_neg, coeffCLM_fderiv_apply K hd,
      coeffCLM_fderiv_apply S hd, hS]
    rw [show ∀ A B C D : Coeff n, A + B - (C + D) = (A - C) + (B - D) by
      intros; abel, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [hx, hy]
    exact add_comm _ _
  · rw [localTwistedD_create ha, localTwistedD_create hk, exteriorD_create
      (differentiableAt_pi.mpr fun s => (hs s).differentiableAt (by simp))]
    simp only [Fin.sum_univ_add, map_add, map_sum, map_neg, coeffCLM_fderiv_apply K hd,
      coeffCLM_fderiv_apply S hd, hS]
    rw [show ∀ A B C D : Coeff n, A + B - (C + D) = (A - C) + (B - D) by
      intros; abel, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [show ∀ a b : Coeff n, -a - -b = -(a - b) by intros; abel, hx, hy, Finset.sum_neg_distrib]
    rw [neg_add, add_comm]
end

section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : ℕ}

private theorem mapOfMatrix_real (A : MetricMatrix n) (z : Model n) (i : Axis n) :
    coordinate i (mapOfMatrix A z) = ∑ j, A i j * coordinate j z := by
  have he := matrixOfMap_mapOfMatrix A
  conv_lhs => rw [← (axisBasis n).sum_repr z]
  rw [map_sum, ← coordinateEquiv_apply, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, axisBasis_repr, axisBasis_apply,
    coordinateEquiv_apply, mul_comm]
  rw [show coordinate i (mapOfMatrix A (axisVector j)) = A i j from congrFun (congrFun he i) j]

private theorem metricEval_matrix_right (A G : MetricMatrix n) (z w : Model n) :
    metricEval (G * A) z w = metricEval G z (mapOfMatrix A w) := by
  simp only [metricEval, mapOfMatrix_real, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem metricEval_matrix_left (A G : MetricMatrix n) (z w : Model n) :
    metricEval (Aᵀ * G) z w = metricEval G (mapOfMatrix A z) w := by
  simp only [metricEval, mapOfMatrix_real, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricEval_congruence_matrix (A G : MetricMatrix n) (z w : Model n) :
    metricEval (Aᵀ * G * A) z w = metricEval G (mapOfMatrix A z) (mapOfMatrix A w) := by
  rw [metricEval_matrix_right, metricEval_matrix_left]

private theorem metricEval_one (z w : Model n) :
    metricEval (1 : MetricMatrix n) z w = ∑ i, coordinate i z * coordinate i w := by
  classical
  simp [metricEval, Matrix.one_apply, mul_ite, ite_mul]

private theorem metricEval_one_hermitian (z w : Model n) :
    metricEval (1 : MetricMatrix n) (complexStructure z) (complexStructure w) =
      metricEval (1 : MetricMatrix n) z w := by
  simp only [metricEval_one, Fin.sum_univ_add, coordinate, Fin.addCases_left,
    Fin.addCases_right, complexStructure, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, zero_add,
    neg_mul_neg]
  rw [add_comm]

private theorem realCLM_toComplex (D : Model n →L[ℝ] Model n)
    (hJ : ∀ z, D (complexStructure z) = complexStructure (D z)) :
    ∃ E : Model n →L[ℂ] Model n, E.restrictScalars ℝ = D := by
  let E : Model n →ₗ[ℂ] Model n :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := by
        intro c z
        change D (c • z) = c • D z
        have hc (z : Model n) : c • z = c.re • z + c.im • complexStructure z := by
          funext i
          simp only [Pi.smul_apply, Pi.add_apply, complexStructure, Complex.real_smul,
            smul_eq_mul]
          conv_lhs => rw [← Complex.re_add_im c]
          ring
        rw [hc, map_add, map_smul, map_smul, hJ, ← hc] }
  exact ⟨E.toContinuousLinearMap, rfl⟩

private theorem matrix_hermitian_commute (G : MetricMatrix n)
    (hG : ∀ z w : Model n, metricEval G (complexStructure z) (complexStructure w) =
      metricEval G z w) :
    Commute (matrixOfMap (complexAxisMap n 1)) G := by
  let J := matrixOfMap (complexAxisMap n 1)
  have hj (z : Model n) : mapOfMatrix J z = complexStructure z := by
    rw [mapOfMatrix_matrixOfMap, complexStructure_eq_map]
  have horth : Jᵀ * J = 1 := by
    ext i j
    rw [← metricEval_axis (Jᵀ * J) i j, ← metricEval_axis (1 : MetricMatrix n) i j]
    rw [← Matrix.mul_one Jᵀ, metricEval_congruence_matrix, hj, hj]
    exact metricEval_one_hermitian _ _
  have hJ : Jᵀ * G * J = G := by
    ext i j
    rw [← metricEval_axis (Jᵀ * G * J) i j, metricEval_congruence_matrix,
      hj, hj, hG, metricEval_axis]
  have hJ' : J * Jᵀ = 1 := mul_eq_one_comm.mp horth
  change J * G = G * J
  calc
    J * G = J * (Jᵀ * G * J) := congrArg (fun X => J * X) hJ.symm
    _ = G * J := by rw [← mul_assoc, ← mul_assoc J, hJ', one_mul]

private theorem metric_normalize (G : MetricMatrix n) (hG : G.PosDef)
    (hJ : ∀ z w : Model n, metricEval G (complexStructure z) (complexStructure w) =
      metricEval G z w) :
    ∃ D : Model n →L[ℂ] Model n,
      let A := matrixOfMap (D.restrictScalars ℝ)
      0 < A.det ∧ Aᵀ * G * A = 1 := by
  let J := matrixOfMap (complexAxisMap n 1)
  let B := CFC.sqrt G
  have hB : B * B = G := CFC.mul_self_eq rfl hG.posSemidef.nonneg
  have hBs : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq)
  have hBd : IsUnit B.det := by
    have h := hG.det_pos.ne'
    rw [← hB, Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)
  have hBc : Commute J B := by
    have hGc := (matrix_hermitian_commute G hJ).symm
    exact (hGc.cfcₙ_nnreal NNReal.sqrt).symm
  have hAc : Commute J B⁻¹ := by
    change J * B⁻¹ = B⁻¹ * J
    calc
      _ = (B⁻¹ * B) * J * B⁻¹ := by rw [Matrix.nonsing_inv_mul _ hBd, one_mul]
      _ = B⁻¹ * (J * B) * B⁻¹ := by
        have he : J * B = B * J := hBc.eq
        rw [he, mul_assoc B⁻¹ B J]
      _ = _ := by rw [mul_assoc B⁻¹, mul_assoc J, Matrix.mul_nonsing_inv _ hBd, mul_one]
  have hAJ (z : Model n) : mapOfMatrix B⁻¹ (complexStructure z) =
      complexStructure (mapOfMatrix B⁻¹ z) := by
    have h := congrArg (fun E => mapOfMatrix E z) hAc.eq
    rw [← matrixOfMap_mapOfMatrix B⁻¹, ← matrixOfMap_comp, ← matrixOfMap_comp,
      mapOfMatrix_matrixOfMap, mapOfMatrix_matrixOfMap] at h
    simpa only [ContinuousLinearMap.comp_apply, ← complexStructure_eq_map] using h.symm
  obtain ⟨D, hD⟩ := realCLM_toComplex (mapOfMatrix B⁻¹) hAJ
  refine ⟨D, ?_⟩
  dsimp
  have hDA : matrixOfMap (D.restrictScalars ℝ) = B⁻¹ := by
    rw [hD, matrixOfMap_mapOfMatrix]
  constructor
  · have h := matrixOfMap_complex_det_nonneg D
    rw [hDA] at h ⊢
    exact lt_of_le_of_ne h (isUnit_iff_ne_zero.mp
      (IsUnit.of_mul_eq_one _ (Matrix.det_nonsing_inv_mul_det _ hBd))).symm
  · rw [hDA, Matrix.transpose_nonsing_inv, hBs, ← hB, ← mul_assoc B⁻¹,
      Matrix.nonsing_inv_mul _ hBd, one_mul, Matrix.mul_nonsing_inv _ hBd]
end

section
open scoped Matrix BigOperators Manifold ContDiff Topology

variable {n : ℕ}

private theorem comm_left_mul {R : Type*} [Ring R] (a b c : R) :
    commutator a (b * c) = commutator a b * c + b * commutator a c := by
  unfold commutator
  noncomm_ring

private theorem comm_left_sum {R ι : Type*} [Ring R] (a : R) (s : Finset ι) (F : ι → R) :
    commutator a (∑ i ∈ s, F i) = ∑ i ∈ s, commutator a (F i) := by
  simp [commutator, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem comm_right_sum {R ι : Type*} [Ring R] (s : Finset ι) (F : ι → R) (a : R) :
    commutator (∑ i ∈ s, F i) a = ∑ i ∈ s, commutator (F i) a := by
  simp [commutator, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private theorem coeffH_one :
    commutator (wedgeLeft (kahlerForm (1 : MetricMatrix n))) (coeffLower 1) =
      (∑ i : Axis n, create i * annihilate i) - (n : ℕ) • 1 := by
  classical
  let K := coeffLower (1 : MetricMatrix n)
  change commutator (wedgeLeft (kahlerForm 1)) K = _
  rw [commutator_swap, coeffLefschetz_one, comm_left_sum, Fin.sum_univ_add]
  have h (j : Fin n) :
      commutator K (create (j.castAdd n) * create (j.natAdd n)) =
        1 - (create (j.natAdd n) * annihilate (j.natAdd n)) -
          (create (j.castAdd n) * annihilate (j.castAdd n)) := by
    have he := annihilate_create (j.natAdd n) (j.natAdd n)
    rw [if_pos rfl] at he
    rw [comm_left_mul, coeffLower_create_real, coeffLower_create_imag, eq_sub_of_add_eq he]
    apply LinearMap.ext
    intro b
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.neg_apply, map_neg, sub_eq_add_neg]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  abel

private theorem coeffH_create (j : Axis n) :
    commutator (commutator (wedgeLeft (kahlerForm 1)) (coeffLower 1)) (create j) = create j := by
  classical
  rw [coeffH_one]
  have h (i : Axis n) :
      commutator (create i * annihilate i) (create j) = if i = j then create i else 0 := by
    rw [comm_prod_odd, annihilate_create, create_anticommute, zero_mul, sub_zero]
    split <;> simp
  have hzero : commutator ((n : ℕ) • (1 : Module.End ℂ (Coeff n))) (create j) = 0 := by
    rw [nsmul_eq_mul, mul_one, commutator, Nat.cast_commute, sub_self]
  simp only [commutator, sub_mul, mul_sub] at hzero ⊢
  rw [show ∀ a b c d : Module.End ℂ (Coeff n), a - b - (c - d) = (a - c) - (b - d) by
    intros; abel, hzero, sub_zero, ← commutator, comm_right_sum]
  simp [h]

private theorem coeffH_annihilate (j : Axis n) :
    commutator (commutator (wedgeLeft (kahlerForm 1)) (coeffLower 1)) (annihilate j) = -annihilate j := by
  classical
  rw [coeffH_one]
  have h (i : Axis n) :
      commutator (create i * annihilate i) (annihilate j) = -(if j = i then annihilate i else 0) := by
    rw [comm_prod_odd, annihilate_anticommute, mul_zero, zero_sub,
      anticommutator_swap (annihilate j), annihilate_create]
    split <;> simp
  have hzero : commutator ((n : ℕ) • (1 : Module.End ℂ (Coeff n))) (annihilate j) = 0 := by
    rw [nsmul_eq_mul, mul_one, commutator, Nat.cast_commute, sub_self]
  simp only [commutator, sub_mul, mul_sub] at hzero ⊢
  rw [show ∀ a b c d : Module.End ℂ (Coeff n), a - b - (c - d) = (a - c) - (b - d) by
    intros; abel, hzero, sub_zero, ← commutator, comm_right_sum]
  simp only [h, ← Finset.sum_neg_distrib, eq_comm]
  simp

private theorem coeffSl2_one :
    let L := wedgeLeft (kahlerForm (1 : MetricMatrix n))
    let K := coeffLower (1 : MetricMatrix n)
    commutator (commutator L K) L = (2 : ℂ) • L ∧
    commutator (commutator L K) K = (-2 : ℂ) • K := by
  let L := wedgeLeft (kahlerForm (1 : MetricMatrix n))
  let K := coeffLower (1 : MetricMatrix n)
  let H := commutator L K
  change commutator H L = (2 : ℂ) • L ∧ commutator H K = (-2 : ℂ) • K
  constructor
  · change commutator H (wedgeLeft (kahlerForm 1)) = (2 : ℂ) • wedgeLeft (kahlerForm 1)
    rw [coeffLefschetz_one, comm_left_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comm_left_mul, show ∀ j, commutator H (create j) = create j from coeffH_create, two_smul]
  · change commutator H (coeffLower 1) = (-2 : ℂ) • coeffLower 1
    rw [coeffLower_one, comm_left_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [comm_left_mul, show ∀ j, commutator H (annihilate j) = -annihilate j from coeffH_annihilate,
      neg_smul, two_smul]
    apply LinearMap.ext
    intro b
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_add]

private theorem kahlerForm_pullback (G : MetricMatrix n) (D : Model n →L[ℂ] Model n)
    (hs : ∀ i j, G i j = G j i)
    (hJ : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w) :
    let A := matrixOfMap (D.restrictScalars ℝ)
    kahlerForm (Aᵀ * G * A) = pullback A (kahlerForm G) := by
  let A := matrixOfMap (D.restrictScalars ℝ)
  change kahlerForm (Aᵀ * G * A) = pullback A (kahlerForm G)
  have hd := metricEval_complex_diagonal G hs hJ
  have he (z w : Model n) : metricEval (Aᵀ * G * A) z w = metricEval G (D z) (D w) := by
    rw [metricEval_congruence_matrix, mapOfMatrix_matrixOfMap]
    rfl
  have hd' (z : Model n) : metricEval (Aᵀ * G * A) (complexStructure z) z = 0 := by
    rw [he, ← complexStructure_comm, hd]
  funext s
  by_cases h : s.card = 2
  · rw [← asAlt_axis (kahlerForm _) s h, ← asAlt_axis (pullback _ _) s h,
      asAlt_comp, asAlt_kahler _ hd', asAlt_kahler _ hd]
    change (metricEval (Aᵀ * G * A) _ _ : ℂ) = (metricEval G _ _ : ℂ)
    rw [he]
    exact congrArg (fun z : Model n => (metricEval G z (D (axisVector (s.orderEmbOfFin h 1))) : ℂ))
      (complexStructure_comm D _).symm
  · change kahlerForm (Aᵀ * G * A) s =
      ∑ t, (minorDet A t s : ℂ) * kahlerForm G t
    rw [kahlerForm, dif_neg h]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    by_cases ht : s.card = t.card
    · simp [kahlerForm, ← ht, h]
    · simp [minorDet, ht]

private theorem coeffLower_pullback (G : MetricMatrix n) (D : Model n →L[ℂ] Model n)
    (hG : G.PosDef)
    (hJ : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w)
    (hA : 0 < (matrixOfMap (D.restrictScalars ℝ)).det) (a : Coeff n) :
    let A := matrixOfMap (D.restrictScalars ℝ)
    coeffLower (Aᵀ * G * A) (pullback A a) = pullback A (coeffLower G a) := by
  let A := matrixOfMap (D.restrictScalars ℝ)
  have hs (i j : Axis n) : G i j = G j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian.eq j) i
  change parity (hodgeStar (Aᵀ * G * A)
    (wedge (kahlerForm (Aᵀ * G * A)) (hodgeStar (Aᵀ * G * A) (pullback A a)))) =
      pullback A (parity (hodgeStar G (wedge (kahlerForm G) (hodgeStar G a))))
  rw [hodgeStar_pullback _ _ _ rfl hG hA, kahlerForm_pullback G D hs hJ,
    wedge_pullback, hodgeStar_pullback _ _ _ rfl hG hA, pullback_parity]

private theorem coeffSl2 (G : MetricMatrix n) (hG : G.PosDef)
    (hJ : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w) :
    let L := wedgeLeft (kahlerForm G)
    let K := coeffLower G
    commutator (commutator L K) L = (2 : ℂ) • L ∧
    commutator (commutator L K) K = (-2 : ℂ) • K := by
  let L := wedgeLeft (kahlerForm G)
  let K := coeffLower G
  let l := wedgeLeft (kahlerForm (1 : MetricMatrix n))
  let k := coeffLower (1 : MetricMatrix n)
  change commutator (commutator L K) L = (2 : ℂ) • L ∧
    commutator (commutator L K) K = (-2 : ℂ) • K
  obtain ⟨D, hA, he⟩ := metric_normalize G hG hJ
  let A := matrixOfMap (D.restrictScalars ℝ)
  have hs (i j : Axis n) : G i j = G j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG.isHermitian.eq j) i
  have hl (a : Coeff n) : pullback A (L a) = l (pullback A a) := by
    change pullback A (wedge (kahlerForm G) a) =
      wedge (kahlerForm 1) (pullback A a)
    rw [← he, kahlerForm_pullback G D hs hJ, wedge_pullback]
  have hk (a : Coeff n) : pullback A (K a) = k (pullback A a) := by
    simpa only [he] using (coeffLower_pullback G D hG hJ hA a).symm
  have hinj : Function.Injective (pullback A) := by
    intro a b h
    have h' := congrArg (pullback A⁻¹) h
    rwa [← pullback_mul, ← pullback_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.ne'),
      pullback_one, pullback_one] at h'
  obtain ⟨hl', hk'⟩ := coeffSl2_one (n := n)
  constructor <;> apply LinearMap.ext <;> intro a <;> apply hinj
  · simpa only [commutator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul, hl, hk] using congrArg (fun F : Module.End ℂ (Coeff n) =>
      F (pullback A a)) hl'
  · simpa only [commutator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul, hl, hk] using congrArg (fun F : Module.End ℂ (Coeff n) =>
      F (pullback A a)) hk'
end

section
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M]

private theorem coordinate_sl2 (g : KahlerMetric (n := n) M) :
    let A := gluedOperators g
    commutator (commutator A.lefschetz A.dualLefschetz) A.lefschetz =
      (2 : ℂ) • A.lefschetz ∧
    commutator (commutator A.lefschetz A.dualLefschetz) A.dualLefschetz =
      (-2 : ℂ) • A.dualLefschetz := by
  let A := gluedOperators g
  constructor <;> apply LinearMap.ext <;> intro a <;> apply forms_ext_target <;> intro e x hx
  all_goals
    let ev : Forms (n := n) M →ₗ[ℂ] Coeff n :=
      { toFun := fun b => b.val e x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let l := wedgeLeft (kahlerForm (g.matrix e x))
    let k := coeffLower (g.matrix e x)
    have hl (b : Forms (n := n) M) : ev (A.lefschetz b) = l (ev b) :=
      A.lefschetz_apply b e x hx
    have hk (b : Forms (n := n) M) : ev (A.dualLefschetz b) = k (ev b) :=
      A.dualLefschetz_apply b e x hx
    obtain ⟨h₁, h₂⟩ := coeffSl2 (g.matrix e x) (metric_posDef g e x hx) (g.hermitian e x hx)
  · change ev ((commutator (commutator A.lefschetz A.dualLefschetz) A.lefschetz) a) =
      ev (((2 : ℂ) • A.lefschetz) a)
    simpa only [commutator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul, hl, hk] using congrArg (fun F : Module.End ℂ (Coeff n) => F (ev a)) h₁
  · change ev ((commutator (commutator A.lefschetz A.dualLefschetz) A.dualLefschetz) a) =
      ev (((-2 : ℂ) • A.dualLefschetz) a)
    simpa only [commutator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul, hl, hk] using congrArg (fun F : Module.End ℂ (Coeff n) => F (ev a)) h₂
end

section
open Filter
open scoped BigOperators ContDiff Topology Matrix Matrix.Norms.Elementwise

variable {n : ℕ}

private noncomputable def metricFunctional (z w : Model n) : MetricMatrix n →L[ℝ] ℝ :=
  ({ toFun := fun G => metricEval G z w
     map_add' := by
       intro A B
       simp [metricEval, add_mul, mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intro c G
       simp [metricEval, Matrix.smul_apply, Finset.mul_sum, mul_left_comm, mul_assoc] }
    : MetricMatrix n →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem fderiv_metric_eval {G : Model n → MetricMatrix n} {x : Model n}
    (hG : DifferentiableAt ℝ G x) (a z w : Model n) :
    fderiv ℝ (fun y => metricEval (G y) z w) x a =
      metricEval (fderiv ℝ G x a) z w := by
  have hh : HasFDerivAt (fun y => metricFunctional z w (G y))
      ((metricFunctional z w).comp (fderiv ℝ G x)) x :=
    (metricFunctional z w).hasFDerivAt.comp x (f := G) hG.hasFDerivAt
  exact congrArg (fun D : Model n →L[ℝ] ℝ => D a) hh.fderiv

private theorem metric_matrix_differentiable {G : Model n → MetricMatrix n} {x : Model n}
    (hG : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x) : DifferentiableAt ℝ G x := by
  exact differentiableAt_pi.mpr (fun i => differentiableAt_pi.mpr (hG i))

private theorem metric_derivative_symm_hermitian {G : Model n → MetricMatrix n}
    {x : Model n} (hG : DifferentiableAt ℝ G x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hJ : ∀ᶠ y in 𝓝 x, ∀ z w, metricEval (G y) (complexStructure z) (complexStructure w) =
      metricEval (G y) z w) :
    (∀ a z w, metricEval (fderiv ℝ G x a) z w = metricEval (fderiv ℝ G x a) w z) ∧
    (∀ a z w, metricEval (fderiv ℝ G x a) (complexStructure z) (complexStructure w) =
      metricEval (fderiv ℝ G x a) z w) := by
  constructor
  · intro a z w
    rw [← fderiv_metric_eval hG, ← fderiv_metric_eval hG]
    have he : (fun y => metricEval (G y) z w) =ᶠ[𝓝 x]
        (fun y => metricEval (G y) w z) :=
      hs.mono fun y hy => metricEval_symm (G y) hy z w
    exact congrArg (fun D : Model n →L[ℝ] ℝ => D a) he.fderiv_eq
  · intro a z w
    rw [← fderiv_metric_eval hG, ← fderiv_metric_eval hG]
    have he : (fun y => metricEval (G y) (complexStructure z) (complexStructure w)) =ᶠ[𝓝 x]
        (fun y => metricEval (G y) z w) := hJ.mono fun y hy => hy z w
    exact congrArg (fun D : Model n →L[ℝ] ℝ => D a) he.fderiv_eq

private theorem metric_derivative_closed {G : Model n → MetricMatrix n} {x : Model n}
    (hG : DifferentiableAt ℝ G x)
    (hω : ∀ s, ContDiffAt ℝ ∞ (fun y => kahlerForm (G y) s) x)
    (hd : ∀ᶠ y in 𝓝 x, ∀ z, metricEval (G y) (complexStructure z) z = 0)
    (hc : exteriorD (fun y => kahlerForm (G y)) x = 0)
    (a b c : Model n) :
    metricEval (fderiv ℝ G x a) (complexStructure b) c -
      metricEval (fderiv ℝ G x b) (complexStructure a) c +
      metricEval (fderiv ℝ G x c) (complexStructure a) b = 0 := by
  let f := fun y => asAlt 2 (kahlerForm (G y))
  have hf : DifferentiableAt ℝ f x :=
    (smoothAt_asAlt hω).differentiableAt (by simp)
  have he (v : Fin 2 → Model n) (z : Model n) :
      fderiv ℝ (fun y => f y v) x z =
        (metricEval (fderiv ℝ G x z) (complexStructure (v 0)) (v 1) : ℂ) := by
    let T := metricFunctional (complexStructure (v 0)) (v 1)
    have heq : (fun y => f y v) =ᶠ[𝓝 x] (fun y => (T (G y) : ℂ)) :=
      hd.mono fun y hy => by
        change f y v = _
        rw [show f y = kahlerAlt (G y) hy from asAlt_kahler _ _]
        rfl
    have hm : HasFDerivAt (fun y => T (G y)) (T.comp (fderiv ℝ G x)) x :=
      T.hasFDerivAt.comp x (f := G) hG.hasFDerivAt
    rw [heq.fderiv_eq]
    exact congrArg (fun D : Model n →L[ℝ] ℂ => D z)
      (Complex.ofRealCLM.hasFDerivAt.comp x hm).fderiv
  have hzero : extDeriv f x = 0 := by
    rw [← asAlt_exteriorD hf, hc]
    unfold asAlt
    apply Finset.sum_eq_zero
    intro s hs
    split <;> simp
  have h := congrArg (fun X : ContinuousAlternatingMap ℝ (Model n) ℂ (Fin 3) => X ![a,b,c]) hzero
  change extDeriv f x ![a,b,c] = (0 : ℂ) at h
  have hv0 : (0 : Fin 3).removeNth ![a,b,c] = ![b,c] := by funext i; fin_cases i <;> rfl
  have hv1 : (1 : Fin 3).removeNth ![a,b,c] = ![a,c] := by funext i; fin_cases i <;> rfl
  have hv2 : (2 : Fin 3).removeNth ![a,b,c] = ![a,b] := by funext i; fin_cases i <;> rfl
  rw [extDeriv_apply hf, Fin.sum_univ_three] at h
  simp only [hv0, hv1, hv2, he] at h
  change (1 : ℤ) • (metricEval (fderiv ℝ G x a) (complexStructure b) c : ℂ) +
      (-1 : ℤ) • (metricEval (fderiv ℝ G x b) (complexStructure a) c : ℂ) +
      (1 : ℤ) • (metricEval (fderiv ℝ G x c) (complexStructure a) b : ℂ) = 0 at h
  simp only [one_zsmul, neg_one_zsmul, ← sub_eq_add_neg] at h
  exact_mod_cast h

private theorem hermitian_skew (T : MetricMatrix n)
    (hJ : ∀ z w : Model n, metricEval T (complexStructure z) (complexStructure w) =
      metricEval T z w) (z w : Model n) :
    metricEval T (complexStructure z) w = -metricEval T z (complexStructure w) := by
  have h := hJ z (complexStructure w)
  rw [complexStructure_sq, metricEval_smul_right, neg_one_mul] at h
  linarith

private noncomputable def christoffelScalar (DG : Model n →L[ℝ] MetricMatrix n)
    (a b c : Model n) : ℝ :=
  (metricEval (DG a) b c + metricEval (DG b) a c - metricEval (DG c) a b) / 2

private theorem christoffelScalar_symm (DG : Model n →L[ℝ] MetricMatrix n)
    (hs : ∀ a b c, metricEval (DG a) b c = metricEval (DG a) c b)
    (a b c : Model n) :
    christoffelScalar DG a b c = christoffelScalar DG b a c := by
  unfold christoffelScalar
  rw [hs c a b]
  ring

private theorem christoffelScalar_skew (DG : Model n →L[ℝ] MetricMatrix n)
    (hs : ∀ a b c, metricEval (DG a) b c = metricEval (DG a) c b)
    (hJ : ∀ a z w, metricEval (DG a) (complexStructure z) (complexStructure w) =
      metricEval (DG a) z w)
    (hc : ∀ a b c, metricEval (DG a) (complexStructure b) c -
      metricEval (DG b) (complexStructure a) c +
      metricEval (DG c) (complexStructure a) b = 0)
    (a b c : Model n) :
    christoffelScalar DG a (complexStructure b) c =
      -christoffelScalar DG a b (complexStructure c) := by
  have hj := hermitian_skew (DG a) (hJ a) b c
  have h₁ := hc a b c
  have h₂ := hc a (complexStructure b) (complexStructure c)
  rw [complexStructure_sq, metricEval_smul_left, neg_one_mul,
    hJ (complexStructure c) a b, hJ (complexStructure b) a c] at h₂
  rw [hermitian_skew (DG b) (hJ b) a c, hermitian_skew (DG c) (hJ c) a b] at h₁
  unfold christoffelScalar
  linarith

private theorem christoffelScalar_metric (DG : Model n →L[ℝ] MetricMatrix n)
    (hs : ∀ a b c, metricEval (DG a) b c = metricEval (DG a) c b)
    (a b c : Model n) :
    christoffelScalar DG a b c + christoffelScalar DG a c b =
      metricEval (DG a) b c := by
  unfold christoffelScalar
  rw [hs a c b]
  ring
end

section
open scoped Matrix Matrix.Norms.Elementwise BigOperators ContDiff Topology
open Filter

variable {n : ℕ}

private theorem metricFunctional_apply (z w : Model n) (G : MetricMatrix n) :
    metricFunctional z w G = metricEval G z w := rfl

private theorem gammaScalar_add (D : Model n →L[ℝ] MetricMatrix n) (a b c d : Model n) :
    christoffelScalar D a (b + c) d =
      christoffelScalar D a b d + christoffelScalar D a c d := by
  unfold christoffelScalar
  rw [metricEval_add_left, metricEval_add_right]
  rw [← metricFunctional_apply a d, map_add, map_add, metricFunctional_apply, metricFunctional_apply]
  ring

private theorem gammaScalar_smul (D : Model n →L[ℝ] MetricMatrix n) (a b d : Model n) (r : ℝ) :
    christoffelScalar D a (r • b) d = r * christoffelScalar D a b d := by
  unfold christoffelScalar
  rw [metricEval_smul_left, metricEval_smul_right]
  rw [← metricFunctional_apply a d, map_smul, map_smul, metricFunctional_apply, smul_eq_mul]
  ring

private noncomputable def gammaScalarThird (D : Model n →L[ℝ] MetricMatrix n) (a b : Model n) :
    Model n →ₗ[ℝ] ℝ where
  toFun := christoffelScalar D a b
  map_add' c d := by
    change christoffelScalar D a b (c + d) = christoffelScalar D a b c + christoffelScalar D a b d
    unfold christoffelScalar
    rw [metricEval_add_right, metricEval_add_right, ← metricFunctional_apply a b,
      map_add, map_add, metricFunctional_apply, metricFunctional_apply]
    ring
  map_smul' r c := by
    change christoffelScalar D a b (r • c) = r * christoffelScalar D a b c
    unfold christoffelScalar
    rw [metricEval_smul_right, metricEval_smul_right, ← metricFunctional_apply a b,
      map_smul, map_smul, metricFunctional_apply, smul_eq_mul]
    ring

private noncomputable def christoffel (G : MetricMatrix n) (D : Model n →L[ℝ] MetricMatrix n)
    (hs : ∀ a b c, metricEval (D a) b c = metricEval (D a) c b) :
    Model n →L[ℝ] Model n →L[ℝ] Model n := by
  let V (a b : Model n) : Model n :=
    mapOfMatrix G⁻¹ ((coordinateEquiv n).symm (fun i => christoffelScalar D a b (axisVector i)))
  have hv (a b : Model n) : V a b = V b a := by
    dsimp [V]
    congr 2
    funext i
    exact christoffelScalar_symm D hs _ _ _
  have ha (a b c : Model n) : V a (b + c) = V a b + V a c := by
    dsimp [V]
    rw [← map_add, ← map_add]
    congr 2
    funext i
    apply gammaScalar_add
  have hm (a b : Model n) (r : ℝ) : V a (r • b) = r • V a b := by
    dsimp [V]
    rw [← map_smul, ← map_smul]
    congr 2
    funext i
    apply gammaScalar_smul
  exact (LinearMap.mk₂ ℝ V (fun a b c => by rw [hv (a + b), ha, hv c a, hv c b])
    (fun r a b => by rw [hv (r • a), hm, hv b a]) ha (fun r a b => hm a b r)).toContinuousBilinearMap

private theorem christoffel_pair (G : MetricMatrix n) (D : Model n →L[ℝ] MetricMatrix n)
    (hG : G.PosDef) (hs : ∀ a b c, metricEval (D a) b c = metricEval (D a) c b)
    (a b c : Model n) :
    metricEval G (christoffel G D hs a b) c = christoffelScalar D a b c := by
  change metricEval G (mapOfMatrix G⁻¹ ((coordinateEquiv n).symm
    (fun i => christoffelScalar D a b (axisVector i)))) c = _
  have hsym : Gᵀ = G := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
  rw [← metricEval_matrix_left, Matrix.transpose_nonsing_inv, hsym,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG.det_pos.ne'), metricEval_one]
  simp only [← coordinateEquiv_apply, LinearEquiv.apply_symm_apply]
  conv_rhs =>
    change gammaScalarThird D a b c
    rw [← (axisBasis n).sum_repr c, map_sum]
  simp only [map_smul, axisBasis_repr, axisBasis_apply, coordinateEquiv_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem metricEval_posDef_injective (G : MetricMatrix n) (hG : G.PosDef)
    {a b : Model n} (h : ∀ c, metricEval G a c = metricEval G b c) : a = b := by
  by_contra hne
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  have habc : (coordinateEquiv n (a - b)) ≠ 0 := fun he => hab ((coordinateEquiv n).map_eq_zero_iff.mp he)
  have hp := hG.dotProduct_mulVec_pos habc
  have he : metricEval G (a - b) (a - b) = 0 := by
    conv_lhs => enter [2]; rw [sub_eq_add_neg a b]
    rw [metricEval_add_left, ← neg_one_smul ℝ b, metricEval_smul_left, neg_one_mul,
      h (a - b), add_neg_cancel]
  exact (not_lt_of_ge (show metricEval G (a - b) (a - b) ≤ 0 from he.le))
    (by simpa only [Pi.star_apply, star_trivial, metricEval, Matrix.mulVec, dotProduct, coordinateEquiv_apply, Finset.mul_sum,
      ← mul_assoc] using hp)

private theorem christoffel_properties (G : MetricMatrix n) (D : Model n →L[ℝ] MetricMatrix n)
    (hG : G.PosDef) (hJG : ∀ z w, metricEval G (complexStructure z) (complexStructure w) = metricEval G z w)
    (hs : ∀ a b c, metricEval (D a) b c = metricEval (D a) c b)
    (hJ : ∀ a z w, metricEval (D a) (complexStructure z) (complexStructure w) = metricEval (D a) z w)
    (hc : ∀ a b c, metricEval (D a) (complexStructure b) c -
      metricEval (D b) (complexStructure a) c + metricEval (D c) (complexStructure a) b = 0) :
    let Γ := christoffel G D hs
    (∀ a b, Γ a b = Γ b a) ∧
    (∀ a b, Γ a (complexStructure b) = complexStructure (Γ a b)) ∧
    (∀ a b c, metricEval G (Γ a b) c + metricEval G (Γ a c) b = metricEval (D a) b c) := by
  let Γ := christoffel G D hs
  have hp (a b c : Model n) : metricEval G (Γ a b) c = christoffelScalar D a b c :=
    christoffel_pair G D hG hs a b c
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    apply metricEval_posDef_injective G hG
    intro c
    rw [hp, hp, christoffelScalar_symm D hs a b c]
  · intro a b
    apply metricEval_posDef_injective G hG
    intro c
    rw [hp, hermitian_skew G hJG, hp, christoffelScalar_skew D hs hJ hc]
  · intro a b c
    rw [hp, hp, christoffelScalar_metric D hs]
end

section
open Filter
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise Matrix
variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

private theorem param_smooth_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : E → Matrix ι ι ℝ)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) S := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem param_smooth_minor (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) (s t : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => minorDet (G x) s t) S := by
  classical
  by_cases h : t.card = s.card
  · simp only [minorDet, dif_pos h]
    exact param_smooth_det _ (fun i j => hG _ _)
  · simp only [minorDet, dif_neg h]
    exact contDiffOn_const

private theorem param_smooth_metric_inv (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0) (i j : Axis n) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) S := by
  classical
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((param_smooth_det G hG).inv hdet).mul (param_smooth_det _ fun k l => ?_)
  by_cases hk : k = j
  · subst k
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Axis n → ℝ) l) :
        ContDiffOn ℝ ∞ _ S)
  · simpa only [Matrix.updateRow_ne hk] using hG k l

private theorem param_smooth_hodgeStar (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0)
    (a : E → Coeff n) (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => hodgeStar (G x) (a x) s) S := by
  classical
  unfold hodgeStar
  dsimp only
  refine (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((param_smooth_det G hG).sqrt hdet))).mul ?_
  refine ContDiffOn.sum fun r _ => ?_
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
    (param_smooth_minor (fun x => (G x)⁻¹) (param_smooth_metric_inv G hG hdet) _ r)).mul (ha r)

private theorem param_smooth_kahlerForm (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => kahlerForm (G x) s) S := by
  classical
  by_cases hs : s.card = 2
  · simp only [kahlerForm, dif_pos hs]
    have he (z w : Model n) : ContDiffOn ℝ ∞ (fun x => metricEval (G x) z w) S := by
      unfold metricEval
      exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (contDiffOn_const.mul (hG i j)).mul contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (he _ _)
  · simp only [kahlerForm, dif_neg hs]
    exact contDiffOn_const

private theorem param_smooth_wedge (a b : E → Coeff n)
    (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (hb : ∀ s, ContDiffOn ℝ ∞ (fun x => b x s) S) (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => wedge (a x) (b x) s) S := by
  classical
  exact ContDiffOn.sum fun t _ => (contDiffOn_const.mul (ha t)).mul (hb _)

private theorem param_smooth_lower (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) S)
    (hdet : ∀ x ∈ S, (G x).det ≠ 0)
    (a : E → Coeff n) (ha : ∀ s, ContDiffOn ℝ ∞ (fun x => a x s) S)
    (s : Finset (Axis n)) :
    ContDiffOn ℝ ∞ (fun x => coeffLower (G x) (a x) s) S := by
  change ContDiffOn ℝ ∞ (fun x => (-1 : ℂ)^s.card *
    hodgeStar (G x) (wedge (kahlerForm (G x)) (hodgeStar (G x) (a x))) s) S
  exact contDiffOn_const.mul (param_smooth_hodgeStar G hG hdet _
    (param_smooth_wedge _ _ (param_smooth_kahlerForm G hG)
      (param_smooth_hodgeStar G hG hdet a ha)) s)

private theorem param_smooth_det_all (G : E → MetricMatrix n)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) :
    ContDiff ℝ ∞ (fun x => (G x).det) :=
  contDiffOn_univ.mp (param_smooth_det G fun i j => (hG i j).contDiffOn)

private theorem param_smooth_star_pair {p : MetricMatrix n × Coeff n} (hp : p.1.det ≠ 0)
    (s : Finset (Axis n)) :
    ContDiffAt ℝ ∞ (fun q : MetricMatrix n × Coeff n => hodgeStar q.1 q.2 s) p := by
  let U : Set (MetricMatrix n × Coeff n) := {q | q.1.det ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage (param_smooth_det_all Prod.fst (fun i j => by fun_prop)).continuous
  apply (param_smooth_hodgeStar Prod.fst (fun i j => by fun_prop) (fun q hq => hq)
    Prod.snd (fun s => by fun_prop) s p hp).contDiffAt
  exact hU.mem_nhds hp

private theorem param_smooth_lower_pair {p : MetricMatrix n × Coeff n} (hp : p.1.det ≠ 0)
    (s : Finset (Axis n)) :
    ContDiffAt ℝ ∞ (fun q : MetricMatrix n × Coeff n => coeffLower q.1 q.2 s) p := by
  let U : Set (MetricMatrix n × Coeff n) := {q | q.1.det ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage (param_smooth_det_all Prod.fst (fun i j => by fun_prop)).continuous
  apply (param_smooth_lower Prod.fst (fun i j => by fun_prop) (fun q hq => hq)
    Prod.snd (fun s => by fun_prop) s p hp).contDiffAt
  exact hU.mem_nhds hp
end

section
open scoped Matrix Matrix.Norms.Elementwise BigOperators ContDiff Topology
open Filter

variable {n : ℕ}

private theorem const_metric_jet {G : Model n → MetricMatrix n} {a : Model n → Coeff n}
    {x : Model n} (hG : HasFDerivAt (𝕜 := ℝ) G 0 x) (ha : DifferentiableAt ℝ a x) :
    HasFDerivAt (fun y => (G y, a y))
      ((0 : Model n →L[ℝ] MetricMatrix n).prod (fderiv ℝ a x)) x ∧
    HasFDerivAt (fun y => (G x, a y))
      ((0 : Model n →L[ℝ] MetricMatrix n).prod (fderiv ℝ a x)) x :=
  ⟨hG.prodMk ha.hasFDerivAt, (hasFDerivAt_const _ _).prodMk ha.hasFDerivAt⟩

private theorem const_metric_fderiv {G : Model n → MetricMatrix n} {a : Model n → Coeff n}
    {x : Model n} (hG : HasFDerivAt (𝕜 := ℝ) G 0 x) (ha : DifferentiableAt ℝ a x)
    {F : MetricMatrix n × Coeff n → Coeff n} (hF : DifferentiableAt ℝ F (G x, a x)) :
    fderiv ℝ (fun y => F (G y, a y)) x =
      fderiv ℝ (fun y => F (G x, a y)) x := by
  obtain ⟨h₁, h₂⟩ := const_metric_jet hG ha
  exact (hF.hasFDerivAt.comp x h₁).fderiv.trans (hF.hasFDerivAt.comp x h₂).fderiv.symm

private theorem exteriorD_same_fderiv {a b : Model n → Coeff n} {x : Model n}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h : fderiv ℝ a x = fderiv ℝ b x) : exteriorD a x = exteriorD b x := by
  rw [exteriorD_create ha, exteriorD_create hb, h]

private theorem localTwistedD_same_fderiv {a b : Model n → Coeff n} {x : Model n}
    (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x)
    (hb : ∀ s, ContDiffAt ℝ ∞ (fun y => b y s) x)
    (h : fderiv ℝ a x = fderiv ℝ b x) : localTwistedD a x = localTwistedD b x := by
  rw [localTwistedD_create ha, localTwistedD_create hb, h]

private theorem coeffVariable_flatJet {G : Model n → MetricMatrix n} {a : Model n → Coeff n}
    {x : Model n} (hG : G x = 1) (hG' : HasFDerivAt (𝕜 := ℝ) G 0 x)
    (hGs : ContDiffAt ℝ ∞ G x) (ha : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x) :
    (coeffLower (G x) (exteriorD a x) - exteriorD (fun y => coeffLower (G y) (a y)) x =
      hodgeStar (G x) (localTwistedD (fun y => hodgeStar (G y) (a y)) x)) ∧
    (coeffLower (G x) (localTwistedD a x) - localTwistedD (fun y => coeffLower (G y) (a y)) x =
      -hodgeStar (G x) (exteriorD (fun y => hodgeStar (G y) (a y)) x)) := by
  have has : ContDiffAt ℝ ∞ a x := contDiffAt_pi.mpr ha
  have had := has.differentiableAt (by simp)
  have hd : (G x).det ≠ 0 := by rw [hG, Matrix.det_one]; exact one_ne_zero
  have hK := param_smooth_lower_pair (p := (G x, a x)) hd
  have hS := param_smooth_star_pair (p := (G x, a x)) hd
  have comp (F : MetricMatrix n × Coeff n → Coeff n)
      (hF : ∀ s, ContDiffAt ℝ ∞ (fun q => F q s) (G x, a x)) :
      (∀ s, ContDiffAt ℝ ∞ (fun y => F (G y, a y) s) x) ∧
      (∀ s, ContDiffAt ℝ ∞ (fun y => F (G x, a y) s) x) ∧
      fderiv ℝ (fun y => F (G y, a y)) x = fderiv ℝ (fun y => F (G x, a y)) x := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have hp : ContDiffAt ℝ ∞ (fun y => (G y, a y)) x := hGs.prodMk has
      exact (hF s).comp x (f := fun y => (G y, a y)) hp
    · intro s
      have hp : ContDiffAt ℝ ∞ (fun y => (G x, a y)) x := contDiffAt_const.prodMk has
      exact (hF s).comp x (f := fun y => (G x, a y)) hp
    · exact const_metric_fderiv hG' had ((contDiffAt_pi.mpr hF).differentiableAt (by simp))
  obtain ⟨k, k₀, kd⟩ := comp (fun q => coeffLower q.1 q.2) hK
  obtain ⟨s, s₀, sd⟩ := comp (fun q => hodgeStar q.1 q.2) hS
  have ek := exteriorD_same_fderiv
    ((contDiffAt_pi.mpr k).differentiableAt (by simp))
    ((contDiffAt_pi.mpr k₀).differentiableAt (by simp)) kd
  have es := exteriorD_same_fderiv
    ((contDiffAt_pi.mpr s).differentiableAt (by simp))
    ((contDiffAt_pi.mpr s₀).differentiableAt (by simp)) sd
  have jk := localTwistedD_same_fderiv k k₀ kd
  have js := localTwistedD_same_fderiv s s₀ sd
  change (coeffLower (G x) (exteriorD a x) -
      exteriorD (fun y => coeffLower (G y) (a y)) x =
        hodgeStar (G x) (localTwistedD (fun y => hodgeStar (G y) (a y)) x)) ∧
    (coeffLower (G x) (localTwistedD a x) - localTwistedD (fun y => coeffLower (G y) (a y)) x =
      -hodgeStar (G x) (exteriorD (fun y => hodgeStar (G y) (a y)) x))
  change exteriorD (fun y => coeffLower (G y) (a y)) x =
    exteriorD (fun y => coeffLower (G x) (a y)) x at ek
  change exteriorD (fun y => hodgeStar (G y) (a y)) x =
    exteriorD (fun y => hodgeStar (G x) (a y)) x at es
  rw [ek, es, jk, js, hG]
  exact coeffFlat_differential a x ha
end

section
open scoped Matrix Matrix.Norms.Elementwise BigOperators ContDiff Topology
open Filter

variable {n : ℕ}

private theorem fderiv_metric_triple {G : Model n → MetricMatrix n} {v w : Model n → Model n}
    {x : Model n} (hG : DifferentiableAt ℝ G x) (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (a : Model n) :
    fderiv ℝ (fun y => metricEval (G y) (v y) (w y)) x a =
      metricEval (fderiv ℝ G x a) (v x) (w x) +
        metricEval (G x) (fderiv ℝ v x a) (w x) +
        metricEval (G x) (v x) (fderiv ℝ w x a) := by
  classical
  have hv' (i : Axis n) : HasFDerivAt (fun y => coordinate i (v y))
      ((coordinateCLM i).comp (fderiv ℝ v x)) x :=
    (coordinateCLM i).hasFDerivAt.comp x (f := v) hv.hasFDerivAt
  have hw' (i : Axis n) : HasFDerivAt (fun y => coordinate i (w y))
      ((coordinateCLM i).comp (fderiv ℝ w x)) x :=
    (coordinateCLM i).hasFDerivAt.comp x (f := w) hw.hasFDerivAt
  let P (i j : Axis n) : MetricMatrix n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Axis n => Axis n → ℝ) i)
  have hG' (i j : Axis n) : HasFDerivAt (fun y => G y i j)
      ((P i j).comp (fderiv ℝ G x)) x :=
    (P i j).hasFDerivAt.comp x (f := G) hG.hasFDerivAt
  have h (i j : Axis n) := ((hv' i).mul (hG' i j)).mul (hw' j)
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Axis n))) fun i _ =>
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Axis n))) fun j _ => h i j
  simp only [Pi.mul_apply] at hsum
  have hf : fderiv ℝ (fun y => metricEval (G y) (v y) (w y)) x = _ := hsum.fderiv
  rw [hf]
  unfold metricEval
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    show ∀ i (z : Model n), coordinateCLM i z = coordinate i z from fun _ _ => rfl,
    show ∀ i j (G : MetricMatrix n), P i j G = G i j from fun _ _ _ => rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem normal_parameter {G : Model n → MetricMatrix n} {x : Model n} {U : Set (Model n)}
    (hU : IsOpen U) (hx : x ∈ U)
    (hGs : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) U)
    (hG : (G x).PosDef)
    (hs : ∀ y ∈ U, ∀ i j, G y i j = G y j i)
    (hJ : ∀ y ∈ U, ∀ z w, metricEval (G y) (complexStructure z) (complexStructure w) = metricEval (G y) z w)
    (hc : exteriorD (fun y => kahlerForm (G y)) x = 0) :
    ∃ φ : Model n → Model n, φ 0 = x ∧ ContDiff ℝ ∞ φ ∧
      (∀ y, ∃ D : Model n →L[ℂ] Model n, D.restrictScalars ℝ = fderiv ℝ φ y) ∧
      0 < (derivativeMatrix φ 0).det ∧
      let G' := fun y => (derivativeMatrix φ y)ᵀ * G (φ y) * derivativeMatrix φ y
      G' 0 = 1 ∧ HasFDerivAt (𝕜 := ℝ) G' 0 0 := by
  have hUx : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hg : DifferentiableAt ℝ G x := metric_matrix_differentiable fun i j =>
    ((hGs i j x hx).contDiffAt hUx).differentiableAt (by simp)
  let DG := fderiv ℝ G x
  obtain ⟨hdS, hdJ⟩ := metric_derivative_symm_hermitian hg
    (hUx.mono fun y hy => hs y hy) (hUx.mono fun y hy => hJ y hy)
  have hdC := metric_derivative_closed hg
    (fun s => ((smooth_kahlerForm G hGs s) x hx).contDiffAt hUx)
    (hUx.mono fun y hy => metricEval_complex_diagonal (G y) (hs y hy) (hJ y hy)) hc
  let Γ := christoffel (G x) DG hdS
  obtain ⟨hΓs, hΓJ, hΓG⟩ := christoffel_properties (G x) DG hG (hJ x hx) hdS hdJ hdC
  obtain ⟨D, hdetD, hnorm⟩ := metric_normalize (G x) hG (hJ x hx)
  let F := D.restrictScalars ℝ
  let φ (y : Model n) := x + (F y - (1 / 2 : ℝ) • Γ (F y) (F y))
  let V (y : Model n) := F - (Γ (F y)).comp F
  have hφ0 : φ 0 = x := by simp [φ]
  have hV0 : V 0 = F := by simp [V]
  have hφ (y : Model n) : HasFDerivAt φ (V y) y := by
    have hL : F - (1 / 2 : ℝ) •
        ((Γ.precompR (Model n) (F y) F) + Γ.precompL (Model n) F (F y)) = V y := by
      apply ContinuousLinearMap.ext
      intro z
      change F z - (1 / 2 : ℝ) • (Γ (F y) (F z) + Γ (F z) (F y)) =
        F z - Γ (F y) (F z)
      rw [← hΓs (F y) (F z), ← two_smul ℝ, smul_smul]
      norm_num
    have h := (F.hasFDerivAt.sub ((Γ.hasFDerivAt_of_bilinear (x := y)
      F.hasFDerivAt F.hasFDerivAt).const_smul (1 / 2 : ℝ))).const_add x
    rw [hL] at h
    exact h
  have hφ' : ContDiff ℝ ∞ φ := by
    have hF : ContDiff ℝ ∞ F := F.contDiff
    have hΓ : ContDiff ℝ ∞ Γ := Γ.contDiff
    unfold φ
    fun_prop
  have hV (y : Model n) : ∃ D : Model n →L[ℂ] Model n, D.restrictScalars ℝ = fderiv ℝ φ y := by
    rw [(hφ y).fderiv]
    apply realCLM_toComplex
    intro z
    change D (complexStructure z) - Γ (F y) (D (complexStructure z)) =
      complexStructure (D z - Γ (F y) (D z))
    rw [← complexStructure_comm, hΓJ]
    simp only [complexStructure_eq_map, map_sub]
    rfl
  have hA (y : Model n) : derivativeMatrix φ y = matrixOfMap (V y) := by
    change matrixOfMap (fderiv ℝ φ y) = _
    rw [(hφ y).fderiv]
  let G' (y : Model n) := (derivativeMatrix φ y)ᵀ * G (φ y) * derivativeMatrix φ y
  have hx' : G' 0 = 1 := by dsimp [G']; rw [hA, hφ0, hV0]; exact hnorm
  refine ⟨φ, hφ0, hφ', hV, ?_, hx', ?_⟩
  · rw [hA, hV0]
    exact hdetD
  · have hGφ : HasFDerivAt (fun y => G (φ y)) (DG.comp F) 0 := by
      have hd : HasFDerivAt G DG (φ 0) := hφ0.symm ▸ hg.hasFDerivAt
      exact hV0 ▸ hd.comp 0 (hφ 0)
    have hv (z : Model n) : HasFDerivAt (fun y => V y z)
        (-((Γ (F z)).comp F)) 0 := by
      have he (y : Model n) : V y z = F z - Γ (F z) (F y) := by
        change F z - Γ (F y) (F z) = _
        rw [hΓs]
      simp_rw [he]
      exact ((Γ (F z)).comp F).hasFDerivAt.const_sub (F z)
    have hentry (i j : Axis n) : HasFDerivAt (fun y => G' y i j) (0 : Model n →L[ℝ] ℝ) (0 : Model n) := by
      have he (y : Model n) : G' y i j =
          metricEval (G (φ y)) (V y (axisVector i)) (V y (axisVector j)) := by
        calc
          G' y i j = metricEval (G' y) (axisVector i) (axisVector j) :=
            (metricEval_axis (G' y) i j).symm
          _ = _ := by
            dsimp [G']
            rw [hA, metricEval_congruence_matrix, mapOfMatrix_matrixOfMap]
      simp_rw [he]
      have hd := fderiv_metric_triple hGφ.differentiableAt
        (hv (axisVector i)).differentiableAt (hv (axisVector j)).differentiableAt
      have hdiff : DifferentiableAt ℝ
          (fun y => metricEval (G (φ y)) (V y (axisVector i)) (V y (axisVector j))) 0 := by
        unfold metricEval
        exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ =>
          (((coordinateCLM k).differentiableAt.comp 0 (hv _).differentiableAt).mul
            (differentiableAt_pi.mp (differentiableAt_pi.mp hGφ.differentiableAt k) l)).mul
              ((coordinateCLM l).differentiableAt.comp 0 (hv _).differentiableAt)
      convert hdiff.hasFDerivAt using 1
      ext z
      rw [hd, hGφ.fderiv, (hv (axisVector i)).fderiv, (hv (axisVector j)).fderiv, hφ0, hV0]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.zero_apply]
      have hsG := metricEval_symm (G x) (hs x hx)
      have hn (a b : Model n) : metricEval (G x) a (-b) = -metricEval (G x) a b := by
        rw [← neg_one_smul ℝ b, metricEval_smul_right, neg_one_mul]
      rw [← neg_one_smul ℝ (((Γ (F (axisVector i)) : Model n →L[ℝ] Model n) (F z))),
        metricEval_smul_left, neg_one_mul, hn, hsG (F (axisVector i)),
        hΓs (F (axisVector i)) (F z), hΓs (F (axisVector j)) (F z)]
      linarith [hΓG (F z) (F (axisVector i)) (F (axisVector j))]
    exact hasFDerivAt_pi.mpr (fun i => hasFDerivAt_pi.mpr (hentry i))
end

section
open S_mo_97074 Filter
open scoped Matrix Matrix.Norms.Elementwise BigOperators ContDiff Topology

variable {n : ℕ}

private theorem smooth_parameter_matrix {φ : Model n → Model n} (hφ : ContDiff ℝ ∞ φ) (i j : Axis n) :
    ContDiff ℝ ∞ (fun y => derivativeMatrix φ y i j) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  exact (coordinateCLM i).contDiff.comp (hd.clm_apply contDiff_const)

private theorem smooth_parameter_forms {φ : Model n → Model n} {b : Model n → Coeff n}
    {x : Model n} {U : Set (Model n)} (hU : IsOpen U) (hx : φ x ∈ U)
    (hφ : ContDiff ℝ ∞ φ) (hb : ∀ s, ContDiffOn ℝ ∞ (fun y => b y s) U) (s : Finset (Axis n)) :
    ContDiffAt ℝ ∞ (fun y => pullback (derivativeMatrix φ y) (b (φ y)) s) x := by
  classical
  change ContDiffAt ℝ ∞ (fun y => ∑ r, (minorDet (derivativeMatrix φ y) r s : ℂ) * b (φ y) r) x
  refine ContDiffAt.sum fun r _ => ?_
  have hm : ContDiff ℝ ∞ (fun y => minorDet (derivativeMatrix φ y) r s) :=
    contDiffOn_univ.mp (param_smooth_minor _ (fun i j => (smooth_parameter_matrix hφ i j).contDiffOn) r s)
  exact (Complex.ofRealCLM.contDiff.comp hm).contDiffAt.mul
    (((hb r (φ x) hx).contDiffAt (hU.mem_nhds hx)).comp x hφ.contDiffAt)

private theorem localTwistedD_natural {a b : Model n → Coeff n} {φ : Model n → Model n}
    {x : Model n} {U : Set (Model n)} (hU : IsOpen U) (hx : φ x ∈ U)
    (hb : ∀ s, ContDiffOn ℝ ∞ (fun y => b y s) U)
    (haa : ∀ s, ContDiffAt ℝ ∞ (fun y => a y s) x)
    (ha : a =ᶠ[𝓝 x] fun y => pullback (derivativeMatrix φ y) (b (φ y)))
    (hφ : ContDiffAt ℝ ∞ φ x)
    (hD : ∀ y, ∃ D : Model n →L[ℂ] Model n, D.restrictScalars ℝ = fderiv ℝ φ y) :
    localTwistedD a x = pullback (derivativeMatrix φ x) (localTwistedD b (φ x)) := by
  have hcomm (y : Model n) (c : ℝ) (v : Coeff n) :
      pullComplexStructure c (pullback (derivativeMatrix φ y) v) =
        pullback (derivativeMatrix φ y) (pullComplexStructure c v) := by
    obtain ⟨D, h⟩ := hD y
    have hm : derivativeMatrix φ y = matrixOfMap (D.restrictScalars ℝ) :=
      congrArg matrixOfMap h.symm
    rw [hm]
    exact pullComplexStructure_commute D c v
  have he : (fun y => pullComplexStructure 1 (a y)) =ᶠ[𝓝 x]
      (fun y => pullback (derivativeMatrix φ y) (pullComplexStructure 1 (b (φ y)))) := by
    filter_upwards [ha] with y hy
    change pullComplexStructure 1 (a y) = _
    rw [hy, hcomm]
  unfold localTwistedD
  rw [exteriorD_natural hU hx (smooth_pullback _ _ hb)
    (coeffCLM_smooth (pullComplexStructure 1) haa) he hφ, hcomm]
  rfl

private theorem local_kahler_differentials {G : Model n → MetricMatrix n} {x : Model n}
    {U : Set (Model n)} (hU : IsOpen U) (hx : x ∈ U)
    (hGs : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) U)
    (hp : ∀ y ∈ U, (G y).PosDef)
    (hs : ∀ y ∈ U, ∀ i j, G y i j = G y j i)
    (hJ : ∀ y ∈ U, ∀ z w, metricEval (G y) (complexStructure z) (complexStructure w) = metricEval (G y) z w)
    (hc : exteriorD (fun y => kahlerForm (G y)) x = 0)
    (b : Model n → Coeff n) (hb : ∀ s, ContDiffOn ℝ ∞ (fun y => b y s) U) :
    (coeffLower (G x) (exteriorD b x) - exteriorD (fun y => coeffLower (G y) (b y)) x =
      hodgeStar (G x) (localTwistedD (fun y => hodgeStar (G y) (b y)) x)) ∧
    (coeffLower (G x) (localTwistedD b x) - localTwistedD (fun y => coeffLower (G y) (b y)) x =
      -hodgeStar (G x) (exteriorD (fun y => hodgeStar (G y) (b y)) x)) := by
  obtain ⟨φ, hφ0, hφ, hD, hdet, hnorm, hjet⟩ := normal_parameter hU hx hGs (hp x hx) hs hJ hc
  let A := derivativeMatrix φ
  let G' (y : Model n) := (A y)ᵀ * G (φ y) * A y
  let a (y : Model n) := pullback (A y) (b (φ y))
  have hφx : φ 0 ∈ U := hφ0.symm ▸ hx
  have hφU : ∀ᶠ y in 𝓝 (0 : Model n), φ y ∈ U :=
    hφ.continuous.continuousAt (hU.mem_nhds hφx)
  have hdet' : ∀ᶠ y in 𝓝 (0 : Model n), 0 < (A y).det :=
    (param_smooth_det_all A (smooth_parameter_matrix hφ)).continuous.continuousAt
      (Ioi_mem_nhds hdet)
  have hnear : ∀ᶠ y in 𝓝 (0 : Model n), φ y ∈ U ∧ 0 < (A y).det := hφU.and hdet'
  have ha := smooth_parameter_forms hU hφx hφ hb
  have hG's : ContDiffAt ℝ ∞ G' 0 := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    simp only [G', Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
      ((smooth_parameter_matrix hφ l i).contDiffAt.mul
        (((hGs l k (φ 0) hφx).contDiffAt (hU.mem_nhds hφx)).comp 0 hφ.contDiffAt))).mul
      (smooth_parameter_matrix hφ k j).contDiffAt
  have hK (y : Model n) (hy : φ y ∈ U ∧ 0 < (A y).det) (v : Coeff n) :
      coeffLower (G' y) (pullback (A y) v) = pullback (A y) (coeffLower (G (φ y)) v) := by
    obtain ⟨D, he⟩ := hD y
    have hA : A y = matrixOfMap (D.restrictScalars ℝ) := congrArg matrixOfMap he.symm
    have hd := hy.2
    rw [hA] at hd
    simpa only [G', hA] using coeffLower_pullback (G (φ y)) D (hp _ hy.1) (hJ _ hy.1) hd v
  have hS (y : Model n) (hy : φ y ∈ U ∧ 0 < (A y).det) (v : Coeff n) :
      hodgeStar (G' y) (pullback (A y) v) = pullback (A y) (hodgeStar (G (φ y)) v) :=
    hodgeStar_pullback _ _ _ rfl (hp _ hy.1) hy.2 v
  have hKb : ∀ s, ContDiffOn ℝ ∞ (fun y => coeffLower (G y) (b y) s) U :=
    param_smooth_lower _ hGs (fun y hy => (hp y hy).det_pos.ne') _ hb
  have hSb : ∀ s, ContDiffOn ℝ ∞ (fun y => hodgeStar (G y) (b y) s) U :=
    smooth_hodgeStar _ hGs (fun y hy => (hp y hy).det_pos.ne') _ hb
  have hka : (fun y => coeffLower (G' y) (a y)) =ᶠ[𝓝 (0 : Model n)]
      fun y => pullback (A y) (coeffLower (G (φ y)) (b (φ y))) :=
    hnear.mono fun y hy => hK y hy _
  have hsa : (fun y => hodgeStar (G' y) (a y)) =ᶠ[𝓝 (0 : Model n)]
      fun y => pullback (A y) (hodgeStar (G (φ y)) (b (φ y))) :=
    hnear.mono fun y hy => hS y hy _
  have td (v w : Model n → Coeff n) (hw : ∀ s, ContDiffOn ℝ ∞ (fun y => w y s) U)
      (he : v =ᶠ[𝓝 (0 : Model n)] (fun y => pullback (A y) (w (φ y)))) :
      exteriorD v 0 = pullback (A 0) (exteriorD w (φ 0)) ∧
      localTwistedD v 0 = pullback (A 0) (localTwistedD w (φ 0)) := by
    have hv (s : Finset (Axis n)) : ContDiffAt ℝ ∞ (fun y => v y s) 0 :=
      (smooth_parameter_forms hU hφx hφ hw s).congr_of_eventuallyEq
        (he.mono fun y hy => congrFun hy s)
    exact ⟨exteriorD_natural hU hφx hw hv he hφ.contDiffAt,
      localTwistedD_natural hU hφx hw hv he hφ.contDiffAt hD⟩
  obtain ⟨hda, hja⟩ := td a b hb (EventuallyEq.rfl)
  obtain ⟨hdk, hjk⟩ := td (fun y => coeffLower (G' y) (a y))
    (fun y => coeffLower (G y) (b y)) hKb hka
  obtain ⟨hds, hjs⟩ := td (fun y => hodgeStar (G' y) (a y))
    (fun y => hodgeStar (G y) (b y)) hSb hsa
  have h0 : φ 0 ∈ U ∧ 0 < (A 0).det := ⟨hφx, hdet⟩
  obtain ⟨hd, hj⟩ := coeffVariable_flatJet (G := G') hnorm hjet hG's ha
  rw [hda, hdk, hjs, hK 0 h0, hS 0 h0, ← map_sub] at hd
  rw [hja, hjk, hds, hK 0 h0, hS 0 h0, ← map_sub, ← map_neg] at hj
  have hi : Function.Injective (pullback (A 0)) := by
    intro u v he
    have he' := congrArg (pullback (A 0)⁻¹) he
    rwa [← pullback_mul, ← pullback_mul, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hdet.ne'), pullback_one, pullback_one] at he'
  rw [← hφ0]
  exact ⟨hi hd, hi hj⟩
end

section
open S_mo_97074 Filter
open scoped Manifold ContDiff Topology

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M]

private theorem coordinate_first_order (g : KahlerMetric (n := n) M)
    (hlocal : ∀ (a : Forms (n := n) M) (e : Charts n M) (x : Model n), x ∈ e.val.target →
      let G := g.matrix e
      let b := a.val e
      (coeffLower (G x) (exteriorD b x) - exteriorD (fun y => coeffLower (G y) (b y)) x =
        hodgeStar (G x) (localTwistedD (fun y => hodgeStar (G y) (b y)) x)) ∧
      (coeffLower (G x) (localTwistedD b x) - localTwistedD (fun y => coeffLower (G y) (b y)) x =
        -hodgeStar (G x) (exteriorD (fun y => hodgeStar (G y) (b y)) x))) :
    let A := gluedOperators g
    commutator A.dualLefschetz A.dolbeault = Complex.I • A.partialBarAdjoint ∧
      commutator A.dualLefschetz A.partialBar = (-Complex.I) • A.partialAdjoint := by
  let A := gluedOperators g
  let K := A.dualLefschetz
  let S := starEnd g
  let D : FormEnd (n := n) M := exteriorEnd
  let T : FormEnd (n := n) M := jEnd (-1) * D * jEnd 1
  have ht (a : Forms (n := n) M) (e : Charts n M) (x : Model n) (hx : x ∈ e.val.target) :
      (T a).val e x = localTwistedD (a.val e) x := by
    change (jEnd (-1) (exteriorEnd (jEnd 1 a))).val e x = _
    rw [jEnd_apply, exteriorEnd_apply _ _ _ hx]
    rfl
  have hk (a : Forms (n := n) M) (e : Charts n M) (x : Model n) :
      (K a).val e x = coeffLower (g.matrix e x) (a.val e x) := rfl
  have hd : commutator K D = S * T * S := by
    apply LinearMap.ext
    intro a
    apply forms_ext_target
    intro e x hx
    change (K (D a)).val e x - (D (K a)).val e x = (S (T (S a))).val e x
    rw [hk, exteriorEnd_apply _ _ _ hx, exteriorEnd_apply _ _ _ hx,
      starEnd_apply, ht _ _ _ hx]
    exact (hlocal a e x hx).1
  have hj : commutator K T = -(S * D * S) := by
    apply LinearMap.ext
    intro a
    apply forms_ext_target
    intro e x hx
    change (K (T a)).val e x - (T (K a)).val e x = -(S (D (S a))).val e x
    rw [hk, ht _ _ _ hx, ht _ _ _ hx, starEnd_apply, exteriorEnd_apply _ _ _ hx]
    exact (hlocal a e x hx).2
  have h (c : ℂ) (hc : c * c = -1) :
      commutator K ((1 / 2 : ℂ) • (D + c • T)) =
        c • (-(S * ((1 / 2 : ℂ) • (D + c • T)) * S)) := by
    have ha (a b : FormEnd (n := n) M) :
        commutator K (a + b) = commutator K a + commutator K b := by
      simp only [commutator, mul_add, add_mul]
      abel
    rw [commutator_smul, ha, commutator_smul, hd, hj]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, neg_smul, smul_neg,
      smul_add, neg_add, neg_neg, smul_smul]
    have hcc : c * ((1 / 2 : ℂ) * c) = -(1 / 2 : ℂ) := by
      calc
        c * ((1 / 2 : ℂ) * c) = (1 / 2 : ℂ) * (c * c) := by ring
        _ = -(1 / 2 : ℂ) := by rw [hc, mul_neg_one]
    let X := S * D * S
    let Y := S * T * S
    apply LinearMap.ext
    intro a
    apply forms_ext_target
    intro e x hx
    funext s
    let z : ℂ := (X a).val e x s
    let w : ℂ := (Y a).val e x s
    change (1 / 2 : ℂ) * w + (1 / 2 * c) * -z =
      c * -((1 / 2) * z + (1 / 2 * c) * w)
    simp only [mul_neg]
    rw [mul_add, ← mul_assoc c (1 / 2 * c) w, hcc]
    ring
  constructor
  · change commutator K (dolbeaultEnd 1) = Complex.I • dolbeaultAdjointEnd g (-1)
    rw [dolbeaultAdjointEnd_star, neg_neg]
    simpa only [dolbeaultEnd, one_mul] using h Complex.I Complex.I_mul_I
  · change commutator K (dolbeaultEnd (-1)) = (-Complex.I) • dolbeaultAdjointEnd g 1
    rw [dolbeaultAdjointEnd_star]
    simpa only [dolbeaultEnd, neg_mul, one_mul] using h (-Complex.I) (by
      rw [neg_mul_neg, Complex.I_mul_I])
end

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℂ, Model n) ∞ M]
  [T2Space M] [SecondCountableTopology M] [Nonempty M]

private theorem coordinate_operators (g : KahlerMetric (n := n) M) :
    Nonempty (Operators g) :=
  ⟨gluedOperators g⟩

private theorem coordinate_kahler_relations (g : KahlerMetric (n := n) M) :
    let A := gluedOperators g
    KahlerRelations A.lefschetz A.dualLefschetz
      A.dolbeault A.partialBar A.partialAdjoint A.partialBarAdjoint := by
  let A := gluedOperators g
  obtain ⟨hl, hk⟩ := coordinate_sl2 g
  have remaining :
      commutator A.dualLefschetz A.dolbeault = Complex.I • A.partialBarAdjoint ∧
      commutator A.dualLefschetz A.partialBar = (-Complex.I) • A.partialAdjoint := by
    apply coordinate_first_order g
    intro a e x hx
    exact local_kahler_differentials e.val.open_target hx (g.smooth e)
      (fun y hy => metric_posDef g e y hy) (g.symmetric e) (g.hermitian e)
      (g.closed e x hx) (a.val e) (a.property.1 e)
  obtain ⟨kp, kq⟩ := remaining
  obtain ⟨pp, pq, qq⟩ := dolbeault_squares (n := n) (M := M)
  have lp := lefschetz_comm_dolbeault g 1
  have lq := lefschetz_comm_dolbeault g (-1)
  have ku := dualLefschetz_comm_adjoint g 1
  have kv := dualLefschetz_comm_adjoint g (-1)
  obtain ⟨hSK, hKS⟩ := star_dual_intertwines g
  have hU : A.partialAdjoint = -(starEnd g * A.partialBar * starEnd g) :=
    dolbeaultAdjointEnd_star g 1
  have hV : A.partialBarAdjoint = -(starEnd g * A.dolbeault * starEnd g) := by
    change dolbeaultAdjointEnd g (-1) = -(starEnd g * dolbeaultEnd 1 * starEnd g)
    simpa only [neg_neg] using dolbeaultAdjointEnd_star g (-1)
  have lu : commutator A.lefschetz A.partialAdjoint = Complex.I • A.partialBar := by
    simpa only [neg_neg] using adjoint_commutator_from_differential
      (starEnd g) A.grading A.lefschetz A.dualLefschetz A.partialBar A.partialAdjoint
      hSK hKS (starEnd_sq g) (grading_square A) (partialBar_odd A) hU (-Complex.I) kq
  have lv := adjoint_commutator_from_differential
    (starEnd g) A.grading A.lefschetz A.dualLefschetz A.dolbeault A.partialBarAdjoint
    hSK hKS (starEnd_sq g) (grading_square A) (dolbeault_odd A) hV Complex.I kp
  exact ⟨hl, hk, lp, lq, ku, kv, kp, kq, lu, lv, pp, pq, qq⟩

private theorem laplacian_nonzero (hn : 0 < n) {g : KahlerMetric (n := n) M}
    (A : Operators g)
    (h : KahlerRelations A.lefschetz A.dualLefschetz
      A.dolbeault A.partialBar A.partialAdjoint A.partialBarAdjoint) : generators A 3 ≠ 0 := by
  obtain ⟨p⟩ : Nonempty M := inferInstance
  let e : Charts n M := ⟨chartAt (Model n) p, chart_mem_atlas (Model n) p⟩
  let x := e.val p
  have hx : x ∈ e.val.target := e.val.map_source (mem_chart_source (Model n) p)
  let j : Axis n := ⟨0, by omega⟩
  let q : Model n → ℂ := fun y => axisCLM j (y - x) ^ 2
  have hq : ContDiff ℝ ∞ q := by
    exact ((axisCLM j).contDiff.comp (contDiff_id.sub contDiff_const)).pow 2
  exact laplacian_detects_scalar A h e x hx q hq (quadratic_codifferential_nonzero g e x hx j)

end Geometry

end OMA.Mo97074

open OMA.S_mo_97074 OMA.Mo97074

theorem OMA.solution : type_of% @OMA.S_mo_97074.main := by
  intro n m hn hm M _ _ _ _ _ _ N _ _ _ _ _ _ g h
  let A := gluedOperators g
  let B := gluedOperators h
  have cA := coordinate_kahler_relations g
  have cB := coordinate_kahler_relations h
  have hA := hasTable_of_relations A cA
  have hB := hasTable_of_relations B cB
  have iA := realize_injective A hA (laplacian_nonzero hn A cA)
  have iB := realize_injective B hB (laplacian_nonzero hm B cB)
  let a := toSUSY A hA iA
  let b := toSUSY B hB iB
  refine ⟨A, B, a.symm.trans b, ?_, ?_⟩
  · intro X Y
    obtain ⟨x, rfl⟩ := a.surjective X
    obtain ⟨y, rfl⟩ := a.surjective Y
    change b (a.symm (susyBracket A (a x) (a y))) =
      susyBracket B (b (a.symm (a x))) (b (a.symm (a y)))
    rw [← toSUSY_bracket A hA iA x y, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact toSUSY_bracket B hB iB x y
  · intro X
    obtain ⟨x, rfl⟩ := a.surjective X
    change b (a.symm (susyOddPart A (a x))) = susyOddPart B (b (a.symm (a x)))
    rw [← toSUSY_odd A hA iA x, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact toSUSY_odd B hB iB x
