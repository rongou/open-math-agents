import OMAStatements.S_mo_284259
import Mathlib

-- Problem: mo-284259
-- Upstream: https://mathoverflow.net/questions/284259
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_284259

open OMA.S_mo_284259

lemma sm_assoc (a b c : Bool) : signMul (signMul a b) c = signMul a (signMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma sm_comm (a b : Bool) : signMul a b = signMul b a := by
  cases a <;> cases b <;> rfl

lemma sm_self (a : Bool) : signMul a a = true := by
  cases a <;> rfl

lemma sm_true (a : Bool) : signMul a true = a := by
  cases a <;> rfl

lemma true_sm (a : Bool) : signMul true a = a := by
  cases a <;> rfl

lemma sm_cancel (a b : Bool) : signMul a (signMul a b) = b := by
  cases a <;> cases b <;> rfl

lemma sm_eq_true (a b : Bool) : signMul a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

lemma sv_mul {K : Type*} [CommRing K] (a b : Bool) :
    (signVal (signMul a b) : K) = signVal a * signVal b := by
  cases a <;> cases b <;> simp [signMul, signVal]

lemma sv_sq {K : Type*} [CommRing K] (a : Bool) :
    (signVal a : K) * signVal a = 1 := by
  cases a <;> simp [signVal]

lemma sv_ne {K : Type*} [CommRing K] (h : (1 : K) ≠ 0) (a : Bool) :
    (signVal a : K) ≠ 0 := by
  cases a <;> simpa [signVal] using h

def wappend {n} {adj : Fin n → Fin n → Bool} {i j k : Fin n}
    (w : Walk adj i j) (v : Walk adj j k) : Walk adj i k :=
  match w with
  | .nil _ => v
  | .cons h u => .cons h (wappend u v)

lemma wh_append {n} {adj : Fin n → Fin n → Bool} (s : Fin n → Fin n → Bool)
    {i j k} (w : Walk adj i j) (v : Walk adj j k) :
    walkHolonomy s (wappend w v) =
      signMul (walkHolonomy s w) (walkHolonomy s v) := by
  induction w with
  | nil => exact (true_sm _).symm
  | cons h u ih =>
    simp only [wappend, walkHolonomy, ih, sm_assoc]

def wreverse {n} (a : FlatAtlas n) {i j} (w : Walk a.adj i j) : Walk a.adj j i :=
  match w with
  | .nil _ => .nil _
  | .cons (i := i) (j := j) h u =>
    wappend (wreverse a u) (.cons (a.adj_symm i j h) (.nil i))

lemma wh_reverse {n} (a : FlatAtlas n) {i j} (w : Walk a.adj i j) :
    walkHolonomy a.sign (wreverse a w) = walkHolonomy a.sign w := by
  induction w with
  | nil => rfl
  | cons h u ih =>
    simp only [wreverse, wh_append, walkHolonomy, ih, sm_true, a.sign_symm _ _ h]
    exact sm_comm _ _

lemma wh_gauge {n} (a : FlatAtlas n) (s : Fin n → Bool)
    (hs : ∀ i j, a.adj i j = true → a.sign i j = signMul (s i) (s j))
    {i j} (w : Walk a.adj i j) :
    walkHolonomy a.sign w = signMul (s i) (s j) := by
  induction w with
  | nil => exact (sm_self _).symm
  | cons h u ih =>
    rw [walkHolonomy, hs _ _ h, ih, sm_assoc, sm_cancel]

lemma cob_iff_loops {n} (a : FlatAtlas n) : IsCoboundary a ↔ AllLoopsTrivial a := by
  constructor
  · rintro ⟨s, hs⟩ i w
    rw [wh_gauge a s hs w, sm_self]
  · intro hl
    refine ⟨fun i => walkHolonomy a.sign (a.connected i), ?_⟩
    intro i j h
    let v : Walk a.adj i a.base := .cons h (wreverse a (a.connected j))
    have he := hl a.base (wappend (a.connected i) v)
    simp only [wh_append, v, walkHolonomy, wh_reverse] at he
    have he' := (sm_eq_true _ _).mp he
    change a.sign i j = signMul (walkHolonomy a.sign (a.connected i))
      (walkHolonomy a.sign (a.connected j))
    rw [he', sm_assoc, sm_self, sm_true]

lemma gs_walk {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (v : Fin n → K)
    (hv : IsGlobalSection a v) {i j} (w : Walk a.adj i j) :
    v j = signVal (walkHolonomy a.sign w) * v i := by
  induction w with
  | nil => simp [walkHolonomy, signVal]
  | cons h u ih =>
    rw [walkHolonomy, sv_mul, ih, hv _ _ h]
    ring

lemma eq_zero_of_neg {K : Type*} [CommRing K] (t x : K) (ht : (2 : K) * t = 1)
    (h : x = -x) : x = 0 := by
  have h' : (2 : K) * x = 0 := by linear_combination h
  calc
    x = ((2 : K) * t) * x := by rw [ht, one_mul]
    _ = t * (2 * x) := by ring
    _ = 0 := by rw [h', mul_zero]

lemma gs_zero {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (t : K)
    (ht : (2 : K) * t = 1) (hc : ¬ IsCoboundary a) (v : Fin n → K)
    (hv : IsGlobalSection a v) : ∀ i, v i = 0 := by
  classical
  have hn : ¬ AllLoopsTrivial a := fun h => hc ((cob_iff_loops a).mpr h)
  obtain ⟨i, w, hw⟩ : ∃ i, ∃ w : Walk a.adj i i, walkHolonomy a.sign w ≠ true := by
    simpa only [AllLoopsTrivial, not_forall] using hn
  have hfalse : walkHolonomy a.sign w = false := Bool.eq_false_of_not_eq_true hw
  have hi := gs_walk a v hv w
  rw [hfalse, signVal, neg_one_mul] at hi
  have hz := eq_zero_of_neg t (v i) ht hi
  have hb := gs_walk a v hv (wreverse a (a.connected i))
  rw [hz, mul_zero] at hb
  intro j
  rw [gs_walk a v hv (a.connected j), hb, mul_zero]

lemma gauge_section {n} (a : FlatAtlas n) (s : Fin n → Bool)
    (hs : ∀ i j, a.adj i j = true → a.sign i j = signMul (s i) (s j))
    {K : Type*} [CommRing K] (c : K) :
    IsGlobalSection a (fun i => signVal (s i) * c) := by
  intro i j h
  change signVal (s j) * c = signVal (a.sign i j) * (signVal (s i) * c)
  rw [hs _ _ h, sv_mul]
  symm
  calc
    _ = (signVal (s i) * signVal (s i)) * (signVal (s j) * c) := by ring
    _ = _ := by rw [sv_sq, one_mul]
  
lemma part_one : Part1 := by
  intro n a K _ t ht h1
  refine ⟨cob_iff_loops a, ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i => signVal (s i) * (1 : K), gauge_section a s hs 1, a.base, ?_⟩
    simpa only [mul_one] using sv_ne h1 (s a.base)
  · rintro ⟨v, hv, i, hi⟩
    by_contra hc
    exact hi (gs_zero a t ht hc v hv i)

lemma part_two : Part2 := by
  intro n a K _ t ht
  constructor
  · rintro ⟨s, hs⟩
    constructor
    · intro c
      refine ⟨fun i => signVal (s i) * (signVal (s a.base) * c),
        gauge_section a s hs _, ?_⟩
      change signVal (s a.base) * (signVal (s a.base) * c) = c
      rw [← mul_assoc, sv_sq, one_mul]
    · intro v₁ v₂ hv₁ hv₂ hb
      funext i
      rw [gs_walk a v₁ hv₁ (a.connected i), gs_walk a v₂ hv₂ (a.connected i), hb]
  · exact fun hc v hv => gs_zero a t ht hc v hv

lemma reach_trans {n} (a : FlatAtlas n) {p q r : Fin n × Bool}
    (hp : DoubleReach a p q) (hq : DoubleReach a q r) : DoubleReach a p r := by
  induction hp with
  | refl => exact hq
  | step h _ ih => exact .step h (ih hq)

lemma reach_walk {n} (a : FlatAtlas n) {i j} (w : Walk a.adj i j) (b : Bool) :
    DoubleReach a (i, b) (j, signMul (walkHolonomy a.sign w) b) := by
  induction w generalizing b with
  | nil => rw [walkHolonomy, true_sm]; exact .refl _
  | @cons i j k h u ih =>
    rw [walkHolonomy, sm_comm (a.sign i j), sm_assoc]
    exact .step (q := (j, signMul (a.sign i j) b)) ⟨h, rfl⟩ (ih _)

lemma reach_gauge {n} (a : FlatAtlas n) (s : Fin n → Bool)
    (hs : ∀ i j, a.adj i j = true → a.sign i j = signMul (s i) (s j))
    {p q : Fin n × Bool} (h : DoubleReach a p q) :
    signMul (s p.1) p.2 = signMul (s q.1) q.2 := by
  induction h with
  | refl => rfl
  | @step p q r he _ ih =>
    rw [← ih, he.2, hs _ _ he.1, sm_comm (s p.1) (s q.1), sm_assoc, sm_cancel]

lemma double_iff {n} (a : FlatAtlas n) : ¬ DoubleCoverConnected a ↔ IsCoboundary a := by
  classical
  constructor
  · intro hn
    by_contra hc
    apply hn
    have hl : ¬ AllLoopsTrivial a := fun h => hc ((cob_iff_loops a).mpr h)
    obtain ⟨i, w, hw⟩ : ∃ i, ∃ w : Walk a.adj i i, walkHolonomy a.sign w ≠ true := by
      simpa only [AllLoopsTrivial, not_forall] using hl
    have hf : walkHolonomy a.sign w = false := Bool.eq_false_of_not_eq_true hw
    have hi (b c : Bool) : DoubleReach a (i, b) (i, c) := by
      have hr := reach_walk a w b
      rw [hf] at hr
      cases b <;> cases c
      · exact .refl _
      · exact hr
      · exact hr
      · exact .refl _
    rintro ⟨p, b⟩ ⟨q, c⟩
    let w₁ := wappend (wreverse a (a.connected p)) (a.connected i)
    let w₂ := wappend (wreverse a (a.connected i)) (a.connected q)
    have h₁ := reach_walk a w₁ b
    have h₂ := reach_walk a w₂ (signMul (walkHolonomy a.sign w₂) c)
    rw [sm_cancel] at h₂
    exact reach_trans a h₁ (reach_trans a (hi _ _) h₂)
  · rintro ⟨s, hs⟩ hc
    have h := reach_gauge a s hs (hc (a.base, true) (a.base, false))
    change signMul (s a.base) true = signMul (s a.base) false at h
    cases hsb : s a.base <;> simp [hsb, signMul] at h

lemma part_four : Part4 := by
  intro n a K _ t ht
  refine ⟨double_iff a, ?_, ?_⟩
  · intro F hF
    have hf (i : Fin n) (b : Bool) : F (i, b) = signVal b * F (i, true) := by
      cases b
      · simpa [signVal] using hF.2 i true
      · simp [signVal]
    refine ⟨?_, hf⟩
    intro i j h
    have h' := hF.1 (i, true) (j, a.sign i j) ⟨h, (sm_true _).symm⟩
    rw [hf] at h'
    change F (j, true) = signVal (a.sign i j) * F (i, true)
    rw [← h', ← mul_assoc, sv_sq, one_mul]
  · intro v hv
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      obtain ⟨hij, hc⟩ := h
      change c = signMul (a.sign i j) b at hc
      subst c
      change signVal (signMul (a.sign i j) b) * v j = signVal b * v i
      rw [sv_mul, hv i j hij]
      calc
        _ = (signVal (a.sign i j) * signVal (a.sign i j)) * (signVal b * v i) := by ring
        _ = _ := by rw [sv_sq, one_mul]
    · intro i b
      cases b <;> simp [signVal]

def boundary {n} (a : FlatAtlas n) (K : Type*) [CommRing K] : Submodule K (Fin n → K) where
  carrier := {f | InTwistedB0 a K f}
  zero_mem' := InTwistedB0.zero
  add_mem' := InTwistedB0.add
  smul_mem' := InTwistedB0.smul

lemma boundary_mem {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (f : Fin n → K) :
    f ∈ boundary a K ↔ InTwistedB0 a K f := Iff.rfl

lemma quot_edge {n} (a : FlatAtlas n) (K : Type*) [CommRing K] {i j}
    (h : a.adj i j = true) :
    (boundary a K).mkQ (basisVec j) =
      (signVal (a.sign i j) : K) • (boundary a K).mkQ (basisVec i) := by
  have hm : basisVec j - (signVal (a.sign i j) : K) • basisVec i ∈ boundary a K :=
    InTwistedB0.edge i j h
  have hz := (Submodule.Quotient.mk_eq_zero (p := boundary a K)).mpr hm
  change (boundary a K).mkQ _ = 0 at hz
  rw [map_sub, map_smul] at hz
  exact sub_eq_zero.mp hz

lemma quot_walk {n} (a : FlatAtlas n) (K : Type*) [CommRing K] {i j}
    (w : Walk a.adj i j) :
    (boundary a K).mkQ (basisVec j) =
      (signVal (walkHolonomy a.sign w) : K) • (boundary a K).mkQ (basisVec i) := by
  induction w with
  | nil => simp [walkHolonomy, signVal]
  | cons h u ih =>
    rw [ih, quot_edge a K h, walkHolonomy, sv_mul, smul_smul, mul_comm]

lemma sumFin_eq {n} {K : Type*} [AddCommMonoid K] (f : Fin n → K) :
    sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_castSucc, ih]

lemma basis_expansion {n} {K : Type*} [CommRing K] (f : Fin n → K) :
    (∑ i : Fin n, f i • basisVec i) = f := by
  classical
  ext j
  simp [Finset.sum_apply, basisVec, mul_ite, Pi.smul_apply, smul_eq_mul]

lemma aug_eq {n} {K : Type*} [CommRing K] (s : Fin n → Bool) (f : Fin n → K) :
    twistedAug s f = ∑ i, signVal (s i) * f i := sumFin_eq _

def augMap {n} (K : Type*) [CommRing K] (s : Fin n → Bool) : (Fin n → K) →ₗ[K] K where
  toFun := twistedAug s
  map_add' f g := by simp [aug_eq, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    change twistedAug s (c • f) = c * twistedAug s f
    simp only [aug_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma aug_basis {n} {K : Type*} [CommRing K] (s : Fin n → Bool) (i : Fin n) :
    augMap K s (basisVec i) = signVal (s i) := by
  classical
  change twistedAug s (basisVec i) = _
  simp [aug_eq, basisVec, mul_ite]

lemma aug_kills {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (s : Fin n → Bool)
    (hs : ∀ i j, a.adj i j = true → a.sign i j = signMul (s i) (s j))
    {f : Fin n → K} (hf : InTwistedB0 a K f) : augMap K s f = 0 := by
  induction hf with
  | zero => exact map_zero _
  | edge i j h =>
    change augMap K s (basisVec j - (signVal (a.sign i j) : K) • basisVec i) = 0
    rw [map_sub, map_smul, aug_basis, aug_basis, hs _ _ h, sv_mul, smul_eq_mul]
    calc
      _ = (signVal (s j) : K) - (signVal (s i) * signVal (s i)) * signVal (s j) := by ring
      _ = 0 := by rw [sv_sq, one_mul, sub_self]
  | add _ _ ih₁ ih₂ =>
    change augMap K s (_ + _) = 0
    rw [map_add, ih₁, ih₂, add_zero]
  | smul c _ ih =>
    change augMap K s (c • _) = 0
    rw [map_smul, ih, smul_zero]

lemma quotient_aug {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (s : Fin n → Bool)
    (hs : ∀ i j, a.adj i j = true → a.sign i j = signMul (s i) (s j))
    (f : Fin n → K) :
    (boundary a K).mkQ f =
      twistedAug s f • ((signVal (s a.base) : K) • (boundary a K).mkQ (basisVec a.base)) := by
  have hb (i : Fin n) : (boundary a K).mkQ (basisVec i) =
      (signVal (s i) : K) • ((signVal (s a.base) : K) • (boundary a K).mkQ (basisVec a.base)) := by
    rw [quot_walk a K (a.connected i), wh_gauge a s hs, sv_mul, smul_smul, mul_comm]
  calc
    _ = (boundary a K).mkQ (∑ i : Fin n, f i • basisVec i) := by rw [basis_expansion]
    _ = ∑ i : Fin n, (signVal (s i) * f i) •
        ((signVal (s a.base) : K) • (boundary a K).mkQ (basisVec a.base)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hb, smul_smul, mul_comm]
    _ = _ := by rw [aug_eq, Finset.sum_smul]

lemma module_eq_zero {K : Type*} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    (t : K) (ht : (2 : K) * t = 1) (x : M) (h : x = -x) : x = 0 := by
  have hx : (2 : K) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  calc
    x = ((2 : K) * t) • x := by rw [ht, one_smul]
    _ = t • ((2 : K) • x) := by rw [smul_smul, mul_comm]
    _ = 0 := by rw [hx, smul_zero]

lemma boundary_all {n} (a : FlatAtlas n) {K : Type*} [CommRing K] (t : K)
    (ht : (2 : K) * t = 1) (hc : ¬ IsCoboundary a) (f : Fin n → K) :
    InTwistedB0 a K f := by
  classical
  have hl : ¬ AllLoopsTrivial a := fun h => hc ((cob_iff_loops a).mpr h)
  obtain ⟨i, w, hw⟩ : ∃ i, ∃ w : Walk a.adj i i, walkHolonomy a.sign w ≠ true := by
    simpa only [AllLoopsTrivial, not_forall] using hl
  have hfalse : walkHolonomy a.sign w = false := Bool.eq_false_of_not_eq_true hw
  have hi := quot_walk a K w
  rw [hfalse, signVal, neg_one_smul] at hi
  have hz := module_eq_zero t ht _ hi
  have hb := quot_walk a K (wreverse a (a.connected i))
  rw [hz, smul_zero] at hb
  have hall (j : Fin n) : (boundary a K).mkQ (basisVec j) = 0 := by
    rw [quot_walk a K (a.connected j), hb, smul_zero]
  apply (boundary_mem a f).mp
  apply (Submodule.Quotient.mk_eq_zero (p := boundary a K)).mp
  change (boundary a K).mkQ f = 0
  calc
    _ = (boundary a K).mkQ (∑ i : Fin n, f i • basisVec i) := by rw [basis_expansion]
    _ = 0 := by simp [map_sum, hall]

lemma part_three : Part3 := by
  intro n a K _ t ht
  constructor
  · intro s hs
    constructor
    · intro f
      constructor
      · exact aug_kills a s hs
      · intro hf
        apply (boundary_mem a f).mp
        apply (Submodule.Quotient.mk_eq_zero (p := boundary a K)).mp
        change (boundary a K).mkQ f = 0
        rw [quotient_aug a s hs, hf, zero_smul]
    · intro c
      refine ⟨(c * signVal (s a.base)) • basisVec a.base, ?_⟩
      change augMap K s _ = c
      rw [map_smul, aug_basis, smul_eq_mul, mul_assoc, sv_sq, mul_one]
  · exact fun hc f => boundary_all a t ht hc f

end OMA.Aux_mo_284259

theorem OMA.solution : type_of% @OMA.S_mo_284259.main := by
  exact ⟨OMA.Aux_mo_284259.part_one, OMA.Aux_mo_284259.part_two,
    OMA.Aux_mo_284259.part_three, OMA.Aux_mo_284259.part_four⟩
