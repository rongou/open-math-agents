import OMAStatements.S_mo_476399
import Mathlib.Tactic

/-
Crux. Exactness is preserved at every middle degree under degree reversal.

∀ {K : Type} [CommRing K] (m : ℕ)
    (C : ℕ → Type) [∀ p, AddCommGroup (C p)] [∀ p, Module K (C p)]
    (δ : ∀ p, C p →ₗ[K] C (p + 1))
    (Kcx : ℕ → Type) [∀ q, AddCommGroup (Kcx q)] [∀ q, Module K (Kcx q)]
    (del : ∀ q, Kcx (q + 1) →ₗ[K] Kcx q)
    (e : ∀ p, p ≤ m + 1 → C p ≃ₗ[K] Kcx (m + 1 - p)),
    (∀ p (hp : p < m + 1),
      (e (p + 1) hp).toLinearMap.comp (δ p) =
        ((del (m + 1 - (p + 1))).comp
          (idxCastEquiv K Kcx (by omega : m + 1 - p = m + 1 - (p + 1) + 1)).toLinearMap).comp
          (e p (by omega)).toLinearMap) →
    ∀ p, p + 1 < m + 1 →
      ExactAt (del (m + 1 - (p + 2) + 1)) (del (m + 1 - (p + 2))) ↔
        ExactAt (δ p) (δ (p + 1))
-/

open OMA.S_mo_476399

private theorem mapRangeOfComm {K U V U' V' : Type} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    {f : U →ₗ[K] V} {f' : U' →ₗ[K] V'} (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V')
    (h : ∀ x, b (f x) = f' (a x)) :
    (LinearMap.range f).map b.toLinearMap = LinearMap.range f' := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨a x, (h x).symm⟩
  · rintro ⟨x', rfl⟩
    obtain ⟨x, rfl⟩ := a.surjective x'
    exact ⟨f x, ⟨x, rfl⟩, h x⟩

private theorem mapKerOfComm {K U V U' V' : Type} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']
    {f : U →ₗ[K] V} {f' : U' →ₗ[K] V'} (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V')
    (h : ∀ x, b (f x) = f' (a x)) :
    (LinearMap.ker f).map a.toLinearMap = LinearMap.ker f' := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change f x = 0 at hx
    change f' (a x) = 0
    rw [← h x, hx, map_zero]
  · intro hy
    obtain ⟨x, rfl⟩ := a.surjective y
    refine ⟨x, ?_, rfl⟩
    change f x = 0
    apply b.injective
    rw [h x, map_zero]
    exact hy

private theorem exactAtOfComm {K U V W U' V' W' : Type} [CommRing K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U'] [Module K U']
    [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} {f' : U' →ₗ[K] V'} {g' : V' →ₗ[K] W'}
    (a : U ≃ₗ[K] U') (b : V ≃ₗ[K] V') (c : W ≃ₗ[K] W')
    (hf : ∀ x, b (f x) = f' (a x)) (hg : ∀ y, c (g y) = g' (b y)) :
    ExactAt f' g' ↔ ExactAt f g := by
  unfold ExactAt
  rw [← mapRangeOfComm a b hf, ← mapKerOfComm b c hg]
  exact ⟨fun h => Submodule.map_injective_of_injective b.injective h, congrArg _⟩

private def diagZero : Fin 2 → Fin 2 → ℚ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def diagOne : Fin 2 → Fin 2 → ℚ :=
  fun i j => if i = 1 ∧ j = 1 then 1 else 0

private def offDiag (a b : ℚ) : Fin 2 → Fin 2 → ℚ :=
  fun i j => if i = 0 ∧ j = 1 then a else if i = 1 ∧ j = 0 then b else 0

private def relationSpan (a b : ℚ) : Submodule ℚ (Fin 2 → Fin 2 → ℚ) :=
  Submodule.span ℚ {diagZero, diagOne, offDiag a b}

private theorem doubleDualRelationSpan (a b : ℚ) (ha : a ≠ 0) :
    quadDual (quadDual (relationSpan a b)) = relationSpan a b := by
  apply le_antisymm
  · intro v hv
    let w := offDiag b (-a)
    have hw : w ∈ quadDual (relationSpan a b) := by
      intro r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · intro x hx
        have hx' : x = diagZero ∨ x = diagOne ∨ x = offDiag a b := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
        rcases hx' with rfl | rfl | rfl <;>
          norm_num [quadPair, w, offDiag, diagZero, diagOne]
        ring
      · simp [quadPair]
      · intro x y _ _ hx hy
        simp only [quadPair, Pi.add_apply] at hx hy ⊢
        linear_combination hx + hy
      · intro c x _ hx
        simp only [quadPair, Pi.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination c * hx
    have h : quadPair w v = 0 := hv w hw
    norm_num [quadPair, w, offDiag] at h
    have hscale : (v 0 1 / a) * a = v 0 1 := div_mul_cancel₀ _ ha
    have hv10 : v 1 0 = (v 0 1 / a) * b := by
      apply mul_right_cancel₀ ha
      calc
        v 1 0 * a = v 0 1 * b := by linear_combination -h
        _ = ((v 0 1 / a) * b) * a := by rw [mul_right_comm, hscale]
    have hsum : v = v 0 0 • diagZero + v 1 1 • diagOne + (v 0 1 / a) • offDiag a b := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [diagZero, diagOne, offDiag, hscale, hv10]
    have hzero : diagZero ∈ relationSpan a b := Submodule.subset_span (by simp)
    have hone : diagOne ∈ relationSpan a b := Submodule.subset_span (by simp)
    have hoff : offDiag a b ∈ relationSpan a b := Submodule.subset_span (by simp)
    rw [hsum]
    exact (relationSpan a b).add_mem
      ((relationSpan a b).add_mem ((relationSpan a b).smul_mem _ hzero)
        ((relationSpan a b).smul_mem _ hone))
      ((relationSpan a b).smul_mem _ hoff)
  · intro v hv w hw
    have h : quadPair v w = 0 := hw v hv
    change quadPair w v = 0
    unfold quadPair at h ⊢
    linear_combination h

private theorem basisOneEq :
    (fun (i : Fin 4) => match i with | 1 => (1 : ℚ) | _ => 0) =
      (fun i => if i = 1 then 1 else 0) := by
  funext i
  fin_cases i <;> rfl

private theorem basisTwoEq :
    (fun (i : Fin 4) => match i with | 2 => (1 : ℚ) | _ => 0) =
      (fun i => if i = 2 then 1 else 0) := by
  funext i
  fin_cases i <;> rfl

private theorem degreeOneEq (u : Fin 2 → ℚ) :
    (fun (i : Fin 4) => match i with | 1 => u 0 | 2 => u 1 | _ => 0) =
      (fun i => if i = 1 then u 0 else if i = 2 then u 1 else 0) := by
  funext i
  fin_cases i <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_476399.main := by
  constructor
  · intro K _ m A _ _ pair C _ _ δ Kcx _ _ del e hpair hcomm
    refine ⟨fun p hp => ⟨LinearEquiv.ofBijective (pair p hp) (hpair p hp)⟩, ?_⟩
    let E (p q : ℕ) (hp : p ≤ m + 1) (h : m + 1 - p = q) : C p ≃ₗ[K] Kcx q :=
      (e p hp).trans (idxCastEquiv K Kcx h)
    have commute (p q : ℕ) (hp : p < m + 1) (hq : m + 1 - (p + 1) = q) (x : C p) :
        E (p + 1) q hp hq (δ p x) =
          del q (E p (q + 1) (by omega) (by omega) x) := by
      subst q
      exact LinearMap.congr_fun (hcomm p hp) x
    have first :
        Function.Injective (del m) ↔ Function.Injective (δ 0) := by
      let a := E 0 (m + 1) (by omega) (by omega)
      let b := E 1 m (by omega) (by omega)
      rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
        ← mapKerOfComm a b (commute 0 m (by omega) (by omega)), ← Submodule.map_bot a.toLinearMap]
      exact ⟨fun h => Submodule.map_injective_of_injective a.injective h, congrArg _⟩
    have middle (p : ℕ) (hp : p + 1 < m + 1) :
        ExactAt (del (m + 1 - (p + 2) + 1)) (del (m + 1 - (p + 2))) ↔
          ExactAt (δ p) (δ (p + 1)) := by
      let q := m + 1 - (p + 2)
      exact exactAtOfComm
        (E p (q + 2) (by omega) (by dsimp [q]; omega))
        (E (p + 1) (q + 1) (by omega) (by dsimp [q]; omega))
        (E (p + 2) q (by omega) rfl)
        (commute p (q + 1) (by omega) (by dsimp [q]; omega))
        (commute (p + 1) q hp rfl)
    let last :
        (C (m + 1) ⧸ LinearMap.range (δ m)) ≃ₗ[K] (Kcx 0 ⧸ LinearMap.range (del 0)) :=
      Submodule.Quotient.equiv _ _ (E (m + 1) 0 (by omega) (by omega))
        (mapRangeOfComm (E m 1 (by omega) (by omega)) _ (commute m 0 (by omega) (by omega)))
    constructor
    · rintro ⟨hi, hm, ⟨hk⟩⟩
      exact ⟨first.mp hi, fun p hp => (middle p hp).mp (hm _ (by omega)), ⟨last.trans hk⟩⟩
    · rintro ⟨hi, hm, ⟨hk⟩⟩
      refine ⟨first.mpr hi, ?_, ⟨last.symm.trans hk⟩⟩
      intro q hq
      let p := m + 1 - (q + 2)
      have hp : p + 1 < m + 1 := by dsimp [p]; omega
      have hindex : m + 1 - (p + 2) = q := by dsimp [p]; omega
      rw [← hindex]
      exact (middle p hp).mpr (hm p hp)
  · constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b c
        funext i
        fin_cases i <;> simp [mulQExt] <;> ring
      · intro a
        constructor <;> funext i <;> fin_cases i <;> simp [mulQExt]
      · intro v
        erw [basisOneEq, basisTwoEq]
        constructor
        · rintro ⟨hleft, hright⟩
          have h0 := congrFun hleft (1 : Fin 4)
          have h1 := congrFun hright (3 : Fin 4)
          have h2 := congrFun hleft (3 : Fin 4)
          norm_num [mulQExt, Fin.ext_iff] at h0 h1 h2
          exact ⟨h0, by linarith, h2⟩
        · rintro ⟨h0, h1, h2⟩
          constructor <;> funext i <;> fin_cases i <;> norm_num [mulQExt, Fin.ext_iff, h0, h1, h2]
      · intro u hu
        let v₀ : Fin 2 → ℚ := fun | 0 => 0 | 1 => 1
        let v₁ : Fin 2 → ℚ := fun | 0 => 1 | 1 => 0
        have h0 := hu v₀
        have h1 := hu v₁
        erw [degreeOneEq u, degreeOneEq v₀] at h0
        erw [degreeOneEq u, degreeOneEq v₁] at h1
        norm_num [mulQExt, Fin.ext_iff, v₀, v₁] at h0 h1
        have hu1 : u 1 = 0 := by linarith
        funext i
        fin_cases i <;> simp [h0, hu1]
      · exact doubleDualRelationSpan 2 1 (by norm_num)
      · intro f hf
        have h := congrFun hf fun _ => 1
        have h0 := congrFun h (0 : Fin 3)
        have h1 := congrFun h (2 : Fin 3)
        norm_num [mulQExtDual11] at h0 h1
        funext i
        fin_cases i <;> simp [h0, h1]
      · intro g₁ g₂ hg
        have h0 := congrFun hg (0 : Fin 3)
        have h1 := congrFun hg (1 : Fin 3)
        have h2 := congrFun hg (2 : Fin 3)
        norm_num [mulQExtDual11] at h0 h1 h2
        have hg₁ : g₁ 1 = 0 := by linarith
        have hg₂ : g₂ 1 = g₁ 0 := by linarith
        refine ⟨g₁ 0, ?_, ?_⟩
        · funext i
          fin_cases i <;> norm_num [hg₁]
        · funext i
          fin_cases i <;> norm_num [h0, hg₂]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b c
        funext i
        fin_cases i <;> simp [mulNonGor] <;> ring
      · intro a
        constructor <;> funext i <;> fin_cases i <;> simp [mulNonGor]
      · have h : offDiag 1 0 = (fun i j => if i = 0 ∧ j = 1 then 1 else 0) := by
          funext i j
          simp [offDiag]
        have hrel : relNonGor = relationSpan 1 0 := by
          unfold relNonGor relationSpan
          rw [h]
          rfl
        rw [hrel]
        exact doubleDualRelationSpan 1 0 (by norm_num)
      · intro v
        erw [basisOneEq, basisTwoEq]
        constructor
        · rintro ⟨hleft, hright⟩
          have h0 := congrFun hleft (1 : Fin 4)
          have h1 := congrFun hright (3 : Fin 4)
          norm_num [mulNonGor, Fin.ext_iff] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨h0, h1⟩
          constructor <;> funext i <;> fin_cases i <;> norm_num [mulNonGor, Fin.ext_iff, h0, h1]
      · refine ⟨(fun | 0 => 0 | 1 => 1), ?_, ?_⟩
        · intro h
          have h1 := congrFun h (1 : Fin 2)
          norm_num at h1
        · intro x
          erw [degreeOneEq x, degreeOneEq (fun | 0 => 0 | 1 => 1)]
          norm_num [mulNonGor, Fin.ext_iff]
      · refine ⟨(fun | 0 => 0 | 1 => 1), 0, ?_, ?_⟩
        · intro i
          fin_cases i <;> norm_num [mulNonGorDual11]
        · rintro ⟨f, hf, _⟩
          have h1 := congrFun hf (1 : Fin 2)
          norm_num at h1
