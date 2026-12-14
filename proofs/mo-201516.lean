import OMAStatements.S_mo_201516

-- Credit: @agi2029
namespace OMA.S_mo_201516

open LinearMap Module
open scoped Classical

/- Finite sums and their pushforwards along a map. -/
private noncomputable def total {X : Type} [Finite X] (f : X → ℂ) : ℂ :=
  letI := Fintype.ofFinite X
  ∑ x, f x

private noncomputable def push {X Y : Type} [Finite X] (g : X → Y) (f : X → ℂ) (y : Y) : ℂ := by
  classical
  exact total fun x => if g x = y then f x else 0

private theorem total_equiv {X Y : Type} [Finite X] [Finite Y] (e : X ≃ Y) (f : Y → ℂ) :
    total (fun x => f (e x)) = total f := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact e.sum_comp f

private theorem total_swap {X Y : Type} [Finite X] [Finite Y] (f : X → Y → ℂ) :
    total (fun x => total (f x)) = total (fun y => total (fun x => f x y)) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact Finset.sum_comm

private theorem total_const {X : Type} [Finite X] (c : ℂ) :
    total (fun _ : X => c) = (Nat.card X : ℂ) * c := by
  let := Fintype.ofFinite X
  change (∑ _ : X, c) = _
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

private theorem total_eq_sum {X : Type} [Fintype X] (f : X → ℂ) : total f = ∑ x, f x := by
  unfold total
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

private theorem total_subtype {X : Type} [Finite X] (p : X → Prop) [DecidablePred p]
    (f : X → ℂ) :
    total (fun x => if p x then f x else 0) = total (fun x : Subtype p => f x.val) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Subtype p)
  rw [total_eq_sum, total_eq_sum, ← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun x => by simp) _

private theorem total_single {X : Type} [Finite X] [DecidableEq X] (f : X → ℂ) (x₀ : X) :
    total (fun x => if x = x₀ then f x else 0) = f x₀ := by
  let := Fintype.ofFinite X
  rw [total_eq_sum]
  simp

private theorem total_const_mul {X : Type} [Finite X] (f : X → ℂ) (c : ℂ) :
    total (fun x => c * f x) = c * total f := by
  let := Fintype.ofFinite X
  exact (Finset.mul_sum _ _ _).symm

private theorem total_zero {X : Type} [Finite X] : total (0 : X → ℂ) = 0 := by
  rw [show (0 : X → ℂ) = fun _ => 0 from rfl, total_const, mul_zero]

private theorem push_zero {X Y : Type} [Finite X] (g : X → Y) :
    push g (0 : X → ℂ) = 0 := by
  classical
  ext y
  exact (by simp [push, total_const] : push g (0 : X → ℂ) y = 0)

private theorem push_comp {X Y Z : Type} [Finite X] [Finite Y]
    (g : X → Y) (h : Y → Z) (f : X → ℂ) :
    push h (push g f) = push (fun x => h (g x)) f := by
  classical
  funext z
  unfold push
  have he (y : Y) :
      (if h y = z then total (fun x => if g x = y then f x else 0) else 0) =
        total (fun x => if g x = y then (if h y = z then f x else 0) else 0) := by
    by_cases hz : h y = z
    · simp [hz]
    · simp [hz, total_zero, ← Pi.zero_def]
  simp_rw [he]
  rw [total_swap]
  congr 1
  funext x
  have hh (y : Y) :
      (if g x = y then (if h y = z then f x else 0) else 0) =
        if y = g x then (if h y = z then f x else 0) else 0 := by
    by_cases h : y = g x
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hh]
  rw [total_single]

private theorem push_eq_single {X Y : Type} [Finite X] (g : X → Y) (f : X → ℂ)
    {x : X} {y : Y} (h : g x = y) (hu : ∀ a, g a = y → f a ≠ 0 → a = x) :
    push g f y = f x := by
  classical
  unfold push
  have he (a : X) : (if g a = y then f a else 0) = if a = x then f a else 0 := by
    by_cases hx : a = x
    · subst a
      simp [h]
    · by_cases hg : g a = y
      · simp [hx, hg, not_not.mp (fun hf => hx (hu a hg hf))]
      · simp [hx, hg]
  simp_rw [he]
  rw [total_single]

private theorem push_equiv {X Y Z : Type} [Finite X] [Finite Y]
    (e : X ≃ Y) (g : Y → Z) (f : Y → ℂ) (z : Z) :
    push (fun x => g (e x)) (fun x => f (e x)) z = push g f z := by
  classical
  exact total_equiv e (fun y => if g y = z then f y else 0)

private theorem push_inj {X Y : Type} [Finite X] (g : X → Y) (hg : Function.Injective g)
    (f : X → ℂ) (x : X) : push g f (g x) = f x :=
  push_eq_single g f rfl (fun _ ha _ => hg ha)

private theorem push_sum_mul {X Y : Type} [Finite X] [Finite Y]
    (g : X → Y) (f : X → ℂ) (c : Y → ℂ) :
    total (fun y => c y * push g f y) = total (fun x => c (g x) * f x) := by
  classical
  unfold push
  rw [show (fun y => c y * total fun x => if g x = y then f x else 0) =
      fun y => total fun x => if y = g x then c y * f x else 0 by
    funext y
    rw [← total_const_mul]
    congr 1
    funext x
    by_cases h : y = g x
    · simp [h]
    · simp [h, Ne.symm h]]
  rw [total_swap]
  simp_rw [total_single]


section LinearSpaces

variable {F U V H : Type} [Field F] [Finite F]
  [AddCommGroup U] [Module F U] [Finite U]
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup H] [Module F H] [Finite H]

private instance finiteLin {K X Y : Type} [Field K]
    [AddCommGroup X] [Module K X] [Finite X] [AddCommGroup Y] [Module K Y] [Finite Y] :
    Finite (X →ₗ[K] Y) :=
  Finite.of_injective _ DFunLike.coe_injective

omit [Finite F] [Finite V] in
private theorem trace_pairing_nonzero (A : U →ₗ[F] V) (hA : A ≠ 0) :
    ∃ B : V →ₗ[F] U, trace F U (B.comp A) = 1 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hA
  have hx' : A x ≠ 0 := hx
  obtain ⟨l, hl⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule F V)) (v := A x) (by simpa using hx')
  let B := (l (A x))⁻¹ • l.smulRight x
  have he : B.comp A = (l (A x))⁻¹ • (l.comp A).smulRight x := by ext y; rfl
  refine ⟨B, ?_⟩
  rw [he, map_smul, trace_smulRight]
  exact inv_mul_cancel₀ hl.1

private noncomputable def traceChar (A : U →ₗ[F] V) (ψ : AddChar F ℂ) :
    AddChar (V →ₗ[F] U) ℂ :=
  ψ.compAddMonoidHom
    { toFun := fun B => trace F U (B.comp A)
      map_zero' := by simp
      map_add' := fun B B' => by simp [add_comp] }

omit [Finite F] in
private theorem traceChar_sum (A : U →ₗ[F] V) (ψ : AddChar F ℂ) (hψ : ψ 1 ≠ 1) :
    total (fun B => traceChar A ψ B) =
      if A = 0 then (Nat.card (V →ₗ[F] U) : ℂ) else 0 := by
  classical
  by_cases hA : A = 0
  · subst A
    simp [traceChar, total_const]
  · have hχ : traceChar A ψ ≠ 0 := by
      obtain ⟨B, hB⟩ := trace_pairing_nonzero A hA
      intro he
      apply hψ
      have hh := DFunLike.congr_fun he B
      simpa [traceChar, hB] using hh
    let := Fintype.ofFinite (V →ₗ[F] U)
    rw [if_neg hA, total_eq_sum]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hχ

/- Additive character orthogonality for the trace pairing recovers each coefficient. -/
private theorem eq_zero_of_all_push (f : (U →ₗ[F] V) → ℂ)
    (hf : ∀ B : V →ₗ[F] U, push (fun A => B.comp A) f = 0) : f = 0 := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)
  funext A₀
  have hB (B : V →ₗ[F] U) :
      total (fun A : U →ₗ[F] V => ψ (trace F U (B.comp (A - A₀))) * f A) = 0 := by
    have hh := push_sum_mul (fun A => B.comp A) f
      (fun z => ψ (trace F U (z - B.comp A₀)))
    rw [hf B] at hh
    rw [show (fun y => ψ (trace F U (y - B.comp A₀)) * (0 : (U →ₗ[F] U) → ℂ) y) = 0
      by ext y; simp, total_zero] at hh
    simpa only [comp_sub] using hh.symm
  have hc : total (fun A : U →ₗ[F] V =>
      total (fun B : V →ₗ[F] U => ψ (trace F U (B.comp (A - A₀))) * f A)) = 0 := by
    rw [total_swap, show (fun B : V →ₗ[F] U => total (fun A => ψ (trace F U (B.comp (A - A₀))) * f A)) = 0
      from funext hB, total_zero]
  have hA (A : U →ₗ[F] V) :
      total (fun B : V →ₗ[F] U => ψ (trace F U (B.comp (A - A₀))) * f A) =
        if A = A₀ then (Nat.card (V →ₗ[F] U) : ℂ) * f A else 0 := by
    simp_rw [mul_comm _ (f A)]
    rw [total_const_mul]
    change f A * total (fun B => traceChar (A - A₀) ψ B) = _
    rw [traceChar_sum _ _ hψ, sub_eq_zero]
    split_ifs <;> simp
  simp_rw [hA] at hc
  rw [total_single] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end LinearSpaces

section Counting

variable {F U V H : Type} [Field F] [Finite F]
  [AddCommGroup U] [Module F U] [Finite U]
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup H] [Module F H] [Finite H]

omit [Finite F] [Finite H] in
private theorem finrank_ker_surj (p : U →ₗ[F] H) (hp : Function.Surjective p) :
    finrank F (ker p) = finrank F U - finrank F H := by
  have he := p.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hp, finrank_top] at he
  omega

/- For a fixed left inverse, translate the admissible maps by that inverse.
The differences factor through the cokernel of A into the kernel of p. -/
private noncomputable def extensionsEquiv (A : U →ₗ[F] V) (p : U →ₗ[F] H) (b : V →ₗ[F] H)
    (B₀ : V →ₗ[F] U) (h₀ : B₀.comp A = LinearMap.id) (hp₀ : p.comp B₀ = b) :
    {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ p.comp B = b} ≃ ((V ⧸ range A) →ₗ[F] ker p) := by
  let diff (B : {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ p.comp B = b}) : V →ₗ[F] ker p :=
    (B.val - B₀).codRestrict (ker p) (fun v => by
      change p ((B.val - B₀) v) = 0
      have hh : p.comp (B.val - B₀) = 0 := by rw [comp_sub, B.property.2, hp₀, sub_self]
      exact DFunLike.congr_fun hh v)
  have hdiff (B : {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ p.comp B = b}) :
      range A ≤ ker (diff B) := by
    rintro _ ⟨x, rfl⟩
    apply Subtype.ext
    have hh : (B.val - B₀).comp A = 0 := by rw [sub_comp, B.property.1, h₀, sub_self]
    exact DFunLike.congr_fun hh x
  let lift (D : (V ⧸ range A) →ₗ[F] ker p) : V →ₗ[F] U :=
    B₀ + (ker p).subtype.comp (D.comp (range A).mkQ)
  have hLift₁ (D : (V ⧸ range A) →ₗ[F] ker p) : (lift D).comp A = LinearMap.id := by
    ext x
    have hx : (range A).mkQ (A x) = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, rfl⟩
    simpa [lift, hx] using DFunLike.congr_fun h₀ x
  have hLift₂ (D : (V ⧸ range A) →ₗ[F] ker p) : p.comp (lift D) = b := by
    ext x
    have hx : p (((D ((range A).mkQ x)) : ker p) : U) = 0 := (D ((range A).mkQ x)).property
    simpa [lift, hx] using DFunLike.congr_fun hp₀ x
  exact
    { toFun := fun B => (range A).liftQ (diff B) (hdiff B)
      invFun := fun D => ⟨lift D, hLift₁ D, hLift₂ D⟩
      left_inv := fun B => by
        apply Subtype.ext
        ext x
        change B₀ x + (((range A).liftQ (diff B) (hdiff B)) (Submodule.Quotient.mk x)).val = B.val x
        rw [Submodule.liftQ_apply]
        change B₀ x + (B.val x - B₀ x) = B.val x
        abel
      right_inv := fun D => by
        apply LinearMap.ext
        intro q
        obtain ⟨x, rfl⟩ := (range A).mkQ_surjective q
        apply Subtype.ext
        let B : {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ p.comp B = b} :=
          ⟨lift D, hLift₁ D, hLift₂ D⟩
        change (((range A).liftQ (diff B) (hdiff B)) (Submodule.Quotient.mk x)).val =
          (D ((range A).mkQ x)).val
        rw [Submodule.liftQ_apply]
        change B₀ x + (D ((range A).mkQ x)).val - B₀ x = (D ((range A).mkQ x)).val
        abel }

omit [Finite F] [Finite H] in
private theorem extensions_card (A : U →ₗ[F] V) (hA : Function.Injective A)
    (i : H →ₗ[F] U) (b : V →ₗ[F] H) (h : (b.comp A).comp i = LinearMap.id) :
    Nat.card {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ (b.comp A).comp B = b} =
      Nat.card F ^ ((finrank F V - finrank F U) * (finrank F U - finrank F H)) := by
  let p := b.comp A
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr hA)
  let B₀ := B + i.comp (b - p.comp B)
  have h₀ : B₀.comp A = LinearMap.id := by
    dsimp only [B₀]
    rw [add_comp, hB, comp_assoc, sub_comp, comp_assoc A B p, hB, comp_id]
    change LinearMap.id + i.comp (p - p) = LinearMap.id
    rw [sub_self, comp_zero, add_zero]
  have hp₀ : p.comp B₀ = b := by
    dsimp only [B₀]
    rw [comp_add, ← comp_assoc, h, id_comp]
    abel
  have hp : Function.Surjective p := fun x => ⟨i x, DFunLike.congr_fun h x⟩
  let : Finite (V ⧸ range A) := Finite.of_surjective _ (range A).mkQ_surjective
  rw [Nat.card_congr (extensionsEquiv A p b B₀ h₀ hp₀),
    Module.natCard_eq_pow_finrank (K := F),
    Module.finrank_linearMap, finrank_ker_surj p hp]
  have hq := (range A).finrank_quotient_add_finrank
  rw [finrank_range_of_inj hA] at hq
  congr 2
  omega

end Counting

section RankInduction

variable {F U V H : Type} [Field F] [Finite F]
  [AddCommGroup U] [Module F U] [Finite U]
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup H] [Module F H] [Finite H]

private abbrev LeftTests (f : (U →ₗ[F] V) → ℂ) : Prop :=
  ∀ B : V →ₗ[F] U, push (fun A => B.comp A) f LinearMap.id = 0

private abbrev RightTests (f : (V →ₗ[F] U) → ℂ) : Prop :=
  ∀ i : U →ₗ[F] V, push (fun B => B.comp i) f LinearMap.id = 0

omit [Finite F] [Finite H] in
private theorem restrict_support (f : (U →ₗ[F] V) → ℂ)
    (hf : ∀ A : U →ₗ[F] V, ¬ Function.Injective A → f A = 0) (i : H →ₗ[F] U)
    (hi : Function.Injective i) (C : H →ₗ[F] V) (hC : ¬ Function.Injective C) :
    push (fun A => A.comp i) f C = 0 := by
  classical
  unfold push
  suffices (fun A : U →ₗ[F] V => if A.comp i = C then f A else 0) = 0 by
    rw [this, total_zero]
  funext A
  split_ifs with he
  · exact hf A (fun hA => hC (he ▸ hA.comp hi))
  · rfl

/- A left-inverse test on a restriction averages the original left-inverse tests. -/
private theorem restrict_tests (f : (U →ₗ[F] V) → ℂ) (ht : LeftTests f)
    (hf : ∀ A : U →ₗ[F] V, ¬ Function.Injective A → f A = 0) (i : H →ₗ[F] U) :
    LeftTests (push (fun A => A.comp i) f) := by
  classical
  intro b
  let Z := (U →ₗ[F] H) × (V →ₗ[F] U)
  let C := (Nat.card F : ℂ) ^ ((finrank F V - finrank F U) * (finrank F U - finrank F H))
  let p (A : U →ₗ[F] V) := b.comp A
  let P (z : Z) (A : U →ₗ[F] V) :=
    z.1.comp i = LinearMap.id ∧ z.1.comp z.2 = b ∧ z.2.comp A = LinearMap.id
  have hz (z : Z) : total (fun A => if P z A then f A else 0) = 0 := by
    by_cases h : z.1.comp i = LinearMap.id ∧ z.1.comp z.2 = b
    · simpa only [P, h.1, h.2, true_and, push] using ht z.2
    · have hP (A : U →ₗ[F] V) : ¬ P z A := fun ha => h ⟨ha.1, ha.2.1⟩
      simp only [hP, if_false, total_const, mul_zero]
  have hcard (A : U →ₗ[F] V) (hA : Function.Injective A) (hp : (p A).comp i = LinearMap.id) :
      (Nat.card {z : Z // P z A} : ℂ) = C := by
    have he (z : {z : Z // P z A}) : z.val.1 = p A := by
      change z.val.1 = b.comp A
      rw [← z.property.2.1, comp_assoc, z.property.2.2, comp_id]
    let e : {z : Z // P z A} ≃ {B : V →ₗ[F] U // B.comp A = LinearMap.id ∧ (p A).comp B = b} :=
      { toFun := fun z => ⟨z.val.2, z.property.2.2, he z ▸ z.property.2.1⟩
        invFun := fun B => ⟨(p A, B.val), hp, B.property.2, B.property.1⟩
        left_inv := fun z => Subtype.ext (Prod.ext (he z).symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, extensions_card A hA i b hp, Nat.cast_pow]
  have ha (A : U →ₗ[F] V) :
      total (fun z : Z => if P z A then f A else 0) =
        if (p A).comp i = LinearMap.id then C * f A else 0 := by
    by_cases hA : Function.Injective A
    · by_cases hp : (p A).comp i = LinearMap.id
      · rw [if_pos hp, total_subtype, total_const, hcard A hA hp]
      · have hP (z : Z) : ¬ P z A := by
          intro h
          apply hp
          change (b.comp A).comp i = LinearMap.id
          rw [← h.2.1, comp_assoc (f := A), h.2.2, comp_id, h.1]
        simp only [hP, hp, if_false, total_const, mul_zero]
    · simp [hf A hA, total_const]
  have hh : total (fun A => total (fun z : Z => if P z A then f A else 0)) = 0 := by
    rw [total_swap, show (fun z : Z => total (fun A => if P z A then f A else 0)) = 0
      from funext hz, total_zero]
  simp_rw [ha] at hh
  have hc : total (fun A : U →ₗ[F] V => if (p A).comp i = LinearMap.id then C * f A else 0) =
      C * push (fun A => (p A).comp i) f LinearMap.id := by
    unfold push
    rw [← total_const_mul]
    congr 1
    funext A
    split_ifs <;> simp
  rw [hc] at hh
  rw [congr_fun (push_comp (fun A => A.comp i) (fun A => b.comp A) f) LinearMap.id]
  have hn : C ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  exact (mul_eq_zero.mp hh).resolve_left hn

end RankInduction

section RankInduction

variable {F U V H : Type} [Field F] [Finite F]
  [AddCommGroup U] [Module F U] [Finite U]
  [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup H] [Module F H] [Finite H]

private noncomputable def dualEquiv : (V →ₗ[F] U) ≃ (Dual F U →ₗ[F] Dual F V) := by
  apply Equiv.ofBijective LinearMap.dualMap
  constructor
  · intro a b hab
    apply LinearMap.ext
    intro x
    apply (evalEquiv F U).injective
    apply LinearMap.ext
    intro l
    exact DFunLike.congr_fun (DFunLike.congr_fun hab l) x
  · intro a
    let b := ((evalEquiv F U).symm : Dual F (Dual F U) →ₗ[F] U).comp
      (a.dualMap.comp (evalEquiv F V : V →ₗ[F] Dual F (Dual F V)))
    refine ⟨b, ?_⟩
    ext x y
    change x (b y) = a x y
    simp [b, Module.apply_evalEquiv_symm_apply, Module.Dual.eval, LinearMap.dualMap_apply']

private theorem right_of_left
    (recover : ∀ f : (Dual F U →ₗ[F] Dual F V) → ℂ,
      (∀ A : Dual F U →ₗ[F] Dual F V, ¬ Function.Injective A → f A = 0) → LeftTests f → f = 0)
    (f : (V →ₗ[F] U) → ℂ) (hs : ∀ B : V →ₗ[F] U, ¬ Function.Surjective B → f B = 0) (ht : RightTests f) :
    f = 0 := by
  let e : (V →ₗ[F] U) ≃ (Dual F U →ₗ[F] Dual F V) := dualEquiv
  let f' (A : Dual F U →ₗ[F] Dual F V) := f (e.symm A)
  have he (B : V →ₗ[F] U) : e B = B.dualMap := rfl
  have he' (i : U →ₗ[F] V) :
      (dualEquiv : (U →ₗ[F] V) ≃ (Dual F V →ₗ[F] Dual F U)) i = i.dualMap := rfl
  have hh : f' = 0 := by
    apply recover
    · intro A hA
      obtain ⟨B, rfl⟩ := e.surjective A
      change f (e.symm (e B)) = 0
      rw [e.symm_apply_apply]
      apply hs
      simpa only [he, dualMap_injective_iff] using hA
    · intro j
      obtain ⟨i, rfl⟩ := (dualEquiv : (U →ₗ[F] V) ≃ (Dual F V →ₗ[F] Dual F U)).surjective j
      rw [← push_equiv e]
      have hiff (B : V →ₗ[F] U) :
          (dualEquiv i).comp (e B) = LinearMap.id ↔ B.comp i = LinearMap.id := by
        rw [he', he, dualMap_comp_dualMap, ← dualMap_id (M₁ := U) (R := F)]
        refine ⟨fun h => (dualEquiv : (U →ₗ[F] U) ≃ _).injective ?_,
          fun h => congrArg LinearMap.dualMap h⟩
        change (B.comp i).dualMap = (LinearMap.id : U →ₗ[F] U).dualMap
        exact h
      unfold push
      simp only [f', e.symm_apply_apply, hiff]
      exact ht i
  funext B
  change f B = 0
  have heq : f (e.symm (e B)) = 0 := congrFun hh (e B)
  simpa only [e.symm_apply_apply] using heq

omit [Finite F] in
private theorem full_rank_value (f : (U →ₗ[F] V) → ℂ) (ht : LeftTests f)
    (B : V →ₗ[F] U) (D : U →ₗ[F] U) (hD : finrank F (range D) = finrank F U) :
    push (fun A => B.comp A) f D = 0 := by
  have hd : Function.Surjective D := range_eq_top.mp (Submodule.eq_top_of_finrank_eq hD)
  let e : U ≃ₗ[F] U := LinearEquiv.ofBijective D ⟨LinearMap.injective_iff_surjective.mpr hd, hd⟩
  have hi (A : U →ₗ[F] V) :
      (e.symm.toLinearMap.comp B).comp A = LinearMap.id ↔ B.comp A = D := by
    constructor
    · intro h
      ext x
      exact e.symm_apply_eq.mp (DFunLike.congr_fun h x)
    · intro h
      ext x
      change e.symm (B (A x)) = x
      rw [show B (A x) = e x from DFunLike.congr_fun h x, e.symm_apply_apply]
  have hw := ht (e.symm.toLinearMap.comp B)
  unfold push at hw ⊢
  simpa only [hi] using hw

/- A test on maps with image S is the restriction test with target the inclusion of S.
Any higher rank terms already vanish, so this test isolates the image S. -/
omit [Finite F] in
private theorem rightTests_of_restrict (f : (U →ₗ[F] U) → ℂ) (S : Submodule F U)
    (hs : ∀ D, finrank F S < finrank F (range D) → f D = 0)
    (ht : ∀ i : S →ₗ[F] U, Function.Injective i → push (fun D => D.comp i) f = 0) :
    RightTests (fun E : U →ₗ[F] S => if Function.Surjective E then f (S.subtype.comp E) else 0) := by
  classical
  let g (E : U →ₗ[F] S) := S.subtype.comp E
  let f' (E : U →ₗ[F] S) := if Function.Surjective E then f (g E) else 0
  have hg : Function.Injective g := S.injective_subtype.injective_linearMapComp_left
  intro i
  by_cases hi : Function.Injective i
  · have htest := congrFun (ht i hi) S.subtype
    have hc (A : U →ₗ[F] U) (hA : A.comp i = S.subtype) : push g f' A = f A := by
      by_cases hr : range A ≤ S
      · let E : U →ₗ[F] S := A.codRestrict S (fun x => hr (mem_range_self A x))
        have he : g E = A := rfl
        rw [← he, push_inj g hg f']
        have hEi : E.comp i = LinearMap.id := by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          exact DFunLike.congr_fun hA x
        change (if Function.Surjective E then f (g E) else 0) = f (g E)
        exact if_pos (surjective_of_comp_eq_id i E hEi)
      · have hSA : S ≤ range A := by
          intro x hx
          exact ⟨i ⟨x, hx⟩, DFunLike.congr_fun hA ⟨x, hx⟩⟩
        have hlt : S < range A := lt_of_le_not_ge hSA hr
        rw [hs A (Submodule.finrank_lt_finrank_of_lt hlt)]
        unfold push
        have hn (E : U →ₗ[F] S) : g E ≠ A := fun h =>
          hr (by rw [← h]; rintro _ ⟨x, rfl⟩; exact (E x).property)
        simp only [hn, if_false, total_const, mul_zero]
    have hcomp (E : U →ₗ[F] S) : (g E).comp i = S.subtype ↔ E.comp i = LinearMap.id := by
      change (S.subtype.comp E).comp i = S.subtype ↔ _
      rw [comp_assoc]
      -- Injectivity of postcomposition with the inclusion also holds on maps from S.
      rw [← comp_id S.subtype]
      exact S.injective_subtype.injective_linearMapComp_left.eq_iff
    calc
      push (fun E : U →ₗ[F] S => E.comp i) f' LinearMap.id =
          push (fun E => (g E).comp i) f' S.subtype := by simp only [push, hcomp]
      _ = push (fun A : U →ₗ[F] U => A.comp i) (push g f') S.subtype :=
        (congrFun (push_comp g (fun A => A.comp i) f') S.subtype).symm
      _ = push (fun A : U →ₗ[F] U => A.comp i) f S.subtype := by
        unfold push
        congr 1
        funext A
        split_ifs with h
        · exact hc A h
        · rfl
      _ = 0 := htest
  · unfold push
    have hn (E : U →ₗ[F] S) : E.comp i ≠ LinearMap.id := fun he =>
      hi (injective_of_comp_eq_id i E he)
    simp only [hn, if_false, total_const, mul_zero]

/- Recover the composition sums by descending through the ranks of their targets. -/
private theorem left_recovers {F : Type} [Field F] [Finite F] (r : ℕ) :
    ∀ {U V : Type} [AddCommGroup U] [Module F U] [Finite U]
      [AddCommGroup V] [Module F V] [Finite V],
      finrank F U = r → ∀ f : (U →ₗ[F] V) → ℂ,
      (∀ A : U →ₗ[F] V, ¬ Function.Injective A → f A = 0) → LeftTests f → f = 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro U V _ _ _ _ _ _ hr f hs ht
    apply eq_zero_of_all_push f
    intro B
    let g (D : U →ₗ[F] U) := push (fun A => B.comp A) f D
    have restrict (S : Submodule F U) (hS : finrank F S < r)
        (i : S →ₗ[F] U) (hi : Function.Injective i) :
        push (fun D : U →ₗ[F] U => D.comp i) g = 0 := by
      have hsmall := ih (finrank F S) hS rfl (push (fun A => A.comp i) f)
        (restrict_support f hs i hi) (restrict_tests f ht hs i)
      change push (fun D : U →ₗ[F] U => D.comp i) (push (fun A => B.comp A) f) = 0
      rw [push_comp]
      simp_rw [comp_assoc]
      rw [← push_comp (fun A : U →ₗ[F] V => A.comp i) (fun C : S →ₗ[F] V => B.comp C) f,
        hsmall, push_zero]
    have hdesc (m : ℕ) (hm : m ≤ r) :
        ∀ D : U →ₗ[F] U, r - m ≤ finrank F (range D) → g D = 0 := by
      induction m with
      | zero =>
        intro D hD
        apply full_rank_value f ht B D
        have hle := (range D).finrank_le
        omega
      | succ m ih' =>
        intro D hD
        by_cases hlt : r - m ≤ finrank F (range D)
        · exact ih' (by omega) D hlt
        · let S := range D
          have hrS : finrank F S < r := by change finrank F (range D) < r; omega
          have hz : ∀ A : U →ₗ[F] U, finrank F S < finrank F (range A) → g A = 0 := by
            intro A hA
            change finrank F (range D) < finrank F (range A) at hA
            exact ih' (by omega) A (by omega)
          let fS (E : U →ₗ[F] S) := if Function.Surjective E then g (S.subtype.comp E) else 0
          have htS : RightTests fS := rightTests_of_restrict g S hz (restrict S hrS)
          have hzero : fS = 0 := by
            apply right_of_left (fun f' hs' ht' => ih (finrank F S) hrS
              (Subspace.dual_finrank_eq (K := F) (V := S)) f' hs' ht') fS
            · intro E hE
              exact if_neg hE
            · exact htS
          have hev := congrFun hzero D.rangeRestrict
          change (if Function.Surjective D.rangeRestrict then g D else 0) = 0 at hev
          rwa [if_pos (range_eq_top.mp D.range_rangeRestrict)] at hev
    funext D
    exact hdesc r le_rfl D (by simp)

end RankInduction

section MatrixAction

open Matrix

/- Split a surjection into the target and its kernel using any linear section. -/
private noncomputable def splitSurj {F U V : Type} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (p : V →ₗ[F] U) (hp : Function.Surjective p) : V ≃ₗ[F] (U × ker p) := by
  let h := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let s := h.choose
  have he (x : U) : p (s x) = x := DFunLike.congr_fun h.choose_spec x
  let k := (LinearMap.id - s.comp p).codRestrict (ker p) (fun v => by
    change p (v - s (p v)) = 0
    rw [map_sub, he, sub_self])
  let L := p.prod k
  apply LinearEquiv.ofBijective L
  constructor
  · intro x y h
    have h₁ : p x = p y := congrArg Prod.fst h
    have h₂ : x - s (p x) = y - s (p y) := congrArg (fun z : U × ker p => z.2.val) h
    rw [h₁] at h₂
    exact sub_left_injective h₂
  · rintro ⟨u, z⟩
    have hz : p z.val = 0 := z.property
    have h₁ : p (s u + z.val) = u := by rw [map_add, he, hz, add_zero]
    refine ⟨s u + z.val, Prod.ext h₁ (Subtype.ext ?_)⟩
    change s u + z.val - s (p (s u + z.val)) = z.val
    rw [h₁]
    abel

private theorem splitSurj_fst {F U V : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] (p : V →ₗ[F] U) (hp : Function.Surjective p) (x : V) :
    (splitSurj p hp x).1 = p x := by
  rfl

private theorem exists_change_surj {F U V : Type} [Field F] [AddCommGroup U] [Module F U] [Finite U]
    [AddCommGroup V] [Module F V] [Finite V] (p q : V →ₗ[F] U)
    (hp : Function.Surjective p) (hq : Function.Surjective q) :
    ∃ e : V ≃ₗ[F] V, p.comp e.toLinearMap = q := by
  let k : ker q ≃ₗ[F] ker p := LinearEquiv.ofFinrankEq _ _
    ((finrank_ker_surj q hq).trans (finrank_ker_surj p hp).symm)
  let e := (splitSurj q hq).trans (((LinearEquiv.refl F U).prodCongr k).trans (splitSurj p hp).symm)
  refine ⟨e, ?_⟩
  ext x
  have he : splitSurj p hp (e x) = ((LinearEquiv.refl F U).prodCongr k) (splitSurj q hq x) := by
    simp [e]
  calc
    p (e x) = (splitSurj p hp (e x)).1 := (splitSurj_fst p hp _).symm
    _ = (splitSurj q hq x).1 := congrArg Prod.fst he
    _ = q x := splitSurj_fst q hq x

private def topProjection (F : Type) [Field F] {n r : ℕ} (hr : r ≤ n) :
    (Fin n → F) →ₗ[F] (Fin r → F) :=
  { toFun := fun x i => x (Fin.castLE hr i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem topProjection_surj (F : Type) [Field F] {n r : ℕ} (hr : r ≤ n) :
    Function.Surjective (topProjection F hr) := by
  intro u
  refine ⟨fun i => if h : i.val < r then u ⟨i.val, h⟩ else 0, ?_⟩
  funext i
  exact dif_pos i.isLt

private theorem topRows_toLin {F : Type} [Field F] {n r : ℕ} (hr : r ≤ n)
    (A : Matrix (Fin n) (Fin r) F) :
    (topRows hr A).mulVecLin = (topProjection F hr).comp A.mulVecLin := by
  ext x i
  rfl

private def actEquiv {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) : FullRankMat F n r ≃ FullRankMat F n r where
  toFun := actMat g
  invFun := actMat g⁻¹
  left_inv A := Subtype.ext (by
    change (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * ((↑g : Matrix (Fin n) (Fin n) F) * A.val) = A.val
    simp [← Matrix.mul_assoc])
  right_inv A := Subtype.ext (by
    change (↑g : Matrix (Fin n) (Fin n) F) * ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * A.val) = A.val
    simp [← Matrix.mul_assoc])

private noncomputable def extendToLin {F : Type} [Field F] {n r : ℕ}
    (f : FullRankMat F n r → ℂ) (A : (Fin r → F) →ₗ[F] (Fin n → F)) : ℂ := by
  classical
  exact if h : Function.Injective A then
    f ⟨LinearMap.toMatrix' A, by
      rw [← Matrix.coe_mulVecLin, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
      exact h⟩ else 0

private theorem extendToLin_val {F : Type} [Field F] {n r : ℕ}
    (f : FullRankMat F n r → ℂ) (A : FullRankMat F n r) : extendToLin f A.val.mulVecLin = f A := by
  unfold extendToLin
  rw [dif_pos (show Function.Injective A.val.mulVecLin from A.property)]
  congr 1
  apply Subtype.ext
  exact LinearMap.toMatrix'_toLin' A.val

private theorem outer_left_tests {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ}
    (hr : r ≤ n) (W : Submodule ℂ (FullRankMat F n r → ℂ))
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, actVec g f ∈ W)
    (hker : W ≤ LinearMap.ker (mapT hr)) (f : FullRankMat F n r → ℂ) (hf : f ∈ W) :
    LeftTests (extendToLin f) := by
  classical
  intro B
  by_cases hB : Function.Surjective B
  · obtain ⟨e, he⟩ := exists_change_surj (topProjection F hr) B (topProjection_surj F hr) hB
    let g : Matrix.GeneralLinearGroup (Fin n) F :=
      Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    have hg : (↑g : Matrix (Fin n) (Fin n) F).mulVecLin = e.toLinearMap := by
      rw [← Matrix.GeneralLinearGroup.coe_toLin]
      exact congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)
    have hgf := LinearMap.mem_ker.mp (hker (hinv g f hf))
    have hzero : (∑ A : FullRankMat F n r,
      if topRows hr A.val = (1 : Matrix (Fin r) (Fin r) F) then actVec g f A else 0) = 0 :=
      congrFun hgf 1
    have hsum : (∑ A : FullRankMat F n r,
      if B.comp A.val.mulVecLin = LinearMap.id then f A else 0) = 0 := by
      rw [← (actEquiv g).sum_comp] at hzero
      have htest (A : FullRankMat F n r) : topRows hr (actMat g A).val = (1 : Matrix (Fin r) (Fin r) F) ↔
          B.comp A.val.mulVecLin = LinearMap.id := by
        change topRows hr ((↑g : Matrix (Fin n) (Fin n) F) * A.val) = _ ↔ _
        rw [← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_one, Matrix.toLin'_apply',
          topRows_toLin, Matrix.mulVecLin_mul, hg, ← comp_assoc, he]
      have hv (A : FullRankMat F n r) : actVec g f (actEquiv g A) = f A :=
        congrArg f ((actEquiv g).left_inv A)
      have heq (A : FullRankMat F n r) : topRows hr (actEquiv g A).val = (1 : Matrix (Fin r) (Fin r) F) ↔
          B.comp A.val.mulVecLin = LinearMap.id := htest A
      simpa only [heq, hv] using hzero
    let E : Matrix (Fin n) (Fin r) F ≃ ((Fin r → F) →ₗ[F] (Fin n → F)) := Matrix.toLin'.toEquiv
    have hE (A : Matrix (Fin n) (Fin r) F) : E A = A.mulVecLin := rfl
    change push (fun A : (Fin r → F) →ₗ[F] (Fin n → F) => B.comp A) (extendToLin f) LinearMap.id = 0
    rw [← push_equiv E]
    unfold push
    have hall (A : Matrix (Fin n) (Fin r) F) :
        (if B.comp (E A) = LinearMap.id then extendToLin f (E A) else 0) =
          if hA : Function.Injective A.mulVec then
            (if B.comp A.mulVecLin = LinearMap.id then f ⟨A, hA⟩ else 0)
          else 0 := by
      by_cases hA : Function.Injective A.mulVec
      · rw [dif_pos hA, hE, extendToLin_val f ⟨A, hA⟩]
      · simp [hA, hE, extendToLin, Matrix.coe_mulVecLin]
    simp_rw [hall]
    let φ (A : FullRankMat F n r) := if B.comp A.val.mulVecLin = LinearMap.id then f A else 0
    have hsum' : total (fun A : Matrix (Fin n) (Fin r) F =>
        if hA : Function.Injective A.mulVec then φ ⟨A, hA⟩ else 0) = total φ := by
      rw [total_eq_sum, total_eq_sum]
      let u (A : Matrix (Fin n) (Fin r) F) :=
        if hA : Function.Injective A.mulVec then φ ⟨A, hA⟩ else 0
      calc
        (∑ A, u A) = ∑ A ∈ Finset.univ.filter (fun A : Matrix (Fin n) (Fin r) F =>
            Function.Injective A.mulVec), u A := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro A _
          by_cases hA : Function.Injective A.mulVec <;> simp [hA, u]
        _ = ∑ A : FullRankMat F n r, u A.val := Finset.sum_subtype _ (fun A => by simp) _
        _ = ∑ A : FullRankMat F n r, φ A := Finset.sum_congr rfl fun A _ => dif_pos A.property
    exact hsum'.trans ((total_eq_sum φ).trans hsum)
  · unfold push
    have hn (A : (Fin r → F) →ₗ[F] (Fin n → F)) :
        B.comp A ≠ LinearMap.id := fun he => hB (surjective_of_comp_eq_id A B he)
    simp only [hn, if_false, total_const, mul_zero]

private theorem matrix_module_proof {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hr : r ≤ n) (W : Submodule ℂ (FullRankMat F n r → ℂ))
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, ∀ f ∈ W, actVec g f ∈ W)
    (hker : W ≤ LinearMap.ker (mapT hr)) : W = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  have hzero := left_recovers (F := F) r (by simp : finrank F (Fin r → F) = r)
    (extendToLin f) (fun A hA => by simp [extendToLin, hA]) (outer_left_tests hr W hinv hker f hf)
  funext A
  change f A = 0
  have he : extendToLin f A.val.mulVecLin = 0 := congrFun hzero A.val.mulVecLin
  rwa [extendToLin_val] at he

end MatrixAction

end OMA.S_mo_201516

open OMA.S_mo_201516 in
theorem OMA.solution : type_of% @OMA.S_mo_201516.main := by
  intro F _ _ _ n r _ hr W hinv hker
  exact matrix_module_proof hr W hinv hker
