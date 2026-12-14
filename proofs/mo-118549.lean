import OMAStatements.S_mo_118549

namespace OMA.P_mo_118549

open OMA.S_mo_118549

/-! ### Section 1: Comparison Theorem and Resolution-Independence of `ExtGroup` -/

section ComparisonTheorem

variable {R : Type} [Ring R] {A : Type} [AddCommGroup A] [Module R A]

private structure IsChainLift (P₁ P₂ : LeftProjRes R A) (φ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n) : Prop where
  comm_d : ∀ n x, φ n (P₁.d n x) = P₂.d n (φ (n + 1) x)
  comm_ε : ∀ x, P₂.ε (φ 0 x) = P₁.ε x

private lemma lift_step_zero (P₁ P₂ : LeftProjRes R A)
    (f0 : P₁.obj 0 →ₗ[R] P₂.obj 0) (hf0 : P₂.ε.comp f0 = P₁.ε) :
    ∃ f1 : P₁.obj 1 →ₗ[R] P₂.obj 1, P₂.d 0 ∘ₗ f1 = f0 ∘ₗ P₁.d 0 := by
  let K := LinearMap.ker P₂.ε
  let d0K : P₂.obj 1 →ₗ[R] K := LinearMap.codRestrict K (P₂.d 0) P₂.ε_comp_d
  have hd0K_surj : Function.Surjective d0K := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := P₂.exact_zero x hx
    exact ⟨y, Subtype.ext hy⟩
  let g : P₁.obj 1 →ₗ[R] K :=
    LinearMap.codRestrict K (f0.comp (P₁.d 0)) (fun x => by
      change P₂.ε (f0 (P₁.d 0 x)) = 0
      have h1 := LinearMap.congr_fun hf0 (P₁.d 0 x)
      change P₂.ε (f0 (P₁.d 0 x)) = P₁.ε (P₁.d 0 x) at h1
      rw [h1, P₁.ε_comp_d])
  obtain ⟨f1, hf1⟩ := Module.projective_lifting_property d0K g hd0K_surj
  refine ⟨f1, ?_⟩
  ext x
  exact congr_arg Subtype.val (LinearMap.congr_fun hf1 x)

private lemma lift_step_succ (P₁ P₂ : LeftProjRes R A) (n : ℕ)
    (fn : P₁.obj n →ₗ[R] P₂.obj n)
    (fn1 : P₁.obj (n + 1) →ₗ[R] P₂.obj (n + 1))
    (hcomm : P₂.d n ∘ₗ fn1 = fn ∘ₗ P₁.d n) :
    ∃ fn2 : P₁.obj (n + 2) →ₗ[R] P₂.obj (n + 2), P₂.d (n + 1) ∘ₗ fn2 = fn1 ∘ₗ P₁.d (n + 1) := by
  let K := LinearMap.ker (P₂.d n)
  let dnK : P₂.obj (n + 2) →ₗ[R] K := LinearMap.codRestrict K (P₂.d (n + 1)) (P₂.d_comp_d n)
  have hdnK_surj : Function.Surjective dnK := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := P₂.exact_succ n x hx
    exact ⟨y, Subtype.ext hy⟩
  let g : P₁.obj (n + 2) →ₗ[R] K :=
    LinearMap.codRestrict K (fn1.comp (P₁.d (n + 1))) (fun x => by
      change P₂.d n (fn1 (P₁.d (n + 1) x)) = 0
      have h1 := LinearMap.congr_fun hcomm (P₁.d (n + 1) x)
      change P₂.d n (fn1 (P₁.d (n + 1) x)) = fn (P₁.d n (P₁.d (n + 1) x)) at h1
      rw [h1, P₁.d_comp_d n x, map_zero])
  obtain ⟨fn2, hfn2⟩ := Module.projective_lifting_property dnK g hdnK_surj
  refine ⟨fn2, ?_⟩
  ext x
  exact congr_arg Subtype.val (LinearMap.congr_fun hfn2 x)

private noncomputable def chainLiftStep (P₁ P₂ : LeftProjRes R A) (n : ℕ)
    (prev : { f : ∀ k, k ≤ n → P₁.obj k →ₗ[R] P₂.obj k //
      P₂.ε.comp (f 0 (Nat.zero_le n)) = P₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n),
        P₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ P₁.d k }) :
    { f : ∀ k, k ≤ n + 1 → P₁.obj k →ₗ[R] P₂.obj k //
      P₂.ε.comp (f 0 (Nat.zero_le (n + 1))) = P₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n + 1),
        P₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ P₁.d k } :=
  let hnext : ∃ f : P₁.obj (n + 1) →ₗ[R] P₂.obj (n + 1),
      P₂.d n ∘ₗ f = prev.1 n le_rfl ∘ₗ P₁.d n := by
    cases n with
    | zero => exact lift_step_zero P₁ P₂ (prev.1 0 le_rfl) prev.2.1
    | succ k =>
      exact lift_step_succ P₁ P₂ k (prev.1 k (Nat.le_succ k)) (prev.1 (k + 1) le_rfl)
        (prev.2.2 k le_rfl)
  let fn1 := Classical.choose hnext
  let hfn1 := Classical.choose_spec hnext
  ⟨fun k hk =>
    if h : k ≤ n then prev.1 k h
    else (show n + 1 = k by omega) ▸ fn1,
   ⟨by simpa only [Nat.zero_le, ↓reduceDIte] using prev.2.1,
    fun k hk => by
      by_cases hkn : k + 1 ≤ n
      · have hk0 : k ≤ n := Nat.le_of_succ_le hkn
        simpa only [hkn, hk0, ↓reduceDIte] using prev.2.2 k hkn
      · have hkeq : k = n := by omega
        subst hkeq
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        simpa only [hnot, le_rfl, ↓reduceDIte] using hfn1⟩⟩

private noncomputable def chainLiftPrefix (P₁ P₂ : LeftProjRes R A) :
    ∀ n : ℕ, { f : ∀ k, k ≤ n → P₁.obj k →ₗ[R] P₂.obj k //
      P₂.ε.comp (f 0 (Nat.zero_le n)) = P₁.ε ∧
      ∀ (k : ℕ) (hk : k + 1 ≤ n),
        P₂.d k ∘ₗ f (k + 1) hk = f k (Nat.le_of_succ_le hk) ∘ₗ P₁.d k }
  | 0 =>
    let h := Module.projective_lifting_property P₂.ε P₁.ε P₂.ε_surj
    ⟨fun _ hk => (Nat.eq_zero_of_le_zero hk).symm ▸ Classical.choose h,
     ⟨Classical.choose_spec h, fun _ hk => (Nat.not_succ_le_zero _ hk).elim⟩⟩
  | n + 1 => chainLiftStep P₁ P₂ n (chainLiftPrefix P₁ P₂ n)

private lemma chainLiftPrefix_agree (P₁ P₂ : LeftProjRes R A) :
    ∀ (n k : ℕ) (hk : k ≤ n),
      (chainLiftPrefix P₁ P₂ n).1 k hk = (chainLiftPrefix P₁ P₂ k).1 k le_rfl := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; rfl
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · change (if h : k ≤ m then (chainLiftPrefix P₁ P₂ m).1 k h else _) = _
      rw [dif_pos hkm]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; rfl

private lemma exists_chainLift (P₁ P₂ : LeftProjRes R A) :
    ∃ φ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n, IsChainLift P₁ P₂ φ := by
  refine ⟨fun n => (chainLiftPrefix P₁ P₂ n).1 n le_rfl, ?_, ?_⟩
  · intro n x
    have h := (chainLiftPrefix P₁ P₂ (n + 1)).2.2 n le_rfl
    rw [chainLiftPrefix_agree P₁ P₂ (n + 1) n (Nat.le_succ n)] at h
    exact (LinearMap.congr_fun h x).symm
  · intro x
    exact LinearMap.congr_fun (chainLiftPrefix P₁ P₂ 0).2.1 x

private lemma homotopy_step_zero (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hε : ∀ x, P₂.ε (φ 0 x) = P₂.ε (ψ 0 x)) :
    ∃ h0 : P₁.obj 0 →ₗ[R] P₂.obj 1, ∀ x, P₂.d 0 (h0 x) = φ 0 x - ψ 0 x := by
  let K := LinearMap.ker P₂.ε
  let d0K : P₂.obj 1 →ₗ[R] K := LinearMap.codRestrict K (P₂.d 0) P₂.ε_comp_d
  have hd0K_surj : Function.Surjective d0K := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := P₂.exact_zero x hx
    exact ⟨y, Subtype.ext hy⟩
  let diff : P₁.obj 0 →ₗ[R] K :=
    LinearMap.codRestrict K (φ 0 - ψ 0) (fun x => by
      change P₂.ε (φ 0 x - ψ 0 x) = 0
      rw [map_sub, hε x, sub_self])
  obtain ⟨h0, hh0⟩ := Module.projective_lifting_property d0K diff hd0K_surj
  exact ⟨h0, fun x => congr_arg Subtype.val (LinearMap.congr_fun hh0 x)⟩

private lemma homotopy_step_succ (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (n : ℕ) (hn : P₁.obj n →ₗ[R] P₂.obj (n + 1))
    (hker : ∀ x, P₂.d n (φ (n + 1) x - ψ (n + 1) x - hn (P₁.d n x)) = 0) :
    ∃ hsucc : P₁.obj (n + 1) →ₗ[R] P₂.obj (n + 2),
      ∀ x, P₂.d (n + 1) (hsucc x) + hn (P₁.d n x) = φ (n + 1) x - ψ (n + 1) x := by
  let K := LinearMap.ker (P₂.d n)
  let dnK : P₂.obj (n + 2) →ₗ[R] K := LinearMap.codRestrict K (P₂.d (n + 1)) (P₂.d_comp_d n)
  have hdnK_surj : Function.Surjective dnK := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := P₂.exact_succ n x hx
    exact ⟨y, Subtype.ext hy⟩
  let rhs : P₁.obj (n + 1) →ₗ[R] K :=
    LinearMap.codRestrict K (φ (n + 1) - ψ (n + 1) - hn.comp (P₁.d n)) hker
  obtain ⟨hsucc, hhsucc⟩ := Module.projective_lifting_property dnK rhs hdnK_surj
  refine ⟨hsucc, fun x => ?_⟩
  have hval := congr_arg Subtype.val (LinearMap.congr_fun hhsucc x)
  change P₂.d (n + 1) (hsucc x) = φ (n + 1) x - ψ (n + 1) x - hn (P₁.d n x) at hval
  rw [hval, sub_add_cancel]

private noncomputable def chainHomotopyStep (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφd : ∀ n x, φ n (P₁.d n x) = P₂.d n (φ (n + 1) x))
    (hψd : ∀ n x, ψ n (P₁.d n x) = P₂.d n (ψ (n + 1) x))
    (n : ℕ)
    (prev : { h : ∀ k, k ≤ n → P₁.obj k →ₗ[R] P₂.obj (k + 1) //
      (∀ x, P₂.d 0 (h 0 (Nat.zero_le n) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n) (x : P₁.obj (k + 1)),
        P₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (P₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) }) :
    { h : ∀ k, k ≤ n + 1 → P₁.obj k →ₗ[R] P₂.obj (k + 1) //
      (∀ x, P₂.d 0 (h 0 (Nat.zero_le (n + 1)) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n + 1) (x : P₁.obj (k + 1)),
        P₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (P₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) } :=
  have hker : ∀ x, P₂.d n (φ (n + 1) x - ψ (n + 1) x - prev.1 n le_rfl (P₁.d n x)) = 0 := by
    cases n with
    | zero =>
      intro x
      rw [map_sub, map_sub, ← hφd 0 x, ← hψd 0 x, prev.2.1 (P₁.d 0 x)]
      abel
    | succ k =>
      intro x
      rw [map_sub, map_sub, ← hφd (k + 1) x, ← hψd (k + 1) x]
      have hp := prev.2.2 k le_rfl (P₁.d (k + 1) x)
      rw [P₁.d_comp_d k x, map_zero, add_zero] at hp
      rw [hp]
      abel
  let hnext := homotopy_step_succ P₁ P₂ φ ψ n (prev.1 n le_rfl) hker
  let hn1 := Classical.choose hnext
  let hhn1 := Classical.choose_spec hnext
  ⟨fun k hk =>
    if h : k ≤ n then prev.1 k h
    else (show n + 1 = k by omega) ▸ hn1,
   ⟨fun x => by simpa only [Nat.zero_le, ↓reduceDIte] using prev.2.1 x,
    fun k hk x => by
      by_cases hkn : k + 1 ≤ n
      · have hk0 : k ≤ n := Nat.le_of_succ_le hkn
        simpa only [hkn, hk0, ↓reduceDIte] using prev.2.2 k hkn x
      · have hkeq : k = n := by omega
        subst hkeq
        have hnot : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
        simpa only [hnot, le_rfl, ↓reduceDIte] using hhn1 x⟩⟩

private noncomputable def chainHomotopyPrefix (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφd : ∀ n x, φ n (P₁.d n x) = P₂.d n (φ (n + 1) x))
    (hψd : ∀ n x, ψ n (P₁.d n x) = P₂.d n (ψ (n + 1) x))
    (hε : ∀ x, P₂.ε (φ 0 x) = P₂.ε (ψ 0 x)) :
    ∀ n : ℕ, { h : ∀ k, k ≤ n → P₁.obj k →ₗ[R] P₂.obj (k + 1) //
      (∀ x, P₂.d 0 (h 0 (Nat.zero_le n) x) = φ 0 x - ψ 0 x) ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ n) (x : P₁.obj (k + 1)),
        P₂.d (k + 1) (h (k + 1) hk x) + h k (Nat.le_of_succ_le hk) (P₁.d k x) =
          φ (k + 1) x - ψ (k + 1) x) }
  | 0 =>
    let h0 := homotopy_step_zero P₁ P₂ φ ψ hε
    ⟨fun _ hk => (Nat.eq_zero_of_le_zero hk).symm ▸ Classical.choose h0,
     ⟨Classical.choose_spec h0, fun _ hk => (Nat.not_succ_le_zero _ hk).elim⟩⟩
  | n + 1 => chainHomotopyStep P₁ P₂ φ ψ hφd hψd n (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε n)

private lemma chainHomotopyPrefix_agree (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφd : ∀ n x, φ n (P₁.d n x) = P₂.d n (φ (n + 1) x))
    (hψd : ∀ n x, ψ n (P₁.d n x) = P₂.d n (ψ (n + 1) x))
    (hε : ∀ x, P₂.ε (φ 0 x) = P₂.ε (ψ 0 x)) :
    ∀ (n k : ℕ) (hk : k ≤ n),
      (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε n).1 k hk =
        (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε k).1 k le_rfl := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst h0; rfl
  | succ m ih =>
    intro k hk
    by_cases hkm : k ≤ m
    · change (if h : k ≤ m then (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε m).1 k h else _) = _
      rw [dif_pos hkm]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq; rfl

private lemma exists_chainHomotopy (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφd : ∀ n x, φ n (P₁.d n x) = P₂.d n (φ (n + 1) x))
    (hψd : ∀ n x, ψ n (P₁.d n x) = P₂.d n (ψ (n + 1) x))
    (hε : ∀ x, P₂.ε (φ 0 x) = P₂.ε (ψ 0 x)) :
    ∃ h : ∀ n, P₁.obj n →ₗ[R] P₂.obj (n + 1),
      (∀ x, P₂.d 0 (h 0 x) = φ 0 x - ψ 0 x) ∧
      (∀ n x, P₂.d (n + 1) (h (n + 1) x) + h n (P₁.d n x) = φ (n + 1) x - ψ (n + 1) x) := by
  refine ⟨fun n => (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε n).1 n le_rfl,
    (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε 0).2.1, ?_⟩
  intro n x
  have h := (chainHomotopyPrefix P₁ P₂ φ ψ hφd hψd hε (n + 1)).2.2 n le_rfl x
  rw [chainHomotopyPrefix_agree P₁ P₂ φ ψ hφd hψd hε (n + 1) n (Nat.le_succ n)] at h
  exact h

/-- Contravariant map `Ext_R^n(A, M)` induced by a chain lift `φ : P₁ → P₂`. -/
private noncomputable def extMap {M : Type} [AddCommGroup M] [Module R M]
    (P₁ P₂ : LeftProjRes R A) (φ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφ : IsChainLift P₁ P₂ φ) (n : ℕ) :
    ExtGroup R A M P₂ n →+ ExtGroup R A M P₁ n := by
  let mapCyc : ExtCocycles R A M P₂ n →+ ExtCocycles R A M P₁ n :=
    { toFun := fun z =>
        ⟨z.1.comp (φ n), by
          change (z.1.comp (φ n)).comp (P₁.d n) = 0
          ext x
          change z.1 (φ n (P₁.d n x)) = 0
          rw [hφ.comm_d n x]
          have hz : z.1.comp (P₂.d n) = 0 := z.2
          exact LinearMap.congr_fun hz (φ (n + 1) x)⟩
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp }
  refine QuotientAddGroup.lift _ ((QuotientAddGroup.mk' _).comp mapCyc) ?_
  intro z hz
  change QuotientAddGroup.mk (mapCyc z) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change (mapCyc z).1 ∈ ExtCoboundaries R A M P₁ n
  cases n with
  | zero =>
    have hz0 : z.1 = 0 := hz
    change z.1.comp (φ 0) = 0
    rw [hz0, LinearMap.zero_comp]
  | succ k =>
    rcases hz with ⟨u, hu⟩
    refine ⟨u.comp (φ k), ?_⟩
    ext x
    change u (φ k (P₁.d k x)) = z.1 (φ (k + 1) x)
    rw [hφ.comm_d k x]
    exact LinearMap.congr_fun hu (φ (k + 1) x)

private lemma extMap_id {M : Type} [AddCommGroup M] [Module R M]
    (P : LeftProjRes R A) (n : ℕ) :
    extMap (M := M) P P (fun _ => LinearMap.id) ⟨fun _ _ => rfl, fun _ => rfl⟩ n =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk (⟨z.1.comp LinearMap.id, _⟩ : ExtCocycles R A M P n) =
      QuotientAddGroup.mk z
    congr 1

private lemma extMap_comp {M : Type} [AddCommGroup M] [Module R M]
    (P₁ P₂ P₃ : LeftProjRes R A)
    (φ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n) (hφ : IsChainLift P₁ P₂ φ)
    (ψ : ∀ n, P₂.obj n →ₗ[R] P₃.obj n) (hψ : IsChainLift P₂ P₃ ψ) (n : ℕ) :
    extMap (M := M) P₁ P₃ (fun k => (ψ k).comp (φ k))
      ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.comm_d, hψ.comm_d],
       fun x => by rw [LinearMap.comp_apply, hψ.comm_ε, hφ.comm_ε]⟩ n =
    (extMap (M := M) P₁ P₂ φ hφ n).comp (extMap (M := M) P₂ P₃ ψ hψ n) := by
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    change QuotientAddGroup.mk (⟨z.1.comp ((ψ n).comp (φ n)), _⟩ : ExtCocycles R A M P₁ n) =
      QuotientAddGroup.mk (⟨(z.1.comp (ψ n)).comp (φ n), _⟩ : ExtCocycles R A M P₁ n)
    rfl

private lemma extMap_eq_of_lift {M : Type} [AddCommGroup M] [Module R M]
    (P₁ P₂ : LeftProjRes R A)
    (φ ψ : ∀ n, P₁.obj n →ₗ[R] P₂.obj n)
    (hφ : IsChainLift P₁ P₂ φ) (hψ : IsChainLift P₁ P₂ ψ) (n : ℕ) :
    extMap (M := M) P₁ P₂ φ hφ n = extMap (M := M) P₁ P₂ ψ hψ n := by
  obtain ⟨h, hh0, hhs⟩ := exists_chainHomotopy P₁ P₂ φ ψ hφ.comm_d hψ.comm_d
    (fun x => by rw [hφ.comm_ε, hψ.comm_ε])
  apply AddMonoidHom.ext
  intro c
  induction c using QuotientAddGroup.induction_on with
  | H z =>
    apply QuotientAddGroup.eq.mpr
    change -(z.1.comp (φ n)) + z.1.comp (ψ n) ∈ ExtCoboundaries R A M P₁ n
    cases n with
    | zero =>
      change -(z.1.comp (φ 0)) + z.1.comp (ψ 0) = 0
      ext x
      have hz0 : z.1.comp (P₂.d 0) = 0 := z.2
      have hd := LinearMap.congr_fun hz0 (h 0 x)
      change z.1 (P₂.d 0 (h 0 x)) = 0 at hd
      rw [hh0 x, map_sub] at hd
      change -(z.1 (φ 0 x)) + z.1 (ψ 0 x) = 0
      have hEq : z.1 (φ 0 x) = z.1 (ψ 0 x) := sub_eq_zero.mp hd
      rw [hEq, neg_add_cancel]
    | succ k =>
      refine ⟨-(z.1.comp (h k)), ?_⟩
      ext x
      have hz : z.1.comp (P₂.d (k + 1)) = 0 := z.2
      have hd := LinearMap.congr_fun hz (h (k + 1) x)
      change z.1 (P₂.d (k + 1) (h (k + 1) x)) = 0 at hd
      have hstep := congr_arg z.1 (hhs k x)
      rw [map_add, map_sub, hd, zero_add] at hstep
      change -(z.1 (h k (P₁.d k x))) = -(z.1 (φ (k + 1) x)) + z.1 (ψ (k + 1) x)
      rw [hstep]
      abel

private noncomputable def extEquiv {M : Type} [AddCommGroup M] [Module R M]
    (P₁ P₂ : LeftProjRes R A) (n : ℕ) :
    ExtGroup R A M P₁ n ≃+ ExtGroup R A M P₂ n :=
  let φ := Classical.choose (exists_chainLift P₁ P₂)
  let hφ := Classical.choose_spec (exists_chainLift P₁ P₂)
  let ψ := Classical.choose (exists_chainLift P₂ P₁)
  let hψ := Classical.choose_spec (exists_chainLift P₂ P₁)
  { toFun := extMap P₂ P₁ ψ hψ n
    invFun := extMap P₁ P₂ φ hφ n
    left_inv := fun c => by
      have hcomp := (extMap_comp (M := M) P₁ P₂ P₁ φ hφ ψ hψ n).symm
      have hψφ : IsChainLift P₁ P₁ (fun k => (ψ k).comp (φ k)) :=
        ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ.comm_d, hψ.comm_d],
         fun x => by rw [LinearMap.comp_apply, hψ.comm_ε, hφ.comm_ε]⟩
      have hidLift : IsChainLift P₁ P₁ (fun _ => LinearMap.id) := ⟨fun _ _ => rfl, fun _ => rfl⟩
      have hid := extMap_eq_of_lift (M := M) P₁ P₁ (fun k => (ψ k).comp (φ k))
        (fun _ => LinearMap.id) hψφ hidLift n
      rw [extMap_id] at hid
      exact DFunLike.congr_fun (hcomp.trans hid) c
    right_inv := fun c => by
      have hcomp := (extMap_comp (M := M) P₂ P₁ P₂ ψ hψ φ hφ n).symm
      have hφψ : IsChainLift P₂ P₂ (fun k => (φ k).comp (ψ k)) :=
        ⟨fun k x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ.comm_d, hφ.comm_d],
         fun x => by rw [LinearMap.comp_apply, hφ.comm_ε, hψ.comm_ε]⟩
      have hidLift : IsChainLift P₂ P₂ (fun _ => LinearMap.id) := ⟨fun _ _ => rfl, fun _ => rfl⟩
      have hid := extMap_eq_of_lift (M := M) P₂ P₂ (fun k => (φ k).comp (ψ k))
        (fun _ => LinearMap.id) hφψ hidLift n
      rw [extMap_id] at hid
      exact DFunLike.congr_fun (hcomp.trans hid) c
    map_add' := map_add _ }

end ComparisonTheorem

/-! ### Section 2: Positive Central Regular Sequence Theory (Q1) -/

section CentralRegular

variable {R : Type} [Ring R]

private def mulCentral (c : R) (hc : ∀ r : R, r * c = c * r)
    (M : Type) [AddCommGroup M] [Module R M] : M →ₗ[R] M where
  toFun m := c • m
  map_add' x y := smul_add c x y
  map_smul' r m := by
    change c • (r • m) = r • (c • m)
    rw [smul_smul, smul_smul, hc r]

private lemma span_central_eq_range (c : R) (hc : ∀ r : R, r * c = c * r)
    (M : Type) [AddCommGroup M] [Module R M] :
    Submodule.span R {m : M | ∃ m' : M, m = c • m'} = LinearMap.range (mulCentral c hc M) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro m ⟨m', rfl⟩
    exact ⟨m', rfl⟩
  · rintro _ ⟨m', rfl⟩
    exact Submodule.subset_span ⟨m', rfl⟩

private lemma central_null_homotopy (I : Ideal R) (c : R)
    (hcI : c ∈ I) (hc : ∀ r : R, r * c = c * r) (P : LeftProjRes R (R ⧸ I)) :
    ∃ h : ∀ n, P.obj n →ₗ[R] P.obj (n + 1),
      (∀ x, P.d 0 (h 0 x) = c • x) ∧
      (∀ n x, P.d (n + 1) (h (n + 1) x) + h n (P.d n x) = c • x) := by
  have hφd : ∀ n x, mulCentral c hc (P.obj n) (P.d n x) =
      P.d n (mulCentral c hc (P.obj (n + 1)) x) := fun n x => by
    change c • P.d n x = P.d n (c • x)
    rw [map_smul]
  have hε : ∀ x, P.ε (mulCentral c hc (P.obj 0) x) = P.ε ((0 : P.obj 0 →ₗ[R] P.obj 0) x) := by
    intro x
    rw [LinearMap.zero_apply, map_zero]
    change P.ε (c • x) = 0
    rw [map_smul]
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective I (P.ε x)
    rw [← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, ← hc r]
    exact I.smul_mem r hcI
  obtain ⟨h, hh0, hhs⟩ := exists_chainHomotopy P P
    (fun n => mulCentral c hc (P.obj n)) (fun _ => 0)
    hφd (fun _ _ => by simp) hε
  refine ⟨h, fun x => ?_, fun n x => ?_⟩
  · simpa [mulCentral] using hh0 x
  · simpa [mulCentral] using hhs n x

private lemma ext_zero_subsingleton_of_central_reg (I : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M]
    (c : R) (hcI : c ∈ I) (hc : ∀ r : R, r * c = c * r) (hreg : IsRegularOn R M c)
    (P : LeftProjRes R (R ⧸ I)) :
    Subsingleton (ExtGroup R (R ⧸ I) M P 0) := by
  obtain ⟨h, hh0, _⟩ := central_null_homotopy I c hcI hc P
  refine ⟨fun a b => ?_⟩
  induction a using QuotientAddGroup.induction_on with
  | H z₁ =>
    induction b using QuotientAddGroup.induction_on with
    | H z₂ =>
      have hzero : ∀ z : ExtCocycles R (R ⧸ I) M P 0, z = 0 := by
        intro z
        apply Subtype.ext
        ext x
        apply hreg
        have hz : z.1.comp (P.d 0) = 0 := z.2
        have hd := LinearMap.congr_fun hz (h 0 x)
        change z.1 (P.d 0 (h 0 x)) = 0 at hd
        rw [hh0 x, map_smul] at hd
        exact hd
      rw [hzero z₁, hzero z₂]

private lemma ext_succ_subsingleton_of_central_reg (I : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M]
    (c : R) (hcI : c ∈ I) (hc : ∀ r : R, r * c = c * r) (hreg : IsRegularOn R M c)
    (P : LeftProjRes R (R ⧸ I)) (k : ℕ)
    (hk : Subsingleton (ExtGroup R (R ⧸ I)
      (M ⧸ Submodule.span R {m : M | ∃ m' : M, m = c • m'}) P k)) :
    Subsingleton (ExtGroup R (R ⧸ I) M P (k + 1)) := by
  let cM := Submodule.span R {m : M | ∃ m' : M, m = c • m'}
  let π : M →ₗ[R] M ⧸ cM := Submodule.mkQ cM
  obtain ⟨h, _, hhs⟩ := central_null_homotopy I c hcI hc P
  have hreg_inj : ∀ {m₁ m₂ : M}, c • m₁ = c • m₂ → m₁ = m₂ := fun {m₁ m₂} hEq =>
    sub_eq_zero.mp (hreg (m₁ - m₂) (by rw [smul_sub, hEq, sub_self]))
  have hlift_c : ∀ (Q : Type) [AddCommGroup Q] [Module R Q] (g : Q →ₗ[R] M),
      (∀ q, π (g q) = 0) → ∃ u : Q →ₗ[R] M, ∀ q, c • u q = g q := by
    intro Q _ _ g hg
    have hex : ∀ q, ∃ m : M, c • m = g q := by
      intro q
      have hmem : g q ∈ cM := (Submodule.Quotient.mk_eq_zero cM).mp (hg q)
      dsimp only [cM] at hmem
      rw [span_central_eq_range c hc M] at hmem
      exact hmem
    refine ⟨{
      toFun := fun q => Classical.choose (hex q)
      map_add' := fun q₁ q₂ => by
        apply hreg_inj
        rw [smul_add, Classical.choose_spec (hex (q₁ + q₂)),
          Classical.choose_spec (hex q₁), Classical.choose_spec (hex q₂), map_add]
      map_smul' := fun r q => by
        apply hreg_inj
        change c • Classical.choose (hex (r • q)) = c • (r • Classical.choose (hex q))
        rw [Classical.choose_spec (hex (r • q)), smul_smul, ← hc r, ← smul_smul,
          Classical.choose_spec (hex q), map_smul]
    }, fun q => Classical.choose_spec (hex q)⟩
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ a : ExtGroup R (R ⧸ I) M P (k + 1), a = 0 := by
    intro a
    induction a using QuotientAddGroup.induction_on with
    | H z =>
      apply (QuotientAddGroup.eq_zero_iff z).mpr
      change z.1 ∈ ExtCoboundaries R (R ⧸ I) M P (k + 1)
      let f : P.obj k →ₗ[R] M := z.1.comp (h k)
      have hf_d : ∀ x : P.obj (k + 1), f (P.d k x) = c • z.1 x := by
        intro x
        have hz : z.1.comp (P.d (k + 1)) = 0 := z.2
        have hd := LinearMap.congr_fun hz (h (k + 1) x)
        change z.1 (P.d (k + 1) (h (k + 1) x)) = 0 at hd
        have hs := congr_arg z.1 (hhs k x)
        rw [map_add, map_smul, hd, zero_add] at hs
        exact hs
      have hπf_cyc : π.comp f ∈ ExtCocycles R (R ⧸ I) (M ⧸ cM) P k := by
        change (π.comp f).comp (P.d k) = 0
        ext x
        change π (f (P.d k x)) = 0
        rw [hf_d x]
        exact (Submodule.Quotient.mk_eq_zero cM).mpr (Submodule.subset_span ⟨z.1 x, rfl⟩)
      have hπf_cob : π.comp f ∈ ExtCoboundaries R (R ⧸ I) (M ⧸ cM) P k := by
        have hq : (QuotientAddGroup.mk (⟨π.comp f, hπf_cyc⟩ :
            ExtCocycles R (R ⧸ I) (M ⧸ cM) P k) :
            ExtGroup R (R ⧸ I) (M ⧸ cM) P k) = 0 := @Subsingleton.elim _ hk _ _
        exact (QuotientAddGroup.eq_zero_iff
          (⟨π.comp f, hπf_cyc⟩ : ExtCocycles R (R ⧸ I) (M ⧸ cM) P k)).mp hq
      cases k with
      | zero =>
        have hπf0 : π.comp f = 0 := hπf_cob
        obtain ⟨u, hu⟩ := hlift_c (P.obj 0) f (fun q => LinearMap.congr_fun hπf0 q)
        refine ⟨u, ?_⟩
        ext x
        apply hreg_inj
        change c • u (P.d 0 x) = c • z.1 x
        rw [hu (P.d 0 x), hf_d x]
      | succ j =>
        rcases hπf_cob with ⟨gbar, hgbar⟩
        obtain ⟨g, hg⟩ := Module.projective_lifting_property π gbar (Submodule.mkQ_surjective cM)
        have hπdiff : ∀ q, π ((f - g.comp (P.d j)) q) = 0 := by
          intro q
          change π (f q - g (P.d j q)) = 0
          rw [map_sub]
          have h1 := LinearMap.congr_fun hg (P.d j q)
          have h2 := LinearMap.congr_fun hgbar q
          change π (g (P.d j q)) = gbar (P.d j q) at h1
          change gbar (P.d j q) = π (f q) at h2
          rw [h1, h2, sub_self]
        obtain ⟨u, hu⟩ := hlift_c (P.obj (j + 1)) (f - g.comp (P.d j)) hπdiff
        refine ⟨u, ?_⟩
        ext x
        apply hreg_inj
        change c • u (P.d (j + 1) x) = c • z.1 x
        rw [hu (P.d (j + 1) x)]
        change f (P.d (j + 1) x) - g (P.d j (P.d (j + 1) x)) = c • z.1 x
        rw [P.d_comp_d j x, map_zero, sub_zero, hf_d x]
  rw [hzero a, hzero b]

private lemma ext_vanishes_of_central_reg_seq (I : Ideal R) :
    ∀ (cs : List R) (M : Type) [AddCommGroup M] [Module R M],
      IsCentralRegularSeq R I M cs →
      ∀ (P : LeftProjRes R (R ⧸ I)) (i : ℕ), i < cs.length →
        Subsingleton (ExtGroup R (R ⧸ I) M P i)
  | [], _, _, _, _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | c :: cs, M, _, _, ⟨hcI, hc, hreg, hrest⟩, P, i, hi => by
    cases i with
    | zero => exact ext_zero_subsingleton_of_central_reg I M c hcI hc hreg P
    | succ k =>
      have hk : k < cs.length := Nat.lt_of_succ_lt_succ hi
      have hIH := ext_vanishes_of_central_reg_seq I cs
        (M ⧸ Submodule.span R {m : M | ∃ m' : M, m = c • m'}) hrest P k hk
      exact ext_succ_subsingleton_of_central_reg I M c hcI hc hreg P k hIH

end CentralRegular

/-! ### Section 3: Explicit Free Algebra Computations on `R = FreeAlgebra ℚ (Fin 2)` -/

section FreeAlgebraCounterexample

open scoped Classical

private abbrev R2 : Type := FreeAlgebra ℚ (Fin 2)
private abbrev x2 : R2 := FreeAlgebra.ι ℚ 0
private abbrev y2 : R2 := FreeAlgebra.ι ℚ 1
private abbrev I2 : Ideal R2 := Ideal.span ({x2, y2} : Set R2)
private abbrev Ix : Ideal R2 := Ideal.span ({x2} : Set R2)
private abbrev M2 : Type := R2 ⧸ Ix

private noncomputable abbrev eMA : R2 ≃ₐ[ℚ] MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

private noncomputable def augAlg : R2 →ₐ[ℚ] ℚ :=
  FreeAlgebra.lift ℚ (fun _ : Fin 2 => (0 : ℚ))

private lemma augAlg_x2 : augAlg x2 = 0 := by
  simp [augAlg, x2]

private lemma augAlg_y2 : augAlg y2 = 0 := by
  simp [augAlg, y2]

private lemma augAlg_eq_zero_of_mem_I2 {r : R2} (hr : r ∈ I2) : augAlg r = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · intro a ha
    rcases ha with rfl | rfl
    · exact augAlg_x2
    · exact augAlg_y2
  · exact map_zero augAlg
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro s a _ ha; change augAlg (s * a) = 0; rw [map_mul, ha, mul_zero]

private lemma augAlg_eq_zero_of_mem_Ix {r : R2} (hr : r ∈ Ix) : augAlg r = 0 :=
  augAlg_eq_zero_of_mem_I2 (Ideal.span_mono (by intro a ha; exact Or.inl ha) hr)

private lemma eMA_ι (i : Fin 2) :
    eMA (FreeAlgebra.ι ℚ i) = MonoidAlgebra.single (FreeMonoid.of i) (1 : ℚ) := by
  simp [eMA, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

private lemma coeff_mul_single (f : MonoidAlgebra ℚ (FreeMonoid (Fin 2)))
    (a w : FreeMonoid (Fin 2)) :
    (f * MonoidAlgebra.single a (1 : ℚ)).coeff w =
      ∑ u ∈ f.coeff.support, if u * a = w then f.coeff u else 0 := by
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum]
  simp only [Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.support_single a one_ne_zero,
    Finset.sum_singleton, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    ite_true, mul_one]

private lemma coeff_single_mul (a : FreeMonoid (Fin 2))
    (f : MonoidAlgebra ℚ (FreeMonoid (Fin 2))) (w : FreeMonoid (Fin 2)) :
    (MonoidAlgebra.single a (1 : ℚ) * f).coeff w =
      ∑ u ∈ f.coeff.support, if a * u = w then f.coeff u else 0 := by
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), MonoidAlgebra.coeff_finsuppSum]
  simp only [Finsupp.sum, MonoidAlgebra.coeff_single, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply, one_mul]

private lemma eMA_mul_ι_append (r : R2) (i : Fin 2) (u : FreeMonoid (Fin 2)) :
    (eMA (r * FreeAlgebra.ι ℚ i)).coeff (u * FreeMonoid.of i) = (eMA r).coeff u := by
  rw [map_mul eMA, eMA_ι, coeff_mul_single]
  have hiff : ∀ v : FreeMonoid (Fin 2), v * FreeMonoid.of i = u * FreeMonoid.of i ↔ v = u := by
    intro v
    change FreeMonoid.toList v ++ [i] = FreeMonoid.toList u ++ [i] ↔ v = u
    exact ⟨fun h => (List.append_inj h (by have hl := congr_arg List.length h; simp at hl; exact hl)).1, fun h => by rw [h]⟩
  simp only [hiff, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
  split_ifs with h
  · exact h.symm
  · rfl

private lemma eMA_mul_ι_ne_last (r : R2) (i j : Fin 2) (hij : i ≠ j)
    (u : FreeMonoid (Fin 2)) :
    (eMA (r * FreeAlgebra.ι ℚ i)).coeff (u * FreeMonoid.of j) = 0 := by
  rw [map_mul eMA, eMA_ι, coeff_mul_single]
  apply Finset.sum_eq_zero
  intro v _
  rw [if_neg]
  intro h
  have hlist : FreeMonoid.toList v ++ [i] = FreeMonoid.toList u ++ [j] := h
  have hlast := congr_arg List.getLast? hlist
  simp at hlast
  exact hij hlast

private lemma eMA_mul_ι_one (r : R2) (i : Fin 2) :
    (eMA (r * FreeAlgebra.ι ℚ i)).coeff 1 = 0 := by
  rw [map_mul eMA, eMA_ι, coeff_mul_single]
  apply Finset.sum_eq_zero
  intro v _
  rw [if_neg]
  intro h
  exact List.append_ne_nil_of_right_ne_nil (FreeMonoid.toList v) (List.cons_ne_nil i []) h

private lemma eMA_ι_mul_cons (i : Fin 2) (r : R2) (u : FreeMonoid (Fin 2)) :
    (eMA (FreeAlgebra.ι ℚ i * r)).coeff (FreeMonoid.of i * u) = (eMA r).coeff u := by
  rw [map_mul eMA, eMA_ι, coeff_single_mul]
  have hiff : ∀ v : FreeMonoid (Fin 2), FreeMonoid.of i * v = FreeMonoid.of i * u ↔ v = u := by
    intro v
    change i :: FreeMonoid.toList v = i :: FreeMonoid.toList u ↔ v = u
    simp
  simp only [hiff, Finset.sum_ite_eq', Finsupp.mem_support_iff, ite_not]
  split_ifs with h
  · exact h.symm
  · rfl

private lemma eMA_ι_mul_ne_head (i j : Fin 2) (hij : i ≠ j) (r : R2)
    (u : FreeMonoid (Fin 2)) :
    (eMA (FreeAlgebra.ι ℚ i * r)).coeff (FreeMonoid.of j * u) = 0 := by
  rw [map_mul eMA, eMA_ι, coeff_single_mul]
  apply Finset.sum_eq_zero
  intro v _
  rw [if_neg]
  intro h
  have hhead : i :: FreeMonoid.toList v = j :: FreeMonoid.toList u := h
  exact hij (List.cons.inj hhead).1

private lemma x2_ne_zero : x2 ≠ 0 := by
  intro h
  have h1 := congr_arg (fun a => (eMA a).coeff (FreeMonoid.of (0 : Fin 2))) h
  rw [eMA_ι 0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

private lemma x2_regular : IsRegularOn R2 R2 x2 := by
  intro r hr
  change x2 * r = 0 at hr
  rcases mul_eq_zero.mp hr with hx | hr0
  · exact (x2_ne_zero hx).elim
  · exact hr0

private lemma x2_right_not_left_submodule : ∃ t : R2, ¬ ∃ u : R2, y2 * (x2 * t) = x2 * u := by
  refine ⟨1, ?_⟩
  rintro ⟨u, hu⟩
  rw [mul_one] at hu
  have h1 := congr_arg (fun a => (eMA a).coeff (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of (0 : Fin 2))) hu
  rw [eMA_ι_mul_cons 1 x2 (FreeMonoid.of 0),
    eMA_ι_mul_ne_head 0 1 (by decide) u (FreeMonoid.of 0),
    eMA_ι 0, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

private lemma mul_x2_add_mul_y2_eq_zero {r₁ r₂ : R2} (h : r₁ * x2 + r₂ * y2 = 0) :
    r₁ = 0 ∧ r₂ = 0 := by
  constructor
  · apply eMA.injective
    apply MonoidAlgebra.coeff_injective
    ext u
    have h0 := congr_arg (fun a => (eMA a).coeff (u * FreeMonoid.of (0 : Fin 2))) h
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_zero, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, eMA_mul_ι_append r₁ 0 u, eMA_mul_ι_ne_last r₂ 1 0 (by decide) u,
      add_zero] at h0
    simpa using h0
  · apply eMA.injective
    apply MonoidAlgebra.coeff_injective
    ext u
    have h1 := congr_arg (fun a => (eMA a).coeff (u * FreeMonoid.of (1 : Fin 2))) h
    rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, map_zero, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, eMA_mul_ι_ne_last r₁ 0 1 (by decide) u, eMA_mul_ι_append r₂ 1 u,
      zero_add] at h1
    simpa using h1

private lemma mem_Ix_iff (r : R2) :
    r ∈ Ix ↔ ∀ w : FreeMonoid (Fin 2), (eMA r).coeff w ≠ 0 →
      (FreeMonoid.toList w).getLast? = some 0 := by
  constructor
  · intro hr
    rw [Submodule.mem_span_singleton] at hr
    rcases hr with ⟨s, rfl⟩
    intro w hw
    change (eMA (s * x2)).coeff w ≠ 0 at hw
    by_cases hw0 : FreeMonoid.toList w = []
    · exfalso
      apply hw
      have hw1 : w = 1 := hw0
      rw [hw1]
      exact eMA_mul_ι_one s 0
    · let u := (FreeMonoid.toList w).dropLast
      let a := (FreeMonoid.toList w).getLast hw0
      have hua : u ++ [a] = FreeMonoid.toList w := List.dropLast_append_getLast hw0
      have hwa : w = FreeMonoid.toList.symm u * FreeMonoid.of a := hua.symm
      rw [hwa] at hw ⊢
      by_cases ha : a = 0
      · rw [ha]; change (u ++ [0]).getLast? = some 0; exact List.getLast?_concat
      · exfalso
        exact hw (eMA_mul_ι_ne_last s 0 a (Ne.symm ha) (FreeMonoid.toList.symm u))
  · intro hw
    rw [Submodule.mem_span_singleton]
    let sMA : MonoidAlgebra ℚ (FreeMonoid (Fin 2)) :=
      (eMA r).coeff.sum (fun w c => MonoidAlgebra.single (FreeMonoid.toList.symm (FreeMonoid.toList w).dropLast) c)
    refine ⟨eMA.symm sMA, ?_⟩
    change eMA.symm sMA * x2 = r
    apply eMA.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, eMA_ι 0]
    dsimp only [sMA]
    rw [Finsupp.sum_mul]
    have hsum : eMA r = (eMA r).coeff.sum (fun u c => MonoidAlgebra.single u c) := by
      apply MonoidAlgebra.coeff_injective
      rw [MonoidAlgebra.coeff_finsuppSum]
      conv_lhs => rw [← Finsupp.sum_single (eMA r).coeff]
      rfl
    conv_rhs => rw [hsum]
    refine Finsupp.sum_congr (fun u hu => ?_)
    rw [MonoidAlgebra.single_mul_single, mul_one]
    have hlast : (FreeMonoid.toList u).getLast? = some 0 :=
      hw u (Finsupp.mem_support_iff.mp hu)
    have hne : FreeMonoid.toList u ≠ [] := by
      intro hnil; simp [hnil] at hlast
    have hrec : FreeMonoid.toList.symm (FreeMonoid.toList u).dropLast * FreeMonoid.of (0 : Fin 2) = u := by
      change (FreeMonoid.toList u).dropLast ++ [0] = FreeMonoid.toList u
      have h := List.dropLast_append_getLast hne
      have hget : (FreeMonoid.toList u).getLast hne = 0 := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      simpa [hget] using h
    rw [hrec]

private lemma y2_regular_mod_Ix (r : R2) (hr : y2 * r ∈ Ix) : r ∈ Ix := by
  rw [mem_Ix_iff] at hr ⊢
  intro w hw
  have h1w : (eMA (y2 * r)).coeff (FreeMonoid.of (1 : Fin 2) * w) ≠ 0 := by
    rw [eMA_ι_mul_cons 1 r w]
    exact hw
  have hlast := hr (FreeMonoid.of 1 * w) h1w
  cases hw_list : FreeMonoid.toList w with
  | nil =>
    have h1 : FreeMonoid.toList (FreeMonoid.of (1 : Fin 2) * w) = [1] := by
      change 1 :: FreeMonoid.toList w = [1]
      rw [hw_list]
    rw [h1] at hlast
    simp at hlast
  | cons a ws =>
    have h1 : FreeMonoid.toList (FreeMonoid.of (1 : Fin 2) * w) = 1 :: a :: ws := by
      change 1 :: FreeMonoid.toList w = 1 :: a :: ws
      rw [hw_list]
    rw [h1] at hlast
    simpa using hlast

private lemma mem_leftSpanMul_x2_iff (r : R2) :
    r ∈ leftSpanMul R2 R2 [x2] ↔
      ∀ w : FreeMonoid (Fin 2), (eMA r).coeff w ≠ 0 → (0 : Fin 2) ∈ FreeMonoid.toList w := by
  constructor
  · intro hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro m ⟨a, ha, t, rfl⟩ w hw
      simp only [List.mem_singleton] at ha
      subst ha
      change (eMA (x2 * t)).coeff w ≠ 0 at hw
      cases hw_list : FreeMonoid.toList w with
      | nil =>
        exfalso
        apply hw
        rw [map_mul eMA, eMA_ι 0, coeff_single_mul]
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        intro h
        have hnil : (0 : Fin 2) :: FreeMonoid.toList v = [] := by
          have := congr_arg FreeMonoid.toList h
          simp [hw_list] at this
        exact List.cons_ne_nil _ _ hnil
      | cons b ws =>
        by_cases hb : b = 0
        · subst hb; exact List.mem_cons_self
        · exfalso
          apply hw
          have hwb : w = FreeMonoid.of b * FreeMonoid.toList.symm ws := hw_list
          rw [hwb]
          exact eMA_ι_mul_ne_head 0 b (Ne.symm hb) t (FreeMonoid.toList.symm ws)
    · intro w hw; simp at hw
    · intro a b _ _ ha hb w hw
      rw [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
      by_cases h1 : (eMA a).coeff w = 0
      · rw [h1, zero_add] at hw; exact hb w hw
      · exact ha w h1
    · intro s a _ ha w hw
      change (eMA (s * a)).coeff w ≠ 0 at hw
      have hsupp : w ∈ (eMA s * eMA a).coeff.support := by
        rw [← map_mul, Finsupp.mem_support_iff]
        exact hw
      have hsub := MonoidAlgebra.support_coeff_mul_subset (eMA s) (eMA a) hsupp
      rcases Finset.mem_mul.mp hsub with ⟨u, _, v, hv, rfl⟩
      have h0v : (0 : Fin 2) ∈ FreeMonoid.toList v := ha v (Finsupp.mem_support_iff.mp hv)
      exact List.mem_append_right (FreeMonoid.toList u) h0v
  · intro hw
    have hr_eq : r = (eMA r).coeff.sum (fun w c => eMA.symm (MonoidAlgebra.single w c)) := by
      apply eMA.injective
      apply MonoidAlgebra.coeff_injective
      rw [map_finsuppSum, MonoidAlgebra.coeff_finsuppSum]
      conv_lhs => rw [← Finsupp.sum_single (eMA r).coeff]
      refine Finsupp.sum_congr (fun u _ => ?_)
      rw [AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_single]
    rw [hr_eq]
    refine Submodule.sum_mem _ (fun w hws => ?_)
    have h0w : (0 : Fin 2) ∈ FreeMonoid.toList w := hw w (Finsupp.mem_support_iff.mp hws)
    obtain ⟨u, v, huv⟩ := List.mem_iff_append.mp h0w
    have hdecomp : eMA.symm (MonoidAlgebra.single w ((eMA r).coeff w)) =
        eMA.symm (MonoidAlgebra.single (FreeMonoid.toList.symm u) ((eMA r).coeff w)) *
          (x2 * eMA.symm (MonoidAlgebra.single (FreeMonoid.toList.symm v) (1 : ℚ))) := by
      apply eMA.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        AlgEquiv.apply_symm_apply, eMA_ι 0, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, mul_one, mul_one]
      have hmul : FreeMonoid.toList.symm u * (FreeMonoid.of (0 : Fin 2) * FreeMonoid.toList.symm v) = w := by
        change u ++ (0 :: v) = FreeMonoid.toList w
        exact huv.symm
      rw [hmul]
    dsimp only
    rw [hdecomp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x2, List.mem_cons_self, _, rfl⟩)

private lemma naive_regular_xy : IsNaiveRegularSeq R2 R2 [x2, y2] := by
  constructor
  · intro i hi m hm
    have hi2 : i < 2 := hi
    interval_cases i
    · have h0 : leftSpanMul R2 R2 ([x2, y2].take 0) = ⊥ := by
        simp [leftSpanMul]
      rw [h0, Submodule.mem_bot] at hm ⊢
      exact x2_regular m hm
    · change y2 * m ∈ leftSpanMul R2 R2 [x2] at hm
      change m ∈ leftSpanMul R2 R2 [x2]
      rw [mem_leftSpanMul_x2_iff] at hm ⊢
      intro w hw
      have h1w : (eMA (y2 * m)).coeff (FreeMonoid.of (1 : Fin 2) * w) ≠ 0 := by
        rw [eMA_ι_mul_cons 1 m w]
        exact hw
      have hmem := hm (FreeMonoid.of (1 : Fin 2) * w) h1w
      change (0 : Fin 2) ∈ (1 : Fin 2) :: FreeMonoid.toList w at hmem
      rcases List.mem_cons.mp hmem with h01 | h0w
      · exact absurd h01 (by decide)
      · exact h0w
  · intro htop
    have h1 : (1 : R2) ∈ leftSpanMul R2 R2 [x2, y2] := by rw [htop]; trivial
    have haug : ∀ r ∈ leftSpanMul R2 R2 [x2, y2], augAlg r = 0 := by
      intro r hr
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · rintro m ⟨a, ha, t, rfl⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · change augAlg (x2 * t) = 0; rw [map_mul, augAlg_x2, zero_mul]
        · rcases List.mem_singleton.mp ha' with rfl
          change augAlg (y2 * t) = 0; rw [map_mul, augAlg_y2, zero_mul]
      · exact map_zero augAlg
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro s a _ ha; change augAlg (s * a) = 0; rw [map_mul, ha, mul_zero]
    have hzero := haug 1 h1
    rw [map_one] at hzero
    exact one_ne_zero hzero

/-! ### Section 4: Explicit Projective Resolutions and Exact Ext / pdim Computations -/

private noncomputable def resI2 : LeftProjRes R2 (R2 ⧸ I2) where
  obj
    | 0 => R2
    | 1 => R2 × R2
    | _ + 2 => PUnit
  instAddCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instModule
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instProjective
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  d
    | 0 =>
      { toFun := fun p => p.1 * x2 + p.2 * y2
        map_add' := fun p q => by simp [add_mul]; abel
        map_smul' := fun r p => by simp [mul_add, mul_assoc] }
    | _ + 1 => 0
  ε := Submodule.mkQ I2
  ε_surj := Submodule.mkQ_surjective I2
  ε_comp_d := fun p => by
    change Submodule.Quotient.mk (p.1 * x2 + p.2 * y2) = (0 : R2 ⧸ I2)
    rw [Submodule.Quotient.mk_eq_zero]
    exact I2.add_mem (I2.smul_mem p.1 (Ideal.subset_span (Or.inl rfl)))
      (I2.smul_mem p.2 (Ideal.subset_span (Or.inr rfl)))
  exact_zero := fun r hr => by
    have hmem : r ∈ I2 := (Submodule.Quotient.mk_eq_zero I2).mp hr
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨a, b, hab⟩
    exact ⟨(a, b), hab⟩
  d_comp_d
    | 0, _ => by simp
    | _ + 1, _ => rfl
  exact_succ
    | 0, p, hp => by
      obtain ⟨h1, h2⟩ := mul_x2_add_mul_y2_eq_zero hp
      refine ⟨PUnit.unit, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    | _ + 1, _, _ => ⟨PUnit.unit, rfl⟩

private lemma ext0_R2_subsingleton : Subsingleton (ExtGroup R2 (R2 ⧸ I2) R2 resI2 0) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ z : ExtCocycles R2 (R2 ⧸ I2) R2 resI2 0, z = 0 := by
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro r
    let f : R2 →ₗ[R2] R2 := z.1
    let r' : R2 := r
    change f r' = 0
    have hz : z.1.comp (resI2.d 0) = 0 := z.2
    have hx : f x2 = 0 := by
      have h0 := LinearMap.congr_fun hz (1, 0)
      have hd : resI2.d 0 (1, 0) = (x2 : R2) := by
        change (1 : R2) * x2 + 0 * y2 = x2
        rw [one_mul, zero_mul, add_zero]
      change f (resI2.d 0 (1, 0)) = 0 at h0
      rw [hd] at h0
      exact h0
    have hfx : x2 * f 1 = 0 := by
      have h1 : f (x2 • (1 : R2)) = x2 • f 1 := map_smul f x2 (1 : R2)
      change x2 • f 1 = 0
      rw [← h1]
      simpa using hx
    have h1 : f 1 = 0 := x2_regular (f 1) hfx
    have hr : f r' = r' * f 1 := by
      have hsm := map_smul f r' (1 : R2)
      change f (r' * 1) = r' * f 1 at hsm
      simpa using hsm
    rw [hr, h1, mul_zero]
  induction a using QuotientAddGroup.induction_on with
  | H z₁ =>
    induction b using QuotientAddGroup.induction_on with
    | H z₂ => rw [hzero z₁, hzero z₂]

private lemma ext1_R2_nontrivial : Nontrivial (ExtGroup R2 (R2 ⧸ I2) R2 resI2 1) := by
  let z1 : resI2.obj 1 →ₗ[R2] R2 := LinearMap.fst R2 R2 R2
  have hz1 : z1 ∈ ExtCocycles R2 (R2 ⧸ I2) R2 resI2 1 := by
    change z1.comp (resI2.d 1) = 0
    apply LinearMap.ext
    intro u
    exact map_zero z1
  refine ⟨QuotientAddGroup.mk ⟨z1, hz1⟩, 0, ?_⟩
  intro h0
  have hcob : z1 ∈ ExtCoboundaries R2 (R2 ⧸ I2) R2 resI2 1 :=
    (QuotientAddGroup.eq_zero_iff (⟨z1, hz1⟩ : ExtCocycles R2 (R2 ⧸ I2) R2 resI2 1)).mp h0
  rcases hcob with ⟨g, hg⟩
  let g' : R2 →ₗ[R2] R2 := g
  have h1 : g' x2 = (1 : R2) := by
    have h0 := LinearMap.congr_fun hg (1, 0)
    have hd : resI2.d 0 (1, 0) = (x2 : R2) := by
      change (1 : R2) * x2 + 0 * y2 = x2
      rw [one_mul, zero_mul, add_zero]
    change g' (resI2.d 0 (1, 0)) = (1 : R2) at h0
    rw [hd] at h0
    exact h0
  have hgx : g' x2 = x2 * g' 1 := by
    have hsm := map_smul g' x2 (1 : R2)
    change g' (x2 * 1) = x2 * g' 1 at hsm
    simpa using hsm
  rw [hgx] at h1
  have haug := congr_arg augAlg h1
  rw [map_mul, augAlg_x2, zero_mul, map_one] at haug
  exact zero_ne_one haug

private lemma ext0_M2_subsingleton : Subsingleton (ExtGroup R2 (R2 ⧸ I2) M2 resI2 0) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ z : ExtCocycles R2 (R2 ⧸ I2) M2 resI2 0, z = 0 := by
    intro z
    apply Subtype.ext
    apply LinearMap.ext
    intro r
    let f : R2 →ₗ[R2] M2 := z.1
    let r' : R2 := r
    change f r' = 0
    have hz : z.1.comp (resI2.d 0) = 0 := z.2
    have hy : f y2 = 0 := by
      have h0 := LinearMap.congr_fun hz (0, 1)
      have hd : resI2.d 0 (0, 1) = (y2 : R2) := by
        change (0 : R2) * x2 + 1 * y2 = y2
        rw [zero_mul, one_mul, zero_add]
      change f (resI2.d 0 (0, 1)) = 0 at h0
      rw [hd] at h0
      exact h0
    obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective Ix (f 1)
    have hym : y2 * m ∈ Ix := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have h1 : y2 • f 1 = 0 := by
        have hsm := map_smul f y2 (1 : R2)
        rw [← hsm]
        simpa using hy
      rw [← hm] at h1
      exact h1
    have hmIx : m ∈ Ix := y2_regular_mod_Ix m hym
    have hz1 : f 1 = 0 := by
      rw [← hm, Submodule.Quotient.mk_eq_zero]
      exact hmIx
    have hr : f r' = r' • f 1 := by
      have hsm := map_smul f r' (1 : R2)
      change f (r' * 1) = r' • f 1 at hsm
      simpa using hsm
    rw [hr, hz1, smul_zero]
  induction a using QuotientAddGroup.induction_on with
  | H z₁ =>
    induction b using QuotientAddGroup.induction_on with
    | H z₂ => rw [hzero z₁, hzero z₂]

private lemma ext1_M2_nontrivial : Nontrivial (ExtGroup R2 (R2 ⧸ I2) M2 resI2 1) := by
  let z1 : resI2.obj 1 →ₗ[R2] M2 := (Submodule.mkQ Ix).comp (LinearMap.fst R2 R2 R2)
  have hz1 : z1 ∈ ExtCocycles R2 (R2 ⧸ I2) M2 resI2 1 := by
    change z1.comp (resI2.d 1) = 0
    apply LinearMap.ext
    intro u
    exact map_zero z1
  refine ⟨QuotientAddGroup.mk ⟨z1, hz1⟩, 0, ?_⟩
  intro h0
  have hcob : z1 ∈ ExtCoboundaries R2 (R2 ⧸ I2) M2 resI2 1 :=
    (QuotientAddGroup.eq_zero_iff (⟨z1, hz1⟩ : ExtCocycles R2 (R2 ⧸ I2) M2 resI2 1)).mp h0
  rcases hcob with ⟨g, hg⟩
  let g' : R2 →ₗ[R2] M2 := g
  have h1 : g' x2 = Submodule.Quotient.mk (1 : R2) := by
    have h0 := LinearMap.congr_fun hg (1, 0)
    have hd : resI2.d 0 (1, 0) = (x2 : R2) := by
      change (1 : R2) * x2 + 0 * y2 = x2
      rw [one_mul, zero_mul, add_zero]
    change g' (resI2.d 0 (1, 0)) = Submodule.Quotient.mk (1 : R2) at h0
    rw [hd] at h0
    exact h0
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective Ix (g' 1)
  have hgx : g' x2 = Submodule.Quotient.mk (x2 * r) := by
    have hsm := map_smul g' x2 (1 : R2)
    rw [← hr] at hsm
    change g' (x2 * 1) = Submodule.Quotient.mk (x2 * r) at hsm
    simpa using hsm
  rw [hgx] at h1
  have hdiff : x2 * r - 1 ∈ Ix := (Submodule.Quotient.eq Ix).mp h1
  have haug := augAlg_eq_zero_of_mem_Ix hdiff
  rw [map_sub, map_mul, augAlg_x2, zero_mul, map_one, zero_sub, neg_eq_zero] at haug
  exact one_ne_zero haug

private lemma not_projective_M2 : ¬ Module.Projective R2 M2 := by
  intro hproj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (Submodule.mkQ Ix)
    (LinearMap.id : M2 →ₗ[R2] M2) (Submodule.mkQ_surjective Ix)
  let a : R2 := s (Submodule.Quotient.mk (1 : R2))
  have hxa : x2 * a = 0 := by
    change x2 • s (Submodule.Quotient.mk (1 : R2)) = 0
    rw [← map_smul]
    have hmk : x2 • (Submodule.Quotient.mk (1 : R2) : M2) = 0 := by
      change Submodule.Quotient.mk (x2 * 1) = (0 : M2)
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      exact Ideal.subset_span rfl
    rw [hmk, map_zero]
  have ha0 : a = 0 := x2_regular a hxa
  have h1 := LinearMap.congr_fun hs (Submodule.Quotient.mk (1 : R2))
  change Submodule.Quotient.mk a = Submodule.Quotient.mk (1 : R2) at h1
  rw [ha0] at h1
  have h1Ix : (1 : R2) ∈ Ix := by
    have h01 : (0 : R2) - 1 ∈ Ix := (Submodule.Quotient.eq Ix).mp h1
    simpa using Ix.neg_mem h01
  have haug := augAlg_eq_zero_of_mem_Ix h1Ix
  rw [map_one] at haug
  exact one_ne_zero haug

private noncomputable def resM2 : LeftProjRes R2 M2 where
  obj
    | 0 => R2
    | 1 => R2
    | _ + 2 => PUnit
  instAddCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instModule
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  instProjective
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  d
    | 0 =>
      { toFun := fun r => r * x2
        map_add' := fun r₁ r₂ => add_mul r₁ r₂ x2
        map_smul' := fun s r => by simp [mul_assoc] }
    | _ + 1 => 0
  ε := Submodule.mkQ Ix
  ε_surj := Submodule.mkQ_surjective Ix
  ε_comp_d := fun r => by
    change Submodule.Quotient.mk (r * x2) = (0 : M2)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Ix.smul_mem r (Ideal.subset_span rfl)
  exact_zero := fun r hr => by
    have hmem : r ∈ Ix := (Submodule.Quotient.mk_eq_zero Ix).mp hr
    rw [Submodule.mem_span_singleton] at hmem
    exact hmem
  d_comp_d
    | 0, _ => by simp
    | _ + 1, _ => rfl
  exact_succ
    | 0, r, hr => by
      change r * x2 = 0 at hr
      rcases mul_eq_zero.mp hr with rfl | hx
      · exact ⟨PUnit.unit, rfl⟩
      · exact (x2_ne_zero hx).elim
    | _ + 1, _, _ => ⟨PUnit.unit, rfl⟩

end FreeAlgebraCounterexample

end OMA.P_mo_118549

/-! ### Section 5: Main Theorem Assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_118549.main := by
  open OMA.S_mo_118549 OMA.P_mo_118549 in
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1(a): Resolution-independence of Ext
    intro R _ A M _ _ _ _ P₁ P₂ n
    exact ⟨extEquiv P₁ P₂ n⟩
  · -- Part 1(b): Central regular sequences force Ext vanishing
    intro R _ I M _ _ cs hcs P i hi
    exact ext_vanishes_of_central_reg_seq I cs M hcs P i hi
  · -- Part 2 & Part 3: FreeAlgebra ℚ (Fin 2) counterexamples
    refine ⟨x2_regular, x2_right_not_left_submodule, naive_regular_xy, ?_,
      not_projective_M2, ?_, ?_⟩
    · intro P
      exact ⟨@Equiv.subsingleton _ _ (extEquiv P resI2 0).toEquiv ext0_R2_subsingleton,
        @Equiv.nontrivial _ _ (extEquiv P resI2 1).toEquiv ext1_R2_nontrivial⟩
    · refine ⟨resM2, fun k hk => ?_⟩
      cases k with
      | zero => omega
      | succ k =>
        cases k with
        | zero => omega
        | succ _ =>
          change Subsingleton PUnit
          infer_instance
    · intro P
      exact ⟨@Equiv.subsingleton _ _ (extEquiv P resI2 0).toEquiv ext0_M2_subsingleton,
        @Equiv.nontrivial _ _ (extEquiv P resI2 1).toEquiv ext1_M2_nontrivial⟩
