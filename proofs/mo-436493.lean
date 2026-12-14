import OMAStatements.S_mo_436493

namespace OMA.P_mo_436493

open OMA.S_mo_436493

universe u

section Helpers

variable {R : Type u} [CommRing R]

/-- View an element of (dualShift C n).X k as a linear functional C.X (n - k) -> R. -/
private def ev {C : Cochain R} {n k : ℤ} (α : (dualShift C n).X k) :
    C.X (n - k) →ₗ[R] R := α

private lemma ev_ext {C : Cochain R} {n k : ℤ} {α β : (dualShift C n).X k}
    (h : ∀ x, ev α x = ev β x) : α = β :=
  LinearMap.ext h

private lemma ev_add {C : Cochain R} {n k : ℤ} (α β : (dualShift C n).X k) (x : C.X (n - k)) :
    ev (α + β) x = ev α x + ev β x := rfl

private lemma ev_sub {C : Cochain R} {n k : ℤ} (α β : (dualShift C n).X k) (x : C.X (n - k)) :
    ev (α - β) x = ev α x - ev β x := rfl

private lemma ev_zero {C : Cochain R} {n k : ℤ} (x : C.X (n - k)) :
    ev (0 : (dualShift C n).X k) x = 0 := rfl

/-- Constructor for elements of (fib g).X k with exact type (fib g).X k. -/
private def fibMk {D C : Cochain R} {g : ChainMap D C} {k : ℤ}
    (x : D.X k) (y : C.X (k - 1)) : (fib g).X k := (x, y)

private lemma fibMk_add {D C : Cochain R} {g : ChainMap D C} {k : ℤ}
    (x₁ x₂ : D.X k) (y₁ y₂ : C.X (k - 1)) :
    fibMk (g := g) (x₁ + x₂) (y₁ + y₂) = fibMk (g := g) x₁ y₁ + fibMk (g := g) x₂ y₂ := rfl

private lemma fibMk_smul {D C : Cochain R} {g : ChainMap D C} {k : ℤ}
    (r : R) (x : D.X k) (y : C.X (k - 1)) :
    fibMk (g := g) (r • x) (r • y) = r • fibMk (g := g) x y := rfl

private lemma fibMk_split {D C : Cochain R} {g : ChainMap D C} {k : ℤ}
    (q : (fib g).X k) :
    q = fibMk (g := g) q.1 0 + fibMk (g := g) 0 q.2 :=
  Prod.ext (add_zero q.1).symm (zero_add q.2).symm

private lemma degCast_d (C : Cochain R) {a b : ℤ} (h : a = b) (x : C.X a) :
    C.d b (degCast C h x) = degCast C (congrArg (· + 1) h) (C.d a x) := by
  subst h; rfl

private lemma degCast_trans (C : Cochain R) {a b c : ℤ} (h1 : a = b) (h2 : b = c) (x : C.X a) :
    degCast C h2 (degCast C h1 x) = degCast C (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma degCast_rfl (C : Cochain R) {a : ℤ} (h : a = a) (x : C.X a) :
    degCast C h x = x := rfl

private lemma degCast_chainMap {D C : Cochain R} (f : ChainMap D C) {a b : ℤ} (h : a = b)
    (x : D.X a) : f.f b (degCast D h x) = degCast C h (f.f a x) := by
  subst h; rfl

private lemma degCast_fib_fst {D C : Cochain R} (f : ChainMap D C) {a b : ℤ} (h : a = b)
    (p : (fib f).X a) : (degCast (fib f) h p).1 = degCast D h p.1 := by
  subst h; rfl

private lemma degCast_fib_snd {D C : Cochain R} (f : ChainMap D C) {a b : ℤ} (h : a = b)
    (p : (fib f).X a) : (degCast (fib f) h p).2 = degCast C (congrArg (· - 1) h) p.2 := by
  subst h; rfl

private lemma signInt_succ (k : ℤ) : signInt (k + 1) = -signInt k := by
  unfold signInt; split_ifs with h1 h2 h2 <;> omega

private lemma signInt_pred (k : ℤ) : signInt (k - 1) = -signInt k := by
  unfold signInt; split_ifs with h1 h2 h2 <;> omega

private lemma signInt_mul_self (k : ℤ) : signInt k * signInt k = 1 := by
  unfold signInt; split_ifs <;> decide

private lemma signInt_sq {M : Type u} [AddCommGroup M] (k : ℤ) (m : M) :
    signInt k • (signInt k • m) = m := by
  rw [← mul_zsmul, signInt_mul_self, one_zsmul]

private lemma eps_sign_sq (ε : ℤ) (hε : ε * ε = 1) (k : ℤ) :
    (ε * signInt k) * (ε * signInt k) = 1 := by
  calc (ε * signInt k) * (ε * signInt k) = (ε * ε) * (signInt k * signInt k) :=
        mul_mul_mul_comm ε (signInt k) ε (signInt k)
    _ = 1 * 1 := by rw [hε, signInt_mul_self]
    _ = 1 := one_mul 1

private lemma alg_key {G : Type u} [AddCommGroup G] (a b c d : G) :
    a + b - (c + d) = (a - c) + (b - d) := by
  rw [add_sub_add_comm]

private lemma alg_sub_cancel {G : Type u} [AddCommGroup G] (a b c : G) :
    a - b - (a - c - b) = c := by
  rw [sub_right_comm a c b, sub_sub_cancel]

private lemma alg_surj_cancel {G : Type u} [AddCommGroup G] (x y z w : G) :
    x - (y - z) + (w + y - z) = x + w := by
  simp only [sub_eq_add_neg, neg_add, neg_neg]
  calc x + (-y + z) + (w + y + -z) = x + w + (-y + y) + (z + -z) := by
        simp only [add_assoc, add_left_comm]
    _ = x + w := by rw [neg_add_cancel, add_neg_cancel, add_zero, add_zero]

private lemma alg_back_zero {G : Type u} [AddCommGroup G] (a b c : G) :
    (a - b) + c - a - c + b = 0 := by
  simp only [sub_eq_add_neg]
  calc a + -b + c + -a + -c + b = (a + -a) + (-b + b) + (c + -c) := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = 0 := by rw [add_neg_cancel, neg_add_cancel, add_neg_cancel, add_zero, add_zero]

private lemma alg_back_fin {G : Type u} [AddCommGroup G] (u₁ u₂ v₁ v₂ v₃ v₄ z : G)
    (h : z - u₁ - v₁ + v₂ = u₂ - v₃ + v₄) :
    u₁ + u₂ + (v₁ - v₂ - v₃ + v₄) = z := by
  have h1 : z = u₂ - v₃ + v₄ - v₂ + v₁ + u₁ := by
    rw [← h, add_sub_cancel_right, sub_add_cancel, sub_add_cancel]
  rw [h1]
  simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

private lemma alg_iso_inv {G : Type u} [AddCommGroup G] (a b c d : G) :
    a - (c + d) = (a - b - c) + (b - d) := by
  simp only [sub_eq_add_neg, neg_add]
  calc a + (-c + -d) = a + (-b + b) + (-c + -d) := by rw [neg_add_cancel, add_zero]
    _ = a + -b + -c + (b + -d) := by simp only [add_assoc, add_left_comm]

private lemma dualEval_add_left {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x₁ x₂ : C.X k) (y : C.X (n - k)) :
    dualEval ω k (x₁ + x₂) y = dualEval ω k x₁ y + dualEval ω k x₂ y := by
  unfold dualEval; rw [map_add]; rfl

private lemma dualEval_sub_left {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x₁ x₂ : C.X k) (y : C.X (n - k)) :
    dualEval ω k (x₁ - x₂) y = dualEval ω k x₁ y - dualEval ω k x₂ y := by
  unfold dualEval; rw [map_sub]; rfl

private lemma dualEval_smul_left {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (r : R) (x : C.X k) (y : C.X (n - k)) :
    dualEval ω k (r • x) y = r * dualEval ω k x y := by
  unfold dualEval; rw [map_smul]; rfl

private lemma dualEval_add_right {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x : C.X k) (y₁ y₂ : C.X (n - k)) :
    dualEval ω k x (y₁ + y₂) = dualEval ω k x y₁ + dualEval ω k x y₂ :=
  map_add (ev (ω.f k x)) y₁ y₂

private lemma dualEval_sub_right {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x : C.X k) (y₁ y₂ : C.X (n - k)) :
    dualEval ω k x (y₁ - y₂) = dualEval ω k x y₁ - dualEval ω k x y₂ :=
  map_sub (ev (ω.f k x)) y₁ y₂

private lemma dualEval_smul_right {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (r : R) (x : C.X k) (y : C.X (n - k)) :
    dualEval ω k x (r • y) = r * dualEval ω k x y :=
  map_smul (ev (ω.f k x)) r y

private lemma dualEval_zero_right {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x : C.X k) : dualEval ω k x 0 = 0 :=
  map_zero (ev (ω.f k x))

private lemma dualEval_comm {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    (k : ℤ) (x : C.X k) (y : C.X (n - (k + 1))) :
    dualEval ω (k + 1) (C.d k x) y =
      signInt k • dualEval ω k x
        (degCast C (by omega : n - (k + 1) + 1 = n - k) (C.d (n - (k + 1)) y)) :=
  (congrArg (fun (φ : (dualShift C n).X (k + 1)) => ev φ y) (ω.comm k x)).symm

private lemma dualEval_cast_left {C : Cochain R} {n : ℤ} (ω : ChainMap C (dualShift C n))
    {a b : ℤ} (h : a = b) (x : C.X a) (y : C.X (n - b)) :
    dualEval ω b (degCast C h x) y =
      dualEval ω a x (degCast C (by omega : n - b = n - a) y) := by
  subst h; rfl

/-- Composition of chain maps. -/
private def compChain {A B C : Cochain R} (g : ChainMap B C) (f : ChainMap A B) :
    ChainMap A C where
  f k := (g.f k).comp (f.f k)
  comm k x := by
    change C.d k (g.f k (f.f k x)) = g.f (k + 1) (f.f (k + 1) (A.d k x))
    rw [g.comm, f.comm]

/-- A chain isomorphism preserves quasi-isomorphisms under precomposition. -/
private lemma isQuasiIso_comp_iso {A B E : Cochain R}
    (e : ChainMap A B) (eInv : ChainMap B A)
    (he1 : ∀ k x, eInv.f k (e.f k x) = x) (he2 : ∀ k y, e.f k (eInv.f k y) = y)
    (ψ : ChainMap A E) (hψ : IsQuasiIso ψ) : IsQuasiIso (compChain ψ eInv) := by
  constructor
  · intro k y hy ⟨w, hw⟩
    have hx : A.d (k + 1) (eInv.f (k + 1) y) = 0 := by
      rw [eInv.comm, hy, map_zero]
    rcases hψ.1 k (eInv.f (k + 1) y) hx ⟨w, hw⟩ with ⟨u, hu⟩
    refine ⟨e.f k u, ?_⟩
    rw [e.comm, hu, he2]
  · intro k z hz
    rcases hψ.2 k z hz with ⟨x, w, hx, hw⟩
    refine ⟨e.f (k + 1) x, w, ?_, ?_⟩
    · rw [e.comm, hx, map_zero]
    · change ψ.f (k + 1) (eInv.f (k + 1) (e.f (k + 1) x)) + E.d k w = z
      rw [he1]; exact hw

/-- Convenience degree-shifted form of IsQuasiIso injectivity at an arbitrary degree k. -/
private lemma qiso_inj_at {A B : Cochain R} {φ : ChainMap A B} (hφ : IsQuasiIso φ)
    (k : ℤ) (x : A.X k) (hx : A.d k x = 0)
    (y : B.X (k - 1)) (hy : degCast B (by omega : k - 1 + 1 = k) (B.d (k - 1) y) = φ.f k x) :
    ∃ z : A.X (k - 1), degCast A (by omega : k - 1 + 1 = k) (A.d (k - 1) z) = x := by
  let x' : A.X (k - 1 + 1) := degCast A (by omega : k = k - 1 + 1) x
  have hx' : A.d (k - 1 + 1) x' = 0 := by
    rw [show x' = degCast A (by omega : k = k - 1 + 1) x from rfl, degCast_d, hx, map_zero]
  have hy' : B.d (k - 1) y = φ.f (k - 1 + 1) x' := by
    have h := congrArg (degCast B (by omega : k = k - 1 + 1)) hy
    rw [degCast_trans, degCast_rfl, ← degCast_chainMap φ] at h
    exact h
  rcases hφ.1 (k - 1) x' hx' ⟨y, hy'⟩ with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hz, show x' = degCast A (by omega : k = k - 1 + 1) x from rfl, degCast_trans, degCast_rfl]

/-- Convenience degree-shifted form of IsQuasiIso surjectivity at an arbitrary degree k. -/
private lemma qiso_surj_at {A B : Cochain R} {φ : ChainMap A B} (hφ : IsQuasiIso φ)
    (k : ℤ) (y : B.X k) (hy : B.d k y = 0) :
    ∃ (x : A.X k) (w : B.X (k - 1)),
      A.d k x = 0 ∧
      φ.f k x + degCast B (by omega : k - 1 + 1 = k) (B.d (k - 1) w) = y := by
  let y' : B.X (k - 1 + 1) := degCast B (by omega : k = k - 1 + 1) y
  have hy' : B.d (k - 1 + 1) y' = 0 := by
    rw [show y' = degCast B (by omega : k = k - 1 + 1) y from rfl, degCast_d, hy, map_zero]
  rcases hφ.2 (k - 1) y' hy' with ⟨x₀, w, hx₀, hw⟩
  refine ⟨degCast A (by omega : k - 1 + 1 = k) x₀, w, ?_, ?_⟩
  · rw [degCast_d, hx₀, map_zero]
  · have h := congrArg (degCast B (by omega : k - 1 + 1 = k)) hw
    rw [map_add, ← degCast_chainMap φ, show y' = degCast B (by omega : k = k - 1 + 1) y from rfl,
      degCast_trans, degCast_rfl] at h
    exact h

end Helpers

section DualFibFiveLemma

variable {R : Type u} [CommRing R]

/-- Canonical inclusion iota_g : dualShift D (n + 1) -> dualShift (fib g) (n + 1). -/
private def dualFibIncl {D C : Cochain R} (g : ChainMap D C) (n : ℤ) :
    ChainMap (dualShift D (n + 1)) (dualShift (fib g) (n + 1)) where
  f k :=
    { toFun := fun β =>
        { toFun := fun q => ev β q.1
          map_add' := fun ⟨x₁, _⟩ ⟨x₂, _⟩ => map_add (ev β) x₁ x₂
          map_smul' := fun r ⟨x, _⟩ => map_smul (ev β) r x }
      map_add' := fun _ _ => ev_ext fun _ => rfl
      map_smul' := fun _ _ => ev_ext fun _ => rfl }
  comm k β := by
    apply ev_ext; intro q
    change signInt k • ev β ((degCast (fib g) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib g).d (n + 1 - (k + 1)) q)).1) =
      signInt k • ev β (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        (D.d (n + 1 - (k + 1)) q.1))
    rw [degCast_fib_fst]
    rfl

/-- Canonical projection pi_{g, eps} : dualShift (fib g) (n + 1) -> dualShift C n. -/
private def dualFibProj {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ) :
    ChainMap (dualShift (fib g) (n + 1)) (dualShift C n) where
  f k :=
    { toFun := fun α =>
        { toFun := fun z =>
            (ε * signInt k) • ev α (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z))
          map_add' := fun z₁ z₂ => by
            have h0 : fibMk (g := g) (0 : D.X (n + 1 - k))
                (degCast C (by omega : n - k = n + 1 - k - 1) (z₁ + z₂)) =
                fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z₁) +
                fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z₂) := by
              rw [map_add, ← fibMk_add, zero_add]
            rw [h0, map_add, smul_add]
          map_smul' := fun r z => by
            have h0 : fibMk (g := g) (0 : D.X (n + 1 - k))
                (degCast C (by omega : n - k = n + 1 - k - 1) (r • z)) =
                r • fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z) := by
              rw [map_smul, ← fibMk_smul, smul_zero]
            rw [h0, map_smul, RingHom.id_apply, smul_comm] }
      map_add' := fun α₁ α₂ => ev_ext fun z => by
        have h : (ε * signInt k) • ev (α₁ + α₂) (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) =
            (ε * signInt k) • ev α₁ (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) +
            (ε * signInt k) • ev α₂ (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) := by
          rw [ev_add, smul_add]
        exact h
      map_smul' := fun r α => ev_ext fun z => by
        have h : (ε * signInt k) • (r * ev α (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z))) =
            r * ((ε * signInt k) • ev α (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z))) := by
          rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
        exact h }
  comm k α := by
    apply ev_ext; intro z
    change signInt k • ((ε * signInt k) • ev α (fibMk (g := g) 0
        (degCast C (by omega : n - k = n + 1 - k - 1)
          (degCast C (by omega : n - (k + 1) + 1 = n - k) (C.d (n - (k + 1)) z))))) =
      (ε * signInt (k + 1)) • (signInt k • ev α (degCast (fib g)
        (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib g).d (n + 1 - (k + 1))
          (fibMk (g := g) 0 (degCast C (by omega : n - (k + 1) = n + 1 - (k + 1) - 1) z)))))
    have hd0 : degCast (fib g) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib g).d (n + 1 - (k + 1))
          (fibMk (g := g) 0 (degCast C (by omega : n - (k + 1) = n + 1 - (k + 1) - 1) z))) =
        -(fibMk (g := g) 0
          (degCast C (by omega : n - k = n + 1 - k - 1)
            (degCast C (by omega : n - (k + 1) + 1 = n - k) (C.d (n - (k + 1)) z)))) := by
      apply Prod.ext
      · rw [degCast_fib_fst]
        change degCast D _ (D.d _ 0) = -(0 : D.X (n + 1 - k))
        rw [map_zero, map_zero, neg_zero]
      · rw [degCast_fib_snd]
        change degCast C _ (degCast C _ (g.f _ 0 - degCast C _ (C.d _ (degCast C _ z)))) =
          -(degCast C _ (degCast C _ (C.d _ z)))
        rw [map_zero, zero_sub, degCast_d, degCast_trans, degCast_trans, degCast_trans,
          map_neg, degCast_trans]
    rw [hd0, map_neg, smul_neg, smul_neg, signInt_succ, mul_neg, neg_zsmul, neg_neg]
    rw [mul_zsmul, mul_zsmul, signInt_sq, smul_comm ε (signInt k), signInt_sq]

/-- Linear section s_{g, eps} of dualFibProj at degree k. -/
private def dualFibSect {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ) (k : ℤ)
    (γ : (dualShift C n).X k) : (dualShift (fib g) (n + 1)).X k where
  toFun q := (ε * signInt k) • ev γ (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)
  map_add' := fun ⟨_, y₁⟩ ⟨_, y₂⟩ => by
    change (ε * signInt k) • ev γ (degCast C _ (y₁ + y₂)) = _
    rw [map_add, map_add, smul_add]
  map_smul' := fun r ⟨_, y⟩ => by
    change (ε * signInt k) • ev γ (degCast C _ (r • y)) = _
    rw [map_smul, map_smul, RingHom.id_apply, smul_comm]

private lemma dualFibSect_zero {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ) (k : ℤ) :
    dualFibSect g n ε k (0 : (dualShift C n).X k) = 0 := by
  apply ev_ext; intro _
  change (ε * signInt k) • (0 : R) = 0
  exact smul_zero _

private lemma dualFibProj_incl {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ) (k : ℤ)
    (β : (dualShift D (n + 1)).X k) :
    (dualFibProj g n ε).f k ((dualFibIncl g n).f k β) = 0 := by
  apply ev_ext; intro z
  change (ε * signInt k) • ev β 0 = 0
  rw [map_zero, smul_zero]

private lemma dualFibProj_sect {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ)
    (hε : ε * ε = 1) (k : ℤ) (γ : (dualShift C n).X k) :
    (dualFibProj g n ε).f k (dualFibSect g n ε k γ) = γ := by
  apply ev_ext; intro z
  change (ε * signInt k) • ((ε * signInt k) • ev γ (degCast C _ (degCast C _ z))) = ev γ z
  rw [degCast_trans, degCast_rfl, ← mul_zsmul, eps_sign_sq ε hε k, one_zsmul]

private lemma dualFib_d_sect {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ) (k : ℤ)
    (γ : (dualShift C n).X k) (q : (fib g).X (n + 1 - (k + 1))) :
    ev ((dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k γ)) q =
      ε • ev γ (degCast C (by omega : n + 1 - (k + 1) = n - k) (g.f (n + 1 - (k + 1)) q.1)) +
      ev (dualFibSect g n ε (k + 1) ((dualShift C n).d k γ)) q := by
  change signInt k • ((ε * signInt k) • ev γ (degCast C (by omega : n + 1 - k - 1 = n - k)
      ((degCast (fib g) (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
        ((fib g).d (n + 1 - (k + 1)) q)).2))) =
    ε • ev γ (degCast C _ (g.f _ q.1)) +
      (ε * signInt (k + 1)) • (signInt k • ev γ (degCast C _ (C.d _ (degCast C _ q.2))))
  rw [degCast_fib_snd]
  change signInt k • ((ε * signInt k) • ev γ (degCast C _ (degCast C _ (degCast C _
      (g.f _ q.1 - degCast C _ (C.d _ q.2)))))) = _
  have h1 : ∀ r : R, signInt k • ((ε * signInt k) • r) = ε • r := by
    intro r
    rw [← mul_zsmul, mul_comm (signInt k), mul_assoc, signInt_mul_self, mul_one]
  have h2 : ∀ r : R, (ε * signInt (k + 1)) • (signInt k • r) = -(ε • r) := by
    intro r
    rw [signInt_succ, mul_neg, neg_zsmul, ← mul_zsmul, mul_assoc, signInt_mul_self, mul_one]
  rw [degCast_trans, degCast_trans, map_sub, map_sub, h1, h2,
    degCast_d, degCast_trans, degCast_trans,
    smul_sub, sub_eq_add_neg]

private lemma dualFib_ker_proj {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (ε : ℤ)
    (hε : ε * ε = 1) (k : ℤ) (η : (dualShift (fib g) (n + 1)).X k)
    (hη : (dualFibProj g n ε).f k η = 0) :
    ∃ β : (dualShift D (n + 1)).X k, (dualFibIncl g n).f k β = η := by
  refine ⟨{ toFun := fun y => ev η (fibMk (g := g) y 0)
            map_add' := fun y₁ y₂ => by
              have h0 : fibMk (g := g) (y₁ + y₂) (0 : C.X (n + 1 - k - 1)) =
                  fibMk (g := g) y₁ 0 + fibMk (g := g) y₂ 0 := by
                rw [← fibMk_add, zero_add]
              rw [h0, map_add]
            map_smul' := fun r y => by
              have h0 : fibMk (g := g) (r • y) (0 : C.X (n + 1 - k - 1)) =
                  r • fibMk (g := g) y 0 := by
                rw [← fibMk_smul, smul_zero]
              rw [h0, map_smul, RingHom.id_apply] }, ?_⟩
  apply ev_ext; intro q
  have hz0 : ev η (fibMk (g := g) 0 q.2) = 0 := by
    have h1 := congrArg (fun (φ : (dualShift C n).X k) =>
      ev φ (degCast C (by omega : n + 1 - k - 1 = n - k) q.2)) hη
    change (ε * signInt k) • ev η (fibMk (g := g) 0 (degCast C _ (degCast C _ q.2))) = 0 at h1
    rw [degCast_trans, degCast_rfl] at h1
    have h2 := congrArg (fun r : R => (ε * signInt k) • r) h1
    rw [smul_zero, ← mul_zsmul, eps_sign_sq ε hε k, one_zsmul] at h2
    exact h2
  change ev η (fibMk (g := g) q.1 0) = ev η q
  conv_rhs => rw [fibMk_split q, map_add, hz0, add_zero]

private lemma dualFibIncl_inj {D C : Cochain R} (g : ChainMap D C) (n : ℤ) (k : ℤ)
    {β₁ β₂ : (dualShift D (n + 1)).X k}
    (h : (dualFibIncl g n).f k β₁ = (dualFibIncl g n).f k β₂) : β₁ = β₂ :=
  ev_ext fun y => congrArg (fun (φ : (dualShift (fib g) (n + 1)).X k) => ev φ (fibMk (g := g) y 0)) h

private lemma dualFibProj_comp {A C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (q : ChainMap A C) (g : ChainMap D C)
    (Φ : ChainMap A (dualShift (fib g) (n + 1))) (ε : ℤ) (hε : ε * ε = 1)
    (h1 : ∀ (k : ℤ) (a : A.X k) (z : C.X (n - k)),
      ev (Φ.f k a) (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) =
        (ε * signInt k) • dualEval ω k (q.f k a) z)
    (k : ℤ) (a : A.X k) :
    (dualFibProj g n ε).f k (Φ.f k a) = ω.f k (q.f k a) := by
  apply ev_ext; intro z
  change (ε * signInt k) • ev (Φ.f k a) (fibMk (g := g) 0 (degCast C _ z)) = dualEval ω k (q.f k a) z
  rw [h1, ← mul_zsmul, eps_sign_sq ε hε k, one_zsmul]

/-- Key identity (star) at degree k + 1:
    Phi(a) - d(s(omega(c))) = iota_g(psi(a, degCast c)) + s(omega(q(a) - d c)). -/
private lemma dualFib_key_identity {A C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (q : ChainMap A C) (g : ChainMap D C)
    (Φ : ChainMap A (dualShift (fib g) (n + 1))) (ψ : ChainMap (fib q) (dualShift D (n + 1)))
    (ε : ℤ)
    (h1 : ∀ (k : ℤ) (a : A.X k) (z : C.X (n - k)),
      ev (Φ.f k a) (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) =
        (ε * signInt k) • dualEval ω k (q.f k a) z)
    (h2 : ∀ (k : ℤ) (a : A.X k) (c : C.X (k - 1)) (y : D.X (n + 1 - k)),
      ev (ψ.f k (fibMk (g := q) a c)) y = ev (Φ.f k a) (fibMk (g := g) y 0) -
        ε • dualEval ω (k - 1) c (degCast C (by omega : n + 1 - k = n - (k - 1))
          (g.f (n + 1 - k) y)))
    (k : ℤ) (a : A.X (k + 1)) (c : C.X k) :
    Φ.f (k + 1) a - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c)) =
      (dualFibIncl g n).f (k + 1)
        (ψ.f (k + 1) (fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) c))) +
      dualFibSect g n ε (k + 1) (ω.f (k + 1) (q.f (k + 1) a - C.d k c)) := by
  apply ev_ext; intro u
  rw [ev_sub, ev_add, dualFib_d_sect]
  have hΦsplit : ev (Φ.f (k + 1) a) u = ev (Φ.f (k + 1) a) (fibMk (g := g) u.1 0) +
      (ε * signInt (k + 1)) • dualEval ω (k + 1) (q.f (k + 1) a)
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) u.2) := by
    conv_lhs => rw [fibMk_split u, map_add]
    congr 1
    have h1' := h1 (k + 1) a (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) u.2)
    rw [degCast_trans, degCast_rfl] at h1'
    exact h1'
  rw [hΦsplit]
  have hψ := h2 (k + 1) a (degCast C (by omega : k = k + 1 - 1) c) u.1
  rw [dualEval_cast_left, degCast_trans] at hψ
  have hcomm : ev ((dualShift C n).d k (ω.f k c))
      (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) u.2) =
      dualEval ω (k + 1) (C.d k c)
        (degCast C (by omega : n + 1 - (k + 1) - 1 = n - (k + 1)) u.2) := by
    rw [ω.comm]; rfl
  change ev (Φ.f (k + 1) a) (fibMk (g := g) u.1 0) +
      (ε * signInt (k + 1)) • dualEval ω (k + 1) (q.f (k + 1) a) _ -
      (ε • dualEval ω k c _ +
        (ε * signInt (k + 1)) • ev ((dualShift C n).d k (ω.f k c)) _) =
    ev (ψ.f (k + 1) (fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) c))) u.1 +
      (ε * signInt (k + 1)) • dualEval ω (k + 1) (q.f (k + 1) a - C.d k c) _
  rw [hψ, hcomm, dualEval_sub_left, smul_sub]
  exact alg_key _ _ _ _

/-- Constructive Five Lemma (forward direction): IsQuasiIso Phi -> IsQuasiIso psi. -/
private lemma dualFib_five_forward {A C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (q : ChainMap A C) (g : ChainMap D C)
    (Φ : ChainMap A (dualShift (fib g) (n + 1))) (ψ : ChainMap (fib q) (dualShift D (n + 1)))
    (ε : ℤ) (hε : ε * ε = 1)
    (h1 : ∀ (k : ℤ) (a : A.X k) (z : C.X (n - k)),
      ev (Φ.f k a) (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) =
        (ε * signInt k) • dualEval ω k (q.f k a) z)
    (h2 : ∀ (k : ℤ) (a : A.X k) (c : C.X (k - 1)) (y : D.X (n + 1 - k)),
      ev (ψ.f k (fibMk (g := q) a c)) y = ev (Φ.f k a) (fibMk (g := g) y 0) -
        ε • dualEval ω (k - 1) c (degCast C (by omega : n + 1 - k = n - (k - 1))
          (g.f (n + 1 - k) y)))
    (hω : IsQuasiIso ω) (hΦ : IsQuasiIso Φ) : IsQuasiIso ψ := by
  have hpi := dualFibProj_comp ω q g Φ ε hε h1
  have hkey := dualFib_key_identity ω q g Φ ψ ε h1 h2
  constructor
  · -- Injectivity of psi on H^{k + 1}
    intro k p hcoc ⟨β, hβ⟩
    let a : A.X (k + 1) := p.1
    let c₀ : C.X (k + 1 - 1) := p.2
    let c : C.X k := degCast C (by omega : k + 1 - 1 = k) c₀
    have ha : A.d (k + 1) a = 0 := congrArg Prod.fst hcoc
    have hc : q.f (k + 1) a = C.d k c := by
      have h2' := congrArg Prod.snd hcoc
      change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
          (q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) c₀)) = 0 at h2'
      have h3 : q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) c₀) = 0 := by
        have h4 := congrArg (degCast C (by omega : k + 1 + 1 - 1 = k + 1)) h2'
        rw [degCast_trans, degCast_rfl, map_zero] at h4
        exact h4
      have hc0 : degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) c₀) = C.d k c := by
        rw [show c = degCast C (by omega : k + 1 - 1 = k) c₀ from rfl, degCast_d]
      rw [hc0] at h3
      exact sub_eq_zero.mp h3
    have hp_eq : fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) c) = p := by
      apply Prod.ext
      · rfl
      · change degCast C _ (degCast C _ p.2) = p.2
        rw [degCast_trans, degCast_rfl]
    have hΦa : Φ.f (k + 1) a = (dualShift (fib g) (n + 1)).d k
        (dualFibSect g n ε k (ω.f k c) + (dualFibIncl g n).f k β) := by
      have hk := hkey k a c
      rw [hp_eq, hc, sub_self, map_zero, dualFibSect_zero, add_zero, ← hβ,
        ← (dualFibIncl g n).comm] at hk
      rw [map_add]
      exact sub_eq_iff_eq_add'.mp hk
    rcases hΦ.1 k a ha ⟨_, hΦa.symm⟩ with ⟨a', ha'⟩
    let θ : (dualShift (fib g) (n + 1)).X k :=
      Φ.f k a' - dualFibSect g n ε k (ω.f k c) - (dualFibIncl g n).f k β
    have hθ : (dualShift (fib g) (n + 1)).d k θ = 0 := by
      change (dualShift (fib g) (n + 1)).d k
        (Φ.f k a' - dualFibSect g n ε k (ω.f k c) - (dualFibIncl g n).f k β) = 0
      rw [map_sub, map_sub, Φ.comm, ha', hΦa, map_add, sub_sub, sub_self]
    rcases qiso_surj_at hΦ k θ hθ with ⟨a'', μ, ha'', hμ⟩
    let c' : C.X k := q.f k a' - c - q.f k a''
    have hc'coc : C.d k c' = 0 := by
      change C.d k (q.f k a' - c - q.f k a'') = 0
      rw [map_sub, map_sub, q.comm, q.comm, ha', ha'', map_zero, ← hc, sub_self, sub_zero]
    have hωc' : degCast (dualShift C n) (by omega : k - 1 + 1 = k)
        ((dualShift C n).d (k - 1) ((dualFibProj g n ε).f (k - 1) μ)) = ω.f k c' := by
      have hp := congrArg ((dualFibProj g n ε).f k) hμ
      rw [map_add, hpi, degCast_chainMap (dualFibProj g n ε), ← (dualFibProj g n ε).comm] at hp
      change ω.f k (q.f k a'') + degCast (dualShift C n) _ ((dualShift C n).d (k - 1) _) =
        (dualFibProj g n ε).f k (Φ.f k a' - dualFibSect g n ε k (ω.f k c) - (dualFibIncl g n).f k β) at hp
      rw [map_sub, map_sub, hpi, dualFibProj_sect g n ε hε, dualFibProj_incl, sub_zero] at hp
      change _ = ω.f k (q.f k a' - c - q.f k a'')
      rw [map_sub, map_sub]
      exact eq_sub_of_add_eq' hp
    rcases qiso_inj_at hω k c' hc'coc ((dualFibProj g n ε).f (k - 1) μ) hωc' with ⟨c'', hc''⟩
    refine ⟨fibMk (g := q) (a' - a'') c'', ?_⟩
    apply Prod.ext
    · change A.d k (a' - a'') = a
      rw [map_sub, ha', ha'', sub_zero]
    · change degCast C (by omega : k = k + 1 - 1)
        (q.f k (a' - a'') - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) c'')) = p.2
      have hinner : q.f k (a' - a'') - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) c'') = c := by
        rw [map_sub, hc'']
        exact alg_sub_cancel (q.f k a') (q.f k a'') c
      rw [hinner]
      exact congrArg Prod.snd hp_eq
  · -- Surjectivity of psi on H^{k + 1}
    intro k β hβ
    have hιβ : (dualShift (fib g) (n + 1)).d (k + 1) ((dualFibIncl g n).f (k + 1) β) = 0 := by
      rw [(dualFibIncl g n).comm, hβ, map_zero]
    rcases hΦ.2 k ((dualFibIncl g n).f (k + 1) β) hιβ with ⟨a, μ, ha, hμ⟩
    have hqa_coc : C.d (k + 1) (q.f (k + 1) a) = 0 := by
      rw [q.comm, ha, map_zero]
    have hωqa' : (dualShift C n).d k (-((dualFibProj g n ε).f k μ)) = ω.f (k + 1) (q.f (k + 1) a) := by
      have hp := congrArg ((dualFibProj g n ε).f (k + 1)) hμ
      rw [map_add, hpi, ← (dualFibProj g n ε).comm, dualFibProj_incl] at hp
      rw [map_neg]
      exact neg_eq_of_add_eq_zero_left hp
    rcases hω.1 k (q.f (k + 1) a) hqa_coc ⟨-((dualFibProj g n ε).f k μ), hωqa'⟩ with ⟨c, hc⟩
    let γ : (dualShift C n).X k :=
      (dualFibProj g n ε).f k (μ + dualFibSect g n ε k (ω.f k c))
    have hγ : (dualShift C n).d k γ = 0 := by
      change (dualShift C n).d k ((dualFibProj g n ε).f k (μ + dualFibSect g n ε k (ω.f k c))) = 0
      rw [(dualFibProj g n ε).comm, map_add,
        show (dualShift (fib g) (n + 1)).d k μ = (dualFibIncl g n).f (k + 1) β - Φ.f (k + 1) a from
          eq_sub_of_add_eq' hμ]
      rw [map_add, map_sub, dualFibProj_incl, hpi]
      have hds : (dualFibProj g n ε).f (k + 1)
          ((dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c))) =
          ω.f (k + 1) (C.d k c) := by
        rw [← (dualFibProj g n ε).comm, dualFibProj_sect g n ε hε, ω.comm]
      rw [hds, hc, zero_sub, neg_add_cancel]
    rcases qiso_surj_at hω k γ hγ with ⟨c', ν, hc', hν⟩
    let η : (dualShift (fib g) (n + 1)).X k :=
      μ + dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
        degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
          ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))
    have hη_proj : (dualFibProj g n ε).f k η = 0 := by
      change (dualFibProj g n ε).f k
        (μ + dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
          degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
            ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) = 0
      rw [map_sub, map_sub, dualFibProj_sect g n ε hε, degCast_chainMap (dualFibProj g n ε),
        ← (dualFibProj g n ε).comm, dualFibProj_sect g n ε hε]
      change γ - ω.f k c' - degCast (dualShift C n) _ ((dualShift C n).d (k - 1) ν) = 0
      rw [sub_sub, hν, sub_self]
    rcases dualFib_ker_proj g n ε hε k η hη_proj with ⟨β', hβ'⟩
    refine ⟨fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) (c - c')), β', ?_, ?_⟩
    · apply Prod.ext
      · exact ha
      · change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
          (q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1)
            (C.d (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1) (c - c')))) = 0
        have hinner : q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1)
            (C.d (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1) (c - c'))) = 0 := by
          rw [degCast_d, degCast_trans, degCast_rfl, map_sub, hc', sub_zero, hc, sub_self]
        rw [hinner, map_zero]
    · apply dualFibIncl_inj g n (k + 1)
      rw [map_add, ← (dualFibIncl g n).comm, hβ']
      have hdd : (dualShift (fib g) (n + 1)).d k
          (degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
            ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) = 0 := by
        rw [degCast_d, (dualShift (fib g) (n + 1)).d_comp_d, map_zero]
      have hk := hkey k a (c - c')
      have hsub0 : q.f (k + 1) a - C.d k (c - c') = 0 := by
        rw [map_sub, hc', sub_zero, hc, sub_self]
      rw [hsub0, map_zero, dualFibSect_zero, add_zero] at hk
      rw [← hk]
      change Φ.f (k + 1) a -
          (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k (c - c'))) +
        (dualShift (fib g) (n + 1)).d k
          (μ + dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
            degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
              ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) =
        (dualFibIncl g n).f (k + 1) β
      have hsec_sub : dualFibSect g n ε k (ω.f k (c - c')) =
          dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') := by
        apply ev_ext; intro u
        change (ε * signInt k) • ev (ω.f k (c - c')) _ =
          (ε * signInt k) • ev (ω.f k c) _ - (ε * signInt k) • ev (ω.f k c') _
        rw [map_sub, ev_sub, smul_sub]
      rw [hsec_sub, map_sub, map_sub, hdd, sub_zero, map_sub, map_add,
        alg_surj_cancel, hμ]

/-- Constructive Five Lemma (backward direction): IsQuasiIso psi -> IsQuasiIso Phi. -/
private lemma dualFib_five_backward {A C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (q : ChainMap A C) (g : ChainMap D C)
    (Φ : ChainMap A (dualShift (fib g) (n + 1))) (ψ : ChainMap (fib q) (dualShift D (n + 1)))
    (ε : ℤ) (hε : ε * ε = 1)
    (h1 : ∀ (k : ℤ) (a : A.X k) (z : C.X (n - k)),
      ev (Φ.f k a) (fibMk (g := g) 0 (degCast C (by omega : n - k = n + 1 - k - 1) z)) =
        (ε * signInt k) • dualEval ω k (q.f k a) z)
    (h2 : ∀ (k : ℤ) (a : A.X k) (c : C.X (k - 1)) (y : D.X (n + 1 - k)),
      ev (ψ.f k (fibMk (g := q) a c)) y = ev (Φ.f k a) (fibMk (g := g) y 0) -
        ε • dualEval ω (k - 1) c (degCast C (by omega : n + 1 - k = n - (k - 1))
          (g.f (n + 1 - k) y)))
    (hω : IsQuasiIso ω) (hψ : IsQuasiIso ψ) : IsQuasiIso Φ := by
  have hpi := dualFibProj_comp ω q g Φ ε hε h1
  have hkey := dualFib_key_identity ω q g Φ ψ ε h1 h2
  constructor
  · -- Injectivity of Phi on H^{k + 1}
    intro k a ha ⟨μ, hμ⟩
    have hqa_coc : C.d (k + 1) (q.f (k + 1) a) = 0 := by
      rw [q.comm, ha, map_zero]
    have hωqa : (dualShift C n).d k ((dualFibProj g n ε).f k μ) = ω.f (k + 1) (q.f (k + 1) a) := by
      rw [(dualFibProj g n ε).comm, hμ, hpi]
    rcases hω.1 k (q.f (k + 1) a) hqa_coc ⟨(dualFibProj g n ε).f k μ, hωqa⟩ with ⟨c, hc⟩
    let γ : (dualShift C n).X k :=
      (dualFibProj g n ε).f k (μ - dualFibSect g n ε k (ω.f k c))
    have hγ : (dualShift C n).d k γ = 0 := by
      change (dualShift C n).d k ((dualFibProj g n ε).f k (μ - dualFibSect g n ε k (ω.f k c))) = 0
      rw [(dualFibProj g n ε).comm, map_sub, hμ, map_sub, hpi]
      have hds : (dualFibProj g n ε).f (k + 1)
          ((dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c))) =
          ω.f (k + 1) (C.d k c) := by
        rw [← (dualFibProj g n ε).comm, dualFibProj_sect g n ε hε, ω.comm]
      rw [hds, hc, sub_self]
    rcases qiso_surj_at hω k γ hγ with ⟨c', ν, hc', hν⟩
    let η : (dualShift (fib g) (n + 1)).X k :=
      μ - dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
        degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
          ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))
    have hη_proj : (dualFibProj g n ε).f k η = 0 := by
      change (dualFibProj g n ε).f k
        (μ - dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
          degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
            ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) = 0
      rw [map_sub, map_sub, dualFibProj_sect g n ε hε, degCast_chainMap (dualFibProj g n ε),
        ← (dualFibProj g n ε).comm, dualFibProj_sect g n ε hε]
      change γ - ω.f k c' - degCast (dualShift C n) _ ((dualShift C n).d (k - 1) ν) = 0
      rw [sub_sub, hν, sub_self]
    rcases dualFib_ker_proj g n ε hε k η hη_proj with ⟨β', hβ'⟩
    have hcoc : (fib q).d (k + 1) (fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) (c + c'))) = 0 := by
      apply Prod.ext
      · exact ha
      · change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
          (q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1)
            (C.d (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1) (c + c')))) = 0
        have hinner : q.f (k + 1) a - degCast C (by omega : k + 1 - 1 + 1 = k + 1)
            (C.d (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1) (c + c'))) = 0 := by
          rw [degCast_d, degCast_trans, degCast_rfl, map_add, hc', add_zero, hc, sub_self]
        rw [hinner, map_zero]
    have hψ_cob : (dualShift D (n + 1)).d k β' =
        ψ.f (k + 1) (fibMk (g := q) a (degCast C (by omega : k = k + 1 - 1) (c + c'))) := by
      apply dualFibIncl_inj g n (k + 1)
      rw [← (dualFibIncl g n).comm, hβ']
      have hk := hkey k a (c + c')
      have hsub0 : q.f (k + 1) a - C.d k (c + c') = 0 := by
        rw [map_add, hc', add_zero, hc, sub_self]
      rw [hsub0, map_zero, dualFibSect_zero, add_zero] at hk
      rw [← hk]
      have hdd : (dualShift (fib g) (n + 1)).d k
          (degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
            ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) = 0 := by
        rw [degCast_d, (dualShift (fib g) (n + 1)).d_comp_d, map_zero]
      have hsec_add : dualFibSect g n ε k (ω.f k (c + c')) =
          dualFibSect g n ε k (ω.f k c) + dualFibSect g n ε k (ω.f k c') := by
        apply ev_ext; intro u
        change (ε * signInt k) • ev (ω.f k (c + c')) _ =
          (ε * signInt k) • ev (ω.f k c) _ + (ε * signInt k) • ev (ω.f k c') _
        rw [map_add, ev_add, smul_add]
      change (dualShift (fib g) (n + 1)).d k
          (μ - dualFibSect g n ε k (ω.f k c) - dualFibSect g n ε k (ω.f k c') -
            degCast (dualShift (fib g) (n + 1)) (by omega : k - 1 + 1 = k)
              ((dualShift (fib g) (n + 1)).d (k - 1) (dualFibSect g n ε (k - 1) ν))) =
        Φ.f (k + 1) a - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k (c + c')))
      rw [hsec_add, map_sub, hdd, sub_zero, map_sub, map_sub, hμ, map_add, sub_sub]
    rcases hψ.1 k _ hcoc ⟨β', hψ_cob⟩ with ⟨z, hz⟩
    exact ⟨z.1, congrArg Prod.fst hz⟩
  · -- Surjectivity of Phi on H^{k + 1}
    intro k α hα
    have hπα : (dualShift C n).d (k + 1) ((dualFibProj g n ε).f (k + 1) α) = 0 := by
      rw [(dualFibProj g n ε).comm, hα, map_zero]
    rcases hω.2 k ((dualFibProj g n ε).f (k + 1) α) hπα with ⟨c₀, ν, hc₀, hν⟩
    let η₀ : (dualShift (fib g) (n + 1)).X (k + 1) :=
      dualFibSect g n ε (k + 1) (ω.f (k + 1) c₀) +
        (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) - α
    have hη₀_proj : (dualFibProj g n ε).f (k + 1) η₀ = 0 := by
      change (dualFibProj g n ε).f (k + 1)
        (dualFibSect g n ε (k + 1) (ω.f (k + 1) c₀) +
          (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) - α) = 0
      rw [map_sub, map_add, dualFibProj_sect g n ε hε, ← (dualFibProj g n ε).comm,
        dualFibProj_sect g n ε hε, hν, sub_self]
    rcases dualFib_ker_proj g n ε hε (k + 1) η₀ hη₀_proj with ⟨β₀, hβ₀⟩
    have hcoc0 : (fib q).d (k + 1 + 1)
        (fibMk (g := q) (0 : A.X (k + 1 + 1)) (degCast C (by omega : k + 1 = k + 1 + 1 - 1) c₀)) = 0 := by
      apply Prod.ext
      · exact map_zero (A.d (k + 1 + 1))
      · change degCast C _ (q.f _ 0 - degCast C _ (C.d _ (degCast C _ c₀))) = 0
        have hinner : q.f (k + 1 + 1) 0 - degCast C (by omega : k + 1 + 1 - 1 + 1 = k + 1 + 1)
            (C.d (k + 1 + 1 - 1) (degCast C (by omega : k + 1 = k + 1 + 1 - 1) c₀)) = 0 := by
          rw [map_zero, degCast_d, degCast_trans, degCast_rfl, hc₀, sub_self]
        rw [hinner, map_zero]
    have hψ0 : (dualShift D (n + 1)).d (k + 1) (-β₀) =
        ψ.f (k + 1 + 1)
          (fibMk (g := q) (0 : A.X (k + 1 + 1)) (degCast C (by omega : k + 1 = k + 1 + 1 - 1) c₀)) := by
      apply dualFibIncl_inj g n (k + 1 + 1)
      rw [← (dualFibIncl g n).comm, map_neg, hβ₀, map_neg]
      have hk := hkey (k + 1) 0 c₀
      rw [map_zero, map_zero, hc₀, sub_self, map_zero, dualFibSect_zero, add_zero, zero_sub] at hk
      rw [← hk]
      change -((dualShift (fib g) (n + 1)).d (k + 1)
          (dualFibSect g n ε (k + 1) (ω.f (k + 1) c₀) +
            (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) - α)) = _
      rw [map_sub, map_add, (dualShift (fib g) (n + 1)).d_comp_d, add_zero, hα, sub_zero]
    rcases hψ.1 (k + 1) _ hcoc0 ⟨-β₀, hψ0⟩ with ⟨p₁, hp₁⟩
    let a₁ : A.X (k + 1) := p₁.1
    let c₁ : C.X k := degCast C (by omega : k + 1 - 1 = k) p₁.2
    have ha₁ : A.d (k + 1) a₁ = 0 := congrArg Prod.fst hp₁
    have hc₁ : q.f (k + 1) a₁ - C.d k c₁ = c₀ := by
      have h2' := congrArg Prod.snd hp₁
      change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
          (q.f (k + 1) a₁ - degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p₁.2)) =
        degCast C (by omega : k + 1 = k + 1 + 1 - 1) c₀ at h2'
      have h3 := congrArg (degCast C (by omega : k + 1 + 1 - 1 = k + 1)) h2'
      rw [degCast_trans, degCast_rfl, degCast_trans, degCast_rfl] at h3
      have hc1' : degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p₁.2) = C.d k c₁ := by
        rw [show c₁ = degCast C (by omega : k + 1 - 1 = k) p₁.2 from rfl, degCast_d]
      rw [hc1'] at h3
      exact h3
    let η₁ : (dualShift (fib g) (n + 1)).X (k + 1) :=
      α - Φ.f (k + 1) a₁ - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) +
        (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c₁))
    have hη₁_proj : (dualFibProj g n ε).f (k + 1) η₁ = 0 := by
      change (dualFibProj g n ε).f (k + 1)
        (α - Φ.f (k + 1) a₁ - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) +
          (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c₁))) = 0
      rw [map_add, map_sub, map_sub, hpi, ← (dualFibProj g n ε).comm, ← (dualFibProj g n ε).comm,
        dualFibProj_sect g n ε hε, dualFibProj_sect g n ε hε, ω.comm, ← hν]
      have hsub : ω.f (k + 1) c₀ = ω.f (k + 1) (q.f (k + 1) a₁) - ω.f (k + 1) (C.d k c₁) := by
        rw [← map_sub, hc₁]
      rw [hsub]
      exact alg_back_zero _ _ _
    rcases dualFib_ker_proj g n ε hε (k + 1) η₁ hη₁_proj with ⟨β₁, hβ₁⟩
    have hβ₁_coc : (dualShift D (n + 1)).d (k + 1) β₁ = 0 := by
      apply dualFibIncl_inj g n (k + 1 + 1)
      rw [← (dualFibIncl g n).comm, hβ₁, map_zero]
      change (dualShift (fib g) (n + 1)).d (k + 1)
        (α - Φ.f (k + 1) a₁ - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k ν) +
          (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c₁))) = 0
      rw [map_add, map_sub, map_sub, hα, Φ.comm, ha₁, map_zero,
        (dualShift (fib g) (n + 1)).d_comp_d, (dualShift (fib g) (n + 1)).d_comp_d,
        sub_zero, sub_zero, add_zero]
    rcases hψ.2 k β₁ hβ₁_coc with ⟨p₂, β₂, hp₂, hβ₂⟩
    let a₂ : A.X (k + 1) := p₂.1
    let c₂ : C.X k := degCast C (by omega : k + 1 - 1 = k) p₂.2
    have ha₂ : A.d (k + 1) a₂ = 0 := congrArg Prod.fst hp₂
    have hc₂ : q.f (k + 1) a₂ = C.d k c₂ := by
      have h2' := congrArg Prod.snd hp₂
      change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
          (q.f (k + 1) a₂ - degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p₂.2)) = 0 at h2'
      have h3 := congrArg (degCast C (by omega : k + 1 + 1 - 1 = k + 1)) h2'
      rw [degCast_trans, degCast_rfl, map_zero] at h3
      have hc2' : degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p₂.2) = C.d k c₂ := by
        rw [show c₂ = degCast C (by omega : k + 1 - 1 = k) p₂.2 from rfl, degCast_d]
      rw [hc2'] at h3
      exact sub_eq_zero.mp h3
    have hp₂_eq : fibMk (g := q) a₂ (degCast C (by omega : k = k + 1 - 1) c₂) = p₂ := by
      apply Prod.ext
      · rfl
      · change degCast C _ (degCast C _ p₂.2) = p₂.2
        rw [degCast_trans, degCast_rfl]
    refine ⟨a₁ + a₂,
      dualFibSect g n ε k ν - dualFibSect g n ε k (ω.f k c₁) -
        dualFibSect g n ε k (ω.f k c₂) + (dualFibIncl g n).f k β₂, ?_, ?_⟩
    · rw [map_add, ha₁, ha₂, add_zero]
    · have hk := hkey k a₂ c₂
      rw [hp₂_eq, hc₂, sub_self, map_zero, dualFibSect_zero, add_zero] at hk
      have hιβ₁ : (dualFibIncl g n).f (k + 1) β₁ =
          Φ.f (k + 1) a₂ - (dualShift (fib g) (n + 1)).d k (dualFibSect g n ε k (ω.f k c₂)) +
            (dualShift (fib g) (n + 1)).d k ((dualFibIncl g n).f k β₂) := by
        rw [← hβ₂, map_add, ← hk, (dualFibIncl g n).comm]
      rw [hβ₁] at hιβ₁
      rw [map_add, map_add, map_sub, map_sub]
      exact alg_back_fin _ _ _ _ _ _ _ hιβ₁

end DualFibFiveLemma

section Part1

variable {R : Type u} [CommRing R]

/-- Projection fib(f) -> C given by (x, c) |-> f'(x). -/
private def projF' {C D : Cochain R} (f f' : ChainMap D C) : ChainMap (fib f) C where
  f k :=
    { toFun := fun p => f'.f k p.1
      map_add' := fun p₁ p₂ => map_add (f'.f k) p₁.1 p₂.1
      map_smul' := fun r p => map_smul (f'.f k) r p.1 }
  comm k p := f'.comm k p.1

/-- Canonical bilinear chain map psi : fib(projF' f f') -> dualShift D (n + 1)
    sending ((x, c₁), c₂) |-> (y |-> H(x)(y) + omega(c₁)(f y) - omega(c₂)(f' y)). -/
private def psiMap {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C) (L : LagHomotopy ω f f') :
    ChainMap (fib (projF' f f')) (dualShift D (n + 1)) where
  f k :=
    { toFun := fun p =>
        { toFun := fun y =>
            L.H k p.1.1 y +
              dualEval ω (k - 1) p.1.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) y)) -
              dualEval ω (k - 1) p.2
                (degCast C (by omega : n + 1 - k = n - (k - 1)) (f'.f (n + 1 - k) y))
          map_add' := fun y₁ y₂ => by
            rw [map_add, map_add, map_add, map_add, map_add,
              dualEval_add_right, dualEval_add_right, add_add_add_comm, add_sub_add_comm]
          map_smul' := fun r y => by
            have h : L.H k p.1.1 (r • y) +
                dualEval ω (k - 1) p.1.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) (r • y))) -
                dualEval ω (k - 1) p.2
                  (degCast C (by omega : n + 1 - k = n - (k - 1)) (f'.f (n + 1 - k) (r • y))) =
                r * (L.H k p.1.1 y +
                  dualEval ω (k - 1) p.1.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f.f (n + 1 - k) y)) -
                  dualEval ω (k - 1) p.2
                    (degCast C (by omega : n + 1 - k = n - (k - 1)) (f'.f (n + 1 - k) y))) := by
              rw [map_smul, map_smul, map_smul, map_smul, map_smul,
                dualEval_smul_right, dualEval_smul_right, smul_eq_mul, mul_sub, mul_add]
            exact h }
      map_add' := fun p₁ p₂ => ev_ext fun y => by
        change L.H k (p₁.1.1 + p₂.1.1) y +
            dualEval ω (k - 1) (p₁.1.2 + p₂.1.2) _ -
            dualEval ω (k - 1) (p₁.2 + p₂.2) _ =
          (L.H k p₁.1.1 y + dualEval ω (k - 1) p₁.1.2 _ - dualEval ω (k - 1) p₁.2 _) +
          (L.H k p₂.1.1 y + dualEval ω (k - 1) p₂.1.2 _ - dualEval ω (k - 1) p₂.2 _)
        rw [map_add, LinearMap.add_apply, dualEval_add_left, dualEval_add_left,
          add_add_add_comm, add_sub_add_comm]
      map_smul' := fun r p => ev_ext fun y => by
        change L.H k (r • p.1.1) y +
            dualEval ω (k - 1) (r • p.1.2) _ -
            dualEval ω (k - 1) (r • p.2) _ =
          r * (L.H k p.1.1 y + dualEval ω (k - 1) p.1.2 _ - dualEval ω (k - 1) p.2 _)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, dualEval_smul_left, dualEval_smul_left,
          mul_sub, mul_add] }
  comm k p := by
    apply ev_ext; intro y
    have htc : ∀ (g : ChainMap D C) (c : C.X (k - 1)),
        signInt k • dualEval ω (k - 1) c
          (degCast C (by omega : n + 1 - k = n - (k - 1))
            (g.f (n + 1 - k)
              (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k)
                (D.d (n + 1 - (k + 1)) y)))) =
        -(dualEval ω k (degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) c))
          (degCast C (by omega : n + 1 - (k + 1) = n - k) (g.f (n + 1 - (k + 1)) y))) := by
      intro g c
      rw [degCast_chainMap, degCast_trans, ← g.comm, dualEval_cast_left, degCast_trans]
      have hc := dualEval_comm ω (k - 1) c
        (degCast C (by omega : n + 1 - (k + 1) = n - (k - 1 + 1)) (g.f (n + 1 - (k + 1)) y))
      rw [degCast_d, degCast_trans, signInt_pred, neg_zsmul] at hc
      rw [hc, neg_neg]
    change signInt k • (L.H k p.1.1 (degCast D _ (D.d _ y)) +
        dualEval ω (k - 1) p.1.2 (degCast C _ (f.f _ (degCast D _ (D.d _ y)))) -
        dualEval ω (k - 1) p.2 (degCast C _ (f'.f _ (degCast D _ (D.d _ y))))) =
      L.H (k + 1) (D.d k p.1.1) y +
        dualEval ω (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1)
          (f.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.1.2)))
          (degCast C _ (f.f _ y)) -
        dualEval ω (k + 1 - 1) (degCast C (by omega : k = k + 1 - 1)
          (f'.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2)))
          (degCast C _ (f'.f _ y))
    rw [smul_sub, smul_add, htc f p.1.2, htc f' p.2,
      dualEval_cast_left ω (by omega : k = k + 1 - 1),
      dualEval_cast_left ω (by omega : k = k + 1 - 1),
      degCast_trans, degCast_trans, dualEval_sub_left, dualEval_sub_left]
    have hhtpy := L.htpy k p.1.1 (degCast D (by omega : n + 1 - (k + 1) = n - k) y)
    rw [degCast_trans, degCast_d, degCast_trans, degCast_chainMap, degCast_chainMap,
      degCast_rfl] at hhtpy
    have hsub : L.H (k + 1) (D.d k p.1.1) y +
        dualEval ω k (f.f k p.1.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f.f (n + 1 - (k + 1)) y)) =
        signInt k • L.H k p.1.1 (degCast D (by omega : n + 1 - (k + 1) + 1 = n + 1 - k) (D.d (n + 1 - (k + 1)) y)) +
        dualEval ω k (f'.f k p.1.1) (degCast C (by omega : n + 1 - (k + 1) = n - k) (f'.f (n + 1 - (k + 1)) y)) := by
      rw [sub_eq_sub_iff_add_eq_add] at hhtpy
      exact hhtpy.trans (add_comm _ _)
    have hfin : ∀ h1 h2 t1 t2 u1 u2 : R,
        h2 + t1 = h1 + t2 →
        h1 + -u1 - -u2 = h2 + (t1 - u1) - (t2 - u2) := by
      intro h1 h2 t1 t2 u1 u2 hh
      calc h1 + -u1 - -u2 = (h1 + t2) + -u1 - t2 + u2 := by
            simp only [sub_eq_add_neg, neg_neg, add_assoc]
            rw [add_left_comm t2 (-u1), add_neg_cancel_left]
        _ = (h2 + t1) + -u1 - t2 + u2 := by rw [hh]
        _ = h2 + (t1 - u1) - (t2 - u2) := by
            simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    exact hfin _ _ _ _ _ _ hsub

/-- Chain isomorphism fib(projF' f f') -> fib(projF' (f - f') f') via ((x, c₁), c₂) |-> ((x, c₁ - c₂), c₂). -/
private def fibIso {C D : Cochain R} (f f' : ChainMap D C) :
    ChainMap (fib (projF' f f')) (fib (projF' (f.sub f') f')) where
  f k :=
    { toFun := fun p => ((p.1.1, p.1.2 - p.2), p.2)
      map_add' := fun p₁ p₂ => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact add_sub_add_comm p₁.1.2 p₂.1.2 p₁.2 p₂.2
        · rfl
      map_smul' := fun r p => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact (smul_sub r p.1.2 p.2).symm
        · rfl }
  comm k p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change degCast C (by omega : k = k + 1 - 1)
            ((f.f k p.1.1 - f'.f k p.1.1) -
              degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) (p.1.2 - p.2))) =
          degCast C (by omega : k = k + 1 - 1)
            (f.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.1.2)) -
          degCast C (by omega : k = k + 1 - 1)
            (f'.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2))
        rw [← map_sub (degCast C (by omega : k = k + 1 - 1))]
        congr 1
        rw [map_sub, map_sub]
        exact sub_sub_sub_comm (f.f k p.1.1) (f'.f k p.1.1) _ _
    · rfl

/-- Inverse chain isomorphism fib(projF' (f - f') f') -> fib(projF' f f') via ((x, u), v) |-> ((x, u + v), v). -/
private def fibIsoInv {C D : Cochain R} (f f' : ChainMap D C) :
    ChainMap (fib (projF' (f.sub f') f')) (fib (projF' f f')) where
  f k :=
    { toFun := fun p => ((p.1.1, p.1.2 + p.2), p.2)
      map_add' := fun p₁ p₂ => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact add_add_add_comm p₁.1.2 p₂.1.2 p₁.2 p₂.2
        · rfl
      map_smul' := fun r p => by
        apply Prod.ext
        · apply Prod.ext
          · rfl
          · exact (smul_add r p.1.2 p.2).symm
        · rfl }
  comm k p := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · change degCast C (by omega : k = k + 1 - 1)
            (f.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) (p.1.2 + p.2))) =
          degCast C (by omega : k = k + 1 - 1)
            ((f.f k p.1.1 - f'.f k p.1.1) -
              degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.1.2)) +
          degCast C (by omega : k = k + 1 - 1)
            (f'.f k p.1.1 - degCast C (by omega : k - 1 + 1 = k) (C.d (k - 1) p.2))
        rw [← map_add (degCast C (by omega : k = k + 1 - 1)), map_add, map_add]
        congr 1
        exact alg_iso_inv _ _ _ _
    · rfl

/-- Part 1: Self-gluing of a Lagrangian correspondence preserves Poincare duality. -/
theorem part1 {C D : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (f f' : ChainMap D C) (L : LagHomotopy ω f f')
    (hω : IsQuasiIso ω) (hη : IsQuasiIso (etaMap ω f f' L)) :
    IsQuasiIso (omegaEq ω f f' L) := by
  have hψ1 : IsQuasiIso (psiMap ω f f' L) := by
    apply dualFib_five_forward ω (projF' f f') f' (etaMap ω f f' L) (psiMap ω f f' L) 1 rfl
    · intro k p z
      change L.H k p.1 0 +
          dualEval ω (k - 1) p.2 (degCast C _ (f.f _ 0)) +
          signInt k • dualEval ω k (f'.f k p.1) (degCast C _ (degCast C _ z)) =
        (1 * signInt k) • dualEval ω k (f'.f k p.1) z
      rw [map_zero, map_zero, map_zero, dualEval_zero_right, add_zero, zero_add,
        degCast_trans, degCast_rfl, one_mul]
    · intro k p c y
      change L.H k p.1 y + dualEval ω (k - 1) p.2 _ - dualEval ω (k - 1) c _ =
        (L.H k p.1 y + dualEval ω (k - 1) p.2 _ + signInt k • dualEval ω k (f'.f k p.1) (degCast C _ 0)) -
          (1 : ℤ) • dualEval ω (k - 1) c _
      rw [map_zero, dualEval_zero_right, smul_zero, add_zero, one_zsmul]
      rfl
    · exact hω
    · exact hη
  have hψ2 : IsQuasiIso (compChain (psiMap ω f f' L) (fibIsoInv f f')) :=
    isQuasiIso_comp_iso (fibIso f f') (fibIsoInv f f')
      (fun _ p => Prod.ext (Prod.ext rfl (sub_add_cancel p.1.2 p.2)) rfl)
      (fun _ p => Prod.ext (Prod.ext rfl (add_sub_cancel_right p.1.2 p.2)) rfl)
      (psiMap ω f f' L) hψ1
  apply dualFib_five_backward ω (projF' (f.sub f') f') (f.sub f')
    (omegaEq ω f f' L) (compChain (psiMap ω f f' L) (fibIsoInv f f')) (-1) rfl
  · intro k p z
    change L.H k p.1 0 +
        dualEval ω (k - 1) p.2 (degCast C _ (f.f _ 0)) -
        signInt k • dualEval ω k (f'.f k p.1) (degCast C _ (degCast C _ z)) =
      ((-1) * signInt k) • dualEval ω k (f'.f k p.1) z
    rw [map_zero, map_zero, map_zero, dualEval_zero_right, add_zero, zero_sub,
      degCast_trans, degCast_rfl, neg_one_mul, neg_zsmul]
  · intro k p c y
    change L.H k p.1 y + dualEval ω (k - 1) (p.2 + c) _ - dualEval ω (k - 1) c _ =
      (L.H k p.1 y + dualEval ω (k - 1) p.2 _ - signInt k • dualEval ω k (f'.f k p.1) (degCast C _ 0)) -
        (-1 : ℤ) • dualEval ω (k - 1) c (degCast C _ (f.f _ y - f'.f _ y))
    rw [map_zero, dualEval_zero_right, smul_zero, sub_zero,
      dualEval_add_left, map_sub, dualEval_sub_right, neg_one_zsmul, sub_neg_eq_add]
    simp only [sub_eq_add_neg, add_assoc]
    rfl
  · exact hω
  · exact hψ2

end Part1

section Part2

variable {R : Type u} [CommRing R]

/-- Every cocycle in fib(id_C) is a coboundary. -/
private lemma fib_id_acyclic (C : Cochain R) (k : ℤ) (p : (fib (ChainMap.id C)).X (k + 1))
    (hp : (fib (ChainMap.id C)).d (k + 1) p = 0) :
    ∃ z : (fib (ChainMap.id C)).X k, (fib (ChainMap.id C)).d k z = p := by
  have hx : p.1 = degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p.2) := by
    have h2 := congrArg Prod.snd hp
    change degCast C (by omega : k + 1 = k + 1 + 1 - 1)
        (p.1 - degCast C (by omega : k + 1 - 1 + 1 = k + 1) (C.d (k + 1 - 1) p.2)) = 0 at h2
    have h3 := congrArg (degCast C (by omega : k + 1 + 1 - 1 = k + 1)) h2
    rw [degCast_trans, degCast_rfl, map_zero] at h3
    exact sub_eq_zero.mp h3
  refine ⟨fibMk (g := ChainMap.id C) (degCast C (by omega : k + 1 - 1 = k) p.2) 0, ?_⟩
  apply Prod.ext
  · change C.d k (degCast C (by omega : k + 1 - 1 = k) p.2) = p.1
    rw [degCast_d, hx]
  · change degCast C (by omega : k = k + 1 - 1)
        (degCast C (by omega : k + 1 - 1 = k) p.2 - degCast C _ (C.d (k - 1) 0)) = p.2
    rw [map_zero, map_zero, sub_zero, degCast_trans, degCast_rfl]

/-- Every cocycle in dualShift (fib (id_C)) (n + 1) is a coboundary. -/
private lemma dualShift_fib_id_acyclic (C : Cochain R) (n k : ℤ)
    (α : (dualShift (fib (ChainMap.id C)) (n + 1)).X (k + 1))
    (hα : (dualShift (fib (ChainMap.id C)) (n + 1)).d (k + 1) α = 0) :
    ∃ β : (dualShift (fib (ChainMap.id C)) (n + 1)).X k,
      (dualShift (fib (ChainMap.id C)) (n + 1)).d k β = α := by
  have hdeg : n + 1 - k - 1 = n + 1 - (k + 1) := by omega
  let β : (dualShift (fib (ChainMap.id C)) (n + 1)).X k :=
    { toFun := fun q => signInt k • ev α (fibMk (g := ChainMap.id C) (degCast C hdeg q.2) 0)
      map_add' := fun q₁ q₂ => by
        have h0 : fibMk (g := ChainMap.id C) (degCast C hdeg (q₁.2 + q₂.2)) 0 =
            fibMk (g := ChainMap.id C) (degCast C hdeg q₁.2) 0 +
            fibMk (g := ChainMap.id C) (degCast C hdeg q₂.2) 0 := by
          rw [map_add, ← fibMk_add, zero_add]
        change signInt k • ev α (fibMk (g := ChainMap.id C) (degCast C hdeg (q₁.2 + q₂.2)) 0) = _
        rw [h0, map_add, smul_add]
      map_smul' := fun r q => by
        have h0 : fibMk (g := ChainMap.id C) (degCast C hdeg (r • q.2)) 0 =
            r • fibMk (g := ChainMap.id C) (degCast C hdeg q.2) 0 := by
          rw [map_smul, ← fibMk_smul, smul_zero]
        change signInt k • ev α (fibMk (g := ChainMap.id C) (degCast C hdeg (r • q.2)) 0) = _
        rw [h0, map_smul, RingHom.id_apply, smul_comm] }
  refine ⟨β, ?_⟩
  apply ev_ext; intro u
  change signInt k • (signInt k • ev α (fibMk (g := ChainMap.id C)
      (degCast C hdeg (degCast (fib (ChainMap.id C)) _ ((fib (ChainMap.id C)).d _ u)).2) 0)) = ev α u
  rw [signInt_sq, degCast_fib_snd]
  change ev α (fibMk (g := ChainMap.id C) (degCast C hdeg (degCast C _ (degCast C _
      (u.1 - degCast C _ (C.d _ u.2))))) 0) = ev α u
  rw [degCast_trans, degCast_trans, degCast_rfl]
  have hsub : fibMk (g := ChainMap.id C) (u.1 - degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
        (C.d (n + 1 - (k + 1) - 1) u.2)) 0 =
      fibMk (g := ChainMap.id C) u.1 0 -
      fibMk (g := ChainMap.id C) (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
        (C.d (n + 1 - (k + 1) - 1) u.2)) 0 :=
    Prod.ext rfl (sub_zero 0).symm
  rw [hsub, map_sub]
  have hv := congrArg (fun (φ : (dualShift (fib (ChainMap.id C)) (n + 1)).X (k + 1 + 1)) =>
    ev φ (fibMk (g := ChainMap.id C)
      (degCast C (by omega : n + 1 - (k + 1) - 1 = n + 1 - (k + 1 + 1)) u.2) 0)) hα
  change signInt (k + 1) • ev α (degCast (fib (ChainMap.id C)) _
      ((fib (ChainMap.id C)).d _ (fibMk (g := ChainMap.id C) (degCast C _ u.2) 0))) = 0 at hv
  have hv2 := congrArg (fun r : R => signInt (k + 1) • r) hv
  rw [signInt_sq, smul_zero] at hv2
  have hd_u2 : degCast (fib (ChainMap.id C)) (by omega : n + 1 - (k + 1 + 1) + 1 = n + 1 - (k + 1))
      ((fib (ChainMap.id C)).d (n + 1 - (k + 1 + 1))
        (fibMk (g := ChainMap.id C)
          (degCast C (by omega : n + 1 - (k + 1) - 1 = n + 1 - (k + 1 + 1)) u.2) 0)) =
      fibMk (g := ChainMap.id C)
        (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
          (C.d (n + 1 - (k + 1) - 1) u.2)) 0 +
      fibMk (g := ChainMap.id C) 0 u.2 := by
    apply Prod.ext
    · rw [degCast_fib_fst]
      change degCast C _ (C.d _ (degCast C _ u.2)) = degCast C _ (C.d _ u.2) + 0
      rw [degCast_d, degCast_trans, add_zero]
    · rw [degCast_fib_snd]
      change degCast C _ (degCast C _ (degCast C _ u.2 - degCast C _ (C.d _ 0))) = 0 + u.2
      rw [map_zero, map_zero, sub_zero, degCast_trans, degCast_trans, degCast_rfl, zero_add]
  rw [hd_u2, map_add] at hv2
  have hneg : -ev α (fibMk (g := ChainMap.id C)
      (degCast C (by omega : n + 1 - (k + 1) - 1 + 1 = n + 1 - (k + 1))
        (C.d (n + 1 - (k + 1) - 1) u.2)) 0) = ev α (fibMk (g := ChainMap.id C) 0 u.2) :=
    neg_eq_of_add_eq_zero_right hv2
  rw [sub_eq_add_neg, hneg]
  conv_rhs => rw [fibMk_split u, map_add]

/-- Part 2: The identity self-correspondence f = f' = id_C is Lagrangian and yields
    an (n+1)-Poincare structure on fib(id_C - id_C). -/
theorem part2 {C : Cochain R} {n : ℤ}
    (ω : ChainMap C (dualShift C n)) (hω : IsQuasiIso ω) :
    IsQuasiIso (etaMap ω (ChainMap.id C) (ChainMap.id C) (LagHomotopy.zeroOfEq ω (ChainMap.id C))) ∧
    IsQuasiIso (omegaEq ω (ChainMap.id C) (ChainMap.id C) (LagHomotopy.zeroOfEq ω (ChainMap.id C))) := by
  have hη : IsQuasiIso (etaMap ω (ChainMap.id C) (ChainMap.id C)
      (LagHomotopy.zeroOfEq ω (ChainMap.id C))) := by
    constructor
    · intro k p hp _
      exact fib_id_acyclic C k p hp
    · intro k α hα
      rcases dualShift_fib_id_acyclic C n k α hα with ⟨β, hβ⟩
      exact ⟨0, β, map_zero _, by rw [map_zero, zero_add]; exact hβ⟩
  exact ⟨hη, part1 ω (ChainMap.id C) (ChainMap.id C) (LagHomotopy.zeroOfEq ω (ChainMap.id C)) hω hη⟩

end Part2

section Part3

private instance punitAddCommGroup : AddCommGroup PUnit where
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  nsmul _ _ := PUnit.unit
  zsmul _ _ := PUnit.unit

/-- Degree-k module of C^*(S^2; Z): Z in degrees 0 and 2, PUnit otherwise. -/
private def s2X : ℤ → Type
  | 0 => ℤ
  | 2 => ℤ
  | _ => PUnit

private instance s2AddCommGroup : ∀ k : ℤ, AddCommGroup (s2X k)
  | 0 => inferInstanceAs (AddCommGroup ℤ)
  | 2 => inferInstanceAs (AddCommGroup ℤ)
  | (n + 1 : ℕ) => match n with
    | 1 => inferInstanceAs (AddCommGroup ℤ)
    | 0 => punitAddCommGroup
    | _ + 2 => punitAddCommGroup
  | Int.negSucc _ => punitAddCommGroup

private lemma s2X_subsingleton {k : ℤ} (h0 : k ≠ 0) (h2 : k ≠ 2) (x : s2X k) :
    x = @Zero.zero (s2X k) (s2AddCommGroup k).toZero := by
  cases k with
  | ofNat n =>
    match n with
    | 0 => exact absurd rfl h0
    | 1 => cases x; rfl
    | 2 => exact absurd rfl h2
    | _ + 3 => cases x; rfl
  | negSucc _ => cases x; rfl

/-- Cochain complex C^*(S^2; Z) with zero differential. -/
private def s2C : Cochain ℤ where
  X := s2X
  addCommGroup := s2AddCommGroup
  module k := @AddCommGroup.toIntModule (s2X k) (s2AddCommGroup k)
  d _ := 0
  d_comp_d _ _ := rfl

private def intMulLin : ℤ →ₗ[ℤ] (ℤ →ₗ[ℤ] ℤ) where
  toFun a :=
    { toFun := fun b => a * b
      map_add' := mul_add a
      map_smul' := fun r b => by simp only [smul_eq_mul, RingHom.id_apply]; exact mul_left_comm a r b }
  map_add' a₁ a₂ := LinearMap.ext fun b => add_mul a₁ a₂ b
  map_smul' r a := LinearMap.ext fun b => by
    change (r * a) * b = r * (a * b)
    exact mul_assoc r a b

private def s2OmegaFun (k : ℤ) : s2C.X k →ₗ[ℤ] (dualShift s2C 2).X k :=
  if h0 : k = 0 then
    @Eq.rec ℤ 0 (fun m _ => s2C.X m →ₗ[ℤ] (dualShift s2C 2).X m) intMulLin k h0.symm
  else if h2 : k = 2 then
    @Eq.rec ℤ 2 (fun m _ => s2C.X m →ₗ[ℤ] (dualShift s2C 2).X m) intMulLin k h2.symm
  else 0

/-- Standard 2-Poincare duality map omega : C^*(S^2; Z) -> C^*(S^2; Z)^v[-2]. -/
private def s2Omega : ChainMap s2C (dualShift s2C 2) where
  f := s2OmegaFun
  comm k x := by
    apply ev_ext; intro y
    change signInt k • ev (s2OmegaFun k x) (degCast s2C _ (0 : s2C.X (2 - (k + 1) + 1))) =
      ev (s2OmegaFun (k + 1) (0 : s2C.X (k + 1))) y
    rw [map_zero, map_zero, smul_zero, map_zero, ev_zero]

private lemma s2Omega_qiso : IsQuasiIso s2Omega := by
  have hd0 : ∀ (k : ℤ) (α : (dualShift s2C 2).X k), (dualShift s2C 2).d k α = 0 := by
    intro k α; apply ev_ext; intro y
    change signInt k • ev α (degCast s2C _ (0 : s2C.X (2 - (k + 1) + 1))) = 0
    rw [map_zero, map_zero, smul_zero]
  have hinj : ∀ (m : ℤ) (x : s2C.X m), s2Omega.f m x = 0 → x = 0 := by
    intro m x hx
    by_cases h0 : m = 0
    · subst h0
      let x' : ℤ := x
      have h1 := congrArg (fun (φ : (dualShift s2C 2).X 0) => ev φ (1 : ℤ)) hx
      change x' * 1 = (0 : ℤ) at h1
      rw [mul_one] at h1
      exact h1
    · by_cases h2 : m = 2
      · subst h2
        let x' : ℤ := x
        have h1 := congrArg (fun (φ : (dualShift s2C 2).X 2) => ev φ (1 : ℤ)) hx
        change x' * 1 = (0 : ℤ) at h1
        rw [mul_one] at h1
        exact h1
      · exact s2X_subsingleton h0 h2 x
  have hsurj : ∀ (m : ℤ) (α : (dualShift s2C 2).X m), ∃ x : s2C.X m, s2Omega.f m x = α := by
    intro m α
    by_cases h0 : m = 0
    · subst h0
      let α' : ℤ →ₗ[ℤ] ℤ := ev α
      refine ⟨α' (1 : ℤ), ev_ext fun (b : ℤ) => ?_⟩
      change α' (1 : ℤ) * b = α' b
      have hb : b = b • (1 : ℤ) := (smul_eq_mul b 1).trans (mul_one b) |>.symm
      conv_rhs => rw [hb, map_smul, smul_eq_mul, mul_comm]
    · by_cases h2 : m = 2
      · subst h2
        let α' : ℤ →ₗ[ℤ] ℤ := ev α
        refine ⟨α' (1 : ℤ), ev_ext fun (b : ℤ) => ?_⟩
        change α' (1 : ℤ) * b = α' b
        have hb : b = b • (1 : ℤ) := (smul_eq_mul b 1).trans (mul_one b) |>.symm
        conv_rhs => rw [hb, map_smul, smul_eq_mul, mul_comm]
      · refine ⟨0, ev_ext fun y => ?_⟩
        have hy : y = 0 := s2X_subsingleton (by omega) (by omega) y
        rw [map_zero, hy, map_zero, map_zero]
  constructor
  · intro k x _ ⟨α, hα⟩
    rw [hd0] at hα
    exact ⟨0, (hinj (k + 1) x hα.symm).symm⟩
  · intro k α _
    rcases hsurj (k + 1) α with ⟨x, hx⟩
    exact ⟨x, 0, rfl, by rw [hx, hd0, add_zero]⟩

/-- Orientation-reversing involution f' : C^*(S^2; Z) -> C^*(S^2; Z),
    acting as +id in degree 0 and -id in degree 2. -/
private def s2Flip : ChainMap s2C s2C where
  f k :=
    if h0 : k = 0 then h0 ▸ (LinearMap.id : s2C.X 0 →ₗ[ℤ] s2C.X 0)
    else if h2 : k = 2 then h2 ▸ (-LinearMap.id : s2C.X 2 →ₗ[ℤ] s2C.X 2)
    else 0
  comm _ _ := (map_zero _).symm

private lemma s2Flip_inv (k : ℤ) (x : s2C.X k) : s2Flip.f k (s2Flip.f k x) = x := by
  by_cases h0 : k = 0
  · subst h0; rfl
  · by_cases h2 : k = 2
    · subst h2; exact neg_neg x
    · exact (s2X_subsingleton h0 h2 _).trans (s2X_subsingleton h0 h2 x).symm

/-- Every cocycle in dualShift (fib s2Flip) 3 is a coboundary. -/
private lemma dualShift_fib_s2Flip_acyclic (k : ℤ)
    (α : (dualShift (fib s2Flip) 3).X (k + 1))
    (hα : (dualShift (fib s2Flip) 3).d (k + 1) α = 0) :
    ∃ β : (dualShift (fib s2Flip) 3).X k,
      (dualShift (fib s2Flip) 3).d k β = α := by
  have hdeg : 3 - k - 1 = 3 - (k + 1) := by omega
  let β : (dualShift (fib s2Flip) 3).X k :=
    { toFun := fun q => signInt k • ev α (fibMk (g := s2Flip)
        (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg q.2)) 0)
      map_add' := fun q₁ q₂ => by
        have h0 : fibMk (g := s2Flip) (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg (q₁.2 + q₂.2))) 0 =
            fibMk (g := s2Flip) (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg q₁.2)) 0 +
            fibMk (g := s2Flip) (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg q₂.2)) 0 := by
          rw [map_add, map_add, ← fibMk_add, zero_add]
        change signInt k • ev α (fibMk (g := s2Flip) (s2Flip.f _ (degCast s2C hdeg (q₁.2 + q₂.2))) 0) = _
        rw [h0, map_add, smul_add]
      map_smul' := fun r q => by
        have h0 : fibMk (g := s2Flip) (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg (r • q.2))) 0 =
            r • fibMk (g := s2Flip) (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg q.2)) 0 := by
          rw [map_smul, map_smul]
          exact Prod.ext rfl (smul_zero r).symm
        change signInt k • ev α (fibMk (g := s2Flip) (s2Flip.f _ (degCast s2C hdeg (r • q.2))) 0) = _
        rw [h0, map_smul, RingHom.id_apply, smul_comm] }
  refine ⟨β, ?_⟩
  apply ev_ext; intro u
  change signInt k • (signInt k • ev α (fibMk (g := s2Flip)
      (s2Flip.f (3 - (k + 1)) (degCast s2C hdeg (degCast (fib s2Flip) _ ((fib s2Flip).d _ u)).2)) 0)) =
    ev α u
  rw [signInt_sq, degCast_fib_snd]
  change ev α (fibMk (g := s2Flip) (s2Flip.f _ (degCast s2C hdeg (degCast s2C _ (degCast s2C _
      (s2Flip.f _ u.1 - degCast s2C _ (0 : s2C.X _)))))) 0) = ev α u
  rw [map_zero, sub_zero, degCast_trans, degCast_trans, degCast_rfl, s2Flip_inv]
  have hv := congrArg (fun (φ : (dualShift (fib s2Flip) 3).X (k + 1 + 1)) =>
    ev φ (fibMk (g := s2Flip)
      (s2Flip.f (3 - (k + 1 + 1)) (degCast s2C (by omega : 3 - (k + 1) - 1 = 3 - (k + 1 + 1)) u.2)) 0)) hα
  change signInt (k + 1) • ev α (degCast (fib s2Flip) _
      ((fib s2Flip).d _ (fibMk (g := s2Flip) (s2Flip.f _ (degCast s2C _ u.2)) 0))) = 0 at hv
  have hv2 := congrArg (fun r : ℤ => signInt (k + 1) • r) hv
  rw [signInt_sq, smul_zero] at hv2
  have hd_u2 : degCast (fib s2Flip) (by omega : 3 - (k + 1 + 1) + 1 = 3 - (k + 1))
      ((fib s2Flip).d (3 - (k + 1 + 1))
        (fibMk (g := s2Flip)
          (s2Flip.f (3 - (k + 1 + 1)) (degCast s2C (by omega : 3 - (k + 1) - 1 = 3 - (k + 1 + 1)) u.2)) 0)) =
      fibMk (g := s2Flip) 0 u.2 := by
    apply Prod.ext
    · rw [degCast_fib_fst]; exact map_zero _
    · rw [degCast_fib_snd]
      change degCast s2C _ (degCast s2C _ (s2Flip.f _ (s2Flip.f _ (degCast s2C _ u.2)) - degCast s2C _ 0)) = u.2
      rw [s2Flip_inv, map_zero, sub_zero, degCast_trans, degCast_trans, degCast_rfl]
  rw [hd_u2] at hv2
  conv_rhs => rw [fibMk_split u, map_add, hv2, add_zero]

/-- Part 3: Without Lagrangian compatibility with omega, fib(f) ~ fib(f')^v[-3] does NOT
    imply that fib(f - f') is 3-Poincare. -/
theorem part3 :
    ∃ (C D : Cochain ℤ) (ω : ChainMap C (dualShift C 2))
      (f f' : ChainMap D C) (η : ChainMap (fib f) (dualShift (fib f') 3)),
      IsQuasiIso ω ∧ IsQuasiIso η ∧
      ¬ ∃ Ω : ChainMap (fib (f.sub f')) (dualShift (fib (f.sub f')) 3), IsQuasiIso Ω := by
  let η0 : ChainMap (fib (ChainMap.id s2C)) (dualShift (fib s2Flip) 3) :=
    { f := fun _ => 0
      comm := fun _ _ => by simp }
  refine ⟨s2C, s2C, s2Omega, ChainMap.id s2C, s2Flip, η0, s2Omega_qiso, ?_, ?_⟩
  · constructor
    · intro k p hp _
      exact fib_id_acyclic s2C k p hp
    · intro k α hα
      rcases dualShift_fib_s2Flip_acyclic k α hα with ⟨β, hβ⟩
      exact ⟨0, β, map_zero _, by rw [map_zero, zero_add]; exact hβ⟩
  · rintro ⟨Ω, hΩ⟩
    let g := (ChainMap.id s2C).sub s2Flip
    let x0 : (fib g).X 0 := ((1 : ℤ), PUnit.unit)
    have hx0 : (fib g).d 0 x0 = 0 := by
      apply Prod.ext
      · rfl
      · rfl
    let α : (dualShift (fib g) 3).X 0 := Ω.f 0 x0
    have hα : (dualShift (fib g) 3).d 0 α = 0 := by
      rw [Ω.comm, hx0, map_zero]
    let e3 : (fib g).X (3 - 0) := (PUnit.unit, (1 : ℤ))
    have h2 : (2 : ℤ) * ev α e3 = 0 := by
      have hv := congrArg (fun (φ : (dualShift (fib g) 3).X (0 + 1)) =>
        ev φ ((1 : ℤ), PUnit.unit)) hα
      change signInt 0 • ev α (degCast (fib g) (by omega : (3 : ℤ) - (0 + 1) + 1 = 3 - 0)
          ((fib g).d ((3 : ℤ) - (0 + 1)) ((1 : ℤ), PUnit.unit))) = 0 at hv
      have hs0 : signInt 0 = 1 := rfl
      have hd2 : degCast (fib g) (by omega : (3 : ℤ) - (0 + 1) + 1 = 3 - 0)
          ((fib g).d ((3 : ℤ) - (0 + 1)) ((1 : ℤ), PUnit.unit)) = (2 : ℤ) • e3 := by
        apply Prod.ext
        · rfl
        · rfl
      rw [hs0, one_zsmul, hd2, map_smul, smul_eq_mul] at hv
      exact hv
    have hα1 : ev α e3 = 0 := by omega
    have hα0 : α = 0 := by
      apply ev_ext; intro u
      rcases u with ⟨u1, m⟩
      cases u1
      let m' : ℤ := m
      have hm : ((PUnit.unit, m) : (fib g).X (3 - 0)) = m' • e3 :=
        Prod.ext rfl (mul_one m').symm
      rw [hm, map_smul, hα1, smul_zero, ev_zero]
    rcases qiso_inj_at hΩ 0 x0 hx0 0 (by rw [map_zero, map_zero]; exact hα0.symm) with ⟨z, hz⟩
    have h10 : (0 : ℤ) = 1 := by
      have hfst := congrArg Prod.fst hz
      rw [degCast_fib_fst] at hfst
      exact hfst
    omega

end Part3

end OMA.P_mo_436493

theorem OMA.solution : type_of% @OMA.S_mo_436493.main :=
  ⟨fun ω f f' L hω hη => OMA.P_mo_436493.part1 ω f f' L hω hη,
   fun ω hω => OMA.P_mo_436493.part2 ω hω,
   OMA.P_mo_436493.part3⟩
