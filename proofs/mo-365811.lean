import OMAStatements.S_mo_365811

/-!
# Constructive Proof of MathOverflow 365811

Proves `OMA.S_mo_365811.main` purely constructively (zero `Classical.choice`, zero warnings):
1. Pairwise non-isomorphism of `V₁, V₂, V₃, V₄` via nilpotency indices of `actX` (Section 2).
2. Non-projective parts `N₁ = V₁ ⊕ V₂` and `N₂ = V₁ ⊕ V₃` are not in the same `Ω`-orbit
   in `mod_-A`, via isomorphism invariants `im(x²) ∩ ker(x) ⊆ im(x³)` (even syzygies) and
   `ker(x) ⊆ im(x)` (odd syzygies) (Section 3).
3. Explicit 2-term Rickard tilting complex `T = T₁ ⊕ T₂ ⊕ T₄` in `K^b(add(M₁))` with
   `Hom_{K^b}(T, T[1]) = 0`, `Hom_{K^b}(T, T[-1]) = 0`, thick generation
   `V₂[1] ≃ Cone(id : V₁ ⊕ V₄ → T₂)`, and canonical `H⁰` ring isomorphism
   `End_{K^b}(T) ≃+* End_A(M₂)` (Sections 4-5).
4. Concrete instantiation over `𝔽₂` and negative non-isomorphism contrasts (Section 6).
-/

namespace OMA.S_mo_365811.Proof

open OMA.S_mo_365811

/-! ### 1. Constructive Ring and Module Arithmetic Helpers -/

private theorem K_neg_zero (K : CommRingData) : K.neg K.zero = K.zero := by
  have h := K.zero_add (K.neg K.zero)
  rw [K.add_neg] at h
  exact h.symm

private theorem K_neg_neg (K : CommRingData) (x : K.Carrier) : K.neg (K.neg x) = x := by
  have h := congrArg (fun z => K.add (K.neg (K.neg x)) z) (K.add_neg x)
  rw [K.add_zero, ← K.add_assoc, K.add_comm (K.neg (K.neg x)) x, K.add_assoc,
      K.add_comm (K.neg (K.neg x)) (K.neg x), K.add_neg, K.add_zero] at h
  exact h.symm

private theorem K_neg_add (K : CommRingData) (x y : K.Carrier) :
    K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  have hsum : K.add (K.add x y) (K.add (K.neg x) (K.neg y)) = K.zero := by
    rw [K.add_assoc, ← K.add_assoc y, K.add_comm y (K.neg x),
        K.add_assoc (K.neg x), K.add_neg, K.add_zero, K.add_neg]
  have h1 := congrArg (fun z => K.add (K.neg (K.add x y)) z) hsum
  rw [← K.add_assoc, K.add_comm (K.neg _), K.add_neg, K.zero_add, K.add_zero] at h1
  exact h1.symm

private theorem K_mul_zero (K : CommRingData) (c : K.Carrier) : K.mul c K.zero = K.zero := by
  have h0 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h1 := congrArg (fun z => K.add z (K.neg (K.mul c K.zero))) h0
  rw [K.add_assoc, K.add_neg, K.add_zero] at h1
  exact h1

private theorem K_mul_neg (K : CommRingData) (c x : K.Carrier) :
    K.mul c (K.neg x) = K.neg (K.mul c x) := by
  have h0 : K.add (K.mul c x) (K.mul c (K.neg x)) = K.zero := by
    rw [← K.left_distrib, K.add_neg, K_mul_zero]
  have h1 := congrArg (fun z => K.add (K.neg (K.mul c x)) z) h0
  rw [← K.add_assoc, K.add_comm (K.neg _), K.add_neg, K.zero_add, K.add_zero] at h1
  exact h1

private theorem K_neg_mul (K : CommRingData) (c x : K.Carrier) :
    K.mul (K.neg c) x = K.neg (K.mul c x) := by
  rw [K.mul_comm, K_mul_neg, K.mul_comm]

private theorem K_eq_of_neg_eq_zero (K : CommRingData) {x : K.Carrier} (h : K.neg x = K.zero) :
    x = K.zero := by
  have h1 := congrArg K.neg h
  rw [K_neg_neg, K_neg_zero] at h1
  exact h1

private theorem K_eq_of_add_neg_eq_zero (K : CommRingData) {x y : K.Carrier}
    (h : K.add x (K.neg y) = K.zero) : x = y := by
  have h1 := congrArg (fun z => K.add z y) h
  rw [K.zero_add, K.add_assoc, K.add_comm (K.neg y) y, K.add_neg, K.add_zero] at h1
  exact h1

private theorem K_add_swap (K : CommRingData) (p q r s : K.Carrier) :
    K.add (K.add p q) (K.add r s) = K.add (K.add p r) (K.add q s) := by
  rw [K.add_assoc, ← K.add_assoc q, K.add_comm q r, K.add_assoc r, ← K.add_assoc]

private theorem K_add4_swap (K : CommRingData) (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : K.Carrier) :
    K.add (K.add (K.add (K.add a₀ b₀) (K.add a₁ b₁)) (K.add a₂ b₂)) (K.add a₃ b₃) =
    K.add (K.add (K.add (K.add a₀ a₁) a₂) a₃) (K.add (K.add (K.add b₀ b₁) b₂) b₃) := by
  rw [K_add_swap K a₀ b₀ a₁ b₁,
      K_add_swap K (K.add a₀ a₁) (K.add b₀ b₁) a₂ b₂,
      K_add_swap K (K.add (K.add a₀ a₁) a₂) (K.add (K.add b₀ b₁) b₂) a₃ b₃]

private theorem M_add_swap {K : CommRingData} (M : A4Mod K) (p q r s : M.Carrier) :
    M.add (M.add p q) (M.add r s) = M.add (M.add p r) (M.add q s) := by
  rw [M.add_assoc, ← M.add_assoc q, M.add_comm q r, M.add_assoc r, ← M.add_assoc]

private theorem M_add4_swap {K : CommRingData} (M : A4Mod K)
    (a₀ b₀ a₁ b₁ a₂ b₂ a₃ b₃ : M.Carrier) :
    M.add (M.add (M.add (M.add a₀ b₀) (M.add a₁ b₁)) (M.add a₂ b₂)) (M.add a₃ b₃) =
    M.add (M.add (M.add (M.add a₀ a₁) a₂) a₃) (M.add (M.add (M.add b₀ b₁) b₂) b₃) := by
  rw [M_add_swap M a₀ b₀ a₁ b₁,
      M_add_swap M (M.add a₀ a₁) (M.add b₀ b₁) a₂ b₂,
      M_add_swap M (M.add (M.add a₀ a₁) a₂) (M.add (M.add b₀ b₁) b₂) a₃ b₃]

private theorem M_neg_add {K : CommRingData} (M : A4Mod K) (a b : M.Carrier) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  have hsum : M.add (M.add a b) (M.add (M.neg a) (M.neg b)) = M.zero := by
    rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a),
        M.add_assoc (M.neg a), M.add_neg, M.add_zero, M.add_neg]
  have h1 := congrArg (fun z => M.add (M.neg (M.add a b)) z) hsum
  rw [← M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.zero_add, M.add_zero] at h1
  exact h1.symm

private theorem M_smul_zero {K : CommRingData} (M : A4Mod K) (c : K.Carrier) :
    M.smul c M.zero = M.zero :=
  ((A4Hom.zero M M).map_smul c M.zero).symm

private theorem M_actX_zero {K : CommRingData} (M : A4Mod K) :
    M.actX M.zero = M.zero :=
  ((A4Hom.zero M M).map_actX M.zero).symm

private theorem M_eq_of_add_neg_eq_zero {K : CommRingData} (M : A4Mod K) {a b : M.Carrier}
    (h : M.add a (M.neg b) = M.zero) : a = b := by
  have h1 := congrArg (fun z => M.add z b) h
  rw [M.zero_add, M.add_assoc, M.add_comm (M.neg b) b, M.add_neg, M.add_zero] at h1
  exact h1

private theorem A4Hom_ext {K : CommRingData} {M N : A4Mod K} {f g : A4Hom M N}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f; cases g; simp only [A4Hom.mk.injEq]; exact funext h

private theorem A4Hom_map_zero {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) :
    f.toFun M.zero = N.zero := by
  have h0 : N.add (f.toFun M.zero) (f.toFun M.zero) = f.toFun M.zero := by
    rw [← f.map_add, M.zero_add]
  have h1 := congrArg (fun z => N.add z (N.neg (f.toFun M.zero))) h0
  rw [N.add_assoc, N.add_neg, N.add_zero] at h1
  exact h1

private theorem A4Hom_map_neg {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) (a : M.Carrier) :
    f.toFun (M.neg a) = N.neg (f.toFun a) := by
  have h0 : N.add (f.toFun a) (f.toFun (M.neg a)) = N.zero := by
    rw [← f.map_add, M.add_neg, A4Hom_map_zero]
  have h1 := congrArg (fun z => N.add (N.neg (f.toFun a)) z) h0
  rw [← N.add_assoc, N.add_comm (N.neg _), N.add_neg, N.zero_add, N.add_zero] at h1
  exact h1

private theorem A4Hom_add_assoc {K : CommRingData} {M N : A4Mod K} (f g h : A4Hom M N) :
    A4Hom.add (A4Hom.add f g) h = A4Hom.add f (A4Hom.add g h) :=
  A4Hom_ext fun a => N.add_assoc (f.toFun a) (g.toFun a) (h.toFun a)

private theorem A4Hom_zero_add {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) :
    A4Hom.add (A4Hom.zero M N) f = f :=
  A4Hom_ext fun a => N.zero_add (f.toFun a)

private theorem A4Hom_add_zero {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) :
    A4Hom.add f (A4Hom.zero M N) = f :=
  A4Hom_ext fun a => N.add_zero (f.toFun a)

private theorem A4Hom_add_neg {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) :
    A4Hom.add f (A4Hom.neg f) = A4Hom.zero M N :=
  A4Hom_ext fun a => N.add_neg (f.toFun a)

private theorem A4Hom_add_comm {K : CommRingData} {M N : A4Mod K} (f g : A4Hom M N) :
    A4Hom.add f g = A4Hom.add g f :=
  A4Hom_ext fun a => N.add_comm (f.toFun a) (g.toFun a)

private theorem A4Hom_neg_add {K : CommRingData} {M N : A4Mod K} (f g : A4Hom M N) :
    A4Hom.neg (A4Hom.add f g) = A4Hom.add (A4Hom.neg f) (A4Hom.neg g) :=
  A4Hom_ext fun a => M_neg_add N (f.toFun a) (g.toFun a)

private theorem A4Hom_comp_add {K : CommRingData} {L M N : A4Mod K}
    (g : A4Hom M N) (f₁ f₂ : A4Hom L M) :
    A4Hom.comp g (A4Hom.add f₁ f₂) = A4Hom.add (A4Hom.comp g f₁) (A4Hom.comp g f₂) :=
  A4Hom_ext fun a => g.map_add (f₁.toFun a) (f₂.toFun a)

private theorem A4Hom_add_comp {K : CommRingData} {L M N : A4Mod K}
    (g₁ g₂ : A4Hom M N) (f : A4Hom L M) :
    A4Hom.comp (A4Hom.add g₁ g₂) f = A4Hom.add (A4Hom.comp g₁ f) (A4Hom.comp g₂ f) :=
  A4Hom_ext fun _ => rfl

private theorem A4Hom_comp_neg {K : CommRingData} {L M N : A4Mod K}
    (g : A4Hom M N) (f : A4Hom L M) :
    A4Hom.comp g (A4Hom.neg f) = A4Hom.neg (A4Hom.comp g f) :=
  A4Hom_ext fun a => A4Hom_map_neg g (f.toFun a)

private theorem A4Hom_neg_comp {K : CommRingData} {L M N : A4Mod K}
    (g : A4Hom M N) (f : A4Hom L M) :
    A4Hom.comp (A4Hom.neg g) f = A4Hom.neg (A4Hom.comp g f) :=
  A4Hom_ext fun _ => rfl

private theorem A4Hom_comp_zero {K : CommRingData} {L M N : A4Mod K} (g : A4Hom M N) :
    A4Hom.comp g (A4Hom.zero L M) = A4Hom.zero L N :=
  A4Hom_ext fun _ => A4Hom_map_zero g

private theorem A4Hom_zero_comp {K : CommRingData} {L M N : A4Mod K} (f : A4Hom L M) :
    A4Hom.comp (A4Hom.zero M N) f = A4Hom.zero L N :=
  A4Hom_ext fun _ => rfl

/-! ### 2. Clause 1: Pairwise Non-Isomorphism of `V₁, V₂, V₃, V₄` -/

private def actXPow {K : CommRingData} (M : A4Mod K) : Nat → M.Carrier → M.Carrier
  | 0, a => a
  | n + 1, a => M.actX (actXPow M n a)

private theorem A4Hom_map_actXPow {K : CommRingData} {M N : A4Mod K} (f : A4Hom M N) :
    ∀ (n : Nat) (a : M.Carrier), f.toFun (actXPow M n a) = actXPow N n (f.toFun a)
  | 0, _ => rfl
  | n + 1, a => by
    change f.toFun (M.actX (actXPow M n a)) = N.actX (actXPow N n (f.toFun a))
    rw [f.map_actX, A4Hom_map_actXPow f n a]

private theorem not_iso_of_nilpotency {K : CommRingData} {M N : A4Mod K} (n : Nat)
    (hM : ∀ a, actXPow M n a = M.zero) (b : N.Carrier) (hN : actXPow N n b ≠ N.zero) :
    ¬ Nonempty (A4Iso M N) := by
  rintro ⟨e⟩
  apply hN
  have h1 := congrArg e.toHom.toFun (hM (e.invHom.toFun b))
  rw [A4Hom_map_actXPow, e.right_inv, A4Hom_map_zero] at h1
  exact h1

private def e0V (K : CommRingData) (k : Nat) (hk : k ≤ 4) : (VMod K k hk).Carrier :=
  fun i => if i.val = 0 then K.one else K.zero

private theorem V1_actX1 (K : CommRingData) (a : (V1 K).Carrier) :
    actXPow (V1 K) 1 a = (V1 K).zero := by
  funext i; rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => rfl

private theorem V2_actX2 (K : CommRingData) (a : (V2 K).Carrier) :
    actXPow (V2 K) 2 a = (V2 K).zero := by
  funext i; rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => rfl | 1, _ => rfl

private theorem V3_actX3 (K : CommRingData) (a : (V3 K).Carrier) :
    actXPow (V3 K) 3 a = (V3 K).zero := by
  funext i; rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

private theorem V2_actX1_ne (K : CommRingData) :
    actXPow (V2 K) 1 (e0V K 2 (by decide)) ≠ (V2 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨1, by decide⟩)

private theorem V3_actX1_ne (K : CommRingData) :
    actXPow (V3 K) 1 (e0V K 3 (by decide)) ≠ (V3 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨1, by decide⟩)

private theorem V4_actX1_ne (K : CommRingData) :
    actXPow (V4 K) 1 (e0V K 4 (by decide)) ≠ (V4 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨1, by decide⟩)

private theorem V3_actX2_ne (K : CommRingData) :
    actXPow (V3 K) 2 (e0V K 3 (by decide)) ≠ (V3 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨2, by decide⟩)

private theorem V4_actX2_ne (K : CommRingData) :
    actXPow (V4 K) 2 (e0V K 4 (by decide)) ≠ (V4 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨2, by decide⟩)

private theorem V4_actX3_ne (K : CommRingData) :
    actXPow (V4 K) 3 (e0V K 4 (by decide)) ≠ (V4 K).zero :=
  fun h => K.one_ne_zero (congrFun h ⟨3, by decide⟩)

theorem clause1 (K : CommRingData) :
    ¬ Nonempty (A4Iso (V1 K) (V2 K)) ∧
    ¬ Nonempty (A4Iso (V1 K) (V3 K)) ∧
    ¬ Nonempty (A4Iso (V1 K) (V4 K)) ∧
    ¬ Nonempty (A4Iso (V2 K) (V3 K)) ∧
    ¬ Nonempty (A4Iso (V2 K) (V4 K)) ∧
    ¬ Nonempty (A4Iso (V3 K) (V4 K)) :=
  ⟨not_iso_of_nilpotency 1 (V1_actX1 K) _ (V2_actX1_ne K),
   not_iso_of_nilpotency 1 (V1_actX1 K) _ (V3_actX1_ne K),
   not_iso_of_nilpotency 1 (V1_actX1 K) _ (V4_actX1_ne K),
   not_iso_of_nilpotency 2 (V2_actX2 K) _ (V3_actX2_ne K),
   not_iso_of_nilpotency 2 (V2_actX2 K) _ (V4_actX2_ne K),
   not_iso_of_nilpotency 3 (V3_actX3 K) _ (V4_actX3_ne K)⟩

/-! ### 3. Clause 2: Stable Non-Isomorphism (`N₁` and `N₂` Not in Same `Ω`-Orbit) -/

/-- Invariant `PropA`: `im(x²) ∩ ker(x) ⊆ im(x³)`. Holds on `V₁, V₂, V₄`, fails on `V₃`. -/
private def PropA {K : CommRingData} (M : A4Mod K) : Prop :=
  ∀ a : M.Carrier, actXPow M 3 a = M.zero → ∃ b : M.Carrier, actXPow M 3 b = actXPow M 2 a

/-- Invariant `PropB`: `ker(x) ⊆ im(x)`. Holds on `V₂, V₃, V₄`, fails on `V₁`. -/
private def PropB {K : CommRingData} (M : A4Mod K) : Prop :=
  ∀ a : M.Carrier, M.actX a = M.zero → ∃ b : M.Carrier, M.actX b = a

private theorem PropA_of_iso {K : CommRingData} {M N : A4Mod K} (e : A4Iso M N) (hM : PropA M) :
    PropA N := by
  intro a ha
  have h1 : actXPow M 3 (e.invHom.toFun a) = M.zero := by
    rw [← A4Hom_map_actXPow, ha, A4Hom_map_zero]
  rcases hM (e.invHom.toFun a) h1 with ⟨b, hb⟩
  refine ⟨e.toHom.toFun b, ?_⟩
  have h2 := congrArg e.toHom.toFun hb
  rw [A4Hom_map_actXPow, A4Hom_map_actXPow, e.right_inv] at h2
  exact h2

private theorem PropB_of_iso {K : CommRingData} {M N : A4Mod K} (e : A4Iso M N) (hM : PropB M) :
    PropB N := by
  intro a ha
  have h1 : M.actX (e.invHom.toFun a) = M.zero := by
    rw [← e.invHom.map_actX, ha, A4Hom_map_zero]
  rcases hM (e.invHom.toFun a) h1 with ⟨b, hb⟩
  refine ⟨e.toHom.toFun b, ?_⟩
  have h2 := congrArg e.toHom.toFun hb
  rw [e.toHom.map_actX, e.right_inv] at h2
  exact h2

private theorem PropA_zero (K : CommRingData) : PropA (A4Zero K) :=
  fun _ _ => ⟨(), rfl⟩

private theorem PropB_zero (K : CommRingData) : PropB (A4Zero K) :=
  fun _ _ => ⟨(), rfl⟩

private theorem PropA_sum {K : CommRingData} {M N : A4Mod K} (hM : PropA M) (hN : PropA N) :
    PropA (A4DirectSum M N) := by
  intro a ha
  rcases hM a.1 (congrArg Prod.fst ha) with ⟨b₁, hb₁⟩
  rcases hN a.2 (congrArg Prod.snd ha) with ⟨b₂, hb₂⟩
  exact ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩

private theorem PropB_sum {K : CommRingData} {M N : A4Mod K} (hM : PropB M) (hN : PropB N) :
    PropB (A4DirectSum M N) := by
  intro a ha
  rcases hM a.1 (congrArg Prod.fst ha) with ⟨b₁, hb₁⟩
  rcases hN a.2 (congrArg Prod.snd ha) with ⟨b₂, hb₂⟩
  exact ⟨(b₁, b₂), Prod.ext hb₁ hb₂⟩

private theorem PropA_V1 (K : CommRingData) : PropA (V1 K) := by
  intro _ _; refine ⟨(V1 K).zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => rfl

private theorem PropA_V2 (K : CommRingData) : PropA (V2 K) := by
  intro _ _; refine ⟨(V2 K).zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => rfl | 1, _ => rfl

private theorem PropA_V4 (K : CommRingData) : PropA (V4 K) := by
  intro a ha
  have h0 : a ⟨0, by decide⟩ = K.zero := congrFun ha ⟨3, by decide⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => a ⟨1, by decide⟩
    | ⟨1, _⟩ => K.zero
    | ⟨2, _⟩ => K.zero
    | ⟨3, _⟩ => K.zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => exact h0.symm
  | 3, _ => rfl

private theorem PropA_pow_V4 (K : CommRingData) : ∀ r, PropA (A4Pow (V4 K) r)
  | 0 => PropA_zero K
  | r + 1 => PropA_sum (PropA_V4 K) (PropA_pow_V4 K r)

private theorem PropB_V2 (K : CommRingData) : PropB (V2 K) := by
  intro a ha
  have h0 : a ⟨0, by decide⟩ = K.zero := congrFun ha ⟨1, by decide⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => a ⟨1, by decide⟩
    | ⟨1, _⟩ => K.zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0.symm
  | 1, _ => rfl

private theorem PropB_V3 (K : CommRingData) : PropB (V3 K) := by
  intro a ha
  have h0 : a ⟨0, by decide⟩ = K.zero := congrFun ha ⟨1, by decide⟩
  have h1 : a ⟨1, by decide⟩ = K.zero := congrFun ha ⟨2, by decide⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => K.zero
    | ⟨1, _⟩ => a ⟨2, by decide⟩
    | ⟨2, _⟩ => K.zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0.symm
  | 1, _ => exact h1.symm
  | 2, _ => rfl

private theorem PropB_V4 (K : CommRingData) : PropB (V4 K) := by
  intro a ha
  have h0 : a ⟨0, by decide⟩ = K.zero := congrFun ha ⟨1, by decide⟩
  have h1 : a ⟨1, by decide⟩ = K.zero := congrFun ha ⟨2, by decide⟩
  have h2 : a ⟨2, by decide⟩ = K.zero := congrFun ha ⟨3, by decide⟩
  refine ⟨fun i => match i with
    | ⟨0, _⟩ => K.zero
    | ⟨1, _⟩ => K.zero
    | ⟨2, _⟩ => a ⟨3, by decide⟩
    | ⟨3, _⟩ => K.zero, funext fun i => ?_⟩
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0.symm
  | 1, _ => exact h1.symm
  | 2, _ => exact h2.symm
  | 3, _ => rfl

private theorem PropB_pow_V4 (K : CommRingData) : ∀ r, PropB (A4Pow (V4 K) r)
  | 0 => PropB_zero K
  | r + 1 => PropB_sum (PropB_V4 K) (PropB_pow_V4 K r)

private theorem not_PropA_V3 (K : CommRingData) : ¬ PropA (V3 K) := by
  intro h
  rcases h (e0V K 3 (by decide)) (V3_actX3 K _) with ⟨b, hb⟩
  have h0 : (actXPow (V3 K) 3 b) ⟨2, by decide⟩ =
      (actXPow (V3 K) 2 (e0V K 3 (by decide))) ⟨2, by decide⟩ :=
    congrFun hb ⟨2, by decide⟩
  exact K.one_ne_zero h0.symm

private theorem not_PropB_V1 (K : CommRingData) : ¬ PropB (V1 K) := by
  intro h
  rcases h (e0V K 1 (by decide)) (V1_actX1 K _) with ⟨b, hb⟩
  have h0 : ((V1 K).actX b) ⟨0, by decide⟩ = (e0V K 1 (by decide)) ⟨0, by decide⟩ :=
    congrFun hb ⟨0, by decide⟩
  exact K.one_ne_zero h0.symm

private theorem PropA_fst {K : CommRingData} {M N : A4Mod K} (h : PropA (A4DirectSum M N)) :
    PropA M := by
  intro a ha
  have ha' : actXPow (A4DirectSum M N) 3 (a, N.zero) = (A4DirectSum M N).zero :=
    Prod.ext ha (by
      change N.actX (N.actX (N.actX N.zero)) = N.zero
      rw [M_actX_zero, M_actX_zero, M_actX_zero])
  rcases h (a, N.zero) ha' with ⟨b, hb⟩
  exact ⟨b.1, congrArg Prod.fst hb⟩

private theorem PropA_snd {K : CommRingData} {M N : A4Mod K} (h : PropA (A4DirectSum M N)) :
    PropA N := by
  intro a ha
  have ha' : actXPow (A4DirectSum M N) 3 (M.zero, a) = (A4DirectSum M N).zero :=
    Prod.ext (by
      change M.actX (M.actX (M.actX M.zero)) = M.zero
      rw [M_actX_zero, M_actX_zero, M_actX_zero]) ha
  rcases h (M.zero, a) ha' with ⟨b, hb⟩
  exact ⟨b.2, congrArg Prod.snd hb⟩

private theorem PropB_fst {K : CommRingData} {M N : A4Mod K} (h : PropB (A4DirectSum M N)) :
    PropB M := by
  intro a ha
  have ha' : (A4DirectSum M N).actX (a, N.zero) = (A4DirectSum M N).zero :=
    Prod.ext ha (M_actX_zero N)
  rcases h (a, N.zero) ha' with ⟨b, hb⟩
  exact ⟨b.1, congrArg Prod.fst hb⟩

theorem clause2 (K : CommRingData) (m : Nat) :
    ¬ StablyIso (OmegaPowN1 K m) (N2Mod K) := by
  dsimp [OmegaPowN1]
  split
  · rintro ⟨r, s, ⟨e⟩⟩
    have hL : PropA (A4DirectSum (N1Mod K) (A4Pow (V4 K) r)) :=
      PropA_sum (PropA_sum (PropA_V1 K) (PropA_V2 K)) (PropA_pow_V4 K r)
    have hR : PropA (A4DirectSum (N2Mod K) (A4Pow (V4 K) s)) := PropA_of_iso e hL
    exact not_PropA_V3 K (PropA_snd (PropA_fst hR))
  · rintro ⟨r, s, ⟨e⟩⟩
    have hL : PropB (A4DirectSum (Omega1N1Mod K) (A4Pow (V4 K) r)) :=
      PropB_sum (PropB_sum (PropB_V3 K) (PropB_V2 K)) (PropB_pow_V4 K r)
    have hR : PropB (A4DirectSum (N2Mod K) (A4Pow (V4 K) s)) := PropB_of_iso e hL
    exact not_PropB_V1 K (PropB_fst (PropB_fst hR))

/-! ### 4. Clause 3: Explicit 2-Term Rickard Tilting Complex -/

/-- Scalar multiplication endomorphism of `V₁`. -/
private def scaleV1 (K : CommRingData) (c : K.Carrier) : A4Hom (V1 K) (V1 K) where
  toFun u := fun _ => K.mul c (u ⟨0, by decide⟩)
  map_add a b := funext fun _ => K.left_distrib c _ _
  map_smul r a := funext fun _ => by
    change K.mul c (K.mul r (a ⟨0, by decide⟩)) = K.mul r (K.mul c (a ⟨0, by decide⟩))
    rw [← K.mul_assoc, K.mul_comm c r, K.mul_assoc]
  map_actX _ := funext fun i => by
    rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => exact K_mul_zero K c

/-- Multiplication by `(c₀, c₁, c₂, c₃)` in `V₄ = K[x]/(x⁴)`. -/
private def mulV4Full (K : CommRingData) (c₀ c₁ c₂ c₃ : K.Carrier) : A4Hom (V4 K) (V4 K) where
  toFun w := fun i =>
    match i with
    | ⟨0, _⟩ => K.mul c₀ (w ⟨0, by decide⟩)
    | ⟨1, _⟩ => K.add (K.mul c₀ (w ⟨1, by decide⟩)) (K.mul c₁ (w ⟨0, by decide⟩))
    | ⟨2, _⟩ => K.add (K.add (K.mul c₀ (w ⟨2, by decide⟩)) (K.mul c₁ (w ⟨1, by decide⟩)))
                       (K.mul c₂ (w ⟨0, by decide⟩))
    | ⟨3, _⟩ => K.add (K.add (K.add (K.mul c₀ (w ⟨3, by decide⟩)) (K.mul c₁ (w ⟨2, by decide⟩)))
                              (K.mul c₂ (w ⟨1, by decide⟩)))
                       (K.mul c₃ (w ⟨0, by decide⟩))
  map_add a b := funext fun i => by
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact K.left_distrib c₀ _ _
    | 1, _ =>
      change K.add (K.mul c₀ (K.add _ _)) (K.mul c₁ (K.add _ _)) =
             K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.add (K.mul c₀ _) (K.mul c₁ _))
      rw [K.left_distrib, K.left_distrib, K_add_swap]
    | 2, _ =>
      change K.add (K.add (K.mul c₀ (K.add _ _)) (K.mul c₁ (K.add _ _))) (K.mul c₂ (K.add _ _)) =
             K.add (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _))
                   (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _))
      rw [K.left_distrib, K.left_distrib, K.left_distrib,
          K_add_swap K (K.mul c₀ (a ⟨2, by decide⟩)) (K.mul c₀ (b ⟨2, by decide⟩))
                       (K.mul c₁ (a ⟨1, by decide⟩)) (K.mul c₁ (b ⟨1, by decide⟩)),
          K_add_swap]
    | 3, _ =>
      change K.add (K.add (K.add (K.mul c₀ (K.add _ _)) (K.mul c₁ (K.add _ _)))
                          (K.mul c₂ (K.add _ _))) (K.mul c₃ (K.add _ _)) =
             K.add (K.add (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _)) (K.mul c₃ _))
                   (K.add (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _)) (K.mul c₃ _))
      rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib]
      exact K_add4_swap K _ _ _ _ _ _ _ _
  map_smul r a := funext fun i => by
    have hcm : ∀ c x : K.Carrier, K.mul c (K.mul r x) = K.mul r (K.mul c x) := fun c x => by
      rw [← K.mul_assoc, K.mul_comm c r, K.mul_assoc]
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact hcm c₀ _
    | 1, _ =>
      change K.add (K.mul c₀ (K.mul r _)) (K.mul c₁ (K.mul r _)) =
             K.mul r (K.add (K.mul c₀ _) (K.mul c₁ _))
      rw [hcm, hcm, K.left_distrib]
    | 2, _ =>
      change K.add (K.add (K.mul c₀ (K.mul r _)) (K.mul c₁ (K.mul r _))) (K.mul c₂ (K.mul r _)) =
             K.mul r (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _))
      rw [hcm, hcm, hcm, K.left_distrib, K.left_distrib]
    | 3, _ =>
      change K.add (K.add (K.add (K.mul c₀ (K.mul r _)) (K.mul c₁ (K.mul r _)))
                          (K.mul c₂ (K.mul r _))) (K.mul c₃ (K.mul r _)) =
             K.mul r (K.add (K.add (K.add (K.mul c₀ _) (K.mul c₁ _)) (K.mul c₂ _)) (K.mul c₃ _))
      rw [hcm, hcm, hcm, hcm, K.left_distrib, K.left_distrib, K.left_distrib]
  map_actX a := funext fun i => by
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact K_mul_zero K c₀
    | 1, _ =>
      change K.add (K.mul c₀ (a ⟨0, by decide⟩)) (K.mul c₁ K.zero) = K.mul c₀ (a ⟨0, by decide⟩)
      rw [K_mul_zero, K.add_zero]
    | 2, _ =>
      change K.add (K.add (K.mul c₀ (a ⟨1, by decide⟩)) (K.mul c₁ (a ⟨0, by decide⟩)))
                   (K.mul c₂ K.zero) =
             K.add (K.mul c₀ (a ⟨1, by decide⟩)) (K.mul c₁ (a ⟨0, by decide⟩))
      rw [K_mul_zero, K.add_zero]
    | 3, _ =>
      change K.add (K.add (K.add (K.mul c₀ (a ⟨2, by decide⟩)) (K.mul c₁ (a ⟨1, by decide⟩)))
                          (K.mul c₂ (a ⟨0, by decide⟩))) (K.mul c₃ K.zero) =
             K.add (K.add (K.mul c₀ (a ⟨2, by decide⟩)) (K.mul c₁ (a ⟨1, by decide⟩)))
                   (K.mul c₂ (a ⟨0, by decide⟩))
      rw [K_mul_zero, K.add_zero]

/-- Decomposition of any element `v : V₂` as `v₀ • e₀ + v₁ • (x • e₀)`. -/
private theorem V2_decomp (K : CommRingData) (v : (V2 K).Carrier) :
    v = (V2 K).add ((V2 K).smul (v ⟨0, by decide⟩) (e0V K 2 (by decide)))
                   ((V2 K).smul (v ⟨1, by decide⟩) ((V2 K).actX (e0V K 2 (by decide)))) := by
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change v ⟨0, by decide⟩ = K.add (K.mul (v ⟨0, by decide⟩) K.one) (K.mul (v ⟨1, by decide⟩) K.zero)
    rw [K.mul_one, K_mul_zero, K.add_zero]
  | 1, _ =>
    change v ⟨1, by decide⟩ = K.add (K.mul (v ⟨0, by decide⟩) K.zero) (K.mul (v ⟨1, by decide⟩) K.one)
    rw [K_mul_zero, K.mul_one, K.zero_add]

/-- Every `A4Hom (V2 K) (V1 K)` factors through `p1Map K`. -/
private theorem V2_to_V1_factor (K : CommRingData) (f : A4Hom (V2 K) (V1 K)) (v : (V2 K).Carrier) :
    f.toFun v = (scaleV1 K (f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩)).toFun ((p1Map K).toFun v) := by
  have hv := congrArg f.toFun (V2_decomp K v)
  rw [f.map_add, f.map_smul, f.map_smul, f.map_actX] at hv
  rw [hv]
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change K.add (K.mul (v ⟨0, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩))
                 (K.mul (v ⟨1, by decide⟩) K.zero) =
           K.mul (f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩) (v ⟨0, by decide⟩)
    rw [K_mul_zero, K.add_zero, K.mul_comm]

/-- Every `A4Hom (V2 K) (V4 K)` factors through `i2Map K`. -/
private theorem V2_to_V4_factor (K : CommRingData) (f : A4Hom (V2 K) (V4 K)) (v : (V2 K).Carrier) :
    f.toFun v =
      (mulV4Full K (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩)
                   (f.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩)
                   K.zero K.zero).toFun ((i2Map K).toFun v) := by
  have hzero2 : actXPow (V4 K) 2 (f.toFun (e0V K 2 (by decide))) = (V4 K).zero := by
    rw [← A4Hom_map_actXPow, V2_actX2, A4Hom_map_zero]
  have hc0 : f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩ = K.zero :=
    congrFun hzero2 ⟨2, by decide⟩
  have hc1 : f.toFun (e0V K 2 (by decide)) ⟨1, by decide⟩ = K.zero :=
    congrFun hzero2 ⟨3, by decide⟩
  have hv := congrArg f.toFun (V2_decomp K v)
  rw [f.map_add, f.map_smul, f.map_smul, f.map_actX] at hv
  rw [hv]
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change K.add (K.mul (v ⟨0, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩))
                 (K.mul (v ⟨1, by decide⟩) K.zero) =
           K.mul (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩) K.zero
    rw [hc0, K_mul_zero, K_mul_zero, K_mul_zero, K.zero_add]
  | 1, _ =>
    change K.add (K.mul (v ⟨0, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨1, by decide⟩))
                 (K.mul (v ⟨1, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩)) =
           K.add (K.mul (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩) K.zero)
                 (K.mul (f.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩) K.zero)
    rw [hc0, hc1, K_mul_zero, K_mul_zero, K_mul_zero, K_mul_zero]
  | 2, _ =>
    change K.add (K.mul (v ⟨0, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩))
                 (K.mul (v ⟨1, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨1, by decide⟩)) =
           K.add (K.add (K.mul (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩) (v ⟨0, by decide⟩))
                        (K.mul (f.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩) K.zero))
                 (K.mul K.zero K.zero)
    rw [hc1, K_mul_zero, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero, K.add_zero, K.mul_comm]
  | 3, _ =>
    change K.add (K.mul (v ⟨0, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩))
                 (K.mul (v ⟨1, by decide⟩) (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩)) =
           K.add (K.add (K.add (K.mul (f.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩) (v ⟨1, by decide⟩))
                               (K.mul (f.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩) (v ⟨0, by decide⟩)))
                        (K.mul K.zero K.zero))
                 (K.mul K.zero K.zero)
    rw [K_mul_zero, K.add_zero, K.add_zero, K.add_comm, K.mul_comm (v ⟨0, by decide⟩),
        K.mul_comm (v ⟨1, by decide⟩)]

/-- Sub-part (3.1): `Hom_{K^b}(T, T[1]) = 0`. -/
private theorem tilting_hom_shift1 (K : CommRingData)
    (g : A4Hom (TiltingCx K).degNeg1 (TiltingCx K).deg0) :
    ∃ (h₁ : A4Hom (TiltingCx K).degNeg1 (TiltingCx K).degNeg1)
      (h₂ : A4Hom (TiltingCx K).deg0 (TiltingCx K).deg0),
      g = A4Hom.add (A4Hom.comp (TiltingCx K).diff h₁) (A4Hom.comp h₂ (TiltingCx K).diff) := by
  let g1 : A4Hom (V2 K) (V1 K) := {
    toFun := fun v => (g.toFun v).1.1
    map_add := fun a b => congrArg (fun p => p.1.1) (g.map_add a b)
    map_smul := fun c a => congrArg (fun p => p.1.1) (g.map_smul c a)
    map_actX := fun a => congrArg (fun p => p.1.1) (g.map_actX a)
  }
  let g2 : A4Hom (V2 K) (V1 K) := {
    toFun := fun v => (g.toFun v).1.2.1
    map_add := fun a b => congrArg (fun p => p.1.2.1) (g.map_add a b)
    map_smul := fun c a => congrArg (fun p => p.1.2.1) (g.map_smul c a)
    map_actX := fun a => congrArg (fun p => p.1.2.1) (g.map_actX a)
  }
  let g3 : A4Hom (V2 K) (V4 K) := {
    toFun := fun v => (g.toFun v).1.2.2
    map_add := fun a b => congrArg (fun p => p.1.2.2) (g.map_add a b)
    map_smul := fun c a => congrArg (fun p => p.1.2.2) (g.map_smul c a)
    map_actX := fun a => congrArg (fun p => p.1.2.2) (g.map_actX a)
  }
  let g4 : A4Hom (V2 K) (V4 K) := {
    toFun := fun v => (g.toFun v).2
    map_add := fun a b => congrArg Prod.snd (g.map_add a b)
    map_smul := fun c a => congrArg Prod.snd (g.map_smul c a)
    map_actX := fun a => congrArg Prod.snd (g.map_actX a)
  }
  let s1 := scaleV1 K (g1.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩)
  let s2 := scaleV1 K (g2.toFun (e0V K 2 (by decide)) ⟨0, by decide⟩)
  let m3 := mulV4Full K (g3.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩)
                        (g3.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩) K.zero K.zero
  let m4 := mulV4Full K (g4.toFun (e0V K 2 (by decide)) ⟨2, by decide⟩)
                        (g4.toFun (e0V K 2 (by decide)) ⟨3, by decide⟩) K.zero K.zero
  let h₂ : A4Hom (TiltingCx K).deg0 (TiltingCx K).deg0 := {
    toFun := fun p => ((s1.toFun p.1.2.1, (s2.toFun p.1.2.1, m3.toFun p.1.2.2)), m4.toFun p.1.2.2)
    map_add := fun a b => Prod.ext (Prod.ext (s1.map_add _ _)
      (Prod.ext (s2.map_add _ _) (m3.map_add _ _))) (m4.map_add _ _)
    map_smul := fun c a => Prod.ext (Prod.ext (s1.map_smul _ _)
      (Prod.ext (s2.map_smul _ _) (m3.map_smul _ _))) (m4.map_smul _ _)
    map_actX := fun a => Prod.ext (Prod.ext (s1.map_actX _)
      (Prod.ext (s2.map_actX _) (m3.map_actX _))) (m4.map_actX _)
  }
  refine ⟨A4Hom.zero _ _, h₂, ?_⟩
  rw [A4Hom_comp_zero, A4Hom_zero_add]
  apply A4Hom_ext
  intro v
  exact Prod.ext (Prod.ext (V2_to_V1_factor K g1 v)
    (Prod.ext (V2_to_V1_factor K g2 v) (V2_to_V4_factor K g3 v))) (V2_to_V4_factor K g4 v)

/-- Injectivity of `i2Map` and hence of `(TiltingCx K).diff`. -/
private theorem i2Map_inj (K : CommRingData) {u v : (V2 K).Carrier}
    (h : (i2Map K).toFun u = (i2Map K).toFun v) : u = v := by
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact congrFun h ⟨2, by decide⟩
  | 1, _ => exact congrFun h ⟨3, by decide⟩

private theorem diff_inj (K : CommRingData) {u v : (TiltingCx K).degNeg1.Carrier}
    (h : (TiltingCx K).diff.toFun u = (TiltingCx K).diff.toFun v) : u = v :=
  i2Map_inj K (congrArg (fun p => p.1.2.2) h)

/-- Sub-part (3.2): `Hom_{K^b}(T, T[-1]) = 0`. -/
private theorem tilting_hom_shiftNeg1 (K : CommRingData)
    (g : A4Hom (TiltingCx K).deg0 (TiltingCx K).degNeg1)
    (h1 : A4Hom.comp (TiltingCx K).diff g = A4Hom.zero _ _) :
    g = A4Hom.zero _ _ := by
  apply A4Hom_ext
  intro a
  apply diff_inj K
  have ha := congrArg (fun f => f.toFun a) h1
  change (TiltingCx K).diff.toFun (g.toFun a) = (TiltingCx K).deg0.zero at ha
  rw [ha]
  exact (A4Hom_map_zero (TiltingCx K).diff).symm

/-- Sub-part (3.3): `V₂[1] ≃ Cone(id : V₁ ⊕ V₄ → T₂)`. -/
private theorem tilting_thick_gen (K : CommRingData) :
    Nonempty (TwoTermHtpyEquiv
      ⟨V2 K, A4Zero K, A4Hom.zero (V2 K) (A4Zero K)⟩
      (@ConeFromDeg0 K (A4DirectSum (V1 K) (V4 K)) (TiltingT2 K) (A4Hom.id _))) := by
  let W := A4DirectSum (V1 K) (V4 K)
  let dT2 : A4Hom (V2 K) W := (TiltingT2 K).diff
  let toMap : TwoTermMap
      ⟨V2 K, A4Zero K, A4Hom.zero (V2 K) (A4Zero K)⟩
      (@ConeFromDeg0 K W (TiltingT2 K) (A4Hom.id W)) := {
    fNeg1 := {
      toFun := fun v => (W.neg (dT2.toFun v), v)
      map_add := fun a b => Prod.ext
        (by
          change W.neg (dT2.toFun ((V2 K).add a b)) =
                 W.add (W.neg (dT2.toFun a)) (W.neg (dT2.toFun b))
          rw [dT2.map_add, M_neg_add]) rfl
      map_smul := fun c a => Prod.ext
        (by
          change W.neg (dT2.toFun ((V2 K).smul c a)) = W.smul c (W.neg (dT2.toFun a))
          exact (A4Hom.neg dT2).map_smul c a) rfl
      map_actX := fun a => Prod.ext
        (by
          change W.neg (dT2.toFun ((V2 K).actX a)) = W.actX (W.neg (dT2.toFun a))
          exact (A4Hom.neg dT2).map_actX a) rfl
    }
    f0 := A4Hom.zero (A4Zero K) W
    comm := A4Hom_ext fun v => by
      change W.add (W.neg (dT2.toFun v)) (dT2.toFun v) = W.zero
      rw [W.add_comm, W.add_neg]
  }
  let invMap : TwoTermMap
      (@ConeFromDeg0 K W (TiltingT2 K) (A4Hom.id W))
      ⟨V2 K, A4Zero K, A4Hom.zero (V2 K) (A4Zero K)⟩ := {
    fNeg1 := {
      toFun := fun p => p.2
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_actX := fun _ => rfl
    }
    f0 := A4Hom.zero W (A4Zero K)
    comm := A4Hom_ext fun _ => rfl
  }
  let hRight : A4Hom W (A4DirectSum W (V2 K)) := {
    toFun := fun w => (W.neg w, (V2 K).zero)
    map_add := fun a b => Prod.ext (M_neg_add W a b) ((V2 K).zero_add _).symm
    map_smul := fun c a => Prod.ext ((A4Hom.neg (A4Hom.id W)).map_smul c a)
      (M_smul_zero (V2 K) c).symm
    map_actX := fun a => Prod.ext ((A4Hom.neg (A4Hom.id W)).map_actX a)
      (M_actX_zero (V2 K)).symm
  }
  refine ⟨{
    toMap := toMap
    invMap := invMap
    left_htpy := ⟨A4Hom.zero (A4Zero K) (V2 K),
      A4Hom_ext fun v => by
        change (V2 K).add v ((V2 K).neg v) = (V2 K).zero
        exact (V2 K).add_neg v,
      A4Hom_ext fun _ => rfl⟩
    right_htpy := ⟨hRight,
      A4Hom_ext fun p => by
        rcases p with ⟨w, v⟩
        refine Prod.ext ?_ ?_
        · change W.add (W.neg (dT2.toFun v)) (W.neg w) = W.neg (W.add w (dT2.toFun v))
          rw [M_neg_add, W.add_comm]
        · change (V2 K).add v ((V2 K).neg v) = (V2 K).zero
          exact (V2 K).add_neg v,
      A4Hom_ext fun w => by
        change W.add W.zero (W.neg w) = W.add (W.neg w) (dT2.toFun (V2 K).zero)
        rw [W.zero_add, A4Hom_map_zero, W.add_zero]⟩
  }⟩

/-! ### 5. Homotopy Endomorphism Ring `End_{K^b}(C)` and Canonical `H⁰` Isomorphism -/

private def TwoTermMap.zero {K : CommRingData} (C : TwoTermCx K) : TwoTermMap C C where
  fNeg1 := A4Hom.zero _ _
  f0 := A4Hom.zero _ _
  comm := by rw [A4Hom_comp_zero, A4Hom_zero_comp]

private def TwoTermMap.one {K : CommRingData} (C : TwoTermCx K) : TwoTermMap C C where
  fNeg1 := A4Hom.id _
  f0 := A4Hom.id _
  comm := rfl

private def TwoTermMap.add {K : CommRingData} {C : TwoTermCx K} (φ ψ : TwoTermMap C C) :
    TwoTermMap C C where
  fNeg1 := A4Hom.add φ.fNeg1 ψ.fNeg1
  f0 := A4Hom.add φ.f0 ψ.f0
  comm := by rw [A4Hom_comp_add, A4Hom_add_comp, φ.comm, ψ.comm]

private def TwoTermMap.neg {K : CommRingData} {C : TwoTermCx K} (φ : TwoTermMap C C) :
    TwoTermMap C C where
  fNeg1 := A4Hom.neg φ.fNeg1
  f0 := A4Hom.neg φ.f0
  comm := by rw [A4Hom_comp_neg, A4Hom_neg_comp, φ.comm]

private def TwoTermMap.mul {K : CommRingData} {C : TwoTermCx K} (φ ψ : TwoTermMap C C) :
    TwoTermMap C C where
  fNeg1 := A4Hom.comp φ.fNeg1 ψ.fNeg1
  f0 := A4Hom.comp φ.f0 ψ.f0
  comm := by
    change A4Hom.comp (A4Hom.comp C.diff φ.fNeg1) ψ.fNeg1 =
           A4Hom.comp φ.f0 (A4Hom.comp ψ.f0 C.diff)
    rw [φ.comm, ← ψ.comm]; rfl

private theorem TwoTermMap_ext {K : CommRingData} {C D : TwoTermCx K} {φ ψ : TwoTermMap C D}
    (h1 : φ.fNeg1 = ψ.fNeg1) (h0 : φ.f0 = ψ.f0) : φ = ψ := by
  cases φ; cases ψ; cases h1; cases h0; rfl

private theorem TwoTermHtpy_add_left {K : CommRingData} {C : TwoTermCx K}
    {φ₁ φ₂ : TwoTermMap C C} (h : TwoTermHtpy φ₁ φ₂) (ψ : TwoTermMap C C) :
    TwoTermHtpy (TwoTermMap.add φ₁ ψ) (TwoTermMap.add φ₂ ψ) := by
  rcases h with ⟨s, hs1, hs0⟩
  refine ⟨s, ?_, ?_⟩
  · change A4Hom.add (A4Hom.add φ₁.fNeg1 ψ.fNeg1) (A4Hom.neg (A4Hom.add φ₂.fNeg1 ψ.fNeg1)) = _
    rw [A4Hom_neg_add, A4Hom_add_assoc, ← A4Hom_add_assoc ψ.fNeg1,
        A4Hom_add_comm ψ.fNeg1 (A4Hom.neg φ₂.fNeg1), A4Hom_add_assoc (A4Hom.neg φ₂.fNeg1),
        A4Hom_add_neg, A4Hom_add_zero]
    exact hs1
  · change A4Hom.add (A4Hom.add φ₁.f0 ψ.f0) (A4Hom.neg (A4Hom.add φ₂.f0 ψ.f0)) = _
    rw [A4Hom_neg_add, A4Hom_add_assoc, ← A4Hom_add_assoc ψ.f0,
        A4Hom_add_comm ψ.f0 (A4Hom.neg φ₂.f0), A4Hom_add_assoc (A4Hom.neg φ₂.f0),
        A4Hom_add_neg, A4Hom_add_zero]
    exact hs0

private theorem TwoTermHtpy_add_right {K : CommRingData} {C : TwoTermCx K}
    (φ : TwoTermMap C C) {ψ₁ ψ₂ : TwoTermMap C C} (h : TwoTermHtpy ψ₁ ψ₂) :
    TwoTermHtpy (TwoTermMap.add φ ψ₁) (TwoTermMap.add φ ψ₂) := by
  have h1 : TwoTermMap.add φ ψ₁ = TwoTermMap.add ψ₁ φ :=
    TwoTermMap_ext (A4Hom_add_comm _ _) (A4Hom_add_comm _ _)
  have h2 : TwoTermMap.add φ ψ₂ = TwoTermMap.add ψ₂ φ :=
    TwoTermMap_ext (A4Hom_add_comm _ _) (A4Hom_add_comm _ _)
  rw [h1, h2]
  exact TwoTermHtpy_add_left h φ

private theorem TwoTermHtpy_neg {K : CommRingData} {C : TwoTermCx K}
    {φ₁ φ₂ : TwoTermMap C C} (h : TwoTermHtpy φ₁ φ₂) :
    TwoTermHtpy (TwoTermMap.neg φ₁) (TwoTermMap.neg φ₂) := by
  rcases h with ⟨s, hs1, hs0⟩
  refine ⟨A4Hom.neg s, ?_, ?_⟩
  · change A4Hom.add (A4Hom.neg φ₁.fNeg1) (A4Hom.neg (A4Hom.neg φ₂.fNeg1)) =
           A4Hom.comp (A4Hom.neg s) C.diff
    rw [A4Hom_neg_comp, ← hs1, A4Hom_neg_add]
  · change A4Hom.add (A4Hom.neg φ₁.f0) (A4Hom.neg (A4Hom.neg φ₂.f0)) =
           A4Hom.comp C.diff (A4Hom.neg s)
    rw [A4Hom_comp_neg, ← hs0, A4Hom_neg_add]

private theorem TwoTermHtpy_mul_left {K : CommRingData} {C : TwoTermCx K}
    {φ₁ φ₂ : TwoTermMap C C} (h : TwoTermHtpy φ₁ φ₂) (ψ : TwoTermMap C C) :
    TwoTermHtpy (TwoTermMap.mul φ₁ ψ) (TwoTermMap.mul φ₂ ψ) := by
  rcases h with ⟨s, hs1, hs0⟩
  refine ⟨A4Hom.comp s ψ.f0, ?_, ?_⟩
  · change A4Hom.add (A4Hom.comp φ₁.fNeg1 ψ.fNeg1) (A4Hom.neg (A4Hom.comp φ₂.fNeg1 ψ.fNeg1)) =
           A4Hom.comp (A4Hom.comp s ψ.f0) C.diff
    rw [← A4Hom_neg_comp, ← A4Hom_add_comp, hs1]
    change A4Hom.comp s (A4Hom.comp C.diff ψ.fNeg1) = A4Hom.comp s (A4Hom.comp ψ.f0 C.diff)
    rw [ψ.comm]
  · change A4Hom.add (A4Hom.comp φ₁.f0 ψ.f0) (A4Hom.neg (A4Hom.comp φ₂.f0 ψ.f0)) =
           A4Hom.comp C.diff (A4Hom.comp s ψ.f0)
    rw [← A4Hom_neg_comp, ← A4Hom_add_comp, hs0]; rfl

private theorem TwoTermHtpy_mul_right {K : CommRingData} {C : TwoTermCx K}
    (φ : TwoTermMap C C) {ψ₁ ψ₂ : TwoTermMap C C} (h : TwoTermHtpy ψ₁ ψ₂) :
    TwoTermHtpy (TwoTermMap.mul φ ψ₁) (TwoTermMap.mul φ ψ₂) := by
  rcases h with ⟨s, hs1, hs0⟩
  refine ⟨A4Hom.comp φ.fNeg1 s, ?_, ?_⟩
  · change A4Hom.add (A4Hom.comp φ.fNeg1 ψ₁.fNeg1) (A4Hom.neg (A4Hom.comp φ.fNeg1 ψ₂.fNeg1)) =
           A4Hom.comp (A4Hom.comp φ.fNeg1 s) C.diff
    rw [← A4Hom_comp_neg, ← A4Hom_comp_add, hs1]; rfl
  · change A4Hom.add (A4Hom.comp φ.f0 ψ₁.f0) (A4Hom.neg (A4Hom.comp φ.f0 ψ₂.f0)) =
           A4Hom.comp C.diff (A4Hom.comp φ.fNeg1 s)
    rw [← A4Hom_comp_neg, ← A4Hom_comp_add, hs0]
    change A4Hom.comp (A4Hom.comp φ.f0 C.diff) s = A4Hom.comp (A4Hom.comp C.diff φ.fNeg1) s
    rw [φ.comm]

/-- Constructive `RingData` on `HomotopyEndCarrier C = Quot TwoTermHtpy`. -/
private def HomotopyEndRing {K : CommRingData} (C : TwoTermCx K) : RingData where
  Carrier := HomotopyEndCarrier C
  zero := Quot.mk _ (TwoTermMap.zero C)
  one := Quot.mk _ (TwoTermMap.one C)
  add := Quot.lift
    (fun φ => Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.add φ ψ))
      (fun _ _ h => Quot.sound (TwoTermHtpy_add_right φ h)))
    (fun φ₁ φ₂ h => funext fun q =>
      Quot.ind (β := fun q =>
        Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.add φ₁ ψ))
          (fun _ _ h' => Quot.sound (TwoTermHtpy_add_right φ₁ h')) q =
        Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.add φ₂ ψ))
          (fun _ _ h' => Quot.sound (TwoTermHtpy_add_right φ₂ h')) q)
        (fun ψ => Quot.sound (TwoTermHtpy_add_left h ψ)) q)
  neg := Quot.lift
    (fun φ => Quot.mk _ (TwoTermMap.neg φ))
    (fun _ _ h => Quot.sound (TwoTermHtpy_neg h))
  mul := Quot.lift
    (fun φ => Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.mul φ ψ))
      (fun _ _ h => Quot.sound (TwoTermHtpy_mul_right φ h)))
    (fun φ₁ φ₂ h => funext fun q =>
      Quot.ind (β := fun q =>
        Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.mul φ₁ ψ))
          (fun _ _ h' => Quot.sound (TwoTermHtpy_mul_right φ₁ h')) q =
        Quot.lift (fun ψ => Quot.mk _ (TwoTermMap.mul φ₂ ψ))
          (fun _ _ h' => Quot.sound (TwoTermHtpy_mul_right φ₂ h')) q)
        (fun ψ => Quot.sound (TwoTermHtpy_mul_left h ψ)) q)
  add_assoc a b c := by
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    induction c using Quot.ind with | _ χ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_add_assoc _ _ _) (A4Hom_add_assoc _ _ _))
  zero_add a := by
    induction a using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_zero_add _) (A4Hom_zero_add _))
  add_zero a := by
    induction a using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_add_zero _) (A4Hom_add_zero _))
  add_neg a := by
    induction a using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_add_neg _) (A4Hom_add_neg _))
  add_comm a b := by
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_add_comm _ _) (A4Hom_add_comm _ _))
  mul_assoc a b c := by
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    induction c using Quot.ind with | _ χ =>
    rfl
  one_mul a := by
    induction a using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext rfl rfl)
  mul_one a := by
    induction a using Quot.ind with | _ φ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext rfl rfl)
  left_distrib a b c := by
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    induction c using Quot.ind with | _ χ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_comp_add _ _ _) (A4Hom_comp_add _ _ _))
  right_distrib a b c := by
    induction a using Quot.ind with | _ φ =>
    induction b using Quot.ind with | _ ψ =>
    induction c using Quot.ind with | _ χ =>
    exact congrArg (Quot.mk _) (TwoTermMap_ext (A4Hom_add_comp _ _ _) (A4Hom_add_comp _ _ _))

/-- Exactness of `0 → V₂ --d_T--> T⁰ --piToM2--> M₂ → 0`. -/
private theorem piToM2_comp_diff (K : CommRingData) (v : (TiltingCx K).degNeg1.Carrier) :
    (piToM2 K).toFun ((TiltingCx K).diff.toFun v) = (M2Mod K).zero := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact K_neg_zero K
  | 1, _ => exact K_neg_zero K
  | 2, _ => exact K.add_neg (v ⟨0, by decide⟩)

private def secM2 (K : CommRingData) (m : (M2Mod K).Carrier) : (TiltingCx K).deg0.Carrier :=
  ((m.1.1, ((V1 K).zero, fun i =>
    match i with
    | ⟨0, _⟩ => K.neg (m.1.2 ⟨0, by decide⟩)
    | ⟨1, _⟩ => K.neg (m.1.2 ⟨1, by decide⟩)
    | ⟨2, _⟩ => K.neg (m.1.2 ⟨2, by decide⟩)
    | ⟨3, _⟩ => K.zero)), m.2)

private theorem piToM2_secM2 (K : CommRingData) (m : (M2Mod K).Carrier) :
    (piToM2 K).toFun (secM2 K m) = m := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact K_neg_neg K _
  | 1, _ => exact K_neg_neg K _
  | 2, _ =>
    change K.add K.zero (K.neg (K.neg (m.1.2 ⟨2, by decide⟩))) = m.1.2 ⟨2, by decide⟩
    rw [K.zero_add, K_neg_neg]

private def kerToV2 (K : CommRingData) (p : (TiltingCx K).deg0.Carrier) :
    (TiltingCx K).degNeg1.Carrier :=
  fun i =>
    match i with
    | ⟨0, _⟩ => p.1.2.2 ⟨2, by decide⟩
    | ⟨1, _⟩ => p.1.2.2 ⟨3, by decide⟩

private theorem diff_kerToV2_of_pi_zero (K : CommRingData) (p : (TiltingCx K).deg0.Carrier)
    (hp : (piToM2 K).toFun p = (M2Mod K).zero) :
    (TiltingCx K).diff.toFun (kerToV2 K p) = p := by
  have hu0 : p.1.1 = (V1 K).zero := congrArg (fun m => m.1.1) hp
  have hw0 : p.2 = (V4 K).zero := congrArg Prod.snd hp
  have hv3 := congrArg (fun m => m.1.2) hp
  have hw1_0 : p.1.2.2 ⟨0, by decide⟩ = K.zero :=
    K_eq_of_neg_eq_zero K (congrFun hv3 ⟨0, by decide⟩)
  have hw1_1 : p.1.2.2 ⟨1, by decide⟩ = K.zero :=
    K_eq_of_neg_eq_zero K (congrFun hv3 ⟨1, by decide⟩)
  have hu1_0 : p.1.2.1 ⟨0, by decide⟩ = p.1.2.2 ⟨2, by decide⟩ :=
    K_eq_of_add_neg_eq_zero K (congrFun hv3 ⟨2, by decide⟩)
  refine Prod.ext (Prod.ext hu0.symm (Prod.ext ?_ ?_)) hw0.symm
  · funext i; rcases i with ⟨n, hn⟩; match n, hn with | 0, _ => exact hu1_0.symm
  · funext i; rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ => exact hw1_0.symm
    | 1, _ => exact hw1_1.symm
    | 2, _ => rfl
    | 3, _ => rfl

/-- Any `A4Hom` `g : X → T⁰` with `piToM2 ∘ g = 0` factors uniquely through `d_T`. -/
private def factorThroughDiff (K : CommRingData) {X : A4Mod K}
    (g : A4Hom X (TiltingCx K).deg0)
    (hg : ∀ x, (piToM2 K).toFun (g.toFun x) = (M2Mod K).zero) :
    A4Hom X (TiltingCx K).degNeg1 where
  toFun x := kerToV2 K (g.toFun x)
  map_add a b := by
    apply diff_inj K
    rw [diff_kerToV2_of_pi_zero K _ (hg _), (TiltingCx K).diff.map_add,
        diff_kerToV2_of_pi_zero K _ (hg a), diff_kerToV2_of_pi_zero K _ (hg b), g.map_add]
  map_smul c a := by
    apply diff_inj K
    rw [diff_kerToV2_of_pi_zero K _ (hg _), (TiltingCx K).diff.map_smul,
        diff_kerToV2_of_pi_zero K _ (hg a), g.map_smul]
  map_actX a := by
    apply diff_inj K
    rw [diff_kerToV2_of_pi_zero K _ (hg _), (TiltingCx K).diff.map_actX,
        diff_kerToV2_of_pi_zero K _ (hg a), g.map_actX]

private theorem diff_comp_factorThroughDiff (K : CommRingData) {X : A4Mod K}
    (g : A4Hom X (TiltingCx K).deg0)
    (hg : ∀ x, (piToM2 K).toFun (g.toFun x) = (M2Mod K).zero) :
    A4Hom.comp (TiltingCx K).diff (factorThroughDiff K g hg) = g :=
  A4Hom_ext fun x => diff_kerToV2_of_pi_zero K (g.toFun x) (hg x)

/-- Well-definedness of `H⁰` on chain maps. -/
private theorem piToM2_map_eq_of_pi_eq (K : CommRingData)
    (φ : TwoTermMap (TiltingCx K) (TiltingCx K)) {p q : (TiltingCx K).deg0.Carrier}
    (hpq : (piToM2 K).toFun p = (piToM2 K).toFun q) :
    (piToM2 K).toFun (φ.f0.toFun p) = (piToM2 K).toFun (φ.f0.toFun q) := by
  let d := (TiltingCx K).deg0.add p ((TiltingCx K).deg0.neg q)
  have hd : (piToM2 K).toFun d = (M2Mod K).zero := by
    change (piToM2 K).toFun ((TiltingCx K).deg0.add p ((TiltingCx K).deg0.neg q)) = (M2Mod K).zero
    rw [(piToM2 K).map_add, A4Hom_map_neg, hpq, (M2Mod K).add_neg]
  have hd_eq : (TiltingCx K).diff.toFun (kerToV2 K d) = d := diff_kerToV2_of_pi_zero K d hd
  have h0 : (piToM2 K).toFun (φ.f0.toFun d) = (M2Mod K).zero := by
    rw [← hd_eq]
    have hcomm := congrArg (fun f => f.toFun (kerToV2 K d)) φ.comm
    change (TiltingCx K).diff.toFun (φ.fNeg1.toFun (kerToV2 K d)) =
           φ.f0.toFun ((TiltingCx K).diff.toFun (kerToV2 K d)) at hcomm
    rw [← hcomm, piToM2_comp_diff]
  apply M_eq_of_add_neg_eq_zero (M2Mod K)
  rw [← A4Hom_map_neg (piToM2 K), ← (piToM2 K).map_add, ← A4Hom_map_neg φ.f0, ← φ.f0.map_add]
  exact h0

/-- The raw `H⁰` endomorphism `M₂ → M₂` induced by a chain map `φ : T → T`. -/
private def phiRaw (K : CommRingData) (φ : TwoTermMap (TiltingCx K) (TiltingCx K)) :
    A4Hom (M2Mod K) (M2Mod K) where
  toFun m := (piToM2 K).toFun (φ.f0.toFun (secM2 K m))
  map_add a b := by
    have hpi : (piToM2 K).toFun (secM2 K ((M2Mod K).add a b)) =
               (piToM2 K).toFun ((TiltingCx K).deg0.add (secM2 K a) (secM2 K b)) := by
      rw [piToM2_secM2, (piToM2 K).map_add, piToM2_secM2, piToM2_secM2]
    rw [piToM2_map_eq_of_pi_eq K φ hpi, φ.f0.map_add, (piToM2 K).map_add]
  map_smul c a := by
    have hpi : (piToM2 K).toFun (secM2 K ((M2Mod K).smul c a)) =
               (piToM2 K).toFun ((TiltingCx K).deg0.smul c (secM2 K a)) := by
      rw [piToM2_secM2, (piToM2 K).map_smul, piToM2_secM2]
    rw [piToM2_map_eq_of_pi_eq K φ hpi, φ.f0.map_smul, (piToM2 K).map_smul]
  map_actX a := by
    have hpi : (piToM2 K).toFun (secM2 K ((M2Mod K).actX a)) =
               (piToM2 K).toFun ((TiltingCx K).deg0.actX (secM2 K a)) := by
      rw [piToM2_secM2, (piToM2 K).map_actX, piToM2_secM2]
    rw [piToM2_map_eq_of_pi_eq K φ hpi, φ.f0.map_actX, (piToM2 K).map_actX]

private theorem phiRaw_comp_pi (K : CommRingData) (φ : TwoTermMap (TiltingCx K) (TiltingCx K)) :
    A4Hom.comp (phiRaw K φ) (piToM2 K) = A4Hom.comp (piToM2 K) φ.f0 :=
  A4Hom_ext fun p => piToM2_map_eq_of_pi_eq K φ (piToM2_secM2 K ((piToM2 K).toFun p))

private theorem phiRaw_htpy_inv (K : CommRingData) {φ ψ : TwoTermMap (TiltingCx K) (TiltingCx K)}
    (h : TwoTermHtpy φ ψ) : phiRaw K φ = phiRaw K ψ := by
  rcases h with ⟨s, _, hs0⟩
  apply A4Hom_ext
  intro m
  apply M_eq_of_add_neg_eq_zero (M2Mod K)
  dsimp [phiRaw]
  rw [← A4Hom_map_neg (piToM2 K), ← (piToM2 K).map_add]
  have h1 := congrArg (fun f => f.toFun (secM2 K m)) hs0
  change (TiltingCx K).deg0.add (φ.f0.toFun (secM2 K m))
           ((TiltingCx K).deg0.neg (ψ.f0.toFun (secM2 K m))) =
         (TiltingCx K).diff.toFun (s.toFun (secM2 K m)) at h1
  rw [h1, piToM2_comp_diff]

/-- Injectivity of `phiRaw` modulo `TwoTermHtpy`. -/
private theorem htpy_of_phiRaw_eq (K : CommRingData)
    {φ ψ : TwoTermMap (TiltingCx K) (TiltingCx K)}
    (h : phiRaw K φ = phiRaw K ψ) : TwoTermHtpy φ ψ := by
  let diff0 : A4Hom (TiltingCx K).deg0 (TiltingCx K).deg0 := A4Hom.add φ.f0 (A4Hom.neg ψ.f0)
  have hpi : ∀ p, (piToM2 K).toFun (diff0.toFun p) = (M2Mod K).zero := by
    intro p
    change (piToM2 K).toFun ((TiltingCx K).deg0.add (φ.f0.toFun p)
      ((TiltingCx K).deg0.neg (ψ.f0.toFun p))) = _
    rw [(piToM2 K).map_add, A4Hom_map_neg]
    have hφ := congrArg (fun f => f.toFun p) (phiRaw_comp_pi K φ)
    have hψ := congrArg (fun f => f.toFun p) (phiRaw_comp_pi K ψ)
    change (phiRaw K φ).toFun ((piToM2 K).toFun p) = (piToM2 K).toFun (φ.f0.toFun p) at hφ
    change (phiRaw K ψ).toFun ((piToM2 K).toFun p) = (piToM2 K).toFun (ψ.f0.toFun p) at hψ
    rw [← hφ, ← hψ, h, (M2Mod K).add_neg]
  let s : A4Hom (TiltingCx K).deg0 (TiltingCx K).degNeg1 := factorThroughDiff K diff0 hpi
  refine ⟨s, ?_, (diff_comp_factorThroughDiff K diff0 hpi).symm⟩
  apply A4Hom_ext
  intro v
  apply diff_inj K
  have h1 := congrArg (fun f => f.toFun ((TiltingCx K).diff.toFun v))
    (diff_comp_factorThroughDiff K diff0 hpi)
  change (TiltingCx K).diff.toFun (s.toFun ((TiltingCx K).diff.toFun v)) =
         (TiltingCx K).deg0.add (φ.f0.toFun ((TiltingCx K).diff.toFun v))
           ((TiltingCx K).deg0.neg (ψ.f0.toFun ((TiltingCx K).diff.toFun v))) at h1
  change (TiltingCx K).diff.toFun ((TiltingCx K).degNeg1.add (φ.fNeg1.toFun v)
           ((TiltingCx K).degNeg1.neg (ψ.fNeg1.toFun v))) =
         (TiltingCx K).diff.toFun (s.toFun ((TiltingCx K).diff.toFun v))
  rw [(TiltingCx K).diff.map_add, A4Hom_map_neg]
  have hφ := congrArg (fun f => f.toFun v) φ.comm
  have hψ := congrArg (fun f => f.toFun v) ψ.comm
  change (TiltingCx K).diff.toFun (φ.fNeg1.toFun v) = φ.f0.toFun ((TiltingCx K).diff.toFun v) at hφ
  change (TiltingCx K).diff.toFun (ψ.fNeg1.toFun v) = ψ.f0.toFun ((TiltingCx K).diff.toFun v) at hψ
  rw [hφ, hψ, ← h1]

/-- Decomposition of any element `w : V₄` in terms of `e₀ = (1, 0, 0, 0)`. -/
private theorem V4_decomp (K : CommRingData) (w : (V4 K).Carrier) :
    w = (V4 K).add ((V4 K).add ((V4 K).add
          ((V4 K).smul (w ⟨0, by decide⟩) (e0V K 4 (by decide)))
          ((V4 K).smul (w ⟨1, by decide⟩) (actXPow (V4 K) 1 (e0V K 4 (by decide)))))
          ((V4 K).smul (w ⟨2, by decide⟩) (actXPow (V4 K) 2 (e0V K 4 (by decide)))))
          ((V4 K).smul (w ⟨3, by decide⟩) (actXPow (V4 K) 3 (e0V K 4 (by decide)))) := by
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change w ⟨0, by decide⟩ =
      K.add (K.add (K.add (K.mul (w ⟨0, by decide⟩) K.one) (K.mul (w ⟨1, by decide⟩) K.zero))
                   (K.mul (w ⟨2, by decide⟩) K.zero)) (K.mul (w ⟨3, by decide⟩) K.zero)
    rw [K.mul_one, K_mul_zero, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero, K.add_zero]
  | 1, _ =>
    change w ⟨1, by decide⟩ =
      K.add (K.add (K.add (K.mul (w ⟨0, by decide⟩) K.zero) (K.mul (w ⟨1, by decide⟩) K.one))
                   (K.mul (w ⟨2, by decide⟩) K.zero)) (K.mul (w ⟨3, by decide⟩) K.zero)
    rw [K.mul_one, K_mul_zero, K_mul_zero, K_mul_zero, K.zero_add, K.add_zero, K.add_zero]
  | 2, _ =>
    change w ⟨2, by decide⟩ =
      K.add (K.add (K.add (K.mul (w ⟨0, by decide⟩) K.zero) (K.mul (w ⟨1, by decide⟩) K.zero))
                   (K.mul (w ⟨2, by decide⟩) K.one)) (K.mul (w ⟨3, by decide⟩) K.zero)
    rw [K.mul_one, K_mul_zero, K_mul_zero, K_mul_zero, K.zero_add, K.zero_add, K.add_zero]
  | 3, _ =>
    change w ⟨3, by decide⟩ =
      K.add (K.add (K.add (K.mul (w ⟨0, by decide⟩) K.zero) (K.mul (w ⟨1, by decide⟩) K.zero))
                   (K.mul (w ⟨2, by decide⟩) K.zero)) (K.mul (w ⟨3, by decide⟩) K.one)
    rw [K.mul_one, K_mul_zero, K_mul_zero, K_mul_zero, K.zero_add, K.zero_add, K.zero_add]

/-- Projection `pi3 : V₁ × V₄ → V₃` appearing as the middle summand of `piToM2`. -/
private def pi3Hom (K : CommRingData) : A4Hom (A4DirectSum (V1 K) (V4 K)) (V3 K) where
  toFun q := fun i =>
    match i with
    | ⟨0, _⟩ => K.neg (q.2 ⟨0, by decide⟩)
    | ⟨1, _⟩ => K.neg (q.2 ⟨1, by decide⟩)
    | ⟨2, _⟩ => K.add (q.1 ⟨0, by decide⟩) (K.neg (q.2 ⟨2, by decide⟩))
  map_add a b := congrArg (fun m => m.1.2)
    ((piToM2 K).map_add (((V1 K).zero, a), (V4 K).zero) (((V1 K).zero, b), (V4 K).zero))
  map_smul c a := congrArg (fun m => m.1.2)
    ((piToM2 K).map_smul c (((V1 K).zero, a), (V4 K).zero))
  map_actX a := congrArg (fun m => m.1.2)
    ((piToM2 K).map_actX (((V1 K).zero, a), (V4 K).zero))

/-- Lift an `A4Hom (V1 K) (V3 K)` to `V₁ × V₄` along `pi3Hom`. -/
private def liftV1ToV1V4 (K : CommRingData) (g : A4Hom (V1 K) (V3 K)) :
    A4Hom (V1 K) (A4DirectSum (V1 K) (V4 K)) where
  toFun u := (fun _ => g.toFun u ⟨2, by decide⟩, (V4 K).zero)
  map_add a b := Prod.ext (funext fun _ => congrFun (g.map_add a b) ⟨2, by decide⟩)
    ((V4 K).zero_add _).symm
  map_smul c a := Prod.ext (funext fun _ => congrFun (g.map_smul c a) ⟨2, by decide⟩)
    (M_smul_zero (V4 K) c).symm
  map_actX a := Prod.ext (funext fun i => by
    rcases i with ⟨n, hn⟩
    match n, hn with
    | 0, _ =>
      have h0 : (V1 K).actX a = (V1 K).zero := V1_actX1 K a
      rw [h0, A4Hom_map_zero]; rfl) (M_actX_zero (V4 K)).symm

private theorem pi3_liftV1 (K : CommRingData) (g : A4Hom (V1 K) (V3 K)) (u : (V1 K).Carrier) :
    (pi3Hom K).toFun ((liftV1ToV1V4 K g).toFun u) = g.toFun u := by
  have hx : (V3 K).actX (g.toFun u) = (V3 K).zero := by
    have h0 : (V1 K).actX u = (V1 K).zero := V1_actX1 K u
    rw [← g.map_actX, h0, A4Hom_map_zero]
  have h0 : g.toFun u ⟨0, by decide⟩ = K.zero := congrFun hx ⟨1, by decide⟩
  have h1 : g.toFun u ⟨1, by decide⟩ = K.zero := congrFun hx ⟨2, by decide⟩
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => rw [h0]; exact K_neg_zero K
  | 1, _ => rw [h1]; exact K_neg_zero K
  | 2, _ =>
    change K.add (g.toFun u ⟨2, by decide⟩) (K.neg K.zero) = g.toFun u ⟨2, by decide⟩
    rw [K_neg_zero, K.add_zero]

/-- Lift an `A4Hom (V4 K) (V3 K)` to `V₁ × V₄` along `pi3Hom`. -/
private def liftV4ToV1V4 (K : CommRingData) (g : A4Hom (V4 K) (V3 K)) :
    A4Hom (V4 K) (A4DirectSum (V1 K) (V4 K)) :=
  let c0 := g.toFun (e0V K 4 (by decide)) ⟨0, by decide⟩
  let c1 := g.toFun (e0V K 4 (by decide)) ⟨1, by decide⟩
  let c2 := g.toFun (e0V K 4 (by decide)) ⟨2, by decide⟩
  let m := mulV4Full K (K.neg c0) (K.neg c1) (K.neg c2) K.zero
  { toFun := fun w => ((V1 K).zero, m.toFun w)
    map_add := fun a b => Prod.ext ((V1 K).zero_add _).symm (m.map_add a b)
    map_smul := fun c a => Prod.ext (M_smul_zero (V1 K) c).symm (m.map_smul c a)
    map_actX := fun a => Prod.ext (M_actX_zero (V1 K)).symm (m.map_actX a) }

private theorem pi3_liftV4 (K : CommRingData) (g : A4Hom (V4 K) (V3 K)) (w : (V4 K).Carrier) :
    (pi3Hom K).toFun ((liftV4ToV1V4 K g).toFun w) = g.toFun w := by
  have hw := congrArg g.toFun (V4_decomp K w)
  rw [g.map_add, g.map_add, g.map_add, g.map_smul, g.map_smul, g.map_smul, g.map_smul,
      A4Hom_map_actXPow, A4Hom_map_actXPow, A4Hom_map_actXPow, V3_actX3, M_smul_zero,
      (V3 K).add_zero] at hw
  rw [hw]
  let c0 := g.toFun (e0V K 4 (by decide)) ⟨0, by decide⟩
  let c1 := g.toFun (e0V K 4 (by decide)) ⟨1, by decide⟩
  let c2 := g.toFun (e0V K 4 (by decide)) ⟨2, by decide⟩
  funext i
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    change K.neg (K.mul (K.neg c0) (w ⟨0, by decide⟩)) =
           K.add (K.add (K.mul (w ⟨0, by decide⟩) c0) (K.mul (w ⟨1, by decide⟩) K.zero))
                 (K.mul (w ⟨2, by decide⟩) K.zero)
    rw [K_neg_mul, K_neg_neg, K_mul_zero, K_mul_zero, K.add_zero, K.add_zero, K.mul_comm]
  | 1, _ =>
    change K.neg (K.add (K.mul (K.neg c0) (w ⟨1, by decide⟩))
                        (K.mul (K.neg c1) (w ⟨0, by decide⟩))) =
           K.add (K.add (K.mul (w ⟨0, by decide⟩) c1) (K.mul (w ⟨1, by decide⟩) c0))
                 (K.mul (w ⟨2, by decide⟩) K.zero)
    rw [K_neg_add, K_neg_mul, K_neg_mul, K_neg_neg, K_neg_neg, K_mul_zero, K.add_zero,
        K.add_comm, K.mul_comm (w ⟨0, by decide⟩), K.mul_comm (w ⟨1, by decide⟩)]
  | 2, _ =>
    change K.add K.zero (K.neg (K.add (K.add (K.mul (K.neg c0) (w ⟨2, by decide⟩))
                                             (K.mul (K.neg c1) (w ⟨1, by decide⟩)))
                                      (K.mul (K.neg c2) (w ⟨0, by decide⟩)))) =
           K.add (K.add (K.mul (w ⟨0, by decide⟩) c2) (K.mul (w ⟨1, by decide⟩) c1))
                 (K.mul (w ⟨2, by decide⟩) c0)
    rw [K.zero_add, K_neg_add, K_neg_add, K_neg_mul, K_neg_mul, K_neg_mul,
        K_neg_neg, K_neg_neg, K_neg_neg,
        K.mul_comm c0, K.mul_comm c1, K.mul_comm c2,
        K.add_comm (K.add (K.mul (w ⟨2, by decide⟩) c0) (K.mul (w ⟨1, by decide⟩) c1)),
        K.add_comm (K.mul (w ⟨2, by decide⟩) c0) (K.mul (w ⟨1, by decide⟩) c1),
        ← K.add_assoc]

private def inT0_1 (K : CommRingData) : A4Hom (V1 K) (TiltingCx K).deg0 where
  toFun u := ((u, ((V1 K).zero, (V4 K).zero)), (V4 K).zero)
  map_add _ _ := Prod.ext (Prod.ext rfl (Prod.ext ((V1 K).zero_add _).symm ((V4 K).zero_add _).symm))
    ((V4 K).zero_add _).symm
  map_smul c _ := Prod.ext (Prod.ext rfl (Prod.ext (M_smul_zero _ c).symm (M_smul_zero _ c).symm))
    (M_smul_zero _ c).symm
  map_actX _ := Prod.ext (Prod.ext rfl (Prod.ext (M_actX_zero _).symm (M_actX_zero _).symm))
    (M_actX_zero _).symm

private def inT0_2 (K : CommRingData) : A4Hom (V1 K) (TiltingCx K).deg0 where
  toFun u := (((V1 K).zero, (u, (V4 K).zero)), (V4 K).zero)
  map_add _ _ := Prod.ext (Prod.ext ((V1 K).zero_add _).symm (Prod.ext rfl ((V4 K).zero_add _).symm))
    ((V4 K).zero_add _).symm
  map_smul c _ := Prod.ext (Prod.ext (M_smul_zero _ c).symm (Prod.ext rfl (M_smul_zero _ c).symm))
    (M_smul_zero _ c).symm
  map_actX _ := Prod.ext (Prod.ext (M_actX_zero _).symm (Prod.ext rfl (M_actX_zero _).symm))
    (M_actX_zero _).symm

private def inT0_3 (K : CommRingData) : A4Hom (V4 K) (TiltingCx K).deg0 where
  toFun w := (((V1 K).zero, ((V1 K).zero, w)), (V4 K).zero)
  map_add _ _ := Prod.ext (Prod.ext ((V1 K).zero_add _).symm (Prod.ext ((V1 K).zero_add _).symm rfl))
    ((V4 K).zero_add _).symm
  map_smul c _ := Prod.ext (Prod.ext (M_smul_zero _ c).symm (Prod.ext (M_smul_zero _ c).symm rfl))
    (M_smul_zero _ c).symm
  map_actX _ := Prod.ext (Prod.ext (M_actX_zero _).symm (Prod.ext (M_actX_zero _).symm rfl))
    (M_actX_zero _).symm

private def inT0_4 (K : CommRingData) : A4Hom (V4 K) (TiltingCx K).deg0 where
  toFun w := (((V1 K).zero, ((V1 K).zero, (V4 K).zero)), w)
  map_add _ _ := Prod.ext (Prod.ext ((V1 K).zero_add _).symm
    (Prod.ext ((V1 K).zero_add _).symm ((V4 K).zero_add _).symm)) rfl
  map_smul c _ := Prod.ext (Prod.ext (M_smul_zero _ c).symm
    (Prod.ext (M_smul_zero _ c).symm (M_smul_zero _ c).symm)) rfl
  map_actX _ := Prod.ext (Prod.ext (M_actX_zero _).symm
    (Prod.ext (M_actX_zero _).symm (M_actX_zero _).symm)) rfl

private def projM2_V3 (K : CommRingData) : A4Hom (M2Mod K) (V3 K) where
  toFun m := m.1.2
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_actX _ := rfl

private def liftM2End_f0 (K : CommRingData) (f : A4Hom (M2Mod K) (M2Mod K)) :
    A4Hom (TiltingCx K).deg0 (TiltingCx K).deg0 :=
  let gAll : A4Hom (TiltingCx K).deg0 (M2Mod K) := A4Hom.comp f (piToM2 K)
  let l1 := liftV1ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_1 K)))
  let l2 := liftV1ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_2 K)))
  let l3 := liftV4ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_3 K)))
  let l4 := liftV4ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_4 K)))
  let W := A4DirectSum (V1 K) (V4 K)
  let liftMid : A4Hom (TiltingCx K).deg0 W := {
    toFun := fun p => W.add (W.add (W.add (l1.toFun p.1.1) (l2.toFun p.1.2.1))
                                   (l3.toFun p.1.2.2)) (l4.toFun p.2)
    map_add := fun a b => by
      change W.add (W.add (W.add (l1.toFun ((V1 K).add a.1.1 b.1.1))
                                 (l2.toFun ((V1 K).add a.1.2.1 b.1.2.1)))
                          (l3.toFun ((V4 K).add a.1.2.2 b.1.2.2)))
                   (l4.toFun ((V4 K).add a.2 b.2)) =
             W.add (W.add (W.add (W.add (l1.toFun a.1.1) (l2.toFun a.1.2.1))
                                 (l3.toFun a.1.2.2)) (l4.toFun a.2))
                   (W.add (W.add (W.add (l1.toFun b.1.1) (l2.toFun b.1.2.1))
                                 (l3.toFun b.1.2.2)) (l4.toFun b.2))
      rw [l1.map_add, l2.map_add, l3.map_add, l4.map_add]
      exact M_add4_swap W _ _ _ _ _ _ _ _
    map_smul := fun c a => by
      change W.add (W.add (W.add (l1.toFun ((V1 K).smul c a.1.1))
                                 (l2.toFun ((V1 K).smul c a.1.2.1)))
                          (l3.toFun ((V4 K).smul c a.1.2.2)))
                   (l4.toFun ((V4 K).smul c a.2)) =
             W.smul c (W.add (W.add (W.add (l1.toFun a.1.1) (l2.toFun a.1.2.1))
                                    (l3.toFun a.1.2.2)) (l4.toFun a.2))
      rw [l1.map_smul, l2.map_smul, l3.map_smul, l4.map_smul, W.smul_add, W.smul_add, W.smul_add]
    map_actX := fun a => by
      change W.add (W.add (W.add (l1.toFun ((V1 K).actX a.1.1))
                                 (l2.toFun ((V1 K).actX a.1.2.1)))
                          (l3.toFun ((V4 K).actX a.1.2.2)))
                   (l4.toFun ((V4 K).actX a.2)) =
             W.actX (W.add (W.add (W.add (l1.toFun a.1.1) (l2.toFun a.1.2.1))
                                  (l3.toFun a.1.2.2)) (l4.toFun a.2))
      rw [l1.map_actX, l2.map_actX, l3.map_actX, l4.map_actX, W.actX_add, W.actX_add, W.actX_add]
  }
  { toFun := fun p => (((gAll.toFun p).1.1, liftMid.toFun p), (gAll.toFun p).2)
    map_add := fun a b => by
      dsimp [TiltingCx, A4DirectSum]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact congrArg (fun m => m.1.1) (gAll.map_add a b)
      · exact liftMid.map_add a b
      · exact congrArg (fun m => m.2) (gAll.map_add a b)
    map_smul := fun c a => by
      dsimp [TiltingCx, A4DirectSum]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact congrArg (fun m => m.1.1) (gAll.map_smul c a)
      · exact liftMid.map_smul c a
      · exact congrArg (fun m => m.2) (gAll.map_smul c a)
    map_actX := fun a => by
      dsimp [TiltingCx, A4DirectSum]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact congrArg (fun m => m.1.1) (gAll.map_actX a)
      · exact liftMid.map_actX a
      · exact congrArg (fun m => m.2) (gAll.map_actX a) }

private theorem piToM2_liftM2End_f0 (K : CommRingData) (f : A4Hom (M2Mod K) (M2Mod K))
    (p : (TiltingCx K).deg0.Carrier) :
    (piToM2 K).toFun ((liftM2End_f0 K f).toFun p) = f.toFun ((piToM2 K).toFun p) := by
  let gAll : A4Hom (TiltingCx K).deg0 (M2Mod K) := A4Hom.comp f (piToM2 K)
  have hp : p = (TiltingCx K).deg0.add ((TiltingCx K).deg0.add ((TiltingCx K).deg0.add
      ((inT0_1 K).toFun p.1.1) ((inT0_2 K).toFun p.1.2.1))
      ((inT0_3 K).toFun p.1.2.2)) ((inT0_4 K).toFun p.2) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · change p.1.1 = (V1 K).add ((V1 K).add ((V1 K).add p.1.1 (V1 K).zero) (V1 K).zero) (V1 K).zero
      rw [(V1 K).add_zero, (V1 K).add_zero, (V1 K).add_zero]
    · change p.1.2.1 = (V1 K).add ((V1 K).add ((V1 K).add (V1 K).zero p.1.2.1) (V1 K).zero) (V1 K).zero
      rw [(V1 K).zero_add, (V1 K).add_zero, (V1 K).add_zero]
    · change p.1.2.2 = (V4 K).add ((V4 K).add ((V4 K).add (V4 K).zero (V4 K).zero) p.1.2.2) (V4 K).zero
      rw [(V4 K).zero_add, (V4 K).zero_add, (V4 K).add_zero]
    · change p.2 = (V4 K).add ((V4 K).add ((V4 K).add (V4 K).zero (V4 K).zero) (V4 K).zero) p.2
      rw [(V4 K).zero_add, (V4 K).zero_add, (V4 K).zero_add]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  let W := A4DirectSum (V1 K) (V4 K)
  let l1 := liftV1ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_1 K)))
  let l2 := liftV1ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_2 K)))
  let l3 := liftV4ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_3 K)))
  let l4 := liftV4ToV1V4 K (A4Hom.comp (projM2_V3 K) (A4Hom.comp gAll (inT0_4 K)))
  change (pi3Hom K).toFun (W.add (W.add (W.add (l1.toFun p.1.1) (l2.toFun p.1.2.1))
                                        (l3.toFun p.1.2.2)) (l4.toFun p.2)) = (gAll.toFun p).1.2
  rw [(pi3Hom K).map_add, (pi3Hom K).map_add, (pi3Hom K).map_add,
      pi3_liftV1 K _ p.1.1, pi3_liftV1 K _ p.1.2.1,
      pi3_liftV4 K _ p.1.2.2, pi3_liftV4 K _ p.2]
  have hg := congrArg (fun q => (gAll.toFun q).1.2) hp
  rw [gAll.map_add, gAll.map_add, gAll.map_add] at hg
  exact hg.symm

/-- Canonical lift of any `f : End_A(M₂)` to a chain map `liftM2End K f : T → T`. -/
private def liftM2End (K : CommRingData) (f : A4Hom (M2Mod K) (M2Mod K)) :
    TwoTermMap (TiltingCx K) (TiltingCx K) :=
  let f0 := liftM2End_f0 K f
  have hpi_diff : ∀ v : (TiltingCx K).degNeg1.Carrier,
      (piToM2 K).toFun (f0.toFun ((TiltingCx K).diff.toFun v)) = (M2Mod K).zero := by
    intro v
    rw [piToM2_liftM2End_f0 K f, piToM2_comp_diff K v, A4Hom_map_zero]
  { fNeg1 := factorThroughDiff K (A4Hom.comp f0 (TiltingCx K).diff) hpi_diff
    f0 := f0
    comm := diff_comp_factorThroughDiff K (A4Hom.comp f0 (TiltingCx K).diff) hpi_diff }

private theorem phiRaw_liftM2End (K : CommRingData) (f : A4Hom (M2Mod K) (M2Mod K)) :
    phiRaw K (liftM2End K f) = f := by
  apply A4Hom_ext
  intro m
  change (piToM2 K).toFun ((liftM2End_f0 K f).toFun (secM2 K m)) = f.toFun m
  rw [piToM2_liftM2End_f0 K f, piToM2_secM2 K m]

/-- Sub-part (3.4): canonical `H⁰` ring isomorphism `End_{K^b}(T) ≃+* End_A(M₂)`. -/
private theorem tilting_ring_iso (K : CommRingData) :
    ∃ (R : RingData) (hR : R.Carrier = HomotopyEndCarrier (TiltingCx K))
      (Φ : RingIso R (EndRing (M2Mod K))),
      R.one = hR.symm.mp (Quot.mk _ ⟨A4Hom.id _, A4Hom.id _, rfl⟩) ∧
      (∀ φ ψ : TwoTermMap (TiltingCx K) (TiltingCx K),
        R.add (hR.symm.mp (Quot.mk _ φ)) (hR.symm.mp (Quot.mk _ ψ)) =
        hR.symm.mp (Quot.mk _ ⟨A4Hom.add φ.fNeg1 ψ.fNeg1, A4Hom.add φ.f0 ψ.f0, by
          simp only [A4Hom.comp, A4Hom.add, A4Hom.mk.injEq]; funext a
          rw [(TiltingCx K).diff.map_add]
          exact congrArg₂ (TiltingCx K).deg0.add
            (congrArg (fun h => h.toFun a) φ.comm)
            (congrArg (fun h => h.toFun a) ψ.comm)⟩)) ∧
      (∀ φ ψ : TwoTermMap (TiltingCx K) (TiltingCx K),
        R.mul (hR.symm.mp (Quot.mk _ φ)) (hR.symm.mp (Quot.mk _ ψ)) =
        hR.symm.mp (Quot.mk _ ⟨A4Hom.comp φ.fNeg1 ψ.fNeg1, A4Hom.comp φ.f0 ψ.f0, by
          change A4Hom.comp (A4Hom.comp (TiltingCx K).diff φ.fNeg1) ψ.fNeg1 =
                 A4Hom.comp φ.f0 (A4Hom.comp ψ.f0 (TiltingCx K).diff)
          rw [φ.comm, ← ψ.comm]; rfl⟩)) ∧
      (∀ φ : TwoTermMap (TiltingCx K) (TiltingCx K),
        A4Hom.comp (Φ.toFun (hR.symm.mp (Quot.mk _ φ))) (piToM2 K) =
        A4Hom.comp (piToM2 K) φ.f0) := by
  let toF : HomotopyEndCarrier (TiltingCx K) → A4Hom (M2Mod K) (M2Mod K) :=
    Quot.lift (phiRaw K) (fun _ _ h => phiRaw_htpy_inv K h)
  let invF : A4Hom (M2Mod K) (M2Mod K) → HomotopyEndCarrier (TiltingCx K) :=
    fun f => Quot.mk _ (liftM2End K f)
  let Φ : RingIso (HomotopyEndRing (TiltingCx K)) (EndRing (M2Mod K)) := {
    toFun := toF
    invFun := invF
    left_inv := fun q => by
      induction q using Quot.ind with | _ φ =>
      exact Quot.sound (htpy_of_phiRaw_eq K (phiRaw_liftM2End K (phiRaw K φ)))
    right_inv := fun f => phiRaw_liftM2End K f
    map_one := A4Hom_ext fun m => piToM2_secM2 K m
    map_add := fun a b => by
      induction a using Quot.ind with | _ φ =>
      induction b using Quot.ind with | _ ψ =>
      exact A4Hom_ext fun m => (piToM2 K).map_add _ _
    map_mul := fun a b => by
      induction a using Quot.ind with | _ φ =>
      induction b using Quot.ind with | _ ψ =>
      exact A4Hom_ext fun m => by
        change (piToM2 K).toFun (φ.f0.toFun (ψ.f0.toFun (secM2 K m))) =
               (phiRaw K φ).toFun ((piToM2 K).toFun (ψ.f0.toFun (secM2 K m)))
        exact (congrArg (fun h => h.toFun (ψ.f0.toFun (secM2 K m)))
          (phiRaw_comp_pi K φ)).symm
  }
  refine ⟨HomotopyEndRing (TiltingCx K), rfl, Φ, rfl, ?_, ?_, ?_⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro φ; exact phiRaw_comp_pi K φ

theorem clause3 (K : CommRingData) : IsTiltingEquivalence K :=
  ⟨tilting_hom_shift1 K,
   fun g h1 _ => tilting_hom_shiftNeg1 K g h1,
   tilting_thick_gen K,
   tilting_ring_iso K⟩

/-! ### 6. Clause 4: Concrete Witness (`𝔽₂`) and Negative Contrasts -/

theorem clause4 :
    IsTiltingEquivalence F2Ring ∧
    ¬ Nonempty (A4Iso (M1Mod F2Ring) (M2Mod F2Ring)) ∧
    ¬ StablyIso (V1 F2Ring) (V2 F2Ring) ∧
    ¬ StablyIso (V3 F2Ring) (V2 F2Ring) := by
  refine ⟨clause3 F2Ring, ?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have hL : PropA (M1Mod F2Ring) :=
      PropA_sum (PropA_sum (PropA_V1 F2Ring) (PropA_V2 F2Ring)) (PropA_V4 F2Ring)
    have hR : PropA (M2Mod F2Ring) := PropA_of_iso e hL
    exact not_PropA_V3 F2Ring (PropA_snd (PropA_fst hR))
  · rintro ⟨r, s, ⟨e⟩⟩
    have hR : PropB (A4DirectSum (V2 F2Ring) (A4Pow (V4 F2Ring) s)) :=
      PropB_sum (PropB_V2 F2Ring) (PropB_pow_V4 F2Ring s)
    let eInv : A4Iso (A4DirectSum (V2 F2Ring) (A4Pow (V4 F2Ring) s))
                     (A4DirectSum (V1 F2Ring) (A4Pow (V4 F2Ring) r)) :=
      ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩
    exact not_PropB_V1 F2Ring (PropB_fst (PropB_of_iso eInv hR))
  · rintro ⟨r, s, ⟨e⟩⟩
    have hR : PropA (A4DirectSum (V2 F2Ring) (A4Pow (V4 F2Ring) s)) :=
      PropA_sum (PropA_V2 F2Ring) (PropA_pow_V4 F2Ring s)
    let eInv : A4Iso (A4DirectSum (V2 F2Ring) (A4Pow (V4 F2Ring) s))
                     (A4DirectSum (V3 F2Ring) (A4Pow (V4 F2Ring) r)) :=
      ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩
    exact not_PropA_V3 F2Ring (PropA_fst (PropA_of_iso eInv hR))

end OMA.S_mo_365811.Proof

theorem OMA.solution : type_of% @OMA.S_mo_365811.main :=
  ⟨fun K => ⟨OMA.S_mo_365811.Proof.clause1 K,
             OMA.S_mo_365811.Proof.clause2 K,
             OMA.S_mo_365811.Proof.clause3 K⟩,
   OMA.S_mo_365811.Proof.clause4⟩
