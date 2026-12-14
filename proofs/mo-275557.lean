import OMAStatements.S_mo_275557

open OMA.S_mo_275557

namespace OMA.P_mo_275557

/-! ### Part 1: Pointwise Characterization & Normality of `ker χ` -/

private theorem inKerChi_iff (C : ClosureSpace) (f : ClosureAut C) :
    InKerChi C f ↔
      ∀ a : C.Carrier, C.cl (fun y => y = a) (f.fn a) ∧ C.cl (fun y => y = a) (f.inv a) := by
  constructor
  · intro hker a
    have hcl : IsClosed C (C.cl (fun y => y = a)) := fun x hx => C.idempotent _ x hx
    have ha : C.cl (fun y => y = a) a := C.extensive _ a rfl
    constructor
    · exact (hker _ hcl a).mpr ha
    · have h1 := (hker _ hcl (f.inv a)).mp
      rw [f.right_inv] at h1
      exact h1 ha
  · intro hpt S hS x
    constructor
    · intro hfx
      have hsub : ∀ y, y = f.fn x → S y := fun y hy => hy ▸ hfx
      have h1 : C.cl (fun y => y = f.fn x) x := by
        have h2 := (hpt (f.fn x)).2
        rw [f.left_inv] at h2
        exact h2
      exact hS x (C.monotone _ S hsub x h1)
    · intro hx
      have hsub : ∀ y, y = x → S y := fun y hy => hy ▸ hx
      exact hS (f.fn x) (C.monotone _ S hsub (f.fn x) (hpt x).1)

private theorem inKerChi_id (C : ClosureSpace) : InKerChi C (ClosureAut.id C) :=
  fun _ _ _ => Iff.rfl

private theorem inKerChi_comp {C : ClosureSpace} {f g : ClosureAut C}
    (hf : InKerChi C f) (hg : InKerChi C g) : InKerChi C (ClosureAut.comp g f) :=
  fun S hS x => (hg S hS (f.fn x)).trans (hf S hS x)

private theorem inKerChi_symm {C : ClosureSpace} {f : ClosureAut C}
    (hf : InKerChi C f) : InKerChi C (ClosureAut.symm f) := by
  intro S hS x
  change S (f.inv x) ↔ S x
  have h := hf S hS (f.inv x)
  rw [f.right_inv] at h
  exact h.symm

private theorem isClosed_preimage {C : ClosureSpace} (g : ClosureAut C)
    {S : C.Carrier → Prop} (hS : IsClosed C S) :
    IsClosed C (fun x => S (g.fn x)) := by
  intro x hx
  have h1 : img g.fn (C.cl (fun u => S (g.fn u))) (g.fn x) := ⟨x, hx, rfl⟩
  have h2 : C.cl (img g.fn (fun u => S (g.fn u))) (g.fn x) := (g.pres_cl _ (g.fn x)).mpr h1
  have hsub : ∀ y, img g.fn (fun u => S (g.fn u)) y → S y := by
    rintro y ⟨u, hu, rfl⟩
    exact hu
  exact hS (g.fn x) (C.monotone _ S hsub (g.fn x) h2)

private theorem inKerChi_conj {C : ClosureSpace} {f g : ClosureAut C}
    (hf : InKerChi C f) :
    InKerChi C (ClosureAut.comp g (ClosureAut.comp f (ClosureAut.symm g))) := by
  intro S hS x
  change S (g.fn (f.fn (g.inv x))) ↔ S x
  have hT : IsClosed C (fun u => S (g.fn u)) := isClosed_preimage g hS
  have h1 := hf (fun u => S (g.fn u)) hT (g.inv x)
  rw [g.right_inv] at h1
  exact h1

/-! ### Part 2: Non-Degeneracy & `ker χ = Scalars = Z(GL₂(K))` -/

private theorem field_add_left_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h' := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.neg_add, K.zero_add, K.zero_add] at h'
  exact h'

private theorem field_add_right_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a c = K.add b c) : a = b := by
  rw [K.add_comm a c, K.add_comm b c] at h
  exact field_add_left_cancel K h

private theorem field_neg_unique (K : FieldData) {a b : K.Carrier}
    (h : K.add a b = K.zero) : b = K.neg a := by
  apply field_add_left_cancel K (a := a)
  rw [h, K.add_neg]

private theorem field_neg_mul_one (K : FieldData) (a : K.Carrier) :
    K.mul (K.neg K.one) a = K.neg a := by
  apply field_neg_unique K
  have h : K.add a (K.mul (K.neg K.one) a) = K.mul (K.add K.one (K.neg K.one)) a := by
    rw [K.right_distrib, K.one_mul]
  rw [h, K.add_neg, K.zero_mul]

private theorem vecSpan_neg (K : FieldData) {S : (K.Carrier × K.Carrier) → Prop}
    {v : K.Carrier × K.Carrier} (hv : VecSpan K S v) :
    VecSpan K S (K.neg v.1, K.neg v.2) := by
  have h := VecSpan.smul (K.neg K.one) hv
  rw [field_neg_mul_one K v.1, field_neg_mul_one K v.2] at h
  exact h

private theorem vecSpanCl_nonDegenerate (K : FieldData) :
    IsNonDegenerate (vecSpanCl K) := by
  intro X Y hunion ⟨x, hxX, hxNotY⟩ y hyY
  have hxy_union : VecSpan K (fun t => X t ∨ Y t) (K.add x.1 y.1, K.add x.2 y.2) := by
    have hxU : VecSpan K (fun t => X t ∨ Y t) x :=
      (vecSpanCl K).monotone X (fun t => X t ∨ Y t) (fun _ h => Or.inl h) x hxX
    have hyU : VecSpan K (fun t => X t ∨ Y t) y :=
      (vecSpanCl K).monotone Y (fun t => X t ∨ Y t) (fun _ h => Or.inr h) y hyY
    exact VecSpan.add hxU hyU
  rcases (hunion _).mp hxy_union with hxyX | hxyY
  · have hnx : VecSpan K X (K.neg x.1, K.neg x.2) := vecSpan_neg K hxX
    have hsum := VecSpan.add hnx hxyX
    have h1 : K.add (K.neg x.1) (K.add x.1 y.1) = y.1 := by
      rw [← K.add_assoc, K.neg_add, K.zero_add]
    have h2 : K.add (K.neg x.2) (K.add x.2 y.2) = y.2 := by
      rw [← K.add_assoc, K.neg_add, K.zero_add]
    rw [h1, h2] at hsum
    exact hsum
  · exfalso
    apply hxNotY
    have hny : VecSpan K Y (K.neg y.1, K.neg y.2) := vecSpan_neg K hyY
    have hsum := VecSpan.add hxyY hny
    have h1 : K.add (K.add x.1 y.1) (K.neg y.1) = x.1 := by
      rw [K.add_assoc, K.add_neg, K.add_zero]
    have h2 : K.add (K.add x.2 y.2) (K.neg y.2) = x.2 := by
      rw [K.add_assoc, K.add_neg, K.add_zero]
    rw [h1, h2] at hsum
    exact hsum

private theorem vecSpan_singleton (K : FieldData) (v w : K.Carrier × K.Carrier) :
    VecSpan K (fun y => y = v) w → ∃ c : K.Carrier, w = (K.mul c v.1, K.mul c v.2) := by
  intro hw
  induction hw with
  | zero => exact ⟨K.zero, by rw [K.zero_mul, K.zero_mul]⟩
  | mem h => subst h; exact ⟨K.one, by rw [K.one_mul, K.one_mul]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨c1, h1⟩ := ih1
    obtain ⟨c2, h2⟩ := ih2
    refine ⟨K.add c1 c2, ?_⟩
    rw [h1, h2, K.right_distrib, K.right_distrib]
  | smul d _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨K.mul d c, ?_⟩
    rw [hc, K.mul_assoc, K.mul_assoc]

private theorem linAut_basis_decomp (K : FieldData) (T : LinAut K)
    (v : K.Carrier × K.Carrier) :
    T.fn v = (K.add (K.mul v.1 (T.fn (K.one, K.zero)).1) (K.mul v.2 (T.fn (K.zero, K.one)).1),
              K.add (K.mul v.1 (T.fn (K.one, K.zero)).2) (K.mul v.2 (T.fn (K.zero, K.one)).2)) := by
  have hv : v = (K.add (K.mul v.1 K.one) (K.mul v.2 K.zero),
                 K.add (K.mul v.1 K.zero) (K.mul v.2 K.one)) := by
    rw [K.mul_one, K.mul_zero, K.add_zero, K.mul_zero, K.mul_one, K.zero_add]
  calc T.fn v
    _ = T.fn (K.add (K.mul v.1 K.one) (K.mul v.2 K.zero),
              K.add (K.mul v.1 K.zero) (K.mul v.2 K.one)) := congrArg T.fn hv
    _ = _ := by
        rw [T.map_add (K.mul v.1 K.one, K.mul v.1 K.zero) (K.mul v.2 K.zero, K.mul v.2 K.one),
            T.map_smul v.1 (K.one, K.zero), T.map_smul v.2 (K.zero, K.one)]

private theorem linAut_inKerChi_iff_scalar (K : FieldData) (T : LinAut K) :
    InKerChi (vecSpanCl K) (linAutToClosureAut K T) ↔
      ∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2) := by
  constructor
  · intro hker
    have hpt := (inKerChi_iff (vecSpanCl K) (linAutToClosureAut K T)).mp hker
    obtain ⟨a, ha⟩ := vecSpan_singleton K (K.one, K.zero) _ (hpt (K.one, K.zero)).1
    obtain ⟨d, hd⟩ := vecSpan_singleton K (K.zero, K.one) _ (hpt (K.zero, K.one)).1
    obtain ⟨c, hc⟩ := vecSpan_singleton K (K.one, K.one) _ (hpt (K.one, K.one)).1
    change T.fn (K.one, K.zero) = (K.mul a K.one, K.mul a K.zero) at ha
    change T.fn (K.zero, K.one) = (K.mul d K.zero, K.mul d K.one) at hd
    change T.fn (K.one, K.one) = (K.mul c K.one, K.mul c K.one) at hc
    rw [K.mul_one, K.mul_zero] at ha
    rw [K.mul_zero, K.mul_one] at hd
    rw [K.mul_one] at hc
    have hsum : T.fn (K.one, K.one) = (a, d) := by
      have h11 : (K.one, K.one) = (K.add K.one K.zero, K.add K.zero K.one) := by
        rw [K.add_zero, K.zero_add]
      rw [h11, T.map_add (K.one, K.zero) (K.zero, K.one), ha, hd, K.add_zero, K.zero_add]
    have hca : c = a := congrArg Prod.fst (hc.symm.trans hsum)
    have hcd : c = d := congrArg Prod.snd (hc.symm.trans hsum)
    have hT : ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2) := by
      intro v
      rw [linAut_basis_decomp K T v, ha, hd, ← hca, ← hcd,
          K.mul_zero, K.add_zero, K.mul_zero, K.zero_add,
          K.mul_comm v.1 c, K.mul_comm v.2 c]
    refine ⟨c, ?_, hT⟩
    intro hc0
    have hT0 : T.fn (K.one, K.zero) = T.fn (K.zero, K.zero) := by
      rw [hT (K.one, K.zero), hc0, K.zero_mul, K.zero_mul, T.map_zero]
    have h10 : (K.one, K.zero) = (K.zero, K.zero) := by
      have hinv := congrArg T.inv hT0
      rw [T.left_inv, T.left_inv] at hinv
      exact hinv
    exact K.one_ne_zero (congrArg Prod.fst h10)
  · rintro ⟨c, hc0, hT⟩
    rw [inKerChi_iff]
    intro v
    constructor
    · change VecSpan K (fun y => y = v) (T.fn v)
      rw [hT v]
      exact VecSpan.smul c (VecSpan.mem rfl)
    · change VecSpan K (fun y => y = v) (T.inv v)
      have hinv : T.inv v = (K.mul (K.inv c) v.1, K.mul (K.inv c) v.2) := by
        have h1 : T.fn (K.mul (K.inv c) v.1, K.mul (K.inv c) v.2) = v := by
          rcases v with ⟨v1, v2⟩
          rw [hT, ← K.mul_assoc, ← K.mul_assoc, K.mul_inv_cancel c hc0, K.one_mul, K.one_mul]
        have h2 := congrArg T.inv h1
        rw [T.left_inv] at h2
        exact h2.symm
      rw [hinv]
      exact VecSpan.smul (K.inv c) (VecSpan.mem rfl)

private def shear12 (K : FieldData) : LinAut K where
  fn v := (K.add v.1 v.2, v.2)
  inv v := (K.add v.1 (K.neg v.2), v.2)
  left_inv v := by
    apply Prod.ext
    · dsimp; rw [K.add_assoc, K.add_neg, K.add_zero]
    · rfl
  right_inv v := by
    apply Prod.ext
    · dsimp; rw [K.add_assoc, K.neg_add, K.add_zero]
    · rfl
  map_zero := by rw [K.add_zero]
  map_add u v := by
    apply Prod.ext
    · dsimp
      rw [K.add_assoc u.1 v.1, ← K.add_assoc v.1 u.2 v.2, K.add_comm v.1 u.2,
          K.add_assoc u.2 v.1 v.2, ← K.add_assoc u.1 u.2]
    · rfl
  map_smul c v := by
    apply Prod.ext
    · dsimp; rw [K.left_distrib]
    · rfl

private def shear21 (K : FieldData) : LinAut K where
  fn v := (v.1, K.add v.1 v.2)
  inv v := (v.1, K.add (K.neg v.1) v.2)
  left_inv v := by
    apply Prod.ext
    · rfl
    · dsimp; rw [← K.add_assoc, K.neg_add, K.zero_add]
  right_inv v := by
    apply Prod.ext
    · rfl
    · dsimp; rw [← K.add_assoc, K.add_neg, K.zero_add]
  map_zero := by rw [K.add_zero]
  map_add u v := by
    apply Prod.ext
    · rfl
    · dsimp
      rw [K.add_assoc u.1 v.1, ← K.add_assoc v.1 u.2 v.2, K.add_comm v.1 u.2,
          K.add_assoc u.2 v.1 v.2, ← K.add_assoc u.1 u.2]
  map_smul c v := by
    apply Prod.ext
    · rfl
    · dsimp; rw [K.left_distrib]

private theorem linAut_scalar_iff_center (K : FieldData) (T : LinAut K) :
    (∃ c : K.Carrier, c ≠ K.zero ∧ ∀ v, T.fn v = (K.mul c v.1, K.mul c v.2)) ↔
      ∀ (G : LinAut K) (v : K.Carrier × K.Carrier), T.fn (G.fn v) = G.fn (T.fn v) := by
  constructor
  · rintro ⟨c, _, hT⟩ G v
    rw [hT (G.fn v), hT v, G.map_smul c v]
  · intro hcent
    let a := (T.fn (K.one, K.zero)).1
    let b := (T.fn (K.one, K.zero)).2
    let p := (T.fn (K.zero, K.one)).1
    let q := (T.fn (K.zero, K.one)).2
    have h12_1 := hcent (shear12 K) (K.one, K.zero)
    have h12_2 := hcent (shear12 K) (K.zero, K.one)
    have h21_2 := hcent (shear21 K) (K.zero, K.one)
    have hb0 : b = K.zero := by
      have h1 : a = K.add a b := by
        have h := congrArg Prod.fst h12_1
        dsimp only [shear12] at h
        rw [K.add_zero] at h
        exact h
      have h2 : K.add a K.zero = K.add a b := by rw [K.add_zero]; exact h1
      exact (field_add_left_cancel K h2).symm
    have haq : a = q := by
      have h := congrArg Prod.fst h12_2
      dsimp only [shear12] at h
      rw [K.zero_add] at h
      have h11 : (K.one, K.one) = (K.add K.one K.zero, K.add K.zero K.one) := by
        rw [K.add_zero, K.zero_add]
      rw [h11, T.map_add (K.one, K.zero) (K.zero, K.one)] at h
      dsimp only at h
      rw [K.add_comm p q] at h
      exact field_add_right_cancel K h
    have hp0 : p = K.zero := by
      have h := congrArg Prod.snd h21_2
      dsimp only [shear21] at h
      rw [K.zero_add] at h
      have h2 : K.add K.zero q = K.add p q := by rw [K.zero_add]; exact h
      exact (field_add_right_cancel K h2).symm
    have hT : ∀ v, T.fn v = (K.mul a v.1, K.mul a v.2) := by
      intro v
      rw [linAut_basis_decomp K T v]
      change (K.add (K.mul v.1 a) (K.mul v.2 p), K.add (K.mul v.1 b) (K.mul v.2 q)) =
             (K.mul a v.1, K.mul a v.2)
      rw [hp0, hb0, ← haq, K.mul_zero, K.add_zero, K.mul_zero, K.zero_add,
          K.mul_comm v.1 a, K.mul_comm v.2 a]
    refine ⟨a, ?_, hT⟩
    intro ha0
    have hT0 : T.fn (K.one, K.zero) = T.fn (K.zero, K.zero) := by
      rw [hT (K.one, K.zero), ha0, K.zero_mul, K.zero_mul, T.map_zero]
    have h10 : (K.one, K.zero) = (K.zero, K.zero) := by
      have hinv := congrArg T.inv hT0
      rw [T.left_inv, T.left_inv] at hinv
      exact hinv
    exact K.one_ne_zero (congrArg Prod.fst h10)

/-! ### Part 3: Concrete Witnesses (`𝔽₃²` & `blockSpace`) -/

private theorem fin3_neg_neg : ∀ a : Fin 3, fieldF3.neg (fieldF3.neg a) = a
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => by apply Fin.ext; dsimp [fieldF3]
  | ⟨n + 3, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))

private theorem fin3_neg_add : ∀ a b : Fin 3,
    fieldF3.neg (fieldF3.add a b) = fieldF3.add (fieldF3.neg a) (fieldF3.neg b)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => by apply Fin.ext; dsimp [fieldF3]
  | ⟨n + 3, h⟩, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))
  | _, ⟨m + 3, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 m))

private theorem fin3_neg_mul : ∀ c a : Fin 3,
    fieldF3.neg (fieldF3.mul c a) = fieldF3.mul c (fieldF3.neg a)
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => by apply Fin.ext; dsimp [fieldF3]
  | ⟨n + 3, h⟩, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))
  | _, ⟨m + 3, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 m))

private theorem fin3_neg_eq_mul2 : ∀ a : Fin 3,
    fieldF3.neg a = fieldF3.mul ⟨2, by decide⟩ a
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => by apply Fin.ext; dsimp [fieldF3]
  | ⟨n + 3, h⟩ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 3 n))

private def negIdF3 : LinAut fieldF3 where
  fn v := (fieldF3.neg v.1, fieldF3.neg v.2)
  inv v := (fieldF3.neg v.1, fieldF3.neg v.2)
  left_inv v := Prod.ext (fin3_neg_neg v.1) (fin3_neg_neg v.2)
  right_inv v := Prod.ext (fin3_neg_neg v.1) (fin3_neg_neg v.2)
  map_zero := by apply Prod.ext <;> apply Fin.ext <;> rfl
  map_add u v := Prod.ext (fin3_neg_add u.1 v.1) (fin3_neg_add u.2 v.2)
  map_smul c v := Prod.ext (fin3_neg_mul c v.1) (fin3_neg_mul c v.2)

private def flipBlock0Fn : Fin 2 × Fin 2 → Fin 2 × Fin 2
  | (⟨0, _⟩, ⟨0, _⟩) => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | (⟨0, _⟩, ⟨1, _⟩) => (⟨0, by decide⟩, ⟨0, by decide⟩)
  | p => p

private def swapBlocksFn : Fin 2 × Fin 2 → Fin 2 × Fin 2
  | (⟨0, _⟩, j) => (⟨1, by decide⟩, j)
  | (⟨1, _⟩, j) => (⟨0, by decide⟩, j)

private theorem flipBlock0_inv : ∀ p : Fin 2 × Fin 2, flipBlock0Fn (flipBlock0Fn p) = p
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨0, _⟩, ⟨1, _⟩) | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨1, _⟩) =>
      by apply Prod.ext <;> apply Fin.ext <;> rfl
  | (⟨n + 2, h⟩, _) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  | (_, ⟨m + 2, h⟩) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))

private theorem flipBlock0_fst : ∀ p : Fin 2 × Fin 2, (flipBlock0Fn p).1 = p.1
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨0, _⟩, ⟨1, _⟩) | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨1, _⟩) => by apply Fin.ext; rfl
  | (⟨n + 2, h⟩, _) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  | (_, ⟨m + 2, h⟩) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))

private theorem swapBlocks_inv : ∀ p : Fin 2 × Fin 2, swapBlocksFn (swapBlocksFn p) = p
  | (⟨0, _⟩, ⟨0, _⟩) | (⟨0, _⟩, ⟨1, _⟩) | (⟨1, _⟩, ⟨0, _⟩) | (⟨1, _⟩, ⟨1, _⟩) =>
      by apply Prod.ext <;> apply Fin.ext <;> rfl
  | (⟨n + 2, h⟩, _) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  | (_, ⟨m + 2, h⟩) => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 m))

private theorem swapBlocks_fst : ∀ (a b c : Fin 2),
    (swapBlocksFn (a, b)).1 = (swapBlocksFn (a, c)).1
  | ⟨0, _⟩, _, _ => by apply Fin.ext; rfl
  | ⟨1, _⟩, _, _ => by apply Fin.ext; rfl
  | ⟨n + 2, h⟩, _, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))

private theorem swapBlocks_snd : ∀ (a b : Fin 2), (swapBlocksFn (a, b)).2 = b
  | ⟨0, _⟩, _ => by apply Fin.ext; rfl
  | ⟨1, _⟩, _ => by apply Fin.ext; rfl
  | ⟨n + 2, h⟩, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))

private def flipBlock0 : ClosureAut blockSpace where
  fn := flipBlock0Fn
  inv := flipBlock0Fn
  left_inv := flipBlock0_inv
  right_inv := flipBlock0_inv
  pres_cl S y := by
    constructor
    · rintro ⟨j, ⟨x1, x2⟩, hx, hxj⟩
      have hfst : x1 = y.1 := by
        have h1 : (flipBlock0Fn (x1, x2)).1 = y.1 := by rw [hxj]
        rw [flipBlock0_fst (x1, x2)] at h1
        exact h1
      refine ⟨flipBlock0Fn y, ⟨x2, ?_⟩, flipBlock0_inv y⟩
      rw [flipBlock0_fst y, ← hfst]
      exact hx
    · rintro ⟨u, ⟨j, hj⟩, huy⟩
      have hfst : u.1 = y.1 := by
        have h1 : (flipBlock0Fn u).1 = y.1 := by rw [huy]
        rw [flipBlock0_fst u] at h1
        exact h1
      refine ⟨(flipBlock0Fn (u.1, j)).2, (u.1, j), hj, ?_⟩
      apply Prod.ext
      · rw [flipBlock0_fst, hfst]
      · rfl

private def swapBlocks : ClosureAut blockSpace where
  fn := swapBlocksFn
  inv := swapBlocksFn
  left_inv := swapBlocks_inv
  right_inv := swapBlocks_inv
  pres_cl S y := by
    rcases y with ⟨y1, y2⟩
    constructor
    · rintro ⟨j, ⟨x1, x2⟩, hx, hxj⟩
      refine ⟨swapBlocksFn (y1, y2), ⟨x2, ?_⟩, swapBlocks_inv (y1, y2)⟩
      have h1 : (swapBlocksFn (y1, y2)).1 = x1 := by
        have h2 := congrArg swapBlocksFn hxj
        rw [swapBlocks_inv] at h2
        have h3 : x1 = (swapBlocksFn (y1, j)).1 := congrArg Prod.fst h2
        rw [swapBlocks_fst y1 y2 j]
        exact h3.symm
      rw [h1]
      exact hx
    · rintro ⟨⟨u1, u2⟩, ⟨j, hj⟩, huy⟩
      refine ⟨j, (u1, j), hj, ?_⟩
      apply Prod.ext
      · rw [swapBlocks_fst u1 j u2]
        rw [huy]
      · exact swapBlocks_snd u1 j

private theorem part3_witnesses :
    IsNonDegenerate (vecSpanCl fieldF3) ∧
    (∃ T : LinAut fieldF3,
      T.fn (fieldF3.one, fieldF3.zero) ≠ (fieldF3.one, fieldF3.zero) ∧
      InKerChi (vecSpanCl fieldF3) (linAutToClosureAut fieldF3 T) ∧
      ∀ (G : LinAut fieldF3) (v : fieldF3.Carrier × fieldF3.Carrier),
        T.fn (G.fn v) = G.fn (T.fn v)) ∧
    ¬ IsNonDegenerate blockSpace ∧
    (∀ x : blockSpace.Carrier, ¬ blockSpace.cl (fun _ => False) x) ∧
    (∃ f : ClosureAut blockSpace,
      f.fn (⟨0, by decide⟩, ⟨0, by decide⟩) ≠ (⟨0, by decide⟩, ⟨0, by decide⟩) ∧
      InKerChi blockSpace f ∧
      ¬ InCenter blockSpace f) := by
  refine ⟨vecSpanCl_nonDegenerate fieldF3, ?_, ?_, ?_, ?_⟩
  · have hscal : ∃ c : fieldF3.Carrier, c ≠ fieldF3.zero ∧
        ∀ v, negIdF3.fn v = (fieldF3.mul c v.1, fieldF3.mul c v.2) :=
      ⟨⟨2, by decide⟩,
       fun h => Nat.noConfusion (congrArg Fin.val h),
       fun v => Prod.ext (fin3_neg_eq_mul2 v.1) (fin3_neg_eq_mul2 v.2)⟩
    have hne : negIdF3.fn (fieldF3.one, fieldF3.zero) ≠ (fieldF3.one, fieldF3.zero) := by
      intro h
      have h21 : (2 : Nat) = 1 := congrArg (fun p => p.1.val) h
      exact Nat.noConfusion (Nat.succ.inj h21)
    exact ⟨negIdF3, hne,
      (linAut_inKerChi_iff_scalar fieldF3 negIdF3).mpr hscal,
      (linAut_scalar_iff_center fieldF3 negIdF3).mp hscal⟩
  · intro hnd
    let X : blockSpace.Carrier → Prop := fun p => p.1 = ⟨0, by decide⟩
    let Y : blockSpace.Carrier → Prop := fun p => p.1 = ⟨1, by decide⟩
    have hunion : ∀ z, blockSpace.cl (fun t => X t ∨ Y t) z ↔
        blockSpace.cl X z ∨ blockSpace.cl Y z := by
      intro z
      constructor
      · rintro ⟨j, h | h⟩
        · exact Or.inl ⟨j, h⟩
        · exact Or.inr ⟨j, h⟩
      · rintro (⟨j, h⟩ | ⟨j, h⟩)
        · exact ⟨j, Or.inl h⟩
        · exact ⟨j, Or.inr h⟩
    have hx : ∃ x, blockSpace.cl X x ∧ ¬ blockSpace.cl Y x :=
      ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), ⟨⟨0, by decide⟩, rfl⟩,
       fun ⟨_, h⟩ => Nat.noConfusion (congrArg Fin.val h)⟩
    have hy : blockSpace.cl Y (⟨1, by decide⟩, ⟨0, by decide⟩) := ⟨⟨0, by decide⟩, rfl⟩
    obtain ⟨_, h10⟩ := hnd X Y hunion hx (⟨1, by decide⟩, ⟨0, by decide⟩) hy
    exact Nat.noConfusion (congrArg Fin.val h10)
  · intro _ ⟨_, hf⟩
    exact hf
  · refine ⟨flipBlock0, ?_, ?_, ?_⟩
    · intro h
      have h10 : (1 : Nat) = 0 := congrArg (fun p => p.2.val) h
      exact Nat.noConfusion h10
    · rw [inKerChi_iff]
      intro a
      exact ⟨⟨a.2, Prod.ext (flipBlock0_fst a) rfl⟩, ⟨a.2, Prod.ext (flipBlock0_fst a) rfl⟩⟩
    · intro hcent
      have h := hcent swapBlocks (⟨0, by decide⟩, ⟨0, by decide⟩)
      have h01 : (0 : Nat) = 1 := congrArg (fun p => p.2.val) h
      exact Nat.noConfusion h01

end OMA.P_mo_275557

theorem OMA.solution : type_of% @OMA.S_mo_275557.main :=
  ⟨fun C f _ =>
    ⟨OMA.P_mo_275557.inKerChi_iff C f,
     OMA.P_mo_275557.inKerChi_id C,
     fun hf hg => OMA.P_mo_275557.inKerChi_comp hf hg,
     fun hf => OMA.P_mo_275557.inKerChi_symm hf,
     fun hf => OMA.P_mo_275557.inKerChi_conj hf⟩,
   fun K =>
    ⟨OMA.P_mo_275557.vecSpanCl_nonDegenerate K,
     fun T =>
      ⟨OMA.P_mo_275557.linAut_inKerChi_iff_scalar K T,
       OMA.P_mo_275557.linAut_scalar_iff_center K T⟩⟩,
   OMA.P_mo_275557.part3_witnesses⟩
