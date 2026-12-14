import OMAStatements.S_mo_212111
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185W5C

open OMA.S_mo_212111

universe u

def sub212111 {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') : Subring (R₁ × R₂) :=
  (f₁.comp (RingHom.fst R₁ R₂)).eqLocus (f₂.comp (RingHom.snd R₁ R₂))

def inst212111 {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') : CommRing (MilnorPullback f₁ f₂) :=
  (inferInstance : CommRing (sub212111 f₁ f₂))

def pr1 {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') :
    @RingHom (MilnorPullback f₁ f₂) R₁ (inst212111 f₁ f₂).toNonAssocSemiring _ :=
  (RingHom.fst R₁ R₂).comp (sub212111 f₁ f₂).subtype

def pr2 {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    (f₁ : R₁ →+* R') (f₂ : R₂ →+* R') :
    @RingHom (MilnorPullback f₁ f₂) R₂ (inst212111 f₁ f₂).toNonAssocSemiring _ :=
  (RingHom.snd R₁ R₂).comp (sub212111 f₁ f₂).subtype

theorem part1 : ∀ (R₁ R₂ R' : Type u) [CommRing R₁] [CommRing R₂] [CommRing R']
      (f₁ : R₁ →+* R') (f₂ : R₂ →+* R'),
      Function.Surjective f₁ →
      ∃ (inst : CommRing (MilnorPullback f₁ f₂))
        (p₁ : @RingHom (MilnorPullback f₁ f₂) R₁ inst.toNonAssocSemiring _)
        (p₂ : @RingHom (MilnorPullback f₁ f₂) R₂ inst.toNonAssocSemiring _),
        (∀ x, f₁ (p₁ x) = f₂ (p₂ x)) ∧
        Function.Surjective p₂ ∧
        (∀ a : R₁, ∀ b : R₂, f₁ a = f₂ b → ∃! x : MilnorPullback f₁ f₂,
          p₁ x = a ∧ p₂ x = b) ∧
        (∀ r' : R', ∃ (a : R₁) (b : R₂), f₁ a - f₂ b = r') := by
  intro R₁ R₂ R' _ _ _ f₁ f₂ hf
  refine ⟨inst212111 f₁ f₂, pr1 f₁ f₂, pr2 f₁ f₂, ?_, ?_, ?_, ?_⟩
  · intro x
    exact x.2
  · intro b
    obtain ⟨a, ha⟩ := hf (f₂ b)
    exact ⟨⟨(a, b), ha⟩, rfl⟩
  · intro a b h
    refine ⟨⟨(a, b), h⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨a', b'⟩, h'⟩ ⟨h1, h2⟩
    change a' = a at h1
    change b' = b at h2
    subst h1 h2
    rfl
  · intro r'
    obtain ⟨a, ha⟩ := hf r'
    exact ⟨a, 0, by simp [ha]⟩

theorem foldr_span {R R' : Type u} [CommRing R] [CommRing R'] {f : R →+* R'}
    {M : Type u} [AddCommGroup M] [Module R M]
    {M' : Type u} [AddCommGroup M'] [Module R' M']
    (B : BaseChangeSpan f M M') (hf : Function.Surjective f) (l : List (R' × M)) :
    ∃ x : M, (l.map fun p => p.1 • B.toFun p.2).foldr (· + ·) 0 = B.toFun x := by
  induction l with
  | nil => exact ⟨0, by simp [B.map_zero]⟩
  | cons p l ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨r, hr⟩ := hf p.1
    refine ⟨r • p.2 + x, ?_⟩
    simp only [List.map_cons, List.foldr_cons]
    rw [hx, B.map_add, B.map_smul, hr]

theorem part2 : (∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Function.Surjective f → Function.Surjective B.toFun) ∧
     (∀ (R R' : Type u) [CommRing R] [CommRing R'] (f : R →+* R')
        (M : Type u) [AddCommGroup M] [Module R M]
        (M' : Type u) [AddCommGroup M'] [Module R' M']
        (B : BaseChangeSpan f M M'),
        Subsingleton M → Subsingleton M') := by
  refine ⟨?_, ?_⟩
  · intro R R' _ _ f M _ _ M' _ _ B hf m'
    obtain ⟨l, hl⟩ := B.span m'
    obtain ⟨x, hx⟩ := foldr_span B hf l
    exact ⟨x, by rw [hl, hx]⟩
  · intro R R' _ _ f M _ _ M' _ _ B hM
    have h0 : ∀ x : M, B.toFun x = 0 := by
      intro x
      rw [Subsingleton.elim x 0, B.map_zero]
    have hall : ∀ m' : M', m' = 0 := by
      intro m'
      obtain ⟨l, hl⟩ := B.span m'
      rw [hl]
      clear hl
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.map_cons, List.foldr_cons]
        rw [h0, smul_zero, zero_add]
        exact ih
    exact ⟨fun a b => by rw [hall a, hall b]⟩

theorem step3 (T : CofiberHomotopyTriple.{u}) (n : ℤ)
    (hlow : ∀ k < n, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k)) :
    Subsingleton (T.G₁ n) ∧ Subsingleton (T.G₂ n) ∧ Subsingleton (T.G' n) := by
  let _ := T.inst₁ n
  let _ := T.inst₂ n
  let _ := T.inst' n
  have hsurj := T.bottom_surj₁ n hlow
  have hinj := (T.mv_bij n).1
  have h2 : Subsingleton (T.G₂ n) := by
    have : ∀ b : T.G₂ n, b = 0 := by
      intro b
      obtain ⟨a, ha⟩ := hsurj (T.α₂ n b)
      have := @hinj (a, b) (0, 0) (by simp [ha])
      exact (Prod.ext_iff.1 this).2
    exact ⟨fun a b => by rw [this a, this b]⟩
  have h' := T.bottom_zero₂ n hlow h2
  have h1 : Subsingleton (T.G₁ n) := by
    have : ∀ a : T.G₁ n, a = 0 := by
      intro a
      have := @hinj (a, 0) (0, 0) (Subsingleton.elim _ _)
      exact (Prod.ext_iff.1 this).1
    exact ⟨fun a b => by rw [this a, this b]⟩
  exact ⟨h1, h2, h'⟩

theorem part3 : ∀ (T : CofiberHomotopyTriple.{u}),
      IsConnective T →
      ∀ k : ℤ, Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
  intro T ⟨n₀, hn₀⟩
  have key : ∀ m : ℕ, ∀ k < n₀ + m,
      Subsingleton (T.G₁ k) ∧ Subsingleton (T.G₂ k) ∧ Subsingleton (T.G' k) := by
    intro m
    induction m with
    | zero => simpa using hn₀
    | succ m ih =>
      intro k hk
      rcases lt_or_eq_of_le (show k ≤ n₀ + m by push_cast at hk; omega) with h | h
      · exact ih k h
      · subst h
        exact step3 T _ ih
  intro k
  have := key (k - n₀ + 1).toNat k (by omega)
  exact this

theorem part4 : ∀ (C D : SmallCat.{u}) (F : SmallFunctor C D) (R : SmallFunctor D C),
      MilnorDescentAdjunction C D F R → Nonempty (CatEquivalence C D F R) := by
  intro C D F R A
  exact ⟨⟨A.η, A.η_iso, @A.η_nat, A.ε,
    fun Y => A.ε_iso_of_cofiber_zero Y (part3 _ (A.cofiber_conn Y)), @A.ε_nat⟩⟩

def triple5 : CofiberHomotopyTriple.{0} where
  G₁ := fun _ => ℤ
  G₂ := fun _ => ℤ
  G' := fun _ => ℤ × ℤ
  inst₁ := fun _ => inferInstance
  inst₂ := fun _ => inferInstance
  inst' := fun _ => inferInstance
  α₁ := fun _ => AddMonoidHom.inl ℤ ℤ
  α₂ := fun _ => -AddMonoidHom.inr ℤ ℤ
  mv_bij := by
    intro k
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simp only [AddMonoidHom.neg_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
        sub_neg_eq_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq] at h
      rw [h.1, h.2]
    · rintro ⟨a, b⟩
      exact ⟨(a, b), by simp⟩
  bottom_surj₁ := by
    intro n h
    exact absurd (h (n - 1) (by omega)).1 (fun hs => by
      have := @Subsingleton.elim ℤ hs 0 1
      omega)
  bottom_zero₂ := by
    intro n h
    exact absurd (h (n - 1) (by omega)).1 (fun hs => by
      have := @Subsingleton.elim ℤ hs 0 1
      omega)

theorem part5 : ∃ (T : CofiberHomotopyTriple.{0}),
      ∀ k : ℤ, ¬ Subsingleton (T.G₁ k) ∧ ¬ Subsingleton (T.G₂ k) ∧ ¬ Subsingleton (T.G' k) := by
  refine ⟨triple5, fun k => ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩⟩
  · have := @Subsingleton.elim ℤ hs 0 1
    omega
  · have := @Subsingleton.elim ℤ hs 0 1
    omega
  · have := @Subsingleton.elim (ℤ × ℤ) hs (0, 0) (1, 0)
    simp at this

theorem all212111 : type_of% @OMA.S_mo_212111.main.{u} :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA.X185W5C

theorem OMA.solution : type_of% @OMA.S_mo_212111.main := OMA.X185W5C.all212111
