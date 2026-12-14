import OMAStatements.S_mo_202654

namespace OMA.P_mo_202654

open OMA.S_mo_202654

section RingModHelpers

variable {K H : Type} (R : CommRingData K) (Mod : ModData R H)

private theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_mul_one (a : K) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem r_right_distrib (a b c : K) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem r_mul_zero (a : K) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h1 : R.add (R.mul a R.zero) R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [r_add_zero]; exact h
  exact (r_add_left_cancel R h1).symm

private theorem r_zero_mul (a : K) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, r_mul_zero]

private theorem r_mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  have h := R.left_distrib a b (R.neg b)
  rw [R.add_neg, r_mul_zero] at h
  have h1 : R.add (R.mul a b) (R.mul a (R.neg b)) = R.add (R.mul a b) (R.neg (R.mul a b)) := by
    rw [R.add_neg]; exact h.symm
  exact r_add_left_cancel R h1

private theorem r_neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, r_mul_neg, R.mul_comm]

private theorem r_neg_neg (a : K) : R.neg (R.neg a) = a := by
  have h1 : R.add (R.neg a) (R.neg (R.neg a)) = R.add (R.neg a) a := by
    rw [R.add_neg, r_neg_add]
  exact r_add_left_cancel R h1

private theorem r_neg_zero : R.neg R.zero = R.zero := by
  have h1 : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact r_add_left_cancel R h1

private theorem r_neg_add_distrib (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  have h1 : R.add (R.add a b) (R.neg (R.add a b)) =
      R.add (R.add a b) (R.add (R.neg a) (R.neg b)) := by
    rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b),
        R.add_comm b (R.neg a), R.add_assoc, R.add_neg, r_add_zero, R.add_neg]
  exact r_add_left_cancel R h1

private theorem r_swap4 (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

private theorem r_double_half (half : K) (hhalf : R.mul half (R.add R.one R.one) = R.one) (a : K) :
    R.mul half (R.add a a) = a := by
  have h2 : R.add a a = R.mul (R.add R.one R.one) a := by
    rw [r_right_distrib, R.one_mul]
  rw [h2, ← R.mul_assoc, hhalf, R.one_mul]

private theorem m_add_zero (x : H) : Mod.add x Mod.zero = x := by
  rw [Mod.add_comm, Mod.zero_add]

private theorem m_neg_add (x : H) : Mod.add (Mod.neg x) x = Mod.zero := by
  rw [Mod.add_comm, Mod.add_neg]

private theorem m_add_left_cancel {x y z : H} (h : Mod.add x y = Mod.add x z) : y = z := by
  have h1 := congrArg (Mod.add (Mod.neg x)) h
  rw [← Mod.add_assoc, ← Mod.add_assoc, m_neg_add, Mod.zero_add, Mod.zero_add] at h1
  exact h1

private theorem m_smul_zero (a : K) : Mod.smul a Mod.zero = Mod.zero := by
  have h := Mod.smul_add a Mod.zero Mod.zero
  rw [Mod.zero_add] at h
  have h1 : Mod.add (Mod.smul a Mod.zero) Mod.zero =
      Mod.add (Mod.smul a Mod.zero) (Mod.smul a Mod.zero) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod h1).symm

private theorem m_zero_smul (x : H) : Mod.smul R.zero x = Mod.zero := by
  have h := Mod.add_smul R.zero R.zero x
  rw [R.zero_add] at h
  have h1 : Mod.add (Mod.smul R.zero x) Mod.zero =
      Mod.add (Mod.smul R.zero x) (Mod.smul R.zero x) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod h1).symm

private theorem add_map_zero (D : H → H) (hD : ∀ x y, D (Mod.add x y) = Mod.add (D x) (D y)) :
    D Mod.zero = Mod.zero := by
  have h := hD Mod.zero Mod.zero
  rw [Mod.zero_add] at h
  have h1 : Mod.add (D Mod.zero) Mod.zero = Mod.add (D Mod.zero) (D Mod.zero) := by
    rw [m_add_zero]; exact h
  exact (m_add_left_cancel R Mod h1).symm

end RingModHelpers

section MsumHelpers

variable {K H : Type} {R : CommRingData K} (Mod : ModData R H)

private theorem msum_congr {n : Nat} {f g : Fin n → H} (h : ∀ i, f i = g i) :
    msum Mod f = msum Mod g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [msum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem msum_zero {n : Nat} (f : Fin n → H) (hf : ∀ i, f i = Mod.zero) :
    msum Mod f = Mod.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [msum]
    rw [ih (fun i => f i.castSucc) (fun i => hf i.castSucc), hf (Fin.last m), Mod.zero_add]

private theorem msum_single {n : Nat} (i : Fin n) (f : Fin n → H)
    (hf : ∀ j : Fin n, j ≠ i → f j = Mod.zero) :
    msum Mod f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    revert hf
    refine Fin.lastCases ?_ ?_ i
    · intro hf
      dsimp [msum]
      have h0 : msum Mod (fun j : Fin m => f j.castSucc) = Mod.zero := by
        apply msum_zero
        intro j
        apply hf
        intro h
        have hv := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at hv
        omega
      rw [h0, Mod.zero_add]
    · intro i₀ hf
      dsimp [msum]
      have hlast : f (Fin.last m) = Mod.zero := by
        apply hf
        intro h
        have hv := congrArg Fin.val h
        dsimp [Fin.castSucc, Fin.last] at hv
        omega
      rw [hlast, m_add_zero]
      apply ih i₀ (fun j => f j.castSucc)
      intro j hj
      apply hf
      intro h
      exact hj (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) h))

private theorem msum_map (D : H → H) (hD : ∀ x y, D (Mod.add x y) = Mod.add (D x) (D y))
    {n : Nat} (f : Fin n → H) :
    D (msum Mod f) = msum Mod (fun i => D (f i)) := by
  induction n with
  | zero =>
    dsimp [msum]
    exact add_map_zero R Mod D hD
  | succ m ih =>
    dsimp [msum]
    rw [hD, ih (fun i => f i.castSucc)]

end MsumHelpers

section Part1

theorem part1 (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
    (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH) :
    (∀ a, AnnIdeal π a Alg.mod.zero ∧
      (∀ f g, AnnIdeal π a f → AnnIdeal π a g → AnnIdeal π a (Alg.mod.add f g)) ∧
      (∀ c f, AnnIdeal π a f → AnnIdeal π a (Alg.mod.smul c f)) ∧
      (∀ f g, AnnIdeal π a g → AnnIdeal π a (Alg.mul f g))) ∧
    ((∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) →
      ∀ a b γ, ArvesonSpec F π (ModH.add a b) γ →
        ArvesonSpec F π a γ ∨ ArvesonSpec F π b γ) ∧
    (∀ h a γ, ArvesonSpec F π (π.act h a) γ → ArvesonSpec F π a γ) ∧
    (∀ (U Uinv : H → H),
      (∀ a, Uinv (U a) = a) →
      (∀ f a, π.act f (U a) = U (π.act f a)) →
      Uinv ModH.zero = ModH.zero →
      U ModH.zero = ModH.zero →
      ∀ a γ, ArvesonSpec F π (U a) γ ↔ ArvesonSpec F π a γ) ∧
    (∀ (E₁ E₂ : Γ → Prop),
      ((∀ γ, E₁ γ → E₂ γ) → ∀ a, ArvesonSubspace F π E₁ a → ArvesonSubspace F π E₂ a) ∧
      (∀ a, ArvesonSubspace F π (fun γ => E₁ γ ∧ E₂ γ) a ↔
        ArvesonSubspace F π E₁ a ∧ ArvesonSubspace F π E₂ a)) := by
  have hact_zero_vec : ∀ f, π.act f ModH.zero = ModH.zero := fun f =>
    add_map_zero R ModH (π.act f) (π.act_add_vec f)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨π.act_zero a, ?_, ?_, ?_⟩
    · intro f g hf hg
      dsimp [AnnIdeal] at hf hg ⊢
      rw [π.act_add_alg, hf, hg, ModH.zero_add]
    · intro c f hf
      dsimp [AnnIdeal] at hf ⊢
      rw [π.act_smul_alg, hf, m_smul_zero]
    · intro f g hg
      dsimp [AnnIdeal] at hg ⊢
      rw [π.act_mul, hg, hact_zero_vec]
  · intro hdom a b γ hγ
    cases Classical.em (ArvesonSpec F π a γ) with
    | inl ha => exact Or.inl ha
    | inr hna =>
      right
      intro g hg
      have hex : ∃ f : A, AnnIdeal π a f ∧ F.ft f γ ≠ R.zero := by
        apply Classical.byContradiction
        intro hno
        apply hna
        intro f hf
        apply Classical.byContradiction
        intro hnz
        exact hno ⟨f, hf, hnz⟩
      rcases hex with ⟨f, hf, hfnz⟩
      have hfg : AnnIdeal π (ModH.add a b) (Alg.mul f g) := by
        dsimp [AnnIdeal] at hf hg ⊢
        rw [π.act_add_vec, Alg.mul_comm f g, π.act_mul, hf, hact_zero_vec, ModH.zero_add,
            Alg.mul_comm g f, π.act_mul, hg, hact_zero_vec]
      have hft := hγ (Alg.mul f g) hfg
      rw [F.ft_mul] at hft
      cases hdom _ _ hft with
      | inl h0 => exact absurd h0 hfnz
      | inr h0 => exact h0
  · intro h a γ hγ f hf
    apply hγ f
    dsimp [AnnIdeal] at hf ⊢
    rw [← π.act_mul, Alg.mul_comm f h, π.act_mul, hf, hact_zero_vec]
  · intro U Uinv hinv hcomm hUinv0 hU0 a γ
    have hann : ∀ f, AnnIdeal π (U a) f ↔ AnnIdeal π a f := by
      intro f
      dsimp [AnnIdeal]
      rw [hcomm]
      constructor
      · intro h
        have h1 := congrArg Uinv h
        rw [hinv, hUinv0] at h1
        exact h1
      · intro h
        rw [h, hU0]
    constructor
    · intro hsp f hf
      exact hsp f ((hann f).mpr hf)
    · intro hsp f hf
      exact hsp f ((hann f).mp hf)
  · intro E₁ E₂
    constructor
    · intro hsub a ha γ hγ
      exact hsub γ (ha γ hγ)
    · intro a
      constructor
      · intro h
        exact ⟨fun γ hγ => (h γ hγ).1, fun γ hγ => (h γ hγ).2⟩
      · intro ⟨h1, h2⟩ γ hγ
        exact ⟨h1 γ hγ, h2 γ hγ⟩

end Part1

section Part2

theorem part2 (K A H : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
    (m : Nat) (F : FourierData (Γ := Fin m) Alg) (P : FinitePVM ModH m)
    (π : AlgRep Alg ModH)
    (h10 : R.one ≠ R.zero)
    (htors : ∀ (c : K) (x : H), ModH.smul c x = ModH.zero → c = R.zero ∨ x = ModH.zero)
    (hint : ∀ f a, π.act f a = integratedAction F P f a)
    (hbump : ∀ γ : Fin m, ∃ e : A, F.ft e γ = R.one ∧ ∀ γ' : Fin m, γ' ≠ γ → F.ft e γ' = R.zero) :
    (∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero) ∧
    (∀ (E : Fin m → Bool) (a : H),
      ArvesonSubspace F π (fun γ => E γ = true) a ↔ pvmSubset P E a = a) := by
  have hproj_zero : ∀ γ, P.proj γ ModH.zero = ModH.zero := fun γ =>
    add_map_zero R ModH (P.proj γ) (P.proj_add γ)
  have hproj_act : ∀ γ f a, P.proj γ (π.act f a) = ModH.smul (F.ft f γ) (P.proj γ a) := by
    intro γ f a
    rw [hint, integratedAction, msum_map ModH (P.proj γ) (P.proj_add γ)]
    have hsingle := msum_single ModH γ
      (fun i => P.proj γ (ModH.smul (F.ft f i) (P.proj i a)))
      (fun j hj => by
        rw [P.proj_smul, P.proj_orth γ j a hj.symm, m_smul_zero])
    rw [hsingle, P.proj_smul, P.proj_idem]
  have hspec : ∀ a γ, ArvesonSpec F π a γ ↔ P.proj γ a ≠ ModH.zero := by
    intro a γ
    constructor
    · intro hsp h0
      rcases hbump γ with ⟨e, he1, he0⟩
      have hann : AnnIdeal π a e := by
        dsimp [AnnIdeal]
        rw [hint, integratedAction]
        apply msum_zero
        intro γ'
        refine Decidable.byCases (p := γ' = γ) (fun heq => ?_) (fun hne => ?_)
        · subst heq
          rw [h0, m_smul_zero]
        · rw [he0 γ' hne, m_zero_smul]
      have hft := hsp e hann
      rw [he1] at hft
      exact h10 hft
    · intro hnz f hf
      dsimp [AnnIdeal] at hf
      have h1 := congrArg (P.proj γ) hf
      rw [hproj_act, hproj_zero] at h1
      cases htors _ _ h1 with
      | inl h0 => exact h0
      | inr h0 => exact absurd h0 hnz
  refine ⟨hspec, ?_⟩
  intro E a
  constructor
  · intro hsub
    dsimp [pvmSubset]
    have hcongr : msum ModH (fun i => if E i then P.proj i a else ModH.zero) =
        msum ModH (fun i => P.proj i a) := by
      apply msum_congr
      intro i
      cases hEi : E i
      · dsimp
        apply Classical.byContradiction
        intro hnz
        have hsp : ArvesonSpec F π a i := (hspec a i).mpr (fun h => hnz h.symm)
        have ht : E i = true := hsub i hsp
        rw [hEi] at ht
        exact Bool.noConfusion ht
      · rfl
    rw [hcongr, P.sum_proj]
  · intro hfix γ hsp
    have hnz : P.proj γ a ≠ ModH.zero := (hspec a γ).mp hsp
    have h1 := congrArg (P.proj γ) hfix
    dsimp [pvmSubset] at h1
    rw [msum_map ModH (P.proj γ) (P.proj_add γ)] at h1
    have hsingle := msum_single ModH γ
      (fun i => P.proj γ (if E i then P.proj i a else ModH.zero))
      (fun j hj => by
        cases E j
        · dsimp; exact hproj_zero γ
        · dsimp; exact P.proj_orth γ j a hj.symm)
    rw [hsingle] at h1
    cases hEγ : E γ
    · rw [hEγ] at h1
      dsimp at h1
      rw [hproj_zero] at h1
      exact absurd h1.symm hnz
    · rfl

end Part2

section Part3

theorem part3 (K A H Γ : Type) (R : CommRingData K) (Alg : CommAlgData R A) (ModH : ModData R H)
    (F : FourierData (Γ := Γ) Alg) (π : AlgRep Alg ModH)
    (P : (Γ → Prop) → H → H) (E : Γ → Prop)
    (hloc : ∀ f a, (∀ γ, E γ → F.ft f γ = R.zero) → π.act f (P E a) = ModH.zero)
    (hreg : ∀ γ, ¬ E γ → ∃ f : A, (∀ γ', E γ' → F.ft f γ' = R.zero) ∧ F.ft f γ ≠ R.zero)
    (a : H) (hfix : P E a = a) :
    ArvesonSubspace F π E a := by
  intro γ hsp
  apply Classical.byContradiction
  intro hnotE
  rcases hreg γ hnotE with ⟨f, hfE, hfγ⟩
  have hann : AnnIdeal π a f := by
    dsimp [AnnIdeal]
    rw [← hfix]
    exact hloc f a hfE
  exact hfγ (hsp f hann)

end Part3

section Part4

theorem part4 (K : Type) (R : CommRingData K) (half : K)
    (hhalf : R.mul half (R.add R.one R.one) = R.one)
    (h10 : R.one ≠ R.zero)
    (hdom : ∀ x y : K, R.mul x y = R.zero → x = R.zero ∨ y = R.zero) :
    ∃ (F : FourierData (Γ := Fin 2) (z2Alg R))
      (P : FinitePVM (vec2Mod R) 2)
      (π : AlgRep (z2Alg R) (vec2Mod R)),
      (∀ f γ, F.ft f γ = z2FourierVal R f γ) ∧
      (∀ γ v, P.proj γ v = z2Proj R half γ v) ∧
      (∀ f v, π.act f v = z2SwapAct R f v) ∧
      (∀ f v, π.act f v = integratedAction F P f v) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.one) γ ↔ γ = ⟨0, by omega⟩) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.neg R.one) γ ↔ γ = ⟨1, by omega⟩) ∧
      (∀ γ, ArvesonSpec F π (R.one, R.zero) γ) := by
  let F : FourierData (Γ := Fin 2) (z2Alg R) := {
    ft := z2FourierVal R
    ft_zero := fun γ => by
      match γ with
      | ⟨0, _⟩ => dsimp [z2FourierVal, z2Alg]; exact R.zero_add R.zero
      | ⟨1, _⟩ => dsimp [z2FourierVal, z2Alg]; rw [r_neg_zero, R.zero_add]
    ft_add := fun f g γ => by
      match γ with
      | ⟨0, _⟩ => dsimp [z2FourierVal, z2Alg]; exact r_swap4 R _ _ _ _
      | ⟨1, _⟩ =>
        dsimp [z2FourierVal, z2Alg]
        rw [r_neg_add_distrib]
        exact r_swap4 R _ _ _ _
    ft_smul := fun c f γ => by
      match γ with
      | ⟨0, _⟩ => dsimp [z2FourierVal, z2Alg]; exact (R.left_distrib c _ _).symm
      | ⟨1, _⟩ =>
        dsimp [z2FourierVal, z2Alg]
        rw [← r_mul_neg, ← R.left_distrib]
    ft_mul := fun f g γ => by
      match γ with
      | ⟨0, _⟩ =>
        dsimp [z2FourierVal, z2Alg]
        rw [r_right_distrib, R.left_distrib, R.left_distrib]
        rw [r_swap4, R.add_comm (R.mul (f 1) (g 1)) (R.mul (f 1) (g 0)), r_swap4]
      | ⟨1, _⟩ =>
        dsimp [z2FourierVal, z2Alg]
        rw [r_neg_add_distrib, r_right_distrib, R.left_distrib, R.left_distrib,
            r_mul_neg, r_neg_mul, r_neg_mul, r_mul_neg, r_neg_neg]
        rw [r_swap4, R.add_comm (R.mul (f 1) (g 1)) (R.neg (R.mul (f 1) (g 0))), r_swap4]
  }
  let P : FinitePVM (vec2Mod R) 2 := {
    proj := z2Proj R half
    proj_add := fun γ u v => by
      match γ with
      | ⟨0, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        apply Prod.ext
        · dsimp; rw [r_swap4, R.left_distrib]
        · dsimp; rw [r_swap4, R.left_distrib]
      | ⟨1, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        apply Prod.ext
        · dsimp; rw [r_neg_add_distrib, r_swap4, R.left_distrib]
        · dsimp; rw [r_neg_add_distrib, r_swap4, R.left_distrib]
    proj_smul := fun γ c u => by
      match γ with
      | ⟨0, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        apply Prod.ext
        · dsimp; rw [← R.left_distrib, ← R.mul_assoc, R.mul_comm half c, R.mul_assoc]
        · dsimp; rw [← R.left_distrib, ← R.mul_assoc, R.mul_comm half c, R.mul_assoc]
      | ⟨1, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        apply Prod.ext
        · dsimp; rw [← r_mul_neg, ← R.left_distrib, ← R.mul_assoc, R.mul_comm half c, R.mul_assoc]
        · dsimp; rw [← r_mul_neg, ← R.left_distrib, ← R.mul_assoc, R.mul_comm half c, R.mul_assoc]
    proj_idem := fun γ u => by
      match γ with
      | ⟨0, _⟩ =>
        dsimp [z2Proj]
        apply Prod.ext
        · dsimp; exact r_double_half R half hhalf _
        · dsimp; exact r_double_half R half hhalf _
      | ⟨1, _⟩ =>
        dsimp [z2Proj]
        apply Prod.ext
        · dsimp
          rw [← r_mul_neg, ← R.left_distrib, r_neg_add_distrib, r_neg_neg,
              R.add_comm (R.neg u.2) u.1]
          exact congrArg (R.mul half) (r_double_half R half hhalf _)
        · dsimp
          rw [← r_mul_neg, ← R.left_distrib, r_neg_add_distrib, r_neg_neg,
              R.add_comm (R.neg u.1) u.2]
          exact congrArg (R.mul half) (r_double_half R half hhalf _)
    proj_orth := fun i j u hij => by
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij
      | ⟨0, _⟩, ⟨1, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        have hz : R.mul half (R.add (R.mul half (R.add u.1 (R.neg u.2)))
            (R.mul half (R.add u.2 (R.neg u.1)))) = R.zero := by
          rw [← R.left_distrib, r_swap4, R.add_comm (R.neg u.2) (R.neg u.1),
              ← r_neg_add_distrib, R.add_neg, r_mul_zero, r_mul_zero]
        exact Prod.ext hz hz
      | ⟨1, _⟩, ⟨0, _⟩ =>
        dsimp [z2Proj, vec2Mod]
        have hz : R.mul half (R.add (R.mul half (R.add u.1 u.2))
            (R.neg (R.mul half (R.add u.1 u.2)))) = R.zero := by
          rw [R.add_neg, r_mul_zero]
        exact Prod.ext hz hz
    sum_proj := fun u => by
      dsimp [msum, z2Proj, vec2Mod]
      apply Prod.ext
      · dsimp
        rw [R.zero_add, ← R.left_distrib, R.add_assoc,
            ← R.add_assoc u.2 u.1 (R.neg u.2), R.add_comm u.2 u.1,
            R.add_assoc, R.add_neg, r_add_zero]
        exact r_double_half R half hhalf u.1
      · dsimp
        rw [R.zero_add, ← R.left_distrib, R.add_comm u.1 u.2, R.add_assoc,
            ← R.add_assoc u.1 u.2 (R.neg u.1), R.add_comm u.1 u.2,
            R.add_assoc, R.add_neg, r_add_zero]
        exact r_double_half R half hhalf u.2
  }
  let π : AlgRep (z2Alg R) (vec2Mod R) := {
    act := z2SwapAct R
    act_zero := fun u => by
      dsimp [z2SwapAct, z2Alg, vec2Mod]
      apply Prod.ext <;> (dsimp; rw [r_zero_mul, r_zero_mul, R.zero_add])
    act_add_alg := fun f g u => by
      dsimp [z2SwapAct, z2Alg, vec2Mod]
      apply Prod.ext
      · dsimp; rw [r_right_distrib, r_right_distrib]; exact r_swap4 R _ _ _ _
      · dsimp; rw [r_right_distrib, r_right_distrib]; exact r_swap4 R _ _ _ _
    act_smul_alg := fun c f u => by
      dsimp [z2SwapAct, z2Alg, vec2Mod]
      apply Prod.ext
      · dsimp; rw [R.left_distrib, R.mul_assoc, R.mul_assoc]
      · dsimp; rw [R.left_distrib, R.mul_assoc, R.mul_assoc]
    act_mul := fun f g u => by
      dsimp [z2SwapAct, z2Alg]
      apply Prod.ext
      · dsimp
        rw [r_right_distrib, r_right_distrib, R.left_distrib, R.left_distrib,
            R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
        rw [r_swap4 R (R.mul (f 0) (R.mul (g 0) u.1)) (R.mul (f 1) (R.mul (g 1) u.1))
                      (R.mul (f 0) (R.mul (g 1) u.2)) (R.mul (f 1) (R.mul (g 0) u.2))]
        rw [R.add_comm (R.mul (f 1) (R.mul (g 1) u.1)) (R.mul (f 1) (R.mul (g 0) u.2))]
      · dsimp
        rw [r_right_distrib, r_right_distrib, R.left_distrib, R.left_distrib,
            R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc]
        rw [r_swap4 R (R.mul (f 0) (R.mul (g 0) u.2)) (R.mul (f 1) (R.mul (g 1) u.2))
                      (R.mul (f 0) (R.mul (g 1) u.1)) (R.mul (f 1) (R.mul (g 0) u.1))]
        rw [R.add_comm (R.mul (f 1) (R.mul (g 1) u.2)) (R.mul (f 1) (R.mul (g 0) u.1))]
    act_add_vec := fun f u v => by
      dsimp [z2SwapAct, vec2Mod]
      apply Prod.ext
      · dsimp; rw [R.left_distrib, R.left_distrib]; exact r_swap4 R _ _ _ _
      · dsimp; rw [R.left_distrib, R.left_distrib]; exact r_swap4 R _ _ _ _
    act_smul_vec := fun f c u => by
      dsimp [z2SwapAct, vec2Mod]
      have hmul : ∀ a b, R.mul a (R.mul c b) = R.mul c (R.mul a b) := fun a b => by
        rw [← R.mul_assoc, R.mul_comm a c, R.mul_assoc]
      apply Prod.ext
      · dsimp; rw [R.left_distrib, hmul, hmul]
      · dsimp; rw [R.left_distrib, hmul, hmul]
  }
  have hint : ∀ f v, π.act f v = integratedAction F P f v := by
    intro f v
    dsimp [π, z2SwapAct, integratedAction, msum, vec2Mod, F, z2FourierVal, P, z2Proj]
    have hcalc : ∀ a b x y : K,
        R.add (R.mul a x) (R.mul b y) =
          R.add (R.mul (R.add a b) (R.mul half (R.add x y)))
                (R.mul (R.add a (R.neg b)) (R.mul half (R.add x (R.neg y)))) := by
      intro a b x y
      have h1 : ∀ p q, R.mul p (R.mul half q) = R.mul half (R.mul p q) := fun p q => by
        rw [← R.mul_assoc, R.mul_comm p half, R.mul_assoc]
      rw [h1, h1, ← R.left_distrib]
      have hexp : R.add (R.mul (R.add a b) (R.add x y))
          (R.mul (R.add a (R.neg b)) (R.add x (R.neg y))) =
          R.add (R.add (R.mul a x) (R.mul b y)) (R.add (R.mul a x) (R.mul b y)) := by
        rw [r_right_distrib, r_right_distrib, R.left_distrib, R.left_distrib,
            R.left_distrib, R.left_distrib, r_mul_neg, r_neg_mul, r_neg_mul, r_mul_neg, r_neg_neg]
        rw [r_swap4 R (R.add (R.mul a x) (R.mul a y)) (R.add (R.mul b x) (R.mul b y))
                      (R.add (R.mul a x) (R.neg (R.mul a y))) (R.add (R.neg (R.mul b x)) (R.mul b y))]
        have hA : R.add (R.add (R.mul a x) (R.mul a y)) (R.add (R.mul a x) (R.neg (R.mul a y))) =
            R.add (R.mul a x) (R.mul a x) := by
          rw [r_swap4, R.add_neg, r_add_zero]
        have hB : R.add (R.add (R.mul b x) (R.mul b y)) (R.add (R.neg (R.mul b x)) (R.mul b y)) =
            R.add (R.mul b y) (R.mul b y) := by
          rw [r_swap4, R.add_neg, R.zero_add]
        rw [hA, hB, r_swap4]
      rw [hexp]
      exact (r_double_half R half hhalf _).symm
    apply Prod.ext
    · dsimp
      rw [R.zero_add]
      exact hcalc (f 0) (f 1) v.1 v.2
    · dsimp
      rw [R.zero_add, R.add_comm v.1 v.2]
      exact hcalc (f 0) (f 1) v.2 v.1
  have htors : ∀ (c : K) (x : K × K), (vec2Mod R).smul c x = (vec2Mod R).zero →
      c = R.zero ∨ x = (vec2Mod R).zero := by
    intro c x h
    dsimp [vec2Mod] at h
    have h1 : R.mul c x.1 = R.zero := congrArg Prod.fst h
    have h2 : R.mul c x.2 = R.zero := congrArg Prod.snd h
    cases hdom c x.1 h1 with
    | inl hc => exact Or.inl hc
    | inr hx1 =>
      cases hdom c x.2 h2 with
      | inl hc => exact Or.inl hc
      | inr hx2 => exact Or.inr (Prod.ext hx1 hx2)
  have hbump : ∀ γ : Fin 2, ∃ e : Fin 2 → K,
      F.ft e γ = R.one ∧ ∀ γ' : Fin 2, γ' ≠ γ → F.ft e γ' = R.zero := by
    intro γ
    match γ with
    | ⟨0, _⟩ =>
      refine ⟨fun _ => half, ?_, ?_⟩
      · dsimp [F, z2FourierVal]; exact r_double_half R half hhalf R.one |>.trans rfl |>.symm |>.symm |> fun _ => by
          have h2 : R.add half half = R.mul half (R.add R.one R.one) := by
            rw [R.left_distrib, r_mul_one]
          rw [h2, hhalf]
      · intro γ' hne
        match γ' with
        | ⟨0, _⟩ => exact absurd rfl hne
        | ⟨1, _⟩ => dsimp [F, z2FourierVal]; exact R.add_neg half
    | ⟨1, _⟩ =>
      refine ⟨fun x => if x.val = 0 then half else R.neg half, ?_, ?_⟩
      · dsimp [F, z2FourierVal]
        rw [r_neg_neg]
        have h2 : R.add half half = R.mul half (R.add R.one R.one) := by
          rw [R.left_distrib, r_mul_one]
        rw [h2, hhalf]
      · intro γ' hne
        match γ' with
        | ⟨0, _⟩ => dsimp [F, z2FourierVal]; exact R.add_neg half
        | ⟨1, _⟩ => exact absurd rfl hne
  have hspec := (part2 K (Fin 2 → K) (K × K) R (z2Alg R) (vec2Mod R) 2 F P π h10 htors hint hbump).1
  have hhalf_nz : half ≠ R.zero := by
    intro h0
    rw [h0, r_zero_mul] at hhalf
    exact h10 hhalf.symm
  refine ⟨F, P, π, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hint, ?_, ?_, ?_⟩
  · intro γ
    rw [hspec]
    match γ with
    | ⟨0, _⟩ =>
      constructor
      · intro _; rfl
      · intro _ h0
        have hfst := congrArg Prod.fst h0
        dsimp [P, z2Proj, vec2Mod] at hfst
        rw [r_double_half R half hhalf R.one] at hfst
        exact h10 hfst
    | ⟨1, _⟩ =>
      constructor
      · intro hnz
        exfalso; apply hnz
        dsimp [P, z2Proj, vec2Mod]
        apply Prod.ext <;> (dsimp; rw [R.add_neg, r_mul_zero])
      · intro h
        have hv := congrArg Fin.val h
        dsimp at hv; omega
  · intro γ
    rw [hspec]
    match γ with
    | ⟨0, _⟩ =>
      constructor
      · intro hnz
        exfalso; apply hnz
        dsimp [P, z2Proj, vec2Mod]
        apply Prod.ext <;> (dsimp; rw [R.add_neg, r_mul_zero])
      · intro h
        have hv := congrArg Fin.val h
        dsimp at hv; omega
    | ⟨1, _⟩ =>
      constructor
      · intro _; rfl
      · intro _ h0
        have hfst := congrArg Prod.fst h0
        dsimp [P, z2Proj, vec2Mod] at hfst
        rw [r_neg_neg, r_double_half R half hhalf R.one] at hfst
        exact h10 hfst
  · intro γ
    rw [hspec]
    match γ with
    | ⟨0, _⟩ =>
      intro h0
      have hfst := congrArg Prod.fst h0
      dsimp [P, z2Proj, vec2Mod] at hfst
      rw [r_add_zero, r_mul_one] at hfst
      exact hhalf_nz hfst
    | ⟨1, _⟩ =>
      intro h0
      have hfst := congrArg Prod.fst h0
      dsimp [P, z2Proj, vec2Mod] at hfst
      rw [r_neg_zero, r_add_zero, r_mul_one] at hfst
      exact hhalf_nz hfst

end Part4

end OMA.P_mo_202654

theorem OMA.solution : type_of% @OMA.S_mo_202654.main :=
  ⟨OMA.P_mo_202654.part1,
   OMA.P_mo_202654.part2,
   OMA.P_mo_202654.part3,
   OMA.P_mo_202654.part4⟩
