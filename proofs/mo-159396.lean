import OMAStatements.S_mo_159396

/-
The crux is the sign identity for the permutation induced on a deleted face.
  ∀ (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (i j : Fin (m + 1))
    (τ : Equiv.Perm (Fin m)), σ j = i →
    (∀ k : Fin m, σ (j.succAbove k) = i.succAbove (τ k)) →
    (↑(Equiv.Perm.sign σ) : ℤ) * (-1) ^ j.val =
      (-1) ^ i.val * (↑(Equiv.Perm.sign τ) : ℤ).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped BigOperators

namespace OMA.S_mo_159396

universe u w

private theorem face_sign {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (i j : Fin (m + 1)) (τ : Equiv.Perm (Fin m))
    (hij : σ j = i) (h : ∀ k, σ (j.succAbove k) = i.succAbove (τ k)) :
    (↑(Equiv.Perm.sign σ) : ℤ) * (-1) ^ j.val =
      (-1) ^ i.val * (↑(Equiv.Perm.sign τ) : ℤ) := by
  -- Move each deleted vertex to zero, keeping the order on its complement.
  have e : σ * j.cycleRange.symm =
      i.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, τ) := by
    apply Equiv.ext
    intro k
    refine Fin.cases ?_ (fun a => ?_) k
    · simpa only [Equiv.Perm.mul_apply, Fin.cycleRange_symm_zero,
        Equiv.Perm.decomposeFin_symm_apply_zero] using hij
    · simpa only [Equiv.Perm.mul_apply, Fin.cycleRange_symm_succ,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply] using h a
  have es := congrArg (fun v : Equiv.Perm (Fin (m + 1)) => (↑(Equiv.Perm.sign v) : ℤ)) e
  simpa only [Equiv.Perm.sign_mul, Equiv.Perm.sign_symm, Fin.sign_cycleRange,
    Equiv.Perm.decomposeFin.symm_sign, if_true, one_mul, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using es

private def facePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    Equiv.Perm (Fin m) :=
  (finSuccAboveEquiv j).trans <|
    (σ.subtypeEquiv (p := (· ≠ j)) (q := (· ≠ σ j))
      fun _ => not_congr σ.injective.eq_iff.symm).trans (finSuccAboveEquiv (σ j)).symm

private theorem facePerm_apply {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (j : Fin (m + 1)) (k : Fin m) :
    σ (j.succAbove k) = (σ j).succAbove (facePerm σ j k) := by
  let e := finSuccAboveEquiv (σ j)
  let v := (σ.subtypeEquiv (p := (· ≠ j)) (q := (· ≠ σ j))
    fun _ => not_congr σ.injective.eq_iff.symm) (finSuccAboveEquiv j k)
  exact (congrArg Subtype.val (e.apply_symm_apply v)).symm

variable {X : Scheme.{u}} {Λ : Type w} {n p : ℕ}
variable {P : TopCat.Presheaf AddCommGrpCat.{u} X} {U : Λ → X.Opens}
variable {L L' : Fin n ≃ Λ}

private theorem sorting_unique (t : Fin (p + 1) ↪ Λ) (σ ρ : Equiv.Perm (Fin (p + 1)))
    (hσ : StrictMono (L.symm ∘ t ∘ σ)) (hρ : StrictMono (L.symm ∘ t ∘ ρ)) :
    σ = ρ := by
  have h : StrictMono (σ.trans ρ.symm) := by
    intro i j hij
    apply hρ.lt_iff_lt.mp
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hσ hij
  apply Equiv.ext
  intro i
  exact ρ.symm_apply_eq.mp (congrFun h.eq_id i)

private theorem sorting_eq (t : Fin (p + 1) ↪ Λ) (σ : Equiv.Perm (Fin (p + 1)))
    (hσ : StrictMono (L.symm ∘ t ∘ σ)) : (sortingPermutation L t).val = σ :=
  sorting_unique t _ _ (sortingPermutation L t).property hσ

private theorem restrict_comp {V W T : X.Opens} (h₁ : V ≤ W) (h₂ : W ≤ T)
    (a : Sections P T) :
    restrictSections P h₁ (restrictSections P h₂ a) = restrictSections P (h₁.trans h₂) a := by
  unfold restrictSections
  rw [← AddCommGrpCat.comp_apply, ← P.map_comp]
  rfl

private theorem restrict_self {V : X.Opens} (h : V ≤ V) (a : Sections P V) :
    restrictSections P h a = a := by
  unfold restrictSections
  have e : (homOfLE h).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [e, P.map_id]
  rfl

private theorem restrict_zsmul {V W : X.Opens} (h : V ≤ W) (c : ℤ) (a : Sections P W) :
    restrictSections P h (c • a) = c • restrictSections P h a :=
  map_zsmul (P.map (homOfLE h).op).hom c a

private theorem restrict_sum {V W : X.Opens} (h : V ≤ W) {ι : Type*} (s : Finset ι)
    (a : ι → Sections P W) :
    restrictSections P h (∑ j ∈ s, a j) = ∑ j ∈ s, restrictSections P h (a j) :=
  map_sum (P.map (homOfLE h).op).hom _ _

private theorem restrict_add {V W : X.Opens} (h : V ≤ W) (a b : Sections P W) :
    restrictSections P h (a + b) = restrictSections P h a + restrictSections P h b :=
  map_add (P.map (homOfLE h).op).hom _ _

private theorem restrict_zero {V W : X.Opens} (h : V ≤ W) :
    restrictSections P h 0 = 0 :=
  map_zero (P.map (homOfLE h).op).hom

private theorem relabel_at (a : CechCochain P U L p) (t : OrderedTuple L' p)
    (s : OrderedTuple L p) (σ : Equiv.Perm (Fin (p + 1)))
    (he : ∀ k, s.val k = t.val (σ k)) (hle : intersection U t.val ≤ intersection U s.val) :
    relabel a t = (↑(Equiv.Perm.sign σ) : ℤ) • restrictSections P hle (a s) := by
  have hσ : StrictMono (L.symm ∘ t.val ∘ σ) := by
    intro i j hij
    simpa only [Function.comp_apply, ← he] using s.property hij
  have hs := sorting_eq (L := L) t.val σ hσ
  have hs' : sortingPermutation L t.val = ⟨σ, hσ⟩ := Subtype.ext hs
  let go (ρ : {ρ : Equiv.Perm (Fin (p + 1)) // StrictMono (L.symm ∘ t.val ∘ ρ)}) :
      Sections P (intersection U t.val) :=
    let v : OrderedTuple L p := ⟨ρ.val.toEmbedding.trans t.val, ρ.property⟩
    (↑(Equiv.Perm.sign ρ.val) : ℤ) •
      restrictSections P (le_iInf fun k ↦ iInf_le (fun l ↦ U (t.val l)) (ρ.val k)) (a v)
  change go (sortingPermutation L t.val) = _
  rw [hs']
  dsimp only [go]
  have hst : (⟨σ.toEmbedding.trans t.val, hσ⟩ : OrderedTuple L p) = s :=
    Subtype.ext (Function.Embedding.ext fun k => (he k).symm)
  subst s
  rfl


private theorem intersection_le_of_tuple {q : ℕ}
    {t : Fin (p + 1) ↪ Λ} {s : Fin (q + 1) ↪ Λ}
    {f : Fin (q + 1) → Fin (p + 1)} (h : ∀ k, s k = t (f k)) :
    intersection U t ≤ intersection U s :=
  le_iInf fun k => by
    rw [h k]
    exact iInf_le (fun l => U (t l)) (f k)

private theorem restrict_signed {V W T : X.Opens} (h₁ : V ≤ W) (h₂ : W ≤ T)
    (c d : ℤ) (a : Sections P T) :
    c • restrictSections P h₁ (d • restrictSections P h₂ a) =
      (c * d) • restrictSections P (h₁.trans h₂) a := by
  simp only [restrict_zsmul, restrict_comp, smul_smul]

private theorem face_le (t : OrderedTuple L (p + 1)) (j : Fin (p + 2)) :
    intersection U t.val ≤ intersection U (deleteVertex t j).val :=
  le_iInf fun k ↦ iInf_le (fun l ↦ U (t.val l)) (j.succAbove k)

private theorem relabel_cechD (a : CechCochain P U L p) :
    relabel (L' := L') (cechD a) = cechD (relabel (L' := L') a) := by
  funext t
  let σ := (sortingPermutation L t.val).val
  let s : OrderedTuple L (p + 1) := ⟨σ.toEmbedding.trans t.val,
    (sortingPermutation L t.val).property⟩
  have hst : ∀ k, s.val k = t.val (σ k) := fun _ => rfl
  let hle : intersection U t.val ≤ intersection U s.val := intersection_le_of_tuple hst
  let c : ℤ := ↑(Equiv.Perm.sign σ)
  let sourceTerm (j : Fin (p + 2)) : Sections P (intersection U s.val) :=
    (-1 : ℤ) ^ j.val • restrictSections P (face_le s j) (a (deleteVertex s j))
  let targetTerm (i : Fin (p + 2)) : Sections P (intersection U t.val) :=
    (-1 : ℤ) ^ i.val • restrictSections P (face_le t i)
      (relabel (L' := L') a (deleteVertex t i))
  rw [relabel_at (cechD a) t s σ hst hle]
  change c • restrictSections P hle (∑ j, sourceTerm j) = ∑ i, targetTerm i
  calc
    _ = c • ∑ j, restrictSections P hle (sourceTerm j) :=
      congrArg (c • ·) (restrict_sum hle Finset.univ sourceTerm)
    _ = ∑ j, c • restrictSections P hle (sourceTerm j) := Finset.smul_sum
    _ = ∑ j, targetTerm (σ j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      let τ := facePerm σ j
      have hface : ∀ k, (deleteVertex s j).val k =
          (deleteVertex t (σ j)).val (τ k) :=
        fun k => congrArg t.val (facePerm_apply σ j k)
      let h₁ : intersection U s.val ≤ intersection U (deleteVertex s j).val :=
        face_le s j
      let h₂ : intersection U t.val ≤ intersection U (deleteVertex t (σ j)).val :=
        face_le t (σ j)
      let h₃ : intersection U (deleteVertex t (σ j)).val ≤
          intersection U (deleteVertex s j).val := intersection_le_of_tuple hface
      let x := a (deleteVertex s j)
      let y := relabel (L' := L') a (deleteVertex t (σ j))
      let b : ℤ := ↑(Equiv.Perm.sign τ)
      have hy : y = b • restrictSections P h₃ x := relabel_at a _ _ τ hface h₃
      have hc : c * (-1) ^ j.val = (-1) ^ (σ j).val * b :=
        face_sign σ (σ j) j τ rfl (facePerm_apply σ j)
      calc
        _ = (c * (-1) ^ j.val) • restrictSections P (hle.trans h₁) x :=
          restrict_signed hle h₁ c _ x
        _ = ((-1 : ℤ) ^ (σ j).val * b) • restrictSections P (h₂.trans h₃) x :=
          congrArg (· • restrictSections P (hle.trans h₁) x) hc
        _ = (-1 : ℤ) ^ (σ j).val • restrictSections P h₂ (b • restrictSections P h₃ x) :=
          (restrict_signed h₂ h₃ _ b x).symm
        _ = targetTerm (σ j) :=
          congrArg (fun v => (-1 : ℤ) ^ (σ j).val • restrictSections P h₂ v) hy.symm
    _ = _ := Equiv.sum_comp σ targetTerm

private theorem relabel_inverse (a : CechCochain P U L p) :
    relabel (L' := L) (relabel (L' := L') a) = a := by
  funext t
  let σ := (sortingPermutation L' t.val).val
  let s : OrderedTuple L' p := ⟨σ.toEmbedding.trans t.val,
    (sortingPermutation L' t.val).property⟩
  have hst : ∀ k, s.val k = t.val (σ k) := fun _ => rfl
  have hts : ∀ k, t.val k = s.val (σ.symm k) := by
    intro k
    rw [hst, σ.apply_symm_apply]
  rw [relabel_at (relabel a) t s σ hst (intersection_le_of_tuple hst)]
  rw [relabel_at a s t σ.symm hts (intersection_le_of_tuple hts)]
  rw [restrict_zsmul, restrict_comp, restrict_self, smul_smul, ← Units.val_mul,
    ← Equiv.Perm.sign_mul]
  simp

private noncomputable def relabelHom :
    CechCochain P U L p →+ CechCochain P U L' p where
  toFun := relabel
  map_zero' := by
    funext t
    let σ := sortingPermutation L t.val
    let s : OrderedTuple L p := ⟨σ.val.toEmbedding.trans t.val, σ.property⟩
    let c : ℤ := ↑(Equiv.Perm.sign σ.val)
    let hle : intersection U t.val ≤ intersection U s.val :=
      intersection_le_of_tuple (f := σ.val) (fun _ => rfl)
    change c • restrictSections P hle 0 = 0
    exact (congrArg (c • ·) (restrict_zero (P := P) hle)).trans (smul_zero c)
  map_add' a b := by
    funext t
    let σ := sortingPermutation L t.val
    let s : OrderedTuple L p := ⟨σ.val.toEmbedding.trans t.val, σ.property⟩
    let c : ℤ := ↑(Equiv.Perm.sign σ.val)
    let hle : intersection U t.val ≤ intersection U s.val :=
      intersection_le_of_tuple (f := σ.val) (fun _ => rfl)
    change c • restrictSections P hle (a s + b s) =
      c • restrictSections P hle (a s) + c • restrictSections P hle (b s)
    rw [restrict_add]
    exact smul_add _ _ _

private theorem relabel_zero : relabel (L' := L') (0 : CechCochain P U L p) = 0 :=
  map_zero (relabelHom (P := P) (U := U) (L := L) (L' := L') (p := p))

private theorem relabel_add (a b : CechCochain P U L p) :
    relabel (L' := L') (a + b) = relabel (L' := L') a + relabel (L' := L') b :=
  map_add (relabelHom (L' := L')) a b

private theorem relabel_sub (a b : CechCochain P U L p) :
    relabel (L' := L') (a - b) = relabel (L' := L') a - relabel (L' := L') b :=
  map_sub (relabelHom (L' := L')) a b

private theorem relabel_smul (c : ℤ) (a : CechCochain P U L p) :
    relabel (L' := L') (c • a) = c • relabel (L' := L') a :=
  map_zsmul (relabelHom (L' := L')) c a

private theorem relabel_natural {Q : TopCat.Presheaf AddCommGrpCat.{u} X}
    (α : P ⟶ Q) (a : CechCochain P U L p) :
    relabel (P := Q) (U := U) (L := L) (L' := L') (p := p)
        (fun t => (α.app (op (intersection U t.val))).hom (a t)) =
      fun t : OrderedTuple L' p =>
        (α.app (op (intersection U t.val))).hom (relabel (L' := L') a t) := by
  funext t
  let σ := (sortingPermutation L t.val).val
  let s : OrderedTuple L p := ⟨σ.toEmbedding.trans t.val,
    (sortingPermutation L t.val).property⟩
  have hst : ∀ k, s.val k = t.val (σ k) := fun _ => rfl
  have hle : intersection U t.val ≤ intersection U s.val := intersection_le_of_tuple hst
  rw [relabel_at _ t s σ hst hle, relabel_at a t s σ hst hle]
  change _ = (α.app (op (intersection U t.val))).hom
    ((↑(Equiv.Perm.sign σ) : ℤ) • restrictSections P hle (a s))
  rw [map_zsmul]
  congr 1
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (α.naturality (homOfLE hle).op).symm) (a s)

private theorem relabel_fromGlobal {F : X.Modules} (I : Resolution F) {d : ℕ}
    (z : Sections (resolutionPresheaf I d) ⊤) (p q : ℕ) (h : p + q = d) :
    relabel (L' := L') (fromGlobal (U := U) (L := L) I z p q h) =
      fromGlobal (U := U) (L := L') I z p q h := by
  cases p with
  | zero =>
    obtain rfl : q = d := by simpa using h
    funext t
    let σ : Equiv.Perm (Fin 1) := (sortingPermutation L t.val).val
    change (↑(Equiv.Perm.sign σ) : ℤ) •
      restrictSections (resolutionPresheaf I q) _
        (restrictSections (resolutionPresheaf I q) le_top z) =
      restrictSections (resolutionPresheaf I q) le_top z
    have e : σ = Equiv.refl (Fin 1) :=
      Equiv.ext fun _ => Subsingleton.elim _ _
    rw [restrict_comp, e, Equiv.Perm.sign_refl, Units.val_one, one_smul]
  | succ p =>
    exact relabel_zero

private theorem relabel_fromCech {F : X.Modules} (I : Resolution F) {d : ℕ}
    (a : CechCochain F.presheaf U L d) (p q : ℕ) (h : p + q = d) :
    relabel (L' := L') (fromCech I a p q h) =
      fromCech I (relabel (L' := L') a) p q h := by
  cases q with
  | zero =>
    have hp : p = d := by simpa using h
    subst d
    exact relabel_natural (I.ι.f 0).hom a
  | succ q =>
    exact relabel_zero

private theorem relabel_horizontal {F : X.Modules} {I : Resolution F} {d : ℕ}
    (b : PrecedingTotalCochain I U L d) (p q : ℕ) (h : p + q = d) :
    relabel (L' := L') (horizontalPart b p q h) =
      horizontalPart (fun i j hij => relabel (L' := L') (b i j hij)) p q h := by
  cases p with
  | zero => exact relabel_zero
  | succ p => exact relabel_cechD _

private theorem relabel_vertical {F : X.Modules} {I : Resolution F} {d : ℕ}
    (b : PrecedingTotalCochain I U L d) (p q : ℕ) (h : p + q = d) :
    relabel (L' := L') (verticalPart b p q h) =
      verticalPart (fun i j hij => relabel (L' := L') (b i j hij)) p q h := by
  cases q with
  | zero => exact relabel_zero
  | succ q =>
    change relabel (L' := L')
      ((-1 : ℤ) ^ p • fun t => verticalD I q _ (b p q (by omega) t)) =
      (-1 : ℤ) ^ p • fun t => verticalD I q _ (relabel (L' := L') (b p q (by omega)) t)
    rw [relabel_smul]
    exact congrArg ((-1 : ℤ) ^ p • ·) (relabel_natural (I.cocomplex.d q (q + 1)).hom _)

private theorem comparison_forward {F : X.Modules} (I : Resolution F) {d : ℕ}
    (a : CechCochain F.presheaf U L d) (z : Sections (resolutionPresheaf I d) ⊤)
    (h : IsComparisonImage I a z) : IsComparisonImage I (relabel (L' := L') a) z := by
  obtain ⟨b, hb⟩ := h
  refine ⟨fun p q hpq => relabel (L' := L') (b p q hpq), ?_⟩
  intro p q hpq
  have he := congrArg (relabel (L' := L')) (hb p q hpq)
  simpa only [relabel_sub, relabel_add, relabel_fromCech, relabel_fromGlobal,
    relabel_horizontal, relabel_vertical] using he

end OMA.S_mo_159396

open OMA.S_mo_159396

theorem OMA.solution : type_of% @OMA.S_mo_159396.main := by
  intro X F _ _ Λ n U _ _ L L' I d a _ z _
  constructor
  · exact comparison_forward I a z
  · intro h
    have h' := comparison_forward (L' := L) I (relabel (L' := L') a) z h
    rw [relabel_inverse] at h'
    exact h'
