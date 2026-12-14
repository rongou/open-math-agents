import OMAStatements.S_mo_334887
import Mathlib
open OMA.S_mo_334887
universe u
noncomputable section
private def rel {k A : Type u} [Field k] [Ring A] [Algebra k A] (x y : FreeAlgebra k (ℕ × A)) : Prop :=
  let t := fun i (a : A) => FreeAlgebra.ι k (i,a)
  (∃ i a b, x = t i (a+b) ∧ y = t i a + t i b) ∨
  (∃ i a b, x = t i (a*b) ∧ y = t i a * t i b) ∨
  (∃ (i : ℕ) (r : k) (a : A), x = t i (r • a) ∧ y = algebraMap k _ r * t i a) ∨
  (∃ i, x = t i 1 ∧ y = 1) ∨
  (∃ i j a b, i ≠ j ∧ x = t i a * t j b ∧ y = t j b * t i a)

private theorem build (k A : Type u) [Field k] [Ring A] [Algebra k A] :
    ∃ (T : Type u) (_ : Ring T) (_ : Algebra k T) (f : ℕ → A →ₐ[k] T), universal f := by
  let T := RingQuot (@rel k A _ _ _)
  let q : FreeAlgebra k (ℕ × A) →ₐ[k] T := RingQuot.mkAlgHom k _
  let t := fun (i : ℕ) (a : A) => FreeAlgebra.ι k (i,a)
  have eqr : ∀ {x y}, rel x y → q x = q y := fun h => RingQuot.mkAlgHom_rel k h
  let f (i : ℕ) : A →ₐ[k] T := AlgHom.ofLinearMap
      { toFun := fun a => q (t i a)
        map_add' := fun a b => (eqr (Or.inl ⟨i,a,b,rfl,rfl⟩)).trans (map_add q _ _)
        map_smul' := by
          intro r a
          have e : q (t i (r • a)) = q (algebraMap k _ r * t i a) := eqr (Or.inr (Or.inr (Or.inl ⟨i,r,a,rfl,rfl⟩)))
          simpa [Algebra.smul_def] using e }
      (show q (t i 1) = 1 from (eqr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl,rfl⟩))))).trans (map_one q))
      (fun a b => (eqr (Or.inr (Or.inl ⟨i,a,b,rfl,rfl⟩))).trans (map_mul q _ _))
  refine ⟨T, inferInstance, inferInstance, f, ?_, ?_⟩
  · intro i j hij x y
    change q (t i x) * q (t j y) = q (t j y) * q (t i x)
    rw [← map_mul, ← map_mul]
    exact eqr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,x,y,hij,rfl,rfl⟩))))
  · intro B _ _ g hg
    let qg : FreeAlgebra k (ℕ × A) →ₐ[k] B := FreeAlgebra.lift k (fun p => g p.1 p.2)
    have hrel : ∀ ⦃x y⦄, rel x y → qg x = qg y := by
      intro x y hxy
      rcases hxy with ⟨i,a,b,rfl,rfl⟩ | ⟨i,a,b,rfl,rfl⟩ | ⟨i,r,a,rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨i,j,a,b,hij,rfl,rfl⟩
      all_goals simp [qg, Algebra.smul_def]
      exact (hg _ _ hij _ _).eq
    let h : T →ₐ[k] B := RingQuot.liftAlgHom k ⟨qg, hrel⟩
    have hh : ∀ i, h.comp (f i) = g i := by
      intro i; apply AlgHom.ext; intro a
      change (RingQuot.liftAlgHom k ⟨qg,hrel⟩) (RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (i,a))) = g i a
      simp [qg]
    refine ⟨h, hh, fun h' hh' => ?_⟩
    have hw : h'.comp q = h.comp q := by
      apply FreeAlgebra.hom_ext; funext p; obtain ⟨i,a⟩ := p
      exact DFunLike.congr_fun ((hh' i).trans (hh i).symm) a
    apply AlgHom.ext; intro z
    obtain ⟨w,rfl⟩ := RingQuot.mkAlgHom_surjective k (@rel k A _ _ _) z
    exact DFunLike.congr_fun hw w

open DirectSum
section
variable {D k A T : Type u} [AddCommMonoid D] [DecidableEq D] [Field k] [Ring A] [Ring T]
    [Algebra k A] [Algebra k T] (V : D → Submodule k A) [GradedAlgebra V] (f : ℕ → A →ₐ[k] T)
private theorem hind (P : A → Prop) (h0 : P 0) (hs : ∀ d (x : V d), P x) (ha : ∀ x y, P x → P y → P (x+y)) (x : A) : P x := by
  induction x using DirectSum.Decomposition.inductionOn V <;> first | exact h0 | apply hs | apply ha <;> assumption | apply hs _ ⟨_,by assumption⟩
private theorem sameOf {i j : D} {W : D → Submodule k T} (x : W i) (y : W j) (e : i = j) (h : (x:T) = y) : DirectSum.of (fun d => ↥(W d)) i x = DirectSum.of _ j y := by
  subst j; rw [Subtype.ext h]
private theorem makeGrade (hf : universal f) : Nonempty (GradedAlgebra (piece V f)) := by
  let W := piece V f
  have oneW : (1 : T) ∈ W 0 := Submodule.subset_span ⟨[],rfl,rfl⟩
  have mulW {i j : D} {x y : T} (hx : x ∈ W i) (hy : y ∈ W j) : x*y ∈ W (i+j) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w,hw,rfl⟩ := hx
        obtain ⟨v,hv,rfl⟩ := hy
        exact Submodule.subset_span ⟨w++v, by simpa using congrArg₂ (·+·) hw hv, by simp⟩
      | zero => simp
      | add a b _ _ ha hb => simpa [mul_add] using (W _).add_mem ha hb
      | smul c a _ ha => simpa [mul_smul_comm] using (W _).smul_mem c ha
    | zero => simp
    | add a b _ _ ha hb => simpa [add_mul] using (W _).add_mem ha hb
    | smul c a _ ha => simpa [smul_mul_assoc] using (W _).smul_mem c ha
  letI : SetLike.GradedOne W := ⟨oneW⟩
  letI : SetLike.GradedMul W := ⟨@mulW⟩
  letI : SetLike.GradedMonoid W := {}
  let emb (i : ℕ) (d : D) : V d →ₗ[k] W d := ((f i).toLinearMap.comp (V d).subtype).codRestrict _ fun a =>
    Submodule.subset_span ⟨[(i,⟨d,a⟩)], by simp, by simp⟩
  let F (i : ℕ) := DirectSum.toAlgebra k (fun d => ↥(V d)) (fun d => (DirectSum.lof k D (fun e => ↥(W e)) d).comp (emb i d))
    (by change DirectSum.of _ 0 _ = 1; rw [DirectSum.one_def]; congr 1; apply Subtype.ext; exact map_one (f i))
    (by intro d e x y; change DirectSum.of _ _ _ = DirectSum.of _ _ _ * DirectSum.of _ _ _; rw [DirectSum.of_mul_of]; congr 1; apply Subtype.ext; exact map_mul (f i) _ _)
  let g (i : ℕ) := (F i).comp (decomposeAlgEquiv V).toAlgHom
  have gof i d (x : V d) : g i x = DirectSum.of _ d (emb i d x) := by
    change F i (decompose V (x : A)) = _
    rw [decompose_of_mem V x.property]
    change DirectSum.toAddMonoid (fun d => ((DirectSum.lof k D (fun e => ↥(W e)) d).comp (emb i d)).toAddMonoidHom) (DirectSum.of (fun e => ↥(V e)) d x) = _
    rw [DirectSum.toAddMonoid_of]; rfl
  have cg : CommFamily g := by
    intro i j hij x y
    induction x using hind V with
    | h0 => simp
    | ha a b ha hb => simpa using ha.add_left hb
    | hs d a =>
      induction y using hind V with
      | h0 => simp
      | ha b c hb hc => simpa using hb.add_right hc
      | hs e b =>
        change g i _ * g j _ = g j _ * g i _
        rw [gof i d a, gof j e b, DirectSum.of_mul_of, DirectSum.of_mul_of]
        exact sameOf _ _ (add_comm _ _) (hf.1 _ _ hij _ _).eq
  obtain ⟨h,hh,_⟩ := hf.2 _ g cg
  let back := DirectSum.coeAlgHom W
  have compId : back.comp h = AlgHom.id k T := by
    obtain ⟨b,_,ub⟩ := hf.2 T f hf.1
    apply (ub _ ?_).trans (ub _ ?_).symm
    · intro i; apply AlgHom.ext; intro x
      induction x using hind V with
      | h0 => simp
      | ha a b ha hb => simpa using congrArg₂ (·+·) ha hb
      | hs d x =>
        change back (h (f i x)) = _
        rw [show h (f i x) = g i x from DFunLike.congr_fun (hh i) _, gof]
        exact DirectSum.coeAddMonoidHom_of W d _
    · intro; rfl
  have word (w : List (ℕ × Σ d, V d)) : ∃ (x : W (w.map (fun p => p.2.1)).sum), x.val = (w.map (fun p => f p.1 p.2.2.val)).prod ∧ h x.val = DirectSum.of (fun e => ↥(W e)) _ x := by
    induction w with
    | nil => exact ⟨⟨1,oneW⟩,rfl,map_one h⟩
    | cons a w ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨⟨f a.1 a.2.2 * x, mulW (emb a.1 _ a.2.2).property x.property⟩, by simp [hx], ?_⟩
      change h (f a.1 _ * _) = _
      rw [map_mul, he, show h (f a.1 a.2.2) = g a.1 a.2.2 from DFunLike.congr_fun (hh _) _, gof, DirectSum.of_mul_of]
      rfl
  have homog (d : D) (x : T) (hx : x ∈ W d) : h x = DirectSum.of _ d ⟨x,hx⟩ := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,rfl,rfl⟩ := hx
      obtain ⟨v,hv,he⟩ := word w
      grind
    | zero => rw [map_zero]; exact (map_zero (DirectSum.of (fun e => ↥(W e)) d)).symm
    | add x y hx hy he hf' => rw [map_add, he, hf']; exact (map_add (DirectSum.of _ d) _ _).symm
    | smul r x hx he => rw [map_smul, he]; exact (map_smul (DirectSum.lof k D (fun e => ↥(W e)) d) r _).symm
  letI : Decomposition W := ⟨h, (fun x => DFunLike.congr_fun compId x), by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x => rw [DirectSum.coeAddMonoidHom_of]; exact homog _ _ _
    | add x y hx hy => simpa using congrArg₂ (·+·) hx hy⟩
  exact ⟨{}⟩
end

theorem OMA.solution : type_of% @OMA.S_mo_334887.main := by
  intro k L D _ _ _ _ _ V _
  obtain ⟨T,r,a,f,hf⟩ := build k (U k L)
  exact ⟨T,r,a,f,hf,makeGrade V f hf⟩
end
