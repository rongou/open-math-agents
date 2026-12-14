import OMAStatements.S_mo_171573
import Mathlib

open OMA.S_mo_171573

namespace OMA.S_mo_171573

universe u

variable {k : Type u} [Field k]

lemma rep_iff_shift (f : ℤ → k) : RepFun k f ↔ ShiftFinite k f := by
  constructor
  · rintro ⟨V, hV, hM, hD, r, v, l, h0, hadd, hf⟩
    let T : V →ₗ[k] (ℤ → k) :=
      { toFun := fun x n => l (r n x)
        map_add' := by
          intro x y
          funext n
          simp
        map_smul' := by
          intro c x
          funext n
          simp }
    refine ⟨T.range, inferInstance, ⟨v, funext fun n => (hf n).symm⟩, ?_⟩
    rintro g ⟨x, rfl⟩ a
    refine ⟨r a x, ?_⟩
    funext n
    change l (r n (r a x)) = l (r (n + a) x)
    rw [hadd]
    rfl
  · rintro ⟨W, hW, hf, hs⟩
    let r (a : ℤ) : W →ₗ[k] W :=
      { toFun := fun g => ⟨fun n => g.val (n + a), hs g.val g.property a⟩
        map_add' := by
          intro g h
          apply Subtype.ext
          rfl
        map_smul' := by
          intro c g
          apply Subtype.ext
          rfl }
    let l : W →ₗ[k] k :=
      { toFun := fun g => g.val 0
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    refine ⟨W, inferInstance, inferInstance, hW, r, ⟨f, hf⟩, l, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro g
      apply Subtype.ext
      funext n
      change g.val (n + 0) = g.val n
      rw [add_zero]
    · intro a b
      apply LinearMap.ext
      intro g
      apply Subtype.ext
      funext n
      change g.val (n + (a + b)) = g.val (n + a + b)
      rw [add_assoc]
    · intro n
      change f n = f (0 + n)
      rw [zero_add]

lemma rep_const (c : k) : RepFun k (fun _ => c) := by
  refine ⟨k, inferInstance, inferInstance, inferInstance,
    fun _ => 1, c, LinearMap.id, rfl, ?_, ?_⟩
  · intro a b
    apply LinearMap.ext
    intro x
    rfl
  · intro n
    rfl

lemma rep_add' {f g : ℤ → k} (hf : RepFun k f) (hg : RepFun k g) :
    RepFun k (f + g) := by
  obtain ⟨W, hW, hfW, hsW⟩ := (rep_iff_shift f).mp hf
  obtain ⟨U, hU, hgU, hsU⟩ := (rep_iff_shift g).mp hg
  apply (rep_iff_shift _).mpr
  refine ⟨W ⊔ U, inferInstance, Submodule.add_mem_sup hfW hgU, ?_⟩
  intro h hh a
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hh
  exact Submodule.add_mem_sup (hsW x hx a) (hsU y hy a)

lemma rep_mul' {f g : ℤ → k} (hf : RepFun k f) (hg : RepFun k g) :
    RepFun k (f * g) := by
  classical
  obtain ⟨V, hV, hMV, hDV, r, v, l, hr0, hr, hf⟩ := hf
  obtain ⟨W, hW, hMW, hDW, s, w, m, hs0, hs, hg⟩ := hg
  let L : V →ₗ[k] W →ₗ[k] k :=
    { toFun := fun x => l x • m
      map_add' := by
        intro x y
        rw [map_add, add_smul]
      map_smul' := by
        intro c x
        rw [map_smul, smul_assoc]
        rfl }
  refine ⟨TensorProduct k V W, inferInstance, inferInstance, inferInstance,
    fun n => TensorProduct.map (r n) (s n), TensorProduct.tmul k v w,
    TensorProduct.lift L, ?_, ?_, ?_⟩
  · dsimp only
    rw [hr0, hs0]
    apply TensorProduct.ext'
    intro x y
    simp
  · intro a b
    dsimp only
    rw [hr, hs]
    apply TensorProduct.ext'
    intro x y
    simp
  · intro n
    change f n * g n = TensorProduct.lift L
      (TensorProduct.map (r n) (s n) (TensorProduct.tmul k v w))
    simp [hf, hg, L, smul_eq_mul]

lemma rep_reflect {f : ℤ → k} (hf : RepFun k f) :
    RepFun k (fun n => f (-n)) := by
  obtain ⟨V, hV, hM, hD, r, v, l, h0, hadd, hf⟩ := hf
  refine ⟨V, hV, hM, hD, fun n => r (-n), v, l, ?_, ?_, fun n => hf (-n)⟩
  · simpa using h0
  · intro a b
    dsimp only
    rw [neg_add, hadd]

lemma rep_sum_products {f : ℤ → k} (hf : RepFun k f) :
    ∃ (d : ℕ) (p q : Fin d → ℤ → k),
      (∀ i, RepFun k (p i) ∧ RepFun k (q i)) ∧
        ∀ a b, f (a + b) = ∑ i, p i a * q i b := by
  classical
  obtain ⟨V, hV, hM, hD, r, v, l, h0, hadd, hf⟩ := hf
  let B := Module.finBasis k V
  refine ⟨Module.finrank k V, fun i a => l (r a (B i)),
    fun i b => B.coord i (r b v), ?_, ?_⟩
  · intro i
    exact ⟨⟨V, hV, hM, hD, r, B i, l, h0, hadd, fun _ => rfl⟩,
      ⟨V, hV, hM, hD, r, v, B.coord i, h0, hadd, fun _ => rfl⟩⟩
  · intro a b
    rw [hf, hadd]
    change l (r a (r b v)) = ∑ i, l (r a (B i)) * B.coord i (r b v)
    conv_lhs => rw [← B.sum_repr (r b v)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_comm _ _

end OMA.S_mo_171573

theorem OMA.solution : type_of% @OMA.S_mo_171573.main := by
  intro k hk
  refine ⟨rep_iff_shift, ?_, fun _ => rep_reflect, fun _ => rep_sum_products⟩
  let A : Subalgebra k (ℤ → k) :=
    { carrier := {f | RepFun k f}
      zero_mem' := rep_const 0
      one_mem' := rep_const 1
      add_mem' := rep_add'
      mul_mem' := rep_mul'
      algebraMap_mem' := rep_const }
  exact ⟨A, fun _ => Iff.rfl⟩
