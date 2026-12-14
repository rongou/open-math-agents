import OMAStatements.S_mo_138054
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Equiv
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/- Crux: For every group G with a finite enumeration, every characteristic-zero field k,
every n and r, every family of r positive-dimensional representations of G whose
intertwiners are scalar on equal indices and zero on unequal indices, every such family
of representations of each symmetric group on at most n letters indexed by partitions,
and all multipartitions Λ and Μ of n with r colors, every intertwiner between the
coloring-fiber representations for Λ and Μ is zero if Λ ≠ Μ and is scalar if Λ = Μ.
More precisely, the map preserves each coloring fiber since the restriction to G^n
separates distinct colorings. On a shared fiber it is the identity on the tensor of G
factors tensored with a map intertwining the symmetric group actions on the multiplicity
space. That map is scalar or zero according as the tuples of partitions agree or differ. -/

open scoped BigOperators TensorProduct
open OMA.S_mo_138054
open Function

namespace WreathProof
noncomputable section
open Classical

variable {G k : Type} [Group G] [Field k]

private theorem natFinSum_eq {r : ℕ} (f : Fin r → ℕ) : natFinSum f = ∑ i, f i := by
  induction r with
  | zero => simp [natFinSum]
  | succ r ih => rw [natFinSum, ih, Fin.sum_univ_castSucc]

private theorem natFinProd_eq {r : ℕ} (f : Fin r → ℕ) : natFinProd f = ∏ i, f i := by
  induction r with
  | zero => simp [natFinProd]
  | succ r ih => rw [natFinProd, ih, Fin.prod_univ_castSucc]

private theorem natFact_eq (n : ℕ) : natFact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [natFact, Nat.factorial_succ, ih]

private def repr (R : FinRep G k) : Representation k G (Fin R.dim → k) where
  toFun g :=
    { toFun := R.act g
      map_add' := R.act_add g
      map_smul' := R.act_smul g }
  map_one' := LinearMap.ext R.act_one
  map_mul' g h := LinearMap.ext (R.act_mul g h)

private def homOf {R S : FinRep G k} (f : (repr R).IntertwiningMap (repr S)) :
    RepHom R S where
  toFun := f
  map_add := map_add f
  map_smul := map_smul f
  map_act := f.isIntertwining

private def homTo {R S : FinRep G k} (f : RepHom R S) :
    (repr R).IntertwiningMap (repr S) where
  toFun := f.toFun
  map_add' := f.map_add
  map_smul' := f.map_smul
  isIntertwining' g := LinearMap.ext (f.map_act g)

private def coordinate {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E] :
    E ≃ₗ[k] (Fin (Module.finrank k E) → k) :=
  (Module.finBasis k E).equivFun

private def toFinRep {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (ρ : Representation k G E) : FinRep G k where
  dim := Module.finrank k E
  act g v := coordinate (k := k) (ρ g ((coordinate (k := k)).symm v))
  act_add g u v := by
    change coordinate (k := k) (ρ g ((coordinate (k := k)).symm (u + v))) = coordinate (k := k) (ρ g ((coordinate (k := k)).symm u)) + coordinate (k := k) (ρ g ((coordinate (k := k)).symm v))
    simp
  act_smul g c v := by
    change coordinate (k := k) (ρ g ((coordinate (k := k)).symm (c • v))) = c • _
    simp
  act_one v := by simp
  act_mul g h v := by simp

private abbrev Fiber {n r : ℕ} (c : Fin n → Fin r) (i : Fin r) :=
  {j : Fin n // c j = i}

private abbrev Color {r : ℕ} (s : Fin r → ℕ) (n : ℕ) :=
  {c : Fin n → Fin r // ∀ i, Fintype.card (Fiber c i) = s i}

private def position {r n : ℕ} {s : Fin r → ℕ} (c : Color s n) (i : Fin r) :
    Fin (s i) ≃ Fiber c.val i :=
  (finCongr (c.property i).symm).trans (Fintype.equivFin _).symm

private def layout {r n : ℕ} {s : Fin r → ℕ} (c : Color s n) :
    (Σ i, Fin (s i)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (position c)).trans (Equiv.sigmaFiberEquiv c.val)

@[simp] private theorem layout_color {r n : ℕ} {s : Fin r → ℕ} (c : Color s n)
    (i : Fin r) (j : Fin (s i)) : c.val (layout c ⟨i,j⟩) = i :=
  (position c i j).property

private def permFiber {r n : ℕ} (p : Equiv.Perm (Fin n)) (c : Fin n → Fin r) (i : Fin r) :
    Fiber c i ≃ Fiber (c ∘ p.symm) i where
  toFun j := ⟨p j, by simpa using j.property⟩
  invFun j := ⟨p.symm j, j.property⟩
  left_inv j := Subtype.ext (p.symm_apply_apply j)
  right_inv j := Subtype.ext (p.apply_symm_apply j)

private def move {r n : ℕ} {s : Fin r → ℕ} (p : Equiv.Perm (Fin n)) (c : Color s n) :
    Color s n := ⟨c.val ∘ p.symm, fun i => (Fintype.card_congr (permFiber p c.val i)).symm.trans (c.property i)⟩

@[simp] private theorem move_one {r n : ℕ} {s : Fin r → ℕ} (c : Color s n) :
    move 1 c = c := rfl

@[simp] private theorem move_mul {r n : ℕ} {s : Fin r → ℕ}
    (p q : Equiv.Perm (Fin n)) (c : Color s n) : move (p * q) c = move p (move q c) := rfl

private def localPerm {r n : ℕ} {s : Fin r → ℕ} (p : Equiv.Perm (Fin n))
    (c : Color s n) (i : Fin r) : Equiv.Perm (Fin (s i)) :=
  ((position c i).trans (permFiber p c.val i)).trans (position (move p c) i).symm

@[simp] private theorem localPerm_one {r n : ℕ} {s : Fin r → ℕ} (c : Color s n) (i : Fin r) :
    localPerm 1 c i = 1 := by
  apply Equiv.ext
  intro j
  exact (position c i).symm_apply_apply j

@[simp] private theorem layout_localPerm {r n : ℕ} {s : Fin r → ℕ}
    (p : Equiv.Perm (Fin n)) (c : Color s n) (i : Fin r) (j : Fin (s i)) :
    layout (move p c) ⟨i, localPerm p c i j⟩ = p (layout c ⟨i,j⟩) := by
  change ((position (move p c) i) ((position (move p c) i).symm
    (permFiber p c.val i (position c i j)))).val = _
  exact congrArg Subtype.val ((position (move p c) i).apply_symm_apply
    (permFiber p c.val i (position c i j)))

@[simp] private theorem localPerm_mul {r n : ℕ} {s : Fin r → ℕ}
    (p q : Equiv.Perm (Fin n)) (c : Color s n) (i : Fin r) :
    localPerm (p * q) c i = localPerm p (move q c) i * localPerm q c i := by
  apply Equiv.ext
  intro j
  have H : layout (move (p*q) c) ⟨i, localPerm (p*q) c i j⟩ =
      layout (move (p*q) c) ⟨i, (localPerm p (move q c) i * localPerm q c i) j⟩ := by
    rw [move_mul, Equiv.Perm.mul_apply, layout_localPerm, layout_localPerm]
    exact layout_localPerm (p*q) c i j
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout _).injective H)).2


private abbrev BaseSpace {r n : ℕ} (R : Fin r → FinRep G k) (c : Fin n → Fin r) :=
  ⨂[k] j : Fin n, (Fin (R (c j)).dim → k)

private def baseOp {r n : ℕ} (R : Fin r → FinRep G k) (g : WreathProd G n)
    (c : Fin n → Fin r) :
    BaseSpace R c →ₗ[k] BaseSpace R (c ∘ g.perm.symm) :=
  PiTensorProduct.map (fun j => repr (R (c (g.perm.symm j))) (g.vec j)) ∘ₗ
    (PiTensorProduct.reindex k (fun j => Fin (R (c j)).dim → k) g.perm).toLinearMap

private theorem baseOp_tprod {r n : ℕ} (R : Fin r → FinRep G k) (g : WreathProd G n)
    (c : Fin n → Fin r) (v : ∀ j, Fin (R (c j)).dim → k) :
    baseOp R g c (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun j => repr (R (c (g.perm.symm j))) (g.vec j) (v (g.perm.symm j))) := by
  simp [baseOp]

private theorem baseOp_one {r n : ℕ} (R : Fin r → FinRep G k) (c : Fin n → Fin r) :
    baseOp R (1 : WreathProd G n) c = LinearMap.id := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change baseOp R 1 c (PiTensorProduct.tprod k v) = PiTensorProduct.tprod k v
  rw [baseOp_tprod]
  change PiTensorProduct.tprod k (fun j => repr (R (c j)) 1 (v j)) = _
  simp

private theorem baseOp_mul {r n : ℕ} (R : Fin r → FinRep G k)
    (g h : WreathProd G n) (c : Fin n → Fin r) :
    baseOp R (g * h) c = baseOp R g (c ∘ h.perm.symm) ∘ₗ baseOp R h c := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  change baseOp R (g * h) c (PiTensorProduct.tprod k v) =
    baseOp R g (c ∘ h.perm.symm) (baseOp R h c (PiTensorProduct.tprod k v))
  simp only [baseOp_tprod]
  change PiTensorProduct.tprod k (fun j => repr (R (c (h.perm.symm (g.perm.symm j))))
    (g.vec j * h.vec (g.perm.symm j)) (v (h.perm.symm (g.perm.symm j)))) = _
  simp [Function.comp_def, Module.End.mul_apply]

private abbrev SymSpace {r n : ℕ}
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n) :=
  ⨂[k] i : Fin r, (Fin (S (Λ.sizes i) (Λ.diags i)).dim → k)

private def symOp {r n : ℕ}
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (p : Equiv.Perm (Fin n)) (c : Color Λ.sizes n) : Module.End k (SymSpace S Λ) :=
  PiTensorProduct.map (fun i => repr (S _ (Λ.diags i)) (localPerm p c i))

private abbrev ColorSpace {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k)
    (Λ : Multipartition r n) (c : Color Λ.sizes n) :=
  (BaseSpace R c.val) ⊗[k] (SymSpace S Λ)

private def fiberOp {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (g : WreathProd G n) (c : Color Λ.sizes n) :
    ColorSpace R S Λ c →ₗ[k] ColorSpace R S Λ (move g.perm c) :=
  TensorProduct.map (baseOp R g c.val) (symOp S Λ g.perm c)

@[simp] private theorem fiberOp_one {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (c : Color Λ.sizes n) : fiberOp R S Λ 1 c = LinearMap.id := by
  change TensorProduct.map (baseOp R (1 : WreathProd G n) c.val) (symOp S Λ 1 c) = _
  rw [baseOp_one]
  have hs : symOp S Λ 1 c = LinearMap.id := by simp [symOp, PiTensorProduct.map_one]; rfl
  rw [hs]
  exact TensorProduct.map_id

private theorem fiberOp_mul {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (g h : WreathProd G n) (c : Color Λ.sizes n) :
    fiberOp R S Λ (g*h) c = fiberOp R S Λ g (move h.perm c) ∘ₗ fiberOp R S Λ h c := by
  have hp : symOp S Λ (g.perm*h.perm) c =
      symOp S Λ g.perm (move h.perm c) * symOp S Λ h.perm c := by
    simp only [symOp, localPerm_mul, map_mul]
    exact PiTensorProduct.map_mul _ _
  exact (congrArg₂ TensorProduct.map (baseOp_mul R g h c.val) hp).trans
    (TensorProduct.map_comp _ _ _ _ )

private abbrev WSpace {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n) :=
  ∀ c : Color Λ.sizes n, ColorSpace R S Λ c

private theorem move_cancel {r n : ℕ} {s : Fin r → ℕ}
    (p : Equiv.Perm (Fin n)) (c : Color s n) : move p (move p⁻¹ c) = c := by
  rw [← move_mul, mul_inv_cancel, move_one]


private def moveEquiv {r n : ℕ} {s : Fin r → ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Color s n) where
  toFun := move p
  invFun := move p⁻¹
  left_inv c := by rw [← move_mul, inv_mul_cancel, move_one]
  right_inv := move_cancel p

private theorem reindex_at {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] (e : Equiv.Perm ι) (v : ∀ i, E (e i)) (i : ι) :
    (LinearEquiv.piCongrLeft k E e) v (e i) = v i := by
  change (Equiv.piCongrLeft E e) v (e i) = v i
  simp

private def wreathOp {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (g : WreathProd G n) : Module.End k (WSpace R S Λ) :=
  (LinearEquiv.piCongrLeft k (ColorSpace R S Λ) (moveEquiv g.perm)).toLinearMap ∘ₗ
    LinearMap.pi (fun c => fiberOp R S Λ g c ∘ₗ LinearMap.proj c)

private theorem wreathOp_apply {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (g : WreathProd G n) (c : Color Λ.sizes n) (v : WSpace R S Λ) :
    wreathOp R S Λ g v (move g.perm c) = fiberOp R S Λ g c (v c) :=
  reindex_at (moveEquiv g.perm) (fun c => fiberOp R S Λ g c (v c)) c

private def wreathRep {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n) :
    Representation k (WreathProd G n) (WSpace R S Λ) where
  toFun := wreathOp R S Λ
  map_one' := by
    apply LinearMap.ext
    intro v
    funext c
    have h := wreathOp_apply R S Λ 1 c v
    change wreathOp R S Λ 1 v c = v c
    exact h.trans (congrArg (fun m : Module.End k (ColorSpace R S Λ c) => m (v c))
      (fiberOp_one R S Λ c))
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext d
    obtain ⟨c, rfl⟩ := (moveEquiv (g*h).perm).surjective d
    change wreathOp R S Λ (g*h) v (move (g.perm*h.perm) c) =
      wreathOp R S Λ g (wreathOp R S Λ h v) (move g.perm (move h.perm c))
    exact (wreathOp_apply R S Λ (g*h) c v).trans <| (congrArg
      (fun m => m (v c)) (fiberOp_mul R S Λ g h c)).trans <|
      (congrArg (fiberOp R S Λ g (move h.perm c)) (wreathOp_apply R S Λ h c v).symm).trans <|
      (wreathOp_apply R S Λ g (move h.perm c) (wreathOp R S Λ h v)).symm

section TensorCharacters

open Module Representation

variable {ι : Type} [Fintype ι]
variable {H : ι → Type} [∀ i, Group (H i)]
variable {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
variable {E' : ι → Type} [∀ i, AddCommGroup (E' i)] [∀ i, Module k (E' i)]

private def external (ρ : ∀ i, Representation k (H i) (E i)) :
    Representation k (∀ i, H i) (⨂[k] i, E i) where
  toFun g := PiTensorProduct.map (fun i => ρ i (g i))
  map_one' := by simp [PiTensorProduct.map_one]
  map_mul' g h := by
    simpa only [Pi.mul_apply, map_mul] using
      (PiTensorProduct.map_mul (fun i => ρ i (g i)) (fun i => ρ i (h i)))

private theorem sum_pi_prod [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)] {A : Type}
    [CommSemiring A] (f : ∀ i, α i → A) :
    (∑ a : ∀ i, α i, ∏ i, f i (a i)) = ∏ i, ∑ a, f i a := by
  rw [Finset.prod_sum]
  classical
  let e : (∀ i, α i) ≃ (∀ i ∈ (Finset.univ : Finset ι), α i) :=
    ⟨fun a i _ => a i, fun g i => g i (Finset.mem_univ _), fun _ => rfl, fun _ => rfl⟩
  rw [show Finset.univ.pi (fun i => (Finset.univ : Finset (α i))) = Finset.univ from
    Finset.eq_univ_of_forall fun a => Finset.mem_pi.mpr fun _ _ => Finset.mem_univ _]
  apply Fintype.sum_equiv e
  intro a
  exact (Finset.prod_attach Finset.univ (fun i => f i (a i))).symm

private theorem trace_external [∀ i, FiniteDimensional k (E i)]
    (ρ : ∀ i, Representation k (H i) (E i)) (g : ∀ i, H i) :
    (external ρ).character g = ∏ i, (ρ i).character (g i) := by
  let b (i : ι) := Module.finBasis k (E i)
  change LinearMap.trace k _ (PiTensorProduct.map (fun i => ρ i (g i))) = _
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct b)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [sum_pi_prod (fun i j => (b i).repr (ρ i (g i) (b i j)) j)]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Representation.character] using
    (LinearMap.trace_eq_matrix_trace k (b i) (ρ i (g i))).symm

private theorem external_hom_rank [CharZero k] [∀ i, Fintype (H i)]
    [∀ i, FiniteDimensional k (E i)] [∀ i, FiniteDimensional k (E' i)]
    (ρ : ∀ i, Representation k (H i) (E i))
    (σ : ∀ i, Representation k (H i) (E' i)) :
    finrank k ((external ρ).IntertwiningMap (external σ)) =
      ∏ i, finrank k ((ρ i).IntertwiningMap (σ i)) := by
  letI (i : ι) : Invertible (Nat.card (H i) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H i)).ne')
  letI : Invertible (Nat.card ((i : ι) → H i) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := (i : ι) → H i)).ne')
  apply Nat.cast_injective (R := k)
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, Nat.cast_prod]
  simp_rw [← card_inv_mul_sum_char_mul_char_eq_finrank]
  simp only [trace_external, Pi.inv_apply, ← Finset.prod_mul_distrib,
    Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
  rw [sum_pi_prod (fun i (g : H i) => (σ i).character g * (ρ i).character g⁻¹),
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

end TensorCharacters

open Module Representation

private theorem splitRank {ι : Type} [DecidableEq ι] (R : ι → FinRep G k)
    (hp : ∀ i, 0 < (R i).dim)
    (hs : ∀ i (f : RepHom (R i) (R i)), ∃ a, ∀ v, f.toFun v = vSmul a v)
    (hz : ∀ i j, i ≠ j → ∀ (f : RepHom (R i) (R j)) v, f.toFun v = vZero)
    (i j : ι) : finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    let a : Fin (R i).dim := ⟨0, hp i⟩
    have h1 : (1 : (repr (R i)).IntertwiningMap (repr (R i))) ≠ 0 := by
      intro he
      have H := congrArg (fun (f : (repr (R i)).IntertwiningMap (repr (R i))) =>
        f (fun _ => 1) a) he
      exact one_ne_zero H
    apply (finrank_eq_one_iff_of_nonzero' 1 h1).mpr
    intro f
    obtain ⟨c, hc⟩ := hs i (homOf f)
    refine ⟨c, ?_⟩
    apply IntertwiningMap.toFun_injective
    funext v
    exact (hc v).symm
  · apply finrank_zero_iff_forall_zero.mpr
    intro f
    apply IntertwiningMap.toFun_injective
    funext v
    exact hz i j h (homOf f) v

private theorem trivial_tensor_rank {H : Type} [Group H] [Fintype H] [CharZero k]
    {E F A B : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup F] [Module k F] [FiniteDimensional k F]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (ρ : Representation k H E) (σ : Representation k H F) :
    finrank k ((ρ.tprod (trivial k H A)).IntertwiningMap (σ.tprod (trivial k H B))) =
      finrank k B * finrank k A * finrank k (ρ.IntertwiningMap σ) := by
  letI : Invertible (Nat.card H : k) := invertibleOfNonzero
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := H)).ne')
  apply Nat.cast_injective (R := k)
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank, Nat.cast_mul, Nat.cast_mul,
    ← card_inv_mul_sum_char_mul_char_eq_finrank]
  have ht (C : Type) [AddCommGroup C] [Module k C] [FiniteDimensional k C] (h : H) :
      (trivial k H C).character h = (finrank k C : k) := LinearMap.trace_one k C
  simp only [char_tensor, Pi.mul_apply, ht]
  have hs : (∑ g : H, σ.character g * (finrank k B : k) *
      (ρ.character g⁻¹ * (finrank k A : k))) =
      ((finrank k B : k) * (finrank k A : k)) *
        ∑ g : H, σ.character g * ρ.character g⁻¹ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [hs]
  ring

private def tensorRightHom {H : Type} [Group H] {E A B : Type}
    [AddCommGroup E] [Module k E] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (ρ : Representation k H E) :
    (A →ₗ[k] B) →ₗ[k] ((ρ.tprod (trivial k H A)).IntertwiningMap
      (ρ.tprod (trivial k H B))) where
  toFun f :=
    { toLinearMap := TensorProduct.map LinearMap.id f
      isIntertwining' g := by
        apply TensorProduct.ext'
        intro x y
        change TensorProduct.map LinearMap.id f
          (TensorProduct.map (ρ g) LinearMap.id (x ⊗ₜ[k] y)) =
          TensorProduct.map (ρ g) LinearMap.id
            (TensorProduct.map LinearMap.id f (x ⊗ₜ[k] y))
        simp }
  map_add' f h := by
    apply IntertwiningMap.ext
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.tmul_add]
  map_smul' a f := by
    apply IntertwiningMap.ext
    apply TensorProduct.ext'
    intro x y
    simp

private theorem tmul_left_injective {E A : Type} [AddCommGroup E] [Module k E]
    [AddCommGroup A] [Module k A] (x : E) (hx : x ≠ 0) :
    Injective (fun a : A => x ⊗ₜ[k] a) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hx
  intro a b h
  have H := congrArg (fun t => TensorProduct.lid k A (TensorProduct.map l (LinearMap.id : A →ₗ[k] A) t)) h
  simpa [hl] using H

private theorem tensorRightHom_surjective {H : Type} [Group H] [Fintype H] [CharZero k]
    {E A B : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (ρ : Representation k H E) (hρ : finrank k (ρ.IntertwiningMap ρ) = 1)
    (x : E) (hx : x ≠ 0) :
    Surjective (tensorRightHom (A := A) (B := B) ρ) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := tensorRightHom ρ) ?_).mp
  · intro f g h
    apply LinearMap.ext
    intro a
    apply tmul_left_injective (k := k) (A := B) x hx
    simpa [tensorRightHom] using congrArg (fun t => t (x ⊗ₜ[k] a)) h
  · rw [Module.finrank_linearMap, trivial_tensor_rank, hρ, mul_one, mul_comm]

private def baseExternal {r n : ℕ} (R : Fin r → FinRep G k) (c : Fin n → Fin r) :
    Representation k (Fin n → G) (BaseSpace R c) :=
  external (fun j => repr (R (c j)))

private def fiberRestr {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (c : Color Λ.sizes n) :
    Representation k (Fin n → G) (ColorSpace R S Λ c) :=
  (baseExternal R c.val).tprod (trivial k (Fin n → G) (SymSpace S Λ))

private theorem wreath_vec {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n)
    (g : Fin n → G) (c : Color Λ.sizes n) (v : WSpace R S Λ) :
    wreathRep R S Λ ⟨g, 1⟩ v c = fiberRestr R S Λ c g (v c) := by
  change wreathOp R S Λ ⟨g,1⟩ v (move 1 c) = _
  rw [wreathOp_apply]
  congr 1
  change TensorProduct.map (PiTensorProduct.map (fun j => repr (R (c.val j)) (g j)) ∘ₗ
    (PiTensorProduct.reindex k (fun j => Fin (R (c.val j)).dim → k) 1).toLinearMap)
    (symOp S Λ 1 c) = _
  have hr : (PiTensorProduct.reindex k (fun j => Fin (R (c.val j)).dim → k)
      (1 : Equiv.Perm (Fin n))).toLinearMap = LinearMap.id := by
    change (PiTensorProduct.reindex k _ (Equiv.refl (Fin n))).toLinearMap = _
    rw [PiTensorProduct.reindex_refl]
    rfl
  rw [hr]
  simp [fiberRestr, baseExternal, external, symOp, PiTensorProduct.map_one, Module.End.one_eq_id]

section Blocks
variable {r n : ℕ} (R : Fin r → FinRep G k)
variable (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k)
variable {Λ Μ : Multipartition r n}

private def component (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Μ))
    (c : Color Λ.sizes n) (d : Color Μ.sizes n) :
    (fiberRestr R S Λ c).IntertwiningMap (fiberRestr R S Μ d) where
  toLinearMap := LinearMap.proj d ∘ₗ f.toLinearMap ∘ₗ LinearMap.single k _ c
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have H : wreathRep R S Λ ⟨g,1⟩ (Pi.single c x) =
        Pi.single c (fiberRestr R S Λ c g x) := by
      funext e
      rw [wreath_vec]
      by_cases he : e = c
      · subst e; simp
      · simp [Pi.single_eq_of_ne he]
    change f (Pi.single c (fiberRestr R S Λ c g x)) d =
      fiberRestr R S Μ d g (f (Pi.single c x) d)
    rw [← H, f.isIntertwining, wreath_vec]

private theorem sum_single {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] (v : ∀ i, E i) :
    (∑ i, Pi.single i (v i)) = v := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private theorem sum_components (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Μ))
    (v : WSpace R S Λ) (d : Color Μ.sizes n) :
    f v d = ∑ c, component R S f c d (v c) := by
  conv_lhs => rw [← sum_single v]
  rw [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  simp only [component, IntertwiningMap.coe_mk, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply]
  apply congrArg (fun x : WSpace R S Λ => f x d)
  funext j
  by_cases h : j = c
  · subst j; simp
  · simp [Pi.single_apply, h, Ne.symm h]

private theorem intertwiner_zero_of_rank_zero {H E F : Type} [Group H]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup F] [Module k F] [FiniteDimensional k F]
    (ρ : Representation k H E) (σ : Representation k H F)
    (hr : finrank k (ρ.IntertwiningMap σ) = 0) (f : ρ.IntertwiningMap σ) : f = 0 := by
  exact finrank_zero_iff_forall_zero.mp hr f

private theorem component_zero [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Μ))
    (c : Color Λ.sizes n) (d : Color Μ.sizes n) (h : c.val ≠ d.val) :
    component R S f c d = 0 := by
  have he : finrank k ((fiberRestr R S Λ c).IntertwiningMap (fiberRestr R S Μ d)) = 0 := by
    rw [fiberRestr, fiberRestr, trivial_tensor_rank, baseExternal, baseExternal, external_hom_rank]
    obtain ⟨j, hj⟩ := not_forall.mp (fun h' => h (funext h'))
    simp_rw [hG]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  exact intertwiner_zero_of_rank_zero (k := k) (H := Fin n → G)
    (E := ColorSpace R S Λ c) (F := ColorSpace R S Μ d) (fiberRestr R S Λ c)
    (fiberRestr R S Μ d) he _

private theorem diag_component [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    {s : Fin r → ℕ} (h : natFinSum s = n) (a b : ∀ i, Partition (s i))
    (f : (wreathRep R S ⟨s,h,a⟩).IntertwiningMap (wreathRep R S ⟨s,h,b⟩))
    (c : Color s n) (hc : BaseSpace R c.val) (hn : hc ≠ 0) :
    ∃ F : SymSpace S ⟨s,h,a⟩ →ₗ[k] SymSpace S ⟨s,h,b⟩,
      (component R S f c c).toLinearMap = TensorProduct.map LinearMap.id F := by
  have hr : finrank k ((baseExternal R c.val).IntertwiningMap (baseExternal R c.val)) = 1 := by
    rw [baseExternal, external_hom_rank]
    simp [hG]
  obtain ⟨F, hF⟩ := tensorRightHom_surjective (baseExternal R c.val) hr hc hn
    (component R S f c c)
  exact ⟨F, congrArg IntertwiningMap.toLinearMap hF.symm⟩

private def unitTensor {ι : Type} (d : ι → ℕ) :
    ⨂[k] i : ι, (Fin (d i) → k) :=
  PiTensorProduct.tprod k (fun _ _ => 1)

private theorem unitTensor_ne_zero {ι : Type} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, 0 < d i) : unitTensor (k := k) d ≠ 0 := by
  intro hz
  let j (i : ι) : Fin (d i) := ⟨0, hd i⟩
  have hz' := congrArg (fun x => (Basis.piTensorProduct (fun i =>
    Pi.basisFun k (Fin (d i)))).repr x j) hz
  simp [unitTensor] at hz'

private def blockPerm {s : Fin r → ℕ} (c d : Color s n)
    (q : ∀ i, Equiv.Perm (Fin (s i))) : Equiv.Perm (Fin n) :=
  (layout c).symm.trans ((Equiv.sigmaCongrRight q).trans (layout d))

private theorem blockPerm_layout {s : Fin r → ℕ} (c d : Color s n)
    (q : ∀ i, Equiv.Perm (Fin (s i))) (i : Fin r) (j : Fin (s i)) :
    blockPerm c d q (layout c ⟨i,j⟩) = layout d ⟨i,q i j⟩ := by
  simp [blockPerm]

private theorem move_blockPerm {s : Fin r → ℕ} (c d : Color s n)
    (q : ∀ i, Equiv.Perm (Fin (s i))) : move (blockPerm c d q) c = d := by
  apply Subtype.ext
  funext x
  obtain ⟨⟨i,j⟩, hx⟩ := (layout c).surjective ((blockPerm c d q).symm x)
  have h := ((blockPerm_layout c d q i j).symm.trans (by rw [hx, Equiv.apply_symm_apply]))
  change c.val ((blockPerm c d q).symm x) = d.val x
  rw [← hx, ← h, layout_color, layout_color]

private theorem local_blockPerm {s : Fin r → ℕ} (c d : Color s n)
    (q : ∀ i, Equiv.Perm (Fin (s i))) (i : Fin r) :
    localPerm (blockPerm c d q) c i = q i := by
  apply Equiv.ext
  intro j
  have h := layout_localPerm (blockPerm c d q) c i j
  rw [move_blockPerm, blockPerm_layout] at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout d).injective h)).2

private theorem fiber_perm_tmul (p : Equiv.Perm (Fin n)) (c : Color Λ.sizes n)
    (w : SymSpace S Λ) :
    fiberOp R S Λ ⟨fun _ => 1,p⟩ c (unitTensor (fun j => (R (c.val j)).dim) ⊗ₜ[k] w) =
      unitTensor (fun j => (R ((move p c).val j)).dim) ⊗ₜ[k] symOp S Λ p c w := by
  change TensorProduct.map (baseOp R ⟨fun _ => 1,p⟩ c.val) (symOp S Λ p c)
      (unitTensor _ ⊗ₜ[k] w) = _
  rw [TensorProduct.map_tmul]
  congr 1
  simp [unitTensor, baseOp_tprod, move, Function.comp_def]
  rfl

private theorem diagonal_apply [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    {s : Fin r → ℕ} (h : natFinSum s = n) (a b : ∀ i, Partition (s i))
    (f : (wreathRep R S ⟨s,h,a⟩).IntertwiningMap (wreathRep R S ⟨s,h,b⟩))
    (v : WSpace R S ⟨s,h,a⟩) (c : Color s n) :
    f v c = component R S f c c (v c) := by
  rw [sum_components]
  apply Finset.sum_eq_single c
  · intro d _ hd
    rw [component_zero R S hG f d c (fun he => hd (Subtype.ext he))]
    rfl
  · simp

private def symExternal (Λ : Multipartition r n) :
    Representation k (∀ i, Equiv.Perm (Fin (Λ.sizes i))) (SymSpace S Λ) :=
  external (fun i => repr (S (Λ.sizes i) (Λ.diags i)))

private theorem same_sizes_hom [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    (hR : ∀ i, 0 < (R i).dim)
    {s : Fin r → ℕ} (h : natFinSum s = n) (a b : ∀ i, Partition (s i))
    (f : (wreathRep R S ⟨s,h,a⟩).IntertwiningMap (wreathRep R S ⟨s,h,b⟩))
    (c : Color s n) :
    ∃ F : (symExternal S ⟨s,h,a⟩).IntertwiningMap (symExternal S ⟨s,h,b⟩),
      ∀ v, f v c = TensorProduct.map LinearMap.id F.toLinearMap (v c) := by
  let u : BaseSpace R c.val := unitTensor (fun j => (R (c.val j)).dim)
  have hu : u ≠ 0 := unitTensor_ne_zero _ (fun j => hR (c.val j))
  obtain ⟨F, hF⟩ := diag_component R S hG h a b f c u hu
  have hf (v : WSpace R S ⟨s,h,a⟩) : f v c = TensorProduct.map LinearMap.id F (v c) := by
    rw [diagonal_apply R S hG h a b f v c]
    exact congrArg (fun l : ColorSpace R S ⟨s,h,a⟩ c →ₗ[k] ColorSpace R S ⟨s,h,b⟩ c =>
      l (v c)) hF
  refine ⟨{ toLinearMap := F, isIntertwining' := ?_ }, hf⟩
  intro q
  apply LinearMap.ext
  intro w
  let p := blockPerm c c q
  let g : WreathProd G n := ⟨fun _ => 1,p⟩
  let v : WSpace R S ⟨s,h,a⟩ := Pi.single c (u ⊗ₜ[k] w)
  have hv : v c = u ⊗ₜ[k] w := Pi.single_eq_same c _
  have hv' : f v c = u ⊗ₜ[k] F w := by rw [hf, hv, TensorProduct.map_tmul, LinearMap.id_apply]
  have evalAct (z : ∀ i, Partition (s i)) (x : WSpace R S ⟨s,h,z⟩)
      (y : SymSpace S ⟨s,h,z⟩) (hy : x c = u ⊗ₜ[k] y) :
      wreathRep R S ⟨s,h,z⟩ g x c = u ⊗ₜ[k] symExternal S ⟨s,h,z⟩ q y := by
    have e := wreathOp_apply R S ⟨s,h,z⟩ g c x
    change wreathRep R S ⟨s,h,z⟩ g x (move p c) = fiberOp R S ⟨s,h,z⟩ g c (x c) at e
    rw [hy] at e
    have e' := fiber_perm_tmul R S (Λ := ⟨s,h,z⟩) p c y
    rw [e'] at e
    change wreathRep R S ⟨s,h,z⟩ g x (move (blockPerm c c q) c) = _ at e
    rw [move_blockPerm] at e
    simpa [u, symOp, symExternal, external, p, local_blockPerm] using e
  have e := congrArg (fun x : WSpace R S ⟨s,h,b⟩ => x c) (IntertwiningMap.isIntertwining _ _ f g v)
  change f (wreathRep R S ⟨s,h,a⟩ g v) c = wreathRep R S ⟨s,h,b⟩ g (f v) c at e
  rw [hf, evalAct a v w hv, evalAct b (f v) (F w) hv',
    TensorProduct.map_tmul, LinearMap.id_apply] at e
  exact tmul_left_injective u hu e


private theorem offdiag [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    (hR : ∀ i, 0 < (R i).dim)
    (hS : ∀ m, m ≤ n → ∀ a b, finrank k
      ((repr (S m a)).IntertwiningMap (repr (S m b))) = if a = b then 1 else 0)
    (hne : Λ ≠ Μ) (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Μ)) :
    f = 0 := by
  apply IntertwiningMap.toFun_injective
  funext v d
  by_cases hs : Λ.sizes = Μ.sizes
  · obtain ⟨s,h,a⟩ := Λ
    obtain ⟨t,h',b⟩ := Μ
    change s = t at hs
    subst t
    obtain ⟨j,hj⟩ := not_forall.mp (fun e => hne (by have he : a = b := funext e; subst b; rfl))
    have hjn : s j ≤ n := by
      rw [natFinSum_eq] at h
      exact h ▸ Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ j)
    obtain ⟨F,hF⟩ := same_sizes_hom R S hG hR h a b f d
    have hd : finrank k ((symExternal S ⟨s,h,a⟩).IntertwiningMap
        (symExternal S ⟨s,h,b⟩)) = 0 := by
      rw [symExternal, symExternal, external_hom_rank]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [hS _ hjn, if_neg hj]
    have hF0 := (finrank_zero_iff_forall_zero (K := k)
      (V := (symExternal S ⟨s,h,a⟩).IntertwiningMap (symExternal S ⟨s,h,b⟩))).mp hd F
    change f v d = 0
    rw [hF, hF0]
    simp
  · change f v d = 0
    rw [sum_components]
    apply Finset.sum_eq_zero
    intro c _
    have he : c.val ≠ d.val := by
      intro e
      apply hs
      funext i
      exact (c.property i).symm.trans ((congrArg (fun x => Fintype.card (Fiber x i)) e).trans (d.property i))
    rw [component_zero R S hG f c d he]
    rfl

private theorem scalarOnFibers [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    (hR : ∀ i, 0 < (R i).dim)
    (hS : ∀ m, m ≤ n → ∀ a b, finrank k
      ((repr (S m a)).IntertwiningMap (repr (S m b))) = if a = b then 1 else 0)
    (hPos : ∀ m, m ≤ n → ∀ a, 0 < (S m a).dim)
    (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Λ)) (c : Color Λ.sizes n) :
    ∃ t : k, ∀ v, f v c = t • v c := by
  obtain ⟨s,h,a⟩ := Λ
  have hn (i : Fin r) : s i ≤ n := by
    rw [natFinSum_eq] at h
    exact h ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
  have h1 : finrank k ((symExternal S ⟨s,h,a⟩).IntertwiningMap
      (symExternal S ⟨s,h,a⟩)) = 1 := by
    rw [symExternal, external_hom_rank]
    refine Finset.prod_eq_one (fun i _ => ?_)
    rw [hS _ (hn i), if_pos rfl]
  have hn1 : (1 : (symExternal S ⟨s,h,a⟩).IntertwiningMap
      (symExternal S ⟨s,h,a⟩)) ≠ 0 := by
    intro he
    let u : SymSpace S ⟨s,h,a⟩ := unitTensor (fun i => (S (s i) (a i)).dim)
    have hh : u = 0 := congrArg (fun l : (symExternal S ⟨s,h,a⟩).IntertwiningMap
      (symExternal S ⟨s,h,a⟩) => l u) he
    exact unitTensor_ne_zero _ (fun i => hPos _ (hn i) _) hh
  obtain ⟨F,hF⟩ := same_sizes_hom R S hG hR h a a f c
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' 1 hn1).mp h1 F
  refine ⟨t, fun v => ?_⟩
  rw [hF, ← ht]
  have he : TensorProduct.map (LinearMap.id : BaseSpace R c.val →ₗ[k] BaseSpace R c.val)
      (t • (1 : (symExternal S ⟨s,h,a⟩).IntertwiningMap
        (symExternal S ⟨s,h,a⟩))).toLinearMap =
        t • (LinearMap.id : ColorSpace R S ⟨s,h,a⟩ c →ₗ[k] ColorSpace R S ⟨s,h,a⟩ c) := by
    apply TensorProduct.ext'
    intro x y
    simp
  rw [he]
  rfl

private theorem scalarGlobal [Fintype G] [CharZero k]
    (hG : ∀ i j, finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0)
    (hR : ∀ i, 0 < (R i).dim)
    (hS : ∀ m, m ≤ n → ∀ a b, finrank k
      ((repr (S m a)).IntertwiningMap (repr (S m b))) = if a = b then 1 else 0)
    (hPos : ∀ m, m ≤ n → ∀ a, 0 < (S m a).dim)
    (f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Λ)) :
    ∃ t : k, ∀ v, f v = t • v := by
  choose t ht using scalarOnFibers R S hG hR hS hPos f
  by_cases he : Nonempty (Color Λ.sizes n)
  · let c := Classical.choice he
    refine ⟨t c, fun v => funext (fun d => ?_)⟩
    let p := blockPerm c d (fun _ => 1)
    let g : WreathProd G n := ⟨fun _ => 1,p⟩
    have hm : move g.perm c = d := move_blockPerm _ _ _
    let w : WSpace R S Λ := wreathRep R S Λ g⁻¹ v
    have hv : wreathRep R S Λ g w = v := by simp [w, ← Module.End.mul_apply, ← map_mul]
    have e := congrArg (fun x : WSpace R S Λ => x (move g.perm c))
      (IntertwiningMap.isIntertwining _ _ f g w)
    change f (wreathRep R S Λ g w) (move g.perm c) =
      wreathOp R S Λ g (f w) (move g.perm c) at e
    rw [ht, wreathOp_apply, ht, map_smul] at e
    have ee : wreathRep R S Λ g w (move g.perm c) = fiberOp R S Λ g c (w c) :=
      wreathOp_apply R S Λ g c w
    rw [← ee, hv, hm] at e
    exact (ht d v).trans e
  · exact ⟨0, fun v => funext (fun d => (he ⟨d⟩).elim)⟩

end Blocks

private theorem size_le {r n : ℕ} {s : Fin r → ℕ} (h : natFinSum s = n) (i : Fin r) :
    s i ≤ n := by
  rw [← h, natFinSum_eq]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)

private def coloredLayout {r n : ℕ} {s : Fin r → ℕ}
    (e : (Σ i, Fin (s i)) ≃ Fin n) : Color s n :=
  ⟨fun x => (e.symm x).1, fun i => (Fintype.card_congr
    (Equiv.ofBijective (fun j : Fin (s i) => (⟨e ⟨i,j⟩, by simp⟩ :
      Fiber (fun x => (e.symm x).1) i)) ⟨
      fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (congrArg Subtype.val h))).2,
      fun ⟨x,hx⟩ => by
        obtain ⟨⟨j,y⟩, hy⟩ := e.surjective x
        change (e.symm x).1 = i at hx
        rw [← hy, e.symm_apply_apply] at hx
        change j = i at hx
        subst j
        exact ⟨y, Subtype.ext hy⟩⟩)).symm.trans (Fintype.card_fin _)⟩

private def layoutCountEquiv {r n : ℕ} (s : Fin r → ℕ) :
    ((Σ i, Fin (s i)) ≃ Fin n) ≃ (Color s n × (∀ i, Equiv.Perm (Fin (s i)))) :=
  (Equiv.ofBijective
    (fun x : Color s n × (∀ i, Equiv.Perm (Fin (s i))) =>
      (Equiv.sigmaCongrRight x.2).trans (layout x.1)) (by
    constructor
    · rintro ⟨c,p⟩ ⟨d,q⟩ hp
      have hcd : c = d := by
        apply Subtype.ext
        funext x
        obtain ⟨⟨i,j⟩,rfl⟩ := ((Equiv.sigmaCongrRight p).trans (layout c)).surjective x
        change c.val (layout c ⟨i,p i j⟩) = d.val (layout c ⟨i,p i j⟩)
        have h := congrArg (fun e : (Σ i, Fin (s i)) ≃ Fin n => e ⟨i,j⟩) hp
        change layout c ⟨i,p i j⟩ = layout d ⟨i,q i j⟩ at h
        rw [layout_color, h, layout_color]
      subst d
      congr 1
      funext i
      apply Equiv.ext
      intro j
      have h := congrArg (fun e : (Σ i, Fin (s i)) ≃ Fin n => e ⟨i,j⟩) hp
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout c).injective h)).2
    · intro e
      let c := coloredLayout e
      let a (i : Fin r) : Fin (s i) ≃ Fiber c.val i :=
        Equiv.ofBijective (fun j => ⟨e ⟨i,j⟩, by change (e.symm (e ⟨i,j⟩)).1 = i; simp⟩)
          ⟨fun j z h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective (congrArg Subtype.val h))).2,
            fun ⟨x,hx⟩ => by
              obtain ⟨⟨j,y⟩,hy⟩ := e.surjective x
              change (e.symm x).1 = i at hx
              rw [← hy, e.symm_apply_apply] at hx
              change j = i at hx
              subst j
              exact ⟨y, Subtype.ext hy⟩⟩
      refine ⟨⟨c, fun i => (a i).trans (position c i).symm⟩, ?_⟩
      apply Equiv.ext
      rintro ⟨i,j⟩
      change ((position c i) ((position c i).symm (a i j))).val = e ⟨i,j⟩
      rw [Equiv.apply_symm_apply]
      rfl)).symm

private def someLayout {r n : ℕ} {s : Fin r → ℕ} (h : natFinSum s = n) :
    (Σ i, Fin (s i)) ≃ Fin n :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_sigma, natFinSum_eq] using h)

private theorem card_color_mul {r n : ℕ} {s : Fin r → ℕ} (h : natFinSum s = n) :
    Fintype.card (Color s n) * ∏ i, (s i).factorial = n.factorial := by
  have he := Fintype.card_congr (layoutCountEquiv (n := n) s)
  have h' : (∑ i, s i) = n := (natFinSum_eq s).symm.trans h
  rw [Fintype.card_equiv (someLayout h)] at he
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_sigma, h'] using he.symm

private theorem finrank_piTensor {ι : Type} [Fintype ι] (d : ι → ℕ) :
    finrank k (⨂[k] i : ι, (Fin (d i) → k)) = ∏ i, d i := by
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct (fun i => Pi.basisFun k (Fin (d i))))]
  simp [Fintype.card_pi]

private theorem prod_color {r n : ℕ} {s : Fin r → ℕ} (c : Color s n) (d : Fin r → ℕ) :
    (∏ j, d (c.val j)) = ∏ i, d i ^ s i := by
  rw [← Fintype.prod_equiv (layout c) (fun x => d (c.val (layout c x))) (fun j => d (c.val j)) (fun _ => rfl)]
  rw [Fintype.prod_sigma]
  simp

private theorem wreath_dimension {r n : ℕ} (R : Fin r → FinRep G k)
    (S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k) (Λ : Multipartition r n) :
    finrank k (WSpace R S Λ) =
      Fintype.card (Color Λ.sizes n) *
        ∏ i, (R i).dim ^ (Λ.sizes i) * (S (Λ.sizes i) (Λ.diags i)).dim := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_tensorProduct, finrank_piTensor]
  simp_rw [prod_color (d := fun i => (R i).dim)]
  simp [Finset.prod_mul_distrib]

private abbrev Sizes (r n : ℕ) := {s : Fin r → ℕ // natFinSum s = n}

private noncomputable instance sizesFintype (r n : ℕ) : Fintype (Sizes r n) :=
  Fintype.ofInjective (fun s : Sizes r n => fun i => (⟨s.val i, Nat.lt_succ_of_le (size_le s.property i)⟩ :
    Fin (n+1))) (fun _ _ h => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun h i))))

private def multipartEquiv (r n : ℕ) :
    Multipartition r n ≃ (Σ s : Sizes r n, ∀ i, Partition (s.val i)) where
  toFun a := ⟨⟨a.sizes,a.sum_sizes⟩,a.diags⟩
  invFun a := ⟨a.1.val,a.1.property,a.2⟩
  left_inv := by rintro ⟨⟩; rfl
  right_inv := by rintro ⟨⟨⟩, _⟩; rfl

private def partitionFintype {n : ℕ}
    {S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k}
    (hS : IsCompleteIrrSym n k S) {m : ℕ} (hm : m ≤ n) : Fintype (Partition m) :=
  Fintype.ofList (Classical.choose (hS.2.2.2 m hm))
    (Classical.choose_spec (hS.2.2.2 m hm)).2.1

private theorem partition_dimension_sum {n : ℕ}
    {S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k}
    (hS : IsCompleteIrrSym n k S) {m : ℕ} (hm : m ≤ n) [Fintype (Partition m)] :
    (∑ a : Partition m, (S m a).dim * (S m a).dim) = m.factorial := by
  obtain ⟨l,hnd,hex,hs⟩ := hS.2.2.2 m hm
  have h : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hex)
  rw [← h, List.sum_toFinset _ hnd, hs, natFact_eq]

private def allColors (r n : ℕ) : (Σ s : Sizes r n, Color s.val n) ≃ (Fin n → Fin r) where
  toFun x := x.2.val
  invFun c := ⟨⟨fun i => Fintype.card (Fiber c i), by
    rw [natFinSum_eq, ← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv c), Fintype.card_fin]⟩,
      ⟨c, fun _ => rfl⟩⟩
  left_inv x := by
    obtain ⟨⟨s,h⟩,⟨c,hc⟩⟩ := x
    have he : (fun i => Fintype.card (Fiber c i)) = s := funext hc
    subst s
    rfl
  right_inv _ := rfl


private theorem square_sum {r n ordG : ℕ} (R : Fin r → FinRep G k)
    {S : ∀ m, Partition m → FinRep (Equiv.Perm (Fin m)) k}
    (hS : IsCompleteIrrSym n k S)
    (hR : natFinSum (fun i => (R i).dim * (R i).dim) = ordG)
    [Fintype (Multipartition r n)] :
    (∑ Λ : Multipartition r n, finrank k (WSpace R S Λ) * finrank k (WSpace R S Λ)) =
      ordG ^ n * n.factorial := by
  let D (i : Fin r) := (R i).dim * (R i).dim
  letI (s : Sizes r n) (i : Fin r) : Fintype (Partition (s.val i)) :=
    partitionFintype hS (size_le s.property i)
  let eqv := multipartEquiv r n
  rw [← Fintype.sum_equiv eqv.symm
    (fun x => finrank k (WSpace R S (eqv.symm x)) * finrank k (WSpace R S (eqv.symm x)))
    _ (fun _ => rfl), Fintype.sum_sigma]
  have hsum (s : Sizes r n) :
      (∑ a : ∀ i, Partition (s.val i), finrank k (WSpace R S ⟨s.val,s.property,a⟩) *
        finrank k (WSpace R S ⟨s.val,s.property,a⟩)) =
      n.factorial * (Fintype.card (Color s.val n) * ∏ i, D i ^ s.val i) := by
    let C := Fintype.card (Color s.val n)
    have he (a : ∀ i, Partition (s.val i)) :
        finrank k (WSpace R S ⟨s.val,s.property,a⟩) *
          finrank k (WSpace R S ⟨s.val,s.property,a⟩) =
        (C * C * ∏ i, D i ^ s.val i) *
          ∏ i, ((S (s.val i) (a i)).dim * (S (s.val i) (a i)).dim) := by
      simp only [wreath_dimension]
      simp only [Finset.prod_mul_distrib, D, mul_pow]
      ac_rfl
    simp_rw [he, ← Finset.mul_sum]
    have hp : (∑ a : ∀ i, Partition (s.val i),
        ∏ i, (S (s.val i) (a i)).dim * (S (s.val i) (a i)).dim) =
        ∏ i, (s.val i).factorial := by
      refine (sum_pi_prod (fun i a => (S (s.val i) a).dim * (S (s.val i) a).dim)).trans ?_
      exact Finset.prod_congr rfl (fun i _ => partition_dimension_sum hS (size_le s.property i))
    rw [hp, ← card_color_mul s.property]
    change (C * C * _) * _ = _
    ac_rfl
  change (∑ s : Sizes r n, ∑ a : ∀ i, Partition (s.val i),
    finrank k (WSpace R S ⟨s.val,s.property,a⟩) * finrank k (WSpace R S ⟨s.val,s.property,a⟩)) = _
  rw [Finset.sum_congr rfl (fun s _ => hsum s), ← Finset.mul_sum]
  have hcolor : (∑ s : Sizes r n, Fintype.card (Color s.val n) * ∏ i, D i ^ s.val i) =
      ∑ c : Fin n → Fin r, ∏ j, D (c j) := by
    rw [← Fintype.sum_equiv (allColors r n)
      (fun x => ∏ j, D (x.2.val j)) _ (fun _ => rfl), Fintype.sum_sigma]
    simp_rw [prod_color (d := D), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  rw [hcolor, sum_pi_prod (ι := Fin n) (fun _ i => D i)]
  have hD : (∑ i, D i) = ordG := (natFinSum_eq D).symm.trans hR
  simp [hD, mul_comm]


open scoped MonoidAlgebra

private theorem projection [Fintype G] [CharZero k]
    {E : Type} [AddCommGroup E] [Module k E] (ρ : Representation k G E)
    (U : Subrepresentation ρ) :
    ∃ p : ρ.IntertwiningMap ρ, (∀ v, p v ∈ U) ∧ (∀ v ∈ U, p v = v) := by
  letI : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  let A := U.asSubmodule
  obtain ⟨p,hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective A.subtype A.ker_subtype
  refine ⟨(IntertwiningMap.equivLinearMapAsModule ρ ρ).symm (A.subtype.comp p), ?_, ?_⟩
  · intro v
    exact (p (ρ.asModuleEquiv.symm v)).property
  · intro v hv
    exact congrArg Subtype.val (LinearMap.congr_fun hp (⟨v,hv⟩ : A))

private def invariantOfPred (R : FinRep G k) (P : (Fin R.dim → k) → Prop)
    (hz : P vZero) (ha : ∀ u v, P u → P v → P (vAdd u v))
    (hs : ∀ a v, P v → P (vSmul a v))
    (hg : ∀ g v, P v → P (R.act g v)) : Subrepresentation (repr R) where
  toSubmodule :=
    { carrier := {v | P v}
      zero_mem' := hz
      add_mem' := fun {u v} hu hv => ha u v hu hv
      smul_mem' := hs }
  apply_mem_toSubmodule g {v} hv := hg g v hv

private theorem scalar_irrep [Fintype G] [CharZero k] (R : FinRep G k)
    (hpos : 0 < R.dim)
    (hs : ∀ f : RepHom R R, ∃ a, ∀ v, f.toFun v = vSmul a v) :
    IsIrrep R := by
  refine ⟨hpos, fun P hz ha hm hg => ?_⟩
  obtain ⟨p,hp,hp'⟩ := projection (repr R) (invariantOfPred R P hz ha hm hg)
  obtain ⟨a,ha⟩ := hs (homOf p)
  by_cases h : a = 0
  · left
    intro v hv
    have hh : p v = a • v := ha v
    rw [h, zero_smul, hp' v hv] at hh
    exact hh
  · right
    intro v
    have hh : p (a⁻¹ • v) = a • (a⁻¹ • v) := ha _
    rw [smul_smul, mul_inv_cancel₀ h, one_smul] at hh
    rw [← hh]
    exact hp _

private theorem irrep_to_simple (R : FinRep G k) (h : IsIrrep R) :
    IsIrreducible (repr R) := by
  have hne : (⊥ : Subrepresentation (repr R)) ≠ ⊤ := by
    intro he
    let v : Fin R.dim → k := fun _ => 1
    have hv : v ∈ (⊥ : Subrepresentation (repr R)) := he ▸ (by trivial :
      v ∈ (⊤ : Subrepresentation (repr R)))
    have hz : v = 0 := hv
    exact one_ne_zero (congrFun hz ⟨0,h.1⟩)
  letI : Nontrivial (Subrepresentation (repr R)) := ⟨⊥,⊤,hne⟩
  refine ⟨fun U => ?_⟩
  obtain hz | ht := h.2 (fun v => v ∈ U) U.toSubmodule.zero_mem
    (fun _ _ hu hv => U.toSubmodule.add_mem hu hv) (fun a _ => U.toSubmodule.smul_mem a)
    (fun g _ hv => U.apply_mem_toSubmodule g hv)
  · left
    ext v
    change v ∈ U ↔ v = 0
    exact ⟨hz v, fun hv => hv.symm ▸ U.toSubmodule.zero_mem⟩
  · right
    ext v
    exact ⟨fun _ => trivial, fun _ => ht v⟩

private def isoOf {R S : FinRep G k} (f : (repr R).Equiv (repr S)) :
    RepIso R S where
  toRepHom := homOf f.toIntertwiningMap
  invFun := f.symm
  left_inv := f.left_inv
  right_inv := f.right_inv

private def isoTo {R S : FinRep G k} (f : RepIso R S) :
    (repr R).Equiv (repr S) :=
  (homTo f.toRepHom).ofBijective
    ⟨(show LeftInverse f.invFun f.toFun from f.left_inv).injective,
      (show RightInverse f.invFun f.toFun from f.right_inv).surjective⟩

private def piRepresentation {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (ρ : ∀ i, Representation k G (E i)) : Representation k G (∀ i, E i) where
  toFun g := LinearMap.pi (fun i => ρ i g ∘ₗ LinearMap.proj i)
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [Module.End.mul_apply]

private def piProjection {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (ρ : ∀ i, Representation k G (E i)) (i : ι) :
    (piRepresentation ρ).IntertwiningMap (ρ i) :=
  ⟨LinearMap.proj i, fun _ => rfl⟩

private def piInjection {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (ρ : ∀ i, Representation k G (E i)) (i : ι) :
    (ρ i).IntertwiningMap (piRepresentation ρ) where
  toLinearMap := LinearMap.single k E i
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    funext j
    by_cases h : j = i
    · subst j; simp [piRepresentation]
    · simp [piRepresentation, Pi.single_apply, h, Ne.symm h]

private theorem complete_family [Fintype G] [CharZero k]
    {ι : Type} [Fintype ι] (V : ι → FinRep G k)
    (hi : ∀ i, IsIrrep (V i))
    (hs : ∀ i (f : RepHom (V i) (V i)), ∃ a, ∀ v, f.toFun v = vSmul a v)
    (hz : ∀ i j, i ≠ j → ∀ (f : RepHom (V i) (V j)) v, f.toFun v = vZero)
    (hd : (∑ i, (V i).dim * (V i).dim) = Fintype.card G)
    (M : FinRep G k) (hM : IsIrrep M) :
    ∃! i, Nonempty (RepIso (V i) M) := by
  let I := Σ i, Fin (V i).dim
  let E (i : I) := Fin (V i.1).dim → k
  let τ (i : I) : Representation k G (E i) := repr (V i.1)
  letI : DecidableEq I := Classical.decEq I
  let ρ := piRepresentation τ
  let v : ∀ i : I, E i := fun i => Pi.single i.2 1
  let F := (leftRegularMapEquiv ρ).symm v
  have hF : F (MonoidAlgebra.single 1 1) = v := by
    simp [F, leftRegularMapEquiv_symm_single]
  obtain ⟨p,hp,hp'⟩ := projection ρ F.range
  let q : ρ.IntertwiningMap ρ := 1 - p
  have hq : q v = 0 := by
    have hv : v ∈ F.range := ⟨MonoidAlgebra.single 1 1,hF⟩
    change v - p v = 0
    rw [hp' v hv, sub_self]
  let c (i j : I) : (τ j).IntertwiningMap (τ i) :=
    (piProjection τ i).comp (q.comp (piInjection τ j))
  have hcomponent (i j : I) (x : E j) :
      c i j x = q (Pi.single j x) i := by
    simp only [c, IntertwiningMap.comp_apply, piProjection, IntertwiningMap.coe_mk,
      LinearMap.proj_apply, piInjection]
    change q (LinearMap.single k E j x) i = _
    apply congrArg (fun w : ∀ l : I, E l => q w i)
    funext l
    by_cases he : l = j
    · subst l; simp
    · simp [LinearMap.single_apply, Pi.single_apply, he, Ne.symm he]
  have hz' (i j : I) : c i j = 0 := by
    obtain ⟨a,x⟩ := i
    obtain ⟨b,y⟩ := j
    by_cases h : b = a
    · subst b
      obtain ⟨t,ht⟩ := hs a (homOf (c ⟨a,x⟩ ⟨a,y⟩))
      have hsum : q v ⟨a,x⟩ = ∑ j, c ⟨a,x⟩ j (v j) := by
        conv_lhs => rw [← sum_single v]
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl (fun j _ => (hcomponent _ j _).symm)
      have hone : (∑ j : I, c ⟨a,x⟩ j (v j) y) = c ⟨a,x⟩ ⟨a,y⟩ (v ⟨a,y⟩) y := by
        refine Finset.sum_eq_single (s := Finset.univ) (f := fun j : I => c ⟨a,x⟩ j (v j) y) ⟨a,y⟩ ?_ ?_
        · rintro ⟨b,z⟩ _ hzj
          by_cases hb : b = a
          · subst b
            obtain ⟨t',ht'⟩ := hs a (homOf (c ⟨a,x⟩ ⟨a,z⟩))
            have hzy : y ≠ z := fun e => hzj (by rw [e])
            change (homOf (c ⟨a,x⟩ ⟨a,z⟩)).toFun (v ⟨a,z⟩) y = 0
            rw [ht']
            simp [vSmul, v, Pi.single_apply, hzy, Ne.symm hzy]
          · exact congrFun (hz b a hb (homOf (c ⟨a,x⟩ ⟨b,z⟩)) _) y
        · simp
      have hzero : c ⟨a,x⟩ ⟨a,y⟩ (v ⟨a,y⟩) y = 0 := by
        rw [← hone]
        rw [hq] at hsum
        have e := (congrFun hsum y).symm
        change (∑ j : I, (c ⟨a,x⟩ j (v j) : Fin (V a).dim → k)) y = 0 at e
        rwa [Finset.sum_apply] at e
      have ht0 : t = 0 := by
        change (homOf (c ⟨a,x⟩ ⟨a,y⟩)).toFun (v ⟨a,y⟩) y = 0 at hzero
        simpa [ht, v, vSmul] using hzero
      apply IntertwiningMap.toFun_injective
      funext w
      change (homOf (c ⟨a,x⟩ ⟨a,y⟩)).toFun w = vZero
      rw [ht w, ht0]
      funext l
      exact zero_mul (w l)
    · apply IntertwiningMap.toFun_injective
      funext w
      exact hz b a h (homOf (c ⟨a,x⟩ ⟨b,y⟩)) w
  have hq0 (w : ∀ i : I, E i) : q w = 0 := by
    funext i
    conv_lhs => rw [← sum_single w]
    rw [map_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [← hcomponent, hz']
    rfl
  have hsurj : Surjective F := by
    intro w
    have h : w - p w = 0 := hq0 w
    exact (show w ∈ F.range by rw [sub_eq_zero.mp h]; exact hp w)
  have hdim : finrank k (MonoidAlgebra k G) = finrank k (∀ i : I, E i) := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G k), Module.finrank_pi_fintype,
      Fintype.sum_sigma, ← hd]
    simp [I, E, Module.finrank_pi_fintype, CommSemiring.finrank_self, mul_comm]
  have hbij : Bijective F :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
  let u : Fin M.dim → k := fun _ => 1
  let H := (leftRegularMapEquiv (repr M)).symm u
  let B := H.comp (F.ofBijective hbij).symm.toIntertwiningMap
  have hB : B v = u := by
    rw [← hF, IntertwiningMap.comp_apply]
    change H ((F.ofBijective hbij).symm ((F.ofBijective hbij) _)) = _
    rw [Representation.Equiv.symm_apply_apply]
    simp [H, leftRegularMapEquiv_symm_single]
  have he : ∃ j : I, B.comp (piInjection τ j) ≠ 0 := by
    by_contra! hc
    have hzero : B v = 0 := by
      conv_lhs => rw [← sum_single v]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hh := congrArg (fun f : (τ j).IntertwiningMap (repr M) => f (v j)) (hc j)
      simpa [IntertwiningMap.comp_apply, piInjection, LinearMap.single_apply] using hh
    exact one_ne_zero (congrFun (hB.symm.trans hzero) ⟨0,hM.1⟩)
  obtain ⟨⟨i,j⟩,hj⟩ := he
  letI : IsIrreducible (repr (V i)) := irrep_to_simple _ (hi i)
  letI : IsIrreducible (repr M) := irrep_to_simple _ hM
  let f : (repr (V i)).IntertwiningMap (repr M) := B.comp (piInjection τ ⟨i,j⟩)
  let e := f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hj)
  refine ⟨i, ⟨isoOf e⟩, fun j ⟨e'⟩ => ?_⟩
  by_contra hji
  let p := e.symm.toIntertwiningMap.comp (isoTo e').toIntertwiningMap
  have h := hz j i hji (homOf p) (fun _ => 1)
  have hinj : Injective p := e.symm.injective.comp (isoTo e').injective
  have h0 : p (fun _ => 1) = p 0 := h.trans (map_zero p).symm
  exact one_ne_zero (congrFun (hinj h0) ⟨0,(hi j).1⟩)

private def coordinateIso {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (ρ : Representation k G E) : ρ.Equiv (repr (toFinRep ρ)) :=
  Representation.Equiv.mk coordinate (by
    intro g
    apply LinearMap.ext
    intro v
    change coordinate (ρ g v) = coordinate (ρ g (coordinate.symm (coordinate v)))
    rw [LinearEquiv.symm_apply_apply])

private def wreathEquiv (G : Type) (n : ℕ) :
    WreathProd G n ≃ ((Fin n → G) × Equiv.Perm (Fin n)) where
  toFun x := (x.vec,x.perm)
  invFun x := ⟨x.1,x.2⟩
  left_inv := by rintro ⟨⟩; rfl
  right_inv := by rintro ⟨⟩; rfl


end
end WreathProof

open WreathProof Module Representation in
theorem OMA.solution : type_of% @OMA.S_mo_138054.main := by
  classical
  intro G _ ordG enumG hinj hsur n k _ hk r R hR S hS
  letI : CharZero k := charZero_of_inj_zero hk
  let eG : Fin ordG ≃ G := Equiv.ofBijective enumG ⟨hinj,hsur⟩
  letI : Fintype G := Fintype.ofEquiv (Fin ordG) eG
  have hGc : Fintype.card G = ordG := (Fintype.card_congr eG).symm.trans (Fintype.card_fin _)
  letI : Fintype (WreathProd G n) := Fintype.ofEquiv _ (wreathEquiv G n).symm
  have hcard : Fintype.card (WreathProd G n) = ordG ^ n * n.factorial := by
    rw [Fintype.card_congr (wreathEquiv G n)]
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, hGc]
  letI (s : Sizes r n) (i : Fin r) : Fintype (Partition (s.val i)) :=
    partitionFintype hS (size_le s.property i)
  letI : Fintype (Multipartition r n) := Fintype.ofEquiv _ (multipartEquiv r n).symm
  have hG (i j : Fin r) : finrank k ((repr (R i)).IntertwiningMap (repr (R j))) =
      if i = j then 1 else 0 :=
    splitRank R (fun i => (hR.1 i).1) hR.2.1 hR.2.2.1 i j
  have hSym (m : ℕ) (hm : m ≤ n) (a b : Partition m) :
      finrank k ((repr (S m a)).IntertwiningMap (repr (S m b))) = if a = b then 1 else 0 :=
    splitRank (S m) (fun a => (hS.1 m hm a).1) (hS.2.1 m hm) (hS.2.2.1 m hm) a b
  let V (Λ : Multipartition r n) := toFinRep (G := WreathProd G n) (k := k) (E := WSpace R S Λ) (wreathRep R S Λ)
  have hscalar (Λ : Multipartition r n) (f : RepHom (V Λ) (V Λ)) :
      ∃ t : k, ∀ v, f.toFun v = vSmul t v := by
    let e := coordinateIso (G := WreathProd G n) (k := k) (E := WSpace R S Λ) (wreathRep R S Λ)
    let F := e.symm.toIntertwiningMap.comp ((homTo f).comp e.toIntertwiningMap)
    obtain ⟨t,ht⟩ := scalarGlobal R S hG (fun i => (hR.1 i).1) hSym
      (fun m hm a => (hS.1 m hm a).1) F
    refine ⟨t, fun v => ?_⟩
    have hh := congrArg e (ht (e.symm v))
    change e (e.symm (f.toFun (e (e.symm v)))) = e (t • e.symm v) at hh
    change f.toFun v = t • v
    simpa [Representation.Equiv.apply_symm_apply] using hh
  have hzero (Λ Μ : Multipartition r n) (h : Λ ≠ Μ)
      (f : RepHom (V Λ) (V Μ)) (v : Fin (V Λ).dim → k) : f.toFun v = vZero := by
    let e := coordinateIso (G := WreathProd G n) (k := k) (E := WSpace R S Λ) (wreathRep R S Λ)
    let e' := coordinateIso (G := WreathProd G n) (k := k) (E := WSpace R S Μ) (wreathRep R S Μ)
    let F := e'.symm.toIntertwiningMap.comp ((homTo f).comp e.toIntertwiningMap)
    have hh := offdiag R S hG (fun i => (hR.1 i).1) hSym h F
    have hv := congrArg (fun f : (wreathRep R S Λ).IntertwiningMap (wreathRep R S Μ) =>
      e' (f (e.symm v))) hh
    change e' (e'.symm (f.toFun (e (e.symm v)))) = e' 0 at hv
    change f.toFun v = 0
    simpa [Representation.Equiv.apply_symm_apply] using hv
  have hirr (Λ : Multipartition r n) : IsIrrep (V Λ) := by
    apply scalar_irrep (V Λ) _ (hscalar Λ)
    change 0 < finrank k (WSpace R S Λ)
    rw [wreath_dimension]
    have hnon : Nonempty (Color Λ.sizes n) := ⟨coloredLayout (someLayout Λ.sum_sizes)⟩
    exact Nat.mul_pos Fintype.card_pos (Finset.prod_pos (fun i _ =>
      Nat.mul_pos (pow_pos (hR.1 i).1 _) (hS.1 _ (size_le Λ.sum_sizes i) _).1))
  have hsum : (∑ Λ, (V Λ).dim * (V Λ).dim) = ordG ^ n * n.factorial :=
    square_sum R hS hR.2.2.2
  refine ⟨V, ?_, hirr, hscalar, hzero, ?_, ?_⟩
  · intro Λ
    change finrank k (WSpace R S Λ) * _ = _
    rw [wreath_dimension, natFinProd_eq, natFinProd_eq, natFact_eq]
    simp_rw [natFact_eq]
    rw [← card_color_mul Λ.sum_sizes]
    ac_rfl
  · let L : List (Multipartition r n) := Finset.univ.toList
    refine ⟨L, Finset.nodup_toList _, fun Λ => by simp [L], ?_⟩
    rw [← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset (Multipartition r n)))]
    simpa [L, natFact_eq] using hsum
  · intro M hM
    exact complete_family V hirr hscalar hzero (hsum.trans hcard.symm) M hM
