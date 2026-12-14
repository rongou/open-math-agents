import OMAStatements.S_mo_416674

open TensorProduct

noncomputable section
namespace OMA.Tor

abbrev k := ZMod 3
abbrev F := GaloisField 3 4
abbrev V := Fin 4 → ℤ
abbrev B := AddMonoidAlgebra F V

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fintype F := Fintype.ofFinite F

/-- the matrix M -/
def Mh : V →+ V where
  toFun v := ![v 0 + 2 * v 1 + v 2, -v 0 - v 1 - v 2 - v 3, v 2 + 2 * v 3, -v 3]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring

lemma Mh_apply (v : V) : Mh v = ![v 0 + 2 * v 1 + v 2, -v 0 - v 1 - v 2 - v 3, v 2 + 2 * v 3, -v 3] := rfl

lemma Mh_four (v : V) : Mh (Mh (Mh (Mh v))) = v := by
  funext i; fin_cases i <;> simp [Mh_apply] <;> ring

def frob : F →+* F := frobenius F 3

lemma card_F : Fintype.card F = 3 ^ 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 3 4 (by norm_num)

lemma frob_apply (x : F) : frob x = x ^ 3 := rfl

lemma frob_four (x : F) : frob (frob (frob (frob x))) = x := by
  simp only [frob_apply, ← pow_mul]
  have := FiniteField.pow_card x
  rw [card_F] at this
  norm_num at this ⊢; exact this

lemma frob_algebraMap (r : k) : frob (algebraMap k F r) = algebraMap k F r := by
  rw [frob_apply, ← map_pow, ZMod.pow_card]

def Φ : B →+* B := (AddMonoidAlgebra.mapDomainRingHom F Mh).comp (AddMonoidAlgebra.mapRingHom V frob)

lemma Φ_single (v : V) (x : F) : Φ (AddMonoidAlgebra.single v x) = AddMonoidAlgebra.single (Mh v) (frob x) := by
  simp [Φ, AddMonoidAlgebra.mapRingHom_single]


lemma Φ_four (g : B) : Φ (Φ (Φ (Φ g))) = g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single v x => simp only [Φ_single, Mh_four, frob_four]

lemma Φ_smul (x : F) (g : B) : Φ (x • g) = frob x • Φ g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [smul_add, map_add, hf, hg]
  | single v y => simp only [AddMonoidAlgebra.smul_single, smul_eq_mul, Φ_single, map_mul]

lemma Φ_algebraMap (r : k) : Φ (algebraMap k B r) = algebraMap k B r := by
  simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Φ_single, map_zero, frob_algebraMap]

/-- the fixed subalgebra -/
def A : Subalgebra k B where
  carrier := {f | Φ f = f}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := Φ_algebraMap r

lemma mem_A {f : B} : f ∈ A ↔ Φ f = f := Iff.rfl

def fr (j : ℕ) (x : F) : F := x ^ (3 ^ j)

lemma fr_mul (j : ℕ) (x y : F) : fr j (x * y) = fr j x * fr j y := by simp [fr, mul_pow]

lemma frob_iter (j : ℕ) (x : F) : (⇑frob)^[j] x = fr j x := by
  induction j generalizing x with
  | zero => simp [fr]
  | succ n ih => rw [Function.iterate_succ_apply', ih, frob_apply, fr, fr, ← pow_mul, pow_succ]

lemma finrank_F : Module.finrank k F = 4 := GaloisField.finrank 3 (by norm_num)

lemma trace_eq (x : F) : algebraMap k F (Algebra.trace k F x) = ∑ j : Fin 4, fr j x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, finrank_F, Finset.sum_range (fun j => x ^ (Nat.card k ^ j))]
  simp [fr]

def α : Module.Basis (Fin 4) k F := Module.finBasisOfFinrankEq k F finrank_F
def β : Module.Basis (Fin 4) k F :=
  (Algebra.traceForm k F).dualBasis (traceForm_nondegenerate k F) α

lemma trace_βα (i j : Fin 4) : Algebra.trace k F (β i * α j) = if j = i then 1 else 0 := by
  have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k F) α i j
  rw [Algebra.traceForm_apply] at this; exact this

def Xm : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => fr j (α i)
def Ym : Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j => fr j (β i)

/-- D1: ∑_i fr j (β i) * fr j' (α i) = δ -/
lemma dual_id (j j' : Fin 4) : ∑ i : Fin 4, fr j (β i) * fr j' (α i) = if j = j' then 1 else 0 := by
  have h1 : Xm * Ym.transpose = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Xm, Ym, Matrix.transpose_apply, Matrix.of_apply]
    simp_rw [← fr_mul]
    rw [← trace_eq, mul_comm, trace_βα]
    split_ifs <;> simp_all [eq_comm]
  have h2 : Ym.transpose * Xm = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
  have := congrFun (congrFun h2 j) j'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  simpa only [Xm, Ym, Matrix.transpose_apply, Matrix.of_apply] using this

lemma frob_sum (y : F) :
    y + frob y + frob (frob y) + frob (frob (frob y)) = algebraMap k F (Algebra.trace k F y) := by
  rw [trace_eq, Fin.sum_univ_four]
  simp only [fr, frob_apply, ← pow_mul]
  norm_num

def τ (g : B) : B := g + Φ g + Φ (Φ g) + Φ (Φ (Φ g))

lemma τ_mem (g : B) : τ g ∈ A := by
  rw [mem_A, τ]; simp only [map_add, Φ_four]; abel

def τA (g : B) : A := ⟨τ g, τ_mem g⟩

lemma τ_smul_A (y : F) (a : A) : τ (y • (a : B)) = (Algebra.trace k F y) • (a : B) := by
  have ha : Φ (a : B) = a := a.2
  simp only [τ, Φ_smul, ha]
  rw [← add_smul, ← add_smul, ← add_smul, frob_sum, algebraMap_smul]

lemma τA_smul_A (y : F) (a : A) : τA (y • (a : B)) = (Algebra.trace k F y) • a := by
  apply Subtype.ext; exact τ_smul_A y a

lemma β_expand (x : F) : ∑ i : Fin 4, (Algebra.trace k F (α i * x)) • β i = x := by
  conv_rhs => rw [← β.sum_repr x]
  apply Finset.sum_congr rfl; intro i _
  rw [β, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm]

lemma dual_sum (j' : Fin 4) (c : F → F) (hc : ∀ x, c x = fr j' x) :
    ∑ i : Fin 4, β i * c (α i) = if (0 : Fin 4) = j' then 1 else 0 := by
  rw [← dual_id 0 j']; apply Finset.sum_congr rfl; intro i _; simp [fr, hc]

lemma frob1 (x : F) : frob x = fr 1 x := by simp [fr, frob_apply]
lemma frob2 (x : F) : frob (frob x) = fr 2 x := by simp [fr, frob_apply, ← pow_mul]
lemma frob3 (x : F) : frob (frob (frob x)) = fr 3 x := by simp [fr, frob_apply, ← pow_mul]

lemma surj_id (g : B) : ∑ i : Fin 4, β i • τ (α i • g) = g := by
  simp only [τ, Φ_smul, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  have h0 : ∑ i : Fin 4, β i * α i = 1 := by
    have := dual_id 0 0; simpa [fr] using this
  have h1 : ∑ i : Fin 4, β i * frob (α i) = 0 := by
    have := dual_id 0 1; simp only [frob1]; simpa [fr] using this
  have h2 : ∑ i : Fin 4, β i * frob (frob (α i)) = 0 := by
    have := dual_id 0 2; simp only [frob2]; simpa [fr] using this
  have h3 : ∑ i : Fin 4, β i * frob (frob (frob (α i))) = 0 := by
    have := dual_id 0 3; simp only [frob3]; simpa [fr] using this
  rw [h0, h1, h2, h3]; simp

def ν (g : B) : F ⊗[k] A := ∑ i : Fin 4, β i ⊗ₜ τA (α i • g)

lemma τA_add (g h : B) : τA (g + h) = τA g + τA h :=
  Subtype.ext (by simp only [τA, τ, map_add, Subalgebra.coe_add]; abel)

lemma τA_zero : τA 0 = 0 := Subtype.ext (by simp [τA, τ])

lemma ν_add (g h : B) : ν (g + h) = ν g + ν h := by
  simp only [ν, smul_add, τA_add, tmul_add, Finset.sum_add_distrib]

lemma ν_smul_A (x : F) (a : A) : ν (x • (a : B)) = x ⊗ₜ a := by
  simp only [ν, smul_smul, τA_smul_A, tmul_smul, smul_tmul']
  rw [← sum_tmul, β_expand]

def Jh : A →ₐ[k] B := A.val

def μF : F ⊗[k] A →ₐ[F] B :=
  Algebra.TensorProduct.lift (Algebra.ofId F B) Jh (fun _ _ => Commute.all _ _)

lemma μF_tmul (x : F) (a : A) : μF (x ⊗ₜ a) = x • (a : B) := by
  simp [μF, Algebra.TensorProduct.lift_tmul, Jh, Algebra.smul_def]

lemma ν_μF (t : F ⊗[k] A) : ν (μF t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp [ν, τA_zero]
  | tmul x a => rw [μF_tmul, ν_smul_A]
  | add s t hs ht => rw [map_add, ν_add, hs, ht]

lemma μF_ν (g : B) : μF (ν g) = g := by
  simp only [ν, map_sum, μF_tmul]
  exact surj_id g

lemma μF_bij : Function.Bijective μF :=
  ⟨Function.LeftInverse.injective ν_μF, Function.RightInverse.surjective μF_ν⟩

section prodalg
variable {P Q : Type} [AddCommGroup P] [AddCommGroup Q]

abbrev inlk : AddMonoidAlgebra F P →ₐ[k] AddMonoidAlgebra F (P × Q) :=
  AddMonoidAlgebra.mapDomainAlgHom k F (AddMonoidHom.inl P Q)
abbrev inrk : AddMonoidAlgebra F Q →ₐ[k] AddMonoidAlgebra F (P × Q) :=
  AddMonoidAlgebra.mapDomainAlgHom k F (AddMonoidHom.inr P Q)

lemma inl_inr_single (p : P) (q : Q) (x y : F) :
    inlk (Q := Q) (AddMonoidAlgebra.single p x) * inrk (P := P) (AddMonoidAlgebra.single q y)
      = AddMonoidAlgebra.single (p, q) (x * y) := by
  simp [AddMonoidAlgebra.single_mul_single]

lemma tensorEquiv_tmul' (x : AddMonoidAlgebra F P) (y : AddMonoidAlgebra F Q) :
    AddMonoidAlgebra.tensorEquiv F (x ⊗ₜ y) = inlk x * inrk y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_tmul, map_add, ha, hb, map_add, add_mul]
  | single p x =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [tmul_add, map_add, ha, hb, map_add, mul_add]
    | single q y => rw [AddMonoidAlgebra.tensorEquiv_single_tmul_single, inl_inr_single]

lemma li_prod {ι κ : Type} (u : ι → AddMonoidAlgebra F P) (w : κ → AddMonoidAlgebra F Q)
    (hu : LinearIndependent F u) (hw : LinearIndependent F w) :
    LinearIndependent F (fun i : ι × κ => inlk (u i.1) * inrk (w i.2)) := by
  have := (hu.tmul_of_isDomain hw).map' (AddMonoidAlgebra.tensorEquiv F (M := P) (N := Q)).toLinearMap
    (LinearEquiv.ker _)
  have heq : (fun i : ι × κ => inlk (u i.1) * inrk (w i.2)) =
      ⇑(AddMonoidAlgebra.tensorEquiv F (M := P) (N := Q)).toLinearMap ∘ (fun i : ι × κ => u i.1 ⊗ₜ[F] w i.2) := by
    funext i; simp only [Function.comp_apply, LinearEquiv.coe_coe, tensorEquiv_tmul']
  rw [heq]; exact this

end prodalg

lemma inj_of_basis {ι M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (b : Module.Basis ι k M) (f : M →ₗ[k] N) (h : LinearIndependent k (f ∘ b)) :
    Function.Injective f := by
  intro x y hxy
  rw [← b.linearCombination_repr x, ← b.linearCombination_repr y,
    Finsupp.apply_linearCombination, Finsupp.apply_linearCombination] at hxy
  exact b.repr.injective (h hxy)

abbrev ιA := Module.Basis.ofVectorSpaceIndex k A
def bA : Module.Basis ιA k A := Module.Basis.ofVectorSpace k A

lemma li_u : LinearIndependent F (fun m => ((bA m : A) : B)) := by
  have := (Algebra.TensorProduct.basis F bA).linearIndependent.map' μF.toLinearMap
    (LinearMap.ker_eq_bot.mpr μF_bij.1)
  have heq : (fun m => ((bA m : A) : B)) = ⇑μF.toLinearMap ∘ ⇑(Algebra.TensorProduct.basis F bA) := by
    funext m; simp only [Function.comp_apply, Algebra.TensorProduct.basis_apply, AlgHom.toLinearMap_apply, μF_tmul, one_smul]
  rw [heq]; exact this

def J2 : A ⊗[k] A →ₐ[k] AddMonoidAlgebra F (V × V) :=
  Algebra.TensorProduct.lift (inlk.comp Jh) (inrk.comp Jh) (fun _ _ => Commute.all _ _)

lemma J2_tmul (a b : A) : J2 (a ⊗ₜ b) = inlk (a : B) * inrk (b : B) := by
  rw [J2, Algebra.TensorProduct.lift_tmul]; rfl

lemma li_w : LinearIndependent F (fun i : ιA × ιA => J2 (bA i.1 ⊗ₜ bA i.2)) := by
  have heq : (fun i : ιA × ιA => J2 (bA i.1 ⊗ₜ bA i.2)) =
      (fun i : ιA × ιA => inlk (Q := V) ((bA i.1 : A) : B) * inrk (P := V) ((bA i.2 : A) : B)) := by
    funext i; rw [J2_tmul]
  rw [heq]
  exact li_prod (P := V) (Q := V) (fun m => ((bA m : A) : B)) (fun m => ((bA m : A) : B)) li_u li_u

lemma J2_inj : Function.Injective J2 := by
  apply inj_of_basis (bA.tensorProduct bA) J2.toLinearMap
  have := li_w.restrict_scalars' (R := k)
  have heq : ⇑J2.toLinearMap ∘ ⇑(bA.tensorProduct bA) = (fun i : ιA × ιA => J2 (bA i.1 ⊗ₜ bA i.2)) := by
    funext i; rcases i with ⟨m, n⟩
    simp only [Function.comp_apply, Module.Basis.tensorProduct_apply, AlgHom.toLinearMap_apply]
  rw [heq]; exact this

def J3 : A ⊗[k] (A ⊗[k] A) →ₐ[k] AddMonoidAlgebra F (V × (V × V)) :=
  Algebra.TensorProduct.lift (inlk.comp Jh) (inrk.comp J2) (fun _ _ => Commute.all _ _)

lemma J3_tmul (a : A) (t : A ⊗[k] A) : J3 (a ⊗ₜ t) = inlk (a : B) * inrk (J2 t) := by
  rw [J3, Algebra.TensorProduct.lift_tmul]; rfl

lemma J3_inj : Function.Injective J3 := by
  apply inj_of_basis (bA.tensorProduct (bA.tensorProduct bA)) J3.toLinearMap
  have := (li_prod _ _ li_u li_w).restrict_scalars' (R := k)
  have heq : ⇑J3.toLinearMap ∘ ⇑(bA.tensorProduct (bA.tensorProduct bA)) = (fun i : ιA × (ιA × ιA) =>
      inlk ((bA i.1 : A) : B) * inrk (J2 (bA i.2.1 ⊗ₜ bA i.2.2))) := by
    funext i; rcases i with ⟨m, n, l⟩
    simp only [Function.comp_apply, Module.Basis.tensorProduct_apply, AlgHom.toLinearMap_apply, J3_tmul]
  rw [heq]; exact this

lemma Φ_iter_single (j : ℕ) (v : V) (x : F) :
    (⇑Φ)^[j] (AddMonoidAlgebra.single v x) = AddMonoidAlgebra.single ((⇑Mh)^[j] v) (fr j x) := by
  induction j with
  | zero => simp [fr]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Φ_single, Function.iterate_succ_apply', frob_apply, fr, fr,
      ← pow_mul, pow_succ]

lemma τ_sum (g : B) : τ g = ∑ j : Fin 4, (⇑Φ)^[j] g := by
  rw [Fin.sum_univ_four]; rfl

lemma single_sum' {ι P : Type} [AddCommGroup P] (s : Finset ι) (p : P) (c : ι → F) :
    ∑ i ∈ s, AddMonoidAlgebra.single p (c i) = AddMonoidAlgebra.single p (∑ i ∈ s, c i) :=
  (map_sum (AddMonoidAlgebra.singleAddHom p) c s).symm

abbrev diagk : B →ₐ[k] AddMonoidAlgebra F (V × V) :=
  AddMonoidAlgebra.mapDomainAlgHom k F ((AddMonoidHom.id V).prod (AddMonoidHom.id V))

lemma diagk_single (v : V) (x : F) : diagk (AddMonoidAlgebra.single v x) = AddMonoidAlgebra.single (v, v) x := by
  simp

lemma diag_τ_single (v : V) (x : F) :
    diagk (τ (AddMonoidAlgebra.single v x)) =
      J2 (∑ i : Fin 4, τA (AddMonoidAlgebra.single v (α i * x)) ⊗ₜ τA (AddMonoidAlgebra.single v (β i))) := by
  rw [map_sum]
  simp only [J2_tmul, τA, τ_sum, map_sum, Φ_iter_single, Finset.sum_mul_sum, inl_inr_single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · rw [single_sum']
    rw [diagk_single]
    congr 1
    have := dual_id j j
    simp only [if_true] at this
    calc fr j x = fr j x * ∑ i : Fin 4, fr j (β i) * fr j (α i) := by rw [this, mul_one]
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [fr_mul]; ring
  · intro l _ hl
    rw [single_sum']
    have := dual_id l j
    rw [if_neg hl] at this
    have h0 : ∑ i : Fin 4, fr j (α i * x) * fr l (β i) = 0 := by
      calc _ = fr j x * ∑ i : Fin 4, fr l (β i) * fr j (α i) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [fr_mul]; ring
        _ = 0 := by rw [this, mul_zero]
    rw [h0]; simp
  · simp

/-! ## Hopf structure on A -/

lemma four_eq_one : (4 : F) = 1 := by
  have h : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  linear_combination h

lemma add4 (b : B) : b + b + b + b = b := by
  have : b + b + b + b = (4 : F) • b := by
    rw [show (4 : F) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
  rw [this, four_eq_one, one_smul]

lemma τ_of_mem {a : B} (ha : a ∈ A) : τ a = a := by
  have h : Φ a = a := ha
  rw [τ, h, h, h]; exact add4 a

lemma τ_add (f g : B) : τ (f + g) = τ f + τ g := by simp only [τ, map_add]; abel

lemma diag_τ_mem (g : B) : diagk (τ g) ∈ J2.range := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp [τ]
  | add f g hf hg => rw [τ_add, map_add]; exact add_mem hf hg
  | single v x => rw [diag_τ_single]; exact ⟨_, rfl⟩

lemma diag_mem (a : A) : (diagk.comp A.val) a ∈ J2.range := by
  show diagk (a : B) ∈ J2.range
  rw [← τ_of_mem a.2]; exact diag_τ_mem _

def e2 : A ⊗[k] A ≃ₐ[k] J2.range := AlgEquiv.ofInjective J2 J2_inj

def comulA : A →ₐ[k] A ⊗[k] A :=
  (e2.symm : J2.range →ₐ[k] A ⊗[k] A).comp ((diagk.comp A.val).codRestrict J2.range diag_mem)

lemma J2_comulA (a : A) : J2 (comulA a) = diagk (a : B) := by
  rw [← AlgEquiv.ofInjective_apply J2 J2_inj]
  show ((e2 (e2.symm _)) : AddMonoidAlgebra F (V × V)) = _
  rw [AlgEquiv.apply_symm_apply]; rfl

section desc
variable (χ : B →ₐ[k] F) (hχ : ∀ b, χ (Φ b) = frob (χ b))
include hχ

lemma desc_spec (a : A) : algebraMap k F (Algebra.trace k F (χ a)) = χ a := by
  have ha : Φ (a : B) = a := a.2
  have h' : frob (χ a) = χ a := by rw [← hχ, ha]
  rw [← frob_sum, h', h', h']
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  linear_combination (χ a) * h3

def descend : A →ₐ[k] k where
  toFun a := Algebra.trace k F (χ a)
  map_one' := (algebraMap k F).injective (by rw [desc_spec χ hχ]; simp)
  map_mul' a b := (algebraMap k F).injective (by
    rw [map_mul, desc_spec χ hχ, desc_spec χ hχ, desc_spec χ hχ]; simp)
  map_zero' := (algebraMap k F).injective (by rw [desc_spec χ hχ]; simp)
  map_add' a b := (algebraMap k F).injective (by
    rw [map_add, desc_spec χ hχ, desc_spec χ hχ, desc_spec χ hχ]; simp)
  commutes' r := (algebraMap k F).injective (by
    rw [desc_spec χ hχ]; exact χ.commutes r)

lemma descend_spec (a : A) : algebraMap k F (descend χ hχ a) = χ a := desc_spec χ hχ a

end desc

def εB : B →ₐ[k] F := ((AddMonoidAlgebra.lift F F V) 1).restrictScalars k

lemma εB_single (v : V) (x : F) : εB (AddMonoidAlgebra.single v x) = x := by
  simp [εB]

lemma εB_Φ (b : B) : εB (Φ b) = frob (εB b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single v x => rw [Φ_single, εB_single, εB_single]

def counitA : A →ₐ[k] k := descend εB εB_Φ

lemma counitA_spec (a : A) : algebraMap k F (counitA a) = εB a := descend_spec εB εB_Φ a

lemma algHom_ext_single {P C : Type} [AddCommGroup P] [Semiring C] [Algebra k C]
    {f g : AddMonoidAlgebra F P →ₐ[k] C}
    (h : ∀ p x, f (AddMonoidAlgebra.single p x) = g (AddMonoidAlgebra.single p x)) : f = g := by
  refine AlgHom.ext fun y => ?_
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single p x => exact h p x

abbrev mdk {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (f : P →+ Q) :
    AddMonoidAlgebra F P →ₐ[k] AddMonoidAlgebra F Q := AddMonoidAlgebra.mapDomainAlgHom k F f

lemma mdk_single {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (f : P →+ Q) (p : P) (x : F) :
    mdk f (AddMonoidAlgebra.single p x) = AddMonoidAlgebra.single (f p) x := by simp

lemma mdk_comp {P Q S : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup S]
    (f : P →+ Q) (g : Q →+ S) (y : AddMonoidAlgebra F P) : mdk g (mdk f y) = mdk (g.comp f) y := by
  have : (mdk g).comp (mdk f) = mdk (g.comp f) := algHom_ext_single (fun p x => by simp)
  exact congrArg (fun φ => φ y) this

lemma mdk_zero (y : B) : mdk (0 : V →+ V) y = algebraMap F B (εB y) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single p x => rw [mdk_single, εB_single]; simp [AddMonoidAlgebra.coe_algebraMap]

lemma mdk_zero_A (a : A) : mdk (0 : V →+ V) (a : B) = algebraMap k B (counitA a) := by
  rw [mdk_zero, ← counitA_spec, ← IsScalarTower.algebraMap_apply]

lemma mdk_eq {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (f g : P →+ Q) (h : ∀ p, f p = g p)
    (y : AddMonoidAlgebra F P) : mdk f y = mdk g y := by rw [AddMonoidHom.ext h]

lemma mdk_id {P : Type} [AddCommGroup P] (y : AddMonoidAlgebra F P) :
    mdk (AddMonoidHom.id P) y = y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single p x => rw [mdk_single]; rfl

abbrev fstV := AddMonoidHom.fst V V
abbrev sndV := AddMonoidHom.snd V V
def d12 : V × V →+ V × (V × V) := fstV.prod (fstV.prod sndV)
def d23 : V × V →+ V × (V × V) := fstV.prod (sndV.prod sndV)
def nN : V × V →+ V × (V × V) := fstV.prod ((AddMonoidHom.inl V V).comp sndV)

lemma J3_lT (t : A ⊗[k] A) :
    J3 (Algebra.TensorProduct.map (AlgHom.id k A) comulA t) = mdk d23 (J2 t) := by
  have h : J3.comp (Algebra.TensorProduct.map (AlgHom.id k A) comulA) = (mdk d23).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, J3_tmul,
      J2_comulA, J2_tmul, map_mul, mdk_comp]
    congr 1 <;> apply mdk_eq <;> intro p <;> simp [d23]
  exact DFunLike.congr_fun h t

lemma J3_assoc (s : A ⊗[k] A) (b : A) :
    J3 (Algebra.TensorProduct.assoc k k k A A A (s ⊗ₜ b)) = mdk nN (J2 s) * inrk (inrk (b : B)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [Algebra.TensorProduct.assoc_tmul, J3_tmul, J2_tmul, J2_tmul, map_mul, map_mul]
    simp only [mdk_comp, ← mul_assoc]
    congr 1
  | add s t hs ht => simp only [add_tmul, map_add, hs, ht, add_mul]

lemma J3_rT (t : A ⊗[k] A) :
    J3 (Algebra.TensorProduct.assoc k k k A A A (Algebra.TensorProduct.map comulA (AlgHom.id k A) t))
      = mdk d12 (J2 t) := by
  have h : J3.comp ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
      (Algebra.TensorProduct.map comulA (AlgHom.id k A))) = (mdk d12).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    erw [J3_assoc]
    rw [J2_comulA, J2_tmul, map_mul]
    simp only [mdk_comp]
    congr 1
  exact DFunLike.congr_fun h t

lemma coassocA (a : A) :
    Algebra.TensorProduct.assoc k k k A A A (Algebra.TensorProduct.map comulA (AlgHom.id k A) (comulA a))
      = Algebra.TensorProduct.map (AlgHom.id k A) comulA (comulA a) := by
  apply J3_inj
  rw [J3_rT, J3_lT, J2_comulA, mdk_comp, mdk_comp]
  apply mdk_eq; intro p; simp [d12, d23]

lemma val_rT (t : A ⊗[k] A) :
    ((Algebra.TensorProduct.lid k A (Algebra.TensorProduct.map counitA (AlgHom.id k A) t) : A) : B)
      = mdk sndV (J2 t) := by
  have h : A.val.comp ((Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map counitA (AlgHom.id k A))) = (mdk sndV).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, J2_tmul, map_mul,
      mdk_comp, Subalgebra.coe_val]
    erw [Algebra.TensorProduct.lid_tmul]
    rw [Subalgebra.coe_smul, mdk_eq (sndV.comp (AddMonoidHom.inl V V)) 0 (fun p => by simp), mdk_zero_A,
      mdk_eq (sndV.comp (AddMonoidHom.inr V V)) (AddMonoidHom.id V) (fun p => by simp), mdk_id,
      Algebra.smul_def]
  exact DFunLike.congr_fun h t

lemma val_lT (t : A ⊗[k] A) :
    ((Algebra.TensorProduct.rid k k A (Algebra.TensorProduct.map (AlgHom.id k A) counitA t) : A) : B)
      = mdk fstV (J2 t) := by
  have h : A.val.comp ((Algebra.TensorProduct.rid k k A).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k A) counitA)) = (mdk fstV).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, J2_tmul, map_mul,
      mdk_comp, Subalgebra.coe_val]
    erw [Algebra.TensorProduct.rid_tmul]
    rw [Subalgebra.coe_smul, mdk_eq (fstV.comp (AddMonoidHom.inr V V)) 0 (fun p => by simp), mdk_zero_A,
      mdk_eq (fstV.comp (AddMonoidHom.inl V V)) (AddMonoidHom.id V) (fun p => by simp), mdk_id,
      Algebra.smul_def, mul_comm]
  exact DFunLike.congr_fun h t

lemma rTA (a : A) : Algebra.TensorProduct.map counitA (AlgHom.id k A) (comulA a) = 1 ⊗ₜ a := by
  apply (Algebra.TensorProduct.lid k A).injective
  apply Subtype.ext
  rw [val_rT, J2_comulA, mdk_comp, mdk_eq _ (AddMonoidHom.id V) (fun p => by simp), mdk_id,
    Algebra.TensorProduct.lid_tmul, one_smul]

lemma lTA (a : A) : Algebra.TensorProduct.map (AlgHom.id k A) counitA (comulA a) = a ⊗ₜ 1 := by
  apply (Algebra.TensorProduct.rid k k A).injective
  apply Subtype.ext
  rw [val_lT, J2_comulA, mdk_comp, mdk_eq _ (AddMonoidHom.id V) (fun p => by simp), mdk_id,
    Algebra.TensorProduct.rid_tmul, one_smul]

instance bialgA : Bialgebra k A := Bialgebra.ofAlgHom comulA counitA
  (by ext a; simp [coassocA]) (by ext a; simp [rTA]) (by ext a; simp [lTA])

def SB : B →ₐ[k] B := mdk (-AddMonoidHom.id V)

lemma SB_Φ (b : B) : Φ (SB b) = SB (Φ b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single v x => simp only [SB, mdk_single, Φ_single]; simp [map_neg]

def SA : A →ₐ[k] A := (SB.comp A.val).codRestrict A (fun a => by
  show Φ (SB a) = SB a
  rw [SB_Φ, show Φ (a : B) = a from a.2])

lemma val_lift1 (t : A ⊗[k] A) :
    ((Algebra.TensorProduct.lift SA (AlgHom.id k A) (fun _ _ => Commute.all _ _) t : A) : B)
      = mdk ((-fstV) + sndV) (J2 t) := by
  have h : A.val.comp (Algebra.TensorProduct.lift SA (AlgHom.id k A) (fun _ _ => Commute.all _ _))
      = (mdk ((-fstV) + sndV)).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, J2_tmul, map_mul,
      mdk_comp, Subalgebra.coe_val, Subalgebra.coe_mul]
    rw [mdk_eq (((-fstV) + sndV).comp (AddMonoidHom.inr V V)) (AddMonoidHom.id V) (fun p => by simp),
      mdk_id]
    congr 1
    show SB a = _
    exact mdk_eq _ _ (fun p => by simp) _
  exact DFunLike.congr_fun h t

lemma val_lift2 (t : A ⊗[k] A) :
    ((Algebra.TensorProduct.lift (AlgHom.id k A) SA (fun _ _ => Commute.all _ _) t : A) : B)
      = mdk (fstV - sndV) (J2 t) := by
  have h : A.val.comp (Algebra.TensorProduct.lift (AlgHom.id k A) SA (fun _ _ => Commute.all _ _))
      = (mdk (fstV - sndV)).comp J2 := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, J2_tmul, map_mul,
      mdk_comp, Subalgebra.coe_val, Subalgebra.coe_mul]
    rw [mdk_eq ((fstV - sndV).comp (AddMonoidHom.inl V V)) (AddMonoidHom.id V) (fun p => by simp),
      mdk_id]
    congr 1
    show SB b = _
    exact mdk_eq _ _ (fun p => by simp) _
  exact DFunLike.congr_fun h t

instance hopfA : HopfAlgebra k A := HopfAlgebra.ofAlgHom SA
  (by
    refine AlgHom.ext fun a => Subtype.ext ?_
    show ((Algebra.TensorProduct.lift SA (AlgHom.id k A) (fun _ _ => Commute.all _ _) (comulA a) : A) : B)
      = ((algebraMap k A (counitA a) : A) : B)
    rw [val_lift1, J2_comulA, mdk_comp, mdk_eq _ 0 (fun p => by simp), mdk_zero_A]; rfl)
  (by
    refine AlgHom.ext fun a => Subtype.ext ?_
    show ((Algebra.TensorProduct.lift (AlgHom.id k A) SA (fun _ _ => Commute.all _ _) (comulA a) : A) : B)
      = ((algebraMap k A (counitA a) : A) : B)
    rw [val_lift2, J2_comulA, mdk_comp, mdk_eq _ 0 (fun p => by simp), mdk_zero_A]; rfl)

/-! ## characters -/

abbrev G2 := Fin 2 → Multiplicative (ZMod 2)

def lam (g : G2) : V →+ ZMod 2 where
  toFun v := Multiplicative.toAdd (g 0) * ((v 2 : ℤ) : ZMod 2) + Multiplicative.toAdd (g 1) * ((v 3 : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, Int.cast_add]; ring

lemma lam_apply (g : G2) (v : V) : lam g v =
    Multiplicative.toAdd (g 0) * ((v 2 : ℤ) : ZMod 2) + Multiplicative.toAdd (g 1) * ((v 3 : ℤ) : ZMod 2) := rfl

lemma lam_Mh (g : G2) (v : V) : lam g (Mh v) = lam g v := by
  rw [lam_apply, lam_apply, Mh_apply]
  simp only [Matrix.cons_val, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  rw [ZMod.neg_eq_self_mod_two, show (2 : ZMod 2) = 0 from rfl]; ring

lemma lam_mul (g h : G2) (v : V) : lam (g * h) v = lam g v + lam h v := by
  simp only [lam_apply, Pi.mul_apply, toAdd_mul]; ring

def sgn : Multiplicative (ZMod 2) →* F where
  toFun z := (-1 : F) ^ (Multiplicative.toAdd z).val
  map_one' := by simp
  map_mul' a b := by
    show (-1 : F) ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) = _
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    fin_cases x <;> fin_cases y
    · show (-1 : F) ^ 0 = (-1) ^ 0 * (-1) ^ 0; simp
    · show (-1 : F) ^ 1 = (-1) ^ 0 * (-1) ^ 1; simp
    · show (-1 : F) ^ 1 = (-1) ^ 1 * (-1) ^ 0; simp
    · show (-1 : F) ^ 0 = (-1) ^ 1 * (-1) ^ 1; simp

lemma sgn_apply (z : Multiplicative (ZMod 2)) : sgn z = (-1 : F) ^ (Multiplicative.toAdd z).val := rfl

lemma frob_sgn (z : Multiplicative (ZMod 2)) : frob (sgn z) = sgn z := by
  rw [sgn_apply, map_pow, map_neg, map_one]

lemma two_ne : (2 : F) ≠ 0 := by
  intro h
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have : (1 : F) = 0 := by linear_combination h3 - h
  exact one_ne_zero this

lemma sgn_eq_one {x : ZMod 2} (h : sgn (Multiplicative.ofAdd x) = 1) : x = 0 := by
  fin_cases x
  · rfl
  · exfalso; rw [sgn_apply] at h
    change (-1 : F) ^ 1 = 1 at h
    rw [pow_one] at h
    have : (2 : F) = 0 := by linear_combination -h
    exact two_ne this

def ψ (g : G2) : Multiplicative V →* F := sgn.comp (AddMonoidHom.toMultiplicative (lam g))

def χB (g : G2) : B →ₐ[k] F := ((AddMonoidAlgebra.lift F F V) (ψ g)).restrictScalars k

lemma χB_single (g : G2) (v : V) (x : F) :
    χB g (AddMonoidAlgebra.single v x) = x * sgn (Multiplicative.ofAdd (lam g v)) := by
  simp [χB, ψ]

lemma χB_Φ (g : G2) (b : B) : χB g (Φ b) = frob (χB g b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single v x => rw [Φ_single, χB_single, χB_single, lam_Mh, map_mul, frob_sgn]

def χA (g : G2) : A →ₐ[k] k := descend (χB g) (χB_Φ g)

def χ2 (g h : G2) : AddMonoidAlgebra F (V × V) →ₐ[k] F :=
  ((AddMonoidAlgebra.lift F F (V × V)) ((ψ g).comp (AddMonoidHom.toMultiplicative fstV) *
    (ψ h).comp (AddMonoidHom.toMultiplicative sndV))).restrictScalars k

lemma χ2_single (g h : G2) (p : V × V) (x : F) :
    χ2 g h (AddMonoidAlgebra.single p x) =
      x * (sgn (Multiplicative.ofAdd (lam g p.1)) * sgn (Multiplicative.ofAdd (lam h p.2))) := by
  simp [χ2, ψ]

lemma χ2_J2 (g h : G2) (t : A ⊗[k] A) :
    algebraMap k F (LinearMap.mul' k k (Algebra.TensorProduct.map (χA g) (χA h) t)) = χ2 g h (J2 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, J2_tmul, map_mul]
    have h1 : (χ2 g h).comp inlk = χB g := algHom_ext_single (fun p x => by
      simp only [AlgHom.comp_apply, mdk_single (AddMonoidHom.inl V V) p x, χ2_single, χB_single]
      simp [lam_apply])
    have h2 : (χ2 g h).comp inrk = χB h := algHom_ext_single (fun p x => by
      simp only [AlgHom.comp_apply, mdk_single (AddMonoidHom.inr V V) p x, χ2_single, χB_single]
      simp [lam_apply])
    simp only [χA, descend_spec]
    rw [← DFunLike.congr_fun h1, ← DFunLike.congr_fun h2]; rfl

lemma χ2_diag (g h : G2) (b : B) : χ2 g h (diagk b) = χB (g * h) b := by
  have : (χ2 g h).comp diagk = χB (g * h) := algHom_ext_single (fun p x => by
    simp only [AlgHom.comp_apply, diagk_single, χ2_single, χB_single, lam_mul, ofAdd_add, map_mul])
  exact DFunLike.congr_fun this b

lemma χB_one (b : B) : χB 1 b = εB b := by
  have : χB 1 = εB := algHom_ext_single (fun p x => by
    rw [χB_single, εB_single]; simp [lam_apply, sgn_apply])
  rw [this]

def charHom : G2 →* WithConv (A →ₐ[k] k) where
  toFun g := WithConv.toConv (χA g)
  map_one' := by
    rw [AlgHom.convOne_def]
    congr 1
    refine AlgHom.ext fun a => (algebraMap k F).injective ?_
    show algebraMap k F (χA 1 a) = algebraMap k F (counitA a)
    rw [χA, descend_spec, counitA_spec, χB_one]
  map_mul' g h := by
    rw [AlgHom.convMul_def]
    simp only [WithConv.ofConv_toConv]
    congr 1
    refine AlgHom.ext fun a => (algebraMap k F).injective ?_
    show algebraMap k F (χA (g * h) a) =
      algebraMap k F (LinearMap.mul' k k (Algebra.TensorProduct.map (χA g) (χA h) (comulA a)))
    rw [χ2_J2, J2_comulA, χ2_diag, χA, descend_spec]

lemma sum4_fixed (s : F) (h : frob s = s) : s + frob s + frob (frob s) + frob (frob (frob s)) = s := by
  rw [h, h, h]
  have h3 : (3 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  linear_combination s * h3

lemma χ_τ (χ : B →ₐ[k] F) (hχ : ∀ b, χ (Φ b) = frob (χ b)) (b : B) :
    χ (τ b) = χ b + frob (χ b) + frob (frob (χ b)) + frob (frob (frob (χ b))) := by
  simp only [τ, map_add, hχ]

lemma χA_spec (g : G2) (a : A) : algebraMap k F (χA g a) = χB g a := descend_spec _ _ a

lemma g_comp_one (g : G2) (i : Fin 4) (hi : i = 2 ∨ i = 3)
    (key : ∀ a : A, χB g a = εB a) :
    sgn (Multiplicative.ofAdd (lam g (Pi.single i 1))) = 1 := by
  have := key (τA (AddMonoidAlgebra.single (Pi.single i 1) 1))
  simp only [τA] at this
  rw [χ_τ _ (χB_Φ g), χ_τ _ εB_Φ, χB_single, εB_single, one_mul, sum4_fixed _ (frob_sgn _),
    sum4_fixed _ (map_one _)] at this
  exact this

lemma charHom_inj : Function.Injective charHom := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have key : ∀ a : A, χB g a = εB a := by
    intro a
    have h1 : χA g = (Algebra.ofId k k).comp (Bialgebra.counitAlgHom k A) := by
      have := congrArg WithConv.ofConv hg
      rw [AlgHom.convOne_def] at this
      exact this
    have h2 : χA g a = counitA a := DFunLike.congr_fun h1 a
    rw [← χA_spec, ← counitA_spec, h2]
  have e2 := g_comp_one g 2 (Or.inl rfl) key
  have e3 := g_comp_one g 3 (Or.inr rfl) key
  simp [lam_apply] at e2 e3
  have h0 := sgn_eq_one e2
  have h1 := sgn_eq_one e3
  funext i
  fin_cases i
  · exact toAdd_eq_zero.mp h0
  · exact toAdd_eq_zero.mp h1

lemma arith (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : ℤ)
    (hl0 : -x1 - 2*x4 - x8 = 0)
    (hl1 : 2*x0 - 2*x1 - 2*x5 - x9 = 0)
    (hl2 : x0 - x1 - x10 - 2*x6 = 0)
    (hl3 : -x1 - x11 + 2*x2 - 2*x3 - 2*x7 = 0)
    (hl4 : x0 + x12 + 2*x4 - x5 + x8 = 0)
    (hl5 : x1 + x13 + 2*x4 + x9 = 0)
    (hl6 : x10 + x14 + x2 + x4 - x5 + 2*x6 = 0)
    (hl7 : x11 + x15 + x3 - x5 + 2*x6 = 0)
    (hl8 : -2*x12 - x9 = 0)
    (hl9 : -2*x13 + 2*x8 - 2*x9 = 0)
    (hl10 : -2*x14 + x8 - x9 = 0)
    (hl11 : 2*x10 - 2*x11 - 2*x15 - x9 = 0)
    (hl12 : 2*x12 - x13 = 0)
    (hl13 : 2*x12 = 0)
    (hl14 : x12 - x13 + 2*x14 = 0)
    (hl15 : -x13 + 2*x14 = 0)
    (hq0 : x0^2 - x0 + x1*x4 + x12*x3 + x2*x8 = 0)
    (hq1 : x0*x1 + x1*x5 - x1 + x13*x3 + x2*x9 = 0)
    (hq2 : x0*x2 + x1*x6 + x10*x2 + x14*x3 - x2 = 0)
    (hq3 : x0*x3 + x1*x7 + x11*x2 + x15*x3 - x3 = 0)
    (hq4 : x0*x4 + x12*x7 + x4*x5 - x4 + x6*x8 = 0)
    (hq5 : x1*x4 + x13*x7 + x5^2 - x5 + x6*x9 = 0)
    (hq6 : x10*x6 + x14*x7 + x2*x4 + x5*x6 - x6 = 0)
    (hq7 : x11*x6 + x15*x7 + x3*x4 + x5*x7 - x7 = 0)
    (hq8 : x0*x8 + x10*x8 + x11*x12 + x4*x9 - x8 = 0)
    (hq9 : x1*x8 + x10*x9 + x11*x13 + x5*x9 - x9 = 0)
    (hq10 : x10^2 - x10 + x11*x14 + x2*x8 + x6*x9 = 0)
    (hq11 : x10*x11 + x11*x15 - x11 + x3*x8 + x7*x9 = 0)
    (hq12 : x0*x12 + x12*x15 - x12 + x13*x4 + x14*x8 = 0)
    (hq13 : x1*x12 + x13*x15 + x13*x5 - x13 + x14*x9 = 0)
    (hq14 : x10*x14 + x12*x2 + x13*x6 + x14*x15 - x14 = 0)
    (hq15 : x11*x14 + x12*x3 + x13*x7 + x15^2 - x15 = 0) :
    (x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 ∧ x10 = 0 ∧ x11 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧ x15 = 0) ∨
    (x0 = 1 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 1 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 ∧ x10 = 1 ∧ x11 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧ x15 = 1) := by
  have e12 : x12 = 0 := by linarith
  have e13 : x13 = 0 := by linarith
  have e14 : x14 = 0 := by linarith
  have e9 : x9 = 0 := by linarith
  have e8 : x8 = 0 := by linarith
  subst e12 e13 e14 e9 e8
  have e1 : x1 = -2 * x4 := by linarith
  have e2 : x2 = -x4 := by linarith
  have e3 : x3 = 0 := by linarith
  have e11 : x11 = -2 * x7 := by linarith
  subst e1 e2 e3 e11
  have e10 : x10 = -2 * x7 + x15 := by linarith
  subst e10
  have e0 : x0 = -2 * x7 + x15 - 2 * x4 + 2 * x6 := by linarith
  have e5 : x5 = -2 * x7 + x15 + 2 * x6 := by linarith
  subst e0 e5
  have h15 : x15 * (x15 - 1) = 0 := by linarith
  have hs : (-2 * x7 + x15) * ((-2 * x7 + x15) - 1) = 0 := by linarith
  have h15' : x15 = 0 ∨ x15 = 1 := by
    rcases mul_eq_zero.mp h15 with h | h
    · left; exact h
    · right; linarith
  have hs' : -2 * x7 + x15 = 0 ∨ -2 * x7 + x15 - 1 = 0 := mul_eq_zero.mp hs
  have e7 : x7 = 0 := by omega
  subst e7
  have ha : x4 * (2 * x15 - 2 * x4 + 4 * x6 - 1) = 0 := by linarith
  have e4 : x4 = 0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact h
    · omega
  subst e4
  have hb : x6 * (2 * x15 + 2 * x6 - 1) = 0 := by linarith
  have e6 : x6 = 0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact h
    · omega
  subst e6
  rcases h15' with h | h
  · left; subst h; norm_num
  · right; subst h; norm_num

lemma phi_sum (φ : V →+ V) (v : V) : φ v = ∑ j, v j • φ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  congr 1; funext j
  rw [← map_zsmul]; congr 1
  funext i; simp [Pi.single_apply]

lemma lattice (φ : V →+ V) (hc : ∀ v, φ (Mh v) = Mh (φ v)) (hi : ∀ v, φ (φ v) = φ v) :
    (∀ v, φ v = 0) ∨ (∀ v, φ v = v) := by
  set c : Fin 4 → V := fun j => φ (Pi.single j 1) with hcdef
  have F1 : ∀ j i, (∑ l, (Mh (Pi.single j 1)) l * c l i) = Mh (c j) i := by
    intro j i; have h := congrFun (hc (Pi.single j 1)) i
    rw [phi_sum φ (Mh _)] at h; simpa [Finset.sum_apply] using h
  have F2 : ∀ j i, (∑ l, c j l * c l i) = c j i := by
    intro j i; have h := congrFun (hi (Pi.single j 1)) i
    rw [phi_sum φ (φ _)] at h; simpa [Finset.sum_apply] using h
  have a00 := F1 0 0
  have b00 := F2 0 0
  have a01 := F1 0 1
  have b01 := F2 0 1
  have a02 := F1 0 2
  have b02 := F2 0 2
  have a03 := F1 0 3
  have b03 := F2 0 3
  have a10 := F1 1 0
  have b10 := F2 1 0
  have a11 := F1 1 1
  have b11 := F2 1 1
  have a12 := F1 1 2
  have b12 := F2 1 2
  have a13 := F1 1 3
  have b13 := F2 1 3
  have a20 := F1 2 0
  have b20 := F2 2 0
  have a21 := F1 2 1
  have b21 := F2 2 1
  have a22 := F1 2 2
  have b22 := F2 2 2
  have a23 := F1 2 3
  have b23 := F2 2 3
  have a30 := F1 3 0
  have b30 := F2 3 0
  have a31 := F1 3 1
  have b31 := F2 3 1
  have a32 := F1 3 2
  have b32 := F2 3 2
  have a33 := F1 3 3
  have b33 := F2 3 3
  simp only [Fin.sum_univ_four, Mh_apply, Pi.single_apply] at a00 b00 a01 b01 a02 b02 a03 b03 a10 b10 a11 b11 a12 b12 a13 b13 a20 b20 a21 b21 a22 b22 a23 b23 a30 b30 a31 b31 a32 b32 a33 b33
  simp at a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33
  have key := arith (c 0 0) (c 1 0) (c 2 0) (c 3 0) (c 0 1) (c 1 1) (c 2 1) (c 3 1) (c 0 2) (c 1 2) (c 2 2) (c 3 2) (c 0 3) (c 1 3) (c 2 3) (c 3 3) (by linear_combination a00) (by linear_combination a10) (by linear_combination a20) (by linear_combination a30) (by linear_combination a01) (by linear_combination a11) (by linear_combination a21) (by linear_combination a31) (by linear_combination a02) (by linear_combination a12) (by linear_combination a22) (by linear_combination a32) (by linear_combination a03) (by linear_combination 2 * a13) (by linear_combination a23) (by linear_combination a33) (by linear_combination b00) (by linear_combination b10) (by linear_combination b20) (by linear_combination b30) (by linear_combination b01) (by linear_combination b11) (by linear_combination b21) (by linear_combination b31) (by linear_combination b02) (by linear_combination b12) (by linear_combination b22) (by linear_combination b32) (by linear_combination b03) (by linear_combination b13) (by linear_combination b23) (by linear_combination b33)
  rcases key with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ |
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · left; intro v; rw [phi_sum]; funext i
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    fin_cases i <;> simp [c] at * <;> simp [*]
  · right; intro v; rw [phi_sum]; funext i
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [c] at * <;> simp [*]



section beq
variable {R X Y : Type} [CommRing R] [Ring X] [Ring Y] [Bialgebra R X] [Bialgebra R Y]

def bialgOfAlgEquiv (e : X ≃ₐ[R] Y)
    (h1 : ∀ x, Coalgebra.counit (R := R) (e x) = Coalgebra.counit (R := R) x)
    (h2 : ∀ x, Coalgebra.comul (R := R) (e x) = Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Coalgebra.comul (R := R) x)) :
    X ≃ₐc[R] Y :=
  BialgEquiv.ofBialgHom
    (BialgHom.ofAlgHom e.toAlgHom (AlgHom.ext fun x => by simpa using h1 x)
      (AlgHom.ext fun x => by simpa using (h2 x).symm))
    (BialgHom.ofAlgHom e.symm.toAlgHom (AlgHom.ext fun y => by
        have := h1 (e.symm y); simp only [AlgEquiv.apply_symm_apply] at this; simpa using this.symm)
      (AlgHom.ext fun y => by
        have := h2 (e.symm y)
        simp only [AlgEquiv.apply_symm_apply] at this
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, this]
        have hh : ∀ t : X ⊗[R] X, Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
            (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom t) = t := by
          intro t; induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a b => simp
          | add a b ha hb => simp only [map_add, ha, hb]
        exact hh _))
    (by ext y; simp) (by ext x; simp)

lemma bialgOfAlgEquiv_apply (e : X ≃ₐ[R] Y) (h1 h2) (x : X) : bialgOfAlgEquiv e h1 h2 x = e x := rfl

end beq

def μFe : F ⊗[k] A ≃ₐ[F] B := AlgEquiv.ofBijective μF μF_bij

section base
variable (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

abbrev BL := AddMonoidAlgebra L V

def CL : L ⊗[k] A ≃ₐ[L] BL L :=
  ((Algebra.TensorProduct.congr (Algebra.TensorProduct.rid F L L).symm AlgEquiv.refl).trans
    (Algebra.TensorProduct.assoc k F L L F A)).trans
  ((Algebra.TensorProduct.congr AlgEquiv.refl μFe).trans (AddMonoidAlgebra.scalarTensorEquiv F L))

lemma CL_one_tmul (a : A) : CL L (1 ⊗ₜ a) = AddMonoidAlgebra.mapAlgHom V (Algebra.ofId F L) (a : B) := by
  simp [CL, μFe, μF_tmul]

abbrev ιL : B →ₐ[F] BL L := AddMonoidAlgebra.mapAlgHom V (Algebra.ofId F L)
abbrev ι2 : AddMonoidAlgebra F (V × V) →ₐ[F] AddMonoidAlgebra L (V × V) :=
  AddMonoidAlgebra.mapAlgHom (V × V) (Algebra.ofId F L)
abbrev diagL : BL L →ₐ[L] AddMonoidAlgebra L (V × V) :=
  AddMonoidAlgebra.mapDomainAlgHom L L ((AddMonoidHom.id V).prod (AddMonoidHom.id V))
abbrev inlL : BL L →ₐ[L] AddMonoidAlgebra L (V × V) :=
  AddMonoidAlgebra.mapDomainAlgHom L L (AddMonoidHom.inl V V)
abbrev inrL : BL L →ₐ[L] AddMonoidAlgebra L (V × V) :=
  AddMonoidAlgebra.mapDomainAlgHom L L (AddMonoidHom.inr V V)

lemma tensorEquiv_L (x y : BL L) :
    AddMonoidAlgebra.tensorEquiv L (x ⊗ₜ y) = inlL L x * inrL L y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_tmul, map_add, ha, hb, map_add, add_mul]
  | single p x =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [tmul_add, map_add, ha, hb, map_add, mul_add]
    | single q y =>
      rw [AddMonoidAlgebra.tensorEquiv_single_tmul_single]
      simp [AddMonoidAlgebra.single_mul_single]

lemma tensorEquiv_comul (y : BL L) :
    AddMonoidAlgebra.tensorEquiv L (Coalgebra.comul (R := L) y) = diagL L y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single p x => simp [AddMonoidAlgebra.tensorEquiv_single_tmul_single]

lemma diagL_ι (b : B) : diagL L (ιL L b) = ι2 L (diagk b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single p x => simp

lemma inl_ι (b : B) : inlL L (ιL L b) = ι2 L (inlk (Q := V) b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single p x => simp

lemma inr_ι (b : B) : inrL L (ιL L b) = ι2 L (inrk (P := V) b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single p x => simp

lemma key_tt (t : A ⊗[k] A) :
    AddMonoidAlgebra.tensorEquiv L (Algebra.TensorProduct.map (CL L).toAlgHom (CL L).toAlgHom
      (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k L k L L L A A
        (((1 : L) ⊗ₜ[L] (1 : L)) ⊗ₜ[k] t))) = ι2 L (J2 t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [tmul_zero, LinearEquiv.map_zero, map_zero, LinearEquiv.map_zero, map_zero, map_zero]
  | add s t hs ht => rw [tmul_add, LinearEquiv.map_add, map_add, LinearEquiv.map_add, hs, ht, map_add, map_add]
  | tmul a b =>
    rw [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, Algebra.TensorProduct.map_tmul]
    simp only [AlgEquiv.coe_algHom, CL_one_tmul]
    rw [tensorEquiv_L, inl_ι, inr_ι, J2_tmul, map_mul]

lemma comul_CL (a : A) :
    Coalgebra.comul (R := L) (CL L (1 ⊗ₜ a)) =
      Algebra.TensorProduct.map (CL L).toAlgHom (CL L).toAlgHom (Coalgebra.comul (R := L) ((1 : L) ⊗ₜ[k] a)) := by
  apply (AddMonoidAlgebra.tensorEquiv L (M := V) (N := V)).injective
  rw [TensorProduct.comul_tmul, tensorEquiv_comul, CL_one_tmul, diagL_ι]
  have h1 : Coalgebra.comul (R := L) (1 : L) = (1 : L) ⊗ₜ[L] (1 : L) := by simp
  have h2 : Coalgebra.comul (R := k) a = comulA a := rfl
  rw [h1, h2, key_tt, J2_comulA]

lemma counit_ι (b : B) : Coalgebra.counit (R := L) (ιL L b) = algebraMap F L (εB b) := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single p x => simp [εB_single]

lemma counit_CL (a : A) :
    Coalgebra.counit (R := L) (CL L (1 ⊗ₜ a)) = Coalgebra.counit (R := L) ((1 : L) ⊗ₜ[k] a) := by
  rw [TensorProduct.counit_tmul, CL_one_tmul, counit_ι, ← counitA_spec]
  have h2 : Coalgebra.counit (R := k) a = counitA a := rfl
  rw [h2, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
  simp


lemma tmul_eq_smul (x : L) (a : A) : x ⊗ₜ[k] a = x • ((1 : L) ⊗ₜ[k] a) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

def ΘL : L ⊗[k] A ≃ₐc[L] BL L := bialgOfAlgEquiv (CL L)
  (fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => rw [tmul_eq_smul, map_smul, map_smul, map_smul, counit_CL]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht])
  (fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y a => rw [tmul_eq_smul, map_smul, map_smul, map_smul, comul_CL, map_smul]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add])

lemma ΘL_tmul (x : L) (a : A) : ΘL L (x ⊗ₜ a) = x • ιL L (a : B) := by
  rw [tmul_eq_smul, ΘL, bialgOfAlgEquiv_apply, map_smul, CL_one_tmul]

end base


lemma ιF (b : B) : ιL F b = b := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]
  | single p x => simp

section idem
variable (e : A →ₐc[k] A)

def eF : F ⊗[k] A →ₐc[F] F ⊗[k] A := Bialgebra.TensorProduct.map (BialgHom.id F F) e

def EB : BL F →ₐc[F] BL F :=
  ((ΘL F : F ⊗[k] A →ₐc[F] BL F).comp (eF e)).comp ((ΘL F).symm : BL F →ₐc[F] F ⊗[k] A)

lemma EB_smul (x : F) (a : A) : EB e (x • (a : B)) = x • ((e a : A) : B) := by
  have h1 : x • (a : B) = ΘL F (x ⊗ₜ a) := by rw [ΘL_tmul, ιF]
  have h2 : x • ((e a : A) : B) = ΘL F (x ⊗ₜ e a) := by rw [ΘL_tmul, ιF]
  rw [h1, h2]
  simp [EB, eF, Bialgebra.TensorProduct.map_tmul]

lemma EB_span (g : B) : EB e g = ∑ i : Fin 4, β i • ((e (τA (α i • g)) : A) : B) := by
  conv_lhs => rw [← surj_id g]
  rw [map_sum]
  congr 1; funext i
  exact EB_smul e (β i) (τA (α i • g))


lemma EB_Φ (g : B) : EB e (Φ g) = Φ (EB e g) := by
  rw [EB_span e g, map_sum]
  conv_lhs => rw [← surj_id g, map_sum, map_sum]
  congr 1; funext i
  rw [Φ_smul, Φ_smul, show Φ (τ (α i • g)) = τ (α i • g) from τ_mem _,
    show Φ ((e (τA (α i • g)) : A) : B) = _ from (e _).2]
  exact EB_smul e (frob (β i)) (τA (α i • g))

lemma EB_idem (he : ∀ a, e (e a) = e a) (g : B) : EB e (EB e g) = EB e g := by
  conv_lhs => rw [EB_span e g]
  rw [EB_span e g, map_sum]
  congr 1; funext i
  rw [EB_smul, he]

def φe : V →+ V := (AddMonoidAlgebra.mapDomainBialgHomEquiv (R := F)).symm (EB e)

lemma EB_single (v : V) : EB e (AddMonoidAlgebra.single v 1) = AddMonoidAlgebra.single (φe e v) 1 := by
  have h : AddMonoidAlgebra.mapDomainBialgHomEquiv (R := F) (φe e) = EB e := Equiv.apply_symm_apply _ _
  rw [← h]
  simp [AddMonoidAlgebra.mapDomainBialgHomEquiv]

lemma single_inj {v w : V} (h : (AddMonoidAlgebra.single v 1 : B) = AddMonoidAlgebra.single w 1) : v = w := by
  exact (AddMonoidAlgebra.single_left_inj one_ne_zero).mp h

lemma φe_comm (v : V) : φe e (Mh v) = Mh (φe e v) := by
  apply single_inj
  have h1 : Φ (AddMonoidAlgebra.single v 1) = AddMonoidAlgebra.single (Mh v) (1 : F) := by
    rw [Φ_single, map_one]
  have := EB_Φ e (AddMonoidAlgebra.single v 1)
  rw [h1, EB_single, EB_single, Φ_single, map_one] at this
  exact this

lemma φe_idem (he : ∀ a, e (e a) = e a) (v : V) : φe e (φe e v) = φe e v := by
  apply single_inj
  have := EB_idem e he (AddMonoidAlgebra.single v 1)
  rw [EB_single, EB_single] at this
  exact this

lemma EB_eq_mdk (f : V →+ V) (hf : ∀ v, φe e v = f v) (g : B) : EB e g = mdk f g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single p x =>
    have : (AddMonoidAlgebra.single p x : B) = x • AddMonoidAlgebra.single p 1 := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, EB_single, hf, ← this, mdk_single, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma idem_main (he : ∀ a, e (e a) = e a) :
    (∀ a, e a = a) ∨ (∀ a, e a = algebraMap k A (counitA a)) := by
  have key : ∀ a : A, EB e (a : B) = ((e a : A) : B) := fun a => by
    have := EB_smul e 1 a; rwa [one_smul, one_smul] at this
  rcases lattice (φe e) (φe_comm e) (φe_idem e he) with h | h
  · right; intro a; apply Subtype.ext
    rw [← key, EB_eq_mdk e 0 (fun v => by rw [h]; rfl), mdk_zero_A]; rfl
  · left; intro a; apply Subtype.ext
    rw [← key, EB_eq_mdk e (AddMonoidHom.id V) (fun v => by rw [h]; rfl), mdk_id]

end idem


abbrev K := AlgebraicClosure k
def liftFK : F →ₐ[k] K := IsAlgClosed.lift
instance algFK : Algebra F K := liftFK.toRingHom.toAlgebra
instance : IsScalarTower k F K := IsScalarTower.of_algebraMap_eq (fun r => (liftFK.commutes r).symm)

lemma torusA : OMA.S_mo_416674.IsAlgebraicTorus k 4 A := ⟨ΘL K⟩

lemma not_trivial_torus {A' : Type} [CommRing A'] [HopfAlgebra k A'] {d : ℕ} (hd : 0 < d)
    (ht : OMA.S_mo_416674.IsAlgebraicTorus k d A') (h : ∀ y : A', ∃ c : k, y = algebraMap k A' c) : False := by
  obtain ⟨θ⟩ := ht
  have hall : ∀ t : K ⊗[k] A', ∃ s : K, t = algebraMap K _ s := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨c, rfl⟩ := h y
      refine ⟨algebraMap k K c * x, ?_⟩
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (A := A') c, ← TensorProduct.smul_tmul, Algebra.smul_def]
    | add s t hs ht =>
      obtain ⟨a, rfl⟩ := hs; obtain ⟨b, rfl⟩ := ht; exact ⟨a + b, by rw [map_add]⟩
  set v : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  obtain ⟨s, hs⟩ := hall (θ.symm (AddMonoidAlgebra.single v 1))
  have h2 := congrArg θ hs
  rw [BialgEquiv.apply_symm_apply, AlgHomClass.commutes] at h2
  have hv : v ≠ 0 := by
    intro h0; have := congrFun h0 ⟨0, hd⟩; simp [v] at this
  have hs1 : s = 1 := by
    have := congrArg (Coalgebra.counit (R := K)) h2
    simpa [AddMonoidAlgebra.coe_algebraMap] using this.symm
  rw [hs1, map_one, AddMonoidAlgebra.one_def] at h2
  exact hv ((AddMonoidAlgebra.single_left_inj one_ne_zero).mp h2)


section indec
variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra k A₁] [CommRing A₂] [HopfAlgebra k A₂]

def u2 : A₂ →ₐc[k] A₂ := (Bialgebra.unitBialgHom k A₂).comp (Bialgebra.counitBialgHom k A₂)

lemma u2_apply (y : A₂) : u2 y = algebraMap k A₂ (Coalgebra.counit (R := k) y) := by
  simp [u2]; rfl

def Pm : A₁ ⊗[k] A₂ →ₐc[k] A₁ ⊗[k] A₂ := Bialgebra.TensorProduct.map (BialgHom.id k A₁) u2

lemma Pm_tmul (x : A₁) (y : A₂) : Pm (x ⊗ₜ y) = x ⊗ₜ algebraMap k A₂ (Coalgebra.counit (R := k) y) := by
  simp [Pm, Bialgebra.TensorProduct.map_tmul, u2_apply]

lemma Pm_Pm (t : A₁ ⊗[k] A₂) : Pm (Pm t) = Pm t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [Pm_tmul, Pm_tmul, Bialgebra.counit_algebraMap]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

lemma lid_proj (x : A₁) (y : A₂) :
    Algebra.TensorProduct.lid k A₂ (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A₁) (AlgHom.id k A₂) (x ⊗ₜ y))
      = Coalgebra.counit (R := k) x • y := by
  simp

lemma rid_proj (x : A₁) (y : A₂) :
    Algebra.TensorProduct.rid k k A₁ (Algebra.TensorProduct.map (AlgHom.id k A₁) (Bialgebra.counitAlgHom k A₂) (x ⊗ₜ y))
      = Coalgebra.counit (R := k) y • x := by
  simp

lemma indecomp {d₁ d₂ : ℕ} (h1 : 0 < d₁) (h2 : 0 < d₂)
    (t1 : OMA.S_mo_416674.IsAlgebraicTorus k d₁ A₁) (t2 : OMA.S_mo_416674.IsAlgebraicTorus k d₂ A₂) :
    IsEmpty (A ≃ₐc[k] A₁ ⊗[k] A₂) := by
  refine ⟨fun f => ?_⟩
  let e : A →ₐc[k] A := (f.symm : A₁ ⊗[k] A₂ →ₐc[k] A).comp (Pm.comp (f : A →ₐc[k] A₁ ⊗[k] A₂))
  have he : ∀ a, e (e a) = e a := by
    intro a; simp [e, Pm_Pm]
  rcases idem_main e he with h | h
  · apply not_trivial_torus h2 t2
    intro y
    have := h (f.symm (1 ⊗ₜ y))
    simp only [e, BialgHom.comp_apply] at this
    have h3 : Pm ((1 : A₁) ⊗ₜ[k] y) = 1 ⊗ₜ y := by
      have := congrArg f this
      simpa using this
    rw [Pm_tmul] at h3
    have h4 := congrArg (fun t => Algebra.TensorProduct.lid k A₂
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k A₁) (AlgHom.id k A₂) t)) h3
    simp only [lid_proj, Bialgebra.counit_one, one_smul] at h4
    exact ⟨_, h4.symm⟩
  · apply not_trivial_torus h1 t1
    intro x
    have := h (f.symm (x ⊗ₜ 1))
    simp only [e, BialgHom.comp_apply] at this
    have h3 : Pm (x ⊗ₜ[k] (1 : A₂)) = algebraMap k _ (counitA (f.symm (x ⊗ₜ 1))) := by
      have := congrArg f this
      simpa [AlgHomClass.commutes] using this
    rw [Pm_tmul, Bialgebra.counit_one, map_one, Algebra.TensorProduct.algebraMap_apply] at h3
    have h4 := congrArg (fun t => Algebra.TensorProduct.rid k k A₁
      (Algebra.TensorProduct.map (AlgHom.id k A₁) (Bialgebra.counitAlgHom k A₂) t)) h3
    simp only [rid_proj, Bialgebra.counit_one, one_smul] at h4
    exact ⟨_, h4⟩

end indec


def πV : V →+ V := (AddMonoidHom.single (fun _ : Fin 4 => ℤ) 0).comp (Pi.evalAddMonoidHom (fun _ : Fin 4 => ℤ) 0)

lemma πV_apply (v : V) : πV v = Pi.single 0 (v 0) := rfl

lemma πV_πV (v : V) : πV (πV v) = πV v := by
  simp [πV_apply]

lemma nonsplit : IsEmpty (A ≃ₐc[k] AddMonoidAlgebra k V) := by
  refine ⟨fun f => ?_⟩
  let P : AddMonoidAlgebra k V →ₐc[k] AddMonoidAlgebra k V := AddMonoidAlgebra.mapDomainBialgHom k πV
  have hPs : ∀ v (r : k), P (AddMonoidAlgebra.single v r) = AddMonoidAlgebra.single (πV v) r := fun v r => by
    simp [P, AddMonoidAlgebra.mapDomainBialgHom_single]
  have hPP : ∀ y, P (P y) = P y := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single p x => rw [hPs, hPs, πV_πV]
  let e : A →ₐc[k] A := (f.symm : AddMonoidAlgebra k V →ₐc[k] A).comp (P.comp (f : A →ₐc[k] AddMonoidAlgebra k V))
  have he : ∀ a, e (e a) = e a := by
    intro a; simp [e, hPP]
  rcases idem_main e he with h | h
  · set w : V := Pi.single 1 1
    have := h (f.symm (AddMonoidAlgebra.single w 1))
    simp only [e, BialgHom.comp_apply] at this
    have h3 := congrArg f this
    simp only [BialgHom.coe_coe, BialgEquiv.apply_symm_apply, hPs] at h3
    have h4 := (AddMonoidAlgebra.single_left_inj one_ne_zero).mp h3
    have := congrFun h4 1
    simp [w, πV_apply] at this
  · set w : V := Pi.single 0 1
    have := h (f.symm (AddMonoidAlgebra.single w 1))
    simp only [e, BialgHom.comp_apply] at this
    have h3 := congrArg f this
    have hc : counitA (f.symm (AddMonoidAlgebra.single w 1)) = 1 := by
      show Coalgebra.counit (R := k) (f.symm (AddMonoidAlgebra.single w 1)) = 1
      rw [← CoalgHomClass.counit_comp_apply f]
      simp
    simp only [BialgHom.coe_coe, BialgEquiv.apply_symm_apply, hPs, hc, map_one,
      AddMonoidAlgebra.one_def] at h3
    have h4 := (AddMonoidAlgebra.single_left_inj one_ne_zero).mp h3
    have := congrFun h4 0
    simp [w, πV_apply] at this

end OMA.Tor
end

theorem OMA.solution : type_of% @OMA.S_mo_416674.main := by
  refine ⟨OMA.Tor.k, inferInstance, inferInstance, 4, OMA.Tor.A, inferInstance, inferInstance,
    OMA.Tor.torusA, OMA.Tor.nonsplit, ?_, 2, 2, by norm_num, by norm_num, OMA.Tor.charHom, OMA.Tor.charHom_inj⟩
  intro d₁ d₂ A₁ A₂ _ _ _ _ h1 h2 _ _ t1 t2
  exact OMA.Tor.indecomp h1 h2 t1 t2
