import OMAStatements.S_mo_157268
import Mathlib

-- Problem: mo-157268
-- Upstream: https://mathoverflow.net/questions/157268
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_157268
open OMA.S_mo_157268
open scoped BigOperators
noncomputable section

variable {k : Type*} [CommRing k] {n : ℕ} {q : k}

def T (i : Fin (n-1)) : HeckeAlgebra n k q :=
  RingQuot.mkAlgHom k (HeckeRel n k q) (FreeAlgebra.ι k i)

lemma quad (i : Fin (n-1)) :
    T (k := k) (q := q) i * T i = (q-1) • T i + q • 1 := by
  simpa only [T, map_mul, map_add, map_smul, map_one] using
    RingQuot.mkAlgHom_rel k (HeckeRel.quad (n := n) (k := k) (q := q) i)

lemma braid (i j : Fin (n-1)) (h : i.val+1=j.val) :
    T (k := k) (q := q) i * T j * T i = T j * T i * T j := by
  simpa only [T, map_mul] using
    RingQuot.mkAlgHom_rel k (HeckeRel.braid (n := n) (k := k) (q := q) i j h)

def liftH {A : Type*} [Ring A] [Algebra k A] (f : Fin (n-1) → A)
    (h : ∀ ⦃x y⦄, HeckeRel n k q x y → FreeAlgebra.lift k f x = FreeAlgebra.lift k f y) :
    HeckeAlgebra n k q →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k f, h⟩

lemma liftH_T {A : Type*} [Ring A] [Algebra k A] (f : Fin (n-1) → A)
    (h : ∀ ⦃x y⦄, HeckeRel n k q x y → FreeAlgebra.lift k f x = FreeAlgebra.lift k f y)
    (i : Fin (n-1)) : liftH (q := q) f h (T i) = f i := by
  simp [liftH, T]

lemma spanH {ι : Type*} (w : ι → HeckeAlgebra n k q)
    (h1 : (1 : HeckeAlgebra n k q) ∈ Submodule.span k (Set.range w))
    (hT : ∀ i j, T i * w j ∈ Submodule.span k (Set.range w)) :
    ∀ x : HeckeAlgebra n k q, x ∈ Submodule.span k (Set.range w) := by
  let S := Submodule.span k (Set.range w)
  have h : ∀ i y, y ∈ S → T i * y ∈ S := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hT i j
    | zero => simp
    | add x y hx hy ihx ihy => simpa [mul_add] using S.add_mem ihx ihy
    | smul a x hx ih => simpa [mul_smul_comm] using S.smul_mem a ih
  intro x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k (HeckeRel n k q) x
  suffices hh : ∀ y ∈ S, RingQuot.mkAlgHom k (HeckeRel n k q) z * y ∈ S by
    simpa using hh 1 h1
  induction z using FreeAlgebra.induction with
  | grade0 a =>
    intro y hy
    simpa [Algebra.smul_def] using S.smul_mem a hy
  | grade1 i => exact h i
  | mul a b ha hb =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hy)
  | add a b ha hb =>
    intro y hy
    rw [map_add, add_mul]
    exact S.add_mem (ha _ hy) (hb _ hy)

lemma bijective_of_words {A : Type*} [Ring A] [Algebra k A] {ι : Type*} [Fintype ι]
    (f : HeckeAlgebra n k q →ₐ[k] A) (w : ι → HeckeAlgebra n k q)
    (hw : ∀ x, x ∈ Submodule.span k (Set.range w))
    (hi : LinearIndependent k (f ∘ w))
    (hs : ∀ y, y ∈ Submodule.span k (Set.range (f ∘ w))) :
    Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero f).2
    intro x hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hw x)
    have hc : ∀ i, c i = 0 :=
      (Fintype.linearIndependent_iff.mp hi) c (by simpa using hx)
    simp [hc]
  · intro y
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (hs y)
    exact ⟨∑ i, c i • w i, by simp⟩

def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def t : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def permWords : Fin 6 → Equiv.Perm (Fin 3) := ![1,s,t,s*t,t*s,s*t*s]

lemma perm_inj : Function.Injective permWords := by decide

lemma perm_bij : Function.Bijective permWords := by
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨perm_inj, by decide⟩

def words3 (k : Type*) [CommRing k] : Fin 6 → HeckeAlgebra 3 k 1 :=
  ![1,T 0,T 1,T 0 * T 1,T 1 * T 0,T 0 * T 1 * T 0]

lemma span3 (k : Type*) [CommRing k] (x : HeckeAlgebra 3 k 1) :
    x ∈ Submodule.span k (Set.range (words3 k)) := by
  have ha : (T (k := k) (q := 1) (n := 3) 0) * T 0 = 1 := by
    simpa using quad (k := k) (q := 1) (n := 3) 0
  have hb : (T (k := k) (q := 1) (n := 3) 1) * T 1 = 1 := by
    simpa using quad (k := k) (q := 1) (n := 3) 1
  have hab := braid (k := k) (q := 1) (n := 3) 0 1 (by decide)
  have hw (i : Fin 6) : words3 k i ∈ Submodule.span k (Set.range (words3 k)) :=
    Submodule.subset_span ⟨i,rfl⟩
  apply spanH (words3 k) (hw 0) _ x
  intro i j
  let A : HeckeAlgebra 3 k 1 := T 0
  let B : HeckeAlgebra 3 k 1 := T 1
  change A*A=1 at ha
  change B*B=1 at hb
  change A*B*A=B*A*B at hab
  fin_cases i <;> fin_cases j
  · change A*1 ∈ _
    rw [mul_one]; exact hw 1
  · change A*A ∈ _
    rw [ha]; exact hw 0
  · exact hw 3
  · change A*(A*B) ∈ _
    rw [← mul_assoc, ha, one_mul]; exact hw 2
  · change A*(B*A) ∈ _
    rw [← mul_assoc]; exact hw 5
  · change A*(A*B*A) ∈ _
    rw [← mul_assoc, ← mul_assoc, ha, one_mul]; exact hw 4
  · change B*1 ∈ _
    rw [mul_one]; exact hw 2
  · exact hw 4
  · change B*B ∈ _
    rw [hb]; exact hw 0
  · change B*(A*B) ∈ _
    rw [← mul_assoc, ← hab]; exact hw 5
  · change B*(B*A) ∈ _
    rw [← mul_assoc, hb, one_mul]; exact hw 1
  · change B*(A*B*A) ∈ _
    rw [hab, ← mul_assoc, ← mul_assoc, hb, one_mul]; exact hw 3

def permGen (i : Fin (3-1)) : Equiv.Perm (Fin 3) := if i = 0 then s else t

def map3 (k : Type*) [CommRing k] :
    HeckeAlgebra 3 k 1 →ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)) :=
  liftH (fun i => MonoidAlgebra.of k (Equiv.Perm (Fin 3)) (permGen i)) (by
    intro x y h
    cases h with
    | quad i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, map_one, sub_self, zero_smul,
        one_smul, zero_add]
      rw [← map_mul]
      have hh : permGen i * permGen i = 1 := by fin_cases i <;> decide
      rw [hh, map_one]
    | braid i j h =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      have hh : permGen i * permGen j * permGen i = permGen j * permGen i * permGen j := by
        fin_cases i <;> fin_cases j <;> decide
      rw [hh]
    | comm i j h => omega)

lemma map3_words (k : Type*) [CommRing k] (i : Fin 6) :
    map3 k (words3 k i) = MonoidAlgebra.of k _ (permWords i) := by
  fin_cases i
  · change map3 k 1 = MonoidAlgebra.of k _ 1
    rw [map_one, map_one]
  all_goals simp [words3, permWords, map3, liftH_T, permGen, map_mul]

def equiv3 (k : Type*) [CommRing k] :
    HeckeAlgebra 3 k 1 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)) := by
  apply AlgEquiv.ofBijective (map3 k)
  apply bijective_of_words (map3 k) (words3 k) (span3 k)
  · have h : map3 k ∘ words3 k =
        fun i => MonoidAlgebra.basis (Equiv.Perm (Fin 3)) k (permWords i) := by
      funext i
      exact map3_words k i
    rw [h]
    exact (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) k).linearIndependent.comp _ perm_inj
  · have h : Set.range (map3 k ∘ words3 k) =
        Set.range (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) k) := by
      have hh : map3 k ∘ words3 k =
        fun i => MonoidAlgebra.basis (Equiv.Perm (Fin 3)) k (permWords i) := by
        funext i
        exact map3_words k i
      rw [hh]
      exact perm_bij.2.range_comp _
    rw [h, Module.Basis.span_eq]
    exact fun _ => Submodule.mem_top

end
end OMA.Aux_mo_157268

namespace OMA.Aux_mo_157268
open OMA.S_mo_157268
open scoped BigOperators Matrix
noncomputable section

abbrev GL2 (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
abbrev X2 (F : Type*) [Field F] := GL2 F ⧸ borelSubgroup2 F
abbrev P2 (F : Type*) [Field F] := Projectivization F (Fin 2 → F)

lemma gl_two (F : Type*) [Field F] :
    MulAction.IsMultiplyPretransitive (GL2 F) (P2 F) 2 := by
  have h := Projectivization.generalLinearGroup_is_two_pretransitive F (Fin 2 → F)
  rw [MulAction.is_two_pretransitive_iff] at h ⊢
  intro a b c d hab hcd
  obtain ⟨g,hg1,hg2⟩ := h hab hcd
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm g, ?_, ?_⟩
  all_goals
    have hsm (x : P2 F) : Matrix.GeneralLinearGroup.toLin.symm g • x = g • x := by
      induction x using Projectivization.ind with
      | h v hv =>
        rw [Projectivization.smul_mk, Projectivization.smul_mk]
        apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
        refine ⟨1, ?_⟩
        rw [one_smul]
        change g.val v = (Matrix.GeneralLinearGroup.toLin.symm g).val *ᵥ v
        have he := congrArg (fun z : LinearMap.GeneralLinearGroup F (Fin 2 → F) => z.val v)
          (Matrix.GeneralLinearGroup.toLin.apply_symm_apply g)
        exact he.symm
    rw [hsm]
    assumption

def pbase (F : Type*) [Field F] : P2 F :=
  Projectivization.mk F (Pi.single 0 1) (by simp)

lemma borel_stab (F : Type*) [Field F] :
    borelSubgroup2 F = MulAction.stabilizer (GL2 F) (pbase F) := by
  ext g
  change g.val 1 0 = 0 ↔ g • pbase F = pbase F
  unfold pbase
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  have hcol : g • (Pi.single 0 1 : Fin 2 → F) = fun i => g.val i 0 := by
    change g.val *ᵥ Pi.single 0 1 = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol]
  constructor
  · intro hg
    refine ⟨g.val 0 0, ?_⟩
    funext i
    fin_cases i <;> simp [hg]
  · rintro ⟨a,ha⟩
    have h := congrFun ha 1
    simpa using h.symm

lemma quotient_equiv {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (b : X) (B : Subgroup G)
    (hB : B = MulAction.stabilizer G b) :
    ∃ e : (G ⧸ B) ≃ X, ∀ (g : G) (x : G ⧸ B), e (g • x) = g • e x := by
  subst B
  let e : (G ⧸ MulAction.stabilizer G b) ≃ X :=
    (MulAction.orbitEquivQuotientStabilizer G b).symm.trans
      ((Equiv.setCongr (MulAction.orbit_eq_univ G b)).trans (Equiv.Set.univ X))
  refine ⟨e, ?_⟩
  intro g x
  induction x using Quotient.inductionOn' with
  | _ a =>
    change e (QuotientGroup.mk (g*a)) = g • e (QuotientGroup.mk a)
    change (g*a) • b = g • a • b
    exact mul_smul g a b

lemma x2_data (F : Type*) [Field F] [Fintype F] :
    (Nat.card (X2 F) = Fintype.card F + 1) ∧
    (∀ {a b c d : X2 F}, a ≠ b → c ≠ d →
      ∃ g : GL2 F, g • a = c ∧ g • b = d) := by
  have := gl_two F
  have := MulAction.isPretransitive_of_is_two_pretransitive (G := GL2 F) (α := P2 F)
  obtain ⟨e,he⟩ := quotient_equiv (pbase F) (borelSubgroup2 F) (borel_stab F)
  constructor
  · rw [Nat.card_congr e, Projectivization.card_of_finrank_two]
    · simp [Nat.card_eq_fintype_card]
    · simp
  · intro a b c d hab hcd
    obtain ⟨g,hg1,hg2⟩ := (MulAction.is_two_pretransitive_iff.mp (gl_two F))
      (e.injective.ne hab) (e.injective.ne hcd)
    exact ⟨g, e.injective ((he g a).trans hg1), e.injective ((he g b).trans hg2)⟩

end
end OMA.Aux_mo_157268

namespace OMA.Aux_mo_157268
open OMA.S_mo_157268
open scoped BigOperators
noncomputable section

variable (F : Type*) [Field F] [Fintype F] (k : Type*) [CommRing k]

def J [Fintype (X2 F)] : inducedBorelEnd F k :=
  ⟨{ toFun := fun v _ => ∑ y, v y
     map_add' := by intro v w; funext x; exact Finset.sum_add_distrib
     map_smul' := by intro a v; funext x; simp [Finset.mul_sum] },
   by
      intro g v x
      change ∑ y, v (g⁻¹ • y) = ∑ y, v y
      exact Equiv.sum_comp (MulAction.toPerm g⁻¹) v⟩

omit [Fintype F] in
lemma J_apply [Fintype (X2 F)] (v : X2 F → k) (x : X2 F) :
    (J F k).val v x = ∑ y, v y := rfl

omit [Fintype F] in
lemma J_mul [Fintype (X2 F)] :
    J F k * J F k = (Fintype.card (X2 F) : k) • J F k := by
  apply Subtype.ext
  ext v x
  change ∑ _y : X2 F, (∑ y, v y) = (Fintype.card (X2 F) : k) * (∑ y, v y)
  simp [nsmul_eq_mul]

def A2 [Fintype (X2 F)] : inducedBorelEnd F k := J F k - 1

lemma shifted_quad {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
    (J : A) (q : R) (h : J*J = (q+1) • J) :
    (J-1)*(J-1) = (q-1) • (J-1) + q • 1 := by
  simp only [Algebra.smul_def, map_sub, map_one, map_add] at *
  rw [sub_mul, mul_sub, h, mul_one, one_mul]
  noncomm_ring

lemma A2_quad [Fintype (X2 F)] :
    A2 F k * A2 F k = (↑(Fintype.card F) - (1:k)) • A2 F k + (Fintype.card F : k) • 1 := by
  have hcard : Fintype.card (X2 F) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact (x2_data F).1
  have h := J_mul F k
  rw [hcard, Nat.cast_add, Nat.cast_one] at h
  exact shifted_quad (J F k) (Fintype.card F : k) h

lemma delta_smul {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (g : G) (y : X) :
    (fun z => (Pi.single (M := fun _ => k) y (1:k)) (g⁻¹ • z)) = Pi.single (M := fun _ => k) (g • y) (1:k) := by
  funext z
  by_cases hz : z = g • y
  · subst z
    simp
  · have hn : g⁻¹ • z ≠ y := by
      intro he
      apply hz
      simpa using congrArg (fun x => g • x) he
    simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hz]

omit [Fintype F] in
lemma coeff_invariant [DecidableEq (X2 F)] (φ : inducedBorelEnd F k) (g : GL2 F)
    (x y : X2 F) :
    φ.val (Pi.single (g • y) 1) (g • x) = φ.val (Pi.single y 1) x := by
  have h := φ.prop g (Pi.single y 1) (g • x)
  rw [delta_smul k, inv_smul_smul] at h
  exact h

lemma exists_pair : ∃ x y : X2 F, x ≠ y := by
  classical
  have h : 1 < Nat.card (X2 F) := by rw [(x2_data F).1]; have := Fintype.card_pos (α := F); omega
  have : Nontrivial (X2 F) := Finite.one_lt_card_iff_nontrivial.mp h
  exact exists_pair_ne _

lemma end_form [Fintype (X2 F)] (φ : inducedBorelEnd F k) :
    ∃ a b : k, φ = a • 1 + b • A2 F k := by
  classical
  obtain ⟨x0,y0,hxy⟩ := exists_pair F
  let a := φ.val (Pi.single x0 1) x0
  let b := φ.val (Pi.single y0 1) x0
  have hdiag (x : X2 F) : φ.val (Pi.single x 1) x = a := by
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (GL2 F) x0 x
    simpa [hg] using coeff_invariant F k φ g x0 x0
  have hoff (x y : X2 F) (h : x ≠ y) : φ.val (Pi.single y 1) x = b := by
    obtain ⟨g,h1,h2⟩ := (x2_data F).2 hxy h
    simpa [h1,h2] using coeff_invariant F k φ g x0 y0
  refine ⟨a,b,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  funext x
  have hv : v = ∑ y : X2 F, v y • Pi.single (M := fun _ => k) y (1:k) := by
    funext z
    rw [Finset.sum_apply, Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [Pi.single_eq_of_ne (Ne.symm hy)]
    · simp
  have hδ (y : X2 F) : φ.val (Pi.single y 1) x =
      (a • (1 : inducedBorelEnd F k) + b • A2 F k).val (Pi.single y 1) x := by
    have hJ : (J F k).val (Pi.single y 1) x = 1 := by
      rw [J_apply, Finset.sum_eq_single y]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz]
      · simp
    change φ.val (Pi.single y 1) x =
      a * Pi.single (M := fun _ => k) y (1:k) x + b * ((J F k).val (Pi.single y 1) x - Pi.single (M := fun _ => k) y (1:k) x)
    rw [hJ]
    by_cases h : x = y
    · subst y
      rw [hdiag]
      simp
    · rw [hoff x y h, Pi.single_eq_of_ne h]
      simp
  nth_rw 1 [hv]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, hδ]
  have he := congrArg (fun z : X2 F → k =>
    (a • (1 : inducedBorelEnd F k) + b • A2 F k).val z x) hv
  rw [map_sum, Finset.sum_apply] at he
  simpa only [map_smul, Pi.smul_apply] using he.symm

lemma end_independent [Fintype (X2 F)] :
    LinearIndependent k (![1,A2 F k] : Fin 2 → inducedBorelEnd F k) := by
  classical
  refine (Fintype.linearIndependent_iffₛ
    (v := (![1,A2 F k] : Fin 2 → inducedBorelEnd F k))).mpr ?_
  intro c d hc
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
  change c 0 • (1 : inducedBorelEnd F k) + c 1 • A2 F k =
    d 0 • (1 : inducedBorelEnd F k) + d 1 • A2 F k at hc
  obtain ⟨x,y,hxy⟩ := exists_pair F
  have hJ (z : X2 F) : (J F k).val (Pi.single y 1) z = 1 := by
    rw [J_apply, Finset.sum_eq_single y]
    · simp
    · intro w _ hw; simp [Pi.single_eq_of_ne hw]
    · simp
  have hv (z : X2 F) := congrArg (fun f : inducedBorelEnd F k => f.val (Pi.single y 1) z) hc
  have hv' (z : X2 F) : c 0 * Pi.single (M := fun _ => k) y (1:k) z + c 1 *
      ((J F k).val (Pi.single y 1) z - Pi.single (M := fun _ => k) y (1:k) z) =
      d 0 * Pi.single (M := fun _ => k) y (1:k) z + d 1 *
      ((J F k).val (Pi.single y 1) z - Pi.single (M := fun _ => k) y (1:k) z) := hv z
  have h0 : c 0 = d 0 := by
    simpa [hJ] using hv' y
  have h1 : c 1 = d 1 := by
    simpa [hJ, Pi.single_eq_of_ne hxy] using hv' x
  intro i
  fin_cases i
  · exact h0
  · exact h1

def words2 (k : Type*) [CommRing k] (q : k) : Fin 2 → HeckeAlgebra 2 k q := ![1,T 0]

lemma span2 (k : Type*) [CommRing k] (q : k) (x : HeckeAlgebra 2 k q) :
    x ∈ Submodule.span k (Set.range (words2 k q)) := by
  let S := Submodule.span k (Set.range (words2 k q))
  have h0 : (1 : HeckeAlgebra 2 k q) ∈ S := Submodule.subset_span ⟨0,rfl⟩
  have h1 : (T 0 : HeckeAlgebra 2 k q) ∈ S := Submodule.subset_span ⟨1,rfl⟩
  apply spanH (words2 k q) h0 _ x
  intro i j
  have hi : i = 0 := by apply Fin.ext; omega
  subst i
  fin_cases j
  · change T 0 * 1 ∈ S
    rw [mul_one]; exact h1
  · change T 0 * T 0 ∈ S
    rw [quad]
    exact S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h0)

def map2 [Fintype (X2 F)] :
    HeckeAlgebra 2 k (Fintype.card F : k) →ₐ[k] inducedBorelEnd F k :=
  liftH (fun _ => A2 F k) (by
    intro x y h
    cases h with
    | quad i =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, map_add, map_smul, map_one]
      exact A2_quad F k
    | braid i j h => omega
    | comm i j h => omega)

def equiv2 : HeckeAlgebra 2 k (Fintype.card F : k) ≃ₐ[k] inducedBorelEnd F k := by
  classical
  letI := Fintype.ofFinite (X2 F)
  apply AlgEquiv.ofBijective (map2 F k)
  have he : map2 F k ∘ words2 k (Fintype.card F : k) =
      (![1,A2 F k] : Fin 2 → inducedBorelEnd F k) := by
    funext i
    fin_cases i
    · exact map_one _
    · exact liftH_T _ _ _
  refine bijective_of_words (A := inducedBorelEnd F k) (map2 F k) (words2 k (Fintype.card F : k)) (span2 k _) ?_ ?_
  · rw [he]
    exact end_independent F k
  · rw [he]
    intro y
    obtain ⟨a,b,rfl⟩ := end_form F k y
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨0,rfl⟩
    · apply Submodule.smul_mem
      exact Submodule.subset_span ⟨1,rfl⟩

end
end OMA.Aux_mo_157268

namespace OMA.Aux_mo_157268
open OMA.S_mo_157268
noncomputable section

variable {k : Type*} [Field k] [CharP k 2]

def character (q r : k) (h : r*r = (q-1)*r+q) : HeckeAlgebra 3 k q →ₐ[k] k :=
  liftH (fun _ => r) (by
    intro x y hxy
    cases hxy with
    | quad i =>
      simpa [Algebra.smul_def] using h
    | braid i j hij => simp
    | comm i j hij => simp)

lemma one_char (q : k) : (1:k)*1 = (q-1)*1+q := by
  have h : (2:k) = 0 := CharP.cast_eq_zero k 2
  linear_combination (1-q) * h

lemma two_chars (q : k) (hq : q ≠ 1) :
    ∃ χ₁ χ₂ : HeckeAlgebra 3 k q →ₐ[k] k, χ₁ ≠ χ₂ := by
  refine ⟨character q q (by ring), character q 1 (one_char q), ?_⟩
  intro h
  apply hq
  have he := congrArg (fun f : HeckeAlgebra 3 k q →ₐ[k] k => f (T 0)) h
  simpa [character, liftH_T] using he

lemma group_char_value (χ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k)
    (g : Equiv.Perm (Fin 3)) : χ (MonoidAlgebra.of k _ g) = 1 := by
  let f := (χ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →* k).comp
    (MonoidAlgebra.of k (Equiv.Perm (Fin 3)))
  change f g = 1
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact map_one _
  | swap_mul g a b hab ih =>
    have hh : Equiv.swap a b * Equiv.swap a b = (1 : Equiv.Perm (Fin 3)) := by simp
    have hf := congrArg f hh
    rw [map_mul, map_one] at hf
    have h2 : (2:k) = 0 := CharP.cast_eq_zero k 2
    have hz : (f (Equiv.swap a b) - 1)^2 = 0 := by
      linear_combination hf - f (Equiv.swap a b) * h2 + h2
    have h1 : f (Equiv.swap a b) = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [map_mul,h1,ih,mul_one]

lemma group_chars_unique (χ₁ χ₂ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k) : χ₁ = χ₂ := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    exact (group_char_value χ₁ g).trans (group_char_value χ₂ g).symm
  · exact Subsingleton.elim _ _

lemma no_equiv (q : k) (hq : q ≠ 1) :
    ¬ Nonempty (HeckeAlgebra 3 k q ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3))) := by
  rintro ⟨e⟩
  obtain ⟨f,g,hfg⟩ := two_chars q hq
  have h := group_chars_unique (f.comp e.symm.toAlgHom) (g.comp e.symm.toAlgHom)
  apply hfg
  apply AlgHom.ext
  intro x
  have he := congrArg (fun a : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k => a (e x)) h
  simpa using he

lemma odd_cast (ℓ m : ℕ) (hp : ℓ.Prime) (hne : ℓ ≠ 2) : ((ℓ ^ m : ℕ) : k) = 1 := by
  have ho := hp.odd_of_ne_two hne
  have hl : ℓ % 2 = 1 := by obtain ⟨r,hr⟩ := ho; omega
  have hcast : (ℓ:k) = 1 := by rw [CharP.cast_eq_mod k 2,hl,Nat.cast_one]
  rw [Nat.cast_pow,hcast,one_pow]

lemma field_example :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (q : K),
      q^2+q+1=0 ∧ q≠1 ∧ q^3=1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let K := GaloisField 2 2
  classical
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hu : Fintype.card Kˣ = 3 := by rw [Fintype.card_units,hc]
  obtain ⟨u,huo⟩ := exists_prime_orderOf_dvd_card (G := Kˣ) 3 (by rw [hu])
  have hp := pow_orderOf_eq_one u
  rw [huo] at hp
  let q : K := u.val
  have hpow : q^3=1 := by simpa [q, Units.val_pow_eq_pow_val] using congrArg Units.val hp
  have hne : q≠1 := by
    intro he
    have h : u = 1 := Units.ext he
    simp [h] at huo
  have hfac : (q-1)*(q^2+q+1)=0 := by linear_combination hpow
  exact ⟨K,inferInstance,inferInstance,q,(mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne),hne,hpow⟩

end
end OMA.Aux_mo_157268

theorem OMA.solution : type_of% @OMA.S_mo_157268.main := by
  open OMA.S_mo_157268 OMA.Aux_mo_157268 in
  refine ⟨?_,?_,?_,?_,field_example⟩
  · intro k _
    exact ⟨equiv3 k⟩
  · intro F _ _ k _
    exact ⟨equiv2 F k⟩
  · intro p hp k _ _ n a ha
    obtain ⟨ℓ,hgt,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq p hp.1.ne_zero ha
    have he : (ℓ:k) = (a:k) := by
      rw [CharP.cast_eq_mod k p ℓ, CharP.cast_eq_mod k p a]
      exact congrArg (fun t : ℕ => (t:k)) hmod
    refine ⟨ℓ,hprime,ne_of_gt hgt,he,?_⟩
    rw [he]
    exact ⟨AlgEquiv.refl⟩
  · intro k _ _ q _ hq
    refine ⟨two_chars q hq, group_chars_unique, ?_, no_equiv q hq⟩
    intro ℓ m hp hn
    rw [odd_cast ℓ m hp hn]
    rintro ⟨e⟩
    exact no_equiv q hq ⟨e.trans (equiv3 k)⟩
