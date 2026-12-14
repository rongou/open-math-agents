import OMAStatements.S_mo_441077
import Mathlib
-- Credit: @pankajarm

namespace OMA.X441077
open OMA.S_mo_441077

universe u

section
variable {R : Type u} [NonUnitalRing R] {I : Type u} (E : EnoughIdempotents R I)

noncomputable def eSum (G : Finset I) : R := ∑ i ∈ G, E.e i

theorem eSum_mul_e {G : Finset I} {s : I} (hs : s ∈ G) : eSum E G * E.e s = E.e s := by
  unfold eSum
  rw [Finset.sum_mul, Finset.sum_eq_single s]
  · exact E.idem s
  · intro b _ hb; exact E.orth b s hb
  · intro h; exact absurd hs h

theorem e_mul_eSum {G : Finset I} {s : I} (hs : s ∈ G) : E.e s * eSum E G = E.e s := by
  unfold eSum
  rw [Finset.mul_sum, Finset.sum_eq_single s]
  · exact E.idem s
  · intro b _ hb; exact E.orth s b (Ne.symm hb)
  · intro h; exact absurd hs h

theorem eSum_mul_eSum {F G : Finset I} (h : F ⊆ G) : eSum E G * eSum E F = eSum E F := by
  conv_lhs => rw [show eSum E F = ∑ i ∈ F, E.e i from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j hj => eSum_mul_e E (h hj))

theorem eSum_mul_eSum' {F G : Finset I} (h : F ⊆ G) : eSum E F * eSum E G = eSum E F := by
  conv_lhs => rw [show eSum E F = ∑ i ∈ F, E.e i from rfl, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j hj => e_mul_eSum E (h hj))

variable {ι : Type u} (Sig : ι → FGProjMorphism E)

abbrev Gen := R ⊕ (Σ α : ι, Fin (Sig α).m × Fin (Sig α).n)

abbrev FA := FreeAlgebra ℤ (Gen E Sig)

noncomputable def gL (r : R) : FA E Sig := FreeAlgebra.ι ℤ (Sum.inl r)

noncomputable def gN (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) : FA E Sig :=
  FreeAlgebra.ι ℤ (Sum.inr ⟨α, a, b⟩)

inductive Rel : FA E Sig → FA E Sig → Prop
  | add (x y : R) : Rel (gL E Sig (x + y)) (gL E Sig x + gL E Sig y)
  | mul (x y : R) : Rel (gL E Sig (x * y)) (gL E Sig x * gL E Sig y)
  | inv1 (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) :
      Rel (∑ a' : Fin (Sig α).m, gL E Sig ((Sig α).srcIdem a a') * gN E Sig α a' b) (gN E Sig α a b)
  | inv2 (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) :
      Rel (∑ b' : Fin (Sig α).n, gN E Sig α a b' * gL E Sig ((Sig α).tgtIdem b' b)) (gN E Sig α a b)
  | inv3 (α : ι) (b b' : Fin (Sig α).n) :
      Rel (∑ a : Fin (Sig α).m, gL E Sig ((Sig α).mat b a) * gN E Sig α a b')
        (gL E Sig ((Sig α).tgtIdem b b'))
  | inv4 (α : ι) (a a' : Fin (Sig α).m) :
      Rel (∑ b : Fin (Sig α).n, gN E Sig α a b * gL E Sig ((Sig α).mat b a'))
        (gL E Sig ((Sig α).srcIdem a a'))

abbrev Q := RingQuot (Rel E Sig)

noncomputable abbrev mkQ : FA E Sig →ₐ[ℤ] Q E Sig := RingQuot.mkAlgHom ℤ (Rel E Sig)

noncomputable def L (r : R) : Q E Sig := mkQ E Sig (gL E Sig r)

noncomputable def Nq (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) : Q E Sig :=
  mkQ E Sig (gN E Sig α a b)

theorem L_add (x y : R) : L E Sig (x + y) = L E Sig x + L E Sig y := by
  unfold L; rw [RingQuot.mkAlgHom_rel ℤ (Rel.add x y), map_add]

theorem L_mul (x y : R) : L E Sig (x * y) = L E Sig x * L E Sig y := by
  unfold L; rw [RingQuot.mkAlgHom_rel ℤ (Rel.mul x y), map_mul]

theorem L_zero : L E Sig (0 : R) = 0 := by
  have h := L_add E Sig 0 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

theorem L_sum {κ : Type*} (F : Finset κ) (f : κ → R) :
    L E Sig (∑ i ∈ F, f i) = ∑ i ∈ F, L E Sig (f i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [L_zero]
  | insert j F hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, L_add, ih]

theorem q_inv1 (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) :
    ∑ a' : Fin (Sig α).m, L E Sig ((Sig α).srcIdem a a') * Nq E Sig α a' b = Nq E Sig α a b := by
  have := RingQuot.mkAlgHom_rel ℤ (Rel.inv1 (E := E) (Sig := Sig) α a b)
  simpa [map_sum, L, Nq] using this

theorem q_inv2 (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) :
    ∑ b' : Fin (Sig α).n, Nq E Sig α a b' * L E Sig ((Sig α).tgtIdem b' b) = Nq E Sig α a b := by
  have := RingQuot.mkAlgHom_rel ℤ (Rel.inv2 (E := E) (Sig := Sig) α a b)
  simpa [map_sum, L, Nq] using this

theorem q_inv3 (α : ι) (b b' : Fin (Sig α).n) :
    ∑ a : Fin (Sig α).m, L E Sig ((Sig α).mat b a) * Nq E Sig α a b' =
      L E Sig ((Sig α).tgtIdem b b') := by
  have := RingQuot.mkAlgHom_rel ℤ (Rel.inv3 (E := E) (Sig := Sig) α b b')
  simpa [map_sum, L, Nq] using this

theorem q_inv4 (α : ι) (a a' : Fin (Sig α).m) :
    ∑ b : Fin (Sig α).n, Nq E Sig α a b * L E Sig ((Sig α).mat b a') =
      L E Sig ((Sig α).srcIdem a a') := by
  have := RingQuot.mkAlgHom_rel ℤ (Rel.inv4 (E := E) (Sig := Sig) α a a')
  simpa [map_sum, L, Nq] using this

noncomputable def C : NonUnitalSubring (Q E Sig) :=
  NonUnitalSubring.closure (Set.range (fun x : Gen E Sig => mkQ E Sig (FreeAlgebra.ι ℤ x)))

theorem L_mem (r : R) : L E Sig r ∈ C E Sig :=
  NonUnitalSubring.subset_closure ⟨Sum.inl r, rfl⟩

theorem Nq_mem (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) : Nq E Sig α a b ∈ C E Sig :=
  NonUnitalSubring.subset_closure ⟨Sum.inr ⟨α, a, b⟩, rfl⟩

def Good (y : Q E Sig) : Prop :=
  ∃ F : Finset I, ∀ G : Finset I, F ⊆ G →
    L E Sig (eSum E G) * y = y ∧ y * L E Sig (eSum E G) = y

theorem good_L (r : R) : Good E Sig (L E Sig r) := by
  obtain ⟨F, h1, h2⟩ := E.enough r
  refine ⟨F, fun G hG => ⟨?_, ?_⟩⟩
  · rw [← L_mul]; congr 1
    change eSum E F * r = r at h1
    rw [← h1, ← mul_assoc, eSum_mul_eSum E hG]
  · rw [← L_mul]; congr 1
    change r * eSum E F = r at h2
    rw [← h2, mul_assoc, eSum_mul_eSum' E hG]

theorem good_N (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) : Good E Sig (Nq E Sig α a b) := by
  classical
  refine ⟨{(Sig α).srcIdx a, (Sig α).tgtIdx b}, fun G hG => ⟨?_, ?_⟩⟩
  · have hs : (Sig α).srcIdx a ∈ G := hG (by simp)
    conv_lhs => rw [← q_inv1 E Sig α a b]
    rw [Finset.mul_sum]
    conv_rhs => rw [← q_inv1 E Sig α a b]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [← mul_assoc, ← L_mul]
    congr 2
    rw [← ((Sig α).srcIdem_corner a a').1, ← mul_assoc, eSum_mul_e E hs]
  · have ht : (Sig α).tgtIdx b ∈ G := hG (by simp)
    conv_lhs => rw [← q_inv2 E Sig α a b]
    rw [Finset.sum_mul]
    conv_rhs => rw [← q_inv2 E Sig α a b]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [mul_assoc, ← L_mul]
    congr 2
    rw [← ((Sig α).tgtIdem_corner b' b).2, mul_assoc, e_mul_eSum E ht]

theorem good_of_mem {y : Q E Sig} (hy : y ∈ C E Sig) : Good E Sig y := by
  classical
  induction hy using NonUnitalSubring.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rcases g with r | ⟨α, a, b⟩
    · exact good_L E Sig r
    · exact good_N E Sig α a b
  | zero => exact ⟨∅, fun G _ => ⟨mul_zero _, zero_mul _⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨F1, h1⟩ := hx
    obtain ⟨F2, h2⟩ := hy
    refine ⟨F1 ∪ F2, fun G hG => ?_⟩
    have a1 := h1 G (subset_trans Finset.subset_union_left hG)
    have a2 := h2 G (subset_trans Finset.subset_union_right hG)
    exact ⟨by rw [mul_add, a1.1, a2.1], by rw [add_mul, a1.2, a2.2]⟩
  | neg x _ hx =>
    obtain ⟨F1, h1⟩ := hx
    exact ⟨F1, fun G hG => ⟨(mul_neg _ _).trans (congrArg _ (h1 G hG).1),
      (neg_mul _ _).trans (congrArg _ (h1 G hG).2)⟩⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F1, h1⟩ := hx
    obtain ⟨F2, h2⟩ := hy
    refine ⟨F1 ∪ F2, fun G hG => ?_⟩
    have a1 := h1 G (subset_trans Finset.subset_union_left hG)
    have a2 := h2 G (subset_trans Finset.subset_union_right hG)
    exact ⟨by rw [← mul_assoc, a1.1], by rw [mul_assoc, a2.2]⟩

noncomputable def lam : R →ₙ+* C E Sig where
  toFun r := ⟨L E Sig r, L_mem E Sig r⟩
  map_mul' x y := Subtype.ext (L_mul E Sig x y)
  map_zero' := Subtype.ext (L_zero E Sig)
  map_add' x y := Subtype.ext (L_add E Sig x y)

theorem lam_coe (r : R) : ((lam E Sig r : C E Sig) : Q E Sig) = L E Sig r := rfl

noncomputable def Eloc : EnoughIdempotents (C E Sig) I where
  e i := lam E Sig (E.e i)
  idem i := by rw [← map_mul, E.idem]
  orth i j h := by rw [← map_mul, E.orth i j h, map_zero]
  enough y := by
    obtain ⟨F, hF⟩ := good_of_mem E Sig y.2
    refine ⟨F, ?_, ?_⟩
    · apply Subtype.ext
      rw [← map_sum]
      exact (hF F le_rfl).1
    · apply Subtype.ext
      rw [← map_sum]
      exact (hF F le_rfl).2

noncomputable def Nloc (α : ι) (a : Fin (Sig α).m) (b : Fin (Sig α).n) : C E Sig :=
  ⟨Nq E Sig α a b, Nq_mem E Sig α a b⟩

theorem lam_inv (α : ι) : IsInvertedBy (lam E Sig) (Sig α) := by
  refine ⟨Nloc E Sig α, ?_, ?_, ?_, ?_⟩
  · intro a b; apply Subtype.ext; push_cast; exact q_inv1 E Sig α a b
  · intro a b; apply Subtype.ext; push_cast; exact q_inv2 E Sig α a b
  · intro b b'; apply Subtype.ext; push_cast; exact q_inv3 E Sig α b b'
  · intro a a'; apply Subtype.ext; push_cast; exact q_inv4 E Sig α a a'

theorem inv_unique {S : Type u} [NonUnitalRing S] (φ : R →ₙ+* S) (M : FGProjMorphism E)
    (N N' : Fin M.m → Fin M.n → S)
    (h2 : ∀ (a : Fin M.m) (b : Fin M.n), ∑ b' : Fin M.n, N a b' * φ (M.tgtIdem b' b) = N a b)
    (h4 : ∀ a a' : Fin M.m, ∑ b : Fin M.n, N a b * φ (M.mat b a') = φ (M.srcIdem a a'))
    (h1 : ∀ (a : Fin M.m) (b : Fin M.n), ∑ a' : Fin M.m, φ (M.srcIdem a a') * N' a' b = N' a b)
    (h3 : ∀ b b' : Fin M.n, ∑ a : Fin M.m, φ (M.mat b a) * N' a b' = φ (M.tgtIdem b b')) :
    N = N' := by
  funext a b
  rw [← h2 a b, ← h1 a b]
  simp_rw [← h3, Finset.mul_sum, ← h4, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  rw [mul_assoc]

theorem psi_inv {S : Type u} [NonUnitalRing S] (φ : R →ₙ+* S) (ψ : C E Sig →ₙ+* S)
    (hψ : ∀ r, ψ (lam E Sig r) = φ r) (α : ι) :
    let N := fun a b => ψ (Nloc E Sig α a b)
    (∀ (a : Fin (Sig α).m) (b : Fin (Sig α).n),
      ∑ a', φ ((Sig α).srcIdem a a') * N a' b = N a b) ∧
    (∀ (a : Fin (Sig α).m) (b : Fin (Sig α).n),
      ∑ b', N a b' * φ ((Sig α).tgtIdem b' b) = N a b) ∧
    (∀ b b' : Fin (Sig α).n, ∑ a, φ ((Sig α).mat b a) * N a b' = φ ((Sig α).tgtIdem b b')) ∧
    (∀ a a' : Fin (Sig α).m, ∑ b, N a b * φ ((Sig α).mat b a') = φ ((Sig α).srcIdem a a')) := by
  obtain ⟨e1, e2, e3, e4⟩ :
      (∀ (a : Fin (Sig α).m) (b : Fin (Sig α).n),
        ∑ a', lam E Sig ((Sig α).srcIdem a a') * Nloc E Sig α a' b = Nloc E Sig α a b) ∧
      (∀ (a : Fin (Sig α).m) (b : Fin (Sig α).n),
        ∑ b', Nloc E Sig α a b' * lam E Sig ((Sig α).tgtIdem b' b) = Nloc E Sig α a b) ∧
      (∀ b b' : Fin (Sig α).n, ∑ a, lam E Sig ((Sig α).mat b a) * Nloc E Sig α a b' =
        lam E Sig ((Sig α).tgtIdem b b')) ∧
      (∀ a a' : Fin (Sig α).m, ∑ b, Nloc E Sig α a b * lam E Sig ((Sig α).mat b a') =
        lam E Sig ((Sig α).srcIdem a a')) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b; apply Subtype.ext; push_cast; exact q_inv1 E Sig α a b
    · intro a b; apply Subtype.ext; push_cast; exact q_inv2 E Sig α a b
    · intro b b'; apply Subtype.ext; push_cast; exact q_inv3 E Sig α b b'
    · intro a a'; apply Subtype.ext; push_cast; exact q_inv4 E Sig α a a'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; have := congrArg ψ (e1 a b); simpa [map_sum, map_mul, hψ] using this
  · intro a b; have := congrArg ψ (e2 a b); simpa [map_sum, map_mul, hψ] using this
  · intro b b'; have := congrArg ψ (e3 b b'); simpa [map_sum, map_mul, hψ] using this
  · intro a a'; have := congrArg ψ (e4 a a'); simpa [map_sum, map_mul, hψ] using this

theorem hom_unique {S : Type u} [NonUnitalRing S] (φ : R →ₙ+* S) (ψ1 ψ2 : C E Sig →ₙ+* S)
    (h1 : ∀ r, ψ1 (lam E Sig r) = φ r) (h2 : ∀ r, ψ2 (lam E Sig r) = φ r) : ψ1 = ψ2 := by
  have hN : ∀ α a b, ψ1 (Nloc E Sig α a b) = ψ2 (Nloc E Sig α a b) := by
    intro α a b
    obtain ⟨p1, p2, p3, p4⟩ := psi_inv E Sig φ ψ1 h1 α
    obtain ⟨q1, q2, q3, q4⟩ := psi_inv E Sig φ ψ2 h2 α
    have := inv_unique E φ (Sig α) _ _ p2 p4 q1 q3
    exact congrFun (congrFun this a) b
  ext ⟨y, hy⟩
  induction hy using NonUnitalSubring.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rcases g with r | ⟨α, a, b⟩
    · exact (h1 r).trans (h2 r).symm
    · exact hN α a b
  | zero => exact (map_zero ψ1).trans (map_zero ψ2).symm
  | add x y hx hy ihx ihy =>
    change ψ1 (⟨x, hx⟩ + ⟨y, hy⟩) = ψ2 (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | neg x hx ihx =>
    change ψ1 (-⟨x, hx⟩) = ψ2 (-⟨x, hx⟩)
    rw [map_neg, map_neg, ihx]
  | mul x y hx hy ihx ihy =>
    change ψ1 (⟨x, hx⟩ * ⟨y, hy⟩) = ψ2 (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

section univ
variable {S : Type u} [NonUnitalRing S] (φ : R →ₙ+* S) (hinv : ∀ α : ι, IsInvertedBy φ (Sig α))

noncomputable def gU : Gen E Sig → Unitization ℤ S :=
  Sum.elim (fun r => ((φ r : S) : Unitization ℤ S))
    (fun p => (((hinv p.1).choose p.2.1 p.2.2 : S) : Unitization ℤ S))

theorem inr_sum' {κ : Type*} (F : Finset κ) (f : κ → S) :
    ((∑ i ∈ F, f i : S) : Unitization ℤ S) = ∑ i ∈ F, ((f i : S) : Unitization ℤ S) :=
  map_sum (Unitization.inrNonUnitalAlgHom ℤ S) f F

theorem gU_resp : ∀ ⦃x y : FA E Sig⦄, Rel E Sig x y →
    FreeAlgebra.lift ℤ (gU E Sig φ hinv) x = FreeAlgebra.lift ℤ (gU E Sig φ hinv) y := by
  intro x y h
  cases h with
  | add x y => simp [gL, gU, Unitization.inr_add]
  | mul x y => simp [gL, gU, Unitization.inr_mul]
  | inv1 α a b =>
    have := ((hinv α).choose_spec.1 a b)
    simp only [gL, gN, gU, map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← this, inr_sum']
    simp only [Unitization.inr_mul]
  | inv2 α a b =>
    have := ((hinv α).choose_spec.2.1 a b)
    simp only [gL, gN, gU, map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← this, inr_sum']
    simp only [Unitization.inr_mul]
  | inv3 α b b' =>
    have := ((hinv α).choose_spec.2.2.1 b b')
    simp only [gL, gN, gU, map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← this, inr_sum']
    simp only [Unitization.inr_mul]
  | inv4 α a a' =>
    have := ((hinv α).choose_spec.2.2.2 a a')
    simp only [gL, gN, gU, map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    rw [← this, inr_sum']
    simp only [Unitization.inr_mul]

noncomputable def Phi : Q E Sig →ₐ[ℤ] Unitization ℤ S :=
  RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ (gU E Sig φ hinv), gU_resp E Sig φ hinv⟩

theorem Phi_mk (x : FA E Sig) : Phi E Sig φ hinv (mkQ E Sig x) = FreeAlgebra.lift ℤ (gU E Sig φ hinv) x :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℤ _ _ x

theorem Phi_fst {y : Q E Sig} (hy : y ∈ C E Sig) : (Phi E Sig φ hinv y).fst = 0 := by
  induction hy using NonUnitalSubring.closure_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [Phi_mk, FreeAlgebra.lift_ι_apply]
    rcases g with r | p <;> simp [gU]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | neg x _ hx => simp [hx]
  | mul x y _ _ hx hy => simp [Unitization.fst_mul, hx, hy]

noncomputable def phiBar : C E Sig →ₙ+* S where
  toFun y := (Phi E Sig φ hinv y).snd
  map_mul' x y := by
    have hx := Phi_fst E Sig φ hinv x.2
    have hy := Phi_fst E Sig φ hinv y.2
    simp only [NonUnitalSubring.val_mul, map_mul, Unitization.snd_mul, hx, hy, zero_smul,
      zero_add]
  map_zero' := by simp
  map_add' x y := by simp

theorem phiBar_lam (r : R) : phiBar E Sig φ hinv (lam E Sig r) = φ r := by
  change (Phi E Sig φ hinv (mkQ E Sig (gL E Sig r))).snd = φ r
  rw [Phi_mk, gL, FreeAlgebra.lift_ι_apply]
  simp [gU]

end univ

theorem solution' {R : Type u} [NonUnitalRing R] {I : Type u}
      (E : EnoughIdempotents R I) {ι : Type u} (Sigma_fam : ι → FGProjMorphism E) :
      ∃ (Rloc : Type u) (_ : NonUnitalRing Rloc) (Eloc : EnoughIdempotents Rloc I)
        (lam : R →ₙ+* Rloc),
        (∀ i : I, lam (E.e i) = Eloc.e i) ∧
        (∀ α : ι, IsInvertedBy lam (Sigma_fam α)) ∧
        (∀ (S : Type u) [NonUnitalRing S] (ES : EnoughIdempotents S I)
          (φ : R →ₙ+* S),
          (∀ i : I, φ (E.e i) = ES.e i) →
          (∀ α : ι, IsInvertedBy φ (Sigma_fam α)) →
          ∃! φbar : Rloc →ₙ+* S, ∀ r : R, φbar (lam r) = φ r) := by
  refine ⟨C E Sigma_fam, inferInstance, Eloc E Sigma_fam, lam E Sigma_fam, fun i => rfl,
    lam_inv E Sigma_fam, ?_⟩
  intro S _ _ φ _ hinv
  refine ⟨phiBar E Sigma_fam φ hinv, phiBar_lam E Sigma_fam φ hinv, ?_⟩
  intro ψ hψ
  exact hom_unique E Sigma_fam φ ψ _ hψ (phiBar_lam E Sigma_fam φ hinv)

end

end OMA.X441077

theorem OMA.solution : type_of% @OMA.S_mo_441077.main := by
  intro R _ I E ι Sigma_fam
  exact OMA.X441077.solution' E Sigma_fam
