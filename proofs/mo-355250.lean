import OMAStatements.S_mo_355250
import Mathlib

/-!
Disproof of the claim of MathOverflow 355250 (mo-355250).

Counterexample: A = Q<x,y>/(x^2, y^2, yx - 2xy), basis 1, x, y, z = xy, with yx = 2z.
A is local, so 1 is its only primitive idempotent; the radical of A_A is the augmentation
ideal and the socle is zA, and c + rad maps to c z is an isomorphism of right modules, so A
is weakly symmetric. The z-coefficient is a trace. Every trace f has f(z) nonzero (zA is a
non-zero right ideal), and for a = x + y, b = x - 2y we get ab = 0 while ba = -3z, so no
non-zero s gives f(ba) = s f(ab).
-/

namespace OMA.Helpers

/-- The four-dimensional algebra, coordinates in the basis 1, x, y, z. -/
structure Mo355250Alg : Type where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

namespace Mo355250Alg

theorem ext {p q : Mo355250Alg} (ha : p.a = q.a) (hb : p.b = q.b) (hc : p.c = q.c)
    (hd : p.d = q.d) : p = q := by
  cases p; cases q; simp_all
instance : Zero Mo355250Alg := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Mo355250Alg := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Mo355250Alg := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Neg Mo355250Alg := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Mul Mo355250Alg := ⟨fun p q => ⟨p.a * q.a, p.a * q.b + p.b * q.a, p.a * q.c + p.c * q.a,
  p.a * q.d + p.d * q.a + p.b * q.c + 2 * p.c * q.b⟩⟩
instance : SMul ℚ Mo355250Alg := ⟨fun r p => ⟨r * p.a, r * p.b, r * p.c, r * p.d⟩⟩

@[simp] lemma zero_def : (0 : Mo355250Alg) = ⟨0, 0, 0, 0⟩ := rfl
@[simp] lemma one_def : (1 : Mo355250Alg) = ⟨1, 0, 0, 0⟩ := rfl
@[simp] lemma add_def (p q : Mo355250Alg) :
    p + q = ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩ := rfl
@[simp] lemma neg_def (p : Mo355250Alg) : -p = ⟨-p.a, -p.b, -p.c, -p.d⟩ := rfl
@[simp] lemma mul_def (p q : Mo355250Alg) : p * q = ⟨p.a * q.a, p.a * q.b + p.b * q.a,
    p.a * q.c + p.c * q.a, p.a * q.d + p.d * q.a + p.b * q.c + 2 * p.c * q.b⟩ := rfl
@[simp] lemma smul_def (r : ℚ) (p : Mo355250Alg) :
    r • p = ⟨r * p.a, r * p.b, r * p.c, r * p.d⟩ := rfl

instance instRing : Ring Mo355250Alg where
  add_assoc p q r := by apply Mo355250Alg.ext <;> simp <;> ring
  zero_add p := by apply Mo355250Alg.ext <;> simp
  add_zero p := by apply Mo355250Alg.ext <;> simp
  add_comm p q := by apply Mo355250Alg.ext <;> simp <;> ring
  mul_assoc p q r := by apply Mo355250Alg.ext <;> simp <;> ring
  one_mul p := by apply Mo355250Alg.ext <;> simp
  mul_one p := by apply Mo355250Alg.ext <;> simp
  zero_mul p := by apply Mo355250Alg.ext <;> simp
  mul_zero p := by apply Mo355250Alg.ext <;> simp
  left_distrib p q r := by apply Mo355250Alg.ext <;> simp <;> ring
  right_distrib p q r := by apply Mo355250Alg.ext <;> simp <;> ring
  neg_add_cancel p := by apply Mo355250Alg.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℚ Mo355250Alg where
  one_smul p := by apply Mo355250Alg.ext <;> simp
  mul_smul r s p := by apply Mo355250Alg.ext <;> simp <;> ring
  smul_zero r := by apply Mo355250Alg.ext <;> simp
  smul_add r p q := by apply Mo355250Alg.ext <;> simp <;> ring
  add_smul r s p := by apply Mo355250Alg.ext <;> simp <;> ring
  zero_smul p := by apply Mo355250Alg.ext <;> simp

instance instAlgebra : Algebra ℚ Mo355250Alg :=
  Algebra.ofModule (fun r p q => by apply Mo355250Alg.ext <;> simp <;> ring) (fun r p q => by apply Mo355250Alg.ext <;> simp <;> ring)

def ofVec : (Fin 4 → ℚ) →ₗ[ℚ] Mo355250Alg where
  toFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' v w := by apply Mo355250Alg.ext <;> simp
  map_smul' r v := by apply Mo355250Alg.ext <;> simp

instance instFD : FiniteDimensional ℚ Mo355250Alg :=
  Module.Finite.of_surjective ofVec (fun p => ⟨![p.a, p.b, p.c, p.d], by apply Mo355250Alg.ext <;> simp [ofVec]⟩)

@[simp] lemma sub_def (p q : Mo355250Alg) :
    p - q = ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩ := by
  rw [sub_eq_add_neg]; apply Mo355250Alg.ext <;> simp <;> ring

open MulOpposite

/-- The element `z = x y`. -/
def zEl : Mo355250Alg := ⟨0, 0, 0, 1⟩

lemma killer (n : Mo355250Alg) (hn : n ≠ 0) :
    ∃ r : Mo355250Alg, (n * r).a = 0 ∧ (n * r).b = 0 ∧ (n * r).c = 0 ∧ (n * r).d ≠ 0 := by
  by_cases ha : n.a = 0
  · by_cases hb : n.b = 0
    · by_cases hc : n.c = 0
      · refine ⟨1, ?_⟩
        simp only [mul_def, one_def, ha, hb, hc]
        refine ⟨by ring, by ring, by ring, ?_⟩
        intro hd
        apply hn
        apply Mo355250Alg.ext <;> simp [ha, hb, hc] <;> linarith
      · exact ⟨⟨0, 1, 0, 0⟩, by simp [ha, hb, hc]⟩
    · exact ⟨⟨0, 0, 1, 0⟩, by simp [ha, hb]⟩
  · exact ⟨zEl, by simp [zEl, ha]⟩

lemma unit_of_a (n : Mo355250Alg) (ha : n.a ≠ 0) : ∃ w : Mo355250Alg, n * w = 1 := by
  refine ⟨⟨1 / n.a, -n.b / n.a ^ 2, -n.c / n.a ^ 2, 3 * n.b * n.c / n.a ^ 3 - n.d / n.a ^ 2⟩, ?_⟩
  apply Mo355250Alg.ext <;> simp <;> field_simp <;> ring

lemma memAll (p : Mo355250Alg) : p ∈ OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) := by
  rw [Submodule.mem_span_singleton]
  exact ⟨op p, by rw [op_smul_eq_mul, one_mul]⟩

lemma mul_mem' (I : Submodule Mo355250Algᵐᵒᵖ Mo355250Alg) {n : Mo355250Alg} (hn : n ∈ I)
    (r : Mo355250Alg) : n * r ∈ I := by
  have := I.smul_mem (op r) hn
  rwa [op_smul_eq_mul] at this

theorem isTrace_d : OMA.S_mo_355250.IsTrace (K := ℚ)
    ({ toFun := fun p => p.d, map_add' := fun p q => rfl, map_smul' := fun r p => rfl } :
      Mo355250Alg →ₗ[ℚ] ℚ) := by
  intro I hI
  by_contra hne
  obtain ⟨n, hnI, hn0⟩ := (Submodule.ne_bot_iff I).mp hne
  obtain ⟨r, -, -, -, hd⟩ := killer n hn0
  exact hd (hI _ (mul_mem' I hnI r))

/-- Left multiplication by `z`, a right-module endomorphism of `1 A`. -/
def zMul : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) →ₗ[Mo355250Algᵐᵒᵖ]
    OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) where
  toFun m := ⟨zEl * m, memAll _⟩
  map_add' m n := Subtype.ext (mul_add zEl (m : Mo355250Alg) n)
  map_smul' r m := Subtype.ext
    (show zEl * ((m : Mo355250Alg) * r.unop) = (zEl * m) * r.unop from (mul_assoc _ _ _).symm)

lemma mem_ker_zMul (m : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) :
    m ∈ LinearMap.ker zMul ↔ (m : Mo355250Alg).a = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h2 := congrArg (fun q : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) => (q : Mo355250Alg).d) h
    simpa [zMul, zEl] using h2
  · intro h
    apply Subtype.ext
    show zEl * (m : Mo355250Alg) = 0
    apply Mo355250Alg.ext <;> simp [zEl, h]

lemma mem_range_zMul (m : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) :
    m ∈ LinearMap.range zMul ↔
      (m : Mo355250Alg).a = 0 ∧ (m : Mo355250Alg).b = 0 ∧ (m : Mo355250Alg).c = 0 := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    simp [zMul, zEl]
  · rintro ⟨ha, hb, hc⟩
    refine ⟨⟨⟨(m : Mo355250Alg).d, 0, 0, 0⟩, memAll _⟩, ?_⟩
    apply Subtype.ext
    show zEl * _ = (m : Mo355250Alg)
    apply Mo355250Alg.ext <;> simp [zEl, ha, hb, hc]

lemma eq_top_of_unit (N : Submodule Mo355250Algᵐᵒᵖ (OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)))
    (m : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) (hm : m ∈ N) (ha : (m : Mo355250Alg).a ≠ 0) :
    N = ⊤ := by
  obtain ⟨w, hw⟩ := unit_of_a _ ha
  rw [eq_top_iff]
  intro q _
  have := N.smul_mem (op (w * (q : Mo355250Alg))) hm
  convert this using 1
  apply Subtype.ext
  show (q : Mo355250Alg) = (m : Mo355250Alg) * (w * q)
  rw [← mul_assoc, hw, one_mul]

lemma ker_ne_top : LinearMap.ker zMul ≠ ⊤ := by
  intro h
  have : (⟨1, memAll 1⟩ : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) ∈ LinearMap.ker zMul :=
    h ▸ Submodule.mem_top
  rw [mem_ker_zMul] at this
  simp at this

lemma ker_isCoatom : IsCoatom (LinearMap.ker zMul) := by
  refine ⟨ker_ne_top, fun N hlt => ?_⟩
  obtain ⟨m, hmN, hmK⟩ := SetLike.exists_of_lt hlt
  rw [mem_ker_zMul] at hmK
  exact eq_top_of_unit N m hmN hmK

lemma jacobson_eq :
    Module.jacobson Mo355250Algᵐᵒᵖ (OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) =
      LinearMap.ker zMul := by
  apply le_antisymm
  · exact sInf_le ker_isCoatom
  · apply le_sInf
    intro N hN
    have hle : N ≤ LinearMap.ker zMul := by
      intro m hm
      rw [mem_ker_zMul]
      by_contra h
      exact hN.1 (eq_top_of_unit N m hm h)
    rcases (hN.le_iff).mp hle with h | h
    · exact absurd h ker_ne_top
    · exact h.le

lemma range_isAtom : IsAtom (LinearMap.range zMul) := by
  refine ⟨?_, fun N hlt => ?_⟩
  · rw [Submodule.ne_bot_iff]
    refine ⟨zMul ⟨1, memAll 1⟩, LinearMap.mem_range_self _ _, ?_⟩
    intro h
    have h2 := congrArg (fun q : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) => (q : Mo355250Alg).d) h
    simp [zMul, zEl] at h2
  · by_contra hne
    obtain ⟨m, hmN, hm0⟩ := (Submodule.ne_bot_iff N).mp hne
    obtain ⟨ha, hb, hc⟩ := (mem_range_zMul m).mp (hlt.le hmN)
    have hd : (m : Mo355250Alg).d ≠ 0 := by
      intro hd
      apply hm0
      apply Subtype.ext
      apply Mo355250Alg.ext <;> simp [ha, hb, hc, hd]
    apply hlt.not_ge
    intro q hq
    obtain ⟨qa, qb, qc⟩ := (mem_range_zMul q).mp hq
    have := N.smul_mem (op (⟨(q : Mo355250Alg).d / (m : Mo355250Alg).d, 0, 0, 0⟩ : Mo355250Alg)) hmN
    convert this using 1
    apply Subtype.ext
    show (q : Mo355250Alg) = (m : Mo355250Alg) * _
    apply Mo355250Alg.ext <;> simp [ha, hb, hc, qa, qb, qc] <;> field_simp

lemma socle_eq :
    OMA.S_mo_355250.socle Mo355250Algᵐᵒᵖ (OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg)) =
      LinearMap.range zMul := by
  apply le_antisymm
  · apply sSup_le
    intro N hN
    have hat : IsAtom N := isSimpleModule_iff_isAtom.mp hN
    have hinf : N ⊓ LinearMap.range zMul ≠ ⊥ := by
      obtain ⟨m, hmN, hm0⟩ := (Submodule.ne_bot_iff N).mp hat.1
      have hm0' : (m : Mo355250Alg) ≠ 0 := fun h => hm0 (Subtype.ext h)
      obtain ⟨r, ra, rb, rc, rd⟩ := killer _ hm0'
      rw [Submodule.ne_bot_iff]
      refine ⟨op r • m, ⟨N.smul_mem _ hmN, (mem_range_zMul _).mpr ⟨ra, rb, rc⟩⟩, ?_⟩
      intro h
      apply rd
      have h2 := congrArg (fun q : OMA.S_mo_355250.rightIdeal (1 : Mo355250Alg) => (q : Mo355250Alg).d) h
      exact h2
    rcases (hat.le_iff).mp (inf_le_left : N ⊓ LinearMap.range zMul ≤ N) with h | h
    · exact absurd h hinf
    · exact inf_eq_left.mp h
  · apply le_sSup
    exact isSimpleModule_iff_isAtom.mpr range_isAtom

lemma idem_eq_one (e : Mo355250Alg) (he : OMA.S_mo_355250.IsPrimitiveIdempotent e) : e = 1 := by
  obtain ⟨h1, h2, -⟩ := he
  have ha : e.a * e.a = e.a := congrArg Mo355250Alg.a h1
  have hb : e.a * e.b + e.b * e.a = e.b := congrArg Mo355250Alg.b h1
  have hc : e.a * e.c + e.c * e.a = e.c := congrArg Mo355250Alg.c h1
  have hd : e.a * e.d + e.d * e.a + e.b * e.c + 2 * e.c * e.b = e.d := congrArg Mo355250Alg.d h1
  have : e.a * (e.a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exfalso
    apply h2
    rw [h0] at hb hc hd
    have hb0 : e.b = 0 := by linarith
    have hc0 : e.c = 0 := by linarith
    rw [hb0, hc0] at hd
    apply Mo355250Alg.ext <;> simp [h0, hb0, hc0] <;> linarith
  · have h0' : e.a = 1 := by linarith
    rw [h0'] at hb hc hd
    have hb0 : e.b = 0 := by linarith
    have hc0 : e.c = 0 := by linarith
    rw [hb0, hc0] at hd
    apply Mo355250Alg.ext <;> simp [h0', hb0, hc0] <;> linarith

theorem weaklySymmetric : OMA.S_mo_355250.IsWeaklySymmetric Mo355250Alg := by
  intro e he
  obtain rfl := idem_eq_one e he
  exact ⟨(Submodule.quotEquivOfEq _ _ jacobson_eq) ≪≫ₗ zMul.quotKerEquivRange ≪≫ₗ
    LinearEquiv.ofEq _ _ socle_eq.symm⟩

end Mo355250Alg
end OMA.Helpers

open OMA.Helpers OMA.Helpers.Mo355250Alg in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355250.main) := by
  intro h
  obtain ⟨f, hf, hs⟩ := h ℚ Mo355250Alg ⟨_, isTrace_d⟩ weaklySymmetric
  have hz : f zEl ≠ 0 := by
    intro h0
    have hbot := hf (Submodule.span Mo355250Algᵐᵒᵖ {zEl}) (by
      intro p hp
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hp
      have e : r • zEl = (r.unop.a) • zEl := by
        rw [MulOpposite.smul_eq_mul_unop]
        apply Mo355250Alg.ext <;> simp [zEl]
      rw [e, map_smul, h0, smul_zero])
    have hmem : zEl ∈ Submodule.span Mo355250Algᵐᵒᵖ {zEl} := Submodule.mem_span_singleton_self _
    rw [hbot, Submodule.mem_bot] at hmem
    have h2 := congrArg Mo355250Alg.d hmem
    simp [zEl] at h2
  obtain ⟨s, hs0, hs1⟩ := hs ⟨0, 1, 1, 0⟩ ⟨0, 1, -2, 0⟩
  have e1 : (⟨0, 1, 1, 0⟩ * ⟨0, 1, -2, 0⟩ : Mo355250Alg) = 0 := by
    apply Mo355250Alg.ext <;> simp <;> norm_num
  have e2 : (⟨0, 1, -2, 0⟩ * ⟨0, 1, 1, 0⟩ : Mo355250Alg) = (-3 : ℚ) • zEl := by
    apply Mo355250Alg.ext <;> simp [zEl] <;> norm_num
  rw [e1, e2, map_zero, map_smul, smul_eq_mul] at hs1
  exact mul_ne_zero hs0 (mul_ne_zero (by norm_num) hz) hs1.symm
