import OMAStatements.S_mo_44237
import Mathlib
-- Credit: @pankajarm

namespace OMA.X173w6B

open OMA.S_mo_44237

theorem fd_add_neg (K : FieldData) (b : K.carrier) : K.add b (K.neg b) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg b

theorem vs_zero_smul {K : FieldData} (E : VecSpace K) (v : E.carrier) :
    E.smul K.zero v = E.zero := by
  have h1 : E.add (E.smul K.zero v) (E.smul K.zero v) = E.smul K.zero v := by
    rw [← E.add_smul, K.zero_add]
  have h2 := congrArg (E.add (E.neg (E.smul K.zero v))) h1
  rw [← E.add_assoc, E.add_left_neg, E.zero_add] at h2
  exact h2

theorem vs_smul_zero {K : FieldData} (E : VecSpace K) (a : K.carrier) :
    E.smul a E.zero = E.zero := by
  have h1 : E.add (E.smul a E.zero) (E.smul a E.zero) = E.smul a E.zero := by
    rw [← E.smul_add, E.zero_add]
  have h2 := congrArg (E.add (E.neg (E.smul a E.zero))) h1
  rw [← E.add_assoc, E.add_left_neg, E.zero_add] at h2
  exact h2

theorem vs_smul_cancel {K : FieldData} (E : VecSpace K) (a b : K.carrier) (v : E.carrier)
    (h : E.smul a v = E.smul b v) (hv : v ≠ E.zero) : a = b := by
  by_contra hab
  have hc : K.add a (K.neg b) ≠ K.zero := by
    intro hc
    apply hab
    have : K.add (K.add a (K.neg b)) b = K.add K.zero b := by rw [hc]
    rw [K.add_assoc, K.add_left_neg, K.zero_add, K.add_comm, K.zero_add] at this
    exact this
  have h0 : E.smul (K.add a (K.neg b)) v = E.zero := by
    rw [E.add_smul, h, ← E.add_smul, fd_add_neg, vs_zero_smul]
  apply hv
  have : E.smul (K.mul (K.inv (K.add a (K.neg b))) (K.add a (K.neg b))) v = v := by
    rw [K.mul_comm, K.mul_inv_cancel _ hc, E.one_smul]
  rw [← this, E.mul_smul, h0, vs_smul_zero]

theorem part1 : ∀ {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F),
      ∃ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1)
        (bwd : ImSub M.f1 × CokerQuot M.f1 → Coimage M.f1 × KerSub M.f1),
        (∀ p, bwd (fwd p) = p) ∧
        (∀ q, fwd (bwd q) = q) ∧
        (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) ∧
        (∀ c k, (fwd (c, k)).2 = M.f2 k) := by
  intro K E F M
  let g : Coimage M.f1 → ImSub M.f1 :=
    Quot.lift (fun x => (⟨M.f1.fn x, x, rfl⟩ : ImSub M.f1)) (by
      intro a b h; exact Subtype.ext h)
  refine ⟨fun p => (g p.1, M.f2 p.2),
    fun q => (Quot.mk (KerRel M.f1) (Classical.choose q.1.2), M.f2_inv q.2), ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, k⟩
    induction c using Quot.ind with
    | mk x =>
      refine Prod.ext ?_ (M.f2_left_inv k)
      apply Quot.sound
      exact Classical.choose_spec (g (Quot.mk (KerRel M.f1) x)).2
  · rintro ⟨y, q⟩
    simp only [M.f2_right_inv, Prod.mk.injEq, and_true]
    exact Subtype.ext (Classical.choose_spec y.2)
  · intro x k; rfl
  · intro c k; rfl

theorem part2 : ∀ {K : FieldData} {E F : VecSpace K} (M : CompleteMap2 E F) (lam : K.carrier),
      lam ≠ K.zero → lam ≠ K.one →
      (∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) →
      (∃ k2 : KerSub M.f1, k2.1 ≠ E.zero) →
      ∀ (fwd : Coimage M.f1 × KerSub M.f1 → ImSub M.f1 × CokerQuot M.f1),
        (∀ x k, (fwd (Quot.mk (KerRel M.f1) x, k)).1.1 = M.f1.fn x) →
        (∀ c k, (fwd (c, k)).2 = M.f2 k) →
        ¬ ∃ mu : K.carrier,
          ∀ (p : Coimage M.f1 × KerSub M.f1),
            ((fwd p).1, smulCoker M.f1 lam (fwd p).2) =
            (smulIm M.f1 mu (fwd p).1, smulCoker M.f1 mu (fwd p).2) := by
  intro K E F M lam _ hl1 ⟨x1, hx1⟩ ⟨k2, hk2⟩ fwd h1 h2 ⟨mu, hmu⟩
  have hp := hmu (Quot.mk (KerRel M.f1) x1, k2)
  rw [Prod.mk.injEq] at hp
  obtain ⟨ha, hb⟩ := hp
  have ha' := congrArg Subtype.val ha
  have e1 : (smulIm M.f1 mu (fwd (Quot.mk (KerRel M.f1) x1, k2)).1).1 =
      F.smul mu (fwd (Quot.mk (KerRel M.f1) x1, k2)).1.1 := rfl
  rw [e1, h1] at ha'
  have hmu1 : K.one = mu := by
    apply vs_smul_cancel F K.one mu _ _ hx1
    rw [F.one_smul]; exact ha'
  rw [h2 (Quot.mk (KerRel M.f1) x1) k2] at hb
  have s1 := M.f2_smul lam k2
  have s2 := M.f2_smul mu k2
  have hb' : M.f2 ⟨E.smul lam k2.1, by
      rw [M.f1.map_smul, k2.2]; exact vs_smul_zero F lam⟩ =
      M.f2 ⟨E.smul mu k2.1, by rw [M.f1.map_smul, k2.2]; exact vs_smul_zero F mu⟩ := by
    rw [s1, s2]; exact hb
  have hb2 := congrArg M.f2_inv hb'
  have hb4 := ((M.f2_left_inv _).symm.trans hb2).trans (M.f2_left_inv _)
  have hb3 := congrArg Subtype.val hb4
  have := vs_smul_cancel E lam mu k2.1 hb3 hk2
  exact hl1 (this.trans hmu1.symm)

theorem part3 : ∀ (B : BundleDetModel) (E F : B.Bundle) (D : B.Pic.carrier),
      B.det F = B.Pic.add (B.det E) D →
      D ≠ B.Pic.zero →
      ¬ B.Iso E F := by
  intro B E F D hF hD hI
  apply hD
  have h := B.det_of_iso E F hI
  rw [hF] at h
  have h2 := congrArg (B.Pic.add (B.Pic.neg (B.det E))) h
  rw [← B.Pic.add_assoc, B.Pic.add_left_neg, B.Pic.zero_add] at h2
  exact h2.symm

def QF : FieldData where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := fun a => -a
  mul := (· * ·)
  inv := fun a => a⁻¹
  zero_ne_one := zero_ne_one
  add_assoc := fun a b c => add_assoc a b c
  add_comm := fun a b => add_comm a b
  zero_add := fun a => zero_add a
  add_left_neg := fun a => neg_add_cancel a
  mul_assoc := fun a b c => mul_assoc a b c
  mul_comm := fun a b => mul_comm a b
  one_mul := fun a => one_mul a
  left_distrib := fun a b c => mul_add a b c
  mul_inv_cancel := fun a h => mul_inv_cancel₀ h

def QV : VecSpace QF where
  carrier := ℚ × ℚ
  zero := 0
  add := (· + ·)
  neg := fun a => -a
  smul := fun (a : ℚ) (v : ℚ × ℚ) => a • v
  add_assoc := fun (a b c : ℚ × ℚ) => add_assoc a b c
  add_comm := fun (a b : ℚ × ℚ) => add_comm a b
  zero_add := fun (a : ℚ × ℚ) => zero_add a
  add_left_neg := fun (a : ℚ × ℚ) => neg_add_cancel a
  smul_add := fun (a : ℚ) (u v : ℚ × ℚ) => smul_add a u v
  add_smul := fun (a b : ℚ) (v : ℚ × ℚ) => add_smul a b v
  mul_smul := fun (a b : ℚ) (v : ℚ × ℚ) => mul_smul a b v
  one_smul := fun (v : ℚ × ℚ) => one_smul ℚ v

def QL : LinMap QV QV where
  fn := fun (v : ℚ × ℚ) => (v.1, (0:ℚ))
  map_zero := rfl
  map_add := fun (u v : ℚ × ℚ) => by
    show ((u + v).1, (0:ℚ)) = (u.1, (0:ℚ)) + (v.1, (0:ℚ)); ext <;> simp
  map_smul := fun (a : ℚ) (v : ℚ × ℚ) => by
    show ((a • v).1, (0:ℚ)) = a • (v.1, (0:ℚ)); ext <;> simp

def QM : CompleteMap2 QV QV where
  f1 := QL
  f2 := fun x => Quot.mk (CokerRel QL) x.1
  f2_inv := Quot.lift (fun y => (⟨((0:ℚ), (y : ℚ × ℚ).2), rfl⟩ : KerSub QL)) (by
    intro y1 y2 ⟨x, hx⟩
    apply Subtype.ext
    have := congrArg Prod.snd hx
    change y1.2 + -y2.2 = 0 at this
    show ((0:ℚ), y1.2) = ((0:ℚ), y2.2)
    ext
    · rfl
    · show y1.2 = y2.2; linarith)
  f2_left_inv := by
    intro x
    apply Subtype.ext
    have := congrArg Prod.fst x.2
    change x.1.1 = 0 at this
    show ((0:ℚ), x.1.2) = x.1
    ext
    · exact this.symm
    · rfl
  f2_right_inv := by
    intro y
    induction y using Quot.ind with
    | mk y =>
      apply Quot.sound
      obtain ⟨y1, y2⟩ := (y : ℚ × ℚ)
      refine ⟨((-y1 : ℚ), (0:ℚ)), ?_⟩
      show ((0:ℚ), y2) + -(y1, y2) = (-y1, (0:ℚ))
      ext <;> simp
  f2_zero := rfl
  f2_smul := fun _ _ => rfl

def QB : BundleDetModel where
  Pic := { carrier := ℤ, zero := 0, add := (· + ·), neg := fun a => -a,
           add_assoc := fun a b c => add_assoc a b c, add_comm := fun a b => add_comm a b,
           zero_add := fun a => zero_add a, add_left_neg := fun a => neg_add_cancel a }
  Bundle := ℤ
  Iso := fun a b => a = b
  det := fun a => a
  det_of_iso := fun _ _ h => h

theorem part4 : ∃ (K : FieldData) (E F : VecSpace K) (M : CompleteMap2 E F) (lam : K.carrier)
       (B : BundleDetModel) (Eb Fb : B.Bundle) (D : B.Pic.carrier),
      lam ≠ K.zero ∧ lam ≠ K.one ∧
      (∃ x1 : E.carrier, M.f1.fn x1 ≠ F.zero) ∧
      (∃ k2 : KerSub M.f1, k2.1 ≠ E.zero) ∧
      B.det Fb = B.Pic.add (B.det Eb) D ∧
      D ≠ B.Pic.zero ∧
      ¬ B.Iso Eb Fb := by
  refine ⟨QF, QV, QV, QM, (2:ℚ), QB, (0:ℤ), (2:ℤ), (2:ℤ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (2:ℚ) ≠ 0; norm_num
  · show (2:ℚ) ≠ 1; norm_num
  · refine ⟨((1:ℚ), (0:ℚ)), ?_⟩
    show ((1:ℚ), (0:ℚ)) ≠ 0
    intro h; have := congrArg Prod.fst h; simp at this
  · refine ⟨⟨((0:ℚ), (1:ℚ)), rfl⟩, ?_⟩
    show ((0:ℚ), (1:ℚ)) ≠ 0
    intro h; have := congrArg Prod.snd h; simp at this
  · show (2:ℤ) = 0 + 2; norm_num
  · show (2:ℤ) ≠ 0; norm_num
  · show ¬ ((0:ℤ) = 2); norm_num

end OMA.X173w6B

theorem OMA.solution : type_of% @OMA.S_mo_44237.main :=
  ⟨OMA.X173w6B.part1, OMA.X173w6B.part2, OMA.X173w6B.part3, OMA.X173w6B.part4⟩
