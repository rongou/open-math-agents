import OMAStatements.S_mo_135303
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_135303

namespace OMA.X185w7A

section DGA

variable {R : Type*} [Ring R] {d σ : R → R}

theorem selfAdd {R : Type*} [Ring R] {x : R} (h : x = x + x) : x = 0 :=
  calc x = (x + x) - x := by abel
    _ = 0 := by rw [← h, sub_self]

theorem dZero (h : IsParityDGA d σ) : d 0 = 0 := by
  have := h.1 0 0
  rw [add_zero] at this
  exact selfAdd this

theorem dNeg (h : IsParityDGA d σ) (x : R) : d (-x) = -d x := by
  have := h.1 x (-x)
  rw [add_neg_cancel, dZero h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem dSub (h : IsParityDGA d σ) (x y : R) : d (x - y) = d x - d y := by
  rw [sub_eq_add_neg, h.1, dNeg h, ← sub_eq_add_neg]

theorem sZero (h : IsParityDGA d σ) : σ 0 = 0 := by
  have := h.2.2.1 0 0
  rw [add_zero] at this
  exact selfAdd this

theorem sNeg (h : IsParityDGA d σ) (x : R) : σ (-x) = -σ x := by
  have := h.2.2.1 x (-x)
  rw [add_neg_cancel, sZero h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem sSub (h : IsParityDGA d σ) (x y : R) : σ (x - y) = σ x - σ y := by
  rw [sub_eq_add_neg, h.2.2.1, sNeg h, ← sub_eq_add_neg]

theorem dOne (h : IsParityDGA d σ) : d 1 = 0 := by
  have := h.2.2.2.2.2.2.2 1 1
  simp only [mul_one, h.2.1, one_mul] at this
  exact selfAdd this

theorem dTwo (h : IsParityDGA d σ) : d 2 = 0 := by
  rw [← one_add_one_eq_two, h.1, dOne h, add_zero]

theorem sTwo (h : IsParityDGA d σ) : σ 2 = 2 := by
  rw [← one_add_one_eq_two, h.2.2.1, h.2.1]

theorem sD (h : IsParityDGA d σ) (x : R) : σ (d x) = -d (σ x) := by
  rw [h.2.2.2.2.2.1, neg_neg]

theorem partOne (h : IsParityDGA d σ) (a b : R) (hsa : σ a = -a) (hda : d a = 0)
    (hsb : σ b = -b) (hdb : d b = superComm 3 3 a a) :
    d (masseyCube a b) = 0 ∧
    masseyCube a b = -masseyTriple σ a a b b ∧
    (∀ b' : R, d b' = superComm 3 3 a a →
      masseyCube a b' - masseyCube a b = superComm 3 5 a (b' - b) ∧
      d (b' - b) = 0) ∧
    (∀ w : R, σ w = w →
      let a' := a + d w
      let b' := b + 2 * (w * a - a * w + w * d w)
      σ a' = -a' ∧ d a' = 0 ∧ σ b' = -b' ∧ d b' = superComm 3 3 a' a' ∧
      masseyCube a' b' - masseyCube a b =
        d (w * b - b * w + 2 * (w * w * a - w * a * w + w * w * d w))) := by
  obtain ⟨hadd, hs1, hsadd, hsmul, hss, hds, hdd, hdmul⟩ := id h
  have hsc33 : ∀ x y : R, superComm 3 3 x y = x * y + y * x := fun x y => by
    simp [superComm]
  have hsc35 : ∀ x y : R, superComm 3 5 x y = x * y + y * x := fun x y => by
    simp [superComm]
  rw [hsc33] at hdb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [masseyCube, hsc35, hadd, hdmul, hda, hdb, hsa, hsb]
    noncomm_ring
  · simp only [masseyCube, masseyTriple, hsc35, hsa]
    noncomm_ring
  · intro b' hb'
    rw [hsc33] at hb'
    refine ⟨?_, ?_⟩
    · simp only [masseyCube, hsc35]; noncomm_ring
    · rw [dSub h, hb', hdb, sub_self]
  · intro w hw
    simp only
    have hsdw : σ (d w) = -d w := by rw [sD h, hw]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsadd, hsa, hsdw]; abel
    · rw [hadd, hda, hdd, add_zero]
    · simp only [hsadd, hsmul, sSub h, sTwo h, hsa, hsb, hw, hsdw]
      noncomm_ring
    · simp only [hsc33, hadd, hdmul, dSub h, dTwo h, sTwo h, hsmul, hw, hda, hdd, hdb, hsa]
      noncomm_ring
    · simp only [masseyCube, hsc35, hadd, hdmul, dSub h, dTwo h, sTwo h, hsmul, hw, hda, hdd,
        hdb, hsa, hsb, hsdw, sSub h]
      noncomm_ring

theorem partTwo (h : IsParityDGA d σ) (x y z u v : R) (hx : d x = 0) (hy : d y = 0)
    (hz : d z = 0) (hu : d u = x * y) (hv : d v = y * z) :
    d (masseyTriple σ x z u v) = 0 ∧
    (∀ u' v' : R, d u' = x * y → d v' = y * z →
      masseyTriple σ x z u' v' - masseyTriple σ x z u v =
        σ x * (v' - v) - (u' - u) * z ∧
      d (u' - u) = 0 ∧ d (v' - v) = 0) ∧
    (∀ w : R,
      d (u + w * y) = (x + d w) * y ∧
      masseyTriple σ (x + d w) z (u + w * y) v - masseyTriple σ x z u v =
        -d (σ w * v)) ∧
    (σ u = -(σ x * σ y) → ∀ w : R,
      d (v + σ y * w) = y * (z + d w) ∧
      masseyTriple σ x (z + d w) u (v + σ y * w) - masseyTriple σ x z u v =
        -d (σ u * w)) := by
  obtain ⟨hadd, hs1, hsadd, hsmul, hss, hds, hdd, hdmul⟩ := id h
  have hsx : d (σ x) = 0 := by rw [hds, hx, sZero h, neg_zero]
  have hsy : d (σ y) = 0 := by rw [hds, hy, sZero h, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [masseyTriple, dSub h, hdmul, hsx, hss, hv, hu, hz]
    noncomm_ring
  · intro u' v' hu' hv'
    refine ⟨?_, ?_, ?_⟩
    · simp only [masseyTriple]; noncomm_ring
    · rw [dSub h, hu', hu, sub_self]
    · rw [dSub h, hv', hv, sub_self]
  · intro w
    refine ⟨?_, ?_⟩
    · rw [hadd, hdmul, hu, hy, mul_zero, add_zero, add_mul]
    · simp only [masseyTriple, hsadd, hdmul, hds, hss, hv, dNeg h]
      noncomm_ring
  · intro _ w
    refine ⟨?_, ?_⟩
    · rw [hadd, hdmul, hv, hsy, zero_mul, zero_add, hss, mul_add]
    · simp only [masseyTriple, hdmul, hds, hss, hu, hsmul, dNeg h]
      noncomm_ring

end DGA

theorem partThree {R : Type*} [Ring R] :
    (∀ x y z : R,
      superComm 1 2 x (superComm 1 1 y z) +
      superComm 1 2 y (superComm 1 1 z x) +
      superComm 1 2 z (superComm 1 1 x y) = 0) ∧
    (∀ (d σ : R → R), IsParityDGA d σ →
      ∀ x y : R, σ x = -x → σ y = -y →
        d (superComm 1 1 x y) = superComm 2 1 (d x) y - superComm 1 2 x (d y)) := by
  have h12 : ∀ x y : R, superComm 1 2 x y = x * y - y * x := fun x y => by simp [superComm]
  have h21 : ∀ x y : R, superComm 2 1 x y = x * y - y * x := fun x y => by simp [superComm]
  have h11 : ∀ x y : R, superComm 1 1 x y = x * y + y * x := fun x y => by simp [superComm]
  refine ⟨?_, ?_⟩
  · intro x y z
    simp only [h12, h11]; noncomm_ring
  · intro d σ h x y hx hy
    simp only [h12, h11, h21, h.1, h.2.2.2.2.2.2.2, hx, hy]
    noncomm_ring

theorem partFour {R : Type*} [CommRing R] (d₃ : R → R) (hd : IsDerivation d₃)
    (t u : R) (htu : d₃ t = u) :
    (∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u) ∧
    (∀ {M : Type*} [AddCommGroup M] (d₅ : R →+ M),
      (∀ x, d₅ (d₃ x) = 0) →
      ∀ k : ℕ, (k + 1) • d₅ (t ^ k * u) = 0) := by
  have key : ∀ k : ℕ, d₃ (t ^ (k + 1)) = ((k + 1 : ℕ) : R) * t ^ k * u := by
    intro k
    induction k with
    | zero => simp [htu]
    | succ k ih =>
      rw [pow_succ, hd.2, ih, htu]
      push_cast
      ring
  refine ⟨key, ?_⟩
  intro M _ d₅ h5 k
  rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← key k, h5]

end OMA.X185w7A

theorem OMA.solution : type_of% @OMA.S_mo_135303.main :=
  ⟨fun d σ h a b hsa hda hsb hdb => OMA.X185w7A.partOne h a b hsa hda hsb hdb,
   fun d σ h x y z u v hx hy hz hu hv => OMA.X185w7A.partTwo h x y z u v hx hy hz hu hv,
   OMA.X185w7A.partThree,
   fun d₃ hd t u htu => OMA.X185w7A.partFour d₃ hd t u htu⟩
