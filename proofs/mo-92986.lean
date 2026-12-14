import OMAStatements.S_mo_92986
import Mathlib

theorem q0 {n : ℕ} {D : Type} [AddCommGroup D] (f g : ZMod n →+ D) (h : f 1 = g 1) :
    f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [← zsmul_one, map_zsmul, map_zsmul, h]

theorem q1 (p : ℕ) : p ∣ p ^ 2 := ⟨p, sq p⟩

open OMA.S_mo_92986 in
theorem q2 (p : ℕ) (i : ZMod p) (x : ZMod (p ^ 2)) :
    projection p i x = i * ZMod.castHom (q1 p) (ZMod p) x := rfl

open OMA.S_mo_92986 in
theorem q3 (p : ℕ) [NeZero p] (a : ZMod p) :
    inclusion p a = ((a.val * p : ℕ) : ZMod (p ^ 2)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast]
  rw [inclusion, ZMod.lift_coe]
  simp [nsmul_eq_mul, mul_comm]

theorem q4 (p : ℕ) [NeZero p] (hp : 0 < p) (s : ZMod (p ^ 2))
    (h : (p : ZMod (p ^ 2)) * s = 0) : ZMod.castHom (q1 p) (ZMod p) s = 0 := by
  have hs : s = ((s.val : ℕ) : ZMod (p ^ 2)) := (ZMod.natCast_zmod_val s).symm
  rw [hs, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  rw [hs, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hp (by rw [← sq]; exact h)

open OMA.S_mo_92986 in
theorem OMA.solution : type_of% @OMA.S_mo_92986.main := by
  intro p hp
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hp0 : 0 < p := hp.out.pos
  have hι1 : inclusion p 1 = (p : ZMod (p ^ 2)) := by
    rw [q3]
    simp [ZMod.val_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [q3, ZMod.natCast_eq_zero_iff, sq] at ha
    have h1 : p ∣ a.val := Nat.dvd_of_mul_dvd_mul_right hp0 ha
    have h2 : a.val < p := ZMod.val_lt a
    have h3 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 h2
    exact (ZMod.val_eq_zero a).mp h3
  · intro i
    refine ⟨?_, ?_⟩
    · apply q0
      rw [AddMonoidHom.comp_apply, hι1, q2, map_natCast, ZMod.natCast_self, mul_zero]
      rfl
    · intro D _ g hg
      have hgp : (p : ℤ) • g 1 = 0 := by
        have := congrArg (fun f => f 1) hg
        simp only [AddMonoidHom.comp_apply, hι1, AddMonoidHom.zero_apply] at this
        rw [← this, natCast_zsmul, ← map_nsmul, nsmul_one]
      let L : ZMod p →+ D := ZMod.lift p ⟨zmultiplesHom D (g 1), by
        rw [zmultiplesHom_apply]; exact hgp⟩
      have hL1 : L 1 = g 1 := by
        have : L ((1 : ℤ) : ZMod p) = g 1 := by
          rw [ZMod.lift_coe]; simp
        simpa using this
      let u : ZMod p →+ D := L.comp (AddMonoidHom.mulLeft ((i⁻¹ : (ZMod p)ˣ) : ZMod p))
      have hpre : projection p i (((i⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod (p ^ 2)) = 1 := by
        rw [q2, map_natCast, ZMod.natCast_zmod_val, Units.mul_inv]
      have hu : u.comp (projection p i) = g := by
        apply q0
        rw [AddMonoidHom.comp_apply, q2, map_one, mul_one]
        show L (((i⁻¹ : (ZMod p)ˣ) : ZMod p) * i) = g 1
        rw [Units.inv_mul, hL1]
      refine ⟨u, hu, ?_⟩
      intro u' hu'
      apply q0
      have e1 := congrArg (fun f => f (((i⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod (p ^ 2))) hu'
      have e2 := congrArg (fun f => f (((i⁻¹ : (ZMod p)ˣ) : ZMod p).val : ZMod (p ^ 2))) hu
      simp only [AddMonoidHom.comp_apply, hpre] at e1 e2
      rw [e1, e2]
  · intro i j
    refine ⟨?_, ?_⟩
    · refine ⟨{ toFun := fun y => ((j : ZMod p) * ((i⁻¹ : (ZMod p)ˣ) : ZMod p)) * y
                invFun := fun y => ((i : ZMod p) * ((j⁻¹ : (ZMod p)ˣ) : ZMod p)) * y
                left_inv := fun y => by
                  show (i : ZMod p) * ↑j⁻¹ * (↑j * ↑i⁻¹ * y) = y
                  rw [show (i : ZMod p) * ↑j⁻¹ * (↑j * ↑i⁻¹ * y) =
                    (↑i * ↑i⁻¹) * ((↑j⁻¹ * ↑j) * y) by ring, Units.mul_inv, Units.inv_mul,
                    one_mul, one_mul]
                right_inv := fun y => by
                  show (j : ZMod p) * ↑i⁻¹ * (↑i * ↑j⁻¹ * y) = y
                  rw [show (j : ZMod p) * ↑i⁻¹ * (↑i * ↑j⁻¹ * y) =
                    (↑j * ↑j⁻¹) * ((↑i⁻¹ * ↑i) * y) by ring, Units.mul_inv, Units.inv_mul,
                    one_mul, one_mul]
                map_add' := fun y z => by ring }, ?_⟩
      apply AddMonoidHom.ext
      intro x
      show (j : ZMod p) * ↑i⁻¹ * projection p i x = projection p j x
      rw [q2, q2,
        show (j : ZMod p) * ↑i⁻¹ * (↑i * ZMod.castHom (q1 p) (ZMod p) x) =
          ↑j * (↑i⁻¹ * ↑i) * ZMod.castHom (q1 p) (ZMod p) x by ring,
        Units.inv_mul, mul_one]
    · constructor
      · rintro ⟨e, he1, he2⟩
        have h1 := congrArg (fun f => f 1) he1
        have h2 := congrArg (fun f => f 1) he2
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hι1] at h1 h2
        have hpe : (p : ZMod (p ^ 2)) * (e 1 - 1) = 0 := by
          have : e (p : ZMod (p ^ 2)) = (p : ℕ) • e 1 := by
            rw [← map_nsmul, nsmul_one]
          rw [this, nsmul_eq_mul] at h1
          rw [mul_sub, h1, mul_one, sub_self]
        have hk := q4 p hp0 _ hpe
        rw [map_sub, sub_eq_zero, (ZMod.castHom (q1 p) (ZMod p)).map_one] at hk
        rw [q2, q2, hk, (ZMod.castHom (q1 p) (ZMod p)).map_one,
          mul_one, mul_one] at h2
        exact (Units.ext h2).symm
      · rintro rfl
        exact ⟨AddEquiv.refl _, AddMonoidHom.ext fun x => rfl, AddMonoidHom.ext fun x => rfl⟩
