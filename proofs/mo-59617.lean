import OMAStatements.S_mo_59617
import Mathlib

namespace MO59617
open OMA.S_mo_59617 Multiplicative
open SemidirectProduct (inl inr rightHom rightHom_inl rightHom_inr inl_left_mul_inr_right inl_aut inl_injective hom_ext)

abbrev N := Multiplicative (ZMod 11)
abbrev C := Multiplicative (ZMod 5)

def c (w : ZMod 5) : ZMod 11 := 3 ^ w.val
def d (w : ZMod 5) : ZMod 11 := 4 ^ w.val

lemma cd : ∀ w : ZMod 5, c w * d w = 1 := by decide
lemma dc : ∀ w : ZMod 5, d w * c w = 1 := by decide
lemma cmul : ∀ a b : ZMod 5, c (a + b) = c a * c b := by decide
lemma c0 : c 0 = 1 := by decide
lemma c_eq_three : ∀ w : ZMod 5, c w = 3 → w = 1 := by decide

def act (w : ZMod 5) : MulAut N where
  toFun u := ofAdd (c w * toAdd u)
  invFun u := ofAdd (d w * toAdd u)
  left_inv u := by
    simp only [toAdd_ofAdd, ← mul_assoc, dc, one_mul, ofAdd_toAdd]
  right_inv u := by
    simp only [toAdd_ofAdd, ← mul_assoc, cd, one_mul, ofAdd_toAdd]
  map_mul' u v := by
    simp only [toAdd_mul, mul_add, ofAdd_add]

lemma act_apply (w : ZMod 5) (u : N) : act w u = ofAdd (c w * toAdd u) := rfl

def ψ : C →* MulAut N where
  toFun w := act (toAdd w)
  map_one' := by
    ext u; simp [act_apply, c0]
  map_mul' a b := by
    ext u
    simp only [MulAut.mul_apply, act_apply, toAdd_mul, toAdd_ofAdd, cmul, mul_assoc]

abbrev G := N ⋊[ψ] C

instance : Finite G := Finite.of_equiv _ SemidirectProduct.equivProd.symm

def x : G := inl (ofAdd 1)
def y : G := inr (ofAdd 1)

lemma gen11 (u : N) : (ofAdd (1 : ZMod 11)) ^ (toAdd u).val = u := by
  apply toAdd.injective
  simp [toAdd_pow, ZMod.natCast_zmod_val]

lemma gen5 (w : C) : (ofAdd (1 : ZMod 5)) ^ (toAdd w).val = w := by
  apply toAdd.injective
  simp [toAdd_pow, ZMod.natCast_zmod_val]

lemma inl_eq (u : N) : (inl u : G) = x ^ (toAdd u).val := by
  rw [x, ← map_pow, gen11]

lemma inr_eq (w : C) : (inr w : G) = y ^ (toAdd w).val := by
  rw [y, ← map_pow, gen5]

lemma x_pow : x ^ 11 = 1 := by decide

lemma conj : y * x * y⁻¹ = x ^ 3 := by
  rw [x, y, ← map_inv, ← inl_aut, ← map_pow]
  congr 1

lemma closure_xy : Subgroup.closure (Set.range ![x, y]) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hx : x ∈ Subgroup.closure (Set.range ![x, y]) := Subgroup.subset_closure ⟨0, rfl⟩
  have hy : y ∈ Subgroup.closure (Set.range ![x, y]) := Subgroup.subset_closure ⟨1, rfl⟩
  rw [← inl_left_mul_inr_right g, inl_eq, inr_eq]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hx _) (Subgroup.pow_mem _ hy _)

lemma eleven_smul : ∀ t : ZMod 5, (11 : ℕ) • t = 0 → t = 0 := by decide
lemma two_smul' : ∀ t : ZMod 5, (2 : ℕ) • t = 0 → t = 0 := by decide

/-- every automorphism of `G` induces the identity on `G / C₁₁ ≅ C₅` -/
lemma key (φ : G ≃* G) (g : G) :
    rightHom (φ g) = rightHom g := by
  -- `φ x` lies in `C₁₁`
  have hx1 : rightHom (φ x) = 1 := by
    apply toAdd.injective
    apply eleven_smul
    rw [← toAdd_pow, ← map_pow, ← map_pow, x_pow, map_one, map_one]
    rfl
  set u : N := (φ x).left
  have hφx : φ x = inl u := by
    rw [← inl_left_mul_inr_right (φ x)]
    have : (φ x).right = 1 := hx1
    rw [this, map_one, mul_one]
  have hu0 : toAdd u ≠ 0 := by
    intro h0
    have : u = 1 := by apply toAdd.injective; rw [h0]; rfl
    have hx' : φ x = 1 := by rw [hφx, this, map_one]
    have : x = 1 := by simpa using hx'
    have : (ofAdd (1 : ZMod 11)) = 1 := inl_injective (by rw [← x, this, map_one])
    exact absurd this (by decide)
  set v : N := (φ y).left
  set w : C := (φ y).right
  have hφy : φ y = inl v * inr w :=
    (inl_left_mul_inr_right (φ y)).symm
  have hrel : φ y * φ x * (φ y)⁻¹ = (φ x) ^ 3 := by
    rw [← map_mul, ← map_inv, ← map_mul, conj, map_pow]
  rw [hφy, hφx, mul_inv_rev, ← map_pow] at hrel
  have h2 : inl v * inr w * inl u *
      ((inr w)⁻¹ * (inl v)⁻¹) =
      (inl (ψ w u) : G) := by
    rw [← map_inv, ← map_inv]
    calc _ = inl v * (inr w * inl u *
            inr w⁻¹) * inl v⁻¹ := by simp only [mul_assoc]
      _ = inl (v * ψ w u * v⁻¹) := by
          rw [← inl_aut, ← map_mul, ← map_mul]
      _ = _ := by congr 1; rw [mul_comm v, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2] at hrel
  have h3 : ψ w u = u ^ 3 := inl_injective hrel
  have h4 : c (toAdd w) * toAdd u = 3 * toAdd u := by
    have := congrArg toAdd h3
    rw [toAdd_pow] at this
    simpa [ψ, act_apply, nsmul_eq_mul] using this
  have canc : ∀ a t : ZMod 11, t ≠ 0 → a * t = 3 * t → a = 3 := by decide
  have h5 : c (toAdd w) = 3 := canc _ _ hu0 h4
  have hw : w = ofAdd 1 := by
    have := c_eq_three _ h5
    apply toAdd.injective; rw [this]; rfl
  -- conclude by generation
  have hF : (rightHom.comp φ.toMonoidHom : G →* C) =
      rightHom := by
    apply hom_ext
    · refine MonoidHom.ext fun u' => ?_
      show rightHom (φ (inl u')) =
        rightHom (inl u' : G)
      rw [rightHom_inl, inl_eq, map_pow, map_pow, hx1, one_pow]
    · refine MonoidHom.ext fun w' => ?_
      show rightHom (φ (inr w')) =
        rightHom (inr w' : G)
      have : rightHom (φ y) = ofAdd 1 := hw
      rw [rightHom_inr, inr_eq, map_pow, map_pow, this, gen5]
  exact congrArg (fun F : G →* C => F g) hF

lemma card_G : Nat.card G = 55 := by
  rw [SemidirectProduct.card]
  simp [Nat.card_eq_fintype_card, ZMod.card]

theorem disproof : ¬ (type_of% @OMA.S_mo_59617.main) := by
  intro h
  obtain ⟨φ, hcl⟩ := h 3 Nat.prime_three le_rfl G (by rw [card_G]; norm_num) 2 (by norm_num)
    ![x, y] closure_xy
  set K := Subgroup.normalClosure (Set.range fun i => ![x, y] i * (φ (![x, y] i))⁻¹)
  have hle : K ≤ rightHom.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, key, mul_inv_cancel]
  let f : G ⧸ K →* C := QuotientGroup.lift K rightHom hle
  have hS : {z : G ⧸ K | orderOf z ∣ 3 - 1} ⊆ (f.ker : Set (G ⧸ K)) := by
    intro z hz
    have h2 : orderOf (f z) ∣ 2 := (orderOf_map_dvd f z).trans hz
    have h3 : f z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp h2
    show f z = 1
    apply toAdd.injective
    apply two_smul'
    rw [← toAdd_pow, h3]; rfl
  have htop : (⊤ : Subgroup (G ⧸ K)) ≤ f.ker := by
    rw [← hcl]; exact (Subgroup.closure_le _).mpr hS
  have hy : f (QuotientGroup.mk y) = 1 := htop (Subgroup.mem_top _)
  have : f (QuotientGroup.mk y) = ofAdd 1 := by
    simp [f, y]
  rw [this] at hy
  exact absurd hy (by decide)

end MO59617

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59617.main) := MO59617.disproof
