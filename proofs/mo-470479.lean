import OMAStatements.S_mo_470479
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_470479 Polynomial

namespace OMA.P_mo_470479

lemma root_bound {K : Type*} [Field K] {p : Polynomial K} (hp : p ≠ 0)
    (S : Finset K) (hS : ∀ x ∈ S, p.eval x = 0) : S.card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hp).2 (hS x (Finset.mem_def.mpr hx))

lemma separates {k B Ω : Type*} [Field k] [Infinite k] [CommRing B] [Field Ω]
    (sB : k →+* B) (sΩ : k →+* Ω) (S : Finset (B →+* Ω))
    (h : ∀ φ ∈ S, φ.comp sB = sΩ) : ∃ b : B, Set.InjOn (fun φ : B →+* Ω => φ b) ↑S := by
  classical
  letI : Algebra k B := sB.toAlgebra
  let J := {p : S × S // p.1 ≠ p.2}
  let E (p : J) : Submodule k B :=
    { carrier := {b | p.1.1.val b = p.1.2.val b}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change _ = _ at hx hy
        change p.1.1.val (x + y) = p.1.2.val (x + y)
        rw [map_add, map_add, hx, hy]
      smul_mem' := by
        intro a x hx
        change p.1.1.val x = p.1.2.val x at hx
        change p.1.1.val (sB a * x) = p.1.2.val (sB a * x)
        have h₁ := DFunLike.congr_fun (h _ p.1.1.property) a
        have h₂ := DFunLike.congr_fun (h _ p.1.2.property) a
        change p.1.1.val (sB a) = sΩ a at h₁
        change p.1.2.val (sB a) = sΩ a at h₂
        rw [map_mul, map_mul, h₁, h₂, hx] }
  by_contra! hn
  have cover : (⋃ p : J, (E p : Set B)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro b
    have hb := hn b
    simp only [Set.InjOn] at hb
    push_neg at hb
    obtain ⟨φ, hφ, ψ, hψ, he, hn⟩ := hb
    exact Set.mem_iUnion.mpr ⟨⟨(⟨φ, hφ⟩, ⟨ψ, hψ⟩), fun hh => hn (congrArg Subtype.val hh)⟩, he⟩
  obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  apply p.property
  apply Subtype.ext
  ext b
  have hb : b ∈ E p := by rw [hp]; exact Submodule.mem_top
  exact hb

end OMA.P_mo_470479

open OMA.P_mo_470479

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_470479.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ h2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      unfold nodalCubic nodalNorm
      dsimp
      ring
    · rintro ⟨x, y⟩ hp hn
      change y ^ 2 = x ^ 2 * (x + 1) at hp
      have hx : x ≠ 0 := by
        rintro rfl
        have hy : y ^ 2 = 0 := by simpa using hp
        exact hn (by simp [sq_eq_zero_iff.mp hy])
      have ht : (y / x) ^ 2 - 1 = x := by
        rw [div_pow, hp, mul_comm (x ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]
        ring
      refine ⟨y / x, ?_, ?_⟩
      · simp [nodalNorm, ht, div_mul_cancel₀ _ hx]
      · intro t h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        change t ^ 2 - 1 = x at h₁
        change t * (t ^ 2 - 1) = y at h₂
        rw [h₁] at h₂
        exact (eq_div_iff hx).2 h₂
    · intro t
      have hsq : t ^ 2 = 1 ↔ t = 1 ∨ t = -1 := by
        simpa only [one_pow] using (sq_eq_sq_iff_eq_or_eq_neg (a := t) (b := (1 : K)))
      constructor
      · intro h
        exact hsq.mp (sub_eq_zero.mp (congrArg Prod.fst h))
      · intro h
        simp [nodalNorm, (hsq.mpr h)]
    · intro h
      apply h2
      rw [← one_add_one_eq_two, add_eq_zero_iff_eq_neg]
      exact h
  · intro k A B Ω _ _ _ _ _ ι sB sΩ d hm S hs hi
    classical
    by_cases hS : S.Nonempty
    · obtain ⟨φ₀, hφ₀⟩ := hS
      obtain ⟨b, hb⟩ := separates sB sΩ S hs
      obtain ⟨P, hP, hd, hPb⟩ := hm b
      let Q := P.map (φ₀.comp ι)
      rw [← Finset.card_image_of_injOn hb]
      refine (root_bound (hP.map (φ₀.comp ι)).ne_zero _ ?_).trans (natDegree_map_le.trans hd)
      intro x hx
      obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hx
      change Q.eval (φ b) = 0
      rw [← eval₂_eq_eval_map, ← hi φ hφ φ₀ hφ₀, ← hom_eval₂, hPb, map_zero]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  · intro K _ _ d
    refine ⟨fun f hf hd S hs => (root_bound hf S hs).trans hd, ?_⟩
    intro c hc r
    change (Finset.univ.image r).card = d ↔ (splitPoly c r).Separable
    have hC : IsUnit (C c) := (IsUnit.mk0 c hc).map C
    rw [splitPoly]
    constructor
    · intro h
      have hr : Function.Injective r := by
        have hinj := Finset.card_image_iff.mp (h.trans (by simp))
        exact fun _ _ he => hinj (Finset.mem_univ _) (Finset.mem_univ _) he
      refine ((separable_C c).2 (IsUnit.mk0 c hc)).mul
        (separable_prod_X_sub_C_iff.mpr hr) ?_
      obtain ⟨v, hv⟩ := hC
      exact ⟨↑v⁻¹, 0, by rw [← hv, zero_mul, add_zero, Units.inv_mul]⟩
    · intro h
      have hr := separable_prod_X_sub_C_iff.mp h.of_mul_right
      simpa using Finset.card_image_of_injective Finset.univ hr
  · intro K _ _ d hd hdK
    refine ⟨?_, ?_⟩
    · intro c hc
      have ha : 1 - c ^ d ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      refine ⟨separable_X_pow_sub_C _ hdK ha, ?_⟩
      intro u ζ hu hζ hprim
      have hu₀ : u ≠ 0 := fun h => ha (hu ▸ by simp [h, Nat.ne_of_gt hd])
      have hζ' := IsPrimitiveRoot.mk_of_lt ζ hd hζ hprim
      let f : Fin d → K := fun i => u * ζ ^ (i : ℕ)
      have hf : Function.Injective f := fun i j h =>
        Fin.ext (hζ'.pow_inj i.isLt j.isLt (mul_left_cancel₀ hu₀ h))
      have hcard : (Finset.univ.image f).card = d := by
        simp [Finset.card_image_of_injective _ hf]
      have hr (i : Fin d) : (fermatSlice d c).eval (f i) = 0 := by
        simp [fermatSlice, f, mul_pow, pow_right_comm ζ (i : ℕ) d, hu, hζ]
      refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, hcard⟩
      · let R := Finset.univ.image f
        have hp : fermatSlice d c ≠ 0 := X_pow_sub_C_ne_zero hd _
        have hsub : R ⊆ (fermatSlice d c).roots.toFinset := by
          intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact Multiset.mem_toFinset.mpr ((mem_roots hp).2 (hr i))
        have hle : (fermatSlice d c).roots.toFinset.card ≤ R.card := by
          change (fermatSlice d c).roots.toFinset.card ≤ (Finset.univ.image f).card
          rw [hcard]
          have hdeg : (fermatSlice d c).natDegree = d := natDegree_X_pow_sub_C
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
        have hxR : x ∈ R := Finset.eq_of_subset_of_card_le hsub hle ▸
          Multiset.mem_toFinset.mpr ((mem_roots hp).2 hx)
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxR
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, rfl⟩
        exact hr i
    · intro _ c hc
      exact ⟨X_pow_sub_C_ne_zero hd _, fun x => by
        simp [fermatSlice, hc, pow_eq_zero_iff (Nat.ne_of_gt hd)]⟩
