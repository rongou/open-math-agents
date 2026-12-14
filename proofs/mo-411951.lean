import OMAStatements.S_mo_411951
import Mathlib

open Polynomial
noncomputable section
private def R : Subring ℚ[X] := (RingHom.range (Int.castRingHom ℚ)).comap (Polynomial.evalRingHom 0)
private def ev : R →+* ℚ := (Polynomial.evalRingHom 0).comp R.subtype
private lemma evfactor : ∃ w : R →+* ℤ, ev = (Int.castRingHom ℚ).comp w := by
  let j := Int.castRingHom ℚ
  let e : ℤ ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict ⟨fun a b h => Int.cast_injective (congrArg Subtype.val h : (a:ℚ) = b), j.rangeRestrict_surjective⟩
  let v := ev.codRestrict j.range (fun r => r.property)
  refine ⟨e.symm.toRingHom.comp v, RingHom.ext fun r => ?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (v r))).symm
private lemma Rnormal : IsIntegrallyClosed R := by
  haveI : IsIntegrallyClosedIn R ℚ[X] := by
    constructor
    · exact Subtype.val_injective
    · intro y
      constructor
      · intro hy
        have ht : R.subtype.IsIntegralElem y := hy
        have ey := ht.map (evalRingHom 0)
        change ev.IsIntegralElem (eval 0 y) at ey
        obtain ⟨w, hw⟩ := evfactor
        rw [hw] at ey
        have ey' : IsIntegral ℤ (eval 0 y) := ey.of_comp
        obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp ey'
        exact ⟨⟨y, n, hn⟩, rfl⟩
      · rintro ⟨r, rfl⟩; exact isIntegral_algebraMap
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn R ℚ[X]
private lemma nonunit2 : ¬ IsUnit (2 : R) := by
  intro hu
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨n, hn⟩ := u.property
  change (n : ℚ) = ev u at hn
  have e := congrArg ev hu
  rw [map_mul, map_one, map_ofNat, ← hn] at e
  have : 2 * n = 1 := by exact_mod_cast e
  omega
private lemma primeHeight (p : Ideal R) [p.IsPrime] (hp : (2 : R) ∈ p) : 2 ≤ p.height := by
  let k := RingHom.ker ev
  haveI : k.IsPrime := RingHom.ker_isPrime ev
  have h0 : (⊥ : Ideal R) < k := by
    apply bot_lt_iff_ne_bot.mpr
    intro he
    let x : R := ⟨X, ⟨0, by change (0:ℚ) = eval 0 X; simp⟩⟩
    have hx : x ∈ k := by change eval 0 X = (0:ℚ); simp
    rw [he, Ideal.mem_bot] at hx
    exact Polynomial.X_ne_zero (congrArg Subtype.val hx)
  have h1 : k < p := by
    apply lt_of_le_of_ne
    · intro y hy
      change eval 0 (y : ℚ[X]) = 0 at hy
      let z : R := ⟨C (1/2 : ℚ) * y.val, ⟨0, by change (0:ℚ) = eval 0 _; simp [hy]⟩⟩
      have he : y = z * 2 := by
        apply Subtype.ext
        change y.val = C (1/2 : ℚ) * y.val * 2
        rw [mul_right_comm, ← map_ofNat C 2, ← map_mul]; norm_num
      rw [he]; exact p.mul_mem_left _ hp
    · intro he
      rw [← he] at hp
      change ev 2 = 0 at hp
      rw [map_ofNat] at hp
      norm_num at hp
  have a := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have b := Ideal.height_add_one_le_of_lt_of_isPrime h1
  have a' : 1 ≤ k.height := (le_add_self : 1 ≤ (⊥ : Ideal R).height + 1) |>.trans a
  exact (add_le_add_left a' 1).trans (by simpa [add_comm] using b)
private lemma bigHeight : 2 ≤ (Ideal.span {(2 : R)}).height := by
  unfold Ideal.height
  refine le_iInf fun i => le_iInf fun hi => ?_
  haveI : i.IsPrime := hi.1.1
  have h := primeHeight i (hi.1.2 (Ideal.subset_span (Set.mem_singleton _)))
  simp only [Ideal.height, le_iInf_iff] at h
  exact h i ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ => hq.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro H
  letI := Rnormal
  let B : Subalgebra ℤ R := ⊥
  let I : Ideal B := Ideal.span {2}
  have hm {T : Type} [CommRing T] (f : B →+* T) : I.map f = Ideal.span {2} := by
    rw [show I = Ideal.span {2} from rfl, Ideal.map_span, Set.image_singleton, map_ofNat]
  obtain ⟨S,h,hS,hh⟩ := H R B Subalgebra.fg_bot I (Submodule.fg_span_singleton _) (by rw [hm]; intro he; exact nonunit2 (Ideal.span_singleton_eq_top.mp he)) (by rw [hm]; exact bigHeight)
  haveI : Algebra.FiniteType ℤ S := S.fg_iff_finiteType.mp hS
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  rw [hm] at hh
  have h1 := Ideal.height_span_singleton_le_one (show ¬ IsUnit (2 : S) from fun hu => nonunit2 ((map_ofNat S.val.toRingHom 2) ▸ hu.map S.val.toRingHom))
  exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hh.trans h1)
