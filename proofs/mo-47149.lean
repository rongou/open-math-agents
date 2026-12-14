import OMAStatements.S_mo_47149
import Mathlib
open OMA.S_mo_47149 AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
private lemma natZ {A B : CommRingCat} (f : A ⟶ B) : Spec.map f ≫ toZ A = toZ B := by
  unfold OMA.S_mo_47149.toZ
  rw [← Spec.map_comp]; congr 1; ext; simp

theorem OMA.solution : type_of% @OMA.S_mo_47149.main := by
  rintro ⟨Q, q, nat, ker⟩
  let one (A : CommRingCat) : MuTwo A := ⟨1, by simp⟩
  let neg (A : CommRingCat) : MuTwo A := ⟨-1, by simp⟩
  let Z := CommRingCat.of ℤ
  let p := q Z (one Z)
  let m := q Z (neg Z)
  have h (A : CommRingCat) : (toZ A ≫ p = toZ A ≫ m) ↔ IsNilpotent (2 : A) := by
    let g : Z ⟶ A := CommRingCat.ofHom (Int.castRingHom A)
    change (Spec.map g ≫ q Z _ = Spec.map g ≫ q Z _) ↔ _
    rw [nat, nat, ker]
    change (∀ P : PrimeSpectrum A, g.hom 1 - g.hom (-1) ∈ P.asIdeal) ↔ _
    simp only [map_one, map_neg, sub_neg_eq_add, ← one_add_one_eq_two]
    change (∀ P : PrimeSpectrum A, (1+1 : A) ∈ P.asIdeal) ↔ (1+1 : A) ∈ (⊥ : Ideal A).radical
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    constructor
    · intro hc I hi; exact hc ⟨I,hi.2⟩
    · intro hc P; exact hc ⟨bot_le,P.isPrime⟩
  let E := equalizer p m
  let i : E ⟶ ZS := equalizer.ι p m
  let A := CommRingCat.of (ZMod 2)
  have hn : IsNilpotent (2 : A) := by exact ⟨1, by decide⟩
  let e : Spec A ⟶ E := equalizer.lift _ ((h A).2 hn)
  let x : Spec A := ⟨⊥, Ideal.bot_prime⟩
  obtain ⟨U, hU, hx⟩ := E.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (e x)) isOpen_univ
  obtain ⟨U, hU, rfl⟩ := hU
  change E.Opens at U
  let R := Γ((U : Scheme), ⊤)
  haveI : IsAffine (U : Scheme) := hU
  let a := (U : Scheme).isoSpec.inv ≫ U.ι
  have uniq {T : CommRingCat} (f g : Spec T ⟶ ZS) : f = g := by
    obtain ⟨u, rfl⟩ := Spec.map_surjective f
    obtain ⟨v, rfl⟩ := Spec.map_surjective g
    congr 1
    ext
    simp
  have heq : toZ R ≫ p = toZ R ≫ m := by
    rw [uniq (toZ R) (a ≫ i)]
    simp only [Category.assoc, i]
    exact congrArg (a ≫ ·) (equalizer.condition p m)
  obtain ⟨n, hn⟩ := (h R).1 heq
  let B := CommRingCat.of (ZMod (2^(n+1)))
  have hb : IsNilpotent (2 : B) := ⟨n+1, by change (2 : ZMod (2^(n+1)))^(n+1) = 0; exact_mod_cast (ZMod.natCast_self (2^(n+1)))⟩
  let b : Spec B ⟶ E := equalizer.lift _ ((h B).2 hb)
  let red : B ⟶ A := CommRingCat.ofHom (ZMod.castHom (by exact dvd_pow_self 2 (by omega)) _)
  have comm : Spec.map red ≫ b = e := by
    apply (cancel_mono i).1
    simpa [b,e,i] using natZ red
  have rangeB : Set.range b ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Scheme.Opens.range_ι]
    have same : y = Spec.map red x := by
      apply PrimeSpectrum.ext
      ext t
      change t ∈ y.asIdeal ↔ t ∈ (Spec.map red x).asIdeal
      have crit (z : PrimeSpectrum (ZMod (2^(n+1)))) (k : ℕ) : (k : ZMod (2^(n+1))) ∈ z.asIdeal ↔ k % 2 = 0 := by
        have ht : (2 : ZMod (2^(n+1))) ∈ z.asIdeal := z.isPrime.mem_of_pow_mem _ (hb.choose_spec.symm ▸ z.asIdeal.zero_mem : (2 : B)^hb.choose ∈ z.asIdeal)
        have hk := z.asIdeal.mul_mem_left ((k/2 : ℕ) : ZMod (2^(n+1))) ht
        have eqk : (k : ZMod (2^(n+1))) = (k/2 : ℕ)* (2 : ZMod (2^(n+1))) + (k%2 : ℕ) := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (2^(n+1)))) (show k = k/2*2+k%2 by omega)
        rw [eqk, z.asIdeal.add_mem_iff_right hk]
        rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h0|h1
        · simp [h0]
        · simp [h1]; exact fun hh => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh isUnit_one)
      change ZMod (2^(n+1)) at t
      rw [← ZMod.natCast_zmod_val t]
      exact (crit _ _).trans (crit _ _).symm
    rw [same, ← Scheme.Hom.comp_apply, comm]; exact hx.1
  let c := IsOpenImmersion.lift U.ι b rangeB ≫ (U : Scheme).isoSpec.hom
  let f : R ⟶ B := Spec.preimage c
  have hz := congrArg f.hom hn
  have bad : (2 : ZMod (2^(n+1)))^n = 0 := by
    change (2 : B)^n = 0
    simpa only [map_pow, map_ofNat, map_zero] using hz
  have hd : 2^(n+1) ∣ 2^n := (ZMod.natCast_eq_zero_iff ..).1 (by push_cast; exact bad)
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n))) (Nat.le_of_dvd (by positivity) hd)
