import OMAStatements.S_mo_127953

namespace OMA.S_mo_127953

variable {A : Type*} [Group A]

private def twist (g x : A) : Coc g :=
  ⟨fun n => x^n * (g^n)⁻¹, fun m n => by
    simp only [zpow_add, mul_inv_rev]
    group⟩

private lemma powers {k x y : A} (h : k*x = y*k) (n : ℤ) :
    k*x^n = y^n*k := by
  have e : MulAut.conj k x = y := by
    change k*x*k⁻¹ = y
    rw [h, mul_inv_cancel_right]
  have p := map_zpow (MulAut.conj k) x n
  rw [e] at p
  exact mul_inv_eq_iff_eq_mul.mp p

private lemma untwist {g : A} (a : Coc g) (n : ℤ) :
    a.val n * g^n = (a.val 1 * g)^n := by
  let f : Multiplicative ℤ →* A := MonoidHom.mk' (fun i => a.val i.toAdd * g^i.toAdd)
    (by
      intro i j
      simp only [toAdd_mul, a.property, zpow_add]
      group)
  have h := map_zpow f (Multiplicative.ofAdd 1) n
  let i := (Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd
  change a.val i * g^i = (a.val 1 * g^(1 : ℤ))^n at h
  simpa [i] using h

variable {H : Type*} [Group H] (K : Subgroup H) (g : K)

private def encode (x : Integral K g) : KernelSet K g := by
  refine ⟨Quotient.mk _ (twist g x.val), ?_⟩
  obtain ⟨t,ht⟩ := x.property
  apply Quotient.sound
  refine ⟨t, fun n => ?_⟩
  change t * (((x.val^n * (g^n)⁻¹ : K) : H) * (g : H)^n) =
    1 * (g : H)^n * t
  simpa using powers ht n

private lemma encode_eq (x y : Integral K g) :
    encode K g x = encode K g y ↔ ∃ k : K, k*x.val = y.val*k := by
  rw [Subtype.ext_iff]
  change Quotient.mk (cohom g) (twist g x.val) = Quotient.mk _ (twist g y.val) ↔ _
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Quotient.exact h
    exact ⟨k, by simpa [twist] using hk 1⟩
  · rintro ⟨k,hk⟩
    apply Quotient.sound
    exact ⟨k, fun n => by simpa [twist] using powers hk n⟩

private def classify : Classes K g → KernelSet K g :=
  Quotient.lift (encode K g) (by
    rintro x y ⟨k,hk⟩
    exact (encode_eq K g x y).2 ⟨k,hk 0⟩)

private lemma bij : Function.Bijective (classify K g) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    obtain ⟨k,hk⟩ := (encode_eq K g x y).1 h
    exact Quotient.sound ⟨k,fun _ => hk⟩
  · rintro ⟨q,hq⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk (cohom (g : H)) (extendCoc K g a) = _ at hq
      obtain ⟨t,ht⟩ := Quotient.exact hq
      have hx : t * ((a.val 1 * g : K) : H) = (g : H) * t := by
        simpa [extendCoc, neutral] using ht 1
      let x : Integral K g := ⟨a.val 1 * g,t,hx⟩
      refine ⟨Quotient.mk _ x, Subtype.ext ?_⟩
      change Quotient.mk (cohom g) (twist g (a.val 1 * g)) = Quotient.mk _ a
      apply Quotient.sound
      exact ⟨1, fun n => by simp [twist, untwist a n]⟩

end OMA.S_mo_127953

open OMA.S_mo_127953 in
theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  intro H _ K g
  refine ⟨⟨Equiv.ofBijective _ (bij K g), fun x => ⟨twist g x.val, fun _ => rfl, rfl⟩⟩, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Quotient.exact h
    refine ⟨⟨t, ht 0⟩, ?_⟩
    intro k l hk hl
    refine ⟨k⁻¹*l, ⟨?_, mul_inv_cancel_left _ _⟩, ?_⟩
    · rw [mul_assoc, hl, inv_mul_eq_iff_eq_mul, ← mul_assoc, hk, mul_assoc,
        mul_inv_cancel_left]
    · rintro c ⟨_,hc⟩
      exact (inv_mul_eq_iff_eq_mul.mpr hc.symm).symm
  · rintro ⟨⟨k,hk⟩,_⟩
    exact Quotient.sound ⟨k,fun _ => hk⟩
