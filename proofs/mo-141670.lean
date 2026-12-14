import OMAStatements.S_mo_141670

open OMA.S_mo_141670 Function

namespace OMA

variable {n : ℕ}

private abbrev regular (R : Type) [Ring R] (h : Nat.card R = n) : Data n where
  A := R
  size := h
  point := 1
  ops := Set.range fun r : R => (AddMonoidHom.mulRight r : AddMonoid.End R)

private def left (R : Type) [Ring R] (h : Nat.card R = n) :
    R →+* C (regular R h) where
  toFun a := ⟨AddMonoidHom.mulLeft a, by
    apply Subring.mem_centralizer_iff.mpr
    rintro _ ⟨b, rfl⟩
    ext x
    exact mul_assoc a x b⟩
  map_one' := by apply Subtype.ext; ext x; exact one_mul x
  map_zero' := by apply Subtype.ext; ext x; exact zero_mul x
  map_mul' a b := by apply Subtype.ext; ext x; exact mul_assoc a b x
  map_add' a b := by apply Subtype.ext; ext x; exact add_mul a b x

private theorem inverse_left (R : Type) [Ring R] (h : Nat.card R = n) :
    LeftInverse (ev (regular R h)) (left R h) ∧
    RightInverse (ev (regular R h)) (left R h) := by
  refine ⟨fun a => mul_one a, ?_⟩
  intro f
  apply Subtype.ext
  ext x
  have eq := Subring.mem_centralizer_iff.mp f.property
    (AddMonoidHom.mulRight x) ⟨x, rfl⟩
  have aux := DFunLike.congr_fun eq (1 : R)
  change f.val 1 * x = f.val (1 * x) at aux
  rw [one_mul] at aux
  exact aux


private theorem perm {d : Data n} (h : Bijective (ev d)) (f : C d) :
    IsUnit f ↔ Bijective f.val := by
  constructor
  · rintro ⟨u, rfl⟩
    have L : LeftInverse (↑(u⁻¹ : (C d)ˣ) : C d).val (↑u : C d).val := by
      intro x
      change ((↑(u⁻¹ : (C d)ˣ) * (↑u : C d) : C d).val x) = x
      rw [Units.inv_mul]
      rfl
    have H : RightInverse (↑(u⁻¹ : (C d)ˣ) : C d).val (↑u : C d).val := by
      intro x
      change (((↑u : C d) * ↑(u⁻¹ : (C d)ˣ) : C d).val x) = x
      rw [Units.mul_inv]
      rfl
    exact ⟨L.injective, H.surjective⟩
  · intro hf
    obtain ⟨x, hx⟩ := hf.2 d.point
    obtain ⟨g, hg⟩ := h.2 x
    have fg : f * g = 1 := h.1 ((congrArg f.val hg).trans hx)
    have gf : g * f = 1 := by
      apply h.1
      apply hf.1
      change ev d (f * (g * f)) = ev d (f * 1)
      rw [← mul_assoc, fg, one_mul, mul_one]
    exact ⟨⟨f, g, fg, gf⟩, rfl⟩

private theorem transport {R S : Type} [Ring R] [Ring S] (i : R ≃+* S)
    (h : Target n R) : Target n S := by
  obtain ⟨hc, hl, a, b, hab⟩ := h
  have : Nontrivial S := ⟨i a * i b, i b * i a, by
    rw [← map_mul, ← map_mul]; exact i.injective.ne hab⟩
  refine ⟨(Nat.card_congr i.symm.toEquiv).trans hc, ?_, i a, i b, ?_⟩
  · apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
    intro x y hxy
    have H := hl.isUnit_or_isUnit_of_add_one
      (show i.symm x + i.symm y = 1 by rw [← map_add, hxy, map_one])
    simpa using H.imp (fun t => t.map i) (fun t => t.map i)
  · rw [← map_mul, ← map_mul]; exact i.injective.ne hab

private theorem criterion (d : Data n) (h : Bijective (ev d)) :
    Good d ↔ Target n (C d) := by
  constructor
  · rintro ⟨_, ⟨f, g, x, hx⟩, hp⟩
    have ne : f * g ≠ g * f := fun eq => hx (congrArg (fun z : C d => z.val x) eq)
    have : Nontrivial (C d) := ⟨_, _, ne⟩
    refine ⟨(Nat.card_congr (Equiv.ofBijective _ h)).trans d.size, ?_, f, g, ne⟩
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro a
    exact (hp a).imp (perm h a).mpr (perm h (1 - a)).mpr
  · rintro ⟨_, hl, f, g, ne⟩
    refine ⟨h, ⟨f, g, ?_⟩, ?_⟩
    · by_contra! hx
      apply ne
      apply Subtype.ext
      ext x
      exact hx x
    · intro a
      have H := hl.isUnit_or_isUnit_of_add_one (show a + (1 - a) = 1 by abel)
      exact H.imp (perm h a).mp (perm h (1 - a)).mp

end OMA

namespace OMA

variable {n : ℕ}

private theorem orbit (d e : Data n) (hd : Good d) (he : Good e) :
    Nonempty (C d ≃+* C e) ↔ Conjugate d e := by
  let D := AddEquiv.ofBijective (ev d) hd.1
  let E := AddEquiv.ofBijective (ev e) he.1
  constructor
  · rintro ⟨i⟩
    let u := D.symm.trans (i.toAddEquiv.trans E)
    have act (f : C d) : u (D f) = E (i f) := by
      change E (i (D.symm (D f))) = _
      rw [D.symm_apply_apply]
    refine ⟨u, ?_, fun f => ⟨i f, ?_⟩⟩
    · change u (D 1) = E 1
      rw [act, map_one]
    · intro x
      obtain ⟨a, rfl⟩ := D.surjective x
      change u (D (f * a)) = (i f).val (u (D a))
      rw [act, act, map_mul]
      rfl
  · rintro ⟨u, hu, H⟩
    let i := D.trans (u.trans E.symm)
    have act (f : C d) : E (i f) = u (D f) := E.apply_symm_apply _
    have intertwine (f : C d) (x : d.A) : (i f).val (u x) = u (f.val x) := by
      obtain ⟨g, hg⟩ := H f
      have eq : i f = g := by
        apply E.injective
        rw [act]
        change u (f.val d.point) = g.val e.point
        rw [hg, hu]
      rw [eq, hg]
    refine ⟨RingEquiv.mk i.toEquiv ?_ i.map_add⟩
    intro f g
    apply E.injective
    change E (i (f * g)) = (i f).val (E (i g))
    rw [act, act, intertwine]
    rfl

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_141670.main := by
  intro n _
  refine ⟨?_, orbit⟩
  intro R inst
  constructor
  · intro h
    obtain ⟨L, H⟩ := inverse_left R h.1
    let i := RingEquiv.ofBijective (left R h.1) ⟨L.injective, H.surjective⟩
    exact ⟨regular R h.1, (criterion _ ⟨H.injective, L.surjective⟩).mpr
      (transport i h), ⟨i⟩⟩
  · rintro ⟨d, hd, ⟨i⟩⟩
    exact transport i.symm ((criterion d hd.1).mp hd)
