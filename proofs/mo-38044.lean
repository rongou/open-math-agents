import OMAStatements.S_mo_38044

open OMA.S_mo_38044

private noncomputable def labeling {k n r : ℕ} (p : Partition k n r) :
    Quotient p.val ≃ Fin n := by
  letI := Fintype.ofFinite (Quotient p.val)
  apply Fintype.equivFinOfCardEq
  rw [← Nat.card_eq_fintype_card]
  exact p.property.1

private theorem label_rel {k n r : ℕ} (p : Partition k n r)
    (e : Quotient p.val ≃ Fin n) (x y : Fin k) :
    p.val.r x y ↔ e (Quotient.mk p.val x) = e (Quotient.mk p.val y) :=
  ⟨fun h => congrArg e (Quotient.sound h),
    fun h => Quotient.exact (e.injective h)⟩

private noncomputable def labeled {k n r : ℕ}
    (p : Partition k n r) (e : Quotient p.val ≃ Fin n) : Assignments k n r :=
  ⟨fun x => e (Quotient.mk p.val x), by
    intro b
    obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm b)
    have hb : e (Quotient.mk p.val x) = b := by
      rw [hx, e.apply_symm_apply]
    have he := Equiv.subtypeEquivRight (p := fun y => p.val.r y x)
      (q := fun y => e (Quotient.mk p.val y) = b) (fun y : Fin k => by
      rw [← hb]
      exact label_rel p e y x)
    rw [← Nat.card_congr he]
    exact p.property.2 x⟩

private theorem assign_surj {k n r : ℕ} (hr : 0 < r)
    (f : Assignments k n r) : Function.Surjective f.val := by
  intro b
  have h : 0 < Nat.card {x : Fin k // f.val x = b} :=
    lt_of_lt_of_le hr (f.property b)
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨x.val, x.property⟩

private noncomputable def partOf {k n r : ℕ} (hr : 0 < r)
    (f : Assignments k n r) : Partition k n r :=
  ⟨Setoid.ker f.val, Nat.card_eq_of_equiv_fin
    (Setoid.quotientKerEquivOfSurjective f.val (assign_surj hr f)),
    fun x => f.property (f.val x)⟩

theorem OMA.solution : type_of% @OMA.S_mo_38044.main := by
  classical
  refine ⟨fun k n r => Nat.card (Partition k n r), fun k n r hr => ⟨rfl, ?_⟩⟩
  let F : Partition k n r × Equiv.Perm (Fin n) → Assignments k n r :=
    fun pe => labeled pe.1 ((labeling pe.1).trans pe.2)
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨p, e⟩ ⟨q, d⟩ h
      have hf : ∀ x : Fin k,
          e (labeling p (Quotient.mk p.val x)) =
          d (labeling q (Quotient.mk q.val x)) :=
        fun x => congrArg (fun g : Assignments k n r => g.val x) h
      have hp : p = q := by
        apply Subtype.ext
        apply Setoid.ext
        intro x y
        rw [label_rel p ((labeling p).trans e), label_rel q ((labeling q).trans d)]
        change (e (labeling p (Quotient.mk p.val x)) =
          e (labeling p (Quotient.mk p.val y))) ↔
          (d (labeling q (Quotient.mk q.val x)) =
          d (labeling q (Quotient.mk q.val y)))
        rw [hf x, hf y]
      subst q
      have hed : e = d := by
        apply Equiv.ext
        intro b
        obtain ⟨x, hx⟩ := Quotient.exists_rep ((labeling p).symm b)
        have hb : labeling p (Quotient.mk p.val x) = b := by
          rw [hx, Equiv.apply_symm_apply]
        simpa only [hb] using hf x
      subst d
      rfl
    · intro f
      let p := partOf hr f
      let e : Quotient p.val ≃ Fin n :=
        Setoid.quotientKerEquivOfSurjective f.val (assign_surj hr f)
      refine ⟨(p, (labeling p).symm.trans e), ?_⟩
      apply Subtype.ext
      funext x
      change e ((labeling p).symm (labeling p (Quotient.mk p.val x))) = f.val x
      rw [Equiv.symm_apply_apply]
      rfl
  have hc := Nat.card_eq_of_bijective F hF
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin] at hc
  rw [← hc, mul_comm, Nat.mul_div_cancel_left _ (Nat.factorial_pos n)]
