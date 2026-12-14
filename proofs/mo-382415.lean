import OMAStatements.S_mo_382415

open scoped TensorProduct
open OMA.S_mo_382415 in
theorem OMA.solution : type_of% @OMA.S_mo_382415.main := by
  intro R _ P A B C X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p q j i r word hr hq
    have pos : (∀ t ∈ word ++ [r], 0 < t) ↔ (∀ t ∈ word, 0 < t) := by
      rw [List.forall_mem_append]
      simp [hr]
    unfold fits
    simp only [pos, List.sum_append, List.sum_singleton]
    constructor
    · constructor
      · rintro ⟨hj, _, hw, he⟩
        exact ⟨hj, by omega, hw, by omega⟩
      · rintro ⟨hj, _, hw, he⟩
        exact ⟨hj, hq, hw, by omega⟩
    · rintro ⟨⟨_, _, _, he⟩, ⟨_, _, _, hf⟩⟩
      omega
  · intro u f
    let g := TensorProduct.lift (LinearMap.flip
      (show A →ₗ[R] P →ₗ[R] Y from
        { toFun := fun a => (u a).comp f
          map_add' := by intros; ext; simp
          map_smul' := by intros; ext; simp }))
    refine ⟨g, fun x a => rfl, ?_, fun x a l => rfl⟩
    ext x a l
    rfl
  · intro mul u v w h
    ext x a b l
    change x ⊗ₜ[R] ((l.comp (v b)).comp (u a)) = x ⊗ₜ[R] (l.comp (w (mul a b)))
    congr 1
    ext t
    simp [h]
  · intro p q hp
    simp [fits]
    omega
  · intro a b x
    change b * (a * x) = a * b * x
    ring
  · intro h
    let l : Module.Dual ℂ ℂ := LinearMap.id
    have hh := congrArg (pairing l) (DFunLike.congr_fun h
      ((((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℂ] l))
    rw [LinearMap.zero_apply, map_zero] at hh
    change (1 : ℂ) * (1 * 1) = 0 at hh
    simp at hh
  · intro E m u D J S hu hd hs he hz hb hj
    -- Every tensor has a preimage built from appended letters. Subtract
    -- this lift of the split to recover the empty-word part.
    have span (Q : P → Prop) (base : ∀ x, S x = 0 → Q x)
        (app : ∀ a x, Q (E a x)) (add : ∀ x y, Q x → Q y → Q (x + y)) (x : P) : Q x := by
      have liftSplit (z : P ⊗[R] A) : ∃ y, S y = z ∧ Q y := by
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, map_zero S, base 0 (map_zero S)⟩
        | tmul y a =>
          refine ⟨E a (-J y), ?_, app _ _⟩
          rw [he, map_neg, hj, TensorProduct.neg_tmul, neg_neg]
        | add z w hz' hw =>
          obtain ⟨y, hy, qy⟩ := hz'
          obtain ⟨t, ht, qt⟩ := hw
          exact ⟨y + t, by rw [map_add, hy, ht], add _ _ qy qt⟩
      obtain ⟨y, hy, qy⟩ := liftSplit (S x)
      have q := add (x - y) y (base _ (by rw [map_sub, hy, sub_self])) qy
      rwa [sub_add_cancel] at q
    let L := lastTerm S u
    let F := face P u
    let T := total D S u
    let I : Module.End R (Module.Dual R X) := LinearMap.id
    have splitL (x : P) (l : Module.Dual R X) :
        L (x ⊗ₜ[R] l) = F (S x ⊗ₜ[R] l) := rfl
    have endL (a : A) (x : P) (l : Module.Dual R X) :
        L (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a)) := by
      rw [splitL, he, TensorProduct.neg_tmul, map_neg]
      rfl
    have emptyL (x : P) (hx : S x = 0) (l : Module.Dual R X) :
        L (x ⊗ₜ[R] l) = 0 := by
      rw [splitL, hx, TensorProduct.zero_tmul, map_zero]
    have joinL (a : A) (l : Module.Dual R X) (z : P ⊗[R] A) :
        L (joinLast E m a z ⊗ₜ[R] l) =
        -F (TensorProduct.map J LinearMap.id z ⊗ₜ[R] l.comp (u a)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy, neg_add]
      | tmul x b =>
        change L (E (m b a) x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] (l.comp (u a)).comp (u b))
        rw [endL]
        have eq : l.comp (u (m b a)) = (l.comp (u a)).comp (u b) := by
          ext t
          simp [hu]
        rw [eq]
    have step (x : P) (l : Module.Dual R X) :
        T (x ⊗ₜ[R] l) = D x ⊗ₜ[R] l + L (x ⊗ₜ[R] l) := rfl
    have square : T.comp T = TensorProduct.map (D.comp D) I := by
      ext x l
      change T (T (x ⊗ₜ[R] l)) = D (D x) ⊗ₜ[R] l
      refine span (fun y => T (T (y ⊗ₜ[R] l)) = D (D y) ⊗ₜ[R] l) ?_ ?_ ?_ x
      · intro y hy
        rw [step, emptyL y hy, add_zero, step, emptyL _ (hz y hy), add_zero]
      · intro a y
        obtain ⟨h, hh, eq⟩ := hb a y
        rw [step, endL, map_add, map_neg, step, step, hd, TensorProduct.neg_tmul]
        have cancel : L (D (E a y) ⊗ₜ[R] l) =
            -(J (D y) ⊗ₜ[R] l.comp (u a)) + L (J y ⊗ₜ[R] l.comp (u a)) := by
          rw [eq, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add,
            emptyL h hh, add_zero, endL, joinL, splitL (J y), hs, TensorProduct.neg_tmul, map_neg]
        rw [cancel]
        abel
      · intro y z hy hz'
        simp only [TensorProduct.add_tmul, map_add, hy, hz']
    refine ⟨endL, square, ?_⟩
    intro h
    change T.comp T = 0
    rw [square, h]
    ext x l
    simp
  · intro u x a c
    constructor
    · rintro ⟨L, h⟩
      simpa using (h 0).symm
    · rintro rfl
      exact ⟨{ toFun := fun f => u a (f x)
               map_add' := by intros; simp
               map_smul' := by intros; simp }, by simp⟩
