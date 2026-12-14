import OMAStatements.S_mo_431330

open OMA.S_mo_431330

namespace OMA.P_mo_431330

open FreeGroup

theorem isRed_true {α : Type*} (L : List (α × Bool)) (h : ∀ p ∈ L, p.2 = true) :
    FreeGroup.IsReduced L := by
  rw [FreeGroup.IsReduced, List.isChain_iff_forall_rel_of_append_cons_cons]
  intro a b l₁ l₂ hl _
  have ha : a ∈ L := by rw [hl]; simp
  have hb : b ∈ L := by rw [hl]; simp
  rw [h a ha, h b hb]

def LL {n r : ℕ} (f : Fin r → Fin n) : List (Fin (n + 1) × Bool) :=
  List.ofFn (fun j => (Fin.succ (f j), true))

def LL' {n r : ℕ} (f : Fin r → Fin n) : List (Fin n × Bool) :=
  List.ofFn (fun j => (f j, true))

def ww {n r : ℕ} (f : Fin r → Fin n) : FreeGroup (Fin (n + 1)) := mk (LL f)

theorem ww_eq {n r : ℕ} (f : Fin r → Fin n) : ww f = map Fin.succ (mk (LL' f)) := by
  rw [ww, map.mk, LL, LL', List.map_ofFn]
  rfl

def phi {n : ℕ} (x : FreeGroup (Fin (n + 1))) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (fun i => if i = 0 then of 0 * x else of i)

theorem phi_comp {n : ℕ} (x : FreeGroup (Fin (n + 1))) :
    (phi x).comp (map Fin.succ) = map Fin.succ := by
  ext i
  simp [phi, Fin.succ_ne_zero]

theorem phi_ww {n r : ℕ} (x : FreeGroup (Fin (n + 1))) (f : Fin r → Fin n) :
    phi x (ww f) = ww f := by
  rw [ww_eq, ← MonoidHom.comp_apply, phi_comp]

theorem phi_inv {n r : ℕ} (f : Fin r → Fin n) :
    (phi (ww f)⁻¹).comp (phi (ww f)) = MonoidHom.id _ := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [phi]
    have := phi_ww (ww f)⁻¹ f
    simp only [phi] at this
    rw [this]; group
  · simp [phi, hi]

theorem phi_inv' {n r : ℕ} (f : Fin r → Fin n) :
    (phi (ww f)).comp (phi (ww f)⁻¹) = MonoidHom.id _ := by
  ext i
  by_cases hi : i = 0
  · subst hi
    simp [phi]
    have := phi_ww (ww f) f
    simp only [phi] at this
    rw [this]; group
  · simp [phi, hi]

def ee {n r : ℕ} (f : Fin r → Fin n) : FreeGroup (Fin (n + 1)) ≃* FreeGroup (Fin (n + 1)) :=
  MonoidHom.toMulEquiv (phi (ww f)) (phi (ww f)⁻¹) (phi_inv f) (phi_inv' f)

theorem ee_zero {n r : ℕ} (f : Fin r → Fin n) : ee f (of 0) = of 0 * ww f := by
  simp [ee, phi]

theorem ee_ne {n r : ℕ} (f : Fin r → Fin n) (i : Fin (n + 1)) (hi : i ≠ 0) : ee f (of i) = of i := by
  simp [ee, phi, hi]

theorem toWord_ee_zero {n r : ℕ} (f : Fin r → Fin n) :
    (ee f (of 0)).toWord = (0, true) :: LL f := by
  rw [ee_zero, ww, of, mul_mk, toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  apply isRed_true
  intro p hp
  simp only [List.singleton_append, List.mem_cons, LL, List.mem_ofFn] at hp
  rcases hp with rfl | ⟨j, rfl⟩ <;> rfl

theorem norm_ee {n r : ℕ} (f : Fin r → Fin n) (i : Fin (n + 1)) : norm (ee f (of i)) ≤ r + 1 := by
  by_cases hi : i = 0
  · subst hi
    rw [ee_zero]
    have h1 := FreeGroup.norm_mul_le (of (0 : Fin (n + 1))) (ww f)
    have h2 : norm (ww f) ≤ r := norm_mk_le.trans (by simp [LL])
    rw [norm_of] at h1
    omega
  · rw [ee_ne f i hi, norm_of]; omega

def bas {n r : ℕ} (f : Fin r → Fin n) : BasisSets n (r + 1) :=
  ⟨Set.range (fun i : Fin (n + 1) => ee f (of i)), ⟨ee f, rfl⟩, by
    rintro g ⟨i, rfl⟩; exact norm_ee f i⟩

theorem bas_inj {n r : ℕ} : Function.Injective (bas (n := n) (r := r)) := by
  intro f g h
  have h1 : ee f (of 0) ∈ (bas g).1 := by rw [← h]; exact ⟨0, rfl⟩
  obtain ⟨i, hi⟩ := h1
  simp only at hi
  have hw := congrArg FreeGroup.toWord hi
  rw [toWord_ee_zero] at hw
  by_cases hi0 : i = 0
  · subst hi0
    rw [toWord_ee_zero] at hw
    simp only [List.cons.injEq, true_and, LL] at hw
    have := List.ofFn_injective hw
    funext j
    have := congrFun this j
    simp only [Prod.mk.injEq, and_true] at this
    exact (Fin.succ_injective _ this).symm
  · rw [ee_ne g i hi0, toWord_of] at hw
    simp only [List.cons.injEq, Prod.mk.injEq] at hw
    exact absurd hw.1.1 hi0

def Ball (n k : ℕ) := {g : FreeGroup (Fin (n + 1)) // norm g ≤ k}

def enc {β : Type*} (k : ℕ) (l : {l : List β // l.length ≤ k}) : Σ j : Fin (k + 1), (Fin j → β) :=
  ⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i => l.1.get i⟩

theorem enc_inj {β : Type*} (k : ℕ) : Function.Injective (enc (β := β) k) := by
  rintro ⟨l, hl⟩ ⟨m, hm⟩ h
  simp only [enc, Sigma.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlen : l.length = m.length := by simpa using congrArg Fin.val h1
  apply Subtype.ext
  apply List.ext_get hlen
  intro i hi1 hi2
  have := (Fin.heq_fun_iff (by simpa using congrArg Fin.val h1)).1 h2 ⟨i, hi1⟩
  simpa using this

def ballEnc (n k : ℕ) (g : Ball n k) : Σ j : Fin (k + 1), (Fin j → (Fin (n + 1) × Bool)) :=
  enc k ⟨g.1.toWord, g.2⟩

theorem ballEnc_inj (n k : ℕ) : Function.Injective (ballEnc n k) := by
  intro a b h
  have := enc_inj k h
  apply Subtype.ext
  exact FreeGroup.toWord_injective (congrArg Subtype.val this)

instance (n k : ℕ) : Finite (Ball n k) := Finite.of_injective _ (ballEnc_inj n k)

theorem card_ball (n k : ℕ) : Nat.card (Ball n k) ≤ (k + 1) * ((n + 1) * 2) ^ k := by
  refine (Nat.card_le_card_of_injective _ (ballEnc_inj n k)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
  calc ∑ j : Fin (k + 1), ((n + 1) * 2) ^ (j : ℕ) ≤ ∑ _j : Fin (k + 1), ((n + 1) * 2) ^ k := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.2)
    _ = (k + 1) * ((n + 1) * 2) ^ k := by simp

noncomputable def toTup (n k : ℕ) (S : BasisSets n k) : Fin (n + 1) → Ball n k :=
  fun i => ⟨S.2.1.choose (of i), by
    have key : ∀ (T : Set (FreeGroup (Fin (n + 1)))) (e : FreeGroup (Fin (n + 1)) ≃* FreeGroup (Fin (n + 1))),
        T = Set.range (fun i => e (of i)) → e (of i) ∈ T := by
      rintro T e rfl; exact ⟨i, rfl⟩
    exact S.2.2 _ (key _ _ S.2.1.choose_spec)⟩

theorem toTup_inj (n k : ℕ) : Function.Injective (toTup n k) := by
  intro S T h
  apply Subtype.ext
  refine (S.2.1.choose_spec).trans (Eq.trans ?_ T.2.1.choose_spec.symm)
  congr 1
  funext i
  exact congrArg Subtype.val (congrFun h i)

instance (n k : ℕ) : Finite (BasisSets n k) := Finite.of_injective _ (toTup_inj n k)

end OMA.P_mo_431330

theorem OMA.solution : type_of% @OMA.S_mo_431330.main := by
  intro n r
  constructor
  · have := Nat.card_le_card_of_injective _ (OMA.P_mo_431330.bas_inj (n := n) (r := r))
    simpa [Nat.card_fun] using this
  · refine (Nat.card_le_card_of_injective _ (OMA.P_mo_431330.toTup_inj n (r + 1))).trans ?_
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (n + 1)), Fintype.card_fin]
    exact Nat.pow_le_pow_left (OMA.P_mo_431330.card_ball n (r + 1)) _
