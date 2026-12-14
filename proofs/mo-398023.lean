import OMAStatements.S_mo_398023
import Mathlib
-- Credit: @pankajarm

namespace OMA.X198B

theorem sub_prop {ι : Type*} (E : ℕ → ι → Type*)
    (hsub : ∀ r i, Subsingleton (E r i) → Subsingleton (E (r + 1) i))
    (i : ι) (h2 : Subsingleton (E 2 i)) : ∀ r, 2 ≤ r → Subsingleton (E r i) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact h2
  | succ k _ ih => exact hsub k i ih

theorem le_of_quot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (A B : Submodule R M)
    (hs : Subsingleton (A ⧸ B.comap A.subtype)) : A ≤ B := by
  intro x hx
  have h0 : (Submodule.Quotient.mk (⟨x, hx⟩ : A) : A ⧸ B.comap A.subtype) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  exact h0

theorem solve : type_of% @OMA.S_mo_398023.main := by
  intro R _ E _ _ E_inf _ _ d hsub hinf_sub H _ _ F hF_top hF_bot hF_anti gr
  have hsub' : ∀ r (i : ℕ × ℕ), Subsingleton (E r i.1 i.2) → Subsingleton (E (r + 1) i.1 i.2) :=
    fun r i h => hsub r i.1 i.2 h
  have prop : ∀ p q, Subsingleton (E 2 p q) → ∀ r, 2 ≤ r → Subsingleton (E r p q) := fun p q h =>
    sub_prop (fun r (i : ℕ × ℕ) => E r i.1 i.2) hsub' (p, q) h
  have step : ∀ n p, p ≤ n → Subsingleton (E 2 p (n - p)) → F n p = F n (p + 1) := by
    intro n p hp h
    have h1 : Subsingleton (E_inf p (n - p)) := hinf_sub p (n - p) h
    have h2 : Subsingleton (F n p ⧸ (F n (p + 1)).comap (F n p).subtype) :=
      (gr n p (n - p) (by omega)).toEquiv.subsingleton
    exact le_antisymm (le_of_quot _ _ h2) (hF_anti n p)
  refine ⟨fun hE => ⟨?_, fun n => ?_⟩, fun hE => ⟨?_, fun n => ?_⟩⟩
  · intro r hr p q h
    have : Subsingleton (E r (p + r) (q + 1 - r)) := prop _ _ (hE _ _ (by omega)) r hr
    ext x
    exact Subsingleton.elim _ _
  · have hbot : ∀ k, k ≤ n → F n (n + 1 - k) = ⊥ := by
      intro k
      induction k with
      | zero => intro _; simpa using hF_bot n
      | succ k ih =>
        intro hk
        have := step n (n + 1 - (k + 1)) (by omega) (hE _ _ (by omega))
        rw [this, show n + 1 - (k + 1) + 1 = n + 1 - k by omega]
        exact ih (by omega)
    have h1 : F n 1 = ⊥ := by simpa using hbot n le_rfl
    refine ⟨h1, ?_⟩
    intro eRight
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      simp only [eRight, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, Submodule.subtype_apply] at hx
      rw [h1] at hx
      simpa using hx
    · intro y
      obtain ⟨z, rfl⟩ := (gr n 0 n (Nat.zero_add n)).surjective y
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        refine ⟨x.1, ?_⟩
        rfl
  · intro r hr p q h
    have : Subsingleton (E r p q) := prop _ _ (hE _ _ (by omega)) r hr
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have htop : ∀ k, k ≤ n → F n k = ⊤ := by
      intro k
      induction k with
      | zero => intro _; exact hF_top n
      | succ k ih =>
        intro hk
        rw [← step n k (by omega) (hE _ _ (by omega))]
        exact ih (by omega)
    have hn : F n n = ⊤ := htop n le_rfl
    refine ⟨hn, ?_⟩
    intro eLeft hL
    have hsurjE : ∀ e : E_inf n 0, ∃ x : F n n, gr n n 0 (Nat.add_zero n) (Submodule.Quotient.mk x) = e := by
      intro e
      obtain ⟨z, rfl⟩ := (gr n n 0 (Nat.add_zero n)).surjective e
      induction z using Submodule.Quotient.induction_on with
      | H x => exact ⟨x, rfl⟩
    have hbij : Function.Bijective eLeft := by
      constructor
      · intro e1 e2 he
        obtain ⟨x1, rfl⟩ := hsurjE e1
        obtain ⟨x2, rfl⟩ := hsurjE e2
        rw [hL, hL] at he
        rw [Subtype.ext he]
      · intro y
        have hy : y ∈ F n n := hn ▸ Submodule.mem_top
        exact ⟨_, hL ⟨y, hy⟩⟩
    refine ⟨hbij, fun ψ hψ => ?_⟩
    ext y
    obtain ⟨e, rfl⟩ := hbij.2 y
    have := LinearMap.congr_fun hψ e
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this ⊢
    rw [this]

end OMA.X198B

theorem OMA.solution : type_of% @OMA.S_mo_398023.main := OMA.X198B.solve
