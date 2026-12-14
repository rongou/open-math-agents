import OMAStatements.S_mo_487506

open OMA.S_mo_487506

namespace OMA.P_mo_487506

variable {H G : Type*} [Group H] [Group G]

theorem conj_one (φ : H →* G) : conjHom (1 : G) φ = φ := by
  apply MonoidHom.ext
  intro h
  change 1 * φ h * (1 : G)⁻¹ = φ h
  rw [one_mul, ← one_mul ((1 : G)⁻¹), mul_inv_cancel, mul_one]

theorem conj_mul (g k : G) (φ : H →* G) :
    conjHom (g * k) φ = conjHom g (conjHom k φ) := by
  apply MonoidHom.ext
  intro h
  change (g * k) * φ h * (g * k)⁻¹ = g * (k * φ h * k⁻¹) * g⁻¹
  simp [mul_inv_rev, mul_assoc]

theorem nat_iff_conj (φ ψ : H →* G) (g : G) :
    isNatIsoBH φ ψ g ↔ conjHom g φ = ψ := by
  constructor
  · intro hn
    apply MonoidHom.ext
    intro h
    change g * φ h * g⁻¹ = ψ h
    rw [hn h, mul_assoc, mul_inv_cancel, mul_one]
  · intro he h
    have hh := congrArg (fun f : H →* G => f h) he
    change g * φ h * g⁻¹ = ψ h at hh
    calc
      g * φ h = (g * φ h * g⁻¹) * g := by simp [mul_assoc]
      _ = ψ h * g := by rw [hh]

theorem nat_comp {φ ψ χ : H →* G} {g k : G}
    (hg : isNatIsoBH φ ψ g) (hk : isNatIsoBH ψ χ k) :
    isNatIsoBH φ χ (k * g) := by
  intro h
  rw [mul_assoc, hg h, ← mul_assoc, hk h, mul_assoc]

theorem nat_inv {φ ψ : H →* G} {g : G} (hg : isNatIsoBH φ ψ g) :
    isNatIsoBH ψ φ g⁻¹ := by
  intro h
  calc
    g⁻¹ * ψ h = g⁻¹ * (ψ h * g) * g⁻¹ := by simp [mul_assoc]
    _ = φ h * g⁻¹ := by rw [← hg h, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]

end OMA.P_mo_487506

open OMA.P_mo_487506

theorem OMA.solution : type_of% @OMA.S_mo_487506.main := by
  constructor
  · intro H G hH hG
    refine ⟨conj_one, conj_mul, nat_iff_conj, ?_, ?_, ?_⟩
    · intro φ h
      simp
    · intro φ ψ χ g k hg hk
      exact nat_comp hg hk
    · intro φ ψ g hg
      exact nat_inv hg
  · intro Obj Mor idM comp id_comp H G hH hG resH resG resG_id resG_comp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T g Φ hn U V f u h
      change resG V U u (resG U T f g * Φ U f h * (resG U T f g)⁻¹) =
        resG V T (comp V U T f u) g * Φ V (comp V U T f u) (resH V U u h) *
          (resG V T (comp V U T f u) g)⁻¹
      rw [map_mul, map_mul, map_inv, hn U V f u h, resG_comp]
    · intro T Φ
      funext U f
      change conjHom (resG U T f 1) (Φ U f) = Φ U f
      rw [map_one, conj_one]
    · intro T g k Φ
      funext U f
      change conjHom (resG U T f (g * k)) (Φ U f) =
        conjHom (resG U T f g) (conjHom (resG U T f k) (Φ U f))
      rw [map_mul, conj_mul]
    · intro T T' v g Φ
      funext U f
      change conjHom (resG U T (comp U T' T v f) g) (Φ U (comp U T' T v f)) =
        conjHom (resG U T' f (resG T' T v g)) (Φ U (comp U T' T v f))
      rw [resG_comp]
    · intro T Φ₁ Φ₂
      have eval_eta (η : ∀ U, Mor U T → G U)
          (hη : isPrestackMor2 comp resG T Φ₁ Φ₂ η) (U : Obj) (f : Mor U T) :
          resG U T f (η T (idM T)) = η U f := by
        simpa only [id_comp] using hη.1 T U (idM T) f
      refine ⟨?_, ?_, resG_id T, eval_eta⟩
      · intro g he
        constructor
        · intro U V f u
          exact resG_comp V U T f u g
        · intro U f
          apply (nat_iff_conj (Φ₁ U f) (Φ₂ U f) (resG U T f g)).2
          exact congrArg (fun Φ : ∀ U, Mor U T → H U →* G U => Φ U f) he
      · intro η hη
        funext U f
        change conjHom (resG U T f (η T (idM T))) (Φ₁ U f) = Φ₂ U f
        rw [eval_eta η hη U f]
        exact (nat_iff_conj (Φ₁ U f) (Φ₂ U f) (η U f)).1 (hη.2 U f)
    · intro T Φ₁ Φ₂ Φ₃ η₁ η₂ h₁ h₂
      constructor
      · intro U V f u
        change resG V U u (η₂ U f * η₁ U f) =
          η₂ V (comp V U T f u) * η₁ V (comp V U T f u)
        rw [map_mul, h₁.1 U V f u, h₂.1 U V f u]
      · intro U f
        exact nat_comp (h₁.2 U f) (h₂.2 U f)
