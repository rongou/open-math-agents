import OMAStatements.S_mo_346063

namespace OMA.P_mo_346063

open OMA.S_mo_346063

section RingHelpers

variable {K : Type} (R : PosRingData K)

private theorem r_add_zero (a : K) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem r_neg_add (a : K) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem r_add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, r_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem r_neg_zero : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.add R.zero R.zero := by
    rw [R.add_neg, R.zero_add]
  exact r_add_left_cancel R h

private theorem r_neg_unique {a b : K} (h : R.add a b = R.zero) : b = R.neg a := by
  apply r_add_left_cancel R (a := a)
  rw [h, R.add_neg]

end RingHelpers

section ModHelpers

variable {K V : Type} {R : PosRingData K} (M : InnerModData R V)

private theorem m_add_zero (x : V) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem m_neg_add (x : V) : M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

private theorem m_add_left_cancel {x y z : V} (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, m_neg_add, M.zero_add, M.zero_add] at h1
  exact h1

private theorem m_neg_unique {x y : V} (h : M.add x y = M.zero) : y = M.neg x := by
  apply m_add_left_cancel M (x := x)
  rw [h, M.add_neg]

private theorem m_neg_zero : M.neg M.zero = M.zero := by
  symm
  exact m_neg_unique M (M.zero_add M.zero)

private theorem m_neg_neg (x : V) : M.neg (M.neg x) = x := by
  symm
  exact m_neg_unique M (m_neg_add M x)

private theorem m_neg_add_distrib (x y : V) : M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  symm
  apply m_neg_unique M
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
      M.add_assoc (M.neg x) y (M.neg y), M.add_neg, m_add_zero, M.add_neg]

private theorem m_eq_of_add_neg_zero {x y : V} (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, m_neg_add, m_add_zero, M.zero_add] at h1
  exact h1

private theorem m_sub_add_cancel (x y : V) : M.add (M.add x (M.neg y)) y = x := by
  rw [M.add_assoc, m_neg_add, m_add_zero]

private theorem m_ip_add_right (x y z : V) : M.ip x (M.add y z) = R.add (M.ip x y) (M.ip x z) := by
  rw [M.ip_symm, M.ip_add_left, M.ip_symm y x, M.ip_symm z x]

private theorem m_ip_zero_left (y : V) : M.ip M.zero y = R.zero := by
  have h1 : M.ip M.zero y = R.add (M.ip M.zero y) (M.ip M.zero y) := by
    conv => lhs; rw [← M.zero_add M.zero]
    exact M.ip_add_left M.zero M.zero y
  have h2 : R.add (M.ip M.zero y) R.zero = R.add (M.ip M.zero y) (M.ip M.zero y) := by
    rw [r_add_zero, ← h1]
  exact (r_add_left_cancel R h2).symm

private theorem m_ip_zero_right (x : V) : M.ip x M.zero = R.zero := by
  rw [M.ip_symm, m_ip_zero_left]

private theorem m_ip_neg_left (x y : V) : M.ip (M.neg x) y = R.neg (M.ip x y) := by
  apply r_neg_unique R
  rw [← M.ip_add_left, M.add_neg, m_ip_zero_left]

private theorem m_ortho_sum_zero {x y : V} (hortho : M.ip x y = R.zero)
    (hsum : M.add x y = M.zero) : x = M.zero ∧ y = M.zero := by
  have h0 : M.ip (M.add x y) (M.add x y) = R.zero := by
    rw [hsum, m_ip_zero_left]
  rw [M.ip_add_left, m_ip_add_right, m_ip_add_right, hortho, M.ip_symm y x, hortho,
      r_add_zero, R.zero_add] at h0
  have ⟨hx, hy⟩ := R.nonneg_add_eq_zero _ _ (M.ip_nonneg x) (M.ip_nonneg y) h0
  exact ⟨M.ip_self_zero x hx, M.ip_self_zero y hy⟩

private theorem m_ortho3_sum_zero {x y z : V}
    (hxy : M.ip x y = R.zero) (hxz : M.ip x z = R.zero) (hyz : M.ip y z = R.zero)
    (hsum : M.add x (M.add y z) = M.zero) : x = M.zero ∧ y = M.zero ∧ z = M.zero := by
  have hxyz : M.ip x (M.add y z) = R.zero := by
    rw [m_ip_add_right, hxy, hxz, R.zero_add]
  have ⟨hx, hyz_sum⟩ := m_ortho_sum_zero M hxyz hsum
  have ⟨hy, hz⟩ := m_ortho_sum_zero M hyz hyz_sum
  exact ⟨hx, hy, hz⟩

private theorem add_map_zero {W : Type} (N : InnerModData R W) (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  have h1 : f M.zero = N.add (f M.zero) (f M.zero) := by
    conv => lhs; rw [← M.zero_add M.zero]
    exact hf M.zero M.zero
  have h2 : N.add (f M.zero) N.zero = N.add (f M.zero) (f M.zero) := by
    rw [m_add_zero, ← h1]
  exact (m_add_left_cancel N h2).symm

private theorem add_map_neg {W : Type} (N : InnerModData R W) (f : V → W)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) (x : V) :
    f (M.neg x) = N.neg (f x) := by
  apply m_neg_unique N
  rw [← hf, M.add_neg, add_map_zero M N f hf]

end ModHelpers

section Part1

variable {K V₀ V₁ V₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable (C : DolbeaultComplex M₀ M₁ M₂)

private theorem d0_zero : C.d₀ M₀.zero = M₁.zero :=
  add_map_zero M₀ M₁ C.d₀ C.d₀_add

private theorem d1_zero : C.d₁ M₁.zero = M₂.zero :=
  add_map_zero M₁ M₂ C.d₁ C.d₁_add

private theorem d0s_zero : C.d₀s M₁.zero = M₀.zero :=
  add_map_zero M₁ M₀ C.d₀s C.d₀s_add

private theorem d1s_zero : C.d₁s M₂.zero = M₁.zero :=
  add_map_zero M₂ M₁ C.d₁s C.d₁s_add

private theorem d0_neg (x : V₀) : C.d₀ (M₀.neg x) = M₁.neg (C.d₀ x) :=
  add_map_neg M₀ M₁ C.d₀ C.d₀_add x

private theorem d1_neg (x : V₁) : C.d₁ (M₁.neg x) = M₂.neg (C.d₁ x) :=
  add_map_neg M₁ M₂ C.d₁ C.d₁_add x

private theorem d0s_neg (x : V₁) : C.d₀s (M₁.neg x) = M₀.neg (C.d₀s x) :=
  add_map_neg M₁ M₀ C.d₀s C.d₀s_add x

private theorem d1s_neg (x : V₂) : C.d₁s (M₂.neg x) = M₁.neg (C.d₁s x) :=
  add_map_neg M₂ M₁ C.d₁s C.d₁s_add x

private theorem lap_add (α β : V₁) :
    laplacian C (M₁.add α β) = M₁.add (laplacian C α) (laplacian C β) := by
  unfold laplacian
  rw [C.d₀s_add, C.d₀_add, C.d₁_add, C.d₁s_add]
  rw [M₁.add_assoc, M₁.add_assoc]
  congr 1
  rw [← M₁.add_assoc, M₁.add_comm (C.d₀ (C.d₀s β)) (C.d₁s (C.d₁ α)), M₁.add_assoc]

private theorem lap_zero : laplacian C M₁.zero = M₁.zero :=
  add_map_zero M₁ M₁ (laplacian C) (lap_add C)

private theorem lap_neg (α : V₁) : laplacian C (M₁.neg α) = M₁.neg (laplacian C α) :=
  add_map_neg M₁ M₁ (laplacian C) (lap_add C) α

private theorem lap_self_adj (α β : V₁) :
    M₁.ip (laplacian C α) β = M₁.ip α (laplacian C β) := by
  unfold laplacian
  rw [M₁.ip_add_left, m_ip_add_right]
  congr 1
  · rw [C.d₀_adj, M₁.ip_symm α (C.d₀ (C.d₀s β)), C.d₀_adj, M₀.ip_symm]
  · rw [M₁.ip_symm (C.d₁s (C.d₁ α)) β, ← C.d₁_adj, M₂.ip_symm, C.d₁_adj]

private theorem lap_energy (α : V₁) :
    M₁.ip (laplacian C α) α =
      R.add (M₀.ip (C.d₀s α) (C.d₀s α)) (M₂.ip (C.d₁ α) (C.d₁ α)) := by
  unfold laplacian
  rw [M₁.ip_add_left, C.d₀_adj, M₁.ip_symm (C.d₁s (C.d₁ α)) α, ← C.d₁_adj]

private theorem harmonic_iff (α : V₁) :
    laplacian C α = M₁.zero ↔ C.d₁ α = M₂.zero ∧ C.d₀s α = M₀.zero := by
  constructor
  · intro h
    have he := lap_energy C α
    rw [h, m_ip_zero_left] at he
    have ⟨h0, h1⟩ :=
      R.nonneg_add_eq_zero _ _ (M₀.ip_nonneg (C.d₀s α)) (M₂.ip_nonneg (C.d₁ α)) he.symm
    exact ⟨M₂.ip_self_zero _ h1, M₀.ip_self_zero _ h0⟩
  · rintro ⟨h1, h0⟩
    unfold laplacian
    rw [h0, h1, d0_zero, d1s_zero, M₁.zero_add]

private theorem hodge_ortho (h : V₁) (β : V₀) (γ : V₂) (hh : laplacian C h = M₁.zero) :
    M₁.ip h (C.d₀ β) = R.zero ∧ M₁.ip h (C.d₁s γ) = R.zero ∧ M₁.ip (C.d₀ β) (C.d₁s γ) = R.zero := by
  have ⟨hd1, hd0s⟩ := (harmonic_iff C h).mp hh
  refine ⟨?_, ?_, ?_⟩
  · rw [M₁.ip_symm, C.d₀_adj, hd0s, m_ip_zero_right]
  · rw [← C.d₁_adj, hd1, m_ip_zero_left]
  · rw [← C.d₁_adj, C.dd_zero, m_ip_zero_left]

private theorem hodge_unique (h₁ h₂ : V₁) (β₁ β₂ : V₀) (γ₁ γ₂ : V₂)
    (hh₁ : laplacian C h₁ = M₁.zero) (hh₂ : laplacian C h₂ = M₁.zero)
    (heq : M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)) =
      M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂))) :
    h₁ = h₂ ∧ C.d₀ β₁ = C.d₀ β₂ ∧ C.d₁s γ₁ = C.d₁s γ₂ := by
  let dh := M₁.add h₁ (M₁.neg h₂)
  let dβ := M₀.add β₁ (M₀.neg β₂)
  let dγ := M₂.add γ₁ (M₂.neg γ₂)
  have hdh : laplacian C dh = M₁.zero := by
    rw [lap_add, lap_neg, hh₁, hh₂, m_neg_zero, M₁.zero_add]
  have hd0 : C.d₀ dβ = M₁.add (C.d₀ β₁) (M₁.neg (C.d₀ β₂)) := by
    rw [C.d₀_add, d0_neg]
  have hd1s : C.d₁s dγ = M₁.add (C.d₁s γ₁) (M₁.neg (C.d₁s γ₂)) := by
    rw [C.d₁s_add, d1s_neg]
  have hsum : M₁.add dh (M₁.add (C.d₀ dβ) (C.d₁s dγ)) = M₁.zero := by
    have hsub : M₁.add (M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)))
        (M₁.neg (M₁.add h₂ (M₁.add (C.d₀ β₂) (C.d₁s γ₂)))) = M₁.zero := by
      rw [heq, M₁.add_neg]
    rw [m_neg_add_distrib, m_neg_add_distrib] at hsub
    have hrearr :
        M₁.add (M₁.add h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)))
          (M₁.add (M₁.neg h₂) (M₁.add (M₁.neg (C.d₀ β₂)) (M₁.neg (C.d₁s γ₂)))) =
        M₁.add dh (M₁.add (C.d₀ dβ) (C.d₁s dγ)) := by
      rw [hd0, hd1s]
      simp only [dh]
      -- Rearrange 6-term abelian sum cleanly
      have h4 : ∀ a b c d : V₁,
          M₁.add (M₁.add a b) (M₁.add c d) = M₁.add (M₁.add a c) (M₁.add b d) := fun a b c d => by
        rw [M₁.add_assoc, M₁.add_assoc]
        congr 1
        rw [← M₁.add_assoc, M₁.add_comm b c, M₁.add_assoc]
      rw [h4 h₁ (M₁.add (C.d₀ β₁) (C.d₁s γ₁)) (M₁.neg h₂)
            (M₁.add (M₁.neg (C.d₀ β₂)) (M₁.neg (C.d₁s γ₂)))]
      congr 1
      exact h4 (C.d₀ β₁) (C.d₁s γ₁) (M₁.neg (C.d₀ β₂)) (M₁.neg (C.d₁s γ₂))
    rw [← hrearr, hsub]
  have ⟨ho1, ho2, ho3⟩ := hodge_ortho C dh dβ dγ hdh
  have ⟨hz1, hz2, hz3⟩ := m_ortho3_sum_zero M₁ ho1 ho2 ho3 hsum
  rw [hd0] at hz2
  rw [hd1s] at hz3
  exact ⟨m_eq_of_add_neg_zero M₁ hz1, m_eq_of_add_neg_zero M₁ hz2, m_eq_of_add_neg_zero M₁ hz3⟩

private theorem cohom_refl (α : V₁) : CohomEq C α α :=
  ⟨M₀.zero, by rw [M₁.add_neg, d0_zero]⟩

private theorem cohom_symm {α β : V₁} (h : CohomEq C α β) : CohomEq C β α := by
  rcases h with ⟨x, hx⟩
  refine ⟨M₀.neg x, ?_⟩
  rw [d0_neg, ← hx, m_neg_add_distrib, m_neg_neg, M₁.add_comm]

private theorem cohom_trans {α β γ : V₁} (h1 : CohomEq C α β) (h2 : CohomEq C β γ) :
    CohomEq C α γ := by
  rcases h1 with ⟨x, hx⟩
  rcases h2 with ⟨y, hy⟩
  refine ⟨M₀.add x y, ?_⟩
  rw [C.d₀_add, ← hx, ← hy, M₁.add_assoc, ← M₁.add_assoc (M₁.neg β) β (M₁.neg γ),
      m_neg_add, M₁.zero_add]

private theorem cohom_harmonic_iff (h₁ h₂ : V₁)
    (hh₁ : laplacian C h₁ = M₁.zero) (hh₂ : laplacian C h₂ = M₁.zero) :
    CohomEq C h₁ h₂ ↔ h₁ = h₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    have heq : M₁.add h₁ (M₁.add (C.d₀ M₀.zero) (C.d₁s M₂.zero)) =
        M₁.add h₂ (M₁.add (C.d₀ β) (C.d₁s M₂.zero)) := by
      rw [d0_zero, d1s_zero, M₁.zero_add, m_add_zero, m_add_zero, ← hβ, M₁.add_comm h₂,
          m_sub_add_cancel]
    exact (hodge_unique C h₁ h₂ M₀.zero β M₂.zero M₂.zero hh₁ hh₂ heq).1
  · intro heq
    rw [heq]
    exact cohom_refl C h₂

private theorem closed_decomp_coexact_zero {α h : V₁} {β : V₀} {γ : V₂}
    (hclosed : C.d₁ α = M₂.zero) (hh : laplacian C h = M₁.zero)
    (hdec : α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) :
    C.d₁s γ = M₁.zero := by
  have hd1h : C.d₁ h = M₂.zero := ((harmonic_iff C h).mp hh).1
  have hd1d1s : C.d₁ (C.d₁s γ) = M₂.zero := by
    have h1 := congrArg C.d₁ hdec
    rw [hclosed, C.d₁_add, C.d₁_add, hd1h, C.dd_zero, M₂.zero_add, M₂.zero_add] at h1
    exact h1.symm
  apply M₁.ip_self_zero
  rw [← C.d₁_adj, hd1d1s, m_ip_zero_left]

private theorem hodge_iso
    (hdecomp : ∀ α, ∃ h β γ, laplacian C h = M₁.zero ∧
      α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)))
    (α : V₁) (hclosed : C.d₁ α = M₂.zero) :
    ∃ h, laplacian C h = M₁.zero ∧ CohomEq C α h ∧
      ∀ h', laplacian C h' = M₁.zero → CohomEq C α h' → h' = h := by
  rcases hdecomp α with ⟨h, β, γ, hh, hdec⟩
  have hγ : C.d₁s γ = M₁.zero := closed_decomp_coexact_zero C hclosed hh hdec
  have hcohom : CohomEq C α h := by
    refine ⟨β, ?_⟩
    rw [hdec, hγ, m_add_zero, M₁.add_comm h (C.d₀ β), M₁.add_assoc, M₁.add_neg, m_add_zero]
  refine ⟨h, hh, hcohom, fun h' hh' hcohom' => ?_⟩
  exact (cohom_harmonic_iff C h' h hh' hh).mp (cohom_trans C (cohom_symm C hcohom') hcohom)

end Part1

section Part2

variable {K V₀ V₁ V₂ W₀ W₁ W₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable {N₀ : InnerModData R W₀} {N₁ : InnerModData R W₁} {N₂ : InnerModData R W₂}
variable (C : DolbeaultComplex M₀ M₁ M₂) (D : DolbeaultComplex N₀ N₁ N₂)
variable (S : HodgeStarData C D)

private theorem star1_lap (α : V₁) :
    S.star1 (laplacian C α) = laplacian D (S.star1 α) := by
  unfold laplacian
  rw [S.star1_add, S.star1_d0, S.star0_d0s, D.d₁s_smul, ← N₁.smul_mul, S.ε₀_sq, N₁.smul_one]
  rw [S.star1_d1s, S.star2_d1, D.d₀_smul, ← N₁.smul_mul, S.ε₁_sq, N₁.smul_one]
  exact N₁.add_comm _ _

private theorem star1_zero : S.star1 M₁.zero = N₁.zero :=
  add_map_zero M₁ N₁ S.star1 S.star1_add

private theorem star1_harmonic_iff (α : V₁) :
    laplacian C α = M₁.zero ↔ laplacian D (S.star1 α) = N₁.zero := by
  constructor
  · intro h
    rw [← star1_lap C D S, h, star1_zero C D S]
  · intro h
    have h1 : S.star1 (laplacian C α) = S.star1 M₁.zero := by
      rw [star1_lap C D S, h, star1_zero C D S]
    have h2 := congrArg S.inv1 h1
    rw [S.inv1_star1, S.inv1_star1] at h2
    exact h2

private theorem star1_harmonic_bij (β : W₁) (hβ : laplacian D β = N₁.zero) :
    ∃ α, laplacian C α = M₁.zero ∧ S.star1 α = β ∧ ∀ α', S.star1 α' = β → α' = α := by
  refine ⟨S.inv1 β, ?_, S.star1_inv1 β, ?_⟩
  · exact (star1_harmonic_iff C D S (S.inv1 β)).mpr (by rw [S.star1_inv1, hβ])
  · intro α' hα'
    rw [← hα', S.inv1_star1]

end Part2

section Part3

variable {K V₀ V₁ V₂ : Type} {R : PosRingData K}
variable {M₀ : InnerModData R V₀} {M₁ : InnerModData R V₁} {M₂ : InnerModData R V₂}
variable (C : DolbeaultComplex M₀ M₁ M₂) (GD : GreenData C)

private theorem green_of_decomp {α h : V₁} {β : V₀} {γ : V₂}
    (hh : laplacian C h = M₁.zero) (hdec : α = M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ))) :
    GD.H α = h := by
  have heq : M₁.add (GD.H α) (M₁.add (C.d₀ (C.d₀s (GD.G α))) (C.d₁s (C.d₁ (GD.G α)))) =
      M₁.add h (M₁.add (C.d₀ β) (C.d₁s γ)) := by
    rw [← hdec]
    exact (GD.decomp α).symm
  exact (hodge_unique C (GD.H α) h (C.d₀s (GD.G α)) β (C.d₁ (GD.G α)) γ
    (GD.lap_H α) hh heq).1

private theorem green_H_harmonic (h : V₁) (hh : laplacian C h = M₁.zero) :
    GD.H h = h :=
  green_of_decomp C GD hh (by rw [d0_zero, d1s_zero, M₁.zero_add, m_add_zero])

private theorem green_H_idem (α : V₁) : GD.H (GD.H α) = GD.H α :=
  green_H_harmonic C GD (GD.H α) (GD.lap_H α)

private theorem green_H_exact (β : V₀) : GD.H (C.d₀ β) = M₁.zero :=
  green_of_decomp C GD (lap_zero C) (by rw [d1s_zero, m_add_zero, M₁.zero_add])

private theorem green_H_coexact (γ : V₂) : GD.H (C.d₁s γ) = M₁.zero :=
  green_of_decomp C GD (lap_zero C) (by rw [d0_zero, M₁.zero_add, M₁.zero_add])

private theorem green_H_lap (α : V₁) : GD.H (laplacian C α) = M₁.zero :=
  green_of_decomp C GD (lap_zero C) (by unfold laplacian; rw [M₁.zero_add])

private theorem green_cohom_closed (α : V₁) (hclosed : C.d₁ α = M₂.zero) :
    CohomEq C α (GD.H α) := by
  have hdec : α = M₁.add (GD.H α) (M₁.add (C.d₀ (C.d₀s (GD.G α))) (C.d₁s (C.d₁ (GD.G α)))) :=
    GD.decomp α
  have hγ : C.d₁s (C.d₁ (GD.G α)) = M₁.zero :=
    closed_decomp_coexact_zero C hclosed (GD.lap_H α) hdec
  refine ⟨C.d₀s (GD.G α), ?_⟩
  have h1 : α = M₁.add (GD.H α) (C.d₀ (C.d₀s (GD.G α))) := by
    rw [hγ, m_add_zero] at hdec; exact hdec
  calc M₁.add α (M₁.neg (GD.H α))
      = M₁.add (M₁.add (GD.H α) (C.d₀ (C.d₀s (GD.G α)))) (M₁.neg (GD.H α)) := by rw [← h1]
    _ = M₁.add (M₁.add (C.d₀ (C.d₀s (GD.G α))) (GD.H α)) (M₁.neg (GD.H α)) := by rw [M₁.add_comm (GD.H α)]
    _ = M₁.add (C.d₀ (C.d₀s (GD.G α))) (M₁.add (GD.H α) (M₁.neg (GD.H α))) := by rw [M₁.add_assoc]
    _ = C.d₀ (C.d₀s (GD.G α)) := by rw [M₁.add_neg, m_add_zero]

private theorem green_cohom_iff (α₁ α₂ : V₁)
    (h1 : C.d₁ α₁ = M₂.zero) (h2 : C.d₁ α₂ = M₂.zero) :
    CohomEq C α₁ α₂ ↔ GD.H α₁ = GD.H α₂ := by
  constructor
  · rintro ⟨β, hβ⟩
    apply m_eq_of_add_neg_zero M₁
    rw [← add_map_neg M₁ M₁ GD.H GD.H_add, ← GD.H_add, hβ, green_H_exact]
  · intro heq
    have hc1 := green_cohom_closed C GD α₁ h1
    have hc2 := green_cohom_closed C GD α₂ h2
    rw [heq] at hc1
    exact cohom_trans C hc1 (cohom_symm C hc2)

end Part3

section Part4

variable {K : Type} (R : PosRingData K)

private theorem witness_lap (x y : K) :
    laplacian (witnessComplex R) (x, y) = (x, R.zero) := by
  show (R.add x R.zero, R.add R.zero R.zero) = (x, R.zero)
  exact Prod.ext (r_add_zero R x) (R.zero_add R.zero)

private theorem dual_witness_lap (x y : K) :
    laplacian (dualWitnessComplex R) (x, y) = (R.zero, y) := by
  show (R.add R.zero R.zero, R.add R.zero y) = (R.zero, y)
  exact Prod.ext (R.zero_add R.zero) (R.zero_add y)

private theorem witness_not_cohom_zero (hne : R.one ≠ R.zero) :
    ¬ CohomEq (witnessComplex R) (R.zero, R.one) (R.zero, R.zero) := by
  rintro ⟨β, hβ⟩
  have hsnd : R.add R.one (R.neg R.zero) = R.zero := congrArg Prod.snd hβ
  rw [r_neg_zero, r_add_zero] at hsnd
  exact hne hsnd

end Part4

theorem main_proof : type_of% @OMA.S_mo_346063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ C
    exact ⟨lap_self_adj C, lap_energy C, harmonic_iff C, hodge_ortho C,
      hodge_unique C, cohom_harmonic_iff C, hodge_iso C⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ C D S
    exact ⟨star1_lap C D S, star1_harmonic_iff C D S, star1_harmonic_bij C D S⟩
  · intro _ _ _ _ _ _ _ _ C GD
    exact ⟨green_H_idem C GD, green_H_harmonic C GD, green_H_exact C GD,
      green_H_coexact C GD, green_H_lap C GD, green_cohom_closed C GD, green_cohom_iff C GD⟩
  · intro _ R hne
    exact ⟨witness_lap R, dual_witness_lap R,
      fun x y => star1_lap (witnessComplex R) (dualWitnessComplex R) (witnessHodgeStar R) (x, y),
      witness_lap R R.zero R.one,
      fun h => hne (congrArg Prod.snd h),
      witness_not_cohom_zero R hne,
      rfl⟩

end OMA.P_mo_346063

theorem OMA.solution : type_of% @OMA.S_mo_346063.main := OMA.P_mo_346063.main_proof
