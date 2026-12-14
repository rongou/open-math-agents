import OMAReductions.R_arxiv_2403_17783_R1

open OMA.S_arxiv_2403_17783

namespace OMA.R_arxiv_2403_17783_R1_H2_R1

/-!
# Semiregular clique-coclique bound, regular-socle EKR closure, and O'Nan–Scott split

For every transitive permutation group `G ≤ Perm (Fin n)` and every intersecting subset
`S ⊆ G`, any semiregular subgroup `R ≤ G` satisfies the clique-coclique inequality
`|S| * |R| ≤ |G| = |G_x| * n`. Consequently:

1. Every transitive group with a semiregular subgroup `R` of order `|R| ≥ √n` satisfies
   `|S|² ≤ |G_x|² * n` (with constant `C = 1`), and any regular subgroup gives the strict
   Erdős–Ko–Rado bound `|S| ≤ |G_x|`.
2. Any subgroup centralizing a transitive subgroup is semiregular. In a quasiprimitive group,
   both a nontrivial abelian normal subgroup (type HA) and a pair of nontrivial normal
   subgroups with trivial intersection (types HS and HC) therefore yield a regular normal
   subgroup and satisfy `|S| ≤ |G_x|`.
3. Every transitive group of prime degree `p` contains a regular cyclic subgroup of order `p`
   by Cauchy's theorem and therefore satisfies `|S| ≤ |G_x|`.

This discharges all prime-degree actions, all quasiprimitive groups with a regular or
`≥ √n`-semiregular subgroup (including O'Nan–Scott types HA, HS, HC, TW, SD, CD), and splits
the remaining composite-degree nonabelian-monolithic core into the almost-simple case (`H1`,
possessing a simple normal subgroup) and the product-action case (`H2`, no simple normal
subgroup).
-/

/-- Almost-simple core (composite degree, no semiregular subgroup of order `≥ √n`, possessing a
simple normal subgroup). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
    Quasiprimitive G →
      ¬ n.Prime →
      (¬ ∃ R : Subgroup G, (∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1) ∧ n ≤ Nat.card R ^ 2) →
      (∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N) →
        ∀ (S : Finset G) (x : Fin n),
          (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
            S.card ^ 2 ≤ C * Nat.card (MulAction.stabilizer G x) ^ 2 * n

/-- Product-action core (composite degree, no semiregular subgroup of order `≥ √n`, monolithic
with nonabelian non-simple socle). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (Equiv.Perm (Fin n))),
    Quasiprimitive G →
      ¬ n.Prime →
      (¬ ∃ R : Subgroup G, (∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1) ∧ n ≤ Nat.card R ^ 2) →
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∃ a ∈ N, ∃ b ∈ N, a * b ≠ b * a) →
      (∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → N₁ ≠ ⊥ → N₂ ≠ ⊥ → N₁ ⊓ N₂ ≠ ⊥) →
      (¬ ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N) →
        ∀ (S : Finset G) (x : Fin n),
          (∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) →
            S.card ^ 2 ≤ C * Nat.card (MulAction.stabilizer G x) ^ 2 * n

/-- Clique-coclique inequality for a semiregular subgroup: `|S| * |R| ≤ |G|`. -/
theorem card_mul_semiregular_le {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (R : Subgroup G) (hsemi : ∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1)
    (S : Finset G) (hinter : ∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) :
    S.card * Nat.card R ≤ Nat.card G := by
  classical
  let f : G × R → G := fun p => p.1 * (p.2 : G)
  have hinj : Set.InjOn f ↑(S ×ˢ (Finset.univ : Finset R)) := by
    rintro ⟨s₁, r₁⟩ h₁ ⟨s₂, r₂⟩ h₂ heq
    have hs₁ : s₁ ∈ S := (Finset.mem_product.mp h₁).1
    have hs₂ : s₂ ∈ S := (Finset.mem_product.mp h₂).1
    change s₁ * (r₁ : G) = s₂ * (r₂ : G) at heq
    obtain ⟨y, hy⟩ := hinter s₁ hs₁ s₂ hs₂
    have hr : s₂⁻¹ * s₁ = ((r₂ * r₁⁻¹ : R) : G) := by
      have h1 : s₂⁻¹ * (s₁ * (r₁ : G)) = s₂⁻¹ * (s₂ * (r₂ : G)) := congrArg (s₂⁻¹ * ·) heq
      simp only [← mul_assoc] at h1
      rw [inv_mul_cancel, one_mul] at h1
      have h2 := congrArg (· * (r₁ : G)⁻¹) h1
      simp only [mul_assoc, mul_inv_cancel, mul_one] at h2
      simpa using h2
    have hfix : (((r₂ * r₁⁻¹ : R) : G)) • y = y := by
      rw [← hr, mul_smul, hy, inv_smul_smul]
    have hreq : r₂ * r₁⁻¹ = 1 := hsemi (r₂ * r₁⁻¹) y hfix
    have hr12 : r₁ = r₂ := (mul_inv_eq_one.mp hreq).symm
    subst hr12
    have hs12 : s₁ = s₂ := mul_right_cancel heq
    exact Prod.ext hs12 rfl
  have hcard_prod : (S ×ˢ (Finset.univ : Finset R)).card = S.card * Nat.card R := by
    rw [Finset.card_product, Finset.card_univ, Nat.card_eq_fintype_card]
  calc S.card * Nat.card R
      = (S ×ˢ (Finset.univ : Finset R)).card := hcard_prod.symm
    _ = ((S ×ˢ (Finset.univ : Finset R)).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset G).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Nat.card G := by rw [Finset.card_univ, Nat.card_eq_fintype_card]

/-- Orbit-stabilizer identity for a pretransitive subgroup of `Perm (Fin n)`. -/
theorem card_group_eq_stabilizer_mul {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : MulAction.IsPretransitive G (Fin n)) (x : Fin n) :
    Nat.card G = Nat.card (MulAction.stabilizer G x) * n := by
  classical
  have horb : MulAction.orbit G x = Set.univ := MulAction.orbit_eq_univ G x
  have hcard_orb : Nat.card (MulAction.orbit G x) = n := by
    rw [horb, Nat.card_eq_fintype_card]
    simp
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    hcard_orb] at hos
  rw [← hos, mul_comm]

/-- Any transitive group with a semiregular subgroup of order `≥ √n` satisfies the `C = 1`
square-root intersection bound. -/
theorem bound_of_semiregular_sq_ge {n : ℕ} (hn : 0 < n) (G : Subgroup (Equiv.Perm (Fin n)))
    (htrans : MulAction.IsPretransitive G (Fin n))
    (R : Subgroup G) (hsemi : ∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1)
    (hR : n ≤ Nat.card R ^ 2)
    (S : Finset G) (x : Fin n) (hinter : ∀ g ∈ S, ∀ h ∈ S, ∃ y : Fin n, g • y = h • y) :
    S.card ^ 2 ≤ Nat.card (MulAction.stabilizer G x) ^ 2 * n := by
  have h1 : S.card * Nat.card R ≤ Nat.card (MulAction.stabilizer G x) * n := by
    rw [← card_group_eq_stabilizer_mul G htrans x]
    exact card_mul_semiregular_le G R hsemi S hinter
  have h2 : S.card ^ 2 * n ≤ S.card ^ 2 * Nat.card R ^ 2 := Nat.mul_le_mul_left _ hR
  have h3 : S.card ^ 2 * Nat.card R ^ 2 ≤ (Nat.card (MulAction.stabilizer G x) * n) ^ 2 := by
    calc S.card ^ 2 * Nat.card R ^ 2 = (S.card * Nat.card R) ^ 2 := by ring
      _ ≤ (Nat.card (MulAction.stabilizer G x) * n) ^ 2 := Nat.pow_le_pow_left h1 2
  have h4 : S.card ^ 2 * n ≤ Nat.card (MulAction.stabilizer G x) ^ 2 * n * n := by
    have hsq : (Nat.card (MulAction.stabilizer G x) * n) ^ 2 =
        Nat.card (MulAction.stabilizer G x) ^ 2 * n * n := by ring
    exact h2.trans (hsq ▸ h3)
  exact Nat.le_of_mul_le_mul_right h4 hn

/-- Any subgroup commuting elementwise with a transitive subgroup acts semiregularly. -/
theorem semiregular_of_commute_transitive {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (M N : Subgroup G) (hM : MulAction.IsPretransitive M (Fin n))
    (hcomm : ∀ a ∈ N, ∀ b ∈ M, a * b = b * a) :
    ∀ r : N, ∀ y : Fin n, (r : G) • y = y → r = 1 := by
  intro r y hy
  apply Subtype.ext
  apply Subtype.ext
  refine Equiv.ext fun z => ?_
  obtain ⟨b, hb⟩ := hM.exists_smul_eq y z
  have hbm : (b : G) • y = z := hb
  have hcb : (r : G) * (b : G) = (b : G) * (r : G) := hcomm r.1 r.2 b.1 b.2
  change ((r : G) • z) = z
  rw [← hbm, ← mul_smul, hcb, mul_smul, hy, hbm]

/-- A transitive semiregular subgroup has order equal to the degree `n`. -/
theorem card_eq_of_transitive_semiregular {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (N : Subgroup G)
    (htrans : MulAction.IsPretransitive N (Fin n))
    (hsemi : ∀ r : N, ∀ y : Fin n, (r : G) • y = y → r = 1) :
    Nat.card N = n := by
  classical
  let x : Fin n := ⟨0, hn⟩
  have horb : MulAction.orbit N x = Set.univ := MulAction.orbit_eq_univ N x
  have hcard_orb : Nat.card (MulAction.orbit N x) = n := by
    rw [horb, Nat.card_eq_fintype_card]
    simp
  have hstab : Nat.card (MulAction.stabilizer N x) = 1 := by
    have hsub : Subsingleton (MulAction.stabilizer N x) := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      have ha : a.1 = 1 := hsemi a.1 x a.2
      have hb : b.1 = 1 := hsemi b.1 x b.2
      exact ha.trans hb.symm
    exact Nat.card_unique
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group N x
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    hcard_orb, hstab, mul_one] at hos
  exact hos.symm

/-- Quasiprimitive groups with a nontrivial abelian normal subgroup (affine / HA type) possess a
regular normal subgroup. -/
theorem exists_regular_of_abelian_normal {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (hqp : Quasiprimitive G)
    (N : Subgroup G) (hN : N.Normal) (hne : N ≠ ⊥)
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    ∃ R : Subgroup G, (∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1) ∧ Nat.card R = n := by
  have htrans : MulAction.IsPretransitive N (Fin n) := hqp.2 N hN hne
  have hsemi := semiregular_of_commute_transitive G N N htrans hab
  exact ⟨N, hsemi, card_eq_of_transitive_semiregular hn G N htrans hsemi⟩

/-- Quasiprimitive groups with two nontrivial normal subgroups having trivial intersection
(types HS and HC) possess a regular normal subgroup. -/
theorem exists_regular_of_disjoint_normals {n : ℕ} (hn : 0 < n)
    (G : Subgroup (Equiv.Perm (Fin n))) (hqp : Quasiprimitive G)
    (N₁ N₂ : Subgroup G) (h1 : N₁.Normal) (h2 : N₂.Normal)
    (hne1 : N₁ ≠ ⊥) (hne2 : N₂ ≠ ⊥) (hdisj : N₁ ⊓ N₂ = ⊥) :
    ∃ R : Subgroup G, (∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1) ∧ Nat.card R = n := by
  have hcomm : ∀ a ∈ N₁, ∀ b ∈ N₂, a * b = b * a := by
    intro a ha b hb
    have hc1 : a * b * a⁻¹ * b⁻¹ ∈ N₁ := by
      have hconj : b * a⁻¹ * b⁻¹ ∈ N₁ := h1.conj_mem a⁻¹ (N₁.inv_mem ha) b
      simpa [mul_assoc] using N₁.mul_mem ha hconj
    have hc2 : a * b * a⁻¹ * b⁻¹ ∈ N₂ := by
      have hconj : a * b * a⁻¹ ∈ N₂ := h2.conj_mem b hb a
      exact N₂.mul_mem hconj (N₂.inv_mem hb)
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ N₁ ⊓ N₂ := ⟨hc1, hc2⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have h3 := congrArg (· * (b * a)) hmem
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, one_mul] at h3
    exact h3
  have hsemi := semiregular_of_commute_transitive G N₂ N₁ (hqp.2 N₂ h2 hne2) hcomm
  exact ⟨N₁, hsemi, card_eq_of_transitive_semiregular hn G N₁ (hqp.2 N₁ h1 hne1) hsemi⟩

/-- Prime-degree regular-subgroup theorem: every transitive group of prime degree `p` contains a
regular cyclic subgroup of order `p` (via Cauchy's theorem). -/
theorem exists_regular_of_prime_degree {p : ℕ} (hp : p.Prime)
    (G : Subgroup (Equiv.Perm (Fin p))) (htrans : MulAction.IsPretransitive G (Fin p)) :
    ∃ R : Subgroup G, (∀ r : R, ∀ y : Fin p, (r : G) • y = y → r = 1) ∧ Nat.card R = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let x₀ : Fin p := ⟨0, hp.pos⟩
  have hdvd : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, card_group_eq_stabilizer_mul G htrans x₀]
    exact dvd_mul_left p _
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  let R : Subgroup G := Subgroup.zpowers g
  have hRcard : Nat.card R = p := by
    rw [Nat.card_zpowers, hg]
  refine ⟨R, ?_, hRcard⟩
  intro r y hfix
  by_contra hr1
  have hr_ord_gt : 1 < orderOf r := by
    have hpos : 0 < orderOf r := orderOf_pos r
    have hne1 : orderOf r ≠ 1 := fun h => hr1 (orderOf_eq_one_iff.mp h)
    omega
  have hr_dvd : orderOf r ∣ p := by
    have hd := orderOf_dvd_natCard r
    rwa [hRcard] at hd
  have hr_ord : orderOf r = p := (hp.eq_one_or_self_of_dvd _ hr_dvd).resolve_left (by omega)
  have hgen : Subgroup.zpowers r = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hr_ord, hRcard]
  have hg_in_R : g ∈ R := Subgroup.mem_zpowers g
  have hg_pow : (⟨g, hg_in_R⟩ : R) ∈ Subgroup.zpowers r := by
    rw [hgen]; exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg_pow
  have hfix_r : ∀ m : ℤ, ((r : G) ^ m) • y = y := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, mul_smul, hfix, ih]
    | pred i ih =>
      rw [zpow_sub_one, mul_smul]
      have hinv : (r : G)⁻¹ • y = y := by
        calc (r : G)⁻¹ • y = (r : G)⁻¹ • ((r : G) • y) := by rw [hfix]
          _ = y := inv_smul_smul _ _
      rw [hinv, ih]
  have hg_fix_y : g • y = y := by
    have hgk : (r : G) ^ k = g := by
      have := congrArg (Subtype.val : R → G) hk
      simpa using this
    rw [← hgk]
    exact hfix_r k
  have hfix_g : ∀ m : ℤ, (g ^ m) • y = y := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih => rw [zpow_add_one, mul_smul, hg_fix_y, ih]
    | pred i ih =>
      rw [zpow_sub_one, mul_smul]
      have hinv : g⁻¹ • y = y := by
        calc g⁻¹ • y = g⁻¹ • (g • y) := by rw [hg_fix_y]
          _ = y := inv_smul_smul _ _
      rw [hinv, ih]
  have hR_fix_y : ∀ a : R, (a : G) • y = y := by
    intro a
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp a.2
    rw [← hm]
    exact hfix_g m
  have hall_fix : ∀ z : Fin p, g • z = z := by
    intro z
    have horb_dvd : Nat.card (MulAction.orbit R z) ∣ p := by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group R z
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card, hRcard] at hos
      exact ⟨_, hos.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ horb_dvd with h1 | hp_orb
    · have hsub : Subsingleton (MulAction.orbit R z) :=
        (Nat.card_eq_one_iff_unique.mp h1).1
      have hz1 : (⟨z, MulAction.mem_orbit_self z⟩ : MulAction.orbit R z) =
          ⟨g • z, ⟨⟨g, hg_in_R⟩, rfl⟩⟩ := Subsingleton.elim _ _
      exact (congrArg Subtype.val hz1).symm
    · exfalso
      have hsub_univ : (MulAction.orbit R z : Set (Fin p)) = Set.univ := by
        have hfin : (MulAction.orbit R z).toFinset = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hp_orb, Finset.card_univ,
            Fintype.card_fin]
        ext w
        simpa [Set.mem_toFinset] using congrArg (w ∈ ·) hfin
      have hy_mem : y ∈ MulAction.orbit R z := by rw [hsub_univ]; trivial
      obtain ⟨a, ha⟩ := hy_mem
      have hay : (a : G) • z = y := ha
      have hza : z = (a⁻¹ : R) • y := by
        calc z = (a : G)⁻¹ • ((a : G) • z) := (inv_smul_smul _ _).symm
          _ = (a⁻¹ : R) • y := by rw [hay]; rfl
      have hzy : z = y := hza.trans (hR_fix_y a⁻¹)
      have horb_y : MulAction.orbit R y = {y} := by
        ext w
        constructor
        · rintro ⟨b, hb⟩; exact hb.symm.trans (hR_fix_y b)
        · intro hwy; rw [Set.mem_singleton_iff.mp hwy]; exact MulAction.mem_orbit_self y
      rw [hzy, horb_y] at hsub_univ
      have hcard1 : Fintype.card (Fin p) = 1 := by
        have h1 : (Finset.univ : Finset (Fin p)) = {y} := by
          ext w
          simpa using congrArg (w ∈ ·) hsub_univ.symm
        rw [← Finset.card_univ, h1, Finset.card_singleton]
      rw [Fintype.card_fin] at hcard1
      have := hp.two_le
      omega
  have hg1 : g = 1 := by
    apply Subtype.ext
    refine Equiv.ext fun z => ?_
    exact hall_fix z
  rw [hg1, orderOf_one] at hg
  have := hp.two_le
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2403_17783_R1.H2 := by
  rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  refine ⟨max 1 (max C₁ C₂), fun n hn G hqp S x hinter => ?_⟩
  have h1le : 1 ≤ max 1 (max C₁ C₂) := le_max_left _ _
  have hC1le : C₁ ≤ max 1 (max C₁ C₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hC2le : C₂ ≤ max 1 (max C₁ C₂) := (le_max_right _ _).trans (le_max_right _ _)
  by_cases hsemi : ∃ R : Subgroup G,
      (∀ r : R, ∀ y : Fin n, (r : G) • y = y → r = 1) ∧ n ≤ Nat.card R ^ 2
  · rcases hsemi with ⟨R, hRsemi, hRsq⟩
    have hbd := bound_of_semiregular_sq_ge hn G hqp.1 R hRsemi hRsq S x hinter
    calc S.card ^ 2 ≤ 1 * Nat.card (MulAction.stabilizer G x) ^ 2 * n := by simpa using hbd
      _ ≤ max 1 (max C₁ C₂) * Nat.card (MulAction.stabilizer G x) ^ 2 * n := by gcongr
  · by_cases hprime : n.Prime
    · obtain ⟨R, hRsemi, hRcard⟩ := exists_regular_of_prime_degree hprime G hqp.1
      exfalso
      exact hsemi ⟨R, hRsemi, by rw [hRcard]; exact Nat.le_self_pow (by decide) n⟩
    · by_cases hsimp : ∃ N : Subgroup G, N.Normal ∧ IsSimpleGroup N
      · have hbd := hC₁ n hn G hqp hprime hsemi hsimp S x hinter
        exact hbd.trans (by gcongr)
      · have hnonab : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∃ a ∈ N, ∃ b ∈ N, a * b ≠ b * a := by
          intro N hN hne
          by_contra hab
          push Not at hab
          obtain ⟨R, hRsemi, hRcard⟩ := exists_regular_of_abelian_normal hn G hqp N hN hne hab
          exact hsemi ⟨R, hRsemi, by rw [hRcard]; exact Nat.le_self_pow (by decide) n⟩
        have hmono : ∀ N₁ N₂ : Subgroup G, N₁.Normal → N₂.Normal → N₁ ≠ ⊥ → N₂ ≠ ⊥ →
            N₁ ⊓ N₂ ≠ ⊥ := by
          intro N₁ N₂ h1 h2 hne1 hne2 hdisj
          obtain ⟨R, hRsemi, hRcard⟩ :=
            exists_regular_of_disjoint_normals hn G hqp N₁ N₂ h1 h2 hne1 hne2 hdisj
          exact hsemi ⟨R, hRsemi, by rw [hRcard]; exact Nat.le_self_pow (by decide) n⟩
        have hbd := hC₂ n hn G hqp hprime hsemi hnonab hmono hsimp S x hinter
        exact hbd.trans (by gcongr)

end OMA.R_arxiv_2403_17783_R1_H2_R1
