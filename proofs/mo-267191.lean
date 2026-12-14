import OMAStatements.S_mo_267191
import Mathlib

namespace MO267191

open Classical

private lemma perm_inv_apply {α : Type*} (p : Equiv.Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma perm_apply_inv {α : Type*} (p : Equiv.Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

/-! ### Section 1: Basic permutation & orbit helpers, reduction to transitive action, and commuting case -/

private lemma comm_apply {α : Type*} (a b : Equiv.Perm α) (x : α) :
    b (a ((a⁻¹ * b⁻¹ * a * b) x)) = a (b x) := by
  change (b * a * (a⁻¹ * b⁻¹ * a * b)) x = (a * b) x
  have h : b * a * (a⁻¹ * b⁻¹ * a * b) = a * b := by group
  rw [h]

private lemma conj_a_eq {α : Type*} (a b : Equiv.Perm α) :
    b⁻¹ * a * b = a * (a⁻¹ * b⁻¹ * a * b) := by
  group

private lemma b_comp_ac_zpow {α : Type*} (a b : Equiv.Perm α) (k : ℤ) (x : α) :
    b (((a * (a⁻¹ * b⁻¹ * a * b)) ^ k) x) = (a ^ k) (b x) := by
  have h : b * ((a * (a⁻¹ * b⁻¹ * a * b)) ^ k) = (a ^ k) * b := by
    rw [← conj_a_eq]
    have h1 : b⁻¹ * a * b = b⁻¹ * a * (b⁻¹)⁻¹ := by simp
    rw [h1, conj_zpow]
    group
  exact congrArg (fun p : Equiv.Perm α => p x) h

private lemma b_comp_ac_pow {α : Type*} (a b : Equiv.Perm α) (k : ℕ) (x : α) :
    b (((a * (a⁻¹ * b⁻¹ * a * b)) ^ k) x) = (a ^ k) (b x) := by
  simpa using b_comp_ac_zpow a b (k : ℤ) x

private lemma sameCycle_iff_exists_pow {α : Type*} [Fintype α] (a : Equiv.Perm α) (x y : α) :
    a.SameCycle x y ↔ ∃ k : ℕ, (a ^ k) x = y :=
  ⟨fun h => let ⟨k, _, hk⟩ := h.exists_pow_eq'; ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, by simpa using hk⟩⟩

private lemma b_sameCycle_iff {α : Type*} (a b : Equiv.Perm α) (x y : α) :
    (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x y ↔ a.SameCycle (b x) (b y) := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (b_comp_ac_zpow a b k x).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply b.injective
    rw [b_comp_ac_zpow, hk]

private lemma inv_conj_iff {α : Type*} (z a : Equiv.Perm α) :
    z⁻¹ * a * z = a⁻¹ ↔ ∀ x : α, z (a x) = a⁻¹ (z x) := by
  constructor
  · intro h x
    have h1 : z⁻¹ (a (z (a x))) = a⁻¹ (a x) := congrArg (fun p : Equiv.Perm α => p (a x)) h
    simp only [perm_inv_apply] at h1
    have h2 := congrArg z h1
    simp only [perm_apply_inv] at h2
    have h3 := congrArg (fun t => a⁻¹ t) h2
    simp only [perm_inv_apply] at h3
    exact h3
  · intro h
    ext x
    change z⁻¹ (a (z x)) = a⁻¹ x
    have h1 := congrArg a (h (a⁻¹ x))
    simp only [perm_apply_inv] at h1
    rw [h1, perm_inv_apply]

private lemma inv_conj_of_invol {α : Type*} (z b : Equiv.Perm α)
    (hb : ∀ x : α, b (z (b x)) = z x) :
    z⁻¹ * b * z = b⁻¹ := by
  rw [inv_conj_iff]
  intro x
  have h1 := congrArg (fun t => b⁻¹ t) (hb x)
  simp only [perm_inv_apply] at h1
  exact h1

private lemma solve_commuting {α : Type*} [Nonempty α] (a b : Equiv.Perm α)
    (hcomm : a⁻¹ * b⁻¹ * a * b = 1)
    (htrans : ∀ x y : α, ∃ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)), g x = y) :
    ∃ z : Equiv.Perm α, z⁻¹ * a * z = a⁻¹ ∧ z⁻¹ * b * z = b⁻¹ := by
  have hab : a * b = b * a := by
    calc a * b = b * a * (a⁻¹ * b⁻¹ * a * b) := by group
      _ = b * a * 1 := by rw [hcomm]
      _ = b * a := mul_one _
  let G := Subgroup.closure ({a, b} : Set (Equiv.Perm α))
  have hG_comm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g := fun g hg h hh =>
    congrArg Subtype.val ((Subgroup.isMulCommutative_closure (by
      rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact hab | exact hab.symm)).is_comm.comm
        (⟨g, hg⟩ : G) ⟨h, hh⟩)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hmem_a : a ∈ G := Subgroup.subset_closure (by simp)
  have hmem_b : b ∈ G := Subgroup.subset_closure (by simp)
  choose rep hrep_mem hrep_eq using fun x : α => htrans x₀ x
  let f : α → α := fun x => (rep x)⁻¹ x₀
  have hf_eq : ∀ (g : Equiv.Perm α), g ∈ G → f (g x₀) = g⁻¹ x₀ := by
    intro g hg
    dsimp only [f]
    have h1 : rep (g x₀) x₀ = g x₀ := hrep_eq (g x₀)
    have h2 : (g⁻¹ * rep (g x₀)) x₀ = x₀ := by
      change g⁻¹ (rep (g x₀) x₀) = x₀
      rw [h1, perm_inv_apply]
    have hcomm1 := hG_comm (rep (g x₀))⁻¹ (G.inv_mem (hrep_mem (g x₀))) g⁻¹ (G.inv_mem hg)
    calc (rep (g x₀))⁻¹ x₀
        = (rep (g x₀))⁻¹ ((g⁻¹ * rep (g x₀)) x₀) := by rw [h2]
      _ = ((rep (g x₀))⁻¹ * g⁻¹ * rep (g x₀)) x₀ := rfl
      _ = (g⁻¹ * (rep (g x₀))⁻¹ * rep (g x₀)) x₀ := by rw [hcomm1]
      _ = g⁻¹ x₀ := by simp
  have hfinv : Function.Involutive f := by
    intro x
    have hx : x = rep x x₀ := (hrep_eq x).symm
    have hfx : f x = (rep x)⁻¹ x₀ := rfl
    rw [hfx, hf_eq (rep x)⁻¹ (G.inv_mem (hrep_mem x)), inv_inv, hrep_eq x]
  refine ⟨hfinv.toPerm f, ?_, ?_⟩
  · rw [inv_conj_iff]
    intro x
    have hx : a x = (a * rep x) x₀ := by change a x = a (rep x x₀); rw [hrep_eq x]
    change f (a x) = a⁻¹ (f x)
    rw [hx, hf_eq (a * rep x) (G.mul_mem hmem_a (hrep_mem x))]
    have hc := hG_comm (rep x)⁻¹ (G.inv_mem (hrep_mem x)) a⁻¹ (G.inv_mem hmem_a)
    calc (a * rep x)⁻¹ x₀ = ((rep x)⁻¹ * a⁻¹) x₀ := by rw [mul_inv_rev]
      _ = (a⁻¹ * (rep x)⁻¹) x₀ := by rw [hc]
      _ = a⁻¹ (f x) := rfl
  · rw [inv_conj_iff]
    intro x
    have hx : b x = (b * rep x) x₀ := by change b x = b (rep x x₀); rw [hrep_eq x]
    change f (b x) = b⁻¹ (f x)
    rw [hx, hf_eq (b * rep x) (G.mul_mem hmem_b (hrep_mem x))]
    have hc := hG_comm (rep x)⁻¹ (G.inv_mem (hrep_mem x)) b⁻¹ (G.inv_mem hmem_b)
    calc (b * rep x)⁻¹ x₀ = ((rep x)⁻¹ * b⁻¹) x₀ := by rw [mul_inv_rev]
      _ = (b⁻¹ * (rep x)⁻¹) x₀ := by rw [hc]
      _ = b⁻¹ (f x) := rfl

/-! ### Section 2: Horizontal cylinder collapse and lifting -/

section CylinderCollapse

variable {α : Type*} [Fintype α] [DecidableEq α]

private def inTop (a b : Equiv.Perm α) (x : α) : Prop :=
  ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle x s

private lemma inTop_a_iff (a b : Equiv.Perm α) (x : α) :
    inTop a b (a x) ↔ inTop a b x := by
  constructor
  · rintro ⟨s, hs, hsc⟩
    exact ⟨s, hs, (Equiv.Perm.SameCycle.trans ⟨1, by simp⟩ hsc)⟩
  · rintro ⟨s, hs, hsc⟩
    exact ⟨s, hs, (Equiv.Perm.SameCycle.trans ⟨-1, by simp⟩ hsc)⟩

private lemma inTop_a_pow_iff (a b : Equiv.Perm α) (k : ℤ) (x : α) :
    inTop a b ((a ^ k) x) ↔ inTop a b x := by
  constructor
  · rintro ⟨s, hs, hsc⟩
    exact ⟨s, hs, Equiv.Perm.SameCycle.trans ⟨k, rfl⟩ hsc⟩
  · rintro ⟨s, hs, hsc⟩
    exact ⟨s, hs, Equiv.Perm.SameCycle.trans ⟨-k, by simp⟩ hsc⟩

private lemma b_a_of_not_inTop (a b : Equiv.Perm α) {x : α} (hx : ¬ inTop a b x) :
    b (a x) = a (b x) := by
  have hns : x ∉ (a⁻¹ * b⁻¹ * a * b).support := fun hs => hx ⟨x, hs, Equiv.Perm.SameCycle.rfl⟩
  rw [Equiv.Perm.mem_support, not_not] at hns
  have hc := comm_apply a b x
  rw [hns] at hc
  exact hc

private lemma b_inv_a_of_not_inTop (a b : Equiv.Perm α) {y : α} (hy : ¬ inTop a b (b⁻¹ y)) :
    b⁻¹ (a y) = a (b⁻¹ y) := by
  have h := b_a_of_not_inTop a b hy
  simp only [perm_apply_inv] at h
  have h2 := congrArg (fun t => b⁻¹ t) h
  simp only [perm_inv_apply] at h2
  exact h2.symm

private lemma b_pow_a_comm (a b : Equiv.Perm α) (x : α) :
    ∀ k : ℕ, (∀ j < k, ¬ inTop a b ((b ^ j) x)) →
      (b ^ k) (a x) = a ((b ^ k) x) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (fun j hj => hk j (Nat.lt_succ_of_lt hj))
    have hstep : b (a ((b ^ k) x)) = a (b ((b ^ k) x)) :=
      b_a_of_not_inTop a b (hk k (Nat.lt_succ_self k))
    rw [pow_succ']
    change b ((b ^ k) (a x)) = a (b ((b ^ k) x))
    rw [hprev, hstep]

private lemma b_inv_pow_a_comm (a b : Equiv.Perm α) (x : α) :
    ∀ k : ℕ, (∀ j, 1 ≤ j → j ≤ k → ¬ inTop a b ((b⁻¹ ^ j) x)) →
      (b⁻¹ ^ k) (a x) = a ((b⁻¹ ^ k) x) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hprev := ih (fun j hj1 hj2 => hk j hj1 (Nat.le_succ_of_le hj2))
    have hstep : b⁻¹ (a ((b⁻¹ ^ k) x)) = a (b⁻¹ ((b⁻¹ ^ k) x)) := by
      apply b_inv_a_of_not_inTop a b
      have h1 := hk (k + 1) (Nat.succ_pos k) le_rfl
      rw [pow_succ'] at h1
      exact h1
    rw [pow_succ']
    change b⁻¹ ((b⁻¹ ^ k) (a x)) = a (b⁻¹ ((b⁻¹ ^ k) x))
    rw [hprev, hstep]

private lemma exists_b_pow_inTop (a b : Equiv.Perm α)
    (hS : (a⁻¹ * b⁻¹ * a * b).support.Nonempty)
    (htrans : ∀ x y : α, ∃ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)), g x = y)
    (x : α) : ∃ k : ℕ, inTop a b ((b ^ k) x) := by
  let R : Set α := {y | ∃ k : ℕ, inTop a b ((b ^ k) y)}
  have hR_b : ∀ y : α, y ∈ R ↔ b y ∈ R := by
    intro y
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        refine ⟨orderOf b - 1, ?_⟩
        have hord : 0 < orderOf b := orderOf_pos b
        have hpow : (b ^ (orderOf b - 1)) (b y) = y := by
          change ((b ^ (orderOf b - 1)) * b) y = y
          rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          rfl
        simpa [hpow] using hk
      | succ k =>
        exact ⟨k, by simpa [pow_succ] using hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by simpa [pow_succ] using hk⟩
  have hR_a : ∀ y : α, y ∈ R → a y ∈ R := by
    intro y hy
    let k := Nat.find hy
    have hk : inTop a b ((b ^ k) y) := Nat.find_spec hy
    have hmin : ∀ j < k, ¬ inTop a b ((b ^ j) y) := fun j hj => Nat.find_min hy hj
    refine ⟨k, ?_⟩
    rw [b_pow_a_comm a b y k hmin, inTop_a_iff]
    exact hk
  have hR_ainv : ∀ y : α, y ∈ R → a⁻¹ y ∈ R := by
    intro y hy
    have hord : 0 < orderOf a := orderOf_pos a
    have hainv : a⁻¹ y = (a ^ (orderOf a - 1)) y := by
      have : a⁻¹ = a ^ (orderOf a - 1) := by
        apply mul_left_cancel (a := a)
        rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
      rw [this]
    rw [hainv]
    have hpow : ∀ m : ℕ, (a ^ m) y ∈ R := by
      intro m
      induction m with
      | zero => simpa using hy
      | succ m ih => simpa [pow_succ'] using hR_a _ ih
    exact hpow _
  have hR_binv : ∀ y : α, y ∈ R → b⁻¹ y ∈ R := by
    intro y hy
    exact (hR_b (b⁻¹ y)).mpr (by simpa using hy)
  rcases hS with ⟨s₀, hs₀⟩
  have hs₀_R : s₀ ∈ R := ⟨0, ⟨s₀, hs₀, Equiv.Perm.SameCycle.rfl⟩⟩
  rcases htrans s₀ x with ⟨g, hg, rfl⟩
  have hG : ∀ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)), ∀ y ∈ R, g y ∈ R := by
    intro g hg
    refine Subgroup.closure_induction'' (p := fun g _ => ∀ y ∈ R, g y ∈ R) ?_ ?_ (fun y hy => hy)
      (fun u v _ _ hu hv y hy => hu _ (hv _ hy)) hg
    · rintro _ (rfl | rfl) y hy
      exacts [hR_a y hy, (hR_b y).mp hy]
    · rintro _ (rfl | rfl) y hy
      exacts [hR_ainv y hy, hR_binv y hy]
  exact hG g hg s₀ hs₀_R

private lemma exists_b_inv_pos_inTop (a b : Equiv.Perm α)
    (hS : (a⁻¹ * b⁻¹ * a * b).support.Nonempty)
    (htrans : ∀ x y : α, ∃ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)), g x = y)
    (x : α) : ∃ m : ℕ, 1 ≤ m ∧ inTop a b ((b⁻¹ ^ m) x) := by
  rcases exists_b_pow_inTop a b hS htrans (b⁻¹ x) with ⟨k, hk⟩
  have hord : 0 < orderOf b := orderOf_pos b
  -- Write `b^k * b⁻¹ = b⁻¹ ^ m` with `m ≥ 1`
  let r := k % orderOf b
  let m := orderOf b - r + 1
  have hr_lt : r < orderOf b := Nat.mod_lt k hord
  refine ⟨m, by omega, ?_⟩
  have hpow : (b⁻¹ ^ m) x = (b ^ k) (b⁻¹ x) := by
    have h1 : b ^ k = b ^ r := by
      have hdiv := Nat.div_add_mod k (orderOf b)
      calc b ^ k = b ^ (orderOf b * (k / orderOf b) + r) := by rw [hdiv]
        _ = (b ^ orderOf b) ^ (k / orderOf b) * b ^ r := by rw [pow_add, pow_mul]
        _ = b ^ r := by rw [pow_orderOf_eq_one, one_pow, one_mul]
    have h2 : b⁻¹ ^ m = b ^ r * b⁻¹ := by
      have hbm : b⁻¹ ^ m = (b ^ (orderOf b - r))⁻¹ * b⁻¹ := by
        simp only [m, pow_succ, inv_pow]
      rw [hbm]
      congr 1
      apply mul_left_cancel (a := b ^ (orderOf b - r))
      rw [mul_inv_cancel, ← pow_add, Nat.sub_add_cancel hr_lt.le, pow_orderOf_eq_one]
    rw [h1]
    exact congrArg (fun p : Equiv.Perm α => p x) h2
  rwa [hpow]

private lemma cylinder_collapse_lift (a b : Equiv.Perm α)
    (hS : (a⁻¹ * b⁻¹ * a * b).support.Nonempty)
    (htrans : ∀ x y : α, ∃ g ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm α)), g x = y)
    (hcollapsed :
      ∀ (a₀ b₀ : Equiv.Perm {x : α // inTop a b x}),
        (∀ t : {x : α // inTop a b x}, (a₀ t : α) = a t.1) →
        (∀ t : {x : α // inTop a b x}, ((a₀⁻¹ * b₀⁻¹ * a₀ * b₀) t : α) = (a⁻¹ * b⁻¹ * a * b) t.1) →
        (∀ t : {x : α // inTop a b x}, ∃ s ∈ (a₀⁻¹ * b₀⁻¹ * a₀ * b₀).support, a₀.SameCycle t s) →
        (a₀⁻¹ * b₀⁻¹ * a₀ * b₀).support.card = (a⁻¹ * b⁻¹ * a * b).support.card →
        ∃ z₀ : Equiv.Perm {x : α // inTop a b x},
          (∀ t, z₀ (z₀ t) = t) ∧
          (∀ t, z₀ (a₀ t) = a₀⁻¹ (z₀ t)) ∧
          (∀ t, z₀ (b₀ t) = b₀⁻¹ (z₀ t)) ∧
          (∀ t, a₀.SameCycle t (z₀ t))) :
    ∃ z : Equiv.Perm α, z⁻¹ * a * z = a⁻¹ ∧ z⁻¹ * b * z = b⁻¹ := by
  let α₀ := {x : α // inTop a b x}
  let up : α → ℕ := fun x => Nat.find (exists_b_pow_inTop a b hS htrans x)
  have hup_spec : ∀ x : α, inTop a b ((b ^ up x) x) := fun x =>
    Nat.find_spec (exists_b_pow_inTop a b hS htrans x)
  have hup_min : ∀ x : α, ∀ j < up x, ¬ inTop a b ((b ^ j) x) := fun x j hj =>
    Nat.find_min (exists_b_pow_inTop a b hS htrans x) hj
  have hup_eq : ∀ x : α, ∀ k : ℕ, inTop a b ((b ^ k) x) → (∀ j < k, ¬ inTop a b ((b ^ j) x)) → up x = k := by
    intro x k hk hmin
    have hle : up x ≤ k := Nat.find_min' _ hk
    have hge : k ≤ up x := by
      by_contra hlt
      exact hmin (up x) (Nat.lt_of_not_ge hlt) (hup_spec x)
    omega
  have hup_zero_iff : ∀ x : α, up x = 0 ↔ inTop a b x := by
    intro x
    constructor
    · intro h; simpa [h] using hup_spec x
    · intro hx; exact hup_eq x 0 (by simpa using hx) (fun j hj => by omega)
  have hup_a : ∀ x : α, up (a x) = up x := by
    intro x
    refine hup_eq (a x) (up x) ?_ ?_
    · rw [b_pow_a_comm a b x (up x) (hup_min x), inTop_a_iff]
      exact hup_spec x
    · intro j hj
      rw [b_pow_a_comm a b x j (fun i hi => hup_min x i (lt_trans hi hj)), inTop_a_iff]
      exact hup_min x j hj
  let h : α₀ → ℕ := fun t => Nat.find (exists_b_inv_pos_inTop a b hS htrans t.1)
  have hh_spec : ∀ t : α₀, 1 ≤ h t ∧ inTop a b ((b⁻¹ ^ h t) t.1) := fun t =>
    Nat.find_spec (exists_b_inv_pos_inTop a b hS htrans t.1)
  have hh_min : ∀ t : α₀, ∀ j, 1 ≤ j → j < h t → ¬ inTop a b ((b⁻¹ ^ j) t.1) := by
    intro t j hj1 hj2 htop
    exact Nat.find_min (exists_b_inv_pos_inTop a b hS htrans t.1) hj2 ⟨hj1, htop⟩
  have hh_eq : ∀ t : α₀, ∀ m : ℕ, 1 ≤ m → inTop a b ((b⁻¹ ^ m) t.1) →
      (∀ j, 1 ≤ j → j < m → ¬ inTop a b ((b⁻¹ ^ j) t.1)) → h t = m := by
    intro t m hm1 hm2 hmin
    have hle : h t ≤ m := Nat.find_min' _ ⟨hm1, hm2⟩
    have hge : m ≤ h t := by
      by_contra hlt
      exact hmin (h t) (hh_spec t).1 (Nat.lt_of_not_ge hlt) (hh_spec t).2
    omega
  let a₀ : Equiv.Perm α₀ :=
    { toFun := fun t => ⟨a t.1, (inTop_a_iff a b t.1).mpr t.2⟩
      invFun := fun t => ⟨a⁻¹ t.1, by
        have := (inTop_a_iff a b (a⁻¹ t.1)).mp (by simpa using t.2)
        exact this⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun t => Subtype.ext (by simp) }
  have ha₀_val : ∀ t : α₀, (a₀ t : α) = a t.1 := fun _ => rfl
  have ha₀_inv_val : ∀ t : α₀, (a₀⁻¹ t : α) = a⁻¹ t.1 := fun _ => rfl
  have hinTop_c : ∀ x : α, inTop a b x → inTop a b ((a⁻¹ * b⁻¹ * a * b) x) := by
    intro x hx
    by_cases hxs : x ∈ (a⁻¹ * b⁻¹ * a * b).support
    · refine ⟨(a⁻¹ * b⁻¹ * a * b) x, ?_, Equiv.Perm.SameCycle.rfl⟩
      rw [Equiv.Perm.mem_support] at hxs ⊢
      intro hfix
      exact hxs ((a⁻¹ * b⁻¹ * a * b).injective hfix)
    · rw [Equiv.Perm.mem_support, not_not] at hxs
      rwa [hxs]
  have hh_a₀ : ∀ t : α₀, h (a₀ t) = h t := by
    intro t
    refine hh_eq (a₀ t) (h t) (hh_spec t).1 ?_ ?_
    · have hpos := (hh_spec t).1
      have hprev : (b⁻¹ ^ (h t - 1)) (a t.1) = a ((b⁻¹ ^ (h t - 1)) t.1) :=
        b_inv_pow_a_comm a b t.1 (h t - 1) (fun j hj1 hj2 => hh_min t j hj1 (by omega))
      have hsplit : (b⁻¹ ^ h t) (a t.1) = b⁻¹ ((b⁻¹ ^ (h t - 1)) (a t.1)) := by
        have h1 : h t = (h t - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
        rfl
      rw [ha₀_val, hsplit, hprev]
      set u : α := (b⁻¹ ^ h t) t.1
      have hbu : b u = (b⁻¹ ^ (h t - 1)) t.1 := by
        have h1 : h t = (h t - 1) + 1 := by omega
        change b ((b⁻¹ ^ h t) t.1) = _
        conv_lhs => rw [h1, pow_succ']
        change b (b⁻¹ ((b⁻¹ ^ (h t - 1)) t.1)) = _
        simp
      have heq : b⁻¹ (a ((b⁻¹ ^ (h t - 1)) t.1)) = a ((a⁻¹ * b⁻¹ * a * b) u) := by
        rw [← hbu, ← comm_apply a b u, perm_inv_apply]
      rw [heq, inTop_a_iff]
      exact hinTop_c u (hh_spec t).2
    · intro j hj1 hj2
      rw [ha₀_val, b_inv_pow_a_comm a b t.1 j (fun i hi1 hi2 => hh_min t i hi1 (lt_of_le_of_lt hi2 hj2)),
        inTop_a_iff]
      exact hh_min t j hj1 hj2
  have hh_sameCycle : ∀ t₁ t₂ : α₀, a₀.SameCycle t₁ t₂ → h t₁ = h t₂ := by
    intro t₁ t₂ hsc
    rw [sameCycle_iff_exists_pow] at hsc
    rcases hsc with ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      exact ih.trans (hh_a₀ _).symm
  have hup_b_inv_pow : ∀ (t : α₀) (k : ℕ), k < h t → up ((b⁻¹ ^ k) t.1) = k := by
    intro t k hk
    refine hup_eq ((b⁻¹ ^ k) t.1) k ?_ ?_
    · have hcancel : (b ^ k) ((b⁻¹ ^ k) t.1) = t.1 := by
        change ((b ^ k) * (b⁻¹ ^ k)) t.1 = t.1
        rw [inv_pow, mul_inv_cancel]; rfl
      rw [hcancel]; exact t.2
    · intro j hj
      have hstep : (b ^ j) ((b⁻¹ ^ k) t.1) = (b⁻¹ ^ (k - j)) t.1 := by
        have hk' : k = j + (k - j) := by omega
        change ((b ^ j) * (b⁻¹ ^ k)) t.1 = _
        conv_lhs => rw [hk', pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      rw [hstep]
      exact hh_min t (k - j) (by omega) (by omega)
  let b₀_to : α₀ → α₀ := fun t => ⟨(b ^ up (b t.1)) (b t.1), hup_spec (b t.1)⟩
  let b₀_inv : α₀ → α₀ := fun t => ⟨(b⁻¹ ^ h t) t.1, (hh_spec t).2⟩
  have hb₀_left : Function.LeftInverse b₀_inv b₀_to := by
    intro t
    apply Subtype.ext
    dsimp only [b₀_inv, b₀_to]
    have hh_to : h ⟨(b ^ up (b t.1)) (b t.1), hup_spec (b t.1)⟩ = up (b t.1) + 1 := by
      refine hh_eq _ (up (b t.1) + 1) (by omega) ?_ ?_
      · have hcancel : (b⁻¹ ^ (up (b t.1) + 1)) ((b ^ up (b t.1)) (b t.1)) = t.1 := by
          change (b⁻¹ ^ (up (b t.1) + 1) * (b ^ up (b t.1) * b)) t.1 = t.1
          rw [← pow_succ, inv_pow, inv_mul_cancel]; rfl
        rw [hcancel]; exact t.2
      · intro j hj1 hj2
        have hstep : (b⁻¹ ^ j) ((b ^ up (b t.1)) (b t.1)) = (b ^ (up (b t.1) - j)) (b t.1) := by
          have hk' : up (b t.1) = j + (up (b t.1) - j) := by omega
          change (b⁻¹ ^ j * b ^ up (b t.1)) (b t.1) = _
          conv_lhs => rw [hk', pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
        rw [hstep]
        exact hup_min (b t.1) (up (b t.1) - j) (by omega)
    rw [hh_to]
    change (b⁻¹ ^ (up (b t.1) + 1) * (b ^ up (b t.1) * b)) t.1 = t.1
    rw [← pow_succ, inv_pow, inv_mul_cancel]; rfl
  have hb₀_right : Function.RightInverse b₀_inv b₀_to := by
    intro t
    apply Subtype.ext
    dsimp only [b₀_inv, b₀_to]
    have hpos := (hh_spec t).1
    have hbu : b ((b⁻¹ ^ h t) t.1) = (b⁻¹ ^ (h t - 1)) t.1 := by
      have h1 : h t = (h t - 1) + 1 := by omega
      change (b * b⁻¹ ^ h t) t.1 = _
      conv_lhs => rw [h1, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hbu, hup_b_inv_pow t (h t - 1) (by omega)]
    change (b ^ (h t - 1) * b⁻¹ ^ (h t - 1)) t.1 = t.1
    rw [inv_pow, mul_inv_cancel]; rfl
  let b₀ : Equiv.Perm α₀ := ⟨b₀_to, b₀_inv, hb₀_left, hb₀_right⟩
  have hc₀_val : ∀ t : α₀, ((a₀⁻¹ * b₀⁻¹ * a₀ * b₀) t : α) = (a⁻¹ * b⁻¹ * a * b) t.1 := by
    intro t
    let ct : α₀ := ⟨(a⁻¹ * b⁻¹ * a * b) t.1, hinTop_c t.1 t.2⟩
    suffices h : b₀ (a₀ ct) = a₀ (b₀ t) by
      have h1 : (a₀⁻¹ * b₀⁻¹ * a₀ * b₀) t = ct := by
        apply a₀.injective; apply b₀.injective
        rw [h]
        change (b₀ * a₀ * (a₀⁻¹ * b₀⁻¹ * a₀ * b₀)) t = (a₀ * b₀) t
        have : b₀ * a₀ * (a₀⁻¹ * b₀⁻¹ * a₀ * b₀) = a₀ * b₀ := by group
        rw [this]
      rw [h1]
    apply Subtype.ext
    change (b ^ up (b (a ((a⁻¹ * b⁻¹ * a * b) t.1)))) (b (a ((a⁻¹ * b⁻¹ * a * b) t.1))) =
      a ((b ^ up (b t.1)) (b t.1))
    rw [comm_apply a b t.1, hup_a (b t.1), b_pow_a_comm a b (b t.1) (up (b t.1)) (hup_min (b t.1))]
  have ha₀_sameCycle : ∀ t₁ t₂ : α₀, a₀.SameCycle t₁ t₂ ↔ a.SameCycle t₁.1 t₂.1 := by
    intro t₁ t₂
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    have hpow : ∀ k : ℕ, ((a₀ ^ k) t₁ : α) = (a ^ k) t₁.1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ']
        change (a₀ ((a₀ ^ k) t₁) : α) = a ((a ^ k) t₁.1)
        rw [ha₀_val, ih]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hpow k, hk]⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, Subtype.ext (by rw [hpow k, hk])⟩
  have hsupp_eq : ∀ t : α₀, t ∈ (a₀⁻¹ * b₀⁻¹ * a₀ * b₀).support ↔
      t.1 ∈ (a⁻¹ * b⁻¹ * a * b).support := by
    intro t
    rw [Equiv.Perm.mem_support, Equiv.Perm.mem_support, ne_eq, ne_eq, Subtype.ext_iff, hc₀_val]
  have hcol_all : ∀ t : α₀, ∃ s ∈ (a₀⁻¹ * b₀⁻¹ * a₀ * b₀).support, a₀.SameCycle t s := by
    intro t
    rcases t.2 with ⟨s, hs, hsc⟩
    have hs_top : inTop a b s := ⟨s, hs, Equiv.Perm.SameCycle.rfl⟩
    refine ⟨⟨s, hs_top⟩, (hsupp_eq ⟨s, hs_top⟩).mpr hs, (ha₀_sameCycle t ⟨s, hs_top⟩).mpr hsc⟩
  have hcard_eq : (a₀⁻¹ * b₀⁻¹ * a₀ * b₀).support.card = (a⁻¹ * b⁻¹ * a * b).support.card := by
    refine Finset.card_bij (fun (t : α₀) _ => t.1) ?_ ?_ ?_
    · intro t ht; exact (hsupp_eq t).mp ht
    · intro t₁ _ t₂ _ h; exact Subtype.ext h
    · intro s hs
      have hs_top : inTop a b s := ⟨s, hs, Equiv.Perm.SameCycle.rfl⟩
      exact ⟨⟨s, hs_top⟩, (hsupp_eq ⟨s, hs_top⟩).mpr hs, rfl⟩
  rcases hcollapsed a₀ b₀ ha₀_val hc₀_val hcol_all hcard_eq with ⟨z₀, hz₀_inv, hz₀_a, hz₀_b, hz₀_cyc⟩
  -- Lift `z₀` to `α`
  let top : α → α₀ := fun x => ⟨(b ^ up x) x, hup_spec x⟩
  have hup_lt_h : ∀ x : α, up x < h (top x) := by
    intro x
    by_contra hge
    have hle : h (top x) ≤ up x := Nat.le_of_not_lt hge
    have hpos := (hh_spec (top x)).1
    have hback : (b⁻¹ ^ h (top x)) (top x).1 = (b ^ (up x - h (top x))) x := by
      have hk : up x = h (top x) + (up x - h (top x)) := by omega
      change (b⁻¹ ^ h (top x) * b ^ up x) x = _
      conv_lhs => rw [hk, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
    have hmem : inTop a b ((b ^ (up x - h (top x))) x) := by
      rw [← hback]; exact (hh_spec (top x)).2
    exact hup_min x (up x - h (top x)) (by omega) hmem
  have htop_b_inv : ∀ (t : α₀) (k : ℕ), k < h t → top ((b⁻¹ ^ k) t.1) = t := by
    intro t k hk
    apply Subtype.ext
    dsimp only [top]
    rw [hup_b_inv_pow t k hk]
    change (b ^ k * b⁻¹ ^ k) t.1 = t.1
    rw [inv_pow, mul_inv_cancel]; rfl
  have htop_a : ∀ x : α, top (a x) = a₀ (top x) := by
    intro x
    apply Subtype.ext
    dsimp only [top]
    rw [hup_a x, ha₀_val, b_pow_a_comm a b x (up x) (hup_min x)]
  have hx_eq : ∀ x : α, (b⁻¹ ^ up x) (top x).1 = x := by
    intro x
    change (b⁻¹ ^ up x * b ^ up x) x = x
    rw [inv_pow, inv_mul_cancel]; rfl
  let f : α → α := fun x => (b⁻¹ ^ (h (top x) - 1 - up x)) (z₀ (top x)).1
  have hf_inv : Function.Involutive f := by
    intro x
    have hhz : h (z₀ (top x)) = h (top x) := (hh_sameCycle (top x) (z₀ (top x)) (hz₀_cyc (top x))).symm
    have hlt : h (top x) - 1 - up x < h (z₀ (top x)) := by
      have := hup_lt_h x; omega
    have htop_f : top (f x) = z₀ (top x) := htop_b_inv (z₀ (top x)) _ hlt
    have hup_f : up (f x) = h (top x) - 1 - up x := hup_b_inv_pow (z₀ (top x)) _ hlt
    dsimp only [f]
    rw [htop_f, hup_f, hhz, hz₀_inv]
    have hsub : h (top x) - 1 - (h (top x) - 1 - up x) = up x := by
      have := hup_lt_h x; omega
    rw [hsub, hx_eq x]
  refine ⟨hf_inv.toPerm f, ?_, ?_⟩
  · rw [inv_conj_iff]
    intro x
    change f (a x) = a⁻¹ (f x)
    dsimp only [f]
    rw [htop_a x, hup_a x, hh_a₀ (top x), hz₀_a (top x), ha₀_inv_val]
    have hhz : h (z₀ (top x)) = h (top x) := (hh_sameCycle (top x) (z₀ (top x)) (hz₀_cyc (top x))).symm
    have hlt : h (top x) - 1 - up x < h (z₀ (top x)) := by
      have := hup_lt_h x; omega
    have hcomm_a : (b⁻¹ ^ (h (top x) - 1 - up x)) (a (a⁻¹ (z₀ (top x)).1)) =
        a ((b⁻¹ ^ (h (top x) - 1 - up x)) (a⁻¹ (z₀ (top x)).1)) := by
      refine b_inv_pow_a_comm a b (a⁻¹ (z₀ (top x)).1) _ fun j hj1 hj2 => ?_
      have ha_inv_eq : (a⁻¹ (z₀ (top x)).1) = (a₀⁻¹ (z₀ (top x))).1 := rfl
      have hhz' : h (a₀⁻¹ (z₀ (top x))) = h (z₀ (top x)) :=
        hh_sameCycle _ _ (⟨1, by simp⟩)
      rw [ha_inv_eq]
      exact hh_min (a₀⁻¹ (z₀ (top x))) j hj1 (by omega)
    simp only [perm_apply_inv] at hcomm_a
    have h2 := congrArg (fun t => a⁻¹ t) hcomm_a
    simp only [perm_inv_apply] at h2
    exact h2.symm
  · rw [inv_conj_iff]
    intro x
    change f (b x) = b⁻¹ (f x)
    by_cases hup0 : up x = 0
    · have hx_in : inTop a b x := (hup_zero_iff x).mp hup0
      have htop_x : top x = ⟨x, hx_in⟩ := Subtype.ext (by simp [top, hup0])
      have htop_bx : top (b x) = b₀ (top x) := by
        apply Subtype.ext; simp [top, b₀, b₀_to, htop_x]
      have hup_bx : up (b x) = h (b₀ (top x)) - 1 := by
        have hh_to : h (b₀ (top x)) = up (b (top x).1) + 1 := by
          have := hb₀_left (top x)
          -- directly use `hh_eq`
          refine hh_eq (b₀ (top x)) (up (b (top x).1) + 1) (by omega) ?_ ?_
          · have hc : (b⁻¹ ^ (up (b (top x).1) + 1)) (b₀ (top x)).1 = (top x).1 := by
              change (b⁻¹ ^ (up (b (top x).1) + 1) * (b ^ up (b (top x).1) * b)) (top x).1 = (top x).1
              rw [← pow_succ, inv_pow, inv_mul_cancel]; rfl
            rw [hc]; exact (top x).2
          · intro j hj1 hj2
            have hs : (b⁻¹ ^ j) (b₀ (top x)).1 = (b ^ (up (b (top x).1) - j)) (b (top x).1) := by
              have hk : up (b (top x).1) = j + (up (b (top x).1) - j) := by omega
              change (b⁻¹ ^ j * b ^ up (b (top x).1)) (b (top x).1) = _
              conv_lhs => rw [hk, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
            rw [hs]
            exact hup_min (b (top x).1) (up (b (top x).1) - j) (by omega)
        simp only [htop_x] at hh_to ⊢
        omega
      dsimp only [f]
      rw [htop_bx, hup_bx, hup0, Nat.sub_zero, Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq,
        hz₀_b (top x)]
      have hhz : h (z₀ (top x)) = h (top x) := (hh_sameCycle (top x) (z₀ (top x)) (hz₀_cyc (top x))).symm
      change (b⁻¹ ^ h (z₀ (top x))) (z₀ (top x)).1 = b⁻¹ ((b⁻¹ ^ (h (top x) - 1)) (z₀ (top x)).1)
      have hpos := (hh_spec (top x)).1
      have h1 : h (z₀ (top x)) = (h (top x) - 1) + 1 := by omega
      rw [h1, pow_succ']; rfl
    · have hup_pos : 0 < up x := Nat.pos_of_ne_zero hup0
      have hup_bx : up (b x) = up x - 1 := by
        refine hup_eq (b x) (up x - 1) ?_ ?_
        · have h1 : (b ^ (up x - 1)) (b x) = (b ^ up x) x := by
            have hk : up x = (up x - 1) + 1 := by omega
            change (b ^ (up x - 1) * b) x = (b ^ up x) x
            rw [← pow_succ, ← hk]
          rw [h1]; exact hup_spec x
        · intro j hj
          have h1 : (b ^ j) (b x) = (b ^ (j + 1)) x := by
            change (b ^ j * b) x = _; rw [← pow_succ]
          rw [h1]
          exact hup_min x (j + 1) (by omega)
      have htop_bx : top (b x) = top x := by
        apply Subtype.ext
        dsimp only [top]
        rw [hup_bx]
        have hk : up x = (up x - 1) + 1 := by omega
        change (b ^ (up x - 1) * b) x = (b ^ up x) x
        rw [← pow_succ, ← hk]
      dsimp only [f]
      rw [htop_bx, hup_bx]
      have hlt := hup_lt_h x
      have hsub : h (top x) - 1 - (up x - 1) = (h (top x) - 1 - up x) + 1 := by omega
      rw [hsub, pow_succ']; rfl

end CylinderCollapse

/-! ### Section 3: Unified Collapsed Lemma and Arc-Splitting Calculus -/

section Collapsed

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma exists_a_inv_pow_mem (a : Equiv.Perm α) (S : Finset α)
    (hcol : ∀ x : α, ∃ s ∈ S, a.SameCycle x s) (u : α) :
    ∃ k : ℕ, (a⁻¹ ^ k) u ∈ S := by
  rcases hcol u with ⟨s, hs, hsc⟩
  have hsc' := hsc.symm
  rw [sameCycle_iff_exists_pow] at hsc'
  rcases hsc' with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 : (a⁻¹ ^ k) u = s := by
    rw [← hk]
    change ((a⁻¹ ^ k) * (a ^ k)) s = s
    rw [inv_pow, inv_mul_cancel]; rfl
  rwa [h1]

omit [DecidableEq α] in
private lemma exists_a_pos_pow_mem (a : Equiv.Perm α) (S : Finset α) {x : α} (hx : x ∈ S) :
    ∃ L : ℕ, 0 < L ∧ (a ^ L) x ∈ S := by
  refine ⟨orderOf a, orderOf_pos a, ?_⟩
  rw [pow_orderOf_eq_one]; simpa using hx

private noncomputable def arcLen (a : Equiv.Perm α) (S : Finset α) (x : α) : ℕ :=
  if hx : x ∈ S then Nat.find (exists_a_pos_pow_mem a S hx) else 0

private lemma arcLen_spec {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S) :
    0 < arcLen a S x ∧ (a ^ arcLen a S x) x ∈ S := by
  simp only [arcLen, hx, ↓reduceDIte]
  exact Nat.find_spec (exists_a_pos_pow_mem a S hx)

private lemma arcLen_min {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S)
    {j : ℕ} (hj0 : 0 < j) (hjL : j < arcLen a S x) : (a ^ j) x ∉ S := by
  simp only [arcLen, hx, ↓reduceDIte] at hjL
  intro hmem
  exact Nat.find_min (exists_a_pos_pow_mem a S hx) hjL ⟨hj0, hmem⟩

private lemma arcLen_eq {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S) {L : ℕ}
    (hL0 : 0 < L) (hLS : (a ^ L) x ∈ S) (hmin : ∀ j, 0 < j → j < L → (a ^ j) x ∉ S) :
    arcLen a S x = L := by
  have h1 := arcLen_spec (a := a) hx
  have hle : arcLen a S x ≤ L := by
    simp only [arcLen, hx, ↓reduceDIte]
    exact Nat.find_min' (exists_a_pos_pow_mem a S hx) ⟨hL0, hLS⟩
  have hge : L ≤ arcLen a S x := by
    by_contra hlt
    exact hmin (arcLen a S x) h1.1 (Nat.lt_of_not_ge hlt) h1.2
  omega

private noncomputable def nextS (a : Equiv.Perm α) (S : Finset α) (x : α) : α :=
  if x ∈ S then (a ^ arcLen a S x) x else x

private lemma nextS_mem {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S) :
    nextS a S x ∈ S := by
  simp only [nextS, hx, ↓reduceIte]
  exact (arcLen_spec (a := a) hx).2

private lemma nextS_sameCycle {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S) :
    a.SameCycle x (nextS a S x) := by
  simp only [nextS, hx, ↓reduceIte]
  exact ⟨(arcLen a S x : ℤ), by simp⟩

private lemma nextS_injOn (a : Equiv.Perm α) (S : Finset α) :
    Set.InjOn (nextS a S) (S : Set α) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe] at hx hy
  simp only [nextS, hx, hy, ↓reduceIte] at hxy
  have hLx := (arcLen_spec (a := a) hx).1
  have hLy := (arcLen_spec (a := a) hy).1
  rcases lt_trichotomy (arcLen a S x) (arcLen a S y) with hlt | heq | hgt
  · have hmem : (a ^ (arcLen a S y - arcLen a S x)) y ∈ S := by
      have h1 : (a ^ (arcLen a S y - arcLen a S x)) y = x := by
        apply (a ^ arcLen a S x).injective
        change ((a ^ arcLen a S x) * (a ^ (arcLen a S y - arcLen a S x))) y = (a ^ arcLen a S x) x
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, hxy]
      rwa [h1]
    exact absurd hmem (arcLen_min hy (by omega) (by omega))
  · rw [heq] at hxy
    exact (a ^ arcLen a S y).injective hxy
  · have hmem : (a ^ (arcLen a S x - arcLen a S y)) x ∈ S := by
      have h1 : (a ^ (arcLen a S x - arcLen a S y)) x = y := by
        apply (a ^ arcLen a S y).injective
        change ((a ^ arcLen a S y) * (a ^ (arcLen a S x - arcLen a S y))) x = (a ^ arcLen a S y) y
        rw [← pow_add, Nat.add_sub_cancel' hgt.le, hxy]
      rwa [h1]
    exact absurd hmem (arcLen_min hx (by omega) (by omega))

private lemma a_inv_pow_not_mem_of_nextS {a : Equiv.Perm α} {S : Finset α} {x : α} (hx : x ∈ S)
    {j : ℕ} (hj0 : 0 < j) (hjL : j < arcLen a S x) :
    (a⁻¹ ^ j) (nextS a S x) ∉ S := by
  simp only [nextS, hx, ↓reduceIte]
  have hstep : (a⁻¹ ^ j) ((a ^ arcLen a S x) x) = (a ^ (arcLen a S x - j)) x := by
    have hk : arcLen a S x = j + (arcLen a S x - j) := by omega
    change (a⁻¹ ^ j * a ^ arcLen a S x) x = _
    conv_lhs => rw [hk, pow_add, ← mul_assoc, inv_pow, inv_mul_cancel, one_mul]
  rw [hstep]
  exact arcLen_min hx (by omega) (by omega)

/-- The Arc-Splitting Lemma: on any arc from `c x` to `nextS a S (c x)`, `a * c` steps identically to `a`. -/
private lemma ac_pow_eq_a_pow_c (a b : Equiv.Perm α) {x : α}
    (hx : x ∈ (a⁻¹ * b⁻¹ * a * b).support) :
    let c := a⁻¹ * b⁻¹ * a * b
    let S := c.support
    (∀ j : ℕ, 1 ≤ j → j ≤ arcLen a S (c x) → ((a * c) ^ j) x = (a ^ j) (c x)) ∧
    ((a * c) ^ arcLen a S (c x)) x = nextS a S (c x) ∧
    (a ^ arcLen a S (c x)) (b x) = b (nextS a S (c x)) ∧
    (∀ j : ℕ, 1 ≤ j → j < arcLen a S (c x) → ((a * c) ^ j) x ∉ S) := by
  intro c S
  have hcx : c x ∈ S := by
    simp only [S, Equiv.Perm.mem_support] at hx ⊢
    intro h; exact hx (c.injective h)
  have hpow : ∀ j : ℕ, 1 ≤ j → j ≤ arcLen a S (c x) → ((a * c) ^ j) x = (a ^ j) (c x) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjle
      cases j with
      | zero => simp [pow_one]
      | succ j' =>
        have hprev := ih (by omega) (by omega)
        have hns : (a ^ (j' + 1)) (c x) ∉ S := arcLen_min hcx (by omega) (by omega)
        have hcfix : c ((a ^ (j' + 1)) (c x)) = (a ^ (j' + 1)) (c x) := by
          simpa [S, Equiv.Perm.mem_support] using hns
        calc ((a * c) ^ (j' + 1 + 1)) x
            = (a * c) (((a * c) ^ (j' + 1)) x) := by rw [pow_succ' (a * c) (j' + 1)]; rfl
          _ = a (c ((a ^ (j' + 1)) (c x))) := by rw [hprev]; rfl
          _ = a ((a ^ (j' + 1)) (c x)) := by rw [hcfix]
          _ = (a ^ (j' + 1 + 1)) (c x) := by rw [pow_succ' a (j' + 1)]; rfl
  have hpos := (arcLen_spec (a := a) hcx).1
  have hend : ((a * c) ^ arcLen a S (c x)) x = nextS a S (c x) := by
    rw [hpow _ hpos le_rfl]
    simp only [nextS, hcx, ↓reduceIte]
  have hb_end : (a ^ arcLen a S (c x)) (b x) = b (nextS a S (c x)) := by
    rw [← hend, b_comp_ac_pow]
  have hmid : ∀ j : ℕ, 1 ≤ j → j < arcLen a S (c x) → ((a * c) ^ j) x ∉ S := by
    intro j hj1 hj2
    rw [hpow j hj1 hj2.le]
    exact arcLen_min hcx hj1 hj2
  exact ⟨hpow, hend, hb_end, hmid⟩

/-- Unified Collapsed Lemma: given `σ : α → α` on `S = c.support` satisfying the 4 tiny conditions,
construct an `a`-orbit-preserving involution `z` inverting both `a` and `b`. -/
private lemma solve_collapsed_of_sigma (a b : Equiv.Perm α)
    (hcol : ∀ x : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle x s)
    (σ : α → α)
    (hσ : ∀ x ∈ (a⁻¹ * b⁻¹ * a * b).support, σ x ∈ (a⁻¹ * b⁻¹ * a * b).support ∧
      (a⁻¹ * b⁻¹ * a * b) (σ (σ x)) = x ∧ a.SameCycle x (b (σ x)) ∧
      nextS a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) (σ (nextS a (a⁻¹ * b⁻¹ * a * b).support x))) = σ x ∧
      arcLen a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) (σ (nextS a (a⁻¹ * b⁻¹ * a * b).support x))) =
        arcLen a (a⁻¹ * b⁻¹ * a * b).support x) :
    ∃ z : Equiv.Perm α,
      (∀ x, z (z x) = x) ∧
      (∀ x, z (a x) = a⁻¹ (z x)) ∧
      (∀ x, z (b x) = b⁻¹ (z x)) ∧
      (∀ x, a.SameCycle x (z x)) := by
  set c := a⁻¹ * b⁻¹ * a * b
  set S := c.support
  have hσ_mem x hx := (hσ x hx).1
  have hσ_orb x hx := (hσ x hx).2.2.1
  have hσ_arc : ∀ x ∈ S, (a ^ arcLen a S x) (b (σ (nextS a S x))) = b (σ x) ∧
      ∀ j : ℕ, 0 < j → j < arcLen a S x → (a⁻¹ ^ j) (σ x) ∉ S := by
    intro x hx
    have hw := hσ_mem _ (nextS_mem (a := a) hx)
    obtain ⟨-, -, -, h1, h2⟩ := hσ x hx
    refine ⟨?_, fun j hj0 hjL => h1 ▸ a_inv_pow_not_mem_of_nextS (Equiv.Perm.apply_mem_support.2 hw) hj0 (h2 ▸ hjL)⟩
    have := (ac_pow_eq_a_pow_c a b hw).2.2.1
    rwa [h1, h2] at this
  let d : α → ℕ := fun u => Nat.find (exists_a_inv_pow_mem a S hcol u)
  have hd_spec : ∀ u : α, (a⁻¹ ^ d u) u ∈ S := fun u =>
    Nat.find_spec (exists_a_inv_pow_mem a S hcol u)
  have hd_min : ∀ u : α, ∀ j < d u, (a⁻¹ ^ j) u ∉ S := fun u j hj =>
    Nat.find_min (exists_a_inv_pow_mem a S hcol u) hj
  have hd_eq : ∀ u : α, ∀ k : ℕ, (a⁻¹ ^ k) u ∈ S → (∀ j < k, (a⁻¹ ^ j) u ∉ S) → d u = k := by
    intro u k hk hmin
    have hle : d u ≤ k := Nat.find_min' _ hk
    have hge : k ≤ d u := by
      by_contra hlt
      exact hmin (d u) (Nat.lt_of_not_ge hlt) (hd_spec u)
    omega
  let base : α → α := fun u => (a⁻¹ ^ d u) u
  have hbase_mem : ∀ u : α, base u ∈ S := hd_spec
  have hu_eq : ∀ u : α, (a ^ d u) (base u) = u := by
    intro u
    change (a ^ d u * a⁻¹ ^ d u) u = u
    rw [inv_pow, mul_inv_cancel]; rfl
  let f : α → α := fun u => (a⁻¹ ^ d u) (a (b (σ (base u))))
  have hf_on_S : ∀ x ∈ S, f x = a (b (σ x)) := by
    intro x hx
    have hd0 : d x = 0 := hd_eq x 0 (by simpa using hx) (fun j hj => by omega)
    dsimp only [f, base]
    rw [hd0]
    simp
  have hf_a : ∀ u : α, f (a u) = a⁻¹ (f u) := by
    intro u
    by_cases hau : a u ∈ S
    · have hd0 : d (a u) = 0 := hd_eq (a u) 0 (by simpa using hau) (fun j hj => by omega)
      have hL : arcLen a S (base u) = d u + 1 := by
        refine arcLen_eq (hbase_mem u) (by omega) ?_ ?_
        · have h1 : (a ^ (d u + 1)) (base u) = a u := by
            rw [pow_succ']; change a ((a ^ d u) (base u)) = a u; rw [hu_eq u]
          rwa [h1]
        · intro j hj0 hjlt
          have h1 : (a ^ j) (base u) = (a⁻¹ ^ (d u - j)) u := by
            have hk : d u = j + (d u - j) := by omega
            change (a ^ j * a⁻¹ ^ d u) u = _
            conv_lhs => rw [hk, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
          rw [h1]
          exact hd_min u (d u - j) (by omega)
      have hnext : nextS a S (base u) = a u := by
        simp only [nextS, hbase_mem u, ↓reduceIte, hL, pow_succ']
        change a ((a ^ d u) (base u)) = a u
        rw [hu_eq u]
      have harc := (hσ_arc (base u) (hbase_mem u)).1
      rw [hL, hnext] at harc
      have hba : b (σ (a u)) = (a⁻¹ ^ (d u + 1)) (b (σ (base u))) := by
        rw [← harc]
        symm
        change (a⁻¹ ^ (d u + 1) * a ^ (d u + 1)) (b (σ (a u))) = _
        rw [inv_pow, inv_mul_cancel]; rfl
      rw [hf_on_S (a u) hau, hba]
      dsimp only [f]
      have hcomm_p : a ((a⁻¹ ^ (d u + 1)) (b (σ (base u)))) =
          a⁻¹ ((a⁻¹ ^ d u) (a (b (σ (base u))))) := by
        change (a * a⁻¹ ^ (d u + 1)) (b (σ (base u))) =
          (a⁻¹ * a⁻¹ ^ d u * a) (b (σ (base u)))
        have h1 : a * a⁻¹ ^ (d u + 1) = a⁻¹ * a⁻¹ ^ d u * a := by
          calc a * a⁻¹ ^ (d u + 1) = a * (a⁻¹ * a⁻¹ ^ d u) := by rw [pow_succ']
            _ = a⁻¹ ^ d u := by rw [← mul_assoc, mul_inv_cancel, one_mul]
            _ = a⁻¹ ^ d u * a⁻¹ * a := by rw [mul_assoc, inv_mul_cancel, mul_one]
            _ = a⁻¹ ^ (d u + 1) * a := by rw [← pow_succ]
            _ = a⁻¹ * a⁻¹ ^ d u * a := by rw [pow_succ']
        rw [h1]
      exact hcomm_p
    · have hd1 : d (a u) = d u + 1 := by
        refine hd_eq (a u) (d u + 1) ?_ ?_
        · have h1 : (a⁻¹ ^ (d u + 1)) (a u) = (a⁻¹ ^ d u) u := by
            rw [pow_succ]; change (a⁻¹ ^ d u) (a⁻¹ (a u)) = _; simp
          rw [h1]; exact hd_spec u
        · intro j hj
          cases j with
          | zero => simpa using hau
          | succ j' =>
            have h1 : (a⁻¹ ^ (j' + 1)) (a u) = (a⁻¹ ^ j') u := by
              rw [pow_succ]; change (a⁻¹ ^ j') (a⁻¹ (a u)) = _; simp
            rw [h1]
            exact hd_min u j' (by omega)
      have hbase1 : base (a u) = base u := by
        dsimp only [base]
        rw [hd1, pow_succ]
        change (a⁻¹ ^ d u) (a⁻¹ (a u)) = _; simp
      dsimp only [f]
      rw [hd1, hbase1, pow_succ']; rfl
  have hf_a_pow : ∀ (k : ℕ) (u : α), f ((a ^ k) u) = (a⁻¹ ^ k) (f u) := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', pow_succ']
      change f (a ((a ^ k) u)) = a⁻¹ ((a⁻¹ ^ k) (f u))
      rw [hf_a, ih]
  have hf_a_inv : ∀ u : α, f (a⁻¹ u) = a (f u) := by
    intro u
    have h1 := hf_a (a⁻¹ u)
    simp only [perm_apply_inv] at h1
    have h2 := congrArg a h1
    simp only [perm_apply_inv] at h2
    exact h2.symm
  have hf_sameCycle : ∀ u : α, a.SameCycle u (f u) := by
    intro u
    have h1 : a.SameCycle u (base u) := ⟨-(d u : ℤ), by simp [base, zpow_neg, inv_pow]⟩
    have h2 : a.SameCycle (base u) (b (σ (base u))) := hσ_orb (base u) (hbase_mem u)
    have h3 : a.SameCycle (b (σ (base u))) (f u) := by
      dsimp only [f]
      exact ⟨1 - (d u : ℤ), by
        rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, inv_pow]
        change (a * a⁻¹ ^ d u) (b (σ (base u))) = (a⁻¹ ^ d u * a) (b (σ (base u)))
        have : a * a⁻¹ ^ d u = a⁻¹ ^ d u * a := by
          rw [inv_pow]; exact (Commute.refl a).pow_right (d u) |>.inv_right.eq
        rw [this]⟩
    exact h1.trans (h2.trans h3)
  have hf_invol : Function.Involutive f := by
    intro u
    have hsc := hf_sameCycle u
    rw [sameCycle_iff_exists_pow] at hsc
    rcases hsc with ⟨m, hm⟩
    rw [← hm, hf_a_pow m u, ← hm]
    change (a⁻¹ ^ m * a ^ m) u = u
    rw [inv_pow, inv_mul_cancel]; rfl
  let z : Equiv.Perm α := hf_invol.toPerm f
  have hz_b : ∀ u : α, b (z (b u)) = z u := by
    intro u
    change b (f (b u)) = f u
    let k := d (a⁻¹ u) + 1
    let x := base (a⁻¹ u)
    have hx : x ∈ S := hbase_mem (a⁻¹ u)
    have hu_kx : (a ^ k) x = u := by
      change (a ^ (d (a⁻¹ u) + 1)) (base (a⁻¹ u)) = u
      rw [pow_succ']; change a ((a ^ d (a⁻¹ u)) (base (a⁻¹ u))) = u
      rw [hu_eq (a⁻¹ u), perm_apply_inv]
    have hmid_x : ∀ j : ℕ, 1 ≤ j → j < k → (a ^ j) x ∉ S := by
      intro j hj1 hj2
      have h1 : (a ^ j) x = (a⁻¹ ^ (d (a⁻¹ u) - j)) (a⁻¹ u) := by
        have hk : d (a⁻¹ u) = j + (d (a⁻¹ u) - j) := by omega
        change (a ^ j * a⁻¹ ^ d (a⁻¹ u)) (a⁻¹ u) = _
        conv_lhs => rw [hk, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      rw [h1]
      exact hd_min (a⁻¹ u) (d (a⁻¹ u) - j) (by omega)
    have hk_le_L : k ≤ arcLen a S x := by
      by_contra hgt
      exact hmid_x (arcLen a S x) (arcLen_spec (a := a) hx).1 (Nat.lt_of_not_ge hgt) (arcLen_spec (a := a) hx).2
    have hb_akx : ∀ j : ℕ, 1 ≤ j → j ≤ k → b ((a ^ j) x) = (a ^ j) (b (c⁻¹ x)) := by
      intro j
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hjle
        cases j with
        | zero =>
          simp only [Nat.zero_add, pow_one]
          have hc1 := comm_apply a b (c⁻¹ x)
          simp only [c, perm_apply_inv] at hc1
          exact hc1
        | succ j' =>
          have hprev := ih (by omega) (by omega)
          have hns : (a ^ (j' + 1)) x ∉ S := hmid_x (j' + 1) (by omega) (by omega)
          have hcfix : c ((a ^ (j' + 1)) x) = (a ^ (j' + 1)) x := by
            simpa [S, Equiv.Perm.mem_support] using hns
          have hcomm := comm_apply a b ((a ^ (j' + 1)) x)
          rw [hcfix] at hcomm
          rw [pow_succ' a (j' + 1)]
          change b (a ((a ^ (j' + 1)) x)) = a ((a ^ (j' + 1)) (b (c⁻¹ x)))
          rw [hcomm, hprev]
    have hbu : b u = (a ^ k) (a⁻¹ (f (σ x))) := by
      rw [← hu_kx, hb_akx k (by omega) le_rfl, hf_on_S (σ x) (hσ_mem x hx)]
      rw [Equiv.Perm.eq_inv_iff_eq.2 (hσ x hx).2.1, perm_inv_apply]
    have hfbu : f (b u) = (a⁻¹ ^ (k - 1)) (σ x) := by
      rw [hbu, hf_a_pow k, hf_a_inv, hf_invol (σ x)]
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      change (a⁻¹ ^ (k - 1)) (a⁻¹ (a (σ x))) = _
      simp
    have hb_ainv : ∀ j : ℕ, j ≤ k - 1 → b ((a⁻¹ ^ j) (σ x)) = (a⁻¹ ^ j) (b (σ x)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hjle
        have hprev := ih (by omega)
        have hns : (a⁻¹ ^ (j + 1)) (σ x) ∉ S :=
          (hσ_arc x hx).2 (j + 1) (by omega) (by omega)
        have hcfix : c ((a⁻¹ ^ (j + 1)) (σ x)) = (a⁻¹ ^ (j + 1)) (σ x) := by
          simpa [S, Equiv.Perm.mem_support] using hns
        have hcomm := comm_apply a b ((a⁻¹ ^ (j + 1)) (σ x))
        rw [hcfix] at hcomm
        have hstep : a (b ((a⁻¹ ^ (j + 1)) (σ x))) = b ((a⁻¹ ^ j) (σ x)) := by
          rw [← hcomm, pow_succ']
          change b (a (a⁻¹ ((a⁻¹ ^ j) (σ x)))) = _
          simp
        rw [hprev] at hstep
        have h2 := congrArg (fun t => a⁻¹ t) hstep
        simp only [perm_inv_apply] at h2
        rw [h2, pow_succ']; rfl
    rw [hfbu, hb_ainv (k - 1) le_rfl, ← hu_kx, hf_a_pow k x, hf_on_S x hx]
    have hk1 : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    change (a⁻¹ ^ (k - 1)) (b (σ x)) = (a⁻¹ ^ (k - 1)) (a⁻¹ (a (b (σ x))))
    simp
  refine ⟨z, hf_invol, hf_a, ?_, hf_sameCycle⟩
  intro u
  have h1 := congrArg (fun t => b⁻¹ t) (hz_b u)
  simp only [perm_inv_apply] at h1
  exact h1

/-! ### Section 4: Cycle-length calculus on `S` and the 6 collapsed genus-2 cases -/
private lemma cyc_card (p : Equiv.Perm α) (S : Finset α) (L : α → ℕ) (nx : α → α)
    (hL : ∀ x ∈ S, 0 < L x ∧ (p ^ L x) x = nx x ∧ ∀ j, 0 < j → j < L x → (p ^ j) x ∉ S)
    (l : List α) (hnd : l.Nodup) (hne : l ≠ []) (hmem : ∀ x ∈ l, x ∈ S)
    (hstep : ∀ i : Fin l.length, nx l[i] = l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) :
    ∀ x ∈ l, Fintype.card {y // p.SameCycle x y} = (l.map L).sum ∧ ∀ y ∈ S, p.SameCycle x y → y ∈ l := by
  intro x hx
  have hL' : ∀ i : Fin l.length, 0 < L l[i] ∧ (p ^ L l[i]) l[i] = nx l[i] ∧ ∀ j, 0 < j → j < L l[i] → (p ^ j) l[i] ∉ S :=
    fun i => hL _ (hmem _ (List.getElem_mem _))
  have hsc_l : ∀ i j : Fin l.length, p.SameCycle l[i] l[j] := by
    have hfrom0 : ∀ k (hk : k < l.length), p.SameCycle (l[0]'(List.length_pos_of_ne_nil hne)) l[k] := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h2 := hstep ⟨k, by omega⟩
        simp only [Nat.mod_eq_of_lt hk] at h2
        exact (ih (by omega)).trans (by rw [← h2]; exact ⟨L l[k], by simpa using (hL' ⟨k, by omega⟩).2.1⟩)
    intro i j
    exact (hfrom0 i i.2).symm.trans (hfrom0 j j.2)
  rcases List.getElem_of_mem hx with ⟨ix, hix, rfl⟩
  let φ : (Σ i : Fin l.length, Fin (L l[i])) → {y // p.SameCycle l[ix] y} := fun q =>
    ⟨(p ^ q.2.val) l[q.1], (hsc_l ⟨ix, hix⟩ q.1).trans ⟨(q.2.val : ℤ), by simp⟩⟩
  have himg : ∀ m : ℕ, ∃ q, (φ q).1 = (p ^ m) l[ix] := by
    intro m
    induction m with
    | zero => exact ⟨⟨⟨ix, hix⟩, ⟨0, (hL' _).1⟩⟩, by simp [φ]⟩
    | succ m ih =>
      rcases ih with ⟨⟨i, j⟩, hij⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ← hij]
      by_cases hlt : j.val + 1 < L l[i]
      · exact ⟨⟨i, ⟨j.val + 1, hlt⟩⟩, by simp [φ, pow_succ']⟩
      · refine ⟨⟨⟨(i.val + 1) % l.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩, ⟨0, (hL' _).1⟩⟩, ?_⟩
        simp only [φ, pow_zero, Equiv.Perm.coe_one, id_eq]
        exact (hstep i).symm.trans (by rw [← (hL' i).2.1, ← Equiv.Perm.mul_apply, ← pow_succ', show j.val + 1 = L l[i] by omega])
  have hinj : ∀ (i₁ i₂ : Fin l.length) (j₁ j₂ : ℕ), j₁ ≤ j₂ → j₂ < L l[i₂] →
      (p ^ j₁) l[i₁] = (p ^ j₂) l[i₂] → j₁ = j₂ ∧ i₁ = i₂ := by
    intro i₁ i₂ j₁ j₂ hle hlt h
    have h1 : (p ^ (j₂ - j₁)) l[i₂] = l[i₁] := by
      apply (p ^ j₁).injective; rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, h]
    have : j₂ - j₁ = 0 := by
      by_contra h0; exact (hL' i₂).2.2 _ (by omega) (by omega) (h1 ▸ hmem _ (List.getElem_mem _))
    obtain rfl : j₁ = j₂ := by omega
    exact ⟨rfl, Fin.ext (hnd.getElem_inj_iff.mp ((p ^ j₁).injective h))⟩
  refine ⟨?_, fun y hy hsc => ?_⟩
  · rw [← Fin.sum_univ_fun_getElem, ← Fintype.card_of_bijective (f := φ) ⟨?_, fun ⟨y, hy⟩ => ?_⟩]
    · simp
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      have hv : (p ^ j₁.val) l[i₁] = (p ^ j₂.val) l[i₂] := congrArg Subtype.val heq
      obtain ⟨hj, rfl⟩ := (le_total j₁.val j₂.val).elim (hinj _ _ _ _ · j₂.2 hv)
        fun h => (hinj _ _ _ _ h j₁.2 hv.symm).imp Eq.symm Eq.symm
      cases Fin.ext hj; rfl
    · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_pow _ _ _).1 hy
      obtain ⟨q, hq⟩ := himg k
      exact ⟨q, Subtype.ext hq⟩
  · obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_pow _ _ _).1 hsc
    obtain ⟨⟨i, j⟩, hq⟩ := himg k
    simp only [φ] at hq
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · rw [← hq, h0]; simp
    · exact absurd (hq ▸ hy) ((hL' i).2.2 _ h0 j.2)

private lemma orbit_card_eq_sum_arcLen_of_cycle (a : Equiv.Perm α) (S : Finset α)
    (l : List α) (hnd : l.Nodup) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, x ∈ S)
    (hstep : ∀ i : Fin l.length, nextS a S (l[i]) = l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) :
    ∀ x ∈ l, Fintype.card {y : α // a.SameCycle x y} = (l.map (arcLen a S)).sum := fun x hx =>
  (cyc_card a S _ _ (fun _ hx => ⟨(arcLen_spec hx).1, by simp [nextS, hx], fun _ => arcLen_min hx⟩)
    l hnd hne hmem hstep x hx).1

private lemma ac_cyc (a b : Equiv.Perm α)
    (l : List α) (hnd : l.Nodup) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, x ∈ (a⁻¹ * b⁻¹ * a * b).support)
    (hstep : ∀ i : Fin l.length,
      nextS a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) l[i]) =
        l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) :
    ∀ x ∈ l, Fintype.card {y : α // (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x y} =
      (l.map (fun u => arcLen a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) u))).sum ∧
      ∀ y ∈ (a⁻¹ * b⁻¹ * a * b).support, (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x y → y ∈ l :=
  cyc_card _ _ _ _ (fun _ hx => ⟨(arcLen_spec (Equiv.Perm.apply_mem_support.2 hx)).1,
    (ac_pow_eq_a_pow_c a b hx).2.1, (ac_pow_eq_a_pow_c a b hx).2.2.2⟩) l hnd hne hmem hstep

private lemma ac_orbit_card_eq_sum_arcLen (a b : Equiv.Perm α)
    (l : List α) (hnd : l.Nodup) (hne : l ≠ [])
    (hmem : ∀ x ∈ l, x ∈ (a⁻¹ * b⁻¹ * a * b).support)
    (hstep : ∀ i : Fin l.length,
      nextS a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) l[i]) =
        l[(i.val + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne))) :
    ∀ x ∈ l, Fintype.card {y : α // a.SameCycle (b x) y} =
      (l.map (fun u => arcLen a (a⁻¹ * b⁻¹ * a * b).support ((a⁻¹ * b⁻¹ * a * b) u))).sum := by
  intro x hx
  rw [← (ac_cyc a b l hnd hne hmem hstep x hx).1]
  exact Fintype.card_congr
    { toFun := fun ⟨y, hy⟩ => ⟨b⁻¹ y, (b_sameCycle_iff a b x (b⁻¹ y)).mpr (by simpa using hy)⟩
      invFun := fun ⟨y, hy⟩ => ⟨b y, (b_sameCycle_iff a b x y).mp hy⟩
      left_inv := fun ⟨y, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨y, _⟩ => Subtype.ext (by simp) }

/-- Orbit-cardinality helper: `SameCycle a x y` implies equal `a`-orbit cardinalities. -/
private lemma orbit_card_eq_of_sameCycle (a : Equiv.Perm α) {x y : α} (h : a.SameCycle x y) :
    Fintype.card {u : α // a.SameCycle x u} = Fintype.card {u : α // a.SameCycle y u} :=
  Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ => ⟨u, h.symm.trans hu⟩
      invFun := fun ⟨u, hu⟩ => ⟨u, h.trans hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype α] [DecidableEq α] in
/-- Distinct `(a * c)`-orbits map to distinct `a`-orbits under `b`. -/
private lemma not_sameCycle_b_of_not_sameCycle_ac (a b : Equiv.Perm α) {x y : α}
    (h : ¬ (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x y) : ¬ a.SameCycle (b x) (b y) :=
  fun hb => h ((b_sameCycle_iff a b x y).mpr hb)

/-- In a collapsed permutation, `nextS` restricts to a permutation of `S`. -/
private lemma nextS_surj_on_S (a : Equiv.Perm α) (S : Finset α) :
    ∀ y ∈ S, ∃ x ∈ S, nextS a S x = y := by
  have himg : S.image (nextS a S) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact nextS_mem (a := a) hx
    · rw [Finset.card_image_of_injOn (nextS_injOn a S)]
  intro y hy
  rw [← himg] at hy
  exact Finset.mem_image.mp hy

/-- Solve all collapsed cases where `c = a⁻¹ * b⁻¹ * a * b` is a 3-cycle `(x, y, w)`. -/
private lemma solve_collapsed_three_cycle (a b : Equiv.Perm α)
    (x y w : α) (hxy : x ≠ y) (hyw : y ≠ w) (hwx : w ≠ x)
    (hc_supp : (a⁻¹ * b⁻¹ * a * b).support = {x, y, w})
    (hc_x : (a⁻¹ * b⁻¹ * a * b) x = y)
    (hc_y : (a⁻¹ * b⁻¹ * a * b) y = w)
    (hc_w : (a⁻¹ * b⁻¹ * a * b) w = x)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧
      (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧
      (∀ u, a.SameCycle u (z u)) := by
  have hxS : x ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hyS : y ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hwS : w ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hLx_pos : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x := (arcLen_spec (a := a) hxS).1
  have hLy_pos : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y := (arcLen_spec (a := a) hyS).1
  have hLw_pos : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support w := (arcLen_spec (a := a) hwS).1
  -- Case split on the permutation `nextS a (a⁻¹ * b⁻¹ * a * b).support` on the 3-element set `{x, y, w}`!
  have hp_mem : ∀ u ∈ (a⁻¹ * b⁻¹ * a * b).support, nextS a (a⁻¹ * b⁻¹ * a * b).support u = x ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support u = y ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support u = w := by
    intro u hu
    have h : nextS a (a⁻¹ * b⁻¹ * a * b).support u ∈ ({x, y, w} : Finset α) := by
      rw [← hc_supp]; exact nextS_mem (a := a) hu
    simpa using h
  have hp_inj := nextS_injOn a (a⁻¹ * b⁻¹ * a * b).support
  -- Convenience helper: orbit card at `u`
  let ocard : α → ℕ := fun u => Fintype.card {t : α // a.SameCycle u t}
  -- Helper: prove impossible 3-fixed-point case `p = id`
  have hnot_id : ¬ (nextS a (a⁻¹ * b⁻¹ * a * b).support x = x ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support y = y ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support w = w) := by
    rintro ⟨hpx, hpy, hpw⟩
    -- Then `nextS (c ·)` is a 3-cycle `(x, y, w)` of length `Lx + Ly + Lw`, while every `a`-orbit has length `Lx`, `Ly`, or `Lw`!
    have hsum := ac_orbit_card_eq_sum_arcLen a b [x, y, w]
      (by simp [hxy, hyw, hwx.symm]) (by simp)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
      (by intro i; fin_cases i <;> simp [hc_x, hc_y, hc_w, hpx, hpy, hpw])
      x (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc_x, hc_y, hc_w] at hsum
    have hcx := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x] (by simp) (by simp) (by simpa using hxS)
      (by intro i; fin_cases i; simpa using hpx) x (by simp)
    have hcy := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [y] (by simp) (by simp) (by simpa using hyS)
      (by intro i; fin_cases i; simpa using hpy) y (by simp)
    have hcw := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [w] (by simp) (by simp) (by simpa using hwS)
      (by intro i; fin_cases i; simpa using hpw) w (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcx hcy hcw
    rcases hcol (b x) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hc_supp] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  -- Helper: prove impossible reverse 3-cycle `p = (x, w, y)`
  have hnot_rev : ¬ (nextS a (a⁻¹ * b⁻¹ * a * b).support x = w ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support w = y ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support y = x) := by
    rintro ⟨hpx, hpw, hpy⟩
    -- Then `a` has 1 orbit of size `Lx + Ly + Lw`, while `a * c` fixes `x` (len `Ly`), `y` (len `Lw`), `w` (len `Lx`)!
    have ha_all := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x, w, y]
      (by simp [hwx.symm, hxy, hyw.symm]) (by simp)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
      (by intro i; fin_cases i <;> simp [hpx, hpw, hpy])
    have hac_x := ac_orbit_card_eq_sum_arcLen a b [x] (by simp) (by simp) (by simpa using hxS)
      (by intro i; fin_cases i; simp [hc_x, hpy]) x (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc_x] at hac_x
    rcases hcol (b x) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hc_supp] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    have hmem_l : s ∈ [x, w, y] := by rcases hs with rfl | rfl | rfl <;> simp
    have hbig := ha_all s hmem_l
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbig
    omega
  -- Helper for the 2-cycle + 1-fixed-point case (generalized in `x₀, y₀, w₀` with `c = (x₀, y₀, w₀)` and `p = (x₀)(y₀, w₀)`):
  have hcase_12 : ∀ (x₀ y₀ w₀ : α), x₀ ≠ y₀ → y₀ ≠ w₀ → w₀ ≠ x₀ →
      (a⁻¹ * b⁻¹ * a * b).support = {x₀, y₀, w₀} → (a⁻¹ * b⁻¹ * a * b) x₀ = y₀ → (a⁻¹ * b⁻¹ * a * b) y₀ = w₀ → (a⁻¹ * b⁻¹ * a * b) w₀ = x₀ →
      nextS a (a⁻¹ * b⁻¹ * a * b).support x₀ = x₀ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₀ = w₀ → nextS a (a⁻¹ * b⁻¹ * a * b).support w₀ = y₀ →
      ∃ z : Equiv.Perm α,
        (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
        (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
    intro x₀ y₀ w₀ h12 h23 h31 hS' hc1 hc2 hc3 hp1 hp2 hp3
    have hx₀ : x₀ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
    have hy₀ : y₀ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
    have hw₀ : w₀ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
    have hLx0 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₀ := (arcLen_spec (a := a) hx₀).1
    have hLy0 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₀ := (arcLen_spec (a := a) hy₀).1
    have hLw0 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support w₀ := (arcLen_spec (a := a) hw₀).1
    -- `a`-orbits: `[x₀]` (size `Lx₀`) and `[y₀, w₀]` (size `Ly₀ + Lw₀`).
    have hcx₀ := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₀] (by simp) (by simp) (by simpa using hx₀)
      (by intro i; fin_cases i; simpa using hp1) x₀ (by simp)
    have hcyw := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [y₀, w₀] (by simp [h23]) (by simp)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl <;> assumption)
      (by intro i; fin_cases i <;> simp [hp2, hp3])
    -- `a * c`-orbits: `[y₀]` (size `Lw₀`) and `[x₀, w₀]` (size `Ly₀ + Lx₀`).
    have hacy := ac_orbit_card_eq_sum_arcLen a b [y₀] (by simp) (by simp) (by simpa using hy₀)
      (by intro i; fin_cases i; simp [hc2, hp3]) y₀ (by simp)
    have hacxw := ac_orbit_card_eq_sum_arcLen a b [x₀, w₀] (by simp [h31.symm]) (by simp)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl <;> assumption)
      (by intro i; fin_cases i <;> simp [hc1, hc3, hp1, hp2])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc2] at hcx₀ hacy
    have hcy₀ := hcyw y₀ (by simp)
    have hcw₀ := hcyw w₀ (by simp)
    have hacx₀ := hacxw x₀ (by simp)
    have hacw₀ := hacxw w₀ (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hc1, hc3] at hcy₀ hcw₀ hacx₀ hacw₀
    -- Show `b y₀` is in the `a`-orbit of `x₀` and `b x₀, b w₀` are in the `a`-orbit of `y₀`, and `Lx₀ = Lw₀`!
    have hsc_y_x : a.SameCycle x₀ (b y₀) := by
      rcases hcol (b y₀) with ⟨s, hs, hsc⟩
      have hEq := orbit_card_eq_of_sameCycle a hsc
      rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hsc.symm
      · omega
      · omega
    have hLxw : arcLen a (a⁻¹ * b⁻¹ * a * b).support x₀ = arcLen a (a⁻¹ * b⁻¹ * a * b).support w₀ := by
      have := orbit_card_eq_of_sameCycle a hsc_y_x; omega
    have hsc_x_y : a.SameCycle y₀ (b x₀) := by
      rcases hcol (b x₀) with ⟨s, hs, hsc⟩
      have hEq := orbit_card_eq_of_sameCycle a hsc
      rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · omega
      · exact hsc.symm
      · exact (nextS_sameCycle hy₀ |>.trans (by rw [hp2]; exact hsc.symm))
    have hsc_w_y : a.SameCycle y₀ (b w₀) := by
      rcases hcol (b w₀) with ⟨s, hs, hsc⟩
      have hEq := orbit_card_eq_of_sameCycle a hsc
      rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · omega
      · exact hsc.symm
      · exact (nextS_sameCycle hy₀ |>.trans (by rw [hp2]; exact hsc.symm))
    refine solve_collapsed_of_sigma a b hcol (a⁻¹ * b⁻¹ * a * b) fun u hu => ?_
    rw [hS'] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;>
      simp only [hc1, hc2, hc3, hp1, hp2, hp3, hx₀, hy₀, hw₀, hLxw, true_and, and_true]
    exacts [hsc_y_x, hsc_w_y, (nextS_sameCycle hy₀ |>.trans (by rw [hp2])).symm.trans hsc_x_y]
  -- Now dispatch all 6 permutations of `{x, y, w}` for `nextS a (a⁻¹ * b⁻¹ * a * b).support`!
  rcases hp_mem x hxS with hpx | hpx | hpx
  · rcases hp_mem y hyS with hpy | hpy | hpy
    · exact absurd (hp_inj hxS hyS (by rw [hpx, hpy])) hxy
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
      · exact absurd ⟨hpx, hpy, hpw⟩ hnot_id
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
      · exact hcase_12 x y w hxy hyw hwx hc_supp hc_x hc_y hc_w hpx hpy hpw
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
  · rcases hp_mem y hyS with hpy | hpy | hpy
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
      · exact hcase_12 w x y hwx hxy hyw (by rw [hc_supp]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hc_w hc_x hc_y hpw hpx hpy
    · exact absurd (hp_inj hxS hyS (by rw [hpx, hpy])) hxy
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · -- Forward 3-cycle `p = (x, y, w)`!
        refine solve_collapsed_of_sigma a b hcol (a⁻¹ * b⁻¹ * a * b) fun u hu => ?_
        have hfrom : ∀ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle x s := by
          intro s hs
          rw [hc_supp] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl
          · rfl
          · rw [← hpx]; exact nextS_sameCycle hxS
          · rw [← hpy, ← hpx]; exact (nextS_sameCycle hxS).trans (nextS_sameCycle (nextS_mem hxS))
        obtain ⟨s, hs, hsc⟩ := hcol (b ((a⁻¹ * b⁻¹ * a * b) u))
        have := (hfrom u hu).symm.trans ((hfrom s hs).trans hsc.symm)
        rw [hc_supp] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;>
          simp only [hc_x, hc_y, hc_w, hpx, hpy, hpw, hxS, hyS, hwS, true_and, and_true] at this ⊢ <;> exact this
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
  · rcases hp_mem y hyS with hpy | hpy | hpy
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
      · exact absurd ⟨hpx, hpw, hpy⟩ hnot_rev
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
    · rcases hp_mem w hwS with hpw | hpw | hpw
      · exact hcase_12 y w x hyw hwx hxy (by rw [hc_supp]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hc_y hc_w hc_x hpy hpw hpx
      · exact absurd (hp_inj hyS hwS (by rw [hpy, hpw])) hyw
      · exact absurd (hp_inj hxS hwS (by rw [hpx, hpw])) hwx.symm
    · exact absurd (hp_inj hxS hyS (by rw [hpx, hpy])) hxy

private lemma dt_hcase_4 (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = x₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₁ →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hall : ∀ s₁ ∈ (a⁻¹ * b⁻¹ * a * b).support, ∀ s₂ ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle s₁ s₂ := by
    have hsc1 : a.SameCycle x₁ y₁ := by rw [← hp1]; exact nextS_sameCycle hx₁
    have hsc2 : a.SameCycle y₁ x₂ := by rw [← hp2]; exact nextS_sameCycle hy₁
    have hsc3 : a.SameCycle x₂ y₂ := by rw [← hp3]; exact nextS_sameCycle hx₂
    have hfrom : ∀ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle x₁ s := by
      intro s hs
      rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact Equiv.Perm.SameCycle.rfl
      · exact hsc1.trans hsc2
      · exact hsc1
      · exact (hsc1.trans hsc2).trans hsc3
    intro s₁ hs₁ s₂ hs₂
    exact (hfrom s₁ hs₁).symm.trans (hfrom s₂ hs₂)
  refine solve_collapsed_of_sigma a b hcol (nextS a (a⁻¹ * b⁻¹ * a * b).support) fun t ht => ?_
  obtain ⟨s, hs, hsc⟩ := hcol (b (nextS a (a⁻¹ * b⁻¹ * a * b).support t))
  have := (hall t ht s hs).trans hsc.symm
  rw [hS'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;>
    simp only [hp1, hp2, hp3, hp4, hcx1, hcx2, hcy1, hcy2, hx₁, hx₂, hy₁, hy₂, true_and, and_true] at this ⊢ <;> exact this

private lemma dt_hcase_13 (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₂ →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hLx1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := (arcLen_spec (a := a) hx₁).1
  have hLx2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := (arcLen_spec (a := a) hx₂).1
  have hLy1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ := (arcLen_spec (a := a) hy₁).1
  have hLy2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ := (arcLen_spec (a := a) hy₂).1
  have hcx1_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁] (by simp) (by simp) (by simpa using hx₁)
    (by intro i; fin_cases i; simpa using hp1) x₁ (by simp)
  have hc3_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₂, y₁, y₂]
    (by simp [h21', h22', hy]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp2, hp3, hp4])
  have hacy2 := ac_orbit_card_eq_sum_arcLen a b [y₂] (by simp) (by simp) (by simpa using hy₂)
    (by intro i; fin_cases i; simp [hcy2, hp3]) y₂ (by simp)
  have hac3 := ac_orbit_card_eq_sum_arcLen a b [x₁, y₁, x₂]
    (by simp [h11', hx, h21'.symm]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcx1, hcy1, hcx2, hp1, hp2, hp4])
  have hcx2_orb := hc3_orb x₂ (by simp)
  have hcy1_orb := hc3_orb y₁ (by simp)
  have hcy2_orb := hc3_orb y₂ (by simp)
  have hacx1 := hac3 x₁ (by simp)
  have hacy1 := hac3 y₁ (by simp)
  have hacx2 := hac3 x₂ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx1, hcx2, hcy1, hcy2] at hcx1_orb hcx2_orb hcy1_orb hcy2_orb hacy2 hacx1 hacy1 hacx2
  have hsc_x1_by2 : a.SameCycle x₁ (b y₂) := by
    rcases hcol (b y₂) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hsc.symm
    · omega
    · omega
    · omega
  have hLx1_eq_Ly1 : arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ = arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ := by
    have := orbit_card_eq_of_sameCycle a hsc_x1_by2; omega
  have hsc3 : ∀ s ∈ ({x₂, y₁, y₂} : Finset α), a.SameCycle x₂ s := by
    have h1 : a.SameCycle x₂ y₁ := by rw [← hp2]; exact nextS_sameCycle hx₂
    have h2 : a.SameCycle y₁ y₂ := by rw [← hp3]; exact nextS_sameCycle hy₁
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Equiv.Perm.SameCycle.rfl
    · exact h1
    · exact h1.trans h2
  have hsc_in3 : ∀ w : α,
      Fintype.card {t : α // a.SameCycle (b w) t} = arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ + (arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ + arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁) →
      a.SameCycle x₂ (b w) := by
    intro w hw
    rcases hcol (b w) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with h | h | h | h
    · rw [h] at hEq; omega
    · rw [h] at hsc; exact hsc.symm
    · rw [h] at hsc; exact (hsc3 y₁ (by simp)).trans hsc.symm
    · rw [h] at hsc; exact (hsc3 y₂ (by simp)).trans hsc.symm
  have hsc_bx1 : a.SameCycle x₂ (b x₁) := hsc_in3 x₁ hacx1
  have hsc_by1 : a.SameCycle x₂ (b y₁) := hsc_in3 y₁ hacy1
  have hsc_bx2 : a.SameCycle x₂ (b x₂) := hsc_in3 x₂ hacx2
  let σ : α → α := fun t => if t = x₁ then y₂ else if t = x₂ then y₁ else if t = y₁ then x₁ else x₂
  have hσ_x1 : σ x₁ = y₂ := by simp [σ]
  have hσ_x2 : σ x₂ = y₁ := by simp [σ, hx.symm]
  have hσ_y1 : σ y₁ = x₁ := by simp [σ, h11'.symm, h21'.symm]
  have hσ_y2 : σ y₂ = x₂ := by simp [σ, h12'.symm, h22'.symm, hy.symm]
  refine solve_collapsed_of_sigma a b hcol σ fun t ht => ?_
  rw [hS'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp only [hσ_x1, hσ_x2, hσ_y1, hσ_y2, hp1, hp2, hp3, hp4,
    hcx1, hcx2, hcy1, hcy2, hx₁, hx₂, hy₁, hy₂, hLx1_eq_Ly1, true_and, and_true]
  exacts [hsc_x1_by2, hsc_by1, (hsc3 _ (by simp)).symm.trans hsc_bx1,
    (hsc3 _ (by simp)).symm.trans hsc_bx2]

private lemma dt_hcase_112_sub (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = x₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = y₂ →
    a.SameCycle y₁ (b x₁) → a.SameCycle y₂ (b x₂) →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4 hsc_y1_bx1 hsc_y2_bx2
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hLx1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := (arcLen_spec (a := a) hx₁).1
  have hLx2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := (arcLen_spec (a := a) hx₂).1
  have hLy1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ := (arcLen_spec (a := a) hy₁).1
  have hLy2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ := (arcLen_spec (a := a) hy₂).1
  have hcy1_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [y₁] (by simp) (by simp) (by simpa using hy₁)
    (by intro i; fin_cases i; simpa using hp3) y₁ (by simp)
  have hcy2_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [y₂] (by simp) (by simp) (by simpa using hy₂)
    (by intro i; fin_cases i; simpa using hp4) y₂ (by simp)
  have hcx12_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁, x₂] (by simp [hx]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp1, hp2])
  have hacx1 := ac_orbit_card_eq_sum_arcLen a b [x₁] (by simp) (by simp) (by simpa using hx₁)
    (by intro i; fin_cases i; simp [hcx1, hp2]) x₁ (by simp)
  have hacx2 := ac_orbit_card_eq_sum_arcLen a b [x₂] (by simp) (by simp) (by simpa using hx₂)
    (by intro i; fin_cases i; simp [hcx2, hp1]) x₂ (by simp)
  have hacy12 := ac_orbit_card_eq_sum_arcLen a b [y₁, y₂] (by simp [hy]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcy1, hcy2, hp3, hp4])
  have hcx1_orb := hcx12_orb x₁ (by simp)
  have hcx2_orb := hcx12_orb x₂ (by simp)
  have hacy1 := hacy12 y₁ (by simp)
  have hacy2 := hacy12 y₂ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx1, hcx2, hcy1, hcy2] at hcy1_orb hcy2_orb hcx1_orb hcx2_orb hacx1 hacx2 hacy1 hacy2
  have hLy1_eq_Lx2 : arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ = arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := by
    have := orbit_card_eq_of_sameCycle a hsc_y1_bx1; omega
  have hLy2_eq_Lx1 : arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ = arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := by
    have := orbit_card_eq_of_sameCycle a hsc_y2_bx2; omega
  have hsc_x12 : a.SameCycle x₁ x₂ := by rw [← hp1]; exact nextS_sameCycle hx₁
  have hsc_by1 : a.SameCycle x₂ (b y₁) := by
    rcases hcol (b y₁) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hsc_x12.symm.trans hsc.symm
    · exact hsc.symm
    · omega
    · omega
  have hsc_by2 : a.SameCycle x₁ (b y₂) := by
    rcases hcol (b y₂) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hsc.symm
    · exact hsc_x12.trans hsc.symm
    · omega
    · omega
  let σ : α → α := fun t => if t = x₁ then y₂ else if t = x₂ then y₁ else if t = y₁ then x₁ else x₂
  have hσ_x1 : σ x₁ = y₂ := by simp [σ]
  have hσ_x2 : σ x₂ = y₁ := by simp [σ, hx.symm]
  have hσ_y1 : σ y₁ = x₁ := by simp [σ, h11'.symm, h21'.symm]
  have hσ_y2 : σ y₂ = x₂ := by simp [σ, h12'.symm, h22'.symm, hy.symm]
  refine solve_collapsed_of_sigma a b hcol σ fun t ht => ?_
  rw [hS'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp only [hσ_x1, hσ_x2, hσ_y1, hσ_y2, hp1, hp2, hp3, hp4,
    hcx1, hcx2, hcy1, hcy2, hx₁, hx₂, hy₁, hy₂, hLy2_eq_Lx1, hLy1_eq_Lx2, true_and, and_true]
  exacts [hsc_by2, hsc_by1, hsc_y1_bx1, hsc_y2_bx2]

private lemma dt_hcase_112 (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = x₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = y₂ →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hLx1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := (arcLen_spec (a := a) hx₁).1
  have hLx2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := (arcLen_spec (a := a) hx₂).1
  have hcx12_orb := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁, x₂] (by simp [hx]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp1, hp2])
  have hacx1 := ac_orbit_card_eq_sum_arcLen a b [x₁] (by simp) (by simp) (by simpa using hx₁)
    (by intro i; fin_cases i; simp [hcx1, hp2]) x₁ (by simp)
  have hacx2 := ac_orbit_card_eq_sum_arcLen a b [x₂] (by simp) (by simp) (by simpa using hx₂)
    (by intro i; fin_cases i; simp [hcx2, hp1]) x₂ (by simp)
  have hcx1_orb := hcx12_orb x₁ (by simp)
  have hcx2_orb := hcx12_orb x₂ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx1, hcx2] at hcx1_orb hcx2_orb hacx1 hacx2
  have hnot_ac : ¬ (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x₁ x₂ := by
    intro hsc
    have hmem := (ac_cyc a b [x₁] (by simp) (by simp) (by simpa using hx₁)
      (by intro i; fin_cases i; simp [hcx1, hp2]) x₁ (by simp)).2 x₂ hx₂ hsc
    simp [hx.symm] at hmem
  have hnot_b : ¬ a.SameCycle (b x₁) (b x₂) := not_sameCycle_b_of_not_sameCycle_ac a b hnot_ac
  have hbx1_y : a.SameCycle y₁ (b x₁) ∨ a.SameCycle y₂ (b x₁) := by
    rcases hcol (b x₁) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inl hsc.symm
    · exact Or.inr hsc.symm
  have hbx2_y : a.SameCycle y₁ (b x₂) ∨ a.SameCycle y₂ (b x₂) := by
    rcases hcol (b x₂) with ⟨s, hs, hsc⟩
    have hEq := orbit_card_eq_of_sameCycle a hsc
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact Or.inl hsc.symm
    · exact Or.inr hsc.symm
  rcases hbx1_y with h1 | h1 <;> rcases hbx2_y with h2 | h2
  · exact absurd (h1.symm.trans h2) hnot_b
  · exact dt_hcase_112_sub a b hcol x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4 h1 h2
  · exact dt_hcase_112_sub a b hcol x₁ x₂ y₂ y₁ hx hy.symm h12' h11' h22' h21'
      (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcx1 hcx2 hcy2 hcy1 hp1 hp2 hp4 hp3 h1 h2
  · exact absurd (h1.symm.trans h2) hnot_b

private lemma dt_hcase_22_sub (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₂ →
    a.SameCycle x₁ (b x₁) → a.SameCycle x₂ (b x₂) →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4 hsc_x1_bx1 hsc_x2_bx2
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hca1 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁, y₁] (by simp [h11']) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp1, hp2]) x₁ (by simp)
  have hac1 := ac_orbit_card_eq_sum_arcLen a b [x₁, y₂] (by simp [h12']) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcx1, hcy2, hp2, hp3]) x₁ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx1, hcy2] at hca1 hac1
  have hLx1_eq_Lx2 : arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ = arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := by
    have := orbit_card_eq_of_sameCycle a hsc_x1_bx1; omega
  have hsc_x1_y1 : a.SameCycle x₁ y₁ := by rw [← hp1]; exact nextS_sameCycle hx₁
  have hsc_x2_y2 : a.SameCycle x₂ y₂ := by rw [← hp3]; exact nextS_sameCycle hx₂
  have hsc_bx1_by2 : a.SameCycle (b x₁) (b y₂) := by
    rw [← b_sameCycle_iff]
    have h1 := (ac_pow_eq_a_pow_c a b hx₁).2.1
    rw [hcx1, hp3] at h1
    exact ⟨(arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ : ℤ), by simpa using h1⟩
  have hsc_bx2_by1 : a.SameCycle (b x₂) (b y₁) := by
    rw [← b_sameCycle_iff]
    have h1 := (ac_pow_eq_a_pow_c a b hx₂).2.1
    rw [hcx2, hp1] at h1
    exact ⟨(arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ : ℤ), by simpa using h1⟩
  let σ : α → α := fun t => if t = x₁ then y₂ else if t = x₂ then y₁ else if t = y₁ then x₁ else x₂
  have hσ_x1 : σ x₁ = y₂ := by simp [σ]
  have hσ_x2 : σ x₂ = y₁ := by simp [σ, hx.symm]
  have hσ_y1 : σ y₁ = x₁ := by simp [σ, h11'.symm, h21'.symm]
  have hσ_y2 : σ y₂ = x₂ := by simp [σ, h12'.symm, h22'.symm, hy.symm]
  refine solve_collapsed_of_sigma a b hcol σ fun t ht => ?_
  rw [hS'] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp only [hσ_x1, hσ_x2, hσ_y1, hσ_y2, hp1, hp2, hp3, hp4,
    hcx1, hcx2, hcy1, hcy2, hx₁, hx₂, hy₁, hy₂, hLx1_eq_Lx2, true_and, and_true]
  exacts [hsc_x1_bx1.trans hsc_bx1_by2, hsc_x2_bx2.trans hsc_bx2_by1,
    hsc_x1_y1.symm.trans hsc_x1_bx1, hsc_x2_y2.symm.trans hsc_x2_bx2]

private lemma dt_hcase_22 (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₂ →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hsc_x1_y1 : a.SameCycle x₁ y₁ := by rw [← hp1]; exact nextS_sameCycle hx₁
  have hsc_x2_y2 : a.SameCycle x₂ y₂ := by rw [← hp3]; exact nextS_sameCycle hx₂
  have hnot_ac : ¬ (a * (a⁻¹ * b⁻¹ * a * b)).SameCycle x₁ x₂ := by
    intro hsc
    have hmem := (ac_cyc a b [x₁, y₂] (by simp [h12']) (by simp)
      (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
      (by intro i; fin_cases i <;> simp [hcx1, hcy2, hp2, hp3]) x₁ (by simp)).2 x₂ hx₂ hsc
    simp [hx.symm, h22'] at hmem
  have hnot_b : ¬ a.SameCycle (b x₁) (b x₂) := not_sameCycle_b_of_not_sameCycle_ac a b hnot_ac
  have hbx1 : a.SameCycle x₁ (b x₁) ∨ a.SameCycle x₂ (b x₁) := by
    rcases hcol (b x₁) with ⟨s, hs, hsc⟩
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl hsc.symm
    · exact Or.inr hsc.symm
    · exact Or.inl (hsc_x1_y1.trans hsc.symm)
    · exact Or.inr (hsc_x2_y2.trans hsc.symm)
  have hbx2 : a.SameCycle x₁ (b x₂) ∨ a.SameCycle x₂ (b x₂) := by
    rcases hcol (b x₂) with ⟨s, hs, hsc⟩
    rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inl hsc.symm
    · exact Or.inr hsc.symm
    · exact Or.inl (hsc_x1_y1.trans hsc.symm)
    · exact Or.inr (hsc_x2_y2.trans hsc.symm)
  rcases hbx1 with h1 | h1 <;> rcases hbx2 with h2 | h2
  · exact absurd (h1.symm.trans h2) hnot_b
  · exact dt_hcase_22_sub a b hcol x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4 h1 h2
  · have hsc_bx1_by2 : a.SameCycle (b x₁) (b y₂) := by
      rw [← b_sameCycle_iff]
      have h1' := (ac_pow_eq_a_pow_c a b hx₁).2.1
      rw [hcx1, hp3] at h1'
      exact ⟨(arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ : ℤ), by simpa using h1'⟩
    have hsc_bx2_by1 : a.SameCycle (b x₂) (b y₁) := by
      rw [← b_sameCycle_iff]
      have h1' := (ac_pow_eq_a_pow_c a b hx₂).2.1
      rw [hcx2, hp1] at h1'
      exact ⟨(arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ : ℤ), by simpa using h1'⟩
    exact dt_hcase_22_sub a b hcol y₁ y₂ x₁ x₂ hy hx h11'.symm h21'.symm h12'.symm h22'.symm
      (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcy1 hcy2 hcx1 hcx2 hp2 hp1 hp4 hp3
      (hsc_x1_y1.symm.trans (h2.trans hsc_bx2_by1))
      (hsc_x2_y2.symm.trans (h1.trans hsc_bx1_by2))
  · exact absurd (h1.symm.trans h2) hnot_b

private lemma dt_hnot_id (a b : Equiv.Perm α)
    (u₁ u₂ v₁ v₂ : α) (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hc_supp : (a⁻¹ * b⁻¹ * a * b).support = {u₁, u₂, v₁, v₂})
    (hcu1 : (a⁻¹ * b⁻¹ * a * b) u₁ = u₂) (hcu2 : (a⁻¹ * b⁻¹ * a * b) u₂ = u₁)
    (hcv1 : (a⁻¹ * b⁻¹ * a * b) v₁ = v₂) (hcv2 : (a⁻¹ * b⁻¹ * a * b) v₂ = v₁)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ¬ (nextS a (a⁻¹ * b⁻¹ * a * b).support u₁ = u₁ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support u₂ = u₂ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support v₁ = v₁ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support v₂ = v₂) := by
  rintro ⟨hp1, hp2, hp3, hp4⟩
  have hu1 : u₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hu2 : u₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv1 : v₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv2 : v₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hLu1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support u₁ := (arcLen_spec (a := a) hu1).1
  have hLu2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support u₂ := (arcLen_spec (a := a) hu2).1
  have hLv1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support v₁ := (arcLen_spec (a := a) hv1).1
  have hLv2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support v₂ := (arcLen_spec (a := a) hv2).1
  have hc1 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [u₁] (by simp) (by simp) (by simpa using hu1)
    (by intro i; fin_cases i; simpa using hp1) u₁ (by simp)
  have hc2 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [u₂] (by simp) (by simp) (by simpa using hu2)
    (by intro i; fin_cases i; simpa using hp2) u₂ (by simp)
  have hc3 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [v₁] (by simp) (by simp) (by simpa using hv1)
    (by intro i; fin_cases i; simpa using hp3) v₁ (by simp)
  have hc4 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [v₂] (by simp) (by simp) (by simpa using hv2)
    (by intro i; fin_cases i; simpa using hp4) v₂ (by simp)
  have hacu := ac_orbit_card_eq_sum_arcLen a b [u₁, u₂] (by simp [hu]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcu1, hcu2, hp1, hp2]) u₁ (by simp)
  have hacv := ac_orbit_card_eq_sum_arcLen a b [v₁, v₂] (by simp [hv]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcv1, hcv2, hp3, hp4]) v₁ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcu1, hcu2, hcv1, hcv2] at hc1 hc2 hc3 hc4 hacu hacv
  rcases hcol (b u₁) with ⟨s1, hs1, hsc1⟩
  rcases hcol (b v₁) with ⟨s2, hs2, hsc2⟩
  have hEq1 := orbit_card_eq_of_sameCycle a hsc1
  have hEq2 := orbit_card_eq_of_sameCycle a hsc2
  rw [hc_supp] at hs1 hs2; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
  rcases hs1 with rfl | rfl | rfl | rfl <;> rcases hs2 with rfl | rfl | rfl | rfl <;> omega

private lemma dt_hnot_c (a b : Equiv.Perm α)
    (u₁ u₂ v₁ v₂ : α) (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (hc_supp : (a⁻¹ * b⁻¹ * a * b).support = {u₁, u₂, v₁, v₂})
    (hcu1 : (a⁻¹ * b⁻¹ * a * b) u₁ = u₂) (hcu2 : (a⁻¹ * b⁻¹ * a * b) u₂ = u₁)
    (hcv1 : (a⁻¹ * b⁻¹ * a * b) v₁ = v₂) (hcv2 : (a⁻¹ * b⁻¹ * a * b) v₂ = v₁)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ¬ (nextS a (a⁻¹ * b⁻¹ * a * b).support u₁ = u₂ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support u₂ = u₁ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support v₁ = v₂ ∧ nextS a (a⁻¹ * b⁻¹ * a * b).support v₂ = v₁) := by
  rintro ⟨hp1, hp2, hp3, hp4⟩
  have hu1 : u₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hu2 : u₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv1 : v₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv2 : v₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hLu1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support u₁ := (arcLen_spec (a := a) hu1).1
  have hLu2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support u₂ := (arcLen_spec (a := a) hu2).1
  have hLv1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support v₁ := (arcLen_spec (a := a) hv1).1
  have hLv2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support v₂ := (arcLen_spec (a := a) hv2).1
  have hcu := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [u₁, u₂] (by simp [hu]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp1, hp2])
  have hcv := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [v₁, v₂] (by simp [hv]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp3, hp4])
  have hcu1_o := hcu u₁ (by simp)
  have hcu2_o := hcu u₂ (by simp)
  have hcv1_o := hcv v₁ (by simp)
  have hcv2_o := hcv v₂ (by simp)
  have hacu1 := ac_orbit_card_eq_sum_arcLen a b [u₁] (by simp) (by simp) (by simpa using hu1)
    (by intro i; fin_cases i; simp [hcu1, hp2]) u₁ (by simp)
  have hacv1 := ac_orbit_card_eq_sum_arcLen a b [v₁] (by simp) (by simp) (by simpa using hv1)
    (by intro i; fin_cases i; simp [hcv1, hp4]) v₁ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcu1, hcv1] at hcu1_o hcu2_o hcv1_o hcv2_o hacu1 hacv1
  rcases hcol (b u₁) with ⟨s1, hs1, hsc1⟩
  rcases hcol (b v₁) with ⟨s2, hs2, hsc2⟩
  have hEq1 := orbit_card_eq_of_sameCycle a hsc1
  have hEq2 := orbit_card_eq_of_sameCycle a hsc2
  rw [hc_supp] at hs1 hs2; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
  rcases hs1 with rfl | rfl | rfl | rfl <;> rcases hs2 with rfl | rfl | rfl | rfl <;> omega

private lemma dt_hnot_112_cross (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = x₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₂ → False := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hLx1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := (arcLen_spec (a := a) hx₁).1
  have hLx2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := (arcLen_spec (a := a) hx₂).1
  have hLy1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ := (arcLen_spec (a := a) hy₁).1
  have hLy2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ := (arcLen_spec (a := a) hy₂).1
  have hcx1_o := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁] (by simp) (by simp) (by simpa using hx₁)
    (by intro i; fin_cases i; simpa using hp1) x₁ (by simp)
  have hcy1_o := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [y₁] (by simp) (by simp) (by simpa using hy₁)
    (by intro i; fin_cases i; simpa using hp2) y₁ (by simp)
  have hc2 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₂, y₂] (by simp [h22']) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp3, hp4])
  have hcx2_o := hc2 x₂ (by simp)
  have hcy2_o := hc2 y₂ (by simp)
  have hac4 := ac_orbit_card_eq_sum_arcLen a b [x₁, y₂, y₁, x₂]
    (by simp [h12', h11', hx, hy.symm, h22'.symm, h21'.symm]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hcx1, hcy2, hcy1, hcx2, hp1, hp2, hp3, hp4]) x₁ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx1, hcx2, hcy1, hcy2] at hcx1_o hcy1_o hcx2_o hcy2_o hac4
  rcases hcol (b x₁) with ⟨s, hs, hsc⟩
  have hEq := orbit_card_eq_of_sameCycle a hsc
  rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> omega

private lemma dt_hnot_4_adj (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = x₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support x₂ = y₁ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₁ = y₂ → nextS a (a⁻¹ * b⁻¹ * a * b).support y₂ = x₁ → False := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp2 hp3 hp4
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hLx1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₁ := (arcLen_spec (a := a) hx₁).1
  have hLx2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support x₂ := (arcLen_spec (a := a) hx₂).1
  have hLy1 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₁ := (arcLen_spec (a := a) hy₁).1
  have hLy2 : 0 < arcLen a (a⁻¹ * b⁻¹ * a * b).support y₂ := (arcLen_spec (a := a) hy₂).1
  have hc4 := orbit_card_eq_sum_arcLen_of_cycle a (a⁻¹ * b⁻¹ * a * b).support [x₁, x₂, y₁, y₂]
    (by simp [hx, h11', h12', h21', h22', hy]) (by simp)
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption)
    (by intro i; fin_cases i <;> simp [hp1, hp2, hp3, hp4])
  have hacx2 := ac_orbit_card_eq_sum_arcLen a b [x₂] (by simp) (by simp) (by simpa using hx₂)
    (by intro i; fin_cases i; simp [hcx2, hp1]) x₂ (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hcx2] at hacx2
  rcases hcol (b x₂) with ⟨s, hs, hsc⟩
  have hEq := orbit_card_eq_of_sameCycle a hsc
  rw [hS'] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  have hmem_l : s ∈ [x₁, x₂, y₁, y₂] := by rcases hs with rfl | rfl | rfl | rfl <;> simp
  have hbig := hc4 s hmem_l
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbig
  omega

private lemma dt_hbranch_cross (a b : Equiv.Perm α)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∀ (x₁ x₂ y₁ y₂ : α),
    x₁ ≠ x₂ → y₁ ≠ y₂ → x₁ ≠ y₁ → x₁ ≠ y₂ → x₂ ≠ y₁ → x₂ ≠ y₂ →
    (a⁻¹ * b⁻¹ * a * b).support = {x₁, x₂, y₁, y₂} →
    (a⁻¹ * b⁻¹ * a * b) x₁ = x₂ → (a⁻¹ * b⁻¹ * a * b) x₂ = x₁ → (a⁻¹ * b⁻¹ * a * b) y₁ = y₂ → (a⁻¹ * b⁻¹ * a * b) y₂ = y₁ →
    nextS a (a⁻¹ * b⁻¹ * a * b).support x₁ = y₁ →
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧ (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧ (∀ u, a.SameCycle u (z u)) := by
  intro x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1
  have hx₁ : x₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hx₂ : x₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₁ : y₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hy₂ : y₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hS']; simp
  have hpinj := nextS_injOn a (a⁻¹ * b⁻¹ * a * b).support
  have hpmem : ∀ t ∈ (a⁻¹ * b⁻¹ * a * b).support, nextS a (a⁻¹ * b⁻¹ * a * b).support t = x₁ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = x₂ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = y₁ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = y₂ := by
    intro t ht
    have h : nextS a (a⁻¹ * b⁻¹ * a * b).support t ∈ ({x₁, x₂, y₁, y₂} : Finset α) := by
      rw [← hS']; exact nextS_mem (a := a) ht
    simpa using h
  rcases hpmem x₂ hx₂ with hp2 | hp2 | hp2 | hp2
  · -- p x₁ = y₁, p x₂ = x₁; remaining values for (y₁, y₂) are {x₂, y₂}
    rcases hpmem y₁ hy₁ with hp3 | hp3 | hp3 | hp3
    · exact absurd (hpinj hx₂ hy₁ (by rw [hp2, hp3])) h21'
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · -- p = (y₂)(x₁, y₁, x₂)
        exact dt_hcase_13 a b hcol y₂ y₁ x₂ x₁ hy.symm hx.symm h22'.symm h12'.symm h21'.symm h11'.symm
          (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcy2 hcy1 hcx2 hcx1 hp4 hp3 hp2 hp1
    · exact absurd (hpinj hx₁ hy₁ (by rw [hp1, hp3])) h11'
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
      · -- p = (x₂, x₁, y₁, y₂) adjacent 4-cycle
        exact absurd (dt_hnot_4_adj a b hcol x₂ x₁ y₁ y₂ hx.symm hy h21' h22' h11' h12'
          (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcx2 hcx1 hcy1 hcy2 hp2 hp1 hp3 hp4) id
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
  · -- p x₁ = y₁, p x₂ = x₂; remaining values for (y₁, y₂) are {x₁, y₂}
    rcases hpmem y₁ hy₁ with hp3 | hp3 | hp3 | hp3
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · -- p = (x₂)(y₂)(x₁, y₁)
        exact absurd (dt_hnot_112_cross a b hcol x₂ x₁ y₂ y₁ hx.symm hy.symm h22' h21' h12' h11'
          (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcx2 hcx1 hcy2 hcy1 hp2 hp4 hp1 hp3) id
    · exact absurd (hpinj hx₂ hy₁ (by rw [hp2, hp3])) h21'
    · exact absurd (hpinj hx₁ hy₁ (by rw [hp1, hp3])) h11'
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · -- p = (x₂)(x₁, y₁, y₂)
        exact dt_hcase_13 a b hcol x₂ x₁ y₁ y₂ hx.symm hy h21' h22' h11' h12'
          (by rw [hS']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcx2 hcx1 hcy1 hcy2 hp2 hp1 hp3 hp4
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
  · exact absurd (hpinj hx₁ hx₂ (by rw [hp1, hp2])) hx
  · -- p x₁ = y₁, p x₂ = y₂; remaining values for (y₁, y₂) are {x₁, x₂}
    rcases hpmem y₁ hy₁ with hp3 | hp3 | hp3 | hp3
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
      · -- p = (x₁, y₁)(x₂, y₂)
        exact dt_hcase_22 a b hcol x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp3 hp2 hp4
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
    · rcases hpmem y₂ hy₂ with hp4 | hp4 | hp4 | hp4
      · -- p = (x₁, y₁, x₂, y₂) alternating 4-cycle!
        exact dt_hcase_4 a b hcol x₁ x₂ y₁ y₂ hx hy h11' h12' h21' h22' hS' hcx1 hcx2 hcy1 hcy2 hp1 hp3 hp2 hp4
      · exact absurd (hpinj hy₁ hy₂ (by rw [hp3, hp4])) hy
      · exact absurd (hpinj hx₁ hy₂ (by rw [hp1, hp4])) h12'
      · exact absurd (hpinj hx₂ hy₂ (by rw [hp2, hp4])) h22'
    · exact absurd (hpinj hx₁ hy₁ (by rw [hp1, hp3])) h11'
    · exact absurd (hpinj hx₂ hy₁ (by rw [hp2, hp3])) h21'

/-- Solve all collapsed cases where `c = a⁻¹ * b⁻¹ * a * b` is a double transposition `(u₁, u₂)(v₁, v₂)`. -/
private lemma solve_collapsed_double_trans (a b : Equiv.Perm α)
    (u₁ u₂ v₁ v₂ : α)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h11 : u₁ ≠ v₁) (h12 : u₁ ≠ v₂) (h21 : u₂ ≠ v₁) (h22 : u₂ ≠ v₂)
    (hc_supp : (a⁻¹ * b⁻¹ * a * b).support = {u₁, u₂, v₁, v₂})
    (hcu1 : (a⁻¹ * b⁻¹ * a * b) u₁ = u₂) (hcu2 : (a⁻¹ * b⁻¹ * a * b) u₂ = u₁)
    (hcv1 : (a⁻¹ * b⁻¹ * a * b) v₁ = v₂) (hcv2 : (a⁻¹ * b⁻¹ * a * b) v₂ = v₁)
    (hcol : ∀ u : α, ∃ s ∈ (a⁻¹ * b⁻¹ * a * b).support, a.SameCycle u s) :
    ∃ z : Equiv.Perm α,
      (∀ u, z (z u) = u) ∧
      (∀ u, z (a u) = a⁻¹ (z u)) ∧
      (∀ u, z (b u) = b⁻¹ (z u)) ∧
      (∀ u, a.SameCycle u (z u)) := by
  -- Now dispatch `p u₁`!
  have hu1 : u₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hu2 : u₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv1 : v₁ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hv2 : v₂ ∈ (a⁻¹ * b⁻¹ * a * b).support := by rw [hc_supp]; simp
  have hpinj := nextS_injOn a (a⁻¹ * b⁻¹ * a * b).support
  have hpmem : ∀ t ∈ (a⁻¹ * b⁻¹ * a * b).support, nextS a (a⁻¹ * b⁻¹ * a * b).support t = u₁ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = u₂ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = v₁ ∨ nextS a (a⁻¹ * b⁻¹ * a * b).support t = v₂ := by
    intro t ht
    have h : nextS a (a⁻¹ * b⁻¹ * a * b).support t ∈ ({u₁, u₂, v₁, v₂} : Finset α) := by
      rw [← hc_supp]; exact nextS_mem (a := a) ht
    simpa using h
  rcases hpmem u₁ hu1 with hp1 | hp1 | hp1 | hp1
  · -- p u₁ = u₁ (6 permutations on {u₂, v₁, v₂})
    rcases hpmem u₂ hu2 with hp2 | hp2 | hp2 | hp2
    · exact absurd (hpinj hu1 hu2 (by rw [hp1, hp2])) hu
    · -- p u₁ = u₁, p u₂ = u₂
      rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
      · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
      · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd ⟨hp1, hp2, hp3, hp4⟩ (dt_hnot_id a b u₁ u₂ v₁ v₂ hu hv hc_supp hcu1 hcu2 hcv1 hcv2 hcol)
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · -- p = (u₁)(u₂)(v₁, v₂)
          exact dt_hcase_112 a b hcol v₁ v₂ u₁ u₂ hv hu h11.symm h21.symm h12.symm h22.symm
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcv1 hcv2 hcu1 hcu2 hp3 hp4 hp1 hp2
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
    · -- p u₁ = u₁, p u₂ = v₁
      rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
      · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · -- p = (u₁)(v₂)(u₂, v₁)
          exact absurd (dt_hnot_112_cross a b hcol u₁ u₂ v₂ v₁ hu hv.symm h12 h11 h22 h21
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcu1 hcu2 hcv2 hcv1 hp1 hp4 hp2 hp3) id
      · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · -- p = (u₁)(u₂, v₁, v₂)
          exact dt_hcase_13 a b hcol u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22 hc_supp hcu1 hcu2 hcv1 hcv2 hp1 hp2 hp3 hp4
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
    · -- p u₁ = u₁, p u₂ = v₂
      rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
      · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
      · rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
        · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · -- p = (u₁)(v₁)(u₂, v₂)
          exact absurd (dt_hnot_112_cross a b hcol u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
            hc_supp hcu1 hcu2 hcv1 hcv2 hp1 hp3 hp2 hp4) id
        · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
        · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
        · -- p = (u₁)(u₂, v₂, v₁)
          exact dt_hcase_13 a b hcol u₁ u₂ v₂ v₁ hu hv.symm h12 h11 h22 h21
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcu1 hcu2 hcv2 hcv1 hp1 hp2 hp4 hp3
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
  · -- p u₁ = u₂ (6 permutations)
    rcases hpmem u₂ hu2 with hp2 | hp2 | hp2 | hp2
    · -- p u₁ = u₂, p u₂ = u₁
      rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
      · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · -- p = (v₁)(v₂)(u₁, u₂)
          exact dt_hcase_112 a b hcol u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22 hc_supp hcu1 hcu2 hcv1 hcv2 hp1 hp2 hp3 hp4
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd ⟨hp1, hp2, hp3, hp4⟩ (dt_hnot_c a b u₁ u₂ v₁ v₂ hu hv hc_supp hcu1 hcu2 hcv1 hcv2 hcol)
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
    · exact absurd (hpinj hu1 hu2 (by rw [hp1, hp2])) hu
    · -- p u₁ = u₂, p u₂ = v₁
      rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · -- p = (v₂)(u₁, u₂, v₁)
          exact dt_hcase_13 a b hcol v₂ v₁ u₁ u₂ hv.symm hu h12.symm h22.symm h11.symm h21.symm
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcv2 hcv1 hcu1 hcu2 hp4 hp3 hp1 hp2
      · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
      · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
        · -- p = (u₁, u₂, v₁, v₂) adjacent 4-cycle
          exact absurd (dt_hnot_4_adj a b hcol u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22 hc_supp hcu1 hcu2 hcv1 hcv2 hp1 hp2 hp3 hp4) id
        · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
        · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
    · -- p u₁ = u₂, p u₂ = v₂
      rcases hpmem v₂ hv2 with hp4 | hp4 | hp4 | hp4
      · rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
        · -- p = (v₁)(u₁, u₂, v₂)
          exact dt_hcase_13 a b hcol v₁ v₂ u₁ u₂ hv hu h11.symm h21.symm h12.symm h22.symm
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcv1 hcv2 hcu1 hcu2 hp3 hp4 hp1 hp2
        · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · exact absurd (hpinj hu1 hv2 (by rw [hp1, hp4])) h12
      · rcases hpmem v₁ hv1 with hp3 | hp3 | hp3 | hp3
        · -- p = (u₁, u₂, v₂, v₁) adjacent 4-cycle
          exact absurd (dt_hnot_4_adj a b hcol u₁ u₂ v₂ v₁ hu hv.symm h12 h11 h22 h21
            (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcu1 hcu2 hcv2 hcv1 hp1 hp2 hp4 hp3) id
        · exact absurd (hpinj hu1 hv1 (by rw [hp1, hp3])) h11
        · exact absurd (hpinj hv1 hv2 (by rw [hp3, hp4])) hv
        · exact absurd (hpinj hu2 hv1 (by rw [hp2, hp3])) h21
      · exact absurd (hpinj hu2 hv2 (by rw [hp2, hp4])) h22
  · exact dt_hbranch_cross a b hcol u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22 hc_supp hcu1 hcu2 hcv1 hcv2 hp1
  · exact dt_hbranch_cross a b hcol u₁ u₂ v₂ v₁ hu hv.symm h12 h11 h22 h21
      (by rw [hc_supp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcu1 hcu2 hcv2 hcv1 hp1

end Collapsed

/-! ### Section 5: Even-permutation classification (`|supp c| ≤ 4`) and main induction -/

private lemma comm_support_classification {α : Type*} [Fintype α] [DecidableEq α]
    (c : Equiv.Perm α) (hsign : Equiv.Perm.sign c = 1) (hcard : c.support.card ≤ 4) :
    c = 1 ∨
    (∃ x y w : α, x ≠ y ∧ y ≠ w ∧ w ≠ x ∧
      c.support = {x, y, w} ∧ c x = y ∧ c y = w ∧ c w = x) ∨
    (∃ u₁ u₂ v₁ v₂ : α, u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧
      c.support = {u₁, u₂, v₁, v₂} ∧ c u₁ = u₂ ∧ c u₂ = u₁ ∧ c v₁ = v₂ ∧ c v₂ = v₁) := by
  have hmem_c : ∀ x ∈ c.support, c x ∈ c.support ∧ c x ≠ x := by
    intro x hx
    rw [Equiv.Perm.mem_support] at hx
    refine ⟨?_, hx⟩
    rw [Equiv.Perm.mem_support]
    intro h; exact hx (c.injective h)
  have hne1 : c.support.card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
    have hmem : x ∈ c.support := by rw [hx]; simp
    have ⟨hcx_mem, hcx_ne⟩ := hmem_c x hmem
    rw [hx, Finset.mem_singleton] at hcx_mem
    exact hcx_ne hcx_mem
  have hne2 : c.support.card ≠ 2 := by
    intro h2
    rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hs⟩
    have hx : x ∈ c.support := by rw [hs]; simp
    have hy : y ∈ c.support := by rw [hs]; simp
    have ⟨hcx_mem, hcx_ne⟩ := hmem_c x hx
    have ⟨hcy_mem, hcy_ne⟩ := hmem_c y hy
    rw [hs] at hcx_mem hcy_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcx_mem hcy_mem
    have hcx : c x = y := hcx_mem.resolve_left hcx_ne
    have hcy : c y = x := hcy_mem.resolve_right hcy_ne
    have hceq : c = Equiv.swap x y := by
      ext t
      by_cases htx : t = x
      · subst htx; simp [hcx]
      · by_cases hty : t = y
        · subst hty; simp [hcy]
        · have ht : t ∉ c.support := by rw [hs]; simp [htx, hty]
          rw [Equiv.Perm.mem_support, not_not] at ht
          rw [ht, Equiv.swap_apply_of_ne_of_ne htx hty]
    rw [hceq, Equiv.Perm.sign_swap hxy] at hsign
    exact absurd hsign (by decide)
  have hcases : c.support.card = 0 ∨ c.support.card = 3 ∨ c.support.card = 4 := by omega
  rcases hcases with h0 | h3 | h4
  · left
    exact Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)
  · right; left
    rcases Finset.card_eq_three.mp h3 with ⟨x, y, w, hxy, hxw, hyw, hs⟩
    have hx : x ∈ c.support := by rw [hs]; simp
    have hy : y ∈ c.support := by rw [hs]; simp
    have hw : w ∈ c.support := by rw [hs]; simp
    have ⟨hcx_mem, hcx_ne⟩ := hmem_c x hx
    have ⟨hcy_mem, hcy_ne⟩ := hmem_c y hy
    have ⟨hcw_mem, hcw_ne⟩ := hmem_c w hw
    rw [hs] at hcx_mem hcy_mem hcw_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcx_mem hcy_mem hcw_mem
    rcases hcx_mem with hcx | hcx | hcx
    · exact absurd hcx hcx_ne
    · -- c x = y
      have hcy : c y = w := by
        rcases hcy_mem with h1 | h1 | h1
        · -- c y = x forces c w = w
          rcases hcw_mem with h2 | h2 | h2
          · exact absurd (c.injective (h2.trans h1.symm)) hyw.symm
          · exact absurd (c.injective (h2.trans hcx.symm)) hxw.symm
          · exact absurd h2 hcw_ne
        · exact absurd h1 hcy_ne
        · exact h1
      have hcw : c w = x := by
        rcases hcw_mem with h2 | h2 | h2
        · exact h2
        · exact absurd (c.injective (h2.trans hcx.symm)) hxw.symm
        · exact absurd h2 hcw_ne
      exact ⟨x, y, w, hxy, hyw, hxw.symm, hs, hcx, hcy, hcw⟩
    · -- c x = w
      have hcw : c w = y := by
        rcases hcw_mem with h1 | h1 | h1
        · rcases hcy_mem with h2 | h2 | h2
          · exact absurd (c.injective (h2.trans h1.symm)) hyw
          · exact absurd h2 hcy_ne
          · exact absurd (c.injective (h2.trans hcx.symm)) hxy.symm
        · exact h1
        · exact absurd h1 hcw_ne
      have hcy : c y = x := by
        rcases hcy_mem with h2 | h2 | h2
        · exact h2
        · exact absurd h2 hcy_ne
        · exact absurd (c.injective (h2.trans hcx.symm)) hxy.symm
      exact ⟨x, w, y, hxw, hyw.symm, hxy.symm, by rw [hs]; ext t; simp; tauto, hcx, hcw, hcy⟩
  · right; right
    have hne : c.support.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨u₁, hu1⟩
    set u₂ := c u₁
    have ⟨hu2, hu⟩ := hmem_c u₁ hu1
    have hu' : u₁ ≠ u₂ := hu.symm
    have hcard_rem : ((c.support.erase u₁).erase u₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu, hu2⟩),
        Finset.card_erase_of_mem hu1, h4]
    rcases Finset.card_eq_two.mp hcard_rem with ⟨v₁, v₂, hv, hrem⟩
    have hv1_rem : v₁ ∈ (c.support.erase u₁).erase u₂ := by rw [hrem]; simp
    have hv2_rem : v₂ ∈ (c.support.erase u₁).erase u₂ := by rw [hrem]; simp
    simp only [Finset.mem_erase] at hv1_rem hv2_rem
    have h11 : u₁ ≠ v₁ := hv1_rem.2.1.symm
    have h12 : u₁ ≠ v₂ := hv2_rem.2.1.symm
    have h21 : u₂ ≠ v₁ := hv1_rem.1.symm
    have h22 : u₂ ≠ v₂ := hv2_rem.1.symm
    have hv1 : v₁ ∈ c.support := hv1_rem.2.2
    have hv2 : v₂ ∈ c.support := hv2_rem.2.2
    have hsupp : c.support = {u₁, u₂, v₁, v₂} := by
      ext t
      constructor
      · intro ht
        by_cases h1 : t = u₁
        · simp [h1]
        · by_cases h2 : t = u₂
          · simp [h2]
          · have htr : t ∈ (c.support.erase u₁).erase u₂ := by simp [h1, h2, ht]
            rw [hrem] at htr
            simp only [Finset.mem_insert, Finset.mem_singleton] at htr ⊢
            tauto
      · intro ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
    have hno_4cycle : ∀ (y₁ y₂ : α), y₁ ≠ y₂ → u₁ ≠ y₁ → u₁ ≠ y₂ → u₂ ≠ y₁ → u₂ ≠ y₂ →
        c.support = {u₁, u₂, y₁, y₂} → c u₂ = y₁ → False := by
      intro y₁ y₂ hy h11' h12' h21' h22' hs' hcu2
      have hy1 : y₁ ∈ c.support := by rw [hs']; simp
      have hy2 : y₂ ∈ c.support := by rw [hs']; simp
      have ⟨hcy1_mem, hcy1_ne⟩ := hmem_c y₁ hy1
      have ⟨hcy2_mem, hcy2_ne⟩ := hmem_c y₂ hy2
      rw [hs'] at hcy1_mem hcy2_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcy1_mem hcy2_mem
      have hcy1_ne_u2 : c y₁ ≠ u₂ := fun h => h11'.symm (c.injective h)
      have hcy2_ne_u2 : c y₂ ≠ u₂ := fun h => h12'.symm (c.injective h)
      have hcy2_ne_y1 : c y₂ ≠ y₁ := fun h => h22'.symm (c.injective (h.trans hcu2.symm))
      have hcy2 : c y₂ = u₁ := by
        rcases hcy2_mem with h | h | h | h
        · exact h
        · exact absurd h hcy2_ne_u2
        · exact absurd h hcy2_ne_y1
        · exact absurd h hcy2_ne
      have hcy1 : c y₁ = y₂ := by
        rcases hcy1_mem with h | h | h | h
        · exact absurd (c.injective (h.trans hcy2.symm)) hy
        · exact absurd h hcy1_ne_u2
        · exact absurd h hcy1_ne
        · exact h
      have hceq : c = Equiv.swap u₁ y₂ * Equiv.swap u₁ y₁ * Equiv.swap u₁ u₂ := by
        ext t
        by_cases ht1 : t = u₁
        · rw [ht1]
          change u₂ = (Equiv.swap u₁ y₂) ((Equiv.swap u₁ y₁) ((Equiv.swap u₁ u₂) u₁))
          simp [Equiv.swap_apply_of_ne_of_ne hu'.symm h21',
            Equiv.swap_apply_of_ne_of_ne hu'.symm h22']
        · by_cases ht2 : t = u₂
          · rw [ht2]
            change c u₂ = (Equiv.swap u₁ y₂) ((Equiv.swap u₁ y₁) ((Equiv.swap u₁ u₂) u₂))
            simp [hcu2, Equiv.swap_apply_of_ne_of_ne h11'.symm hy]
          · by_cases ht3 : t = y₁
            · rw [ht3]
              change c y₁ = (Equiv.swap u₁ y₂) ((Equiv.swap u₁ y₁) ((Equiv.swap u₁ u₂) y₁))
              simp [hcy1, Equiv.swap_apply_of_ne_of_ne h11'.symm h21'.symm]
            · by_cases ht4 : t = y₂
              · rw [ht4]
                change c y₂ = (Equiv.swap u₁ y₂) ((Equiv.swap u₁ y₁) ((Equiv.swap u₁ u₂) y₂))
                simp [hcy2, Equiv.swap_apply_of_ne_of_ne h12'.symm h22'.symm,
                  Equiv.swap_apply_of_ne_of_ne h12'.symm hy.symm]
              · have ht : t ∉ c.support := by rw [hs']; simp [ht1, ht2, ht3, ht4]
                rw [Equiv.Perm.mem_support, not_not] at ht
                simp [ht, Equiv.swap_apply_of_ne_of_ne ht1 ht2,
                  Equiv.swap_apply_of_ne_of_ne ht1 ht3, Equiv.swap_apply_of_ne_of_ne ht1 ht4]
      rw [hceq, map_mul, map_mul, Equiv.Perm.sign_swap h12', Equiv.Perm.sign_swap h11',
        Equiv.Perm.sign_swap hu'] at hsign
      exact absurd hsign (by decide)
    have ⟨hcu2_mem, hcu2_ne⟩ := hmem_c u₂ hu2
    rw [hsupp] at hcu2_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcu2_mem
    rcases hcu2_mem with hcu2 | hcu2 | hcu2 | hcu2
    · -- c u₂ = u₁, so c must swap v₁ and v₂!
      have ⟨hcv1_mem, hcv1_ne⟩ := hmem_c v₁ hv1
      have ⟨hcv2_mem, hcv2_ne⟩ := hmem_c v₂ hv2
      rw [hsupp] at hcv1_mem hcv2_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcv1_mem hcv2_mem
      have hcv1 : c v₁ = v₂ := by
        rcases hcv1_mem with h | h | h | h
        · exact absurd (c.injective (h.trans hcu2.symm)) h21.symm
        · exact absurd (c.injective h) h11.symm
        · exact absurd h hcv1_ne
        · exact h
      have hcv2 : c v₂ = v₁ := by
        rcases hcv2_mem with h | h | h | h
        · exact absurd (c.injective (h.trans hcu2.symm)) h22.symm
        · exact absurd (c.injective h) h12.symm
        · exact h
        · exact absurd h hcv2_ne
      exact ⟨u₁, u₂, v₁, v₂, hu', hv, h11, h12, h21, h22, hsupp, rfl, hcu2, hcv1, hcv2⟩
    · exact absurd hcu2 hcu2_ne
    · exact absurd (hno_4cycle v₁ v₂ hv h11 h12 h21 h22 hsupp hcu2) id
    · exact absurd (hno_4cycle v₂ v₁ hv.symm h12 h11 h22 h21
        (by rw [hsupp]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩) hcu2) id

/-- Main theorem for arbitrary finite types, proved by strong induction on `Fintype.card α`. -/
private lemma solve_finite_aux :
    ∀ (N : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = N →
      ∀ (a b : Equiv.Perm α), (a⁻¹ * b⁻¹ * a * b).support.card ≤ 4 →
        ∃ z : Equiv.Perm α, z⁻¹ * a * z = a⁻¹ ∧ z⁻¹ * b * z = b⁻¹ := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro α _ _ hcard a b hsupp_card
    by_cases hemp : IsEmpty α
    · refine ⟨1, ?_, ?_⟩
      · ext x; exact isEmptyElim x
      · ext x; exact isEmptyElim x
    · have : Nonempty α := not_isEmpty_iff.mp hemp
      obtain ⟨x₀⟩ := ‹Nonempty α›
      let G := Subgroup.closure ({a, b} : Set (Equiv.Perm α))
      let O : α → Prop := fun x => ∃ g ∈ G, g x₀ = x
      by_cases hall : ∀ x : α, O x
      · -- Transitive action of `⟨a, b⟩` on `α`
        have htrans : ∀ x y : α, ∃ g ∈ G, g x = y := by
          intro x y
          rcases hall x with ⟨g₁, hg₁, rfl⟩
          rcases hall y with ⟨g₂, hg₂, rfl⟩
          refine ⟨g₂ * g₁⁻¹, G.mul_mem hg₂ (G.inv_mem hg₁), ?_⟩
          simp
        by_cases hc1 : a⁻¹ * b⁻¹ * a * b = 1
        · exact solve_commuting a b hc1 htrans
        · have hS : (a⁻¹ * b⁻¹ * a * b).support.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro h
            exact hc1 (Equiv.Perm.support_eq_empty_iff.mp h)
          refine cylinder_collapse_lift a b hS htrans ?_
          intro a₀ b₀ _ _ hcol₀ hcard₀
          set c₀ := a₀⁻¹ * b₀⁻¹ * a₀ * b₀
          have hsign₀ : Equiv.Perm.sign c₀ = 1 := by
            dsimp only [c₀]
            simp only [map_mul, map_inv]
            rw [mul_comm (Equiv.Perm.sign a₀)⁻¹]
            group
          have hcard₀_le : c₀.support.card ≤ 4 := by omega
          rcases comm_support_classification c₀ hsign₀ hcard₀_le with h1 | h3 | h4
          · exfalso
            have h0 : c₀.support.card = 0 := by rw [Equiv.Perm.support_eq_empty_iff.mpr h1]; simp
            have hpos : 0 < (a⁻¹ * b⁻¹ * a * b).support.card := Finset.card_pos.mpr hS
            omega
          · rcases h3 with ⟨x, y, w, hxy, hyw, hwx, hs, hcx, hcy, hcw⟩
            exact solve_collapsed_three_cycle a₀ b₀ x y w hxy hyw hwx hs hcx hcy hcw hcol₀
          · rcases h4 with ⟨u₁, u₂, v₁, v₂, hu, hv, h11, h12, h21, h22, hs, hcu1, hcu2, hcv1, hcv2⟩
            exact solve_collapsed_double_trans a₀ b₀ u₁ u₂ v₁ v₂ hu hv h11 h12 h21 h22
              hs hcu1 hcu2 hcv1 hcv2 hcol₀
      · -- Intransitive action: split `α` into `O` and `¬ O`, both strictly smaller!
        push Not at hall
        rcases hall with ⟨y₀, hy₀⟩
        have hO_x0 : O x₀ := ⟨1, G.one_mem, rfl⟩
        have hmem_a : a ∈ G := Subgroup.subset_closure (by simp)
        have hmem_b : b ∈ G := Subgroup.subset_closure (by simp)
        have hO_perm : ∀ g ∈ G, ∀ x : α, O (g x) ↔ O x := by
          intro g hg x
          constructor
          · rintro ⟨h, hh, hEq⟩
            refine ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, ?_⟩
            change g⁻¹ (h x₀) = x; rw [hEq, perm_inv_apply]
          · rintro ⟨h, hh, rfl⟩
            exact ⟨g * h, G.mul_mem hg hh, rfl⟩
        have hO_a : ∀ x : α, O (a x) ↔ O x := hO_perm a hmem_a
        have hO_b : ∀ x : α, O (b x) ↔ O x := hO_perm b hmem_b
        let α₁ := {x : α // O x}
        let α₂ := {x : α // ¬ O x}
        let a₁ : Equiv.Perm α₁ :=
          { toFun := fun x => ⟨a x.1, (hO_a x.1).mpr x.2⟩
            invFun := fun x => ⟨a⁻¹ x.1, (hO_a (a⁻¹ x.1)).mp (by simpa using x.2)⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        let b₁ : Equiv.Perm α₁ :=
          { toFun := fun x => ⟨b x.1, (hO_b x.1).mpr x.2⟩
            invFun := fun x => ⟨b⁻¹ x.1, (hO_b (b⁻¹ x.1)).mp (by simpa using x.2)⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        let a₂ : Equiv.Perm α₂ :=
          { toFun := fun x => ⟨a x.1, mt (hO_a x.1).mp x.2⟩
            invFun := fun x => ⟨a⁻¹ x.1, mt (hO_a (a⁻¹ x.1)).mpr (by simpa using x.2)⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        let b₂ : Equiv.Perm α₂ :=
          { toFun := fun x => ⟨b x.1, mt (hO_b x.1).mp x.2⟩
            invFun := fun x => ⟨b⁻¹ x.1, mt (hO_b (b⁻¹ x.1)).mpr (by simpa using x.2)⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        have hcard_sum : Fintype.card α₁ + Fintype.card α₂ = N := by
          have h1 := Fintype.card_subtype_compl O
          have h2 := Fintype.card_subtype_le O
          dsimp only [α₁, α₂]
          omega
        have hpos1 : 0 < Fintype.card α₁ := Fintype.card_pos_iff.mpr ⟨⟨x₀, hO_x0⟩⟩
        have hpos2 : 0 < Fintype.card α₂ := Fintype.card_pos_iff.mpr ⟨⟨y₀, hy₀⟩⟩
        have hc1_card : (a₁⁻¹ * b₁⁻¹ * a₁ * b₁).support.card ≤ 4 := by
          have hsub : (a₁⁻¹ * b₁⁻¹ * a₁ * b₁).support.image Subtype.val ⊆
              (a⁻¹ * b⁻¹ * a * b).support := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            rw [Equiv.Perm.mem_support] at ht ⊢
            intro h
            exact ht (Subtype.ext h)
          calc (a₁⁻¹ * b₁⁻¹ * a₁ * b₁).support.card
              = ((a₁⁻¹ * b₁⁻¹ * a₁ * b₁).support.image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (a⁻¹ * b⁻¹ * a * b).support.card := Finset.card_le_card hsub
            _ ≤ 4 := hsupp_card
        have hc2_card : (a₂⁻¹ * b₂⁻¹ * a₂ * b₂).support.card ≤ 4 := by
          have hsub : (a₂⁻¹ * b₂⁻¹ * a₂ * b₂).support.image Subtype.val ⊆
              (a⁻¹ * b⁻¹ * a * b).support := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
            rw [Equiv.Perm.mem_support] at ht ⊢
            intro h
            exact ht (Subtype.ext h)
          calc (a₂⁻¹ * b₂⁻¹ * a₂ * b₂).support.card
              = ((a₂⁻¹ * b₂⁻¹ * a₂ * b₂).support.image Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (a⁻¹ * b⁻¹ * a * b).support.card := Finset.card_le_card hsub
            _ ≤ 4 := hsupp_card
        rcases ih (Fintype.card α₁) (by omega) rfl a₁ b₁ hc1_card with ⟨z₁, hz1a, hz1b⟩
        rcases ih (Fintype.card α₂) (by omega) rfl a₂ b₂ hc2_card with ⟨z₂, hz2a, hz2b⟩
        rw [inv_conj_iff] at hz1a hz1b hz2a hz2b
        let z : Equiv.Perm α :=
          { toFun := fun x => if h : O x then (z₁ ⟨x, h⟩).1 else (z₂ ⟨x, h⟩).1
            invFun := fun x => if h : O x then (z₁⁻¹ ⟨x, h⟩).1 else (z₂⁻¹ ⟨x, h⟩).1
            left_inv := fun x => by
              by_cases h : O x
              · simp [h, (z₁ ⟨x, h⟩).2]
              · simp [h, (z₂ ⟨x, h⟩).2]
            right_inv := fun x => by
              by_cases h : O x
              · simp [h, (z₁.symm ⟨x, h⟩).2]
              · simp [h, (z₂.symm ⟨x, h⟩).2] }
        refine ⟨z, ?_, ?_⟩
        · rw [inv_conj_iff]
          intro x
          by_cases h : O x
          · have ha : O (a x) := (hO_a x).mpr h
            have h1 := congrArg Subtype.val (hz1a ⟨x, h⟩)
            simpa [z, h, ha, a₁] using h1
          · have ha : ¬ O (a x) := mt (hO_a x).mp h
            have h1 := congrArg Subtype.val (hz2a ⟨x, h⟩)
            simpa [z, h, ha, a₂] using h1
        · rw [inv_conj_iff]
          intro x
          by_cases h : O x
          · have hb : O (b x) := (hO_b x).mpr h
            have h1 := congrArg Subtype.val (hz1b ⟨x, h⟩)
            simpa [z, h, hb, b₁] using h1
          · have hb : ¬ O (b x) := mt (hO_b x).mp h
            have h1 := congrArg Subtype.val (hz2b ⟨x, h⟩)
            simpa [z, h, hb, b₂] using h1

theorem main :
    ∀ (n : ℕ) (a b : Equiv.Perm (Fin n)), (a⁻¹ * b⁻¹ * a * b).support.card ≤ 4 →
      ∃ z : Equiv.Perm (Fin n), z⁻¹ * a * z = a⁻¹ ∧ z⁻¹ * b * z = b⁻¹ :=
  fun n a b hc => solve_finite_aux n (Fintype.card_fin n) a b hc

end MO267191

theorem OMA.solution : type_of% @OMA.S_mo_267191.main := MO267191.main
