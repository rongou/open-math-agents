import OMAStatements.S_mo_144220
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Proof of `mo-144220`

Purely combinatorial van Kampen / combinatorial-map proof of exact-`k` conjugator length bound
in finite group presentations.
-/

open scoped Classical

namespace OMA.P_mo_144220

open OMA.S_mo_144220

/-! ## Section 1: Permutation cycle-counting and `spliceOut` helpers -/

section PermCycles

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma perm_apply_inv {β : Type*} (p : Equiv.Perm β) (x : β) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

/-- The orbit (cycle) of `x` under `p` as a `Finset`. -/
noncomputable def orbit (p : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter (fun y => p.SameCycle x y)

/-- Number of cycles (orbits, including fixed points) of `p`. -/
noncomputable def numCycles (p : Equiv.Perm α) : ℕ :=
  (Finset.univ.image (orbit p)).card

lemma mem_orbit {p : Equiv.Perm α} {x y : α} : y ∈ orbit p x ↔ p.SameCycle x y := by
  simp [orbit]

lemma self_mem_orbit (p : Equiv.Perm α) (x : α) : x ∈ orbit p x :=
  mem_orbit.mpr (Equiv.Perm.SameCycle.refl p x)

lemma orbit_eq_iff {p : Equiv.Perm α} {x y : α} :
    orbit p x = orbit p y ↔ p.SameCycle x y := by
  constructor
  · intro h
    have hx : x ∈ orbit p y := h ▸ self_mem_orbit p x
    exact (mem_orbit.mp hx).symm
  · intro h
    ext z
    simp only [mem_orbit]
    exact ⟨fun hxz => h.symm.trans hxz, fun hyz => h.trans hyz⟩

lemma orbit_disjoint_of_not_sameCycle {p : Equiv.Perm α} {x y : α}
    (h : ¬ p.SameCycle x y) : Disjoint (orbit p x) (orbit p y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h ((mem_orbit.mp hzx).trans (mem_orbit.mp hzy).symm)

lemma orbit_apply (p : Equiv.Perm α) (x : α) : orbit p (p x) = orbit p x := by
  rw [orbit_eq_iff]
  exact ⟨-1, by simp⟩

omit [DecidableEq α] in
lemma sameCycle_iff_exists_nat (p : Equiv.Perm α) {x y : α} :
    p.SameCycle x y ↔ ∃ n : ℕ, (p ^ n) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    let d : ℕ := orderOf p
    have hd : 0 < d := orderOf_pos p
    have hpow : p ^ (d : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    have hmod : p ^ k = p ^ (k % (d : ℤ)) := by
      have hm := Int.emod_add_mul_ediv k (d : ℤ)
      conv_lhs => rw [← hm, zpow_add, zpow_mul, hpow, one_zpow, mul_one]
    have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd))
    refine ⟨(k % (d : ℤ)).toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn, ← hmod]
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp⟩

lemma numCycles_conj (p q : Equiv.Perm α) : numCycles (q * p * q⁻¹) = numCycles p := by
  unfold numCycles
  have h_orb : ∀ x, orbit (q * p * q⁻¹) x = (orbit p (q⁻¹ x)).image q := by
    intro x
    ext y
    simp only [mem_orbit, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨q⁻¹ y, ⟨k, ?_⟩, by simp⟩
      have h1 : (q * p * q⁻¹) ^ k = q * p ^ k * q⁻¹ := conj_zpow
      rw [h1] at hk
      change q ((p ^ k) (q⁻¹ x)) = y at hk
      simpa using congrArg (⇑q⁻¹) hk
    · rintro ⟨z, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      have h1 : (q * p * q⁻¹) ^ k = q * p ^ k * q⁻¹ := conj_zpow
      rw [h1]
      change q ((p ^ k) (q⁻¹ x)) = q z
      rw [hk]
  have himg : Finset.univ.image (orbit (q * p * q⁻¹)) =
      (Finset.univ.image (orbit p)).image (Finset.image q) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨orbit p (q⁻¹ x), ⟨q⁻¹ x, rfl⟩, (h_orb x).symm⟩
    · rintro ⟨T, ⟨z, rfl⟩, rfl⟩
      refine ⟨q z, ?_⟩
      rw [h_orb]
      simp
  rw [himg, Finset.card_image_of_injective]
  intro A B hAB
  ext z
  have := Finset.ext_iff.mp hAB (q z)
  simpa [Finset.mem_image] using this

lemma numCycles_equiv {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (p : Equiv.Perm α) :
    numCycles (e.permCongr p) = numCycles p := by
  unfold numCycles
  have hinv_congr : ∀ y : β, (e.permCongr p)⁻¹ y = e (p⁻¹ (e.symm y)) := by
    intro y
    apply (e.permCongr p).injective
    simp [Equiv.permCongr_apply]
  have hzpow : ∀ (k : ℤ) (y : β), ((e.permCongr p) ^ k) y = e ((p ^ k) (e.symm y)) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      simp [Equiv.permCongr_apply]
    | pred n ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        hinv_congr, ih, Equiv.symm_apply_apply]
  have h_orb : ∀ y : β, orbit (e.permCongr p) y = (orbit p (e.symm y)).image e := by
    intro y
    ext z
    simp only [mem_orbit, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm z, ⟨k, ?_⟩, by simp⟩
      rw [hzpow] at hk
      exact e.injective (by simpa using hk)
    · rintro ⟨w, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      rw [hzpow, hk]
  have himg : Finset.univ.image (orbit (e.permCongr p)) =
      (Finset.univ.image (orbit p)).image (Finset.image e) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨orbit p (e.symm y), ⟨e.symm y, rfl⟩, (h_orb y).symm⟩
    · rintro ⟨T, ⟨x, rfl⟩, rfl⟩
      refine ⟨e x, ?_⟩
      rw [h_orb, Equiv.symm_apply_apply]
  rw [himg, Finset.card_image_of_injective]
  intro A B hAB
  ext x
  have := Finset.ext_iff.mp hAB (e x)
  simpa [Finset.mem_image] using this

lemma card_eq_sum_orbit_card (p : Equiv.Perm α) :
    Fintype.card α = ∑ C ∈ Finset.univ.image (orbit p), C.card := by
  have hbiUnion : (Finset.univ.image (orbit p)).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbit p x, ⟨x, rfl⟩, self_mem_orbit p x⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.image (orbit p)) : Set (Finset α)) id := by
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨x, rfl⟩
    rcases hB with ⟨y, rfl⟩
    apply orbit_disjoint_of_not_sameCycle
    intro hxy
    exact hAB (orbit_eq_iff.mpr hxy)
  have := Finset.card_biUnion hdisj
  rw [hbiUnion, Finset.card_univ] at this
  exact this

lemma exists_fixed_of_card_lt_two_mul_numCycles (p : Equiv.Perm α)
    (h : Fintype.card α < 2 * numCycles p) : ∃ x : α, p x = x := by
  by_contra hall
  push Not at hall
  have hge : ∀ C ∈ Finset.univ.image (orbit p), 2 ≤ C.card := by
    intro C hC
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨x, rfl⟩
    have hx : x ∈ orbit p x := self_mem_orbit p x
    have hpx : p x ∈ orbit p x := mem_orbit.mpr ⟨1, by simp⟩
    have hne : p x ≠ x := hall x
    exact Finset.one_lt_card.mpr ⟨p x, hpx, x, hx, hne⟩
  have hsum : ∑ C ∈ Finset.univ.image (orbit p), 2 ≤
      ∑ C ∈ Finset.univ.image (orbit p), C.card := Finset.sum_le_sum hge
  rw [Finset.sum_const, smul_eq_mul, ← card_eq_sum_orbit_card p] at hsum
  unfold numCycles at h
  omega

/-- Helper: reduce `(p ^ n) x` modulo a period `m` with `(p ^ m) x = x`. -/
lemma perm_pow_mod (p : Equiv.Perm α) (x : α) (m : ℕ) (hm : (p ^ m) x = x) (n : ℕ) :
    (p ^ n) x = (p ^ (n % m)) x := by
  have hfix : ∀ t : ℕ, ((p ^ m) ^ t) x = x := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht => rw [pow_succ', Equiv.Perm.mul_apply, iht, hm]
  have hdiv : n % m + m * (n / m) = n := by
    have := Nat.div_add_mod n m; omega
  conv_lhs => rw [← hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]

/-- Key swap lemma: multiplying by `swap x y` merges two orbits when `¬ SameCycle p x y`. -/
lemma sameCycle_mul_swap_of_not_sameCycle (p : Equiv.Perm α) {x y : α}
    (hxy : ¬ p.SameCycle x y) :
    let q := p * Equiv.swap x y
    (∀ z, ¬ p.SameCycle x z → ¬ p.SameCycle y z → orbit q z = orbit p z) ∧
    orbit q x = orbit p x ∪ orbit p y := by
  intro q
  have hq_nat : ∀ n : ℕ, ∀ z : α,
      (∀ i < n, (p ^ i) z ≠ x ∧ (p ^ i) z ≠ y) → (q ^ n) z = (p ^ n) z := by
    intro n
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have h0 := hz 0 (Nat.zero_lt_succ n)
      simp only [pow_zero, Equiv.Perm.one_apply] at h0
      have hqz : q z = p z := by
        change p (Equiv.swap x y z) = p z
        rw [Equiv.swap_apply_of_ne_of_ne h0.1 h0.2]
      rw [show p ((Equiv.swap x y) z) = p z from hqz]
      apply ih (p z)
      intro i hi
      have hi' := hz (i + 1) (Nat.succ_lt_succ hi)
      rw [pow_succ, Equiv.Perm.mul_apply] at hi'
      exact hi'
  have hq_out : ∀ z, ¬ p.SameCycle x z → ¬ p.SameCycle y z → orbit q z = orbit p z := by
    intro z hxz hyz
    have hpow : ∀ n : ℕ, (q ^ n) z = (p ^ n) z := by
      intro n
      apply hq_nat n z
      intro i _
      constructor
      · intro heq; exact hxz ((sameCycle_iff_exists_nat p).mpr ⟨i, heq⟩).symm
      · intro heq; exact hyz ((sameCycle_iff_exists_nat p).mpr ⟨i, heq⟩).symm
    ext w
    simp only [mem_orbit, sameCycle_iff_exists_nat]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, by rwa [hpow n] at hn⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rwa [hpow n]⟩
  have hfin_pow : ∀ (r : Equiv.Perm α) (a : α), ∃ n > 0, (r ^ n) a = a := by
    intro r a
    exact ⟨orderOf r, orderOf_pos r, by rw [pow_orderOf_eq_one]; rfl⟩
  have hmem_qx : ∀ z ∈ orbit p x ∪ orbit p y, q.SameCycle x z := by
    have hreach_y : ∀ k : ℕ, (∀ i, 1 ≤ i → i < k → (p ^ i) y ≠ y) →
        1 ≤ k → q.SameCycle x ((p ^ k) y) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hmin _
        cases k with
        | zero =>
          refine ⟨1, ?_⟩
          change p (Equiv.swap x y x) = p y
          rw [Equiv.swap_apply_left]
        | succ k =>
          have hprev : q.SameCycle x ((p ^ (k + 1)) y) :=
            ih (fun i hi1 hik => hmin i hi1 (Nat.lt_succ_of_lt hik)) (Nat.succ_pos k)
          have hne_y : (p ^ (k + 1)) y ≠ y := hmin (k + 1) (Nat.succ_pos k) (Nat.lt_succ_self _)
          have hne_x : (p ^ (k + 1)) y ≠ x := by
            intro heq
            exact hxy ((sameCycle_iff_exists_nat p).mpr ⟨k + 1, heq⟩).symm
          have hstep : q ((p ^ (k + 1)) y) = (p ^ (k + 2)) y := by
            have hq_eq : q ((p ^ (k + 1)) y) = p ((p ^ (k + 1)) y) := by
              change p (Equiv.swap x y ((p ^ (k + 1)) y)) = p ((p ^ (k + 1)) y)
              rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
            rw [hq_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
          exact hprev.trans ⟨1, by simpa using hstep⟩
    have hreach_x : ∀ k : ℕ, (∀ i, 1 ≤ i → i < k → (p ^ i) x ≠ x) →
        1 ≤ k → q.SameCycle y ((p ^ k) x) := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k ih =>
        intro hmin _
        cases k with
        | zero =>
          refine ⟨1, ?_⟩
          change p (Equiv.swap x y y) = p x
          rw [Equiv.swap_apply_right]
        | succ k =>
          have hprev : q.SameCycle y ((p ^ (k + 1)) x) :=
            ih (fun i hi1 hik => hmin i hi1 (Nat.lt_succ_of_lt hik)) (Nat.succ_pos k)
          have hne_x : (p ^ (k + 1)) x ≠ x := hmin (k + 1) (Nat.succ_pos k) (Nat.lt_succ_self _)
          have hne_y : (p ^ (k + 1)) x ≠ y := by
            intro heq
            exact hxy ((sameCycle_iff_exists_nat p).mpr ⟨k + 1, heq⟩)
          have hstep : q ((p ^ (k + 1)) x) = (p ^ (k + 2)) x := by
            have hq_eq : q ((p ^ (k + 1)) x) = p ((p ^ (k + 1)) x) := by
              change p (Equiv.swap x y ((p ^ (k + 1)) x)) = p ((p ^ (k + 1)) x)
              rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
            rw [hq_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
          exact hprev.trans ⟨1, by simpa using hstep⟩
    let my := Nat.find (hfin_pow p y)
    have hmy_spec : my > 0 ∧ (p ^ my) y = y := Nat.find_spec (hfin_pow p y)
    have hmy_min : ∀ i, 1 ≤ i → i < my → (p ^ i) y ≠ y := by
      intro i hi1 him heq
      exact Nat.find_min (hfin_pow p y) him ⟨hi1, heq⟩
    have hq_xy : q.SameCycle x y := by
      have := hreach_y my hmy_min hmy_spec.1
      rwa [hmy_spec.2] at this
    let mx := Nat.find (hfin_pow p x)
    have hmx_spec : mx > 0 ∧ (p ^ mx) x = x := Nat.find_spec (hfin_pow p x)
    have hmx_min : ∀ i, 1 ≤ i → i < mx → (p ^ i) x ≠ x := by
      intro i hi1 him heq
      exact Nat.find_min (hfin_pow p x) him ⟨hi1, heq⟩
    intro z hz
    simp only [Finset.mem_union, mem_orbit, sameCycle_iff_exists_nat] at hz
    rcases hz with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [perm_pow_mod p x mx hmx_spec.2 n]
      by_cases h0 : n % mx = 0
      · rw [h0]; exact Equiv.Perm.SameCycle.refl q x
      · have hpos : 1 ≤ n % mx := Nat.pos_of_ne_zero h0
        have hlt : n % mx < mx := Nat.mod_lt n hmx_spec.1
        exact hq_xy.trans (hreach_x (n % mx) (fun i hi1 hi => hmx_min i hi1 (lt_trans hi hlt)) hpos)
    · rw [perm_pow_mod p y my hmy_spec.2 n]
      by_cases h0 : n % my = 0
      · rw [h0]; exact hq_xy
      · have hpos : 1 ≤ n % my := Nat.pos_of_ne_zero h0
        have hlt : n % my < my := Nat.mod_lt n hmy_spec.1
        exact hreach_y (n % my) (fun i hi1 hi => hmy_min i hi1 (lt_trans hi hlt)) hpos
  refine ⟨hq_out, ?_⟩
  ext z
  simp only [mem_orbit]
  constructor
  · intro hxz
    by_contra hnot
    simp only [Finset.mem_union, mem_orbit, not_or] at hnot
    have horb := hq_out z hnot.1 hnot.2
    have hx_in : x ∈ orbit q z := mem_orbit.mpr hxz.symm
    rw [horb, mem_orbit] at hx_in
    exact hnot.1 hx_in.symm
  · exact hmem_qx z

lemma numCycles_mul_swap_of_not_sameCycle (p : Equiv.Perm α) {x y : α}
    (hxy : ¬ p.SameCycle x y) :
    numCycles (p * Equiv.swap x y) + 1 = numCycles p := by
  let q := p * Equiv.swap x y
  have ⟨hout, hunion⟩ := sameCycle_mul_swap_of_not_sameCycle p hxy
  let S := ((Finset.univ.image (orbit p)).erase (orbit p x)).erase (orbit p y)
  have hpx_mem : orbit p x ∈ Finset.univ.image (orbit p) := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hpy_mem : orbit p y ∈ Finset.univ.image (orbit p) := Finset.mem_image_of_mem _ (Finset.mem_univ y)
  have hpx_ne_py : orbit p x ≠ orbit p y := fun h => hxy (orbit_eq_iff.mp h)
  have hpy_mem' : orbit p y ∈ (Finset.univ.image (orbit p)).erase (orbit p x) :=
    Finset.mem_erase.mpr ⟨hpx_ne_py.symm, hpy_mem⟩
  have hcard_p : numCycles p = S.card + 2 := by
    have h1 : S.card + 1 = ((Finset.univ.image (orbit p)).erase (orbit p x)).card :=
      Finset.card_erase_add_one hpy_mem'
    have h2 : ((Finset.univ.image (orbit p)).erase (orbit p x)).card + 1 =
        (Finset.univ.image (orbit p)).card :=
      Finset.card_erase_add_one hpx_mem
    unfold numCycles
    omega
  have hqx_not_mem : orbit q x ∉ S := by
    intro hmem
    have hmem' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem'
    rcases hmem' with ⟨z, hz⟩
    have hx_in : x ∈ orbit p z := hz ▸ self_mem_orbit q x
    have hy_in : y ∈ orbit p z := hz ▸ (by rw [hunion]; exact Finset.mem_union_right _ (self_mem_orbit p y))
    exact hxy ((mem_orbit.mp hx_in).symm.trans (mem_orbit.mp hy_in))
  have himg_q : Finset.univ.image (orbit q) = insert (orbit q x) S := by
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hxz : p.SameCycle x z
      · left
        rw [orbit_eq_iff]
        have : z ∈ orbit q x := by rw [hunion]; exact Finset.mem_union_left _ (mem_orbit.mpr hxz)
        exact (mem_orbit.mp this).symm
      · by_cases hyz : p.SameCycle y z
        · left
          rw [orbit_eq_iff]
          have : z ∈ orbit q x := by rw [hunion]; exact Finset.mem_union_right _ (mem_orbit.mpr hyz)
          exact (mem_orbit.mp this).symm
        · right
          rw [hout z hxz hyz]
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩⟩
          · intro h; exact hyz (orbit_eq_iff.mp h).symm
          · intro h; exact hxz (orbit_eq_iff.mp h).symm
    · rintro (rfl | hC)
      · exact ⟨x, rfl⟩
      · have hne_y : C ≠ orbit p y := (Finset.mem_erase.mp hC).1
        have hC1 := (Finset.mem_erase.mp hC).2
        have hne_x : C ≠ orbit p x := (Finset.mem_erase.mp hC1).1
        have hC2 := (Finset.mem_erase.mp hC1).2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC2
        rcases hC2 with ⟨z, rfl⟩
        have hxz : ¬ p.SameCycle x z := fun h => hne_x (orbit_eq_iff.mpr h.symm)
        have hyz : ¬ p.SameCycle y z := fun h => hne_y (orbit_eq_iff.mpr h.symm)
        exact ⟨z, hout z hxz hyz⟩
  unfold numCycles
  rw [himg_q, Finset.card_insert_of_notMem hqx_not_mem]
  unfold numCycles at hcard_p
  omega

lemma numCycles_mul_swap_of_sameCycle (p : Equiv.Perm α) {x y : α}
    (hne : x ≠ y) (hxy : p.SameCycle x y) :
    numCycles (p * Equiv.swap x y) = numCycles p + 1 := by
  let q := p * Equiv.swap x y
  have hp : p = q * Equiv.swap x y := by
    simp [q, mul_assoc]
  by_cases hq : q.SameCycle x y
  · exfalso
    have hnat : ∃ n > 0, (p ^ n) y = x := by
      rcases ((sameCycle_iff_exists_nat p).mp hxy.symm) with ⟨n, hn⟩
      cases n with
      | zero => exact (hne hn.symm).elim
      | succ n => exact ⟨n + 1, Nat.succ_pos n, hn⟩
    let m := Nat.find hnat
    have hm : m > 0 ∧ (p ^ m) y = x := Nat.find_spec hnat
    have hmin : ∀ i, 0 < i → i < m → (p ^ i) y ≠ x := fun i hi0 him heq =>
      Nat.find_min hnat him ⟨hi0, heq⟩
    have hmin_y : ∀ i, 0 < i → i < m → (p ^ i) y ≠ y := by
      intro i hi0 him heq
      have hmi : (p ^ (m - i)) y = x := by
        have h1 : (p ^ (m - i)) ((p ^ i) y) = (p ^ m) y := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt him)]
        rwa [heq, hm.2] at h1
      exact Nat.find_min hnat (Nat.sub_lt hm.1 hi0) ⟨Nat.sub_pos_of_lt him, hmi⟩
    have hqk : ∀ k, 1 ≤ k → k ≤ m → (q ^ k) x = (p ^ k) y := by
      intro k
      induction k with
      | zero => intro h1 _; omega
      | succ k ih =>
        intro _ hkm
        cases k with
        | zero =>
          change p (Equiv.swap x y x) = p y
          rw [Equiv.swap_apply_left]
        | succ k =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.succ_pos k) (Nat.le_of_succ_le hkm)]
          have hlt : k + 1 < m := Nat.lt_of_succ_le hkm
          have hne_x := hmin (k + 1) (Nat.succ_pos k) hlt
          have hne_y := hmin_y (k + 1) (Nat.succ_pos k) hlt
          have hstep : q ((p ^ (k + 1)) y) = p ((p ^ (k + 1)) y) := by
            change p (Equiv.swap x y ((p ^ (k + 1)) y)) = p ((p ^ (k + 1)) y)
            rw [Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
          rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hqm : (q ^ m) x = x := by rw [hqk m hm.1 le_rfl, hm.2]
    rcases (sameCycle_iff_exists_nat q).mp hq with ⟨n, hn⟩
    rw [perm_pow_mod q x m hqm n] at hn
    by_cases h0 : n % m = 0
    · rw [h0] at hn; exact hne hn
    · have hpos : 1 ≤ n % m := Nat.pos_of_ne_zero h0
      have hlt : n % m < m := Nat.mod_lt n hm.1
      rw [hqk (n % m) hpos (le_of_lt hlt)] at hn
      exact hmin_y (n % m) hpos hlt hn
  · have := numCycles_mul_swap_of_not_sameCycle q hq
    rw [← hp] at this
    exact this.symm

lemma numCycles_mul_swap (p : Equiv.Perm α) {x y : α} (hne : x ≠ y) :
    numCycles (p * Equiv.swap x y) = numCycles p + 1 ∨
    numCycles (p * Equiv.swap x y) + 1 = numCycles p := by
  by_cases h : p.SameCycle x y
  · exact Or.inl (numCycles_mul_swap_of_sameCycle p hne h)
  · exact Or.inr (numCycles_mul_swap_of_not_sameCycle p h)

/-- Splicing an element `u` out of its cycle in `p`: fixes `u` and shortcuts `p⁻¹ u ↦ p u`. -/
noncomputable def spliceOut (p : Equiv.Perm α) (u : α) : Equiv.Perm α :=
  p * Equiv.swap (p⁻¹ u) u

omit [Fintype α] in
lemma spliceOut_self (p : Equiv.Perm α) (u : α) : spliceOut p u u = u := by
  simp [spliceOut]

omit [Fintype α] in
lemma spliceOut_pred (p : Equiv.Perm α) (u : α) : spliceOut p u (p⁻¹ u) = p u := by
  simp [spliceOut]

omit [Fintype α] in
lemma spliceOut_other (p : Equiv.Perm α) (u x : α) (hx1 : x ≠ u) (hx2 : x ≠ p⁻¹ u) :
    spliceOut p u x = p x := by
  change p (Equiv.swap (p⁻¹ u) u x) = p x
  rw [Equiv.swap_apply_of_ne_of_ne hx2 hx1]

lemma numCycles_spliceOut (p : Equiv.Perm α) {u : α} (hu : p u ≠ u) :
    numCycles (spliceOut p u) = numCycles p + 1 := by
  have hne : p⁻¹ u ≠ u := by
    intro h; apply hu; exact (by simpa using congrArg (⇑p) h : u = p u).symm
  have hsc : p.SameCycle (p⁻¹ u) u := ⟨1, by simp⟩
  exact numCycles_mul_swap_of_sameCycle p hne hsc

/-- Cycle count of a permutation that splits across an invariant subset `P`. -/
lemma numCycles_split (p : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (hP : ∀ x, P (p x) ↔ P x) :
    numCycles p = numCycles (p.subtypePerm hP) +
      numCycles (p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hP x))) := by
  let p1 := p.subtypePerm hP
  let p2 := p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hP x))
  have hinv1 : ∀ y : {x // P x}, ((p1⁻¹ y) : α) = p⁻¹ (y : α) := by
    intro y
    apply p.injective
    have h := congrArg Subtype.val (Equiv.apply_symm_apply p1 y)
    simpa [p1] using h
  have hinv2 : ∀ y : {x // ¬ P x}, ((p2⁻¹ y) : α) = p⁻¹ (y : α) := by
    intro y
    apply p.injective
    have h := congrArg Subtype.val (Equiv.apply_symm_apply p2 y)
    simpa [p2] using h
  have hpow1 : ∀ (k : ℤ) (x : {x // P x}), ((p1 ^ k) x : α) = (p ^ k) (x : α) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      rfl
    | pred n ih =>
      intro x
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv1]
  have hpow2 : ∀ (k : ℤ) (x : {x // ¬ P x}), ((p2 ^ k) x : α) = (p ^ k) (x : α) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      rfl
    | pred n ih =>
      intro x
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hinv2]
  have hP_inv : ∀ x, P (p⁻¹ x) ↔ P x := by
    intro x
    simpa using (hP (p⁻¹ x)).symm
  have hP_zpow : ∀ (k : ℤ) (x : α), P ((p ^ k) x) ↔ P x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hP]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hP_inv]
  have horb1 : ∀ x : {x // P x}, orbit p (x : α) = (orbit p1 x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro x
    ext y
    simp only [mem_orbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk⟩
      have hy : P y := by rw [← hk, hP_zpow]; exact x.2
      exact ⟨⟨y, hy⟩, ⟨k, Subtype.ext (by rw [hpow1]; exact hk)⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, ⟨k, hk⟩, rfl⟩
      exact ⟨k, by rw [← hpow1]; exact congrArg Subtype.val hk⟩
  have horb2 : ∀ x : {x // ¬ P x}, orbit p (x : α) = (orbit p2 x).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro x
    ext y
    simp only [mem_orbit, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk⟩
      have hy : ¬ P y := by rw [← hk, hP_zpow]; exact x.2
      exact ⟨⟨y, hy⟩, ⟨k, Subtype.ext (by rw [hpow2]; exact hk)⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, ⟨k, hk⟩, rfl⟩
      exact ⟨k, by rw [← hpow2]; exact congrArg Subtype.val hk⟩
  let S1 := (Finset.univ.image (orbit p1)).image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  let S2 := (Finset.univ.image (orbit p2)).image (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro C h1 h2
    simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨_, ⟨x, rfl⟩, rfl⟩
    rcases h2 with ⟨_, ⟨y, rfl⟩, heq⟩
    have hx : (x : α) ∈ (orbit p1 x).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨x, self_mem_orbit p1 x, rfl⟩
    rw [← heq, Finset.mem_map] at hx
    rcases hx with ⟨z, _, hzx⟩
    have hzx' : z.1 = x.1 := hzx
    exact z.2 (hzx'.symm ▸ x.2)
  have hunion : Finset.univ.image (orbit p) = S1 ∪ S2 := by
    ext C
    simp only [Finset.mem_union, S1, S2, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : P x
      · left; exact ⟨orbit p1 ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (horb1 ⟨x, hx⟩).symm⟩
      · right; exact ⟨orbit p2 ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (horb2 ⟨x, hx⟩).symm⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨x, horb1 x⟩
      · exact ⟨x, horb2 x⟩
  have hinj1 : Function.Injective (Finset.map (⟨Subtype.val, Subtype.val_injective⟩ : {x // P x} ↪ α)) := by
    intro A B h
    ext x
    have := Finset.ext_iff.mp h x.1
    simpa [Finset.mem_map] using this
  have hinj2 : Function.Injective (Finset.map (⟨Subtype.val, Subtype.val_injective⟩ : {x // ¬ P x} ↪ α)) := by
    intro A B h
    ext x
    have := Finset.ext_iff.mp h x.1
    simpa [Finset.mem_map] using this
  unfold numCycles
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2]

lemma numCycles_one : numCycles (1 : Equiv.Perm α) = Fintype.card α := by
  unfold numCycles
  have horb : ∀ x : α, orbit (1 : Equiv.Perm α) x = {x} := by
    intro x
    ext y
    simp only [mem_orbit, Finset.mem_singleton, Equiv.Perm.SameCycle, one_zpow,
      Equiv.Perm.one_apply, exists_const, eq_comm]
  have himg : Finset.univ.image (orbit (1 : Equiv.Perm α)) = Finset.univ.image (fun x => ({x} : Finset α)) := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, (horb x).symm⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, horb x⟩
  rw [himg, Finset.card_image_of_injective]
  · exact Finset.card_univ
  · intro x y h; simpa using h

lemma numCycles_of_fixes_compl (p : Equiv.Perm α) (P : α → Prop) [DecidablePred P]
    (hP : ∀ x, P (p x) ↔ P x) (hfix : ∀ x, ¬ P x → p x = x) :
    numCycles p = numCycles (p.subtypePerm hP) + Fintype.card {x // ¬ P x} := by
  rw [numCycles_split p P hP]
  congr 1
  have h1 : p.subtypePerm (p := fun x => ¬ P x) (fun x => not_congr (hP x)) = 1 := by
    ext x
    exact hfix x.1 x.2
  rw [h1, numCycles_one]

lemma card_even_of_fpf_involution (inv : Equiv.Perm α)
    (hinv : inv * inv = 1) (hne : ∀ x, inv x ≠ x) :
    2 * numCycles inv = Fintype.card α := by
  have horb : ∀ C ∈ Finset.univ.image (orbit inv), C.card = 2 := by
    intro C hC
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨x, rfl⟩
    have hset : orbit inv x = {x, inv x} := by
      ext y
      simp only [mem_orbit, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have h2 : inv ^ (2 : ℤ) = 1 := by
          change inv * (inv * 1) = 1; simpa using hinv
        have hmod := Int.emod_add_mul_ediv k 2
        have h1 : inv ^ k = inv ^ (k % 2) := by
          conv_lhs => rw [← hmod, zpow_add, zpow_mul, h2, one_zpow, mul_one]
        rw [h1]
        have hnn : 0 ≤ k % 2 := Int.emod_nonneg k (by decide)
        have hlt : k % 2 < 2 := Int.emod_lt_of_pos k (by decide)
        have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hcases with h | h <;> simp [h]
      · rintro (rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl inv _
        · exact ⟨1, by simp⟩
    rw [hset, Finset.card_pair (hne x).symm]
  rw [card_eq_sum_orbit_card inv, Finset.sum_congr rfl horb, Finset.sum_const, smul_eq_mul]
  unfold numCycles
  omega

/-- Cycle walk list starting at `d`: `[d, p d, ..., p^{len-1} d]`. -/
noncomputable def cycleList (p : Equiv.Perm α) (d : α) : List α :=
  (List.range (orbit p d).card).map (fun i => (p ^ i) d)

lemma cycleList_length (p : Equiv.Perm α) (d : α) :
    (cycleList p d).length = (orbit p d).card := by
  simp [cycleList]

lemma orbit_card_pos (p : Equiv.Perm α) (d : α) : 0 < (orbit p d).card :=
  Finset.card_pos.mpr ⟨d, self_mem_orbit p d⟩

lemma cycleList_ne_nil (p : Equiv.Perm α) (d : α) : cycleList p d ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [cycleList_length] at this
  exact absurd this (Nat.ne_of_gt (orbit_card_pos p d))

lemma pow_orbit_card_and_nodup (p : Equiv.Perm α) (d : α) :
    (p ^ (orbit p d).card) d = d ∧ (cycleList p d).Nodup := by
  have hfin : ∃ n > 0, (p ^ n) d = d := ⟨orderOf p, orderOf_pos p, by rw [pow_orderOf_eq_one]; rfl⟩
  let m := Nat.find hfin
  have hm : m > 0 ∧ (p ^ m) d = d := Nat.find_spec hfin
  have hmin : ∀ i, 0 < i → i < m → (p ^ i) d ≠ d := fun i hi0 him heq =>
    Nat.find_min hfin him ⟨hi0, heq⟩
  have hbij : orbit p d = (Finset.range m).image (fun i => (p ^ i) d) := by
    ext y
    simp only [mem_orbit, sameCycle_iff_exists_nat, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n % m, Nat.mod_lt n hm.1, (perm_pow_mod p d m hm.2 n).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : ∀ i < m, ∀ j < m, (p ^ i) d = (p ^ j) d → i = j := by
    intro i hi j hj hij
    by_cases hle : i ≤ j
    · by_contra hne
      have hlt : i < j := lt_of_le_of_ne hle hne
      have hji : (p ^ (j - i)) d = d := by
        apply (p ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]
        exact hij.symm
      exact hmin (j - i) (Nat.sub_pos_of_lt hlt) (by omega) hji
    · have hlt : j < i := Nat.lt_of_not_ge hle
      have hij' : (p ^ (i - j)) d = d := by
        apply (p ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        exact hij
      exact (hmin (i - j) (Nat.sub_pos_of_lt hlt) (by omega) hij').elim
  have hcard : (orbit p d).card = m := by
    rw [hbij, Finset.card_image_of_injOn (fun i hi j hj h =>
      hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h), Finset.card_range]
  refine ⟨by rw [hcard]; exact hm.2, ?_⟩
  unfold cycleList
  rw [hcard, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj h
  exact hinj i (List.mem_range.mp hi) j (List.mem_range.mp hj) h

lemma pow_orbit_card (p : Equiv.Perm α) (d : α) : (p ^ (orbit p d).card) d = d :=
  (pow_orbit_card_and_nodup p d).1

lemma cycleList_nodup (p : Equiv.Perm α) (d : α) : (cycleList p d).Nodup :=
  (pow_orbit_card_and_nodup p d).2

lemma mem_cycleList_iff (p : Equiv.Perm α) (d x : α) :
    x ∈ cycleList p d ↔ p.SameCycle d x := by
  have hsub : (cycleList p d).toFinset ⊆ orbit p d := by
    intro y hy
    simp only [List.mem_toFinset, cycleList, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact mem_orbit.mpr ⟨i, by simp⟩
  have hcard : (cycleList p d).toFinset.card = (orbit p d).card := by
    rw [List.toFinset_card_of_nodup (cycleList_nodup p d), cycleList_length]
  have heq : (cycleList p d).toFinset = orbit p d :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  rw [← List.mem_toFinset, heq, mem_orbit]

lemma cycleList_succ_getElem (p : Equiv.Perm α) (d : α) (i : ℕ)
    (hi : i + 1 < (cycleList p d).length) :
    p ((cycleList p d)[i]'(Nat.lt_of_succ_lt hi)) = (cycleList p d)[i + 1]'hi := by
  simp only [cycleList, List.getElem_map, List.getElem_range]
  rw [pow_succ', Equiv.Perm.mul_apply]

lemma cycleList_last_apply (p : Equiv.Perm α) (d : α) :
    p ((cycleList p d).getLast (cycleList_ne_nil p d)) = d := by
  have hpos : 0 < (orbit p d).card := orbit_card_pos p d
  rw [List.getLast_eq_getElem]
  simp only [cycleList, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos, pow_orbit_card]

end PermCycles

/-! ## Section 2: Combinatorial Maps, Duality, Peeling, and Euler Upper Bound -/

/-- A combinatorial map (orientable surface cellularly embedded graph) with darts labeled by `X × Bool`. -/
structure CombMap (X : Type*) where
  D : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  inv : Equiv.Perm D
  inv_inv : inv * inv = 1
  inv_ne : ∀ d, inv d ≠ d
  nxt : Equiv.Perm D
  lbl : D → X × Bool
  lbl_inv : ∀ d, lbl (inv d) = ((lbl d).1, !(lbl d).2)

instance (M : CombMap X) : Fintype M.D := M.finD
instance (M : CombMap X) : DecidableEq M.D := M.decD

namespace CombMap

variable {X : Type*}

lemma map_val_attach_subtype {α : Type*} {P : α → Prop} (L : List α) (hP : ∀ z ∈ L, P z) :
    (L.attach.map (fun z => (⟨z.1, hP z.1 z.2⟩ : {x // P x}))).map Subtype.val = L := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    congr 1
    simpa [List.map_map] using ih (fun z hz => hP z (List.mem_cons_of_mem a hz))

lemma norm_inv_eq [DecidableEq X] (g : FreeGroup X) : FreeGroup.norm g⁻¹ = FreeGroup.norm g := by
  unfold FreeGroup.norm
  rw [FreeGroup.toWord_inv]
  simp [FreeGroup.invRev]

lemma inv_apply_inv (M : CombMap X) (d : M.D) : M.inv (M.inv d) = d := by
  have := congrArg (fun f : Equiv.Perm M.D => f d) M.inv_inv
  simpa using this

lemma inv_symm_eq (M : CombMap X) : M.inv⁻¹ = M.inv := by
  rw [inv_eq_iff_mul_eq_one]
  exact M.inv_inv

/-- Vertex rotation permutation `vn = nxt * inv`. -/
def vn (M : CombMap X) : Equiv.Perm M.D := M.nxt * M.inv

/-- Number of vertices `V`. -/
noncomputable def V (M : CombMap X) : ℕ := numCycles M.vn

/-- Number of faces `F`. -/
noncomputable def F (M : CombMap X) : ℕ := numCycles M.nxt

/-- Number of darts `|D| = 2E`. -/
def cardD (M : CombMap X) : ℕ := Fintype.card M.D

/-- Two darts are in the same connected component of `M`. -/
def Reach (M : CombMap X) : M.D → M.D → Prop :=
  Relation.ReflTransGen (fun x y => y = M.inv x ∨ y = M.nxt x)

lemma reach_refl (M : CombMap X) (x : M.D) : M.Reach x x :=
  Relation.ReflTransGen.refl

lemma reach_step_inv (M : CombMap X) (x : M.D) : M.Reach x (M.inv x) :=
  Relation.ReflTransGen.single (Or.inl rfl)

lemma reach_step_nxt (M : CombMap X) (x : M.D) : M.Reach x (M.nxt x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

lemma reach_nxt_pow (M : CombMap X) (n : ℕ) (x : M.D) : M.Reach x ((M.nxt ^ n) x) := by
  induction n with
  | zero => exact M.reach_refl x
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (M.reach_step_nxt _)

lemma reach_sameCycle_nxt (M : CombMap X) {x y : M.D} (h : M.nxt.SameCycle x y) :
    M.Reach x y := by
  rcases (sameCycle_iff_exists_nat M.nxt).mp h with ⟨n, rfl⟩
  exact M.reach_nxt_pow n x

lemma reach_symm (M : CombMap X) {x y : M.D} (h : M.Reach x y) : M.Reach y x := by
  induction h with
  | refl => exact M.reach_refl x
  | @tail b c _ hstep ih =>
    have hbc : M.Reach c b := by
      rcases hstep with rfl | rfl
      · simpa [M.inv_apply_inv] using M.reach_step_inv (M.inv b)
      · exact M.reach_sameCycle_nxt ⟨-1, by simp⟩
    exact hbc.trans ih

lemma reach_vn (M : CombMap X) (x : M.D) : M.Reach x (M.vn x) :=
  (M.reach_step_inv x).trans (M.reach_step_nxt (M.inv x))

/-- Connectedness of a combinatorial map (nonempty + single component). -/
def Connected (M : CombMap X) : Prop :=
  Nonempty M.D ∧ ∀ x y : M.D, M.Reach x y

/-- Connectedness via closed sets: if `S` is nonempty and closed under `inv` and `nxt`, `S = univ`. -/
lemma connected_iff_closed (M : CombMap X) :
    M.Connected ↔ Nonempty M.D ∧ ∀ (S : M.D → Prop), (∃ x, S x) →
      (∀ x, S x → S (M.inv x)) → (∀ x, S x → S (M.nxt x)) → ∀ y, S y := by
  constructor
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, fun S ⟨x, hx⟩ hinv hnxt y => ?_⟩
    have hxy := hconn x y
    induction hxy with
    | refl => exact hx
    | tail _ hstep ih =>
      rcases hstep with rfl | rfl
      · exact hinv _ ih
      · exact hnxt _ ih
  · rintro ⟨hne, hclosed⟩
    refine ⟨hne, fun x y => ?_⟩
    exact hclosed (fun z => M.Reach x z) ⟨x, M.reach_refl x⟩
      (fun z hz => hz.trans (M.reach_step_inv z))
      (fun z hz => hz.trans (M.reach_step_nxt z)) y

/-- Dual combinatorial map: swaps `nxt` and `vn`, keeping `inv` fixed. -/
def dual (M : CombMap X) : CombMap X where
  D := M.D
  inv := M.inv
  inv_inv := M.inv_inv
  inv_ne := M.inv_ne
  nxt := M.vn
  lbl := M.lbl
  lbl_inv := M.lbl_inv

lemma dual_vn (M : CombMap X) : M.dual.vn = M.nxt := by
  change (M.nxt * M.inv) * M.inv = M.nxt
  rw [mul_assoc, M.inv_inv, mul_one]

lemma dual_V (M : CombMap X) : M.dual.V = M.F := by
  unfold V F; rw [M.dual_vn]; rfl

lemma dual_F (M : CombMap X) : M.dual.F = M.V := rfl

lemma dual_cardD (M : CombMap X) : M.dual.cardD = M.cardD := rfl

lemma dual_connected (M : CombMap X) (h : M.Connected) : M.dual.Connected := by
  rw [connected_iff_closed] at h ⊢
  refine ⟨h.1, fun S hne hinv hvn y => ?_⟩
  apply h.2 S hne hinv
  intro x hx
  have h1 : S (M.inv x) := hinv x hx
  have h2 : S (M.dual.nxt (M.inv x)) := hvn (M.inv x) h1
  change S (M.nxt (M.inv (M.inv x))) at h2
  rw [M.inv_apply_inv] at h2
  exact h2

/-- A connected planar (genus-0) combinatorial map. -/
def IsPlanar (M : CombMap X) : Prop :=
  M.Connected ∧ 2 * M.V + 2 * M.F = M.cardD + 4

/-- Evaluate a list of darts to an element of `FreeGroup X`. -/
def wordOfList (M : CombMap X) (L : List M.D) : FreeGroup X :=
  FreeGroup.mk (L.map M.lbl)

/-- Evaluate the `nxt`-cycle starting at `d` to an element of `FreeGroup X`. -/
noncomputable def wordOfCycle (M : CombMap X) (d : M.D) : FreeGroup X :=
  M.wordOfList (cycleList M.nxt d)

/-- Peeling an edge `{d, M.inv d}` separating two distinct `nxt`-cycles (`D' ≠ ∅`). -/
noncomputable def peel (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d))
    (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) : CombMap X :=
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let nxt_m := M.nxt * Equiv.swap d (M.inv d)
  let q1 := spliceOut nxt_m d
  let q2 := spliceOut q1 (M.inv d)
  have hnotboth : ¬ (M.nxt d = d ∧ M.nxt (M.inv d) = M.inv d) := by
    rintro ⟨hd1, hd2⟩
    rcases hrem with ⟨x, hx1, hx2⟩
    have hclosed := (connected_iff_closed M).mp hconn
    have hall := hclosed.2 (fun z => z = d ∨ z = M.inv d) ⟨d, Or.inl rfl⟩
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inl hd1; exact Or.inr hd2) x
    rcases hall with rfl | rfl
    · exact hx1 rfl
    · exact hx2 rfl
  have hq2_d : q2 d = d := by
    have hq1_d : q1 d = d := spliceOut_self nxt_m d
    have hq1_invd : q1 (M.inv d) ≠ d := by
      intro heq
      have := q1.injective (heq.trans hq1_d.symm)
      exact M.inv_ne d this
    have hne1 : d ≠ M.inv d := (M.inv_ne d).symm
    have hne2 : d ≠ q1⁻¹ (M.inv d) := by
      intro heq
      have := congrArg q1 heq
      rw [perm_apply_inv, hq1_d] at this
      exact hne1 this
    rw [spliceOut_other q1 (M.inv d) d hne1 hne2, hq1_d]
  have hq2_invd : q2 (M.inv d) = M.inv d := spliceOut_self q1 (M.inv d)
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x
    simp only [P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (hx ▸ hq2_d), fun hx => h2 (hx ▸ hq2_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (q2.injective (hx.trans hq2_d.symm)),
        fun hx => h2 (q2.injective (hx.trans hq2_invd.symm))⟩
  have hP_inv : ∀ x, P (M.inv x) ↔ P x := by
    intro x
    simp only [P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h2 (hx ▸ rfl), fun hx => h1 (by rw [hx, M.inv_apply_inv])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h2 (by have := congrArg M.inv hx; simpa [M.inv_apply_inv] using this),
        fun hx => h1 (M.inv.injective hx)⟩
  { D := {x : M.D // P x}
    inv := M.inv.subtypePerm hP_inv
    inv_inv := by ext x; exact M.inv_apply_inv x.1
    inv_ne := fun x h => M.inv_ne x.1 (congrArg Subtype.val h)
    nxt := q2.subtypePerm hP_q2
    lbl := fun x => M.lbl x.1
    lbl_inv := fun x => M.lbl_inv x.1 }

lemma peel_cardD (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d)) (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) :
    (M.peel d hd hconn hrem).cardD + 2 = M.cardD := by
  change Fintype.card {x : M.D // x ≠ d ∧ x ≠ M.inv d} + 2 = Fintype.card M.D
  have hsplit := Fintype.card_subtype_compl (fun x : M.D => x ≠ d ∧ x ≠ M.inv d)
  have hpair : Fintype.card {x : M.D // ¬ (x ≠ d ∧ x ≠ M.inv d)} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ (x ≠ d ∧ x ≠ M.inv d))) = {d, M.inv d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  omega

lemma peel_F (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d)) (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) :
    (M.peel d hd hconn hrem).F + 1 = M.F := by
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let nxt_m := M.nxt * Equiv.swap d (M.inv d)
  let q1 := spliceOut nxt_m d
  let q2 := spliceOut q1 (M.inv d)
  have hnm : numCycles nxt_m + 1 = M.F := numCycles_mul_swap_of_not_sameCycle M.nxt hd
  have hnm_d : nxt_m d ≠ d := by
    intro heq
    have : M.nxt (M.inv d) = d := by simpa [nxt_m] using heq
    exact hd ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) this).symm⟩
  have hq1 : numCycles q1 = numCycles nxt_m + 1 := numCycles_spliceOut nxt_m hnm_d
  have hnotboth : ¬ (M.nxt d = d ∧ M.nxt (M.inv d) = M.inv d) := by
    rintro ⟨hd1, hd2⟩
    rcases hrem with ⟨x, hx1, hx2⟩
    have hclosed := (connected_iff_closed M).mp hconn
    have hall := hclosed.2 (fun z => z = d ∨ z = M.inv d) ⟨d, Or.inl rfl⟩
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inl hd1; exact Or.inr hd2) x
    rcases hall with rfl | rfl
    · exact hx1 rfl
    · exact hx2 rfl
  have hq1_invd : q1 (M.inv d) ≠ M.inv d := by
    intro heq
    by_cases hpred : M.inv d = nxt_m⁻¹ d
    · have h1 : M.nxt d = d := by
        have := congrArg (⇑nxt_m) hpred
        rw [perm_apply_inv] at this
        simpa [nxt_m] using this
      have h2 : M.nxt (M.inv d) = M.inv d := by
        have heq' : q1 (nxt_m⁻¹ d) = M.inv d := hpred ▸ heq
        rw [spliceOut_pred] at heq'
        simpa [nxt_m] using heq'
      exact hnotboth ⟨h1, h2⟩
    · have hother := spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hpred
      rw [hother] at heq
      have : M.nxt d = M.inv d := by simpa [nxt_m] using heq
      exact hd ⟨1, by simpa using this⟩
  have hq2 : numCycles q2 = numCycles q1 + 1 := numCycles_spliceOut q1 hq1_invd
  have hq2_d : q2 d = d := by
    have hq1_d : q1 d = d := spliceOut_self nxt_m d
    have hne1 : d ≠ M.inv d := (M.inv_ne d).symm
    have hne2 : d ≠ q1⁻¹ (M.inv d) := by
      intro heq
      have := congrArg q1 heq
      rw [perm_apply_inv, hq1_d] at this
      exact hne1 this
    rw [spliceOut_other q1 (M.inv d) d hne1 hne2, hq1_d]
  have hq2_invd : q2 (M.inv d) = M.inv d := spliceOut_self q1 (M.inv d)
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x
    simp only [P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (hx ▸ hq2_d), fun hx => h2 (hx ▸ hq2_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (q2.injective (hx.trans hq2_d.symm)),
        fun hx => h2 (q2.injective (hx.trans hq2_invd.symm))⟩
  have hfix : ∀ x, ¬ P x → q2 x = x := by
    intro x hx
    simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl
    · exact hq2_d
    · exact hq2_invd
  have hsplit := numCycles_of_fixes_compl q2 P hP_q2 hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d, M.inv d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, P]
      tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  have hFpeel : (M.peel d hd hconn hrem).F = numCycles (q2.subtypePerm hP_q2) := rfl
  omega

lemma peel_V (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d)) (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) :
    (M.peel d hd hconn hrem).V = M.V := by
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let nxt_m := M.nxt * Equiv.swap d (M.inv d)
  let q1 := spliceOut nxt_m d
  let q2 := spliceOut q1 (M.inv d)
  let v1 := spliceOut M.vn d
  let v2 := spliceOut v1 (M.inv d)
  have hnotboth : ¬ (M.nxt d = d ∧ M.nxt (M.inv d) = M.inv d) := by
    rintro ⟨hd1, hd2⟩
    rcases hrem with ⟨x, hx1, hx2⟩
    have hclosed := (connected_iff_closed M).mp hconn
    have hall := hclosed.2 (fun z => z = d ∨ z = M.inv d) ⟨d, Or.inl rfl⟩
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
      (fun z hz => by rcases hz with rfl | rfl; exact Or.inl hd1; exact Or.inr hd2) x
    rcases hall with rfl | rfl
    · exact hx1 rfl
    · exact hx2 rfl
  have hv_d : M.vn d ≠ d := by
    intro heq
    have : M.nxt (M.inv d) = d := heq
    exact hd ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) this).symm⟩
  have hv1_invd : v1 (M.inv d) ≠ M.inv d := by
    intro heq
    by_cases hpred : M.inv d = M.vn⁻¹ d
    · have h1 : M.nxt d = d := by
        have := congrArg (⇑M.vn) hpred
        rw [perm_apply_inv] at this
        change M.nxt (M.inv (M.inv d)) = d at this
        rwa [M.inv_apply_inv] at this
      have h2 : M.nxt (M.inv d) = M.inv d := by
        have heq' : v1 (M.vn⁻¹ d) = M.inv d := hpred ▸ heq
        rw [spliceOut_pred] at heq'
        exact heq'
      exact hnotboth ⟨h1, h2⟩
    · have hother := spliceOut_other M.vn d (M.inv d) (M.inv_ne d) hpred
      rw [hother] at heq
      have : M.nxt d = M.inv d := by simpa [vn, M.inv_apply_inv] using heq
      exact hd ⟨1, by simpa using this⟩
  have hv1_cnt : numCycles v1 = M.V + 1 := numCycles_spliceOut M.vn hv_d
  have hv2_cnt : numCycles v2 = numCycles v1 + 1 := numCycles_spliceOut v1 hv1_invd
  have hv2_d : v2 d = d := by
    have hv1_d : v1 d = d := spliceOut_self M.vn d
    have hne1 : d ≠ M.inv d := (M.inv_ne d).symm
    have hne2 : d ≠ v1⁻¹ (M.inv d) := by
      intro heq
      have := congrArg v1 heq
      rw [perm_apply_inv, hv1_d] at this
      exact hne1 this
    rw [spliceOut_other v1 (M.inv d) d hne1 hne2, hv1_d]
  have hv2_invd : v2 (M.inv d) = M.inv d := spliceOut_self v1 (M.inv d)
  have hP_v2 : ∀ x, P (v2 x) ↔ P x := by
    intro x
    simp only [P]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (hx ▸ hv2_d), fun hx => h2 (hx ▸ hv2_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun hx => h1 (v2.injective (hx.trans hv2_d.symm)),
        fun hx => h2 (v2.injective (hx.trans hv2_invd.symm))⟩
  have hfix : ∀ x, ¬ P x → v2 x = x := by
    intro x hx
    simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl
    · exact hv2_d
    · exact hv2_invd
  -- Show v2 agrees with (peel).vn on {x // P x}
  have hagree : ∀ x : {x : M.D // P x}, (v2 x.1) = ((M.peel d hd hconn hrem).vn x).1 := by
    intro ⟨x, hx1, hx2⟩
    change v2 x = q2 (M.inv x)
    have hix1 : M.inv x ≠ d := fun h => hx2 (by rw [← h, M.inv_apply_inv])
    have hix2 : M.inv x ≠ M.inv d := fun h => hx1 (M.inv.injective h)
    -- Analyze M.vn x = M.nxt (M.inv x) vs {d, M.inv d}
    have hvnx : M.vn x = M.nxt (M.inv x) := rfl
    have hnm_ix : nxt_m (M.inv x) = M.nxt (M.inv x) := by
      change M.nxt (Equiv.swap d (M.inv d) (M.inv x)) = M.nxt (M.inv x)
      rw [Equiv.swap_apply_of_ne_of_ne hix1 hix2]
    by_cases h1 : M.vn x = d
    · -- x = M.vn⁻¹ d and M.inv x = nxt_m⁻¹ d
      have hx_eq : x = M.vn⁻¹ d := by rw [← h1]; simp
      have hix_eq : M.inv x = nxt_m⁻¹ d := by
        apply nxt_m.injective
        rw [perm_apply_inv, hnm_ix]; exact h1
      have hv1x : v1 x = M.vn d := by rw [hx_eq, spliceOut_pred]
      have hq1ix : q1 (M.inv x) = nxt_m d := by rw [hix_eq, spliceOut_pred]
      have hvn_d_eq : M.vn d = nxt_m d := by simp [vn, nxt_m]
      by_cases h2 : M.vn d = M.inv d
      · -- Also M.nxt (M.inv d) = M.inv d
        have hx_v1 : x = v1⁻¹ (M.inv d) := by
          apply v1.injective; rw [perm_apply_inv, hv1x, h2]
        have hix_q1 : M.inv x = q1⁻¹ (M.inv d) := by
          apply q1.injective; rw [perm_apply_inv, hq1ix, ← hvn_d_eq, h2]
        rw [show v2 x = v1 (M.inv d) by rw [hx_v1, spliceOut_pred],
            show q2 (M.inv x) = q1 (M.inv d) by rw [hix_q1, spliceOut_pred]]
        -- v1 (M.inv d) = M.vn (M.inv d) = M.nxt d, and q1 (M.inv d) = nxt_m (M.inv d) = M.nxt d!
        have hne_p1 : M.inv d ≠ M.vn⁻¹ d := by
          intro h; have := congrArg M.vn h; rw [perm_apply_inv] at this
          exact hnotboth ⟨by simpa [vn, M.inv_apply_inv] using this, h2⟩
        have hne_p2 : M.inv d ≠ nxt_m⁻¹ d := by
          intro h; have := congrArg nxt_m h; rw [perm_apply_inv] at this
          exact hnotboth ⟨by simpa [nxt_m] using this, h2⟩
        rw [spliceOut_other M.vn d (M.inv d) (M.inv_ne d) hne_p1,
            spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hne_p2]
        simp [vn, nxt_m, M.inv_apply_inv]
      · have hx_ne : x ≠ v1⁻¹ (M.inv d) := by
          intro h; apply h2; have := congrArg v1 h; rw [perm_apply_inv, hv1x] at this; exact this
        have hix_ne : M.inv x ≠ q1⁻¹ (M.inv d) := by
          intro h; apply h2; have := congrArg q1 h; rw [perm_apply_inv, hq1ix, ← hvn_d_eq] at this; exact this
        rw [spliceOut_other v1 (M.inv d) x hx2 hx_ne,
            spliceOut_other q1 (M.inv d) (M.inv x) hix2 hix_ne, hv1x, hq1ix, hvn_d_eq]
    · by_cases h2 : M.vn x = M.inv d
      · have hx_ne : x ≠ M.vn⁻¹ d := fun h => h1 (by have := congrArg M.vn h; simpa using this)
        have hix_ne : M.inv x ≠ nxt_m⁻¹ d := fun h => h1 (by
          have := congrArg nxt_m h; rw [perm_apply_inv, hnm_ix] at this; exact this)
        have hv1x : v1 x = M.inv d := by rw [spliceOut_other M.vn d x hx1 hx_ne, h2]
        have hq1ix : q1 (M.inv x) = M.inv d := by
          rw [spliceOut_other nxt_m d (M.inv x) hix1 hix_ne, hnm_ix]; exact h2
        have hx_v1 : x = v1⁻¹ (M.inv d) := by apply v1.injective; rw [perm_apply_inv, hv1x]
        have hix_q1 : M.inv x = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1ix]
        rw [show v2 x = v1 (M.inv d) by rw [hx_v1, spliceOut_pred],
            show q2 (M.inv x) = q1 (M.inv d) by rw [hix_q1, spliceOut_pred]]
        by_cases hloop : M.nxt d = d
        · have hv_invd : M.inv d = M.vn⁻¹ d := by
            apply M.vn.injective; rw [perm_apply_inv]; simpa [vn, M.inv_apply_inv] using hloop
          have hnm_invd : M.inv d = nxt_m⁻¹ d := by
            apply nxt_m.injective; rw [perm_apply_inv]; simpa [nxt_m] using hloop
          rw [show v1 (M.inv d) = M.vn d by rw [hv_invd, spliceOut_pred],
              show q1 (M.inv d) = nxt_m d by rw [hnm_invd, spliceOut_pred]]
          simp [vn, nxt_m]
        · have hv_ne : M.inv d ≠ M.vn⁻¹ d := fun h => hloop (by
            have := congrArg M.vn h; rw [perm_apply_inv] at this; simpa [vn, M.inv_apply_inv] using this)
          have hnm_ne : M.inv d ≠ nxt_m⁻¹ d := fun h => hloop (by
            have := congrArg nxt_m h; rw [perm_apply_inv] at this; simpa [nxt_m] using this)
          rw [spliceOut_other M.vn d (M.inv d) (M.inv_ne d) hv_ne,
              spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hnm_ne]
          simp [vn, nxt_m, M.inv_apply_inv]
      · have hx_ne1 : x ≠ M.vn⁻¹ d := fun h => h1 (by have := congrArg M.vn h; simpa using this)
        have hix_ne1 : M.inv x ≠ nxt_m⁻¹ d := fun h => h1 (by
          have := congrArg nxt_m h; rw [perm_apply_inv, hnm_ix] at this; exact this)
        have hv1x : v1 x = M.vn x := spliceOut_other M.vn d x hx1 hx_ne1
        have hq1ix : q1 (M.inv x) = M.vn x := by
          rw [spliceOut_other nxt_m d (M.inv x) hix1 hix_ne1, hnm_ix]; rfl
        have hx_ne2 : x ≠ v1⁻¹ (M.inv d) := fun h => h2 (by
          have := congrArg v1 h; rw [perm_apply_inv, hv1x] at this; exact this)
        have hix_ne2 : M.inv x ≠ q1⁻¹ (M.inv d) := fun h => h2 (by
          have := congrArg q1 h; rw [perm_apply_inv, hq1ix] at this; exact this)
        rw [spliceOut_other v1 (M.inv d) x hx2 hx_ne2,
            spliceOut_other q1 (M.inv d) (M.inv x) hix2 hix_ne2, hv1x, hq1ix]
  have hperm_eq : v2.subtypePerm hP_v2 = (M.peel d hd hconn hrem).vn := by
    ext x; exact hagree x
  have hsplit := numCycles_of_fixes_compl v2 P hP_v2 hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d, M.inv d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, P]
      tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  have hVpeel : (M.peel d hd hconn hrem).V = numCycles (v2.subtypePerm hP_v2) := by
    unfold V; rw [hperm_eq]; rfl
  omega

lemma peel_connected (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d)) (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) :
    (M.peel d hd hconn hrem).Connected := by
  let M' := M.peel d hd hconn hrem
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  rw [connected_iff_closed]
  refine ⟨let ⟨x, hx1, hx2⟩ := hrem; ⟨⟨x, hx1, hx2⟩⟩, ?_⟩
  intro S ⟨x0, hx0⟩ hinv hnxt y
  -- Extend S to M.D: put d and M.inv d in S' iff there is a dart in M.nxt-orbit of d or M.inv d in S!
  -- Even simpler: every element of (orbit M.nxt d ∪ orbit M.nxt (M.inv d)) \ {d, M.inv d} forms ONE M'.nxt-cycle!
  -- Let T be the set of darts x ∈ M.D such that:
  -- if P x then S ⟨x, hx⟩, else (∃ z ∈ D', S z ∧ (M.nxt.SameCycle d z ∨ M.nxt.SameCycle (M.inv d) z))
  let hasFace : Prop := ∃ z : M'.D, S z ∧ (M.nxt.SameCycle d z.1 ∨ M.nxt.SameCycle (M.inv d) z.1)
  let T : M.D → Prop := fun x => if hx : P x then S ⟨x, hx⟩ else hasFace
  -- Show T is closed under M.inv and M.nxt!
  -- First, check that M'.nxt connects all darts in (orbit d ∪ orbit (inv d)) \ {d, inv d}:
  let nxt_m := M.nxt * Equiv.swap d (M.inv d)
  let q1 := spliceOut nxt_m d
  let q2 := spliceOut q1 (M.inv d)
  have hq2_sub : ∀ (z : M'.D), (M'.nxt z).1 = q2 z.1 := fun _ => rfl
  -- Key fact: if z : M'.D has M.nxt z.1 ∈ {d, M.inv d}, then M'.nxt z is in orbit d ∪ orbit (inv d)
  -- Wait: show directly that if z : M'.D satisfies S z, then T (M.nxt z.1) holds, and if hasFace holds, then T (M.nxt d) and T (M.nxt (M.inv d)) hold!
  have hS_closed_orbit : ∀ (z w : M'.D), (M.nxt.SameCycle d z.1 ∨ M.nxt.SameCycle (M.inv d) z.1) →
      (M.nxt.SameCycle d w.1 ∨ M.nxt.SameCycle (M.inv d) w.1) → S z → S w := by
    -- All darts in (orbit d ∪ orbit (inv d)) \ {d, inv d} are in the SAME M'.nxt-cycle!
    have hnm_orb : orbit nxt_m d = orbit M.nxt d ∪ orbit M.nxt (M.inv d) :=
      (sameCycle_mul_swap_of_not_sameCycle M.nxt hd).2
    -- Prove that for any u : M'.D in orbit nxt_m d, S u ↔ S (M'.nxt u), and q2 maps orbit nxt_m d \ {d, inv d} in one cycle
    -- Actually, by induction along nxt_m^k z.1 (skipping d and inv d), every step in M'.nxt stays in S!
    have hstep_nm : ∀ u : M'.D,
        (∀ h : nxt_m u.1 ≠ d ∧ nxt_m u.1 ≠ M.inv d, M'.nxt u = ⟨nxt_m u.1, h⟩) ∧
        (∀ (_ : nxt_m u.1 = d) (h2 : nxt_m d ≠ M.inv d), M'.nxt u = ⟨nxt_m d, by
          refine ⟨?_, h2⟩
          intro heq; exact hd ⟨-1, by simpa [nxt_m] using (congrArg (⇑M.nxt⁻¹) heq).symm⟩⟩) ∧
        (∀ (_ : nxt_m u.1 = d) (h2 : nxt_m d = M.inv d), M'.nxt u = ⟨nxt_m (M.inv d), by
          have hne1 : nxt_m (M.inv d) ≠ d := by
            intro heq
            have h1 : M.nxt d = d := by simpa [nxt_m] using heq
            have h2' : M.nxt (M.inv d) = M.inv d := by simpa [nxt_m] using h2
            rcases hrem with ⟨w, hw1, hw2⟩
            have hall := ((connected_iff_closed M).mp hconn).2 (fun a => a = d ∨ a = M.inv d) ⟨d, Or.inl rfl⟩
              (fun a ha => by rcases ha with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
              (fun a ha => by rcases ha with rfl | rfl; exact Or.inl h1; exact Or.inr h2') w
            rcases hall with rfl | rfl <;> contradiction
          have hne2 : nxt_m (M.inv d) ≠ M.inv d := by
            intro heq; exact hd ⟨1, by simpa [nxt_m] using heq⟩
          exact ⟨hne1, hne2⟩⟩) ∧
        (∀ (_ : nxt_m u.1 = M.inv d) (h2 : nxt_m (M.inv d) ≠ d), M'.nxt u = ⟨nxt_m (M.inv d), by
          refine ⟨h2, ?_⟩
          intro heq; exact hd ⟨1, by simpa [nxt_m] using heq⟩⟩) ∧
        (∀ (_ : nxt_m u.1 = M.inv d) (h2 : nxt_m (M.inv d) = d), M'.nxt u = ⟨nxt_m d, by
          have hne1 : nxt_m d ≠ d := by
            intro heq; exact hd ⟨-1, by simpa [nxt_m] using (congrArg (⇑M.nxt⁻¹) heq).symm⟩
          have hne2 : nxt_m d ≠ M.inv d := by
            intro heq
            have h1 : M.nxt d = d := by simpa [nxt_m] using h2
            have h2' : M.nxt (M.inv d) = M.inv d := by simpa [nxt_m] using heq
            rcases hrem with ⟨w, hw1, hw2⟩
            have hall := ((connected_iff_closed M).mp hconn).2 (fun a => a = d ∨ a = M.inv d) ⟨d, Or.inl rfl⟩
              (fun a ha => by rcases ha with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
              (fun a ha => by rcases ha with rfl | rfl; exact Or.inl h1; exact Or.inr h2') w
            rcases hall with rfl | rfl <;> contradiction
          exact ⟨hne1, hne2⟩⟩) := by
      intro ⟨u, hu1, hu2⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        apply Subtype.ext; change q2 u = nxt_m u
        have hne1 : u ≠ nxt_m⁻¹ d := fun h => h1 (by have := congrArg nxt_m h; simpa using this)
        have hq1u : q1 u = nxt_m u := spliceOut_other nxt_m d u hu1 hne1
        have hne2 : u ≠ q1⁻¹ (M.inv d) := fun h => h2 (by
          have := congrArg q1 h; rw [perm_apply_inv, hq1u] at this; exact this)
        rw [spliceOut_other q1 (M.inv d) u hu2 hne2, hq1u]
      · intro h1 h2
        apply Subtype.ext; change q2 u = nxt_m d
        have hu_eq : u = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv]; exact h1
        have hq1u : q1 u = nxt_m d := by rw [hu_eq, spliceOut_pred]
        have hne2 : u ≠ q1⁻¹ (M.inv d) := fun h => h2 (by
          have := congrArg q1 h; rw [perm_apply_inv, hq1u] at this; exact this)
        rw [spliceOut_other q1 (M.inv d) u hu2 hne2, hq1u]
      · intro h1 h2
        apply Subtype.ext; change q2 u = nxt_m (M.inv d)
        have hu_eq : u = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv]; exact h1
        have hq1u : q1 u = M.inv d := by rw [hu_eq, spliceOut_pred, h2]
        have hu_q1 : u = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1u]
        rw [hu_q1, spliceOut_pred]
        have hne : M.inv d ≠ nxt_m⁻¹ d := by
          intro h
          have h1' : M.nxt d = d := by have := congrArg nxt_m h; rw [perm_apply_inv] at this; simpa [nxt_m] using this
          have h2' : M.nxt (M.inv d) = M.inv d := by simpa [nxt_m] using h2
          rcases hrem with ⟨w, hw1, hw2⟩
          have hall := ((connected_iff_closed M).mp hconn).2 (fun a => a = d ∨ a = M.inv d) ⟨d, Or.inl rfl⟩
            (fun a ha => by rcases ha with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
            (fun a ha => by rcases ha with rfl | rfl; exact Or.inl h1'; exact Or.inr h2') w
          rcases hall with rfl | rfl <;> contradiction
        exact spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hne
      · intro h1 h2
        apply Subtype.ext; change q2 u = nxt_m (M.inv d)
        have hne1 : u ≠ nxt_m⁻¹ d := fun h => (M.inv_ne d) (by
          have := congrArg nxt_m h; rw [perm_apply_inv, h1] at this; exact this)
        have hq1u : q1 u = M.inv d := by rw [spliceOut_other nxt_m d u hu1 hne1, h1]
        have hu_q1 : u = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1u]
        rw [hu_q1, spliceOut_pred]
        have hne : M.inv d ≠ nxt_m⁻¹ d := fun h => h2 (by
          have := congrArg nxt_m h; rw [perm_apply_inv] at this; exact this)
        exact spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hne
      · intro h1 h2
        apply Subtype.ext; change q2 u = nxt_m d
        have hne1 : u ≠ nxt_m⁻¹ d := fun h => (M.inv_ne d) (by
          have := congrArg nxt_m h; rw [perm_apply_inv, h1] at this; exact this)
        have hq1u : q1 u = M.inv d := by rw [spliceOut_other nxt_m d u hu1 hne1, h1]
        have hu_q1 : u = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1u]
        rw [hu_q1, spliceOut_pred]
        have hinv_eq : M.inv d = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv]; exact h2
        rw [hinv_eq, spliceOut_pred]
    -- Now prove by induction on n: if S u, and (nxt_m ^ n) u.1 satisfies P, then S ⟨(nxt_m ^ n) u.1, _⟩!
    have hwalk : ∀ (n : ℕ) (u : M'.D), S u →
        ∀ (hP : P ((nxt_m ^ n) u.1)), S ⟨(nxt_m ^ n) u.1, hP⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hPn
        cases n with
        | zero => exact hu
        | succ m =>
          by_cases h1 : nxt_m u.1 = d
          · by_cases h2 : nxt_m d = M.inv d
            · cases m with
              | zero => exact (hPn.1 (by simpa using h1)).elim
              | succ m' =>
                cases m' with
                | zero =>
                  have heq : (nxt_m ^ 2) u.1 = M.inv d := by
                    rw [pow_succ', Equiv.Perm.mul_apply, pow_one, h1, h2]
                  exact (hPn.2 heq).elim
                | succ m'' =>
                  have hnext := (hstep_nm u).2.2.1 h1 h2
                  have hSnext : S (M'.nxt u) := hnxt u hu
                  have hpow_eq : (nxt_m ^ (m'' + 3)) u.1 = (nxt_m ^ m'') (M'.nxt u).1 := by
                    calc (nxt_m ^ (m'' + 3)) u.1
                        = (nxt_m ^ m'') (nxt_m (nxt_m (nxt_m u.1))) := by
                          simp only [pow_add, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
                      _ = (nxt_m ^ m'') (nxt_m (M.inv d)) := by rw [h1, h2]
                      _ = (nxt_m ^ m'') (M'.nxt u).1 := by rw [hnext]
                  have hPm'' : P ((nxt_m ^ m'') (M'.nxt u).1) := hpow_eq ▸ hPn
                  have hres := ih m'' (by omega) (M'.nxt u) hSnext hPm''
                  have hsub : (⟨(nxt_m ^ (m'' + 3)) u.1, hPn⟩ : M'.D) =
                      ⟨(nxt_m ^ m'') (M'.nxt u).1, hPm''⟩ := Subtype.ext hpow_eq
                  rw [hsub]; exact hres
            · cases m with
              | zero => exact (hPn.1 (by simpa using h1)).elim
              | succ m' =>
                have hnext := (hstep_nm u).2.1 h1 h2
                have hSnext : S (M'.nxt u) := hnxt u hu
                have hpow_eq : (nxt_m ^ (m' + 2)) u.1 = (nxt_m ^ m') (M'.nxt u).1 := by
                  calc (nxt_m ^ (m' + 2)) u.1
                      = (nxt_m ^ m') (nxt_m (nxt_m u.1)) := by
                        simp only [pow_add, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
                    _ = (nxt_m ^ m') (nxt_m d) := by rw [h1]
                    _ = (nxt_m ^ m') (M'.nxt u).1 := by rw [hnext]
                have hPm' : P ((nxt_m ^ m') (M'.nxt u).1) := hpow_eq ▸ hPn
                have hres := ih m' (by omega) (M'.nxt u) hSnext hPm'
                have hsub : (⟨(nxt_m ^ (m' + 2)) u.1, hPn⟩ : M'.D) =
                    ⟨(nxt_m ^ m') (M'.nxt u).1, hPm'⟩ := Subtype.ext hpow_eq
                rw [hsub]; exact hres
          · by_cases h2 : nxt_m u.1 = M.inv d
            · by_cases h3 : nxt_m (M.inv d) = d
              · cases m with
                | zero => exact (hPn.2 (by simpa using h2)).elim
                | succ m' =>
                  cases m' with
                  | zero =>
                    have heq : (nxt_m ^ 2) u.1 = d := by
                      rw [pow_succ', Equiv.Perm.mul_apply, pow_one, h2, h3]
                    exact (hPn.1 heq).elim
                  | succ m'' =>
                    have hnext := (hstep_nm u).2.2.2.2 h2 h3
                    have hSnext : S (M'.nxt u) := hnxt u hu
                    have hpow_eq : (nxt_m ^ (m'' + 3)) u.1 = (nxt_m ^ m'') (M'.nxt u).1 := by
                      calc (nxt_m ^ (m'' + 3)) u.1
                          = (nxt_m ^ m'') (nxt_m (nxt_m (nxt_m u.1))) := by
                            simp only [pow_add, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
                        _ = (nxt_m ^ m'') (nxt_m d) := by rw [h2, h3]
                        _ = (nxt_m ^ m'') (M'.nxt u).1 := by rw [hnext]
                    have hPm'' : P ((nxt_m ^ m'') (M'.nxt u).1) := hpow_eq ▸ hPn
                    have hres := ih m'' (by omega) (M'.nxt u) hSnext hPm''
                    have hsub : (⟨(nxt_m ^ (m'' + 3)) u.1, hPn⟩ : M'.D) =
                        ⟨(nxt_m ^ m'') (M'.nxt u).1, hPm''⟩ := Subtype.ext hpow_eq
                    rw [hsub]; exact hres
              · cases m with
                | zero => exact (hPn.2 (by simpa using h2)).elim
                | succ m' =>
                  have hnext := (hstep_nm u).2.2.2.1 h2 h3
                  have hSnext : S (M'.nxt u) := hnxt u hu
                  have hpow_eq : (nxt_m ^ (m' + 2)) u.1 = (nxt_m ^ m') (M'.nxt u).1 := by
                    calc (nxt_m ^ (m' + 2)) u.1
                        = (nxt_m ^ m') (nxt_m (nxt_m u.1)) := by
                          simp only [pow_add, pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
                      _ = (nxt_m ^ m') (nxt_m (M.inv d)) := by rw [h2]
                      _ = (nxt_m ^ m') (M'.nxt u).1 := by rw [hnext]
                  have hPm' : P ((nxt_m ^ m') (M'.nxt u).1) := hpow_eq ▸ hPn
                  have hres := ih m' (by omega) (M'.nxt u) hSnext hPm'
                  have hsub : (⟨(nxt_m ^ (m' + 2)) u.1, hPn⟩ : M'.D) =
                      ⟨(nxt_m ^ m') (M'.nxt u).1, hPm'⟩ := Subtype.ext hpow_eq
                  rw [hsub]; exact hres
            · have hnext := (hstep_nm u).1 ⟨h1, h2⟩
              have hSnext : S (M'.nxt u) := hnxt u hu
              have hpow_eq : (nxt_m ^ (m + 1)) u.1 = (nxt_m ^ m) (M'.nxt u).1 := by
                rw [hnext, pow_succ, Equiv.Perm.mul_apply]
              have hPm : P ((nxt_m ^ m) (M'.nxt u).1) := hpow_eq ▸ hPn
              have hres := ih m (by omega) (M'.nxt u) hSnext hPm
              have hsub : (⟨(nxt_m ^ (m + 1)) u.1, hPn⟩ : M'.D) =
                  ⟨(nxt_m ^ m) (M'.nxt u).1, hPm⟩ := Subtype.ext hpow_eq
              rw [hsub]; exact hres
    intro z w hz hw hSz
    have hz_orb : z.1 ∈ orbit nxt_m d := by
      rw [hnm_orb, Finset.mem_union, mem_orbit, mem_orbit]; exact hz
    have hw_orb : w.1 ∈ orbit nxt_m d := by
      rw [hnm_orb, Finset.mem_union, mem_orbit, mem_orbit]; exact hw
    have hsc : nxt_m.SameCycle z.1 w.1 := (mem_orbit.mp hz_orb).symm.trans (mem_orbit.mp hw_orb)
    rcases (sameCycle_iff_exists_nat nxt_m).mp hsc with ⟨n, hn⟩
    have hres := hwalk n z hSz (hn.symm ▸ w.2)
    have hsub : w = ⟨(nxt_m ^ n) z.1, hn.symm ▸ w.2⟩ := Subtype.ext hn.symm
    rw [hsub]; exact hres
  -- Now prove T is nonempty and closed under M.inv and M.nxt!
  have hT_ne : ∃ x, T x := ⟨x0.1, by dsimp only [T]; rw [dif_pos x0.2]; exact hx0⟩
  have hT_inv : ∀ x, T x → T (M.inv x) := by
    intro x hx
    by_cases hPx : P x
    · have hPix : P (M.inv x) := by
        refine ⟨fun h => hPx.2 (by rw [← h, M.inv_apply_inv]), fun h => hPx.1 (M.inv.injective h)⟩
      simp only [T, dif_pos hPx] at hx
      simp only [T, dif_pos hPix]
      exact hinv ⟨x, hPx⟩ hx
    · have hPix : ¬ P (M.inv x) := by
        simp only [P, not_and_or, not_not] at hPx ⊢
        rcases hPx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (M.inv_apply_inv d)
      simp only [T, dif_neg hPx] at hx
      simp only [T, dif_neg hPix]
      exact hx
  have hT_nxt : ∀ x, T x → T (M.nxt x) := by
    intro x hx
    by_cases hPx : P x
    · simp only [T, dif_pos hPx] at hx
      by_cases hPnx : P (M.nxt x)
      · simp only [T, dif_pos hPnx]
        -- Since P x and P (M.nxt x), M'.nxt ⟨x, hPx⟩ = ⟨M.nxt x, hPnx⟩!
        have hnm_x : nxt_m x = M.nxt x := by
          change M.nxt (Equiv.swap d (M.inv d) x) = M.nxt x
          rw [Equiv.swap_apply_of_ne_of_ne hPx.1 hPx.2]
        have hne1 : x ≠ nxt_m⁻¹ d := fun h => hPnx.1 (by
          have := congrArg nxt_m h; rw [perm_apply_inv, hnm_x] at this; exact this)
        have hq1x : q1 x = M.nxt x := by rw [spliceOut_other nxt_m d x hPx.1 hne1, hnm_x]
        have hne2 : x ≠ q1⁻¹ (M.inv d) := fun h => hPnx.2 (by
          have := congrArg q1 h; rw [perm_apply_inv, hq1x] at this; exact this)
        have hq2x : q2 x = M.nxt x := by rw [spliceOut_other q1 (M.inv d) x hPx.2 hne2, hq1x]
        have heq : M'.nxt ⟨x, hPx⟩ = ⟨M.nxt x, hPnx⟩ := Subtype.ext hq2x
        rw [← heq]
        exact hnxt ⟨x, hPx⟩ hx
      · simp only [T, dif_neg hPnx]
        simp only [P, not_and_or, not_not] at hPnx
        refine ⟨⟨x, hPx⟩, hx, ?_⟩
        rcases hPnx with h1 | h2
        · left; exact ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) h1).symm⟩
        · right; exact ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) h2).symm⟩
    · simp only [T, dif_neg hPx] at hx
      by_cases hPnx : P (M.nxt x)
      · simp only [T, dif_pos hPnx]
        rcases hx with ⟨z, hSz, hz⟩
        simp only [P, not_and_or, not_not] at hPx
        have hnx : M.nxt.SameCycle d (M.nxt x) ∨ M.nxt.SameCycle (M.inv d) (M.nxt x) := by
          rcases hPx with rfl | rfl
          · left; exact ⟨1, by simp⟩
          · right; exact ⟨1, by simp⟩
        exact hS_closed_orbit z ⟨M.nxt x, hPnx⟩ hz hnx hSz
      · simp only [T, dif_neg hPnx]; exact hx
  have hall := ((connected_iff_closed M).mp hconn).2 T hT_ne hT_inv hT_nxt y.1
  dsimp only [T] at hall
  rw [dif_pos y.2] at hall
  exact hall

/-- Euler upper bound for EVERY connected combinatorial map: `2 * V + 2 * F ≤ |D| + 4`. -/
theorem euler_le (M : CombMap X) (hconn : M.Connected) :
    2 * M.V + 2 * M.F ≤ M.cardD + 4 := by
  -- Strong induction on M.cardD!
  suffices h : ∀ (n : ℕ) (M : CombMap X), M.cardD = n → M.Connected →
      2 * M.V + 2 * M.F ≤ M.cardD + 4 from h M.cardD M rfl hconn
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hcard hconn
    -- Case 1: M.F ≥ 2 → peel an edge separating two distinct nxt-cycles!
    by_cases hF : 2 ≤ M.F
    · -- Since M is connected and M.F ≥ 2, there exists d with ¬ M.nxt.SameCycle d (M.inv d)
      have hex : ∃ d : M.D, ¬ M.nxt.SameCycle d (M.inv d) := by
        by_contra hall
        push Not at hall
        rcases hconn.1 with ⟨d0⟩
        have hclosed := ((connected_iff_closed M).mp hconn).2 (fun x => M.nxt.SameCycle d0 x)
          ⟨d0, Equiv.Perm.SameCycle.refl M.nxt d0⟩
          (fun x hx => hx.trans (hall x))
          (fun x hx => hx.trans ⟨1, by simp⟩)
        have hF1 : M.F = 1 := by
          unfold F numCycles
          have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d0} := by
            ext C
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨x, rfl⟩; exact (orbit_eq_iff.mpr (hclosed x)).symm
            · rintro rfl; exact ⟨d0, rfl⟩
          rw [himg, Finset.card_singleton]
        omega
      rcases hex with ⟨d, hd⟩
      by_cases hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d
      · have hcard' := M.peel_cardD d hd hconn hrem
        have hF' := M.peel_F d hd hconn hrem
        have hV' := M.peel_V d hd hconn hrem
        have hconn' := M.peel_connected d hd hconn hrem
        have hih := ih (M.peel d hd hconn hrem).cardD (by omega) (M.peel d hd hconn hrem) rfl hconn'
        omega
      · -- M.D = {d, M.inv d}, so cardD = 2, F = 2, V = 1!
        push Not at hrem
        have hset : (Finset.univ : Finset M.D) = {d, M.inv d} := by
          ext x
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          by_cases hxd : x = d
          · exact Or.inl hxd
          · exact Or.inr (hrem x hxd)
        have hcard2 : M.cardD = 2 := by
          unfold cardD; rw [← Finset.card_univ, hset, Finset.card_pair (M.inv_ne d).symm]
        have hF_le : M.F ≤ 2 := by
          unfold F numCycles
          have := Finset.card_image_le (f := orbit M.nxt) (s := Finset.univ)
          rw [Finset.card_univ] at this
          unfold cardD at hcard2; omega
        have hV_le : M.V ≤ 1 := by
          -- Since M.nxt d = d and M.nxt (M.inv d) = M.inv d, M.vn = M.inv has 1 cycle!
          have hnxtd : M.nxt d = d := by
            have := hrem (M.nxt d)
            by_cases h1 : M.nxt d = d
            · exact h1
            · exfalso; exact hd ⟨1, by simpa using this h1⟩
          have hnxtid : M.nxt (M.inv d) = M.inv d := by
            have := hrem (M.nxt (M.inv d))
            by_cases h1 : M.nxt (M.inv d) = d
            · exfalso; exact hd ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) h1).symm⟩
            · exact this h1
          have hvn_eq : M.vn = M.inv := by
            ext x
            have hx : x = d ∨ x = M.inv d := by
              by_cases h1 : x = d; exact Or.inl h1; exact Or.inr (hrem x h1)
            rcases hx with rfl | rfl
            · exact hnxtid
            · change M.nxt (M.inv (M.inv d)) = M.inv (M.inv d); rw [M.inv_apply_inv, hnxtd]
          have hV1 : 2 * M.V = M.cardD := by
            unfold V cardD; rw [hvn_eq]; exact card_even_of_fpf_involution M.inv M.inv_inv M.inv_ne
          omega
        omega
    -- Case 2: M.F ≤ 1! Check M.V!
    · by_cases hV : 2 ≤ M.V
      · -- Apply the EXACT same peeling argument to M.dual (which has M.dual.F = M.V ≥ 2)!
        have hconn_d := M.dual_connected hconn
        have hex : ∃ d : M.dual.D, ¬ M.dual.nxt.SameCycle d (M.dual.inv d) := by
          by_contra hall
          push Not at hall
          rcases hconn_d.1 with ⟨d0⟩
          have hclosed := ((connected_iff_closed M.dual).mp hconn_d).2 (fun x => M.dual.nxt.SameCycle d0 x)
            ⟨d0, Equiv.Perm.SameCycle.refl M.dual.nxt d0⟩
            (fun x hx => hx.trans (hall x))
            (fun x hx => hx.trans ⟨1, by simp⟩)
          have hF1 : M.dual.F = 1 := by
            unfold F numCycles
            have himg : Finset.univ.image (orbit M.dual.nxt) = {orbit M.dual.nxt d0} := by
              ext C
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨x, rfl⟩; exact (orbit_eq_iff.mpr (hclosed x)).symm
              · rintro rfl; exact ⟨d0, rfl⟩
            rw [himg, Finset.card_singleton]
          rw [M.dual_F] at hF1
          omega
        rcases hex with ⟨d, hd⟩
        by_cases hrem : ∃ x : M.dual.D, x ≠ d ∧ x ≠ M.dual.inv d
        · have hcard' := M.dual.peel_cardD d hd hconn_d hrem
          have hF' := M.dual.peel_F d hd hconn_d hrem
          have hV' := M.dual.peel_V d hd hconn_d hrem
          have hconn' := M.dual.peel_connected d hd hconn_d hrem
          rw [M.dual_cardD] at hcard'
          rw [M.dual_F] at hF'
          rw [M.dual_V] at hV'
          have hih := ih (M.dual.peel d hd hconn_d hrem).cardD (by omega) (M.dual.peel d hd hconn_d hrem) rfl hconn'
          omega
        · -- cardD = 2, V ≤ 2, F ≤ 1 ⇒ 2V + 2F ≤ 6 = cardD + 4!
          push Not at hrem
          let d' : M.D := d
          have hset : (Finset.univ : Finset M.D) = {d', M.inv d'} := by
            ext x
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            by_cases hxd : x = d'; exact Or.inl hxd; exact Or.inr (hrem x hxd)
          have hcard2 : M.cardD = 2 := by
            unfold cardD; rw [← Finset.card_univ, hset, Finset.card_pair (M.inv_ne d').symm]
          have hV_le : M.V ≤ 2 := by
            unfold V numCycles
            have := Finset.card_image_le (f := orbit M.vn) (s := Finset.univ)
            rw [Finset.card_univ] at this
            unfold cardD at hcard2; omega
          omega
      · -- Both M.F ≤ 1 and M.V ≤ 1! Then 2*V + 2*F ≤ 4 ≤ cardD + 4!
        omega

end CombMap

/-! ## Section 3: Free-group word algebra, spur deletion, planar factorization, and bouquet construction -/

namespace CombMap

variable {X : Type*}

lemma wordOfList_nil (M : CombMap X) : M.wordOfList [] = 1 := rfl

lemma wordOfList_append (M : CombMap X) (L1 L2 : List M.D) :
    M.wordOfList (L1 ++ L2) = M.wordOfList L1 * M.wordOfList L2 := by
  simp [wordOfList, FreeGroup.mul_mk]

lemma wordOfList_singleton_inv (M : CombMap X) (d : M.D) :
    M.wordOfList [M.inv d] = (M.wordOfList [d])⁻¹ := by
  simp only [wordOfList, List.map_cons, List.map_nil, M.lbl_inv]
  rfl

lemma norm_wordOfList_le [DecidableEq X] (M : CombMap X) (L : List M.D) :
    FreeGroup.norm (M.wordOfList L) ≤ L.length := by
  unfold wordOfList FreeGroup.norm
  rw [FreeGroup.toWord_mk]
  have hstep : ∀ {w1 w2 : List (X × Bool)}, FreeGroup.Red.Step w1 w2 → w2.length ≤ w1.length := by
    intro w1 w2 h
    cases h
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hred : ∀ {w1 w2 : List (X × Bool)}, FreeGroup.Red w1 w2 → w2.length ≤ w1.length := by
    intro w1 w2 h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact le_trans (hstep hs) ih
  have := hred (FreeGroup.reduce.red (L := L.map M.lbl))
  simpa using this

/-- Splitting `cycleList p d` at an element `x ∈ cycleList p d` expresses `cycleList p x` as `[x] ++ B ++ A`. -/
lemma cycleList_split {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (d x : α) (hx : p.SameCycle d x) :
    ∃ A B : List α,
      cycleList p d = A ++ [x] ++ B ∧
      cycleList p x = [x] ++ B ++ A := by
  have hxmem : x ∈ cycleList p d := (mem_cycleList_iff p d x).mpr hx
  rw [cycleList, List.mem_map] at hxmem
  rcases hxmem with ⟨k, hk, hkx⟩
  rw [List.mem_range] at hk
  set m := (orbit p d).card
  have hm : (p ^ m) d = d := pow_orbit_card p d
  have horb_eq : (orbit p x).card = m := by
    rw [orbit_eq_iff.mpr hx.symm]
  let A := (List.range k).map (fun i => (p ^ i) d)
  let B := (List.range (m - 1 - k)).map (fun j => (p ^ (k + 1 + j)) d)
  have hAlen : A.length = k := by simp [A]
  have hBlen : B.length = m - 1 - k := by simp [B]
  refine ⟨A, B, ?_, ?_⟩
  · apply List.ext_getElem
    · simp only [cycleList_length, List.length_append, List.length_cons, List.length_nil, hAlen, hBlen]
      omega
    · intro i hi1 hi2
      simp only [cycleList, List.getElem_map, List.getElem_range]
      rw [List.getElem_append]
      split_ifs with h1
      · rw [List.getElem_append]
        split_ifs with h2
        · simp [A]
        · have heq : i = k := by simp only [List.length_append, List.length_cons, List.length_nil, hAlen] at h1 h2; omega
          subst heq
          simp only [hAlen, Nat.sub_self, List.getElem_cons_zero]
          exact hkx
      · simp only [List.length_append, List.length_cons, List.length_nil, hAlen] at h1
        simp only [B, List.getElem_map, List.getElem_range, List.length_append, List.length_cons,
          List.length_nil, hAlen]
        congr 2; omega
  · apply List.ext_getElem
    · simp only [cycleList_length, horb_eq, List.length_append, List.length_cons, List.length_nil, hAlen, hBlen]
      omega
    · intro i hi1 hi2
      simp only [cycleList, List.getElem_map, List.getElem_range]
      have hpx : (p ^ i) x = (p ^ (k + i)) d := by
        rw [← hkx, ← Equiv.Perm.mul_apply, ← pow_add, add_comm]
      rw [hpx, List.getElem_append]
      split_ifs with h1
      · rw [List.getElem_append]
        split_ifs with h2
        · have hi0 : i = 0 := by simp at h2; omega
          subst hi0; simpa using hkx
        · simp only [List.length_cons, List.length_nil] at h2
          simp only [B, List.getElem_map, List.getElem_range, List.length_cons, List.length_nil]
          congr 2; omega
      · simp only [List.length_append, List.length_cons, List.length_nil, hBlen] at h1
        simp only [A, List.getElem_map, List.getElem_range, List.length_append, List.length_cons,
          List.length_nil, hBlen]
        have hmod : k + i = m + (i - (1 + (m - 1 - k))) := by
          simp only [cycleList_length, horb_eq] at hi1; omega
        rw [hmod, add_comm, pow_add, Equiv.Perm.mul_apply, hm]

lemma wordOfCycle_conj (M : CombMap X) {d x : M.D} (hx : M.nxt.SameCycle d x) :
    ∃ u : FreeGroup X, M.wordOfCycle x = u⁻¹ * M.wordOfCycle d * u := by
  rcases cycleList_split M.nxt d x hx with ⟨A, B, h1, h2⟩
  refine ⟨M.wordOfList A, ?_⟩
  unfold wordOfCycle
  rw [h1, h2]
  simp only [wordOfList_append]
  group

lemma wordOfCycle_eq_one_iff (M : CombMap X) {d x : M.D} (hx : M.nxt.SameCycle d x) :
    M.wordOfCycle x = 1 ↔ M.wordOfCycle d = 1 := by
  rcases M.wordOfCycle_conj hx with ⟨u, hu⟩
  rw [hu]
  constructor
  · intro h
    have h1 := congrArg (fun z => u * z * u⁻¹) h
    simpa [mul_assoc] using h1
  · intro h
    rw [h]; group

/-- Spur deletion: delete a consecutive pair `(d, M.inv d)` on a `nxt`-cycle of length ≥ 3. -/
noncomputable abbrev delSpur (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) : CombMap X :=
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let q1 := spliceOut M.nxt d
  let q2 := spliceOut q1 (M.inv d)
  have hq2_d : q2 d = d := by
    have hq1_d : q1 d = d := spliceOut_self M.nxt d
    have hne1 : d ≠ M.inv d := (M.inv_ne d).symm
    have hne2 : d ≠ q1⁻¹ (M.inv d) := by
      intro h; have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1_d] at this; exact hne1 this
    rw [spliceOut_other q1 (M.inv d) d hne1 hne2, hq1_d]
  have hq2_invd : q2 (M.inv d) = M.inv d := spliceOut_self q1 (M.inv d)
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hq2_d), fun h => h2 (h ▸ hq2_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (q2.injective (h.trans hq2_d.symm)),
        fun h => h2 (q2.injective (h.trans hq2_invd.symm))⟩
  have hP_inv : ∀ x, P (M.inv x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ rfl), fun h => h1 (by rw [h, M.inv_apply_inv])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by have := congrArg M.inv h; simpa [M.inv_apply_inv] using this),
        fun h => h1 (M.inv.injective h)⟩
  { D := {x : M.D // P x}
    inv := M.inv.subtypePerm hP_inv
    inv_inv := by ext x; exact M.inv_apply_inv x.1
    inv_ne := fun x h => M.inv_ne x.1 (congrArg Subtype.val h)
    nxt := q2.subtypePerm hP_q2
    lbl := fun x => M.lbl x.1
    lbl_inv := fun x => M.lbl_inv x.1 }

lemma delSpur_cardD (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) :
    (M.delSpur d hspur hlong).cardD + 2 = M.cardD := by
  change Fintype.card {x : M.D // x ≠ d ∧ x ≠ M.inv d} + 2 = Fintype.card M.D
  have hsplit := Fintype.card_subtype_compl (fun x : M.D => x ≠ d ∧ x ≠ M.inv d)
  have hpair : Fintype.card {x : M.D // ¬ (x ≠ d ∧ x ≠ M.inv d)} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ (x ≠ d ∧ x ≠ M.inv d))) = {d, M.inv d} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  omega

lemma delSpur_F (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) :
    (M.delSpur d hspur hlong).F = M.F := by
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let q1 := spliceOut M.nxt d
  let q2 := spliceOut q1 (M.inv d)
  have hnd : M.nxt d ≠ d := by rw [hspur]; exact M.inv_ne d
  have hq1_cnt : numCycles q1 = M.F + 1 := numCycles_spliceOut M.nxt hnd
  have hq1_invd : q1 (M.inv d) ≠ M.inv d := by
    have hne : M.inv d ≠ M.nxt⁻¹ d := fun h => hlong (by
      have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this)
    rw [spliceOut_other M.nxt d (M.inv d) (M.inv_ne d) hne]
    intro h; exact M.inv_ne d (M.nxt.injective (hspur.trans h.symm)).symm
  have hq2_cnt : numCycles q2 = numCycles q1 + 1 := numCycles_spliceOut q1 hq1_invd
  have hq2_d : q2 d = d := by
    have hq1_d : q1 d = d := spliceOut_self M.nxt d
    have hne1 : d ≠ M.inv d := (M.inv_ne d).symm
    have hne2 : d ≠ q1⁻¹ (M.inv d) := fun h => hne1 (by
      have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1_d] at this; exact this)
    rw [spliceOut_other q1 (M.inv d) d hne1 hne2, hq1_d]
  have hq2_invd : q2 (M.inv d) = M.inv d := spliceOut_self q1 (M.inv d)
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hq2_d), fun h => h2 (h ▸ hq2_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (q2.injective (h.trans hq2_d.symm)),
        fun h => h2 (q2.injective (h.trans hq2_invd.symm))⟩
  have hfix : ∀ x, ¬ P x → q2 x = x := by
    intro x hx; simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl; exact hq2_d; exact hq2_invd
  have hsplit := numCycles_of_fixes_compl q2 P hP_q2 hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d, M.inv d} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  have hF' : (M.delSpur d hspur hlong).F = numCycles (q2.subtypePerm hP_q2) := rfl
  omega

lemma delSpur_V (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) :
    (M.delSpur d hspur hlong).V + 1 = M.V := by
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  let q1 := spliceOut M.nxt d
  let q2 := spliceOut q1 (M.inv d)
  let v1 := spliceOut M.vn d
  have hv_d : M.vn d ≠ d := hlong
  have hv_invd : M.vn (M.inv d) = M.inv d := by
    change M.nxt (M.inv (M.inv d)) = M.inv d; rw [M.inv_apply_inv, hspur]
  have hv1_cnt : numCycles v1 = M.V + 1 := numCycles_spliceOut M.vn hv_d
  have hv1_d : v1 d = d := spliceOut_self M.vn d
  have hv1_invd : v1 (M.inv d) = M.inv d := by
    have hne : M.inv d ≠ M.vn⁻¹ d := fun h => (M.inv_ne d) (by
      have := congrArg (⇑M.vn) h; rw [perm_apply_inv, hv_invd] at this; exact this)
    rw [spliceOut_other M.vn d (M.inv d) (M.inv_ne d) hne, hv_invd]
  have hP_v1 : ∀ x, P (v1 x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hv1_d), fun h => h2 (h ▸ hv1_invd)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (v1.injective (h.trans hv1_d.symm)),
        fun h => h2 (v1.injective (h.trans hv1_invd.symm))⟩
  have hfix : ∀ x, ¬ P x → v1 x = x := by
    intro x hx; simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl; exact hv1_d; exact hv1_invd
  have hagree : ∀ x : {x : M.D // P x}, v1 x.1 = ((M.delSpur d hspur hlong).vn x).1 := by
    intro ⟨x, hx1, hx2⟩
    change v1 x = q2 (M.inv x)
    have hix1 : M.inv x ≠ d := fun h => hx2 (by rw [← h, M.inv_apply_inv])
    have hix2 : M.inv x ≠ M.inv d := fun h => hx1 (M.inv.injective h)
    -- Note M.nxt (M.inv x) ≠ M.inv d because M.nxt d = M.inv d and M.inv x ≠ d!
    have hnx_ne_invd : M.nxt (M.inv x) ≠ M.inv d := fun h => hix1 (M.nxt.injective (h.trans hspur.symm))
    by_cases h1 : M.nxt (M.inv x) = d
    · have hx_eq : x = M.vn⁻¹ d := by apply M.vn.injective; rw [perm_apply_inv]; exact h1
      have hix_eq : M.inv x = M.nxt⁻¹ d := by apply M.nxt.injective; rw [perm_apply_inv]; exact h1
      have hq1_ix : q1 (M.inv x) = M.inv d := by rw [hix_eq, spliceOut_pred, hspur]
      have hix_q1 : M.inv x = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1_ix]
      rw [show v1 x = M.vn d by rw [hx_eq, spliceOut_pred],
          show q2 (M.inv x) = q1 (M.inv d) by rw [hix_q1, spliceOut_pred]]
      have hne_invd : M.inv d ≠ M.nxt⁻¹ d := fun h => hlong (by
        have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this)
      rw [spliceOut_other M.nxt d (M.inv d) (M.inv_ne d) hne_invd]
      rfl
    · have hx_ne : x ≠ M.vn⁻¹ d := fun h => h1 (by
        have := congrArg (⇑M.vn) h; rw [perm_apply_inv] at this; exact this)
      have hix_ne : M.inv x ≠ M.nxt⁻¹ d := fun h => h1 (by
        have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this)
      have hq1_ix : q1 (M.inv x) = M.nxt (M.inv x) := spliceOut_other M.nxt d (M.inv x) hix1 hix_ne
      have hix_ne2 : M.inv x ≠ q1⁻¹ (M.inv d) := fun h => hnx_ne_invd (by
        have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1_ix] at this; exact this)
      rw [spliceOut_other M.vn d x hx1 hx_ne, spliceOut_other q1 (M.inv d) (M.inv x) hix2 hix_ne2, hq1_ix]
      rfl
  have hperm_eq : v1.subtypePerm hP_v1 = (M.delSpur d hspur hlong).vn := by
    ext x; exact hagree x
  have hsplit := numCycles_of_fixes_compl v1 P hP_v1 hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d, M.inv d} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair (M.inv_ne d).symm]
  have hV' : (M.delSpur d hspur hlong).V = numCycles (v1.subtypePerm hP_v1) := by
    unfold V; rw [hperm_eq]
  omega

lemma delSpur_nxt_eq (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d)
    (x : (M.delSpur d hspur hlong).D) :
    ((M.delSpur d hspur hlong).nxt x).1 =
      if M.nxt x.1 = d then M.nxt (M.inv d) else M.nxt x.1 := by
  let q1 := spliceOut M.nxt d
  let q2 := spliceOut q1 (M.inv d)
  change q2 x.1 = _
  have hne_invd : M.nxt x.1 ≠ M.inv d := fun h => x.2.1 (M.nxt.injective (h.trans hspur.symm))
  split_ifs with h
  · have hx_eq : x.1 = M.nxt⁻¹ d := by apply M.nxt.injective; rw [perm_apply_inv]; exact h
    have hq1x : q1 x.1 = M.inv d := by rw [hx_eq, spliceOut_pred, hspur]
    have hx_q1 : x.1 = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1x]
    rw [show q2 x.1 = q1 (M.inv d) by rw [hx_q1, spliceOut_pred]]
    have hne_p : M.inv d ≠ M.nxt⁻¹ d := fun h' => hlong (by
      have := congrArg (⇑M.nxt) h'; rw [perm_apply_inv] at this; exact this)
    exact spliceOut_other M.nxt d (M.inv d) (M.inv_ne d) hne_p
  · have hx_ne : x.1 ≠ M.nxt⁻¹ d := fun h' => h (by
      have := congrArg (⇑M.nxt) h'; rw [perm_apply_inv] at this; exact this)
    have hq1x : q1 x.1 = M.nxt x.1 := spliceOut_other M.nxt d x.1 x.2.1 hx_ne
    have hx_ne2 : x.1 ≠ q1⁻¹ (M.inv d) := fun h' => hne_invd (by
      have := congrArg (⇑q1) h'; rw [perm_apply_inv, hq1x] at this; exact this)
    rw [spliceOut_other q1 (M.inv d) x.1 x.2.2 hx_ne2, hq1x]

lemma delSpur_connected (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) (hconn : M.Connected) :
    (M.delSpur d hspur hlong).Connected := by
  let M' := M.delSpur d hspur hlong
  let P : M.D → Prop := fun x => x ≠ d ∧ x ≠ M.inv d
  have hbP : P (M.nxt (M.inv d)) := by
    refine ⟨hlong, fun h => M.inv_ne d (M.nxt.injective (hspur.trans h.symm)).symm⟩
  rw [connected_iff_closed]
  refine ⟨⟨⟨M.nxt (M.inv d), hbP⟩⟩, ?_⟩
  intro S ⟨x0, hx0⟩ hinv hnxt y
  -- Let T x = if P x then S ⟨x, hx⟩ else S ⟨M.nxt (M.inv d), hbP⟩
  let b : M'.D := ⟨M.nxt (M.inv d), hbP⟩
  let T : M.D → Prop := fun x => if hx : P x then S ⟨x, hx⟩ else S b
  have hT_ne : ∃ x, T x := ⟨x0.1, by dsimp only [T]; rw [dif_pos x0.2]; exact hx0⟩
  have hT_inv : ∀ x, T x → T (M.inv x) := by
    intro x hx
    by_cases hPx : P x
    · have hPix : P (M.inv x) := ⟨fun h => hPx.2 (by rw [← h, M.inv_apply_inv]),
        fun h => hPx.1 (M.inv.injective h)⟩
      dsimp only [T] at hx ⊢; rw [dif_pos hPx] at hx; rw [dif_pos hPix]
      exact hinv ⟨x, hPx⟩ hx
    · have hPix : ¬ P (M.inv x) := by
        simp only [P, not_and_or, not_not] at hPx ⊢
        rcases hPx with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d)
      dsimp only [T] at hx ⊢; rw [dif_neg hPx] at hx; rw [dif_neg hPix]; exact hx
  have hT_nxt : ∀ x, T x → T (M.nxt x) := by
    intro x hx
    by_cases hPx : P x
    · dsimp only [T] at hx; rw [dif_pos hPx] at hx
      by_cases hPnx : P (M.nxt x)
      · dsimp only [T]; rw [dif_pos hPnx]
        have hstep := M.delSpur_nxt_eq d hspur hlong ⟨x, hPx⟩
        have hne : M.nxt x ≠ d := hPnx.1
        rw [if_neg hne] at hstep
        have heq : M'.nxt ⟨x, hPx⟩ = ⟨M.nxt x, hPnx⟩ := Subtype.ext hstep
        rw [← heq]; exact hnxt ⟨x, hPx⟩ hx
      · dsimp only [T]; rw [dif_neg hPnx]
        have hne_invd : M.nxt x ≠ M.inv d := fun h => hPx.1 (M.nxt.injective (h.trans hspur.symm))
        have hnx_d : M.nxt x = d := by
          simp only [P, not_and_or, not_not] at hPnx
          rcases hPnx with h | h; exact h; exact (hne_invd h).elim
        have hstep := M.delSpur_nxt_eq d hspur hlong ⟨x, hPx⟩
        rw [if_pos hnx_d] at hstep
        have heq : M'.nxt ⟨x, hPx⟩ = b := Subtype.ext hstep
        rw [← heq]; exact hnxt ⟨x, hPx⟩ hx
    · dsimp only [T] at hx; rw [dif_neg hPx] at hx
      simp only [P, not_and_or, not_not] at hPx
      rcases hPx with rfl | rfl
      · dsimp only [T]; rw [dif_neg (by simp [P, hspur])]; exact hx
      · dsimp only [T]; rw [dif_pos hbP]; exact hx
  have hall := ((connected_iff_closed M).mp hconn).2 T hT_ne hT_inv hT_nxt y.1
  dsimp only [T] at hall; rw [dif_pos y.2] at hall; exact hall

lemma delSpur_isPlanar (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d) (hp : M.IsPlanar) :
    (M.delSpur d hspur hlong).IsPlanar := by
  refine ⟨M.delSpur_connected d hspur hlong hp.1, ?_⟩
  have hc := M.delSpur_cardD d hspur hlong
  have hF := M.delSpur_F d hspur hlong
  have hV := M.delSpur_V d hspur hlong
  have he := hp.2
  omega

/-- General helper: characterize `cycleList p x` by its unique recurrence `hd = x`, `step`, `last`, `nodup`. -/
lemma cycleList_eq_of_spec {α : Type*} [Fintype α] [DecidableEq α]
    (p : Equiv.Perm α) (x : α) (L : List α)
    (hne : L ≠ [])
    (hhead : L.head hne = x)
    (hnodup : L.Nodup)
    (hstep : ∀ i (hi : i + 1 < L.length), p (L[i]'(Nat.lt_of_succ_lt hi)) = L[i + 1]'hi)
    (hlast : p (L.getLast hne) = x) :
    cycleList p x = L := by
  have hget : ∀ i (hi : i < L.length), L[i]'hi = (p ^ i) x := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [pow_zero, Equiv.Perm.one_apply, ← hhead, List.head_eq_getElem]
    | succ i ih =>
      intro hi
      rw [← hstep i hi, ih (Nat.lt_of_succ_lt hi), pow_succ', Equiv.Perm.mul_apply]
  have hpm : (p ^ L.length) x = x := by
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have hL : L.getLast hne = L[L.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) :=
      List.getLast_eq_getElem hne
    rw [hL, hget (L.length - 1) (Nat.sub_lt hpos Nat.zero_lt_one)] at hlast
    rwa [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos] at hlast
  -- Show (orbit p x).card = L.length
  have hmem_iff : ∀ y, y ∈ orbit p x ↔ y ∈ L := by
    intro y
    rw [mem_orbit, sameCycle_iff_exists_nat]
    constructor
    · rintro ⟨n, rfl⟩
      rw [perm_pow_mod p x L.length hpm n]
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
      have hlt : n % L.length < L.length := Nat.mod_lt n hpos
      rw [← hget (n % L.length) hlt]
      exact List.getElem_mem hlt
    · intro hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      exact ⟨i, (hget i hi).symm⟩
  have hfinset : orbit p x = L.toFinset := by
    ext y; rw [hmem_iff, List.mem_toFinset]
  have hcard : (orbit p x).card = L.length := by
    rw [hfinset, List.toFinset_card_of_nodup hnodup]
  apply List.ext_getElem
  · rw [cycleList_length, hcard]
  · intro i hi1 hi2
    simp only [cycleList, List.getElem_map, List.getElem_range]
    exact (hget i hi2).symm

/-- Deleting a consecutive pair `(d, M.inv d)` on `cycleList M.nxt d0` removes `[d, M.inv d]` from the cycle list. -/
lemma delSpur_cycleList_outer (M : CombMap X) (d : M.D)
    (hspur : M.nxt d = M.inv d) (hlong : M.nxt (M.inv d) ≠ d)
    (d0 : M.D) (A B : List M.D)
    (hsplit : cycleList M.nxt d0 = A ++ [d, M.inv d] ++ B) :
    let M' := M.delSpur d hspur hlong
    ∃ (d0' : M'.D),
      (cycleList M'.nxt d0').map Subtype.val = A ++ B ∧
      M'.wordOfCycle d0' = M.wordOfCycle d0 ∧
      (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
        (cycleList M'.nxt x).map Subtype.val = cycleList M.nxt x.1) := by
  intro M'
  have hnodup := cycleList_nodup M.nxt d0
  rw [hsplit] at hnodup
  have hAB_ne : A ++ B ≠ [] := by
    intro h
    have hA : A = [] := (List.append_eq_nil_iff.mp h).1
    have hB : B = [] := (List.append_eq_nil_iff.mp h).2
    rw [hA, hB] at hsplit
    have hlast := cycleList_last_apply M.nxt d0
    have hd0 : d0 = d := by
      have h0 : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d0 := by
        simp [cycleList]
      have h0' : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d := by
        simp [hsplit]
      exact h0.symm.trans h0'
    have hlast' : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = M.inv d := by
      simp [hsplit]
    rw [hlast', hd0] at hlast
    exact hlong hlast
  have hP_AB : ∀ z ∈ A ++ B, z ≠ d ∧ z ≠ M.inv d := by
    intro z hz
    have hnd_perm : (A ++ B ++ [d, M.inv d]).Nodup := by
      have hperm : (A ++ [d, M.inv d] ++ B).Perm (A ++ B ++ [d, M.inv d]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left A List.perm_append_comm
      exact hperm.nodup_iff.mp hnodup
    have hdisj := List.disjoint_of_nodup_append hnd_perm
    exact ⟨fun h => hdisj hz (by simp [h]), fun h => hdisj hz (by simp [h])⟩
  let L' : List M'.D := (A ++ B).attach.map (fun z => ⟨z.1, hP_AB z.1 z.2⟩)
  have hL'_map : L'.map (fun x : M'.D => x.1) = A ++ B :=
    map_val_attach_subtype (A ++ B) hP_AB
  have hL'_len : L'.length = A.length + B.length := by
    have := congrArg List.length hL'_map
    simpa [List.length_map, List.length_append] using this
  have hL'_ne : L' ≠ [] := by
    intro h; apply hAB_ne; rw [← hL'_map, h]; rfl
  let d0' : M'.D := L'.head hL'_ne
  have hL'_nodup : L'.Nodup := by
    have hAB_nodup : (A ++ B).Nodup := by
      have hperm : (A ++ [d, M.inv d] ++ B).Perm (A ++ B ++ [d, M.inv d]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left A List.perm_append_comm
      exact (List.nodup_append.mp (hperm.nodup_iff.mp hnodup)).1
    exact List.Nodup.of_map (fun x : M'.D => x.1) (by rwa [hL'_map])
  have hL'_get : ∀ i (hi : i < L'.length), (L'[i]'hi).1 = (A ++ B)[i]'(by rw [List.length_append, ← hL'_len]; exact hi) := by
    intro i hi
    have h1 := List.getElem_map (f := fun x : M'.D => x.1) (l := L') (i := i) (h := by simpa using hi)
    rw [← h1]
    simp only [hL'_map]
  -- Helper: getElem on cycleList M.nxt d0 via hsplit
  have hcl_len : (cycleList M.nxt d0).length = A.length + 2 + B.length := by
    rw [hsplit]; simp; omega
  have hcl_A : ∀ i (hi : i < A.length),
      (cycleList M.nxt d0)[i]'(by omega) = A[i]'hi := by
    intro i hi
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> first | rfl | omega
  have hcl_d : (cycleList M.nxt d0)[A.length]'(by omega) = d := by
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    simp
  have hcl_invd : (cycleList M.nxt d0)[A.length + 1]'(by omega) = M.inv d := by
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    have h1 : A.length + 1 - A.length = 1 := by omega
    simp [h1]
  have hcl_B : ∀ j (hj : j < B.length),
      (cycleList M.nxt d0)[A.length + 2 + j]'(by omega) = B[j]'hj := by
    intro j hj
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    congr 1; omega
  have hstep : ∀ i (hi : i + 1 < L'.length), M'.nxt (L'[i]'(Nat.lt_of_succ_lt hi)) = L'[i + 1]'hi := by
    intro i hi
    apply Subtype.ext
    rw [M.delSpur_nxt_eq d hspur hlong, hL'_get i, hL'_get (i + 1)]
    by_cases h1 : i + 1 < A.length
    · have hiA : i < A.length := by omega
      rw [List.getElem_append_left hiA, List.getElem_append_left h1, ← hcl_A i hiA, ← hcl_A (i + 1) h1]
      have hsucc := cycleList_succ_getElem M.nxt d0 i (by omega)
      have hne_d : M.nxt ((cycleList M.nxt d0)[i]'(by omega)) ≠ d := by
        rw [hsucc, hcl_A (i + 1) h1]
        exact (hP_AB _ (List.mem_append_left B (List.getElem_mem h1))).1
      rw [if_neg hne_d, hsucc]
    · by_cases h2 : i + 1 = A.length
      · have hiA : i < A.length := by omega
        have hBpos : 0 < B.length := by omega
        rw [List.getElem_append_left hiA, List.getElem_append_right (by omega)]
        have hsub0 : i + 1 - A.length = 0 := by omega
        rw [← hcl_A i hiA]
        have hsucc1 := cycleList_succ_getElem M.nxt d0 i (by omega)
        have hnx_d : M.nxt ((cycleList M.nxt d0)[i]'(by omega)) = d := by
          rw [hsucc1]; convert hcl_d using 2
        rw [if_pos hnx_d]
        have hsucc2 := cycleList_succ_getElem M.nxt d0 (A.length + 1) (by omega)
        rw [← hcl_invd, hsucc2]
        have hB0 := hcl_B 0 hBpos
        simpa [hsub0] using hB0
      · have hAi : A.length ≤ i := by omega
        have hj1 : i - A.length < B.length := by omega
        have hj2 : i + 1 - A.length < B.length := by omega
        rw [List.getElem_append_right hAi, List.getElem_append_right (by omega)]
        rw [← hcl_B (i - A.length) hj1, ← hcl_B (i + 1 - A.length) hj2]
        have hidx : A.length + 2 + (i - A.length) = i + 2 := by omega
        have hidx2 : A.length + 2 + (i + 1 - A.length) = i + 3 := by omega
        have hsucc := cycleList_succ_getElem M.nxt d0 (i + 2) (by omega)
        have hne_d : M.nxt ((cycleList M.nxt d0)[A.length + 2 + (i - A.length)]'(by omega)) ≠ d := by
          have heq1 : (cycleList M.nxt d0)[A.length + 2 + (i - A.length)]'(by omega) =
              (cycleList M.nxt d0)[i + 2]'(by omega) := by congr 1
          have heq2 : (cycleList M.nxt d0)[i + 2 + 1]'(by omega) = B[i + 1 - A.length]'hj2 := by
            rw [← hcl_B (i + 1 - A.length) hj2]; congr 1; omega
          rw [heq1, hsucc, heq2]
          exact (hP_AB _ (List.mem_append_right A (List.getElem_mem hj2))).1
        rw [if_neg hne_d]
        have heq1 : (cycleList M.nxt d0)[A.length + 2 + (i - A.length)]'(by omega) =
            (cycleList M.nxt d0)[i + 2]'(by omega) := by congr 1
        have heq2 : (cycleList M.nxt d0)[A.length + 2 + (i + 1 - A.length)]'(by omega) =
            (cycleList M.nxt d0)[i + 2 + 1]'(by omega) := by congr 1
        rw [heq1, hsucc, heq2]
  have hlast : M'.nxt (L'.getLast hL'_ne) = d0' := by
    apply Subtype.ext
    rw [M.delSpur_nxt_eq d hspur hlong, List.getLast_eq_getElem, hL'_get]
    have hhd : d0'.1 = (A ++ B)[0]'(List.length_pos_of_ne_nil hAB_ne) := by
      dsimp only [d0']; rw [List.head_eq_getElem, hL'_get]
    rw [hhd]
    have hlast_M := cycleList_last_apply M.nxt d0
    have hd0_M : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d0 := by
      simp [cycleList]
    by_cases hB : B = []
    · have hA_ne : A ≠ [] := by intro hA; exact hAB_ne (by simp [hA, hB])
      have hApos : 0 < A.length := List.length_pos_of_ne_nil hA_ne
      have hB0 : B.length = 0 := by simp [hB]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hApos]
      have hgetL : A[L'.length - 1]'(by omega) = (cycleList M.nxt d0)[A.length - 1]'(by omega) := by
        rw [hcl_A (A.length - 1) (by omega)]; congr 1; omega
      rw [hgetL]
      have hsucc := cycleList_succ_getElem M.nxt d0 (A.length - 1) (by omega)
      have hnx_d : M.nxt ((cycleList M.nxt d0)[A.length - 1]'(by omega)) = d := by
        rw [hsucc]; convert hcl_d using 2; omega
      rw [if_pos hnx_d]
      have hlast_eq : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = M.inv d := by
        simp [hsplit, hB]
      rw [hlast_eq] at hlast_M
      rw [hlast_M, ← hd0_M, hcl_A 0 hApos]
    · have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
      rw [List.getElem_append_right (by omega)]
      have hgetL : B[L'.length - 1 - A.length]'(by omega) =
          (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) := by
        rw [List.getLast_eq_getElem]
        have h1 : B[L'.length - 1 - A.length]'(by omega) = B[B.length - 1]'(by omega) := by congr 1; omega
        rw [h1, ← hcl_B (B.length - 1) (by omega)]
        congr 1; omega
      rw [hgetL, hlast_M]
      by_cases hA : A = []
      · have hA0 : A.length = 0 := by simp [hA]
        have hd0_d : d0 = d := by rw [← hd0_M]; convert hcl_d using 2; omega
        rw [if_pos hd0_d]
        have hsucc := cycleList_succ_getElem M.nxt d0 (A.length + 1) (by omega)
        rw [← hcl_invd, hsucc]
        have hB0 := hcl_B 0 hBpos
        rw [List.getElem_append_right (by omega)]
        simpa [hA0] using hB0
      · have hApos : 0 < A.length := List.length_pos_of_ne_nil hA
        rw [List.getElem_append_left hApos]
        have hd0_A : d0 = A[0]'hApos := by rw [← hd0_M, hcl_A 0 hApos]
        have hne_d : d0 ≠ d := by rw [hd0_A]; exact (hP_AB _ (List.mem_append_left B (List.getElem_mem hApos))).1
        rw [if_neg hne_d, hd0_A]
  have hcyc : cycleList M'.nxt d0' = L' :=
    cycleList_eq_of_spec M'.nxt d0' L' hL'_ne rfl hL'_nodup hstep hlast
  refine ⟨d0', by rw [hcyc]; exact hL'_map, ?_, ?_⟩
  · unfold wordOfCycle
    have hmap_lbl : (cycleList M'.nxt d0').map M'.lbl = (A ++ B).map M.lbl := by
      rw [hcyc, ← hL'_map]
      induction L' with
      | nil => rfl
      | cons z zs ihz => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl z.1)) ihz
    change FreeGroup.mk ((cycleList M'.nxt d0').map M'.lbl) = M.wordOfList (cycleList M.nxt d0)
    rw [hmap_lbl, hsplit]
    change M.wordOfList (A ++ B) = M.wordOfList (A ++ [d, M.inv d] ++ B)
    rw [M.wordOfList_append, M.wordOfList_append, M.wordOfList_append]
    have hpair : M.wordOfList [d, M.inv d] = 1 := by
      have h1 : M.wordOfList ([d] ++ [M.inv d]) = M.wordOfList [d] * M.wordOfList [M.inv d] :=
        M.wordOfList_append [d] [M.inv d]
      rw [M.wordOfList_singleton_inv d, mul_inv_cancel] at h1
      exact h1
    rw [hpair, mul_one]
  · intro x hx
    have hx_not_d0 : ¬ M.nxt.SameCycle d0 x.1 := by
      intro hsc
      have hmem : x.1 ∈ cycleList M.nxt d0 := (mem_cycleList_iff M.nxt d0 x.1).mpr hsc
      rw [hsplit] at hmem
      have hmem_AB : x.1 ∈ A ++ B := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with ((hA | h1 | h2) | hB)
        · exact Or.inl hA
        · exact (x.2.1 h1).elim
        · exact (x.2.2 h2).elim
        · exact Or.inr hB
      have hmem_L' : x ∈ L' := by
        rw [← hL'_map, List.mem_map] at hmem_AB
        rcases hmem_AB with ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
      rw [← hcyc, mem_cycleList_iff] at hmem_L'
      exact hx hmem_L'
    have hP_cyc : ∀ z ∈ cycleList M.nxt x.1, z ≠ d ∧ z ≠ M.inv d := by
      intro z hz
      rw [mem_cycleList_iff] at hz
      have hd_in : M.nxt.SameCycle d0 d := by
        rw [← mem_cycleList_iff, hsplit]; simp
      have hinvd_in : M.nxt.SameCycle d0 (M.inv d) := hd_in.trans ⟨1, by simpa using hspur⟩
      exact ⟨fun h => hx_not_d0 (hd_in.trans (h ▸ hz.symm)),
        fun h => hx_not_d0 (hinvd_in.trans (h ▸ hz.symm))⟩
    let K : List M'.D := (cycleList M.nxt x.1).attach.map (fun z => ⟨z.1, hP_cyc z.1 z.2⟩)
    have hK_map : K.map (fun y : M'.D => y.1) = cycleList M.nxt x.1 :=
      map_val_attach_subtype (cycleList M.nxt x.1) hP_cyc
    have hK_len : K.length = (cycleList M.nxt x.1).length := by
      have := congrArg List.length hK_map; simpa [List.length_map] using this
    have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M.nxt x.1 (by rw [← hK_map, h]; rfl)
    have hK_get : ∀ i (hi : i < K.length), (K[i]'hi).1 = (cycleList M.nxt x.1)[i]'(by omega) := by
      intro i hi
      have h1 := List.getElem_map (f := fun y : M'.D => y.1) (l := K) (i := i) (h := by simpa using hi)
      rw [← h1]; simp only [hK_map]
    have hK_head : K.head hK_ne = x := by
      apply Subtype.ext
      rw [List.head_eq_getElem, hK_get 0 (List.length_pos_of_ne_nil hK_ne)]
      simp [cycleList]
    have hK_nodup : K.Nodup := List.Nodup.of_map (fun y : M'.D => y.1) (by rw [hK_map]; exact cycleList_nodup M.nxt x.1)
    have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
      intro i hi
      apply Subtype.ext
      rw [M.delSpur_nxt_eq d hspur hlong, hK_get i, hK_get (i + 1)]
      have hsucc := cycleList_succ_getElem M.nxt x.1 i (by omega)
      have hne_d : M.nxt ((cycleList M.nxt x.1)[i]'(by omega)) ≠ d := by
        rw [hsucc]; exact (hP_cyc _ (List.getElem_mem _)).1
      rw [if_neg hne_d, hsucc]
    have hK_last : M'.nxt (K.getLast hK_ne) = x := by
      apply Subtype.ext
      rw [M.delSpur_nxt_eq d hspur hlong, List.getLast_eq_getElem, hK_get]
      have hlast_M := cycleList_last_apply M.nxt x.1
      rw [List.getLast_eq_getElem] at hlast_M
      have hpos_x : 0 < (cycleList M.nxt x.1).length := by
        rw [cycleList_length]; exact orbit_card_pos M.nxt x.1
      have hgetL : (cycleList M.nxt x.1)[K.length - 1]'(by omega) =
          (cycleList M.nxt x.1)[(cycleList M.nxt x.1).length - 1]'(by omega) := by
        congr 1; omega
      rw [hgetL, hlast_M, if_neg x.2.1]
    rw [cycleList_eq_of_spec M'.nxt x K hK_ne hK_head hK_nodup hK_step hK_last]
    exact hK_map

/-- Base case: in any connected planar map with `F = 1`, the outer boundary word is `1`. -/
theorem planar_F1_word_eq_one (M : CombMap X) (hp : M.IsPlanar) (hF1 : M.F = 1) (d0 : M.D) :
    M.wordOfCycle d0 = 1 := by
  suffices h : ∀ (n : ℕ) (M : CombMap X), M.cardD = n → M.IsPlanar → M.F = 1 →
      ∀ d0 : M.D, M.wordOfCycle d0 = 1 from h M.cardD M rfl hp hF1 d0
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hcard hp hF1 d0
    have hlt : Fintype.card M.D < 2 * numCycles M.vn := by
      have he := hp.2; unfold cardD V at he; omega
    rcases exists_fixed_of_card_lt_two_mul_numCycles M.vn hlt with ⟨u, hu⟩
    let d := M.inv u
    have hspur : M.nxt d = M.inv d := by
      change M.nxt (M.inv u) = M.inv (M.inv u)
      rw [M.inv_apply_inv]; exact hu
    -- Since F = 1, d0 and d are in the same nxt-cycle
    have hsc : M.nxt.SameCycle d d0 := by
      by_contra hne
      have h1 : orbit M.nxt d ≠ orbit M.nxt d0 := fun h => hne (orbit_eq_iff.mp h)
      have h2 : 2 ≤ M.F := by
        unfold F numCycles
        exact Finset.one_lt_card.mpr ⟨orbit M.nxt d, Finset.mem_image_of_mem _ (Finset.mem_univ d),
          orbit M.nxt d0, Finset.mem_image_of_mem _ (Finset.mem_univ d0), h1⟩
      omega
    rw [M.wordOfCycle_eq_one_iff hsc]
    by_cases hlong : M.nxt (M.inv d) = d
    · -- Cycle of d is [d, M.inv d], word is 1!
      have hcyc : cycleList M.nxt d = [d, M.inv d] := by
        apply cycleList_eq_of_spec M.nxt d [d, M.inv d] (by simp) rfl
        · simp [(M.inv_ne d).symm]
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; simpa using hspur
        · simpa using hlong
      unfold wordOfCycle
      rw [hcyc]
      have h1 : M.wordOfList ([d] ++ [M.inv d]) = M.wordOfList [d] * M.wordOfList [M.inv d] :=
        M.wordOfList_append [d] [M.inv d]
      rw [M.wordOfList_singleton_inv d, mul_inv_cancel] at h1
      exact h1
    · -- Cycle of d has length ≥ 3: cycleList M.nxt d = [] ++ [d, M.inv d] ++ tail
      have hlen3 : 3 ≤ (cycleList M.nxt d).length := by
        have hpos := orbit_card_pos M.nxt d
        rw [cycleList_length]
        by_contra hlt3
        have hcases : (orbit M.nxt d).card = 1 ∨ (orbit M.nxt d).card = 2 := by omega
        rcases hcases with h1 | h2
        · have := pow_orbit_card M.nxt d
          rw [h1, pow_one, hspur] at this
          exact M.inv_ne d this
        · have := pow_orbit_card M.nxt d
          rw [h2, pow_succ', Equiv.Perm.mul_apply, pow_one, hspur] at this
          exact hlong this
      have h0 : (cycleList M.nxt d)[0]'(by omega) = d := by simp [cycleList]
      have h1 : (cycleList M.nxt d)[1]'(by omega) = M.inv d := by
        rw [← cycleList_succ_getElem M.nxt d 0 (by omega), h0, hspur]
      have hsplit : cycleList M.nxt d = [] ++ [d, M.inv d] ++ (cycleList M.nxt d).drop 2 := by
        match hc : cycleList M.nxt d with
        | [] => simp [hc] at hlen3
        | [a] => simp [hc] at hlen3
        | a :: b :: rest =>
          have ha : a = d := by simpa [hc] using h0
          have hb : b = M.inv d := by simpa [hc] using h1
          simp [ha, hb]
      rcases M.delSpur_cycleList_outer d hspur hlong d [] ((cycleList M.nxt d).drop 2) hsplit with
        ⟨d0', _, hword, _⟩
      rw [← hword]
      have hcard' := M.delSpur_cardD d hspur hlong
      have hF' := M.delSpur_F d hspur hlong
      have hp' := M.delSpur_isPlanar d hspur hlong hp
      exact ih (M.delSpur d hspur hlong).cardD (by omega) (M.delSpur d hspur hlong) rfl hp' (by omega) d0'

/-- Explicit formula for `(M.peel ...).nxt` in terms of `M.nxt`. -/
lemma peel_nxt_eq (M : CombMap X) (d : M.D)
    (hd : ¬ M.nxt.SameCycle d (M.inv d)) (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d)
    (x : (M.peel d hd hconn hrem).D) :
    ((M.peel d hd hconn hrem).nxt x).1 =
      if M.nxt x.1 = d then
        if M.nxt (M.inv d) = M.inv d then M.nxt d else M.nxt (M.inv d)
      else if M.nxt x.1 = M.inv d then
        if M.nxt d = d then M.nxt (M.inv d) else M.nxt d
      else M.nxt x.1 := by
  let nxt_m := M.nxt * Equiv.swap d (M.inv d)
  let q1 := spliceOut nxt_m d
  let q2 := spliceOut q1 (M.inv d)
  change q2 x.1 = _
  have hnotboth : ¬ (M.nxt d = d ∧ M.nxt (M.inv d) = M.inv d) := by
    rintro ⟨hd1, hd2⟩
    rcases hrem with ⟨w, hw1, hw2⟩
    have hall := ((connected_iff_closed M).mp hconn).2 (fun a => a = d ∨ a = M.inv d) ⟨d, Or.inl rfl⟩
      (fun a ha => by rcases ha with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
      (fun a ha => by rcases ha with rfl | rfl; exact Or.inl hd1; exact Or.inr hd2) w
    rcases hall with rfl | rfl <;> contradiction
  have hnm_x : nxt_m x.1 = M.nxt x.1 := by
    change M.nxt (Equiv.swap d (M.inv d) x.1) = M.nxt x.1
    rw [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
  have hnm_d : nxt_m d = M.nxt (M.inv d) := by simp [nxt_m]
  have hnm_invd : nxt_m (M.inv d) = M.nxt d := by simp [nxt_m]
  by_cases h1 : M.nxt x.1 = d
  · rw [if_pos h1]
    by_cases h2 : M.nxt (M.inv d) = M.inv d
    · rw [if_pos h2]
      have hx_eq : x.1 = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv, hnm_x]; exact h1
      have hq1x : q1 x.1 = M.inv d := by rw [hx_eq, spliceOut_pred, hnm_d, h2]
      have hx_q1 : x.1 = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1x]
      rw [show q2 x.1 = q1 (M.inv d) by rw [hx_q1, spliceOut_pred]]
      have hne : M.inv d ≠ nxt_m⁻¹ d := fun h => hnotboth ⟨by
        have := congrArg (⇑nxt_m) h; rw [perm_apply_inv, hnm_invd] at this; exact this, h2⟩
      rw [spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hne, hnm_invd]
    · rw [if_neg h2]
      have hx_eq : x.1 = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv, hnm_x]; exact h1
      have hq1x : q1 x.1 = M.nxt (M.inv d) := by rw [hx_eq, spliceOut_pred, hnm_d]
      have hx_ne : x.1 ≠ q1⁻¹ (M.inv d) := fun h => h2 (by
        have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1x] at this; exact this)
      rw [spliceOut_other q1 (M.inv d) x.1 x.2.2 hx_ne, hq1x]
  · rw [if_neg h1]
    by_cases h3 : M.nxt x.1 = M.inv d
    · rw [if_pos h3]
      by_cases h4 : M.nxt d = d
      · rw [if_pos h4]
        have hx_ne : x.1 ≠ nxt_m⁻¹ d := fun h => h1 (by
          have := congrArg (⇑nxt_m) h; rw [perm_apply_inv, hnm_x] at this; exact this)
        have hq1x : q1 x.1 = M.inv d := by rw [spliceOut_other nxt_m d x.1 x.2.1 hx_ne, hnm_x, h3]
        have hx_q1 : x.1 = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1x]
        rw [show q2 x.1 = q1 (M.inv d) by rw [hx_q1, spliceOut_pred]]
        have hinv_eq : M.inv d = nxt_m⁻¹ d := by apply nxt_m.injective; rw [perm_apply_inv, hnm_invd]; exact h4
        rw [show q1 (M.inv d) = nxt_m d by rw [hinv_eq, spliceOut_pred], hnm_d]
      · rw [if_neg h4]
        have hx_ne : x.1 ≠ nxt_m⁻¹ d := fun h => h1 (by
          have := congrArg (⇑nxt_m) h; rw [perm_apply_inv, hnm_x] at this; exact this)
        have hq1x : q1 x.1 = M.inv d := by rw [spliceOut_other nxt_m d x.1 x.2.1 hx_ne, hnm_x, h3]
        have hx_q1 : x.1 = q1⁻¹ (M.inv d) := by apply q1.injective; rw [perm_apply_inv, hq1x]
        rw [show q2 x.1 = q1 (M.inv d) by rw [hx_q1, spliceOut_pred]]
        have hne : M.inv d ≠ nxt_m⁻¹ d := fun h => h4 (by
          have := congrArg (⇑nxt_m) h; rw [perm_apply_inv, hnm_invd] at this; exact this)
        rw [spliceOut_other nxt_m d (M.inv d) (M.inv_ne d) hne, hnm_invd]
    · rw [if_neg h3]
      have hx_ne1 : x.1 ≠ nxt_m⁻¹ d := fun h => h1 (by
        have := congrArg (⇑nxt_m) h; rw [perm_apply_inv, hnm_x] at this; exact this)
      have hq1x : q1 x.1 = M.nxt x.1 := by rw [spliceOut_other nxt_m d x.1 x.2.1 hx_ne1, hnm_x]
      have hx_ne2 : x.1 ≠ q1⁻¹ (M.inv d) := fun h => h3 (by
        have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1x] at this; exact this)
      rw [spliceOut_other q1 (M.inv d) x.1 x.2.2 hx_ne2, hq1x]

/-- Peeling `{d, M.inv d}` merges `W = W1 ++ [d] ++ W2` and `F = A ++ [M.inv d] ++ B` into `W1 ++ B ++ A ++ W2`,
    preserving all other `nxt`-cycles, and gives `u, r` with the exact length bound! -/
lemma peel_cycleList_and_word [DecidableEq X] (M : CombMap X) (d0 d f0 : M.D)
    (hd_in : M.nxt.SameCycle d0 d)
    (hd : ¬ M.nxt.SameCycle d (M.inv d))
    (hf0 : M.nxt.SameCycle f0 (M.inv d))
    (hconn : M.Connected)
    (hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d) :
    let M' := M.peel d hd hconn hrem
    ∃ (u : FreeGroup X) (d0' : M'.D),
      let r := (M.wordOfCycle f0)⁻¹
      M.wordOfCycle d0 = u * r * u⁻¹ * M'.wordOfCycle d0' ∧
      2 * FreeGroup.norm u ≤ 2 * ((cycleList M.nxt d0).length - 1) + (orbit M.nxt f0).card ∧
      (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
        (cycleList M'.nxt x).map Subtype.val = cycleList M.nxt x.1) := by
  intro M'
  rcases cycleList_split M.nxt d0 d hd_in with ⟨W1, W2, hWsplit, hWd⟩
  rcases cycleList_split M.nxt f0 (M.inv d) hf0 with ⟨A, B, hFsplit, hFinvd⟩
  let BA : List M.D := B ++ A
  let merged : List M.D := W1 ++ BA ++ W2
  have hnotboth : ¬ (M.nxt d = d ∧ M.nxt (M.inv d) = M.inv d) := by
    rintro ⟨hd1, hd2⟩
    rcases hrem with ⟨w, hw1, hw2⟩
    have hall := ((connected_iff_closed M).mp hconn).2 (fun a => a = d ∨ a = M.inv d) ⟨d, Or.inl rfl⟩
      (fun a ha => by rcases ha with rfl | rfl; exact Or.inr rfl; exact Or.inl (M.inv_apply_inv d))
      (fun a ha => by rcases ha with rfl | rfl; exact Or.inl hd1; exact Or.inr hd2) w
    rcases hall with rfl | rfl <;> contradiction
  -- Key cycle properties of W1, W2, BA:
  have hW_nodup : (W1 ++ [d] ++ W2).Nodup := hWsplit ▸ cycleList_nodup M.nxt d0
  have hF_nodup : ([M.inv d] ++ BA).Nodup := by
    have := cycleList_nodup M.nxt (M.inv d); rwa [hFinvd, List.append_assoc] at this
  -- W1 ++ [d] ++ W2 and [M.inv d] ++ BA are disjoint (different nxt-cycles!)
  have hdisj_WF : ∀ x ∈ W1 ++ [d] ++ W2, ∀ y ∈ [M.inv d] ++ BA, x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    have hx1 : M.nxt.SameCycle d0 x := (mem_cycleList_iff M.nxt d0 x).mp (hWsplit ▸ hx)
    have hy1 : M.nxt.SameCycle (M.inv d) x := (mem_cycleList_iff M.nxt (M.inv d) x).mp (by
      rw [hFinvd, List.append_assoc]; exact hy)
    exact hd ((hd_in.symm.trans hx1).trans hy1.symm)
  have hP_merged : ∀ z ∈ merged, z ≠ d ∧ z ≠ M.inv d := by
    intro z hz
    simp only [merged, List.mem_append] at hz
    rcases hz with (hW1 | hBA) | hW2
    · refine ⟨?_, fun h => hdisj_WF z (by simp [hW1]) (M.inv d) (by simp) h⟩
      have hperm : (W1 ++ [d] ++ W2).Perm (W1 ++ W2 ++ [d]) := by
        rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left W1 List.perm_append_comm
      have hd_disj := List.disjoint_of_nodup_append (hperm.nodup_iff.mp hW_nodup)
      intro h; exact hd_disj (List.mem_append_left W2 hW1) (by simp [h])
    · refine ⟨fun h => (hdisj_WF d (by simp) z (by simp [hBA]) h.symm), ?_⟩
      have hd_disj := List.disjoint_of_nodup_append hF_nodup
      intro h; exact hd_disj (by simp [h]) hBA
    · refine ⟨?_, fun h => hdisj_WF z (by simp [hW2]) (M.inv d) (by simp) h⟩
      have hperm : (W1 ++ [d] ++ W2).Perm (W1 ++ W2 ++ [d]) := by
        rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left W1 List.perm_append_comm
      have hd_disj := List.disjoint_of_nodup_append (hperm.nodup_iff.mp hW_nodup)
      intro h; exact hd_disj (List.mem_append_right W1 hW2) (by simp [h])
  have hmerged_nodup : merged.Nodup := by
    have hW12 : (W1 ++ W2).Nodup := by
      have hperm : (W1 ++ [d] ++ W2).Perm (W1 ++ W2 ++ [d]) := by
        rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left W1 List.perm_append_comm
      exact (List.nodup_append.mp (hperm.nodup_iff.mp hW_nodup)).1
    have hBA_nd : BA.Nodup := (List.nodup_append.mp hF_nodup).2.1
    have hperm : merged.Perm ((W1 ++ W2) ++ BA) := by
      have h1 : merged = W1 ++ (BA ++ W2) := List.append_assoc W1 BA W2
      have h2 : (W1 ++ W2) ++ BA = W1 ++ (W2 ++ BA) := List.append_assoc W1 W2 BA
      rw [h1, h2]
      exact List.Perm.append_left W1 List.perm_append_comm
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hW12, hBA_nd, fun a ha b hb hab => ?_⟩
    simp only [List.mem_append] at ha
    exact hdisj_WF a (by rcases ha with h | h <;> simp [h]) b (by simp [hb]) hab
  have hmerged_ne : merged ≠ [] := by
    intro h
    simp only [merged, List.append_eq_nil_iff] at h
    rcases h with ⟨⟨hW1, hBA⟩, hW2⟩
    have h1 : M.nxt d = d := by
      have hl := cycleList_last_apply M.nxt d
      have hlast_eq : (cycleList M.nxt d).getLast (cycleList_ne_nil M.nxt d) = d := by
        simp [hWd, hW2, hW1]
      rwa [hlast_eq] at hl
    have h2 : M.nxt (M.inv d) = M.inv d := by
      have hl := cycleList_last_apply M.nxt (M.inv d)
      have hlast_eq : (cycleList M.nxt (M.inv d)).getLast (cycleList_ne_nil M.nxt (M.inv d)) = M.inv d := by
        have hFnil : cycleList M.nxt (M.inv d) = [M.inv d] := by
          rw [hFinvd, List.append_assoc, show B ++ A = BA from rfl, hBA, List.append_nil]
        simp [hFnil]
      rwa [hlast_eq] at hl
    exact hnotboth ⟨h1, h2⟩
  -- Next-element characterization on W and F:
  have hW_len : (cycleList M.nxt d0).length = W1.length + 1 + W2.length := by
    rw [hWsplit]; simp; omega
  have hW_get1 : ∀ i (hi : i < W1.length), (cycleList M.nxt d0)[i]'(by omega) = W1[i]'hi := by
    intro i hi
    simp only [hWsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> first | rfl | omega
  have hW_getd : (cycleList M.nxt d0)[W1.length]'(by omega) = d := by
    simp only [hWsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    simp
  have hW_get2 : ∀ j (hj : j < W2.length), (cycleList M.nxt d0)[W1.length + 1 + j]'(by omega) = W2[j]'hj := by
    intro j hj
    simp only [hWsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    congr 1; omega
  have hF_len : (cycleList M.nxt (M.inv d)).length = 1 + BA.length := by
    rw [hFinvd, List.append_assoc]; simp [BA]; omega
  have hF_get0 : (cycleList M.nxt (M.inv d))[0]'(by omega) = M.inv d := by
    simp [cycleList]
  have hF_getBA : ∀ j (hj : j < BA.length), (cycleList M.nxt (M.inv d))[1 + j]'(by omega) = BA[j]'hj := by
    intro j hj
    simp only [hFinvd, List.append_assoc, show B ++ A = BA from rfl, List.getElem_append,
      List.length_cons, List.length_nil]
    split_ifs <;> try omega
    congr 1; omega
  -- Key boundary transitions of M.nxt:
  have hnxt_invd_eq_invd : M.nxt (M.inv d) = M.inv d ↔ BA = [] := by
    constructor
    · intro h
      have hlen1 : (cycleList M.nxt (M.inv d)).length = 1 := by
        rw [cycleList_eq_of_spec M.nxt (M.inv d) [M.inv d] (by simp) rfl (by simp)
          (by intro i hi; simp at hi) (by simpa using h)]
        rfl
      have : BA.length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero this
    · intro h
      have hl := cycleList_last_apply M.nxt (M.inv d)
      have hlast_eq : (cycleList M.nxt (M.inv d)).getLast (cycleList_ne_nil M.nxt (M.inv d)) = M.inv d := by
        have hFnil : cycleList M.nxt (M.inv d) = [M.inv d] := by
          rw [hFinvd, List.append_assoc, show B ++ A = BA from rfl, h, List.append_nil]
        simp [hFnil]
      rwa [hlast_eq] at hl
  have hnxt_d_eq_d : M.nxt d = d ↔ W1 = [] ∧ W2 = [] := by
    constructor
    · intro h
      have hlen1 : (cycleList M.nxt d).length = 1 := by
        rw [cycleList_eq_of_spec M.nxt d [d] (by simp) rfl (by simp)
          (by intro i hi; simp at hi) (by simpa using h)]
        rfl
      have hWlen : (cycleList M.nxt d).length = 1 + W2.length + W1.length := by
        rw [hWd]; simp; omega
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    · rintro ⟨h1, h2⟩
      have hl := cycleList_last_apply M.nxt d
      have hlast_eq : (cycleList M.nxt d).getLast (cycleList_ne_nil M.nxt d) = d := by
        simp [hWd, h1, h2]
      rwa [hlast_eq] at hl
  have hnxt_invd_BA0 : ∀ (hBA : 0 < BA.length), M.nxt (M.inv d) = BA[0]'hBA := by
    intro hBA
    have hsucc := cycleList_succ_getElem M.nxt (M.inv d) 0 (by omega)
    rw [hF_get0, hF_getBA 0 hBA] at hsucc; exact hsucc
  have hnxt_d_W20 : ∀ (hW2 : 0 < W2.length), M.nxt d = W2[0]'hW2 := by
    intro hW2
    have hsucc := cycleList_succ_getElem M.nxt d0 W1.length (by omega)
    rw [hW_getd, hW_get2 0 hW2] at hsucc; exact hsucc
  have hnxt_d_W10 : W2 = [] → ∀ (hW1 : 0 < W1.length), M.nxt d = W1[0]'hW1 := by
    intro hW2 hW1
    have hl := cycleList_last_apply M.nxt d0
    have hlast_d : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = d := by
      simp [hWsplit, hW2]
    rw [hlast_d] at hl
    have hd0_eq : d0 = W1[0]'hW1 := by
      have h0 : (cycleList M.nxt d0)[0]'(by omega) = d0 := by simp [cycleList]
      rw [← h0, hW_get1 0 hW1]
    rw [hl, hd0_eq]
  -- Lift `merged` to `L' : List M'.D`
  let L' : List M'.D := merged.attach.map (fun z => ⟨z.1, hP_merged z.1 z.2⟩)
  have hL'_map : L'.map (fun x : M'.D => x.1) = merged :=
    map_val_attach_subtype merged hP_merged
  have hL'_len : L'.length = W1.length + BA.length + W2.length := by
    have := congrArg List.length hL'_map
    simp only [List.length_map, merged, List.length_append] at this
    exact this
  have hL'_ne : L' ≠ [] := fun h => hmerged_ne (by rw [← hL'_map, h]; rfl)
  let d0' : M'.D := L'.head hL'_ne
  have hL'_nodup : L'.Nodup := List.Nodup.of_map (fun x : M'.D => x.1) (by rwa [hL'_map])
  have hL'_get : ∀ i (hi : i < L'.length), (L'[i]'hi).1 =
      merged[i]'(by simp only [merged, List.length_append]; omega) := by
    intro i hi
    have h1 := List.getElem_map (f := fun x : M'.D => x.1) (l := L') (i := i) (h := by simpa using hi)
    rw [← h1]; simp only [hL'_map]
  -- Helper getElem on merged = W1 ++ BA ++ W2:
  have hm_W1 : ∀ i (hi : i < W1.length), merged[i]'(by simp [merged]; omega) = W1[i]'hi := by
    intro i hi
    simp only [merged, List.getElem_append, List.length_append]; split_ifs <;> first | rfl | omega
  have hm_BA : ∀ j (hj : j < BA.length), merged[W1.length + j]'(by simp [merged]; omega) = BA[j]'hj := by
    intro j hj
    simp only [merged, List.getElem_append, List.length_append]
    split_ifs <;> try omega
    congr 1; omega
  have hm_W2 : ∀ j (hj : j < W2.length), merged[W1.length + BA.length + j]'(by simp [merged]; omega) = W2[j]'hj := by
    intro j hj
    simp only [merged, List.getElem_append, List.length_append]
    split_ifs <;> try omega
    congr 1; omega
  -- Helper: compute M.nxt on every element of W1, BA, W2
  have hstep : ∀ i (hi : i + 1 < L'.length), M'.nxt (L'[i]'(Nat.lt_of_succ_lt hi)) = L'[i + 1]'hi := by
    intro i hi
    apply Subtype.ext
    rw [M.peel_nxt_eq d hd hconn hrem, hL'_get i, hL'_get (i + 1)]
    by_cases h1 : i + 1 < W1.length
    · -- Inside W1
      have hi1 : i < W1.length := by omega
      rw [hm_W1 i hi1, hm_W1 (i + 1) h1, ← hW_get1 i hi1, ← hW_get1 (i + 1) h1]
      have hsucc := cycleList_succ_getElem M.nxt d0 i (by omega)
      have hp := hP_merged (W1[i + 1]'h1) (by simp [merged, List.getElem_mem h1])
      rw [hW_get1 (i + 1) h1] at hsucc
      rw [hsucc, if_neg hp.1, if_neg hp.2, hW_get1 (i + 1) h1]
    · by_cases h2 : i + 1 = W1.length
      · -- Last of W1: M.nxt = d!
        have hi1 : i < W1.length := by omega
        rw [hm_W1 i hi1, ← hW_get1 i hi1]
        have hsucc := cycleList_succ_getElem M.nxt d0 i (by omega)
        have hnx_d : M.nxt ((cycleList M.nxt d0)[i]'(by omega)) = d := by
          rw [hsucc]; convert hW_getd using 2
        rw [if_pos hnx_d]
        by_cases hBA : BA = []
        · have hBA0 : BA.length = 0 := by simp [hBA]
          have hW2pos : 0 < W2.length := by omega
          rw [if_pos (hnxt_invd_eq_invd.mpr hBA), hnxt_d_W20 hW2pos]
          have := hm_W2 0 hW2pos
          convert this.symm using 2; omega
        · have hBApos : 0 < BA.length := List.length_pos_of_ne_nil hBA
          have hne_invd : M.nxt (M.inv d) ≠ M.inv d := fun h => hBA (hnxt_invd_eq_invd.mp h)
          rw [if_neg hne_invd, hnxt_invd_BA0 hBApos]
          have := hm_BA 0 hBApos
          convert this.symm using 2; omega
      · by_cases h3 : i + 1 < W1.length + BA.length
        · -- Both i and i+1 are in BA
          have hj1 : i - W1.length < BA.length := by omega
          have hj2 : i + 1 - W1.length < BA.length := by omega
          have heq_i : merged[i]'(by simp [merged]; omega) = BA[i - W1.length]'hj1 := by
            convert hm_BA (i - W1.length) hj1 using 2; omega
          have heq_i1 : merged[i + 1]'(by simp [merged]; omega) = BA[i + 1 - W1.length]'hj2 := by
            convert hm_BA (i + 1 - W1.length) hj2 using 2; omega
          rw [heq_i, heq_i1, ← hF_getBA (i - W1.length) hj1]
          have hsucc := cycleList_succ_getElem M.nxt (M.inv d) (1 + (i - W1.length)) (by omega)
          have hsucc' : M.nxt ((cycleList M.nxt (M.inv d))[1 + (i - W1.length)]'(by omega)) =
              BA[i + 1 - W1.length]'hj2 := by
            rw [hsucc]; convert hF_getBA (i + 1 - W1.length) hj2 using 2; omega
          have hp := hP_merged (BA[i + 1 - W1.length]'hj2) (by simp [merged, List.getElem_mem hj2])
          rw [hsucc', if_neg hp.1, if_neg hp.2]
        · by_cases h4 : i + 1 = W1.length + BA.length
          · -- Last of BA (since i ≥ W1.length and i + 1 = W1.length + BA.length ⇒ BA ≠ [])!
            have hBApos : 0 < BA.length := by omega
            have hW2pos : 0 < W2.length := by omega
            have heq_i : merged[i]'(by simp [merged]; omega) =
                (cycleList M.nxt (M.inv d)).getLast (cycleList_ne_nil M.nxt (M.inv d)) := by
              rw [List.getLast_eq_getElem]
              have h1' : merged[i]'(by simp [merged]; omega) = BA[BA.length - 1]'(by omega) := by
                convert hm_BA (BA.length - 1) (by omega) using 2; omega
              rw [h1', ← hF_getBA (BA.length - 1) (by omega)]
              congr 1; omega
            rw [heq_i, cycleList_last_apply M.nxt (M.inv d)]
            have hne_d : M.inv d ≠ d := M.inv_ne d
            have hW2ne : M.nxt d ≠ d := fun h => by
              have := (hnxt_d_eq_d.mp h).2; simp [this] at hW2pos
            rw [if_neg hne_d, if_pos rfl, if_neg hW2ne, hnxt_d_W20 hW2pos]
            convert (hm_W2 0 hW2pos).symm using 2; omega
          · -- Both i and i+1 are in W2
            have hj1 : i - (W1.length + BA.length) < W2.length := by omega
            have hj2 : i + 1 - (W1.length + BA.length) < W2.length := by omega
            have heq_i : merged[i]'(by simp [merged]; omega) = W2[i - (W1.length + BA.length)]'hj1 := by
              convert hm_W2 (i - (W1.length + BA.length)) hj1 using 2; omega
            have heq_i1 : merged[i + 1]'(by simp [merged]; omega) = W2[i + 1 - (W1.length + BA.length)]'hj2 := by
              convert hm_W2 (i + 1 - (W1.length + BA.length)) hj2 using 2; omega
            rw [heq_i, heq_i1, ← hW_get2 (i - (W1.length + BA.length)) hj1]
            have hsucc := cycleList_succ_getElem M.nxt d0 (W1.length + 1 + (i - (W1.length + BA.length))) (by omega)
            have hsucc' : M.nxt ((cycleList M.nxt d0)[W1.length + 1 + (i - (W1.length + BA.length))]'(by omega)) =
                W2[i + 1 - (W1.length + BA.length)]'hj2 := by
              rw [hsucc]; convert hW_get2 (i + 1 - (W1.length + BA.length)) hj2 using 2; omega
            have hp := hP_merged (W2[i + 1 - (W1.length + BA.length)]'hj2) (by simp [merged, List.getElem_mem hj2])
            rw [hsucc', if_neg hp.1, if_neg hp.2]
  have hlast : M'.nxt (L'.getLast hL'_ne) = d0' := by
    apply Subtype.ext
    rw [M.peel_nxt_eq d hd hconn hrem, List.getLast_eq_getElem, hL'_get]
    have hhd : d0'.1 = merged[0]'(List.length_pos_of_ne_nil hmerged_ne) := by
      dsimp only [d0']; rw [List.head_eq_getElem, hL'_get]
    rw [hhd]
    by_cases hW2 : W2 ≠ []
    · -- Last of merged is last of W2 = last of cycleList M.nxt d0, whose M.nxt is d0!
      have hW2pos : 0 < W2.length := List.length_pos_of_ne_nil hW2
      have hgetL : merged[L'.length - 1]'(by simp [merged]; omega) =
          (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) := by
        rw [List.getLast_eq_getElem]
        have h1' : merged[L'.length - 1]'(by simp [merged]; omega) = W2[W2.length - 1]'(by omega) := by
          convert hm_W2 (W2.length - 1) (by omega) using 2; omega
        rw [h1', ← hW_get2 (W2.length - 1) (by omega)]
        congr 1; omega
      rw [hgetL, cycleList_last_apply M.nxt d0]
      by_cases hW1 : W1 ≠ []
      · have hW1pos : 0 < W1.length := List.length_pos_of_ne_nil hW1
        have hd0_W1 : d0 = W1[0]'hW1pos := by
          have h0 : (cycleList M.nxt d0)[0]'(by omega) = d0 := by simp [cycleList]
          rw [← h0, hW_get1 0 hW1pos]
        have hp := hP_merged d0 (by rw [hd0_W1]; simp [merged, List.getElem_mem hW1pos])
        rw [if_neg hp.1, if_neg hp.2, hd0_W1, hm_W1 0 hW1pos]
      · push Not at hW1
        have hW10 : W1.length = 0 := by simp [hW1]
        have hd0_d : d0 = d := by
          have h0 : (cycleList M.nxt d0)[0]'(by omega) = d0 := by simp [cycleList]
          rw [← h0]; convert hW_getd using 2; omega
        rw [if_pos hd0_d]
        by_cases hBA : BA = []
        · have hBA0 : BA.length = 0 := by simp [hBA]
          rw [if_pos (hnxt_invd_eq_invd.mpr hBA), hnxt_d_W20 hW2pos]
          convert (hm_W2 0 hW2pos).symm using 2; omega
        · have hBApos : 0 < BA.length := List.length_pos_of_ne_nil hBA
          have hne_invd : M.nxt (M.inv d) ≠ M.inv d := fun h => hBA (hnxt_invd_eq_invd.mp h)
          rw [if_neg hne_invd, hnxt_invd_BA0 hBApos]
          convert (hm_BA 0 hBApos).symm using 2; omega
    · push Not at hW2
      have hW20 : W2.length = 0 := by simp [hW2]
      by_cases hBA : BA ≠ []
      · -- Last of merged is last of BA, whose M.nxt is M.inv d!
        have hBApos : 0 < BA.length := List.length_pos_of_ne_nil hBA
        have hgetL : merged[L'.length - 1]'(by simp [merged]; omega) =
            (cycleList M.nxt (M.inv d)).getLast (cycleList_ne_nil M.nxt (M.inv d)) := by
          rw [List.getLast_eq_getElem]
          have h1' : merged[L'.length - 1]'(by simp [merged]; omega) = BA[BA.length - 1]'(by omega) := by
            convert hm_BA (BA.length - 1) (by omega) using 2; omega
          rw [h1', ← hF_getBA (BA.length - 1) (by omega)]
          congr 1; omega
        rw [hgetL, cycleList_last_apply M.nxt (M.inv d), if_neg (M.inv_ne d), if_pos rfl]
        by_cases hW1 : W1 = []
        · have hW10 : W1.length = 0 := by simp [hW1]
          rw [if_pos (hnxt_d_eq_d.mpr ⟨hW1, hW2⟩), hnxt_invd_BA0 hBApos]
          convert (hm_BA 0 hBApos).symm using 2; omega
        · have hW1pos : 0 < W1.length := List.length_pos_of_ne_nil hW1
          have hne_d : M.nxt d ≠ d := fun h => hW1 (hnxt_d_eq_d.mp h).1
          rw [if_neg hne_d, hnxt_d_W10 hW2 hW1pos, hm_W1 0 hW1pos]
      · push Not at hBA
        -- Both W2 = [] and BA = [], so W1 ≠ []! Last of merged is last of W1, whose M.nxt = d!
        have hBA0 : BA.length = 0 := by simp [hBA]
        have hW1 : W1 ≠ [] := fun h => hmerged_ne (by simp [merged, h, hBA, hW2])
        have hW1pos : 0 < W1.length := List.length_pos_of_ne_nil hW1
        have hgetL : merged[L'.length - 1]'(by simp [merged]; omega) =
            (cycleList M.nxt d0)[W1.length - 1]'(by omega) := by
          rw [hW_get1 (W1.length - 1) (by omega)]
          convert hm_W1 (W1.length - 1) (by omega) using 2; omega
        rw [hgetL]
        have hsucc := cycleList_succ_getElem M.nxt d0 (W1.length - 1) (by omega)
        have hnx_d : M.nxt ((cycleList M.nxt d0)[W1.length - 1]'(by omega)) = d := by
          rw [hsucc]; convert hW_getd using 2; omega
        rw [if_pos hnx_d, if_pos (hnxt_invd_eq_invd.mpr hBA), hnxt_d_W10 hW2 hW1pos, hm_W1 0 hW1pos]
  have hcyc : cycleList M'.nxt d0' = L' :=
    cycleList_eq_of_spec M'.nxt d0' L' hL'_ne rfl hL'_nodup hstep hlast
  -- Now construct `u` and check the algebraic identity + norm bound!
  let r : FreeGroup X := (M.wordOfCycle f0)⁻¹
  let u2 : FreeGroup X := M.wordOfList W1 * M.wordOfList B
  let u1 : FreeGroup X := u2 * r
  let u : FreeGroup X := if FreeGroup.norm u1 ≤ FreeGroup.norm u2 then u1 else u2
  have hr_eq : r = (M.wordOfList B)⁻¹ * M.wordOfList [d] * (M.wordOfList A)⁻¹ := by
    dsimp only [r, wordOfCycle]
    rw [hFsplit, M.wordOfList_append, M.wordOfList_append, M.wordOfList_singleton_inv d]
    group
  have hu1_eq : u1 = M.wordOfList W1 * M.wordOfList [d] * (M.wordOfList A)⁻¹ := by
    dsimp only [u1, u2]
    rw [hr_eq]; group
  have hconj_eq : u * r * u⁻¹ = u2 * r * u2⁻¹ := by
    dsimp only [u]
    split_ifs
    · dsimp only [u1]; group
    · rfl
  have hM'_word : M'.wordOfCycle d0' = M.wordOfList W1 * M.wordOfList B * M.wordOfList A * M.wordOfList W2 := by
    unfold wordOfCycle
    have hmap_lbl : (cycleList M'.nxt d0').map M'.lbl = merged.map M.lbl := by
      rw [hcyc, ← hL'_map, List.map_map]; rfl
    change FreeGroup.mk ((cycleList M'.nxt d0').map M'.lbl) = _
    rw [hmap_lbl]
    change M.wordOfList (W1 ++ (B ++ A) ++ W2) = _
    simp only [M.wordOfList_append, mul_assoc]
  have hword_id : M.wordOfCycle d0 = u * r * u⁻¹ * M'.wordOfCycle d0' := by
    rw [hconj_eq, hM'_word, hr_eq]
    dsimp only [u2, wordOfCycle]
    rw [hWsplit, M.wordOfList_append, M.wordOfList_append]
    group
  have hnorm_u : 2 * FreeGroup.norm u ≤ 2 * ((cycleList M.nxt d0).length - 1) + (orbit M.nxt f0).card := by
    have h1 : FreeGroup.norm u1 ≤ W1.length + 1 + A.length := by
      rw [hu1_eq]
      have h_mul1 := FreeGroup.norm_mul_le (M.wordOfList W1 * M.wordOfList [d]) (M.wordOfList A)⁻¹
      have h_mul2 := FreeGroup.norm_mul_le (M.wordOfList W1) (M.wordOfList [d])
      have h_inv : FreeGroup.norm (M.wordOfList A)⁻¹ = FreeGroup.norm (M.wordOfList A) :=
        norm_inv_eq _
      have hW1_le := M.norm_wordOfList_le W1
      have hd_le : FreeGroup.norm (M.wordOfList [d]) ≤ 1 := M.norm_wordOfList_le [d]
      have hA_le := M.norm_wordOfList_le A
      omega
    have h2 : FreeGroup.norm u2 ≤ W1.length + B.length := by
      dsimp only [u2]
      have h_mul := FreeGroup.norm_mul_le (M.wordOfList W1) (M.wordOfList B)
      have hW1_le := M.norm_wordOfList_le W1
      have hB_le := M.norm_wordOfList_le B
      omega
    have hFcard : (orbit M.nxt f0).card = A.length + 1 + B.length := by
      rw [← cycleList_length, hFsplit]; simp; omega
    have hW1_le_len : W1.length ≤ (cycleList M.nxt d0).length - 1 := by omega
    have h2u : 2 * FreeGroup.norm u ≤ FreeGroup.norm u1 + FreeGroup.norm u2 := by
      dsimp only [u]; split_ifs <;> omega
    omega
  refine ⟨u, d0', hword_id, hnorm_u, ?_⟩
  -- Every other nxt-cycle of M' is unchanged!
  intro x hx
  have hx_not_W : ¬ M.nxt.SameCycle d0 x.1 := by
    intro hsc
    have hmem : x.1 ∈ W1 ++ [d] ++ W2 := hWsplit ▸ (mem_cycleList_iff M.nxt d0 x.1).mpr hsc
    have hmem_m : x.1 ∈ merged := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, merged] at hmem ⊢
      rcases hmem with ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact (x.2.1 h).elim
      · exact Or.inr h
    have hmem_L' : x ∈ L' := by
      rw [← hL'_map, List.mem_map] at hmem_m
      rcases hmem_m with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    exact hx ((mem_cycleList_iff M'.nxt d0' x).mp (hcyc ▸ hmem_L'))
  have hx_not_F : ¬ M.nxt.SameCycle (M.inv d) x.1 := by
    intro hsc
    have hmem : x.1 ∈ [M.inv d] ++ BA := by
      have := (mem_cycleList_iff M.nxt (M.inv d) x.1).mpr hsc
      rwa [hFinvd, List.append_assoc] at this
    have hmem_m : x.1 ∈ merged := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, merged] at hmem ⊢
      rcases hmem with h | h
      · exact (x.2.2 h).elim
      · exact Or.inl (Or.inr h)
    have hmem_L' : x ∈ L' := by
      rw [← hL'_map, List.mem_map] at hmem_m
      rcases hmem_m with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    exact hx ((mem_cycleList_iff M'.nxt d0' x).mp (hcyc ▸ hmem_L'))
  have hP_cyc : ∀ z ∈ cycleList M.nxt x.1, z ≠ d ∧ z ≠ M.inv d := by
    intro z hz
    rw [mem_cycleList_iff] at hz
    exact ⟨fun h => hx_not_W (hd_in.trans (h ▸ hz.symm)),
      fun h => hx_not_F (h ▸ hz.symm)⟩
  let K : List M'.D := (cycleList M.nxt x.1).attach.map (fun z => ⟨z.1, hP_cyc z.1 z.2⟩)
  have hK_map : K.map (fun y : M'.D => y.1) = cycleList M.nxt x.1 :=
    map_val_attach_subtype (cycleList M.nxt x.1) hP_cyc
  have hK_len : K.length = (cycleList M.nxt x.1).length := by
    have := congrArg List.length hK_map; simpa [List.length_map] using this
  have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M.nxt x.1 (by rw [← hK_map, h]; rfl)
  have hK_get : ∀ i (hi : i < K.length), (K[i]'hi).1 = (cycleList M.nxt x.1)[i]'(by omega) := by
    intro i hi
    have h1 := List.getElem_map (f := fun y : M'.D => y.1) (l := K) (i := i) (h := by simpa using hi)
    rw [← h1]; simp only [hK_map]
  have hK_head : K.head hK_ne = x := by
    apply Subtype.ext
    rw [List.head_eq_getElem, hK_get 0 (List.length_pos_of_ne_nil hK_ne)]
    simp [cycleList]
  have hK_nodup : K.Nodup := List.Nodup.of_map (fun y : M'.D => y.1) (by rw [hK_map]; exact cycleList_nodup M.nxt x.1)
  have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
    intro i hi
    apply Subtype.ext
    rw [M.peel_nxt_eq d hd hconn hrem, hK_get i, hK_get (i + 1)]
    have hsucc := cycleList_succ_getElem M.nxt x.1 i (by omega)
    have hp := hP_cyc _ (List.getElem_mem (by omega : i + 1 < (cycleList M.nxt x.1).length))
    rw [hsucc, if_neg hp.1, if_neg hp.2]
  have hK_last : M'.nxt (K.getLast hK_ne) = x := by
    apply Subtype.ext
    rw [M.peel_nxt_eq d hd hconn hrem, List.getLast_eq_getElem, hK_get]
    have hlast_M := cycleList_last_apply M.nxt x.1
    rw [List.getLast_eq_getElem] at hlast_M
    have hpos_x : 0 < (cycleList M.nxt x.1).length := by
      rw [cycleList_length]; exact orbit_card_pos M.nxt x.1
    have hgetL : (cycleList M.nxt x.1)[K.length - 1]'(by omega) =
        (cycleList M.nxt x.1)[(cycleList M.nxt x.1).length - 1]'(by omega) := by congr 1; omega
    rw [hgetL, hlast_M, if_neg x.2.1, if_neg x.2.2]
  rw [cycleList_eq_of_spec M'.nxt x K hK_ne hK_head hK_nodup hK_step hK_last]
  exact hK_map

lemma isRelator_inv {R : Finset (FreeGroup X)} {r : FreeGroup X} (hr : IsRelator R r) :
    IsRelator R r⁻¹ := by
  rcases hr with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

/-- Every connected planar map with `k = M.F - 1` inner faces labeled by `R ∪ R⁻¹` yields an
    EXACT length-`k` factorization of its outer boundary word `M.wordOfCycle d0`. -/
theorem planar_factorization [DecidableEq X] (R : Finset (FreeGroup X))
    (M : CombMap X) (hp : M.IsPlanar) (d0 : M.D)
    (hfaces : ∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
      ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0)) :
    IsFactorization R (M.wordOfCycle d0) (M.F - 1) := by
  suffices h : ∀ (k : ℕ) (M : CombMap X), M.F = k + 1 → M.IsPlanar → ∀ d0 : M.D,
      (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
        ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0)) →
      IsFactorization R (M.wordOfCycle d0) k by
    have hFpos : 1 ≤ M.F := by
      unfold F numCycles
      exact Finset.card_pos.mpr ⟨orbit M.nxt d0, Finset.mem_image_of_mem _ (Finset.mem_univ d0)⟩
    exact h (M.F - 1) M (by omega) hp d0 hfaces
  intro k
  induction k with
  | zero =>
    intro M hF hp d0 _
    refine ⟨[], rfl, by simp, ?_⟩
    simpa using M.planar_F1_word_eq_one hp hF d0
  | succ k ih =>
    intro M hF hp d0 hfaces
    -- Since M is connected and M.F ≥ 2, there is d ∈ cycleList M.nxt d0 with ¬ M.nxt.SameCycle d (M.inv d)!
    have hex : ∃ d : M.D, M.nxt.SameCycle d0 d ∧ ¬ M.nxt.SameCycle d (M.inv d) := by
      by_contra hall
      push Not at hall
      have hclosed := ((connected_iff_closed M).mp hp.1).2 (fun x => M.nxt.SameCycle d0 x)
        ⟨d0, Equiv.Perm.SameCycle.refl M.nxt d0⟩
        (fun x hx => hx.trans (hall x hx))
        (fun x hx => hx.trans ⟨1, by simp⟩)
      have hF1 : M.F = 1 := by
        unfold F numCycles
        have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d0} := by
          ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨x, rfl⟩; exact (orbit_eq_iff.mpr (hclosed x)).symm
          · rintro rfl; exact ⟨d0, rfl⟩
        rw [himg, Finset.card_singleton]
      omega
    rcases hex with ⟨d, hd_in, hd⟩
    have hinvd_out : ¬ M.nxt.SameCycle d0 (M.inv d) := fun h => hd (hd_in.symm.trans h)
    rcases hfaces (M.inv d) hinvd_out with ⟨f0, hf0_sc, hf0_rel⟩
    by_cases hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d
    · rcases M.peel_cycleList_and_word d0 d f0 hd_in hd hf0_sc.symm hp.1 hrem with
        ⟨u, d0', hword, _, hother⟩
      have hp' : (M.peel d hd hp.1 hrem).IsPlanar := by
        refine ⟨M.peel_connected d hd hp.1 hrem, ?_⟩
        have hc := M.peel_cardD d hd hp.1 hrem
        have hF' := M.peel_F d hd hp.1 hrem
        have hV' := M.peel_V d hd hp.1 hrem
        have he := hp.2
        omega
      have hF' : (M.peel d hd hp.1 hrem).F = k + 1 := by have := M.peel_F d hd hp.1 hrem; omega
      have hfaces' : ∀ x : (M.peel d hd hp.1 hrem).D, ¬ (M.peel d hd hp.1 hrem).nxt.SameCycle d0' x →
          ∃ f' : (M.peel d hd hp.1 hrem).D, (M.peel d hd hp.1 hrem).nxt.SameCycle x f' ∧
            IsRelator R ((M.peel d hd hp.1 hrem).wordOfCycle f') := by
        intro x hx
        have hcyc_x : (cycleList (M.peel d hd hp.1 hrem).nxt x).map (fun y => y.1) = cycleList M.nxt x.1 :=
          hother x hx
        have hx_not_d0 : ¬ M.nxt.SameCycle d0 x.1 := by
          intro hsc
          have hd_mem : d ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 d).mpr (hsc.symm.trans hd_in)
          rw [← hcyc_x, List.mem_map] at hd_mem
          rcases hd_mem with ⟨y, _, hyd⟩
          exact y.2.1 hyd
        rcases hfaces x.1 hx_not_d0 with ⟨f1, hf1_sc, hf1_rel⟩
        have hf1_mem : f1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 f1).mpr hf1_sc
        rw [← hcyc_x, List.mem_map] at hf1_mem
        rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
        refine ⟨f1', (mem_cycleList_iff (M.peel d hd hp.1 hrem).nxt x f1').mp hf1'_mem, ?_⟩
        have hnot_d0' : ¬ (M.peel d hd hp.1 hrem).nxt.SameCycle d0' f1' := fun h =>
          hx (h.trans ((mem_cycleList_iff (M.peel d hd hp.1 hrem).nxt x f1').mp hf1'_mem).symm)
        have hcyc_f1' := hother f1' hnot_d0'
        have hword_eq : (M.peel d hd hp.1 hrem).wordOfCycle f1' = M.wordOfCycle f1 := by
          unfold wordOfCycle wordOfList
          rw [← hf1'_val, ← hcyc_f1']
          congr 1
          induction cycleList (M.peel d hd hp.1 hrem).nxt f1' with
          | nil => rfl
          | cons a t iht => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl a.1)) iht
        rwa [hword_eq]
      rcases ih (M.peel d hd hp.1 hrem) hF' hp' d0' hfaces' with ⟨L', hlen', hrel', hprod'⟩
      refine ⟨(u, (M.wordOfCycle f0)⁻¹) :: L', by simp [hlen'], ?_, ?_⟩
      · intro p hp_mem
        simp only [List.mem_cons] at hp_mem
        rcases hp_mem with rfl | h
        · exact isRelator_inv hf0_rel
        · exact hrel' p h
      · simp only [List.map_cons, List.prod_cons, conjTerm]
        rw [← hprod']; exact hword
    · -- M.D = {d, M.inv d}: k = 0, M.F = 2, wordOfCycle d0 = (wordOfCycle f0)⁻¹!
      push Not at hrem
      have hnxtd : M.nxt d = d := by
        by_contra h; exact hd ⟨1, by simpa using hrem (M.nxt d) h⟩
      have hnxtid : M.nxt (M.inv d) = M.inv d := by
        by_contra h
        have h1 := hrem (M.nxt (M.inv d))
        by_cases h2 : M.nxt (M.inv d) = d
        · exact hd ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) h2).symm⟩
        · exact h (h1 h2)
      have hF2 : M.F = 2 := by
        unfold F numCycles
        have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d, orbit M.nxt (M.inv d)} := by
          ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨x, rfl⟩
            by_cases hxd : x = d; exact Or.inl (by rw [hxd])
            exact Or.inr (by rw [hrem x hxd])
          · rintro (rfl | rfl); exact ⟨d, rfl⟩; exact ⟨M.inv d, rfl⟩
        rw [himg, Finset.card_pair (fun h => hd (orbit_eq_iff.mp h))]
      have hk0 : k = 0 := by omega
      subst hk0
      have hd0_eq : d0 = d := by
        by_contra h; exact hd (hd_in.symm.trans (by rw [hrem d0 h]))
      have hf0_eq : f0 = M.inv d := by
        by_cases h : f0 = d
        · exfalso; exact hd (h ▸ hf0_sc.symm)
        · exact hrem f0 h
      have hcyc_d : cycleList M.nxt d = [d] :=
        cycleList_eq_of_spec M.nxt d [d] (by simp) rfl (by simp) (by intro i hi; simp at hi) (by simpa using hnxtd)
      have hcyc_id : cycleList M.nxt (M.inv d) = [M.inv d] :=
        cycleList_eq_of_spec M.nxt (M.inv d) [M.inv d] (by simp) rfl (by simp) (by intro i hi; simp at hi) (by simpa using hnxtid)
      refine ⟨[(1, (M.wordOfCycle f0)⁻¹)], rfl, ?_, ?_⟩
      · intro p hp_mem; simp only [List.mem_singleton] at hp_mem; rw [hp_mem]; exact isRelator_inv hf0_rel
      · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, conjTerm, one_mul, inv_one]
        rw [hd0_eq, hf0_eq]; unfold wordOfCycle
        rw [hcyc_d, hcyc_id, M.wordOfList_singleton_inv d, _root_.inv_inv]

/-! ### Section 3C: Initial planar bouquet construction (`polyMap`, `addSpur`, `wedgeSum`, `bouquetMap`) -/

/-- Helper: `numCycles` of `Equiv.sumCongr p1 p2` is `numCycles p1 + numCycles p2`. -/
lemma numCycles_sumCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p1 : Equiv.Perm α) (p2 : Equiv.Perm β) :
    numCycles ((Equiv.sumCongr p1 p2 : Equiv.Perm (α ⊕ β))) = numCycles p1 + numCycles p2 := by
  let q : Equiv.Perm (α ⊕ β) := Equiv.sumCongr p1 p2
  have hP : ∀ x : α ⊕ β, Sum.isLeft (q x) = true ↔ Sum.isLeft x = true := by
    rintro (a | b) <;> simp [q]
  change numCycles q = numCycles p1 + numCycles p2
  rw [numCycles_split q (fun x => Sum.isLeft x = true) hP]
  let e1 : α ≃ {x : α ⊕ β // Sum.isLeft x = true} :=
    { toFun := fun a => ⟨Sum.inl a, rfl⟩
      invFun := fun x => match x with | ⟨Sum.inl a, _⟩ => a | ⟨Sum.inr _, h⟩ => absurd h (by simp)
      left_inv := fun _ => rfl
      right_inv := fun x => by rcases x with ⟨a | b, h⟩; rfl; exact absurd h (by simp) }
  let e2 : β ≃ {x : α ⊕ β // ¬ (Sum.isLeft x = true)} :=
    { toFun := fun b => ⟨Sum.inr b, by simp⟩
      invFun := fun x => match x with | ⟨Sum.inr b, _⟩ => b | ⟨Sum.inl _, h⟩ => absurd rfl h
      left_inv := fun _ => rfl
      right_inv := fun x => by rcases x with ⟨a | b, h⟩; exact absurd rfl h; rfl }
  have h1 : q.subtypePerm hP = e1.permCongr p1 := by
    ext x; rcases x with ⟨a | b, h⟩
    · simp [q, e1, Equiv.permCongr_apply]
    · exact absurd h (by simp)
  have h2 : q.subtypePerm (p := fun x => ¬ (Sum.isLeft x = true))
      (fun x => not_congr (hP x)) = e2.permCongr p2 := by
    ext x; rcases x with ⟨a | b, h⟩
    · exact absurd rfl h
    · simp [q, e2, Equiv.permCongr_apply]
  rw [h1, h2, numCycles_equiv e1 p1, numCycles_equiv e2 p2]

lemma not_sameCycle_sumCongr_inl_inr {α β : Type*} (p1 : Equiv.Perm α) (p2 : Equiv.Perm β)
    (a : α) (b : β) : ¬ Equiv.Perm.SameCycle (Equiv.sumCongr p1 p2 : Equiv.Perm (α ⊕ β)) (Sum.inl a) (Sum.inr b) := by
  let q : Equiv.Perm (α ⊕ β) := Equiv.sumCongr p1 p2
  rintro ⟨k, hk⟩
  have hzpow : ∀ (k : ℤ) (a : α), (q ^ k) (Sum.inl a) = Sum.inl ((p1 ^ k) a) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih (p1 a)
    | pred n ih =>
      intro a
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih (p1⁻¹ a)
  change (q ^ k) (Sum.inl a) = Sum.inr b at hk
  rw [hzpow] at hk
  exact Sum.inl_ne_inr hk

/-- Cyclic shift permutation `i ↦ i + 1 (mod n)` on `Fin n` (`0 < n`). -/
def finShift (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.2
    by_cases h : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hi := i.2
    by_cases h : i.1 = 0
    · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn, Nat.mod_self]
    · have h1 : i.1 + n - 1 = (i.1 - 1) + n := by omega
      have h2 : i.1 - 1 < n := by omega
      have h3 : 1 ≤ i.1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.sub_add_cancel h3, Nat.mod_eq_of_lt hi]

/-- Single polygon map for a nonempty word `w : List (X × Bool)` (`V = n, E = n, F = 2`). -/
abbrev polyMap (w : List (X × Bool)) (hw : w ≠ []) : CombMap X :=
  let n := w.length
  have hn : 0 < n := List.length_pos_of_ne_nil hw
  let sh := finShift n hn
  { D := Fin n × Bool
    inv := Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.swap false true)
    inv_inv := by ext ⟨i, b⟩ <;> cases b <;> rfl
    inv_ne := by rintro ⟨i, b⟩ h; cases b <;> simp at h
    nxt :=
      { toFun := fun p => if p.2 then (sh⁻¹ p.1, true) else (sh p.1, false)
        invFun := fun p => if p.2 then (sh p.1, true) else (sh⁻¹ p.1, false)
        left_inv := fun ⟨i, b⟩ => by cases b <;> simp
        right_inv := fun ⟨i, b⟩ => by cases b <;> simp }
    lbl := fun ⟨i, b⟩ => if b then ((w[i.1]'i.2).1, !(w[i.1]'i.2).2) else w[i.1]'i.2
    lbl_inv := fun ⟨i, b⟩ => by cases b <;> simp }

lemma polyMap_spec (w : List (X × Bool)) (hw : w ≠ []) :
    let M := polyMap w hw
    let hn : 0 < w.length := List.length_pos_of_ne_nil hw
    let d0 : M.D := (⟨0, hn⟩, false)
    M.IsPlanar ∧
    M.F = 2 ∧
    M.wordOfCycle d0 = FreeGroup.mk w ∧
    (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
      ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧
        M.wordOfCycle f0 = (FreeGroup.mk w)⁻¹ ∧
        (orbit M.nxt f0).card = w.length) := by
  intro M hn d0
  set n := w.length
  let sh := finShift n hn
  have hsh_pow : ∀ k : ℕ, (sh ^ k) ⟨0, hn⟩ = ⟨k % n, Nat.mod_lt _ hn⟩ := by
    intro k
    induction k with
    | zero => apply Fin.ext; simp [Nat.zero_mod]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      apply Fin.ext
      change (k % n + 1) % n = (k + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  -- Compute cycleList M.nxt d0 = (List.finRange n).map (fun i => (i, false))
  let Lout : List M.D := (List.finRange n).map (fun i => (i, false))
  have hLout_ne : Lout ≠ [] := by
    intro h; have := congrArg List.length h; simp [Lout] at this; omega
  have hLout_head : Lout.head hLout_ne = d0 := by
    rw [List.head_eq_getElem]; simp [Lout, d0]
  have hLout_nodup : Lout.Nodup :=
    (List.nodup_finRange n).map (fun i j h => (Prod.mk.inj h).1)
  have hLout_step : ∀ i (hi : i + 1 < Lout.length), M.nxt (Lout[i]'(Nat.lt_of_succ_lt hi)) = Lout[i + 1]'hi := by
    intro i hi
    have hin : i + 1 < n := by simpa [Lout] using hi
    simp only [Lout, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · apply Fin.ext; change (i + 1) % n = i + 1; exact Nat.mod_eq_of_lt hin
    · rfl
  have hLout_last : M.nxt (Lout.getLast hLout_ne) = d0 := by
    rw [List.getLast_eq_getElem]
    simp only [Lout, List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
    apply Prod.ext
    · apply Fin.ext; change (n - 1 + 1) % n = 0; rw [Nat.sub_add_cancel hn, Nat.mod_self]
    · rfl
  have hcyc_out : cycleList M.nxt d0 = Lout :=
    cycleList_eq_of_spec M.nxt d0 Lout hLout_ne hLout_head hLout_nodup hLout_step hLout_last
  -- Compute cycleList M.nxt (⟨n - 1, _⟩, true) = ((List.finRange n).reverse).map (fun i => (i, true))
  let f0 : M.D := (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, true)
  let Lin : List M.D := (List.finRange n).reverse.map (fun i => (i, true))
  have hLin_ne : Lin ≠ [] := by
    intro h; have := congrArg List.length h; simp [Lin] at this; omega
  have hLin_get : ∀ i (hi : i < n), Lin[i]'(by simp [Lin]; exact hi) =
      (⟨n - 1 - i, by omega⟩, true) := by
    intro i hi
    simp only [Lin, List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
    apply Prod.ext
    · apply Fin.ext; simp
    · rfl
  have hLin_head : Lin.head hLin_ne = f0 := by
    rw [List.head_eq_getElem, hLin_get 0 hn]; rfl
  have hLin_nodup : Lin.Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange n)).map (fun i j h => (Prod.mk.inj h).1)
  have hLin_step : ∀ i (hi : i + 1 < Lin.length), M.nxt (Lin[i]'(Nat.lt_of_succ_lt hi)) = Lin[i + 1]'hi := by
    intro i hi
    have hin : i + 1 < n := by simpa [Lin] using hi
    rw [hLin_get i (by omega), hLin_get (i + 1) hin]
    apply Prod.ext
    · apply Fin.ext
      change (n - 1 - i + n - 1) % n = n - 1 - (i + 1)
      rw [show n - 1 - i + n - 1 = (n - 1 - (i + 1)) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    · rfl
  have hLin_last : M.nxt (Lin.getLast hLin_ne) = f0 := by
    rw [List.getLast_eq_getElem]
    have hlen : Lin.length = n := by simp [Lin]
    have hget : Lin[Lin.length - 1]'(by omega) = (⟨0, hn⟩, true) := by
      have hidx : Lin.length - 1 = n - 1 := by omega
      have h1 := hLin_get (n - 1) (by omega)
      have h2 : Lin[Lin.length - 1]'(by omega) = Lin[n - 1]'(by omega) := by congr 1
      rw [h2, h1]
      apply Prod.ext
      · apply Fin.ext; simp
      · rfl
    rw [hget]
    apply Prod.ext
    · apply Fin.ext
      change (0 + n - 1) % n = n - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    · rfl
  have hcyc_in : cycleList M.nxt f0 = Lin :=
    cycleList_eq_of_spec M.nxt f0 Lin hLin_ne hLin_head hLin_nodup hLin_step hLin_last
  -- Check every dart is in orbit d0 or orbit f0 (and they are disjoint!)
  have hmem_out : ∀ i : Fin n, M.nxt.SameCycle d0 (i, false) := fun i =>
    (mem_cycleList_iff M.nxt d0 (i, false)).mp (by rw [hcyc_out]; simp [Lout])
  have hmem_in : ∀ i : Fin n, M.nxt.SameCycle f0 (i, true) := fun i =>
    (mem_cycleList_iff M.nxt f0 (i, true)).mp (by rw [hcyc_in]; simp [Lin])
  have hdisj_oi : ¬ M.nxt.SameCycle d0 f0 := by
    intro h
    have hmem : f0 ∈ Lout := hcyc_out ▸ (mem_cycleList_iff M.nxt d0 f0).mpr h
    simp only [Lout, f0, List.mem_map, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨_, h1⟩
    cases h1
  have hF2 : M.F = 2 := by
    unfold F numCycles
    have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d0, orbit M.nxt f0} := by
      ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, b⟩, rfl⟩
        cases b
        · exact Or.inl (orbit_eq_iff.mpr (hmem_out i)).symm
        · exact Or.inr (orbit_eq_iff.mpr (hmem_in i)).symm
      · rintro (rfl | rfl); exact ⟨d0, rfl⟩; exact ⟨f0, rfl⟩
    rw [himg, Finset.card_pair (fun h => hdisj_oi (orbit_eq_iff.mp h))]
  -- Check M.vn is a fixed-point-free involution, so 2 * M.V = M.cardD!
  have hvn_inv : M.vn * M.vn = 1 := by
    ext ⟨i, b⟩
    · cases b
      · change (sh (sh⁻¹ i)).1 = i.1; simp
      · change (sh⁻¹ (sh i)).1 = i.1; simp
    · cases b <;> rfl
  have hvn_ne : ∀ x : M.D, M.vn x ≠ x := by
    rintro ⟨i, b⟩ h
    cases b <;> simp [M, polyMap, vn] at h
  have h2V : 2 * M.V = M.cardD := card_even_of_fpf_involution M.vn hvn_inv hvn_ne
  have hconn : M.Connected := by
    rw [connected_iff_closed]
    refine ⟨⟨d0⟩, fun S ⟨⟨i0, b0⟩, hS0⟩ hinv hnxt ⟨i, b⟩ => ?_⟩
    have hreach_all : ∀ x y : M.D, M.nxt.SameCycle x y → S x → S y := by
      intro x y hxy hx
      rcases (sameCycle_iff_exists_nat M.nxt).mp hxy with ⟨k, rfl⟩
      clear hxy
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hnxt ((M.nxt ^ k) x) ih
    have hS_d0 : S d0 := by
      cases b0
      · exact hreach_all (i0, false) d0 (hmem_out i0).symm hS0
      · have hS_inv : S (i0, false) := hinv (i0, true) hS0
        exact hreach_all (i0, false) d0 (hmem_out i0).symm hS_inv
    cases b
    · exact hreach_all d0 (i, false) (hmem_out i) hS_d0
    · have hSi : S (i, false) := hreach_all d0 (i, false) (hmem_out i) hS_d0
      exact hinv (i, false) hSi
  have hword_out : M.wordOfCycle d0 = FreeGroup.mk w := by
    unfold wordOfCycle wordOfList
    rw [hcyc_out]
    congr 1
    apply List.ext_getElem
    · simp [Lout, n]
    · intro i hi1 hi2
      simp [Lout, M, polyMap]
  have hword_in : M.wordOfCycle f0 = (FreeGroup.mk w)⁻¹ := by
    unfold wordOfCycle wordOfList
    rw [hcyc_in]
    change FreeGroup.mk (Lin.map M.lbl) = FreeGroup.mk (FreeGroup.invRev w)
    congr 1
    apply List.ext_getElem
    · simp [Lin, FreeGroup.invRev, n]
    · intro i hi1 hi2
      have hin : i < n := by simpa [Lin] using hi1
      rw [List.getElem_map, hLin_get i hin]
      simp only [M, ↓reduceIte, FreeGroup.invRev, List.getElem_map, List.getElem_reverse, List.length_map]
      rfl
  refine ⟨⟨hconn, by omega⟩, hF2, hword_out, ?_⟩
  intro ⟨i, b⟩ hx
  cases b
  · exact (hx (hmem_out i)).elim
  · refine ⟨f0, (hmem_in i).symm, hword_in, ?_⟩
    rw [← cycleList_length, hcyc_in]; simp [Lin, n]

/-- Add a single stem edge `(a, flip a)` at the base corner `d0` of `M`, wrapping `wordOfCycle d0` in `a * w * a⁻¹`. -/
abbrev addSpur (M : CombMap X) (d0 : M.D) (a : X × Bool) : CombMap X :=
  let nxt0 : Equiv.Perm (Bool ⊕ M.D) := Equiv.sumCongr (Equiv.swap false true) M.nxt
  { D := Bool ⊕ M.D
    inv := Equiv.sumCongr (Equiv.swap false true) M.inv
    inv_inv := by
      ext x; rcases x with b | d
      · cases b <;> rfl
      · exact congrArg Sum.inr (M.inv_apply_inv d)
    inv_ne := by
      rintro (b | d) h
      · cases b <;> simp at h
      · exact M.inv_ne d (Sum.inr.inj h)
    nxt := nxt0 * Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0))
    lbl := fun x => match x with
      | Sum.inl false => a
      | Sum.inl true => (a.1, !a.2)
      | Sum.inr d => M.lbl d
    lbl_inv := by
      rintro (b | d)
      · cases b <;> simp
      · exact M.lbl_inv d }

lemma addSpur_spec (M : CombMap X) (d0 : M.D) (a : X × Bool) (hp : M.IsPlanar) :
    let M' := M.addSpur d0 a
    let d0' : M'.D := Sum.inl false
    M'.IsPlanar ∧
    M'.F = M.F ∧
    M'.wordOfCycle d0' = FreeGroup.mk [a] * M.wordOfCycle d0 * (FreeGroup.mk [a])⁻¹ ∧
    (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
      ∃ y : M.D, x = Sum.inr y ∧ ¬ M.nxt.SameCycle d0 y ∧
        M'.wordOfCycle x = M.wordOfCycle y ∧ (orbit M'.nxt x).card = (orbit M.nxt y).card) := by
  intro M' d0'
  let nxt0 : Equiv.Perm (Bool ⊕ M.D) := Equiv.sumCongr (Equiv.swap false true) M.nxt
  let inv0 : Equiv.Perm (Bool ⊕ M.D) := Equiv.sumCongr (Equiv.swap false true) M.inv
  have hswap_F : ¬ nxt0.SameCycle (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) :=
    not_sameCycle_sumCongr_inl_inr _ _ _ _
  have hF' : M'.F = M.F := by
    have h1 := numCycles_mul_swap_of_not_sameCycle nxt0 hswap_F
    have h2 : numCycles nxt0 = numCycles (Equiv.swap false true) + M.F := numCycles_sumCongr _ _
    have hsw : numCycles (Equiv.swap false true) = 1 := by
      unfold numCycles
      have himg : Finset.univ.image (orbit (Equiv.swap false true)) = {orbit (Equiv.swap false true) false} := by
        ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨b, rfl⟩; cases b; rfl
          exact (orbit_eq_iff.mpr ⟨1, by simp⟩).symm
        · rintro rfl; exact ⟨false, rfl⟩
      rw [himg, Finset.card_singleton]
    change numCycles (nxt0 * Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0))) = M.F
    omega
  have hvn_eq : M'.vn = (Equiv.sumCongr (1 : Equiv.Perm Bool) M.vn : Equiv.Perm (Bool ⊕ M.D)) *
      Equiv.swap (Sum.inl true) (Sum.inr (M.inv (M.nxt⁻¹ d0))) := by
    ext x
    rcases x with b | d
    · cases b
      · change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inl true)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by simp),
            Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by simp)]
        rfl
      · change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inl false)) = _
        rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        change Sum.inr (M.nxt (M.nxt⁻¹ d0)) = Sum.inr (M.nxt (M.inv (M.inv (M.nxt⁻¹ d0))))
        rw [M.inv_apply_inv]
    · by_cases hd : d = M.inv (M.nxt⁻¹ d0)
      · subst hd
        change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr (M.inv (M.inv (M.nxt⁻¹ d0))))) = _
        rw [M.inv_apply_inv, Equiv.swap_apply_right, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        rfl
      · have hne : M.inv d ≠ M.nxt⁻¹ d0 := fun h => hd (by rw [← h, M.inv_apply_inv])
        change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr (M.inv d))) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by intro h; exact hne (Sum.inr.inj h))]
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by intro h; exact hd (Sum.inr.inj h))]
        rfl
  have hV' : M'.V = M.V + 1 := by
    unfold V; rw [hvn_eq]
    have hns := not_sameCycle_sumCongr_inl_inr (1 : Equiv.Perm Bool) M.vn true (M.inv (M.nxt⁻¹ d0))
    have h1 := numCycles_mul_swap_of_not_sameCycle (Equiv.sumCongr (1 : Equiv.Perm Bool) M.vn) hns
    have h2 := numCycles_sumCongr (1 : Equiv.Perm Bool) M.vn
    rw [numCycles_one] at h2
    have hb2 : Fintype.card Bool = 2 := rfl
    omega
  have hcard' : M'.cardD = M.cardD + 2 := by
    change Fintype.card (Bool ⊕ M.D) = Fintype.card M.D + 2
    rw [Fintype.card_sum]; simp; omega
  have hconn' : M'.Connected := by
    rw [connected_iff_closed]
    refine ⟨⟨d0'⟩, fun S ⟨x0, hx0⟩ hinv hnxt y => ?_⟩
    -- Notice M'.nxt (Sum.inl false) = Sum.inr d0, M'.inv (Sum.inl false) = Sum.inl true
    -- First show ∃ z : M.D, S (Sum.inr z)
    have hM_ne : ∃ z : M.D, S (Sum.inr z) := by
      rcases x0 with b | z
      · cases b
        · refine ⟨d0, ?_⟩
          have := hnxt (Sum.inl false) hx0
          simpa [M', addSpur, nxt0] using this
        · have h1 : S (Sum.inl false) := hinv (Sum.inl true) hx0
          refine ⟨d0, ?_⟩
          have := hnxt (Sum.inl false) h1
          simpa [M', addSpur, nxt0] using this
      · exact ⟨z, hx0⟩
    -- Show S (Sum.inr z) holds for ALL z : M.D (since M is connected!)
    have hM_all : ∀ z : M.D, S (Sum.inr z) := by
      apply ((connected_iff_closed M).mp hp.1).2 (fun z => S (Sum.inr z)) hM_ne
      · intro z hz; exact hinv (Sum.inr z) hz
      · intro z hz
        by_cases hzd : z = M.nxt⁻¹ d0
        · subst hzd
          have h1 : S (Sum.inl true) := by
            have := hnxt (Sum.inr (M.nxt⁻¹ d0)) hz
            simpa [M', addSpur, nxt0] using this
          have h2 : S (Sum.inl false) := hinv (Sum.inl true) h1
          have h3 : S (Sum.inr d0) := by
            have := hnxt (Sum.inl false) h2
            simpa [M', addSpur, nxt0] using this
          simpa [perm_apply_inv] using h3
        · have := hnxt (Sum.inr z) hz
          have hstep : M'.nxt (Sum.inr z) = Sum.inr (M.nxt z) := by
            change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr z)) = _
            rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hzd)]; rfl
          rwa [hstep] at this
    rcases y with b | z
    · have h1 : S (Sum.inl true) := by
        have := hnxt (Sum.inr (M.nxt⁻¹ d0)) (hM_all (M.nxt⁻¹ d0))
        simpa [M', addSpur, nxt0] using this
      cases b
      · exact hinv (Sum.inl true) h1
      · exact h1
    · exact hM_all z
  -- Compute outer cycleList M'.nxt d0' = [inl false] ++ (cycleList M.nxt d0).map inr ++ [inl true]
  let Lout : List M'.D := [Sum.inl false] ++ (cycleList M.nxt d0).map Sum.inr ++ [Sum.inl true]
  have hLout_ne : Lout ≠ [] := by simp [Lout]
  have hLout_head : Lout.head hLout_ne = d0' := rfl
  have hLout_nodup : Lout.Nodup := by
    have h1 : ((cycleList M.nxt d0).map (Sum.inr : M.D → M'.D)).Nodup :=
      (cycleList_nodup M.nxt d0).map (fun _ _ h => Sum.inr.inj h)
    simp only [Lout, List.cons_append, List.nil_append, List.nodup_cons, List.mem_append,
      List.mem_map, List.mem_singleton, not_or]
    refine ⟨⟨by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm, by intro h; cases h⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨h1, by simp, fun a ha b hb hab => ?_⟩
    simp only [List.mem_map] at ha; rcases ha with ⟨_, _, rfl⟩
    simp only [List.mem_singleton] at hb; rw [hb] at hab; exact Sum.inr_ne_inl hab
  have hLout_len : Lout.length = (cycleList M.nxt d0).length + 2 := by simp [Lout]
  have hLout_step : ∀ i (hi : i + 1 < Lout.length), M'.nxt (Lout[i]'(Nat.lt_of_succ_lt hi)) = Lout[i + 1]'hi := by
    intro i hi
    cases i with
    | zero =>
      have h0 : Lout[0]'(by omega) = Sum.inl false := rfl
      have h1 : Lout[1]'hi = Sum.inr d0 := by
        simp only [Lout, List.cons_append, List.nil_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp only [List.length_map, cycleList_length]; exact orbit_card_pos M.nxt d0)]
        simp [cycleList]
      rw [h0, h1]; simp [M', addSpur, nxt0]
    | succ j =>
      have hj_le : j + 1 ≤ (cycleList M.nxt d0).length := by omega
      by_cases hlt : j + 1 < (cycleList M.nxt d0).length
      · have hj : j < (cycleList M.nxt d0).length := by omega
        have hg1 : Lout[j + 1]'(by omega) = Sum.inr ((cycleList M.nxt d0)[j]'hj) := by
          simp only [Lout, List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hg2 : Lout[j + 2]'hi = Sum.inr ((cycleList M.nxt d0)[j + 1]'hlt) := by
          simp only [Lout, List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]
        rw [hg1, hg2]
        have hsucc := cycleList_succ_getElem M.nxt d0 j hlt
        have hne : (cycleList M.nxt d0)[j]'hj ≠ M.nxt⁻¹ d0 := by
          intro heq
          have h1 : (cycleList M.nxt d0)[j + 1]'hlt = d0 := by
            rw [← hsucc, heq, perm_apply_inv]
          have h0 : (cycleList M.nxt d0)[0]'(by omega) = d0 := by simp [cycleList]
          have := (List.Nodup.getElem_inj_iff (cycleList_nodup M.nxt d0)).mp (h1.trans h0.symm)
          omega
        change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr ((cycleList M.nxt d0)[j]'hj))) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
        exact congrArg Sum.inr hsucc
      · have heq : j + 1 = (cycleList M.nxt d0).length := by omega
        have hj : j < (cycleList M.nxt d0).length := by omega
        have hg1 : Lout[j + 1]'(by omega) = Sum.inr ((cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0)) := by
          simp only [Lout, List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simpa using hj), List.getElem_map, List.getLast_eq_getElem]
          congr 2; omega
        have hg2 : Lout[j + 2]'hi = Sum.inl true := by
          simp only [Lout, List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by simp; omega)]
          have h0 : j + 1 - ((cycleList M.nxt d0).map (Sum.inr : M.D → M'.D)).length = 0 := by simp; omega
          simp [h0]
        rw [hg1, hg2]
        have hlast_eq : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = M.nxt⁻¹ d0 := by
          apply M.nxt.injective; rw [perm_apply_inv]; exact cycleList_last_apply M.nxt d0
        rw [hlast_eq]
        change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr (M.nxt⁻¹ d0))) = Sum.inl true
        rw [Equiv.swap_apply_right]; rfl
  have hLout_last : M'.nxt (Lout.getLast hLout_ne) = d0' := by
    have hgl : Lout.getLast hLout_ne = Sum.inl true := by simp [Lout]
    rw [hgl]
    change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inl true)) = Sum.inl false
    rw [Equiv.swap_apply_of_ne_of_ne (by intro h; cases h) (by simp)]; rfl
  have hcyc_out : cycleList M'.nxt d0' = Lout :=
    cycleList_eq_of_spec M'.nxt d0' Lout hLout_ne hLout_head hLout_nodup hLout_step hLout_last
  have hword_out : M'.wordOfCycle d0' = FreeGroup.mk [a] * M.wordOfCycle d0 * (FreeGroup.mk [a])⁻¹ := by
    unfold wordOfCycle
    rw [hcyc_out]
    change M'.wordOfList ([Sum.inl false] ++ (cycleList M.nxt d0).map Sum.inr ++ [Sum.inl true]) = _
    rw [M'.wordOfList_append, M'.wordOfList_append]
    have h1 : M'.wordOfList [Sum.inl false] = FreeGroup.mk [a] := rfl
    have h2 : M'.wordOfList ((cycleList M.nxt d0).map Sum.inr) = M.wordOfList (cycleList M.nxt d0) := by
      unfold wordOfList; rw [List.map_map]; rfl
    have h3 : M'.wordOfList [Sum.inl true] = (FreeGroup.mk [a])⁻¹ := rfl
    rw [h1, h2, h3]
  refine ⟨⟨hconn', by have := hp.2; omega⟩, hF', hword_out, ?_⟩
  intro x hx
  rcases x with b | y
  · exfalso
    have hmem : Sum.inl b ∈ Lout := by cases b <;> simp [Lout]
    exact hx ((mem_cycleList_iff M'.nxt d0' (Sum.inl b)).mp (hcyc_out ▸ hmem))
  · have hy_not : ¬ M.nxt.SameCycle d0 y := by
      intro hsc
      have hmem : Sum.inr y ∈ Lout := by
        simp only [Lout, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨y, (mem_cycleList_iff M.nxt d0 y).mpr hsc, rfl⟩)
      exact hx ((mem_cycleList_iff M'.nxt d0' (Sum.inr y)).mp (hcyc_out ▸ hmem))
    -- Cycle of Sum.inr y in M' is literally (cycleList M.nxt y).map Sum.inr!
    let K : List M'.D := (cycleList M.nxt y).map Sum.inr
    have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M.nxt y (by simpa [K] using h)
    have hK_head : K.head hK_ne = Sum.inr y := by
      rw [List.head_eq_getElem]; simp [K, cycleList]
    have hK_nodup : K.Nodup := (cycleList_nodup M.nxt y).map (fun _ _ h => Sum.inr.inj h)
    have hK_ne_pred : ∀ z ∈ cycleList M.nxt y, z ≠ M.nxt⁻¹ d0 := by
      intro z hz hzeq
      rw [mem_cycleList_iff] at hz
      have hsc : M.nxt.SameCycle d0 (M.nxt⁻¹ d0) := ⟨-1, by simp⟩
      exact hy_not (hsc.trans (hzeq ▸ hz.symm))
    have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
      intro i hi
      have hi' : i + 1 < (cycleList M.nxt y).length := by simpa [K] using hi
      simp only [K, List.getElem_map]
      have hne := hK_ne_pred _ (List.getElem_mem (Nat.lt_of_succ_lt hi'))
      change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
      exact congrArg Sum.inr (cycleList_succ_getElem M.nxt y i hi')
    have hK_last : M'.nxt (K.getLast hK_ne) = Sum.inr y := by
      have hgl : K.getLast hK_ne = Sum.inr ((cycleList M.nxt y).getLast (cycleList_ne_nil M.nxt y)) := by
        simp [K, List.getLast_map]
      rw [hgl]
      have hne := hK_ne_pred _ (List.getLast_mem (cycleList_ne_nil M.nxt y))
      change nxt0 (Equiv.swap (Sum.inl false) (Sum.inr (M.nxt⁻¹ d0)) (Sum.inr _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
      exact congrArg Sum.inr (cycleList_last_apply M.nxt y)
    have hcyc_y : cycleList M'.nxt (Sum.inr y) = K :=
      cycleList_eq_of_spec M'.nxt (Sum.inr y) K hK_ne hK_head hK_nodup hK_step hK_last
    refine ⟨y, rfl, hy_not, ?_, ?_⟩
    · unfold wordOfCycle wordOfList; rw [hcyc_y]; dsimp only [K]; rw [List.map_map]; rfl
    · rw [← cycleList_length, hcyc_y, ← cycleList_length]; simp [K]

/-- Wedge-sum of two planar maps at their base corners `d1, d2`, multiplying their outer boundary words. -/
abbrev wedgeSum (M1 : CombMap X) (d1 : M1.D) (M2 : CombMap X) (d2 : M2.D) : CombMap X :=
  { D := M1.D ⊕ M2.D
    inv := Equiv.sumCongr M1.inv M2.inv
    inv_inv := by
      ext x; rcases x with a | b
      · exact congrArg Sum.inl (M1.inv_apply_inv a)
      · exact congrArg Sum.inr (M2.inv_apply_inv b)
    inv_ne := by
      rintro (a | b) h
      · exact M1.inv_ne a (Sum.inl.inj h)
      · exact M2.inv_ne b (Sum.inr.inj h)
    nxt := (Equiv.sumCongr M1.nxt M2.nxt) * Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2))
    lbl := Sum.elim M1.lbl M2.lbl
    lbl_inv := by
      rintro (a | b)
      · exact M1.lbl_inv a
      · exact M2.lbl_inv b }

lemma wedgeSum_spec (M1 : CombMap X) (d1 : M1.D) (M2 : CombMap X) (d2 : M2.D)
    (hp1 : M1.IsPlanar) (hp2 : M2.IsPlanar) :
    let M' := wedgeSum M1 d1 M2 d2
    let d0' : M'.D := Sum.inl d1
    M'.IsPlanar ∧
    M'.F + 1 = M1.F + M2.F ∧
    M'.wordOfCycle d0' = M1.wordOfCycle d1 * M2.wordOfCycle d2 ∧
    (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
      (∃ y : M1.D, x = Sum.inl y ∧ ¬ M1.nxt.SameCycle d1 y ∧
        M'.wordOfCycle x = M1.wordOfCycle y ∧ (orbit M'.nxt x).card = (orbit M1.nxt y).card) ∨
      (∃ y : M2.D, x = Sum.inr y ∧ ¬ M2.nxt.SameCycle d2 y ∧
        M'.wordOfCycle x = M2.wordOfCycle y ∧ (orbit M'.nxt x).card = (orbit M2.nxt y).card)) := by
  intro M' d0'
  let nxt0 : Equiv.Perm (M1.D ⊕ M2.D) := Equiv.sumCongr M1.nxt M2.nxt
  have hF' : M'.F + 1 = M1.F + M2.F := by
    have hns : ¬ nxt0.SameCycle (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) :=
      not_sameCycle_sumCongr_inl_inr M1.nxt M2.nxt (M1.nxt⁻¹ d1) (M2.nxt⁻¹ d2)
    have h1 := numCycles_mul_swap_of_not_sameCycle nxt0 hns
    have h2 : numCycles nxt0 = M1.F + M2.F := numCycles_sumCongr M1.nxt M2.nxt
    change numCycles (nxt0 * Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2))) + 1 = _
    omega
  have hvn_eq : M'.vn = (Equiv.sumCongr M1.vn M2.vn : Equiv.Perm (M1.D ⊕ M2.D)) *
      Equiv.swap (Sum.inl (M1.inv (M1.nxt⁻¹ d1))) (Sum.inr (M2.inv (M2.nxt⁻¹ d2))) := by
    ext x
    rcases x with a | b
    · by_cases ha : a = M1.inv (M1.nxt⁻¹ d1)
      · subst ha
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl (M1.inv (M1.inv (M1.nxt⁻¹ d1))))) = _
        rw [M1.inv_apply_inv, Equiv.swap_apply_left, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        change Sum.inr (M2.nxt (M2.nxt⁻¹ d2)) = Sum.inr (M2.nxt (M2.inv (M2.inv (M2.nxt⁻¹ d2))))
        rw [M2.inv_apply_inv]
      · have hne : M1.inv a ≠ M1.nxt⁻¹ d1 := fun h => ha (by rw [← h, M1.inv_apply_inv])
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl (M1.inv a))) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by intro h; exact hne (Sum.inl.inj h)) (by simp),
            Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by intro h; exact ha (Sum.inl.inj h)) (by simp)]
        rfl
    · by_cases hb : b = M2.inv (M2.nxt⁻¹ d2)
      · subst hb
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr (M2.inv (M2.inv (M2.nxt⁻¹ d2))))) = _
        rw [M2.inv_apply_inv, Equiv.swap_apply_right, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        change Sum.inl (M1.nxt (M1.nxt⁻¹ d1)) = Sum.inl (M1.nxt (M1.inv (M1.inv (M1.nxt⁻¹ d1))))
        rw [M1.inv_apply_inv]
      · have hne : M2.inv b ≠ M2.nxt⁻¹ d2 := fun h => hb (by rw [← h, M2.inv_apply_inv])
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr (M2.inv b))) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by intro h; exact hne (Sum.inr.inj h)),
            Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by intro h; exact hb (Sum.inr.inj h))]
        rfl
  have hV' : M'.V + 1 = M1.V + M2.V := by
    unfold V; rw [hvn_eq]
    have hns := not_sameCycle_sumCongr_inl_inr M1.vn M2.vn (M1.inv (M1.nxt⁻¹ d1)) (M2.inv (M2.nxt⁻¹ d2))
    have h1 := numCycles_mul_swap_of_not_sameCycle (Equiv.sumCongr M1.vn M2.vn : Equiv.Perm (M1.D ⊕ M2.D)) hns
    have h2 := numCycles_sumCongr M1.vn M2.vn
    omega
  have hcard' : M'.cardD = M1.cardD + M2.cardD := by
    unfold cardD; exact Fintype.card_sum
  -- Connectedness:
  have hconn' : M'.Connected := by
    rw [connected_iff_closed]
    refine ⟨⟨d0'⟩, fun S ⟨x0, hx0⟩ hinv hnxt y => ?_⟩
    -- Helper: if S contains any inl a, it contains ALL inl a' (and then inr d2, hence ALL inr b'!)
    -- Notice: M'.nxt (inl (M1.nxt⁻¹ d1)) = inr d2, and M'.nxt (inr (M2.nxt⁻¹ d2)) = inl d1!
    -- Wait: to prove M1-closedness of (S ∘ inl) we just need: when S contains (inl (M1.nxt⁻¹ d1)),
    -- we get S (inr d2), and by M2-connectedness we get S (inr (M2.nxt⁻¹ d2)), which jumps to S (inl d1)!
    -- Even cleaner: prove S (Sum.inl a) holds for all a OR S (Sum.inr b) holds for all b?
    -- Wait: define S1 a := S (inl a), S2 b := S (inr b).
    -- Show: if S (inl (M1.nxt⁻¹ d1)) → S (inr d2) and S (inr (M2.nxt⁻¹ d2)) → S (inl d1).
    -- Better: by finite induction on M'.Reach, show M'.Reach (inl a) (inl (M1.nxt a)) for ALL a!
    have hstep1 : ∀ a : M1.D, a ≠ M1.nxt⁻¹ d1 → M'.nxt (Sum.inl a) = Sum.inl (M1.nxt a) := by
      intro a ha
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl a)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using ha) (by simp)]; rfl
    have hstep2 : ∀ b : M2.D, b ≠ M2.nxt⁻¹ d2 → M'.nxt (Sum.inr b) = Sum.inr (M2.nxt b) := by
      intro b hb
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr b)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hb)]; rfl
    have hjmp12 : M'.nxt (Sum.inl (M1.nxt⁻¹ d1)) = Sum.inr d2 := by
      simp [M', wedgeSum, nxt0]
    have hjmp21 : M'.nxt (Sum.inr (M2.nxt⁻¹ d2)) = Sum.inl d1 := by
      simp [M', wedgeSum, nxt0]
    -- Show: S is closed under M'.nxt⁻¹, Wait: S is finite, so S (M'.nxt x) ↔ S x!
    have hS_nxt_pow : ∀ (n : ℕ) (x : M'.D), S x → S ((M'.nxt ^ n) x) := by
      intro n
      induction n with
      | zero => intro x hx; exact hx
      | succ n ih => intro x hx; rw [pow_succ', Equiv.Perm.mul_apply]; exact hnxt _ (ih x hx)
    have hS_sc : ∀ x y : M'.D, M'.nxt.SameCycle x y → S x → S y := by
      intro x y hxy hx
      rcases (sameCycle_iff_exists_nat M'.nxt).mp hxy with ⟨n, rfl⟩
      exact hS_nxt_pow n x hx
    -- Show M'.nxt connects inl d1 to inl (M1.nxt⁻¹ d1) to inr d2 to inr (M2.nxt⁻¹ d2) to inl d1!
    have hsc_12 : M'.nxt.SameCycle (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inl d1) := by
      -- Walk along cycleList M2.nxt d2 from inr d2 to inr (M2.nxt⁻¹ d2), then jump to inl d1!
      have hwalk2 : ∀ k (hk : k < (cycleList M2.nxt d2).length),
          M'.nxt.SameCycle (Sum.inr d2) (Sum.inr ((cycleList M2.nxt d2)[k]'hk)) := by
        intro k
        induction k with
        | zero => intro hk; simp [cycleList]; exact Equiv.Perm.SameCycle.refl _ _
        | succ k ih =>
          intro hk
          have hk' : k < (cycleList M2.nxt d2).length := by omega
          have hne : (cycleList M2.nxt d2)[k]'hk' ≠ M2.nxt⁻¹ d2 := by
            intro heq
            have hsucc := cycleList_succ_getElem M2.nxt d2 k hk
            rw [heq, perm_apply_inv] at hsucc
            have h0 : (cycleList M2.nxt d2)[0]'(by omega) = d2 := by simp [cycleList]
            have := (List.Nodup.getElem_inj_iff (cycleList_nodup M2.nxt d2)).mp (hsucc.symm.trans h0.symm)
            omega
          exact (ih hk').trans ⟨1, by
            rw [zpow_one, hstep2 _ hne]
            exact congrArg Sum.inr (cycleList_succ_getElem M2.nxt d2 k hk)⟩
      have hpos2 : 0 < (cycleList M2.nxt d2).length := by
        rw [cycleList_length]; exact orbit_card_pos M2.nxt d2
      have hlast2 : (cycleList M2.nxt d2)[(cycleList M2.nxt d2).length - 1]'(by omega) = M2.nxt⁻¹ d2 := by
        rw [← List.getLast_eq_getElem (cycleList_ne_nil M2.nxt d2)]
        apply M2.nxt.injective; rw [perm_apply_inv]; exact cycleList_last_apply M2.nxt d2
      have h1 : M'.nxt.SameCycle (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr d2) := ⟨1, by simpa using hjmp12⟩
      have h2 : M'.nxt.SameCycle (Sum.inr d2) (Sum.inr (M2.nxt⁻¹ d2)) := by
        simpa [hlast2] using hwalk2 ((cycleList M2.nxt d2).length - 1) (by omega)
      have h3 : M'.nxt.SameCycle (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl d1) := ⟨1, by simpa using hjmp21⟩
      exact (h1.trans h2).trans h3
    have hsc_21 : M'.nxt.SameCycle (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr d2) := by
      have hwalk1 : ∀ k (hk : k < (cycleList M1.nxt d1).length),
          M'.nxt.SameCycle (Sum.inl d1) (Sum.inl ((cycleList M1.nxt d1)[k]'hk)) := by
        intro k
        induction k with
        | zero => intro hk; simp [cycleList]; exact Equiv.Perm.SameCycle.refl _ _
        | succ k ih =>
          intro hk
          have hk' : k < (cycleList M1.nxt d1).length := by omega
          have hne : (cycleList M1.nxt d1)[k]'hk' ≠ M1.nxt⁻¹ d1 := by
            intro heq
            have hsucc := cycleList_succ_getElem M1.nxt d1 k hk
            rw [heq, perm_apply_inv] at hsucc
            have h0 : (cycleList M1.nxt d1)[0]'(by omega) = d1 := by simp [cycleList]
            have := (List.Nodup.getElem_inj_iff (cycleList_nodup M1.nxt d1)).mp (hsucc.symm.trans h0.symm)
            omega
          exact (ih hk').trans ⟨1, by
            rw [zpow_one, hstep1 _ hne]
            exact congrArg Sum.inl (cycleList_succ_getElem M1.nxt d1 k hk)⟩
      have hpos1 : 0 < (cycleList M1.nxt d1).length := by
        rw [cycleList_length]; exact orbit_card_pos M1.nxt d1
      have hlast1 : (cycleList M1.nxt d1)[(cycleList M1.nxt d1).length - 1]'(by omega) = M1.nxt⁻¹ d1 := by
        rw [← List.getLast_eq_getElem (cycleList_ne_nil M1.nxt d1)]
        apply M1.nxt.injective; rw [perm_apply_inv]; exact cycleList_last_apply M1.nxt d1
      have h1 : M'.nxt.SameCycle (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl d1) := ⟨1, by simpa using hjmp21⟩
      have h2 : M'.nxt.SameCycle (Sum.inl d1) (Sum.inl (M1.nxt⁻¹ d1)) := by
        simpa [hlast1] using hwalk1 ((cycleList M1.nxt d1).length - 1) (by omega)
      have h3 : M'.nxt.SameCycle (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr d2) := ⟨1, by simpa using hjmp12⟩
      exact (h1.trans h2).trans h3
    -- Now S ∘ inl is closed under M1.inv AND M1.nxt, and S ∘ inr is closed under M2.inv AND M2.nxt!
    have hcl1 : ∀ a : M1.D, S (Sum.inl a) → S (Sum.inl (M1.nxt a)) := by
      intro a ha
      by_cases h : a = M1.nxt⁻¹ d1
      · subst h; rw [perm_apply_inv]; exact hS_sc _ _ hsc_12 ha
      · rw [← hstep1 a h]; exact hnxt _ ha
    have hcl2 : ∀ b : M2.D, S (Sum.inr b) → S (Sum.inr (M2.nxt b)) := by
      intro b hb
      by_cases h : b = M2.nxt⁻¹ d2
      · subst h; rw [perm_apply_inv]; exact hS_sc _ _ hsc_21 hb
      · rw [← hstep2 b h]; exact hnxt _ hb
    have hM1_all : (∃ a : M1.D, S (Sum.inl a)) → ∀ a : M1.D, S (Sum.inl a) := fun hne =>
      ((connected_iff_closed M1).mp hp1.1).2 (fun a => S (Sum.inl a)) hne
        (fun a ha => hinv (Sum.inl a) ha) hcl1
    have hM2_all : (∃ b : M2.D, S (Sum.inr b)) → ∀ b : M2.D, S (Sum.inr b) := fun hne =>
      ((connected_iff_closed M2).mp hp2.1).2 (fun b => S (Sum.inr b)) hne
        (fun b hb => hinv (Sum.inr b) hb) hcl2
    have hboth : (∀ a : M1.D, S (Sum.inl a)) ∧ (∀ b : M2.D, S (Sum.inr b)) := by
      rcases x0 with a0 | b0
      · have h1 := hM1_all ⟨a0, hx0⟩
        have hb : S (Sum.inr d2) := hjmp12 ▸ hnxt _ (h1 (M1.nxt⁻¹ d1))
        exact ⟨h1, hM2_all ⟨d2, hb⟩⟩
      · have h2 := hM2_all ⟨b0, hx0⟩
        have ha : S (Sum.inl d1) := hjmp21 ▸ hnxt _ (h2 (M2.nxt⁻¹ d2))
        exact ⟨hM1_all ⟨d1, ha⟩, h2⟩
    rcases y with a | b
    · exact hboth.1 a
    · exact hboth.2 b
  -- Compute outer cycleList M'.nxt d0' = (cycleList M1.nxt d1).map inl ++ (cycleList M2.nxt d2).map inr
  let Lout : List M'.D := (cycleList M1.nxt d1).map Sum.inl ++ (cycleList M2.nxt d2).map Sum.inr
  have hLout_ne : Lout ≠ [] := by
    intro h
    have h1 : (cycleList M1.nxt d1).map (Sum.inl : M1.D → M1.D ⊕ M2.D) = [] := (List.append_eq_nil_iff.mp h).1
    exact cycleList_ne_nil M1.nxt d1 (List.map_eq_nil_iff.mp h1)
  have hLout_head : Lout.head hLout_ne = d0' := by
    rw [List.head_eq_getElem]
    rw [List.getElem_append_left (by simp only [List.length_map, cycleList_length]; exact orbit_card_pos M1.nxt d1)]
    simp [cycleList, d0']
  have hLout_nodup : Lout.Nodup := by
    rw [List.nodup_append]
    refine ⟨(cycleList_nodup M1.nxt d1).map (fun _ _ h => Sum.inl.inj h),
      (cycleList_nodup M2.nxt d2).map (fun _ _ h => Sum.inr.inj h), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩; rcases hb with ⟨_, _, rfl⟩
    exact Sum.inl_ne_inr hab
  have hLout_len : Lout.length = (cycleList M1.nxt d1).length + (cycleList M2.nxt d2).length := by
    simp [Lout]
  have hLout_step : ∀ i (hi : i + 1 < Lout.length), M'.nxt (Lout[i]'(Nat.lt_of_succ_lt hi)) = Lout[i + 1]'hi := by
    intro i hi
    by_cases h1 : i + 1 < (cycleList M1.nxt d1).length
    · have hi1 : i < (cycleList M1.nxt d1).length := by omega
      have hg1 : Lout[i]'(by omega) = Sum.inl ((cycleList M1.nxt d1)[i]'hi1) := by
        dsimp only [Lout]; rw [List.getElem_append_left (by simpa using hi1), List.getElem_map]
      have hg2 : Lout[i + 1]'hi = Sum.inl ((cycleList M1.nxt d1)[i + 1]'h1) := by
        dsimp only [Lout]; rw [List.getElem_append_left (by simpa using h1), List.getElem_map]
      rw [hg1, hg2]
      have hsucc := cycleList_succ_getElem M1.nxt d1 i h1
      have hne : (cycleList M1.nxt d1)[i]'hi1 ≠ M1.nxt⁻¹ d1 := by
        intro heq; rw [heq, perm_apply_inv] at hsucc
        have h0 : (cycleList M1.nxt d1)[0]'(by omega) = d1 := by simp [cycleList]
        have := (List.Nodup.getElem_inj_iff (cycleList_nodup M1.nxt d1)).mp (hsucc.symm.trans h0.symm)
        omega
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hne) (by simp)]
      exact congrArg Sum.inl hsucc
    · by_cases h2 : i + 1 = (cycleList M1.nxt d1).length
      · have hi1 : i < (cycleList M1.nxt d1).length := by omega
        have hg1 : Lout[i]'(by omega) = Sum.inl ((cycleList M1.nxt d1).getLast (cycleList_ne_nil M1.nxt d1)) := by
          dsimp only [Lout]; rw [List.getElem_append_left (by simpa using hi1), List.getElem_map, List.getLast_eq_getElem]
          congr 2; omega
        have hg2 : Lout[i + 1]'hi = Sum.inr d2 := by
          dsimp only [Lout]; rw [List.getElem_append_right (by simp; omega), List.getElem_map]
          have h0 : i + 1 - (orbit M1.nxt d1).card = 0 := by
            rw [← cycleList_length]; omega
          simp [cycleList, h0]
        rw [hg1, hg2]
        have hlast_eq : (cycleList M1.nxt d1).getLast (cycleList_ne_nil M1.nxt d1) = M1.nxt⁻¹ d1 := by
          apply M1.nxt.injective; rw [perm_apply_inv]; exact cycleList_last_apply M1.nxt d1
        rw [hlast_eq]
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl (M1.nxt⁻¹ d1))) = Sum.inr d2
        rw [Equiv.swap_apply_left]; simp [nxt0]
      · have hj1 : i - (cycleList M1.nxt d1).length < (cycleList M2.nxt d2).length := by omega
        have hj2 : i + 1 - (cycleList M1.nxt d1).length < (cycleList M2.nxt d2).length := by omega
        have hg1 : Lout[i]'(by omega) = Sum.inr ((cycleList M2.nxt d2)[i - (cycleList M1.nxt d1).length]'hj1) := by
          dsimp only [Lout]; rw [List.getElem_append_right (by simp; omega), List.getElem_map]
          simp only [List.length_map]
        have hg2 : Lout[i + 1]'hi = Sum.inr ((cycleList M2.nxt d2)[i + 1 - (cycleList M1.nxt d1).length]'hj2) := by
          dsimp only [Lout]; rw [List.getElem_append_right (by simp; omega), List.getElem_map]
          simp only [List.length_map]
        rw [hg1, hg2]
        have hidx : i - (cycleList M1.nxt d1).length + 1 = i + 1 - (cycleList M1.nxt d1).length := by omega
        have hsucc := cycleList_succ_getElem M2.nxt d2 (i - (cycleList M1.nxt d1).length) (by omega)
        have hne : (cycleList M2.nxt d2)[i - (cycleList M1.nxt d1).length]'hj1 ≠ M2.nxt⁻¹ d2 := by
          intro heq; rw [heq, perm_apply_inv] at hsucc
          have h0 : (cycleList M2.nxt d2)[0]'(by omega) = d2 := by simp [cycleList]
          have := (List.Nodup.getElem_inj_iff (cycleList_nodup M2.nxt d2)).mp (hsucc.symm.trans h0.symm)
          omega
        change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr _)) = _
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
        apply congrArg Sum.inr
        rw [hsucc]; congr 1
  have hLout_last : M'.nxt (Lout.getLast hLout_ne) = d0' := by
    have hpos2 : 0 < (cycleList M2.nxt d2).length := by
      rw [cycleList_length]; exact orbit_card_pos M2.nxt d2
    have hgl : Lout.getLast hLout_ne = Sum.inr ((cycleList M2.nxt d2).getLast (cycleList_ne_nil M2.nxt d2)) := by
      dsimp only [Lout]
      rw [List.getLast_append_of_ne_nil _ (by simp [cycleList_ne_nil]), List.getLast_map]
    rw [hgl]
    have hlast_eq : (cycleList M2.nxt d2).getLast (cycleList_ne_nil M2.nxt d2) = M2.nxt⁻¹ d2 := by
      apply M2.nxt.injective; rw [perm_apply_inv]; exact cycleList_last_apply M2.nxt d2
    rw [hlast_eq]; simp [M', wedgeSum, nxt0, d0']
  have hcyc_out : cycleList M'.nxt d0' = Lout :=
    cycleList_eq_of_spec M'.nxt d0' Lout hLout_ne hLout_head hLout_nodup hLout_step hLout_last
  have hword_out : M'.wordOfCycle d0' = M1.wordOfCycle d1 * M2.wordOfCycle d2 := by
    unfold wordOfCycle
    rw [hcyc_out]
    change M'.wordOfList ((cycleList M1.nxt d1).map Sum.inl ++ (cycleList M2.nxt d2).map Sum.inr) = _
    rw [M'.wordOfList_append]
    unfold wordOfList; rw [List.map_map, List.map_map]; rfl
  refine ⟨⟨hconn', by have := hp1.2; have := hp2.2; omega⟩, hF', hword_out, ?_⟩
  intro x hx
  rcases x with y | y
  · left
    have hy_not : ¬ M1.nxt.SameCycle d1 y := by
      intro hsc
      have hmem : Sum.inl y ∈ Lout := by
        simp only [Lout, List.mem_append, List.mem_map]
        exact Or.inl ⟨y, (mem_cycleList_iff M1.nxt d1 y).mpr hsc, rfl⟩
      exact hx ((mem_cycleList_iff M'.nxt d0' (Sum.inl y)).mp (hcyc_out ▸ hmem))
    let K : List M'.D := (cycleList M1.nxt y).map Sum.inl
    have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M1.nxt y (by simpa [K] using h)
    have hK_head : K.head hK_ne = Sum.inl y := by rw [List.head_eq_getElem]; simp [K, cycleList]
    have hK_nodup : K.Nodup := (cycleList_nodup M1.nxt y).map (fun _ _ h => Sum.inl.inj h)
    have hK_ne_pred : ∀ z ∈ cycleList M1.nxt y, z ≠ M1.nxt⁻¹ d1 := by
      intro z hz hzeq
      rw [mem_cycleList_iff] at hz
      have hsc1 : M1.nxt.SameCycle d1 (M1.nxt⁻¹ d1) := ⟨-1, by simp⟩
      exact hy_not (hsc1.trans (hzeq ▸ hz.symm))
    have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
      intro i hi
      have hi' : i + 1 < (cycleList M1.nxt y).length := by simpa [K] using hi
      simp only [K, List.getElem_map]
      have hne := hK_ne_pred _ (List.getElem_mem (Nat.lt_of_succ_lt hi'))
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hne) (by simp)]
      exact congrArg Sum.inl (cycleList_succ_getElem M1.nxt y i hi')
    have hK_last : M'.nxt (K.getLast hK_ne) = Sum.inl y := by
      have hgl : K.getLast hK_ne = Sum.inl ((cycleList M1.nxt y).getLast (cycleList_ne_nil M1.nxt y)) := by
        simp [K, List.getLast_map]
      rw [hgl]
      have hne := hK_ne_pred _ (List.getLast_mem (cycleList_ne_nil M1.nxt y))
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hne) (by simp)]
      exact congrArg Sum.inl (cycleList_last_apply M1.nxt y)
    have hcyc_y : cycleList M'.nxt (Sum.inl y) = K :=
      cycleList_eq_of_spec M'.nxt (Sum.inl y) K hK_ne hK_head hK_nodup hK_step hK_last
    refine ⟨y, rfl, hy_not, ?_, ?_⟩
    · unfold wordOfCycle wordOfList; rw [hcyc_y]; dsimp only [K]; rw [List.map_map]; rfl
    · rw [← cycleList_length, hcyc_y, ← cycleList_length]; simp [K]
  · right
    have hy_not : ¬ M2.nxt.SameCycle d2 y := by
      intro hsc
      have hmem : Sum.inr y ∈ Lout := by
        simp only [Lout, List.mem_append, List.mem_map]
        exact Or.inr ⟨y, (mem_cycleList_iff M2.nxt d2 y).mpr hsc, rfl⟩
      exact hx ((mem_cycleList_iff M'.nxt d0' (Sum.inr y)).mp (hcyc_out ▸ hmem))
    let K : List M'.D := (cycleList M2.nxt y).map Sum.inr
    have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M2.nxt y (by simpa [K] using h)
    have hK_head : K.head hK_ne = Sum.inr y := by rw [List.head_eq_getElem]; simp [K, cycleList]
    have hK_nodup : K.Nodup := (cycleList_nodup M2.nxt y).map (fun _ _ h => Sum.inr.inj h)
    have hK_ne_pred : ∀ z ∈ cycleList M2.nxt y, z ≠ M2.nxt⁻¹ d2 := by
      intro z hz hzeq
      rw [mem_cycleList_iff] at hz
      have hsc2 : M2.nxt.SameCycle d2 (M2.nxt⁻¹ d2) := ⟨-1, by simp⟩
      exact hy_not (hsc2.trans (hzeq ▸ hz.symm))
    have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
      intro i hi
      have hi' : i + 1 < (cycleList M2.nxt y).length := by simpa [K] using hi
      simp only [K, List.getElem_map]
      have hne := hK_ne_pred _ (List.getElem_mem (Nat.lt_of_succ_lt hi'))
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
      exact congrArg Sum.inr (cycleList_succ_getElem M2.nxt y i hi')
    have hK_last : M'.nxt (K.getLast hK_ne) = Sum.inr y := by
      have hgl : K.getLast hK_ne = Sum.inr ((cycleList M2.nxt y).getLast (cycleList_ne_nil M2.nxt y)) := by
        simp [K, List.getLast_map]
      rw [hgl]
      have hne := hK_ne_pred _ (List.getLast_mem (cycleList_ne_nil M2.nxt y))
      change nxt0 (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr _)) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]
      exact congrArg Sum.inr (cycleList_last_apply M2.nxt y)
    have hcyc_y : cycleList M'.nxt (Sum.inr y) = K :=
      cycleList_eq_of_spec M'.nxt (Sum.inr y) K hK_ne hK_head hK_nodup hK_step hK_last
    refine ⟨y, rfl, hy_not, ?_, ?_⟩
    · unfold wordOfCycle wordOfList; rw [hcyc_y]; dsimp only [K]; rw [List.map_map]; rfl
    · rw [← cycleList_length, hcyc_y, ← cycleList_length]; simp [K]

/-- Build a planar bouquet map for any nonempty list `L` of `(u, r)` with `r ∈ R ∪ R⁻¹` and `r ≠ 1`. -/
lemma exists_bouquetMap [DecidableEq X] (R : Finset (FreeGroup X))
    (L : List (FreeGroup X × FreeGroup X)) (hL_ne : L ≠ [])
    (hL_rel : ∀ p ∈ L, IsRelator R p.2 ∧ p.2 ≠ 1) :
    ∃ (M : CombMap X) (d0 : M.D),
      M.IsPlanar ∧
      M.F = L.length + 1 ∧
      M.wordOfCycle d0 = (L.map conjTerm).prod ∧
      (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
        ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0) ∧
          (orbit M.nxt f0).card ≤ maxRelatorLength R) := by
  -- Helper: wrap a map in a word `u_w : List (X × Bool)` by iterating `addSpur`.
  have hwrap : ∀ (uw : List (X × Bool)) (M : CombMap X) (d0 : M.D),
      M.IsPlanar →
      (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
        ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0) ∧
          (orbit M.nxt f0).card ≤ maxRelatorLength R) →
      ∃ (M' : CombMap X) (d0' : M'.D),
        M'.IsPlanar ∧
        M'.F = M.F ∧
        M'.wordOfCycle d0' = FreeGroup.mk uw * M.wordOfCycle d0 * (FreeGroup.mk uw)⁻¹ ∧
        (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
          ∃ f0 : M'.D, M'.nxt.SameCycle x f0 ∧ IsRelator R (M'.wordOfCycle f0) ∧
            (orbit M'.nxt f0).card ≤ maxRelatorLength R) := by
    intro uw
    induction uw with
    | nil =>
      intro M d0 hp hf
      exact ⟨M, d0, hp, rfl, by change M.wordOfCycle d0 = 1 * M.wordOfCycle d0 * 1⁻¹; group, hf⟩
    | cons a rest ih =>
      intro M d0 hp hf
      rcases ih M d0 hp hf with ⟨M1, d1, hp1, hF1, hw1, hf1⟩
      rcases M1.addSpur_spec d1 a hp1 with ⟨hp2, hF2, hw2, hf2⟩
      refine ⟨M1.addSpur d1 a, Sum.inl false, hp2, by omega, ?_, ?_⟩
      · rw [hw2, hw1]
        have hmk : FreeGroup.mk (a :: rest) = FreeGroup.mk [a] * FreeGroup.mk rest := by
          change FreeGroup.mk ([a] ++ rest) = _; rw [FreeGroup.mul_mk]
        rw [hmk]; group
      · intro x hx
        rcases hf2 x hx with ⟨y, rfl, hy_not, hwy, hcy⟩
        rcases hf1 y hy_not with ⟨f0, hf0_sc, hf0_rel, hf0_len⟩
        have hnf0 : ¬ (M1.addSpur d1 a).nxt.SameCycle (Sum.inl false) (Sum.inr f0) := by
          intro h; apply hx
          -- Since y and f0 are in the same M1.nxt-cycle (away from d1), inr y and inr f0 are in the same M'.nxt-cycle!
          have hf0_not : ¬ M1.nxt.SameCycle d1 f0 := fun h1 => hy_not (h1.trans hf0_sc.symm)
          -- Wait: use hf2 on Sum.inr f0? No, just prove M'.nxt.SameCycle (inr y) (inr f0)!
          have hpow : ∀ n : ℕ, ((M1.addSpur d1 a).nxt ^ n) (Sum.inr y) = Sum.inr ((M1.nxt ^ n) y) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
              rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', Equiv.Perm.mul_apply]
              have hne : (M1.nxt ^ n) y ≠ M1.nxt⁻¹ d1 := fun heq => hy_not (by
                have h1 : M1.nxt.SameCycle d1 (M1.nxt⁻¹ d1) := ⟨-1, by simp⟩
                have h2 : M1.nxt.SameCycle y ((M1.nxt ^ n) y) := ⟨n, by simp⟩
                exact h1.trans (heq ▸ h2.symm))
              change (Equiv.sumCongr (Equiv.swap false true) M1.nxt)
                (Equiv.swap (Sum.inl false) (Sum.inr (M1.nxt⁻¹ d1)) (Sum.inr _)) = _
              rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]; rfl
          rcases (sameCycle_iff_exists_nat M1.nxt).mp hf0_sc with ⟨n, hn⟩
          exact h.trans ⟨-(n : ℤ), by
            have := congrArg (⇑((M1.addSpur d1 a).nxt ^ (-(n : ℤ)))) (hpow n)
            rw [hn] at this; simpa [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] using this.symm⟩
        rcases hf2 (Sum.inr f0) hnf0 with ⟨f0', hf0'_eq, _, hwf0, hcf0⟩
        have hf0_eq : f0' = f0 := Sum.inr.inj hf0'_eq.symm
        subst f0'
        refine ⟨Sum.inr f0, ?_, by rwa [hwf0], by rwa [hcf0]⟩
        rcases (sameCycle_iff_exists_nat M1.nxt).mp hf0_sc with ⟨n, hn⟩
        have hpow : ∀ m : ℕ, ((M1.addSpur d1 a).nxt ^ m) (Sum.inr y) = Sum.inr ((M1.nxt ^ m) y) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply, ihm, pow_succ', Equiv.Perm.mul_apply]
            have hne : (M1.nxt ^ m) y ≠ M1.nxt⁻¹ d1 := fun heq => hy_not (by
              have h1 : M1.nxt.SameCycle d1 (M1.nxt⁻¹ d1) := ⟨-1, by simp⟩
              have h2 : M1.nxt.SameCycle y ((M1.nxt ^ m) y) := ⟨m, by simp⟩
              exact h1.trans (heq ▸ h2.symm))
            change (Equiv.sumCongr (Equiv.swap false true) M1.nxt)
              (Equiv.swap (Sum.inl false) (Sum.inr (M1.nxt⁻¹ d1)) (Sum.inr _)) = _
            rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]; rfl
        exact (sameCycle_iff_exists_nat _).mpr ⟨n, by rw [hpow n, hn]⟩
  -- Helper: single lollipop for `(u, r)` with `IsRelator R r` and `r ≠ 1`
  have hlollipop : ∀ (u r : FreeGroup X), IsRelator R r → r ≠ 1 →
      ∃ (M : CombMap X) (d0 : M.D),
        M.IsPlanar ∧ M.F = 2 ∧ M.wordOfCycle d0 = u * r * u⁻¹ ∧
        (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
          ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0) ∧
            (orbit M.nxt f0).card ≤ maxRelatorLength R) := by
    intro u r hr hne1
    have hw_ne : FreeGroup.toWord r ≠ [] := by
      intro h
      apply hne1
      rw [← FreeGroup.mk_toWord (x := r), h]; rfl
    have hnorm_le : (FreeGroup.toWord r).length ≤ maxRelatorLength R := by
      change FreeGroup.norm r ≤ R.sup FreeGroup.norm
      rcases hr with hr_in | hrinv_in
      · exact Finset.le_sup (f := FreeGroup.norm) hr_in
      · rw [← norm_inv_eq r]
        exact Finset.le_sup (f := FreeGroup.norm) hrinv_in
    rcases polyMap_spec (FreeGroup.toWord r) hw_ne with ⟨hp0, hF0, hw0, hf0⟩
    have hf0' : ∀ x : (polyMap (FreeGroup.toWord r) hw_ne).D,
        ¬ (polyMap (FreeGroup.toWord r) hw_ne).nxt.SameCycle (⟨0, List.length_pos_of_ne_nil hw_ne⟩, false) x →
        ∃ f0, (polyMap (FreeGroup.toWord r) hw_ne).nxt.SameCycle x f0 ∧
          IsRelator R ((polyMap (FreeGroup.toWord r) hw_ne).wordOfCycle f0) ∧
          (orbit (polyMap (FreeGroup.toWord r) hw_ne).nxt f0).card ≤ maxRelatorLength R := by
      intro x hx
      rcases hf0 x hx with ⟨f0, hf0_sc, hf0_w, hf0_c⟩
      refine ⟨f0, hf0_sc, ?_, by omega⟩
      rw [hf0_w, FreeGroup.mk_toWord]; exact isRelator_inv hr
    rcases hwrap (FreeGroup.toWord u) (polyMap (FreeGroup.toWord r) hw_ne)
      (⟨0, List.length_pos_of_ne_nil hw_ne⟩, false) hp0 hf0' with ⟨M', d0', hp', hF', hw', hf'⟩
    refine ⟨M', d0', hp', by omega, ?_, hf'⟩
    rw [hw', hw0, FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  -- Induction on nonempty list `L`:
  induction L with
  | nil => exact (hL_ne rfl).elim
  | cons p rest ih =>
    rcases p with ⟨u, r⟩
    have hp_rel := hL_rel (u, r) List.mem_cons_self
    rcases hlollipop u r hp_rel.1 hp_rel.2 with ⟨M1, d1, hp1, hF1, hw1, hf1⟩
    cases rest with
    | nil =>
      refine ⟨M1, d1, hp1, by simp [hF1], ?_, hf1⟩
      simpa [conjTerm] using hw1
    | cons p2 rest2 =>
      rcases ih (by simp) (fun q hq => hL_rel q (List.mem_cons_of_mem _ hq)) with
        ⟨M2, d2, hp2, hF2, hw2, hf2⟩
      rcases wedgeSum_spec M1 d1 M2 d2 hp1 hp2 with ⟨hp', hF', hw', hf'⟩
      refine ⟨wedgeSum M1 d1 M2 d2, Sum.inl d1, hp', by simp at hF2 ⊢; omega, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons, conjTerm] at hw2 ⊢
        rw [hw', hw1, hw2]
      · intro x hx
        rcases hf' x hx with
          ⟨y, rfl, hy_not, hwy, hcy⟩ | ⟨y, rfl, hy_not, hwy, hcy⟩
        · rcases hf1 y hy_not with ⟨f0, hf0_sc, hf0_rel, hf0_len⟩
          have hpow : ∀ n : ℕ, ((wedgeSum M1 d1 M2 d2).nxt ^ n) (Sum.inl y) = Sum.inl ((M1.nxt ^ n) y) := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn =>
              rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', Equiv.Perm.mul_apply]
              have hne : (M1.nxt ^ n) y ≠ M1.nxt⁻¹ d1 := fun heq => hy_not (by
                have h1 : M1.nxt.SameCycle d1 (M1.nxt⁻¹ d1) := ⟨-1, by simp⟩
                have h2 : M1.nxt.SameCycle y ((M1.nxt ^ n) y) := ⟨n, by simp⟩
                exact h1.trans (heq ▸ h2.symm))
              change (Equiv.sumCongr M1.nxt M2.nxt)
                (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inl _)) = _
              rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hne) (by simp)]; rfl
          rcases (sameCycle_iff_exists_nat M1.nxt).mp hf0_sc with ⟨n, hn⟩
          have hsc' : (wedgeSum M1 d1 M2 d2).nxt.SameCycle (Sum.inl y) (Sum.inl f0) :=
            (sameCycle_iff_exists_nat _).mpr ⟨n, by rw [hpow n, hn]⟩
          have hnf0 : ¬ (wedgeSum M1 d1 M2 d2).nxt.SameCycle (Sum.inl d1) (Sum.inl f0) :=
            fun h => hx (h.trans hsc'.symm)
          rcases hf' (Sum.inl f0) hnf0 with
            ⟨f0', hf0'_eq, _, hwf0, hcf0⟩ | ⟨_, hf0'_eq, _⟩
          · have : f0' = f0 := Sum.inl.inj hf0'_eq.symm; subst f0'
            exact ⟨Sum.inl f0, hsc', by rwa [hwf0], by rwa [hcf0]⟩
          · exact (Sum.inl_ne_inr hf0'_eq).elim
        · rcases hf2 y hy_not with ⟨f0, hf0_sc, hf0_rel, hf0_len⟩
          have hpow : ∀ n : ℕ, ((wedgeSum M1 d1 M2 d2).nxt ^ n) (Sum.inr y) = Sum.inr ((M2.nxt ^ n) y) := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn =>
              rw [pow_succ', Equiv.Perm.mul_apply, ihn, pow_succ', Equiv.Perm.mul_apply]
              have hne : (M2.nxt ^ n) y ≠ M2.nxt⁻¹ d2 := fun heq => hy_not (by
                have h1 : M2.nxt.SameCycle d2 (M2.nxt⁻¹ d2) := ⟨-1, by simp⟩
                have h2 : M2.nxt.SameCycle y ((M2.nxt ^ n) y) := ⟨n, by simp⟩
                exact h1.trans (heq ▸ h2.symm))
              change (Equiv.sumCongr M1.nxt M2.nxt)
                (Equiv.swap (Sum.inl (M1.nxt⁻¹ d1)) (Sum.inr (M2.nxt⁻¹ d2)) (Sum.inr _)) = _
              rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hne)]; rfl
          rcases (sameCycle_iff_exists_nat M2.nxt).mp hf0_sc with ⟨n, hn⟩
          have hsc' : (wedgeSum M1 d1 M2 d2).nxt.SameCycle (Sum.inr y) (Sum.inr f0) :=
            (sameCycle_iff_exists_nat _).mpr ⟨n, by rw [hpow n, hn]⟩
          have hnf0 : ¬ (wedgeSum M1 d1 M2 d2).nxt.SameCycle (Sum.inl d1) (Sum.inr f0) :=
            fun h => hx (h.trans hsc'.symm)
          rcases hf' (Sum.inr f0) hnf0 with
            ⟨_, hf0'_eq, _⟩ | ⟨f0', hf0'_eq, _, hwf0, hcf0⟩
          · exact (Sum.inr_ne_inl hf0'_eq).elim
          · have : f0' = f0 := Sum.inr.inj hf0'_eq.symm; subst f0'
            exact ⟨Sum.inr f0, hsc', by rwa [hwf0], by rwa [hcf0]⟩

/-! ## Section 4: Boundary Zip-Folding, Component Splitting, Induction, and Main Theorem -/

/-- Restrict a combinatorial map `M` to an invariant subset `Q : M.D → Prop` closed under `inv` and `nxt`. -/
noncomputable abbrev subMap (M : CombMap X) (Q : M.D → Prop) [DecidablePred Q]
    (hQ_inv : ∀ x, Q (M.inv x) ↔ Q x) (hQ_nxt : ∀ x, Q (M.nxt x) ↔ Q x) : CombMap X where
  D := {x : M.D // Q x}
  inv := M.inv.subtypePerm hQ_inv
  inv_inv := by ext x; exact M.inv_apply_inv x.1
  inv_ne := fun x h => M.inv_ne x.1 (congrArg Subtype.val h)
  nxt := M.nxt.subtypePerm hQ_nxt
  lbl := fun x => M.lbl x.1
  lbl_inv := fun x => M.lbl_inv x.1

lemma subMap_vn (M : CombMap X) (Q : M.D → Prop) [DecidablePred Q]
    (hQ_inv : ∀ x, Q (M.inv x) ↔ Q x) (hQ_nxt : ∀ x, Q (M.nxt x) ↔ Q x) :
    (M.subMap Q hQ_inv hQ_nxt).vn = M.vn.subtypePerm (fun x => (hQ_nxt (M.inv x)).trans (hQ_inv x)) := by
  ext x; rfl

lemma subMap_cycleList (M : CombMap X) (Q : M.D → Prop) [DecidablePred Q]
    (hQ_inv : ∀ x, Q (M.inv x) ↔ Q x) (hQ_nxt : ∀ x, Q (M.nxt x) ↔ Q x)
    (x : {x : M.D // Q x}) :
    (cycleList (M.subMap Q hQ_inv hQ_nxt).nxt x).map Subtype.val = cycleList M.nxt x.1 := by
  have hQ_pow : ∀ (n : ℕ) (z : M.D), Q z → Q ((M.nxt ^ n) z) := by
    intro n
    induction n with
    | zero => intro z hz; exact hz
    | succ n ih => intro z hz; rw [pow_succ', Equiv.Perm.mul_apply]; exact (hQ_nxt _).mpr (ih z hz)
  have hQ_cyc : ∀ z ∈ cycleList M.nxt x.1, Q z := by
    intro z hz
    rcases (sameCycle_iff_exists_nat M.nxt).mp ((mem_cycleList_iff M.nxt x.1 z).mp hz) with ⟨n, rfl⟩
    exact hQ_pow n x.1 x.2
  let K : List {x : M.D // Q x} := (cycleList M.nxt x.1).attach.map (fun z => ⟨z.1, hQ_cyc z.1 z.2⟩)
  have hK_map : K.map Subtype.val = cycleList M.nxt x.1 := map_val_attach_subtype _ hQ_cyc
  have hK_len : K.length = (cycleList M.nxt x.1).length := by
    have := congrArg List.length hK_map; simpa [List.length_map] using this
  have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M.nxt x.1 (by rw [← hK_map, h]; rfl)
  have hK_get : ∀ i (hi : i < K.length), (K[i]'hi).1 = (cycleList M.nxt x.1)[i]'(by omega) := by
    intro i hi
    have h1 := List.getElem_map (f := Subtype.val) (l := K) (i := i) (h := by simpa using hi)
    rw [← h1]; simp only [hK_map]
  have hK_head : K.head hK_ne = x := by
    apply Subtype.ext; rw [List.head_eq_getElem, hK_get 0 (List.length_pos_of_ne_nil hK_ne)]; simp [cycleList]
  have hK_nodup : K.Nodup := List.Nodup.of_map Subtype.val (by rw [hK_map]; exact cycleList_nodup M.nxt x.1)
  have hK_step : ∀ i (hi : i + 1 < K.length),
      (M.subMap Q hQ_inv hQ_nxt).nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
    intro i hi
    apply Subtype.ext
    change M.nxt (K[i]'(Nat.lt_of_succ_lt hi)).1 = (K[i + 1]'hi).1
    rw [hK_get i, hK_get (i + 1)]
    exact cycleList_succ_getElem M.nxt x.1 i (by omega)
  have hK_last : (M.subMap Q hQ_inv hQ_nxt).nxt (K.getLast hK_ne) = x := by
    apply Subtype.ext
    change M.nxt (K.getLast hK_ne).1 = x.1
    rw [List.getLast_eq_getElem, hK_get]
    have hlast_M := cycleList_last_apply M.nxt x.1
    rw [List.getLast_eq_getElem] at hlast_M
    have hpos : 0 < (cycleList M.nxt x.1).length := by rw [cycleList_length]; exact orbit_card_pos M.nxt x.1
    have hgetL : (cycleList M.nxt x.1)[K.length - 1]'(by omega) =
        (cycleList M.nxt x.1)[(cycleList M.nxt x.1).length - 1]'(by omega) := by congr 1; omega
    rw [hgetL, hlast_M]
  rw [cycleList_eq_of_spec (M.subMap Q hQ_inv hQ_nxt).nxt x K hK_ne hK_head hK_nodup hK_step hK_last]
  exact hK_map

/-- Zip-folding two consecutive non-inverse boundary darts `d1, d2 = M.nxt d1` with opposite labels. -/
noncomputable abbrev zipFold (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1)
    (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2)) : CombMap X :=
  let d2 := M.nxt d1
  let P : M.D → Prop := fun x => x ≠ d1 ∧ x ≠ d2
  let q1 := spliceOut M.nxt d1
  let q2 := spliceOut q1 d2
  let s := Equiv.swap d1 (M.inv d2)
  let inv_ext : Equiv.Perm M.D := s * M.inv * s
  have hinvd1_ne_d2 : M.inv d1 ≠ d2 := hd2_ne_inv.symm
  have hinvd2_ne_d1 : M.inv d2 ≠ d1 := fun h => hd2_ne_inv (by
    have := congrArg M.inv h; simpa [M.inv_apply_inv] using this)
  have hinvd1_ne_invd2 : M.inv d1 ≠ M.inv d2 := fun h => hd2_ne1 (M.inv.injective h).symm
  have hq2_d1 : q2 d1 = d1 := by
    have hq1_d1 : q1 d1 = d1 := spliceOut_self M.nxt d1
    have hne1 : d1 ≠ d2 := hd2_ne1.symm
    have hne2 : d1 ≠ q1⁻¹ d2 := fun h => hne1 (by
      have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1_d1] at this; exact this)
    rw [spliceOut_other q1 d2 d1 hne1 hne2, hq1_d1]
  have hq2_d2 : q2 d2 = d2 := spliceOut_self q1 d2
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hq2_d1), fun h => h2 (h ▸ hq2_d2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (q2.injective (h.trans hq2_d1.symm)),
        fun h => h2 (q2.injective (h.trans hq2_d2.symm))⟩
  have hinv_ext_d1 : inv_ext d1 = d2 := by
    change s (M.inv (s d1)) = d2
    rw [show s d1 = M.inv d2 from Equiv.swap_apply_left _ _, M.inv_apply_inv]
    exact Equiv.swap_apply_of_ne_of_ne hd2_ne1 (M.inv_ne d2).symm
  have hinv_ext_d2 : inv_ext d2 = d1 := by
    change s (M.inv (s d2)) = d1
    rw [show s d2 = d2 from Equiv.swap_apply_of_ne_of_ne hd2_ne1 (M.inv_ne d2).symm]
    exact Equiv.swap_apply_right _ _
  have hinv_ext_inv : inv_ext * inv_ext = 1 := by
    dsimp only [inv_ext]
    calc (s * M.inv * s) * (s * M.inv * s)
        = s * M.inv * (s * s) * M.inv * s := by group
      _ = s * (M.inv * M.inv) * s := by simp [s, mul_assoc]
      _ = 1 := by rw [M.inv_inv, mul_one]; simp [s]
  have hinv_ext_apply : ∀ x, inv_ext (inv_ext x) = x := fun x => by
    have := congrArg (fun f : Equiv.Perm M.D => f x) hinv_ext_inv; simpa using this
  have hP_inv : ∀ x, P (inv_ext x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (h ▸ hinv_ext_d1), fun h => h1 (h ▸ hinv_ext_d2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (inv_ext.injective (h.trans hinv_ext_d2.symm)),
        fun h => h1 (inv_ext.injective (h.trans hinv_ext_d1.symm))⟩
  { D := {x : M.D // P x}
    inv := inv_ext.subtypePerm hP_inv
    inv_inv := by ext x; exact hinv_ext_apply x.1
    inv_ne := by
      rintro ⟨x, hx1, hx2⟩ h
      have hx_eq : inv_ext x = x := congrArg Subtype.val h
      by_cases h1 : x = M.inv d1
      · subst h1
        have heq : inv_ext (M.inv d1) = M.inv d2 := by
          change s (M.inv (s (M.inv d1))) = M.inv d2
          rw [show s (M.inv d1) = M.inv d1 from Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2,
              M.inv_apply_inv, Equiv.swap_apply_left]
        exact hinvd1_ne_invd2 (hx_eq.symm.trans heq)
      · by_cases h2 : x = M.inv d2
        · subst h2
          have heq : inv_ext (M.inv d2) = M.inv d1 := by
            change s (M.inv (s (M.inv d2))) = M.inv d1
            rw [show s (M.inv d2) = d1 from Equiv.swap_apply_right _ _]
            exact Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2
          exact hinvd1_ne_invd2.symm (hx_eq.symm.trans heq)
        · have heq : inv_ext x = M.inv x := by
            change s (M.inv (s x)) = M.inv x
            rw [show s x = x from Equiv.swap_apply_of_ne_of_ne hx1 h2]
            exact Equiv.swap_apply_of_ne_of_ne (fun hm => h1 (by rw [← hm, M.inv_apply_inv]))
              (fun hm => hx2 (M.inv.injective hm))
          exact M.inv_ne x (heq.symm.trans hx_eq)
    nxt := q2.subtypePerm hP_q2
    lbl := fun x => M.lbl x.1
    lbl_inv := by
      rintro ⟨x, hx1, hx2⟩
      change M.lbl (inv_ext x) = ((M.lbl x).1, !(M.lbl x).2)
      by_cases h1 : x = M.inv d1
      · subst h1
        have heq : inv_ext (M.inv d1) = M.inv d2 := by
          change s (M.inv (s (M.inv d1))) = M.inv d2
          rw [show s (M.inv d1) = M.inv d1 from Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2,
              M.inv_apply_inv, Equiv.swap_apply_left]
        rw [heq, M.lbl_inv d2, M.lbl_inv d1, hlbl]
      · by_cases h2 : x = M.inv d2
        · subst h2
          have heq : inv_ext (M.inv d2) = M.inv d1 := by
            change s (M.inv (s (M.inv d2))) = M.inv d1
            rw [show s (M.inv d2) = d1 from Equiv.swap_apply_right _ _]
            exact Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2
          rw [heq, M.lbl_inv d1, M.lbl_inv d2, hlbl]
          simp
        · have heq : inv_ext x = M.inv x := by
            change s (M.inv (s x)) = M.inv x
            rw [show s x = x from Equiv.swap_apply_of_ne_of_ne hx1 h2]
            exact Equiv.swap_apply_of_ne_of_ne (fun hm => h1 (by rw [← hm, M.inv_apply_inv]))
              (fun hm => hx2 (M.inv.injective hm))
          rw [heq]; exact M.lbl_inv x }

lemma zipFold_inv_eq (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2))
    (x : (M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).D) :
    ((M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).inv x).1 =
      if x.1 = M.inv d1 then M.inv (M.nxt d1)
      else if x.1 = M.inv (M.nxt d1) then M.inv d1
      else M.inv x.1 := by
  let d2 := M.nxt d1
  let s := Equiv.swap d1 (M.inv d2)
  have hinvd1_ne_invd2 : M.inv d1 ≠ M.inv d2 := fun h => hd2_ne1 (M.inv.injective h).symm
  change s (M.inv (s x.1)) = _
  split_ifs with h1 h2
  · rw [h1, show s (M.inv d1) = M.inv d1 from Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2,
        M.inv_apply_inv, Equiv.swap_apply_left]
  · rw [h2, show s (M.inv d2) = d1 from Equiv.swap_apply_right _ _]
    exact Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1) hinvd1_ne_invd2
  · rw [show s x.1 = x.1 from Equiv.swap_apply_of_ne_of_ne x.2.1 h2]
    exact Equiv.swap_apply_of_ne_of_ne (fun hm => h1 (by have := congrArg M.inv hm; simpa [M.inv_apply_inv] using this))
      (fun hm => x.2.2 (M.inv.injective hm))

lemma zipFold_nxt_eq (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2))
    (x : (M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).D) :
    ((M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).nxt x).1 =
      if M.nxt x.1 = d1 then M.nxt (M.nxt d1) else M.nxt x.1 := by
  let d2 := M.nxt d1
  let q1 := spliceOut M.nxt d1
  let q2 := spliceOut q1 d2
  change q2 x.1 = _
  have hne_d2 : M.nxt x.1 ≠ d2 := fun h => x.2.1 (M.nxt.injective h)
  split_ifs with h
  · have hx_eq : x.1 = M.nxt⁻¹ d1 := by apply M.nxt.injective; rw [perm_apply_inv]; exact h
    have hq1x : q1 x.1 = d2 := by rw [hx_eq, spliceOut_pred]
    have hx_q1 : x.1 = q1⁻¹ d2 := by apply q1.injective; rw [perm_apply_inv, hq1x]
    rw [show q2 x.1 = q1 d2 by rw [hx_q1, spliceOut_pred]]
    have hne_p : d2 ≠ M.nxt⁻¹ d1 := fun h' => hlong (by
      have := congrArg (⇑M.nxt) h'; rw [perm_apply_inv] at this; exact this)
    exact spliceOut_other M.nxt d1 d2 hd2_ne1 hne_p
  · have hx_ne : x.1 ≠ M.nxt⁻¹ d1 := fun h' => h (by
      have := congrArg (⇑M.nxt) h'; rw [perm_apply_inv] at this; exact this)
    have hq1x : q1 x.1 = M.nxt x.1 := spliceOut_other M.nxt d1 x.1 x.2.1 hx_ne
    have hx_ne2 : x.1 ≠ q1⁻¹ d2 := fun h' => hne_d2 (by
      have := congrArg (⇑q1) h'; rw [perm_apply_inv, hq1x] at this; exact this)
    rw [spliceOut_other q1 d2 x.1 x.2.2 hx_ne2, hq1x]

lemma zipFold_cardD (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2)) :
    (M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).cardD + 2 = M.cardD := by
  change Fintype.card {x : M.D // x ≠ d1 ∧ x ≠ M.nxt d1} + 2 = Fintype.card M.D
  have hsplit := Fintype.card_subtype_compl (fun x : M.D => x ≠ d1 ∧ x ≠ M.nxt d1)
  have hpair : Fintype.card {x : M.D // ¬ (x ≠ d1 ∧ x ≠ M.nxt d1)} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ (x ≠ d1 ∧ x ≠ M.nxt d1))) = {d1, M.nxt d1} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair hd2_ne1.symm]
  omega

lemma zipFold_F (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2)) :
    (M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).F = M.F := by
  let d2 := M.nxt d1
  let P : M.D → Prop := fun x => x ≠ d1 ∧ x ≠ d2
  let q1 := spliceOut M.nxt d1
  let q2 := spliceOut q1 d2
  have hq1_cnt : numCycles q1 = M.F + 1 := numCycles_spliceOut M.nxt hd2_ne1
  have hq1_d2 : q1 d2 ≠ d2 := by
    have hne : d2 ≠ M.nxt⁻¹ d1 := fun h => hlong (by
      have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this)
    rw [spliceOut_other M.nxt d1 d2 hd2_ne1 hne]
    intro h; exact hd2_ne1 (M.nxt.injective h)
  have hq2_cnt : numCycles q2 = numCycles q1 + 1 := numCycles_spliceOut q1 hq1_d2
  have hq2_d1 : q2 d1 = d1 := by
    have hq1_d1 : q1 d1 = d1 := spliceOut_self M.nxt d1
    have hne2 : d1 ≠ q1⁻¹ d2 := fun h => hd2_ne1.symm (by
      have := congrArg (⇑q1) h; rw [perm_apply_inv, hq1_d1] at this; exact this)
    rw [spliceOut_other q1 d2 d1 hd2_ne1.symm hne2, hq1_d1]
  have hq2_d2 : q2 d2 = d2 := spliceOut_self q1 d2
  have hP_q2 : ∀ x, P (q2 x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hq2_d1), fun h => h2 (h ▸ hq2_d2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (q2.injective (h.trans hq2_d1.symm)),
        fun h => h2 (q2.injective (h.trans hq2_d2.symm))⟩
  have hfix : ∀ x, ¬ P x → q2 x = x := by
    intro x hx; simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl; exact hq2_d1; exact hq2_d2
  have hsplit := numCycles_of_fixes_compl q2 P hP_q2 hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d1, d2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair hd2_ne1.symm]
  have hF' : (M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl).F = numCycles (q2.subtypePerm hP_q2) := rfl
  omega

/-- Exact 3-swap vertex-permutation formula for `zipFold`, yielding `V' = V - 1` or `V' = V + 1`! -/
lemma zipFold_V (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2)) :
    let M' := M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl
    let d2 := M.nxt d1
    let a := M.nxt⁻¹ d1
    have haP : a ≠ d1 ∧ a ≠ d2 :=
      ⟨fun h => hd2_ne1 (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm),
       fun h => hlong (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm)⟩
    have hid2P : M.inv d2 ≠ d1 ∧ M.inv d2 ≠ d2 :=
      ⟨fun h => hd2_ne_inv (by have := congrArg M.inv h; simpa [M.inv_apply_inv] using this), M.inv_ne d2⟩
    (M'.V + 1 = M.V ∨ M'.V = M.V + 1) ∧
    (a ≠ M.inv d1 → a ≠ M.inv d2 →
      ¬ M'.vn.SameCycle (M'.inv ⟨a, haP⟩) ⟨M.inv d2, hid2P⟩ →
      M'.V = M.V + 1) := by
  intro M' d2 a haP hid2P
  let P : M.D → Prop := fun x => x ≠ d1 ∧ x ≠ d2
  let t1 : Equiv.Perm M.D := Equiv.swap (M.inv d1) d2
  let vn1 : Equiv.Perm M.D := M.vn * t1
  let p : M.D := t1 (M.inv a)
  let vn_ext : Equiv.Perm M.D :=
    if p = d1 then vn1 else vn1 * Equiv.swap p d1 * Equiv.swap p (M.inv d2)
  have hinvd1_ne_d2 : M.inv d1 ≠ d2 := hd2_ne_inv.symm
  have hinvd2_ne_d1 : M.inv d2 ≠ d1 := fun h => hd2_ne_inv (by
    have := congrArg M.inv h; simpa [M.inv_apply_inv] using this)
  have hinvd1_ne_invd2 : M.inv d1 ≠ M.inv d2 := fun h => hd2_ne1 (M.inv.injective h).symm
  have hvn_id1 : M.vn (M.inv d1) = d2 := by
    change M.nxt (M.inv (M.inv d1)) = d2; rw [M.inv_apply_inv]
  have hvn_ia : M.vn (M.inv a) = d1 := by
    change M.nxt (M.inv (M.inv a)) = d1; rw [M.inv_apply_inv, perm_apply_inv]
  have hvn1_d2 : vn1 d2 = d2 := by
    change M.vn (t1 d2) = d2; rw [Equiv.swap_apply_right, hvn_id1]
  have hvn1_p : vn1 p = d1 := by
    change M.vn (t1 (t1 (M.inv a))) = d1; simp [t1, hvn_ia]
  have hp_ne_d2 : p ≠ d2 := by
    intro h
    have := congrArg (⇑vn1) h; rw [hvn1_p, hvn1_d2] at this; exact hd2_ne1 this.symm
  have hp_ne_invd2 : p ≠ M.inv d2 := by
    intro h
    have h1 : t1 (M.inv d2) = M.inv d2 :=
      Equiv.swap_apply_of_ne_of_ne hinvd1_ne_invd2.symm (M.inv_ne d2)
    have hia : M.inv a = M.inv d2 := by
      apply t1.injective; rw [h1]; exact h
    exact haP.2 (M.inv.injective hia)
  have hvn1_cnt : numCycles vn1 = M.V + 1 :=
    numCycles_mul_swap_of_sameCycle M.vn hinvd1_ne_d2 ⟨1, by simpa using hvn_id1⟩
  -- Prove vn_ext agrees with M'.vn on D' and fixes d1, d2!
  have hvn_ext_fix : vn_ext d1 = d1 ∧ vn_ext d2 = d2 := by
    dsimp only [vn_ext]
    split_ifs with hp1
    · refine ⟨?_, hvn1_d2⟩
      rw [show vn1 d1 = vn1 p by rw [hp1], hvn1_p]
    · have h1 : (vn1 * Equiv.swap p d1 * Equiv.swap p (M.inv d2)) d1 = d1 := by
        change vn1 (Equiv.swap p d1 (Equiv.swap p (M.inv d2) d1)) = d1
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hp1) hinvd2_ne_d1.symm, Equiv.swap_apply_right, hvn1_p]
      have h2 : (vn1 * Equiv.swap p d1 * Equiv.swap p (M.inv d2)) d2 = d2 := by
        change vn1 (Equiv.swap p d1 (Equiv.swap p (M.inv d2) d2)) = d2
        rw [Equiv.swap_apply_of_ne_of_ne hp_ne_d2.symm (M.inv_ne d2).symm,
            Equiv.swap_apply_of_ne_of_ne hp_ne_d2.symm hd2_ne1, hvn1_d2]
      exact ⟨h1, h2⟩
  have hvn_ext_agree : ∀ x : M'.D, vn_ext x.1 = (M'.vn x).1 := by
    intro ⟨x, hx1, hx2⟩
    have hM'vn : (M'.vn ⟨x, hx1, hx2⟩).1 =
        if M.nxt ((M'.inv ⟨x, hx1, hx2⟩).1) = d1 then M.nxt d2 else M.nxt ((M'.inv ⟨x, hx1, hx2⟩).1) :=
      M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl (M'.inv ⟨x, hx1, hx2⟩)
    have hM'inv : (M'.inv ⟨x, hx1, hx2⟩).1 =
        if x = M.inv d1 then M.inv d2 else if x = M.inv d2 then M.inv d1 else M.inv x :=
      M.zipFold_inv_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl ⟨x, hx1, hx2⟩
    rw [hM'vn, hM'inv]
    dsimp only [vn_ext]
    by_cases hp1 : p = d1
    · -- p = d1 means t1 (M.inv a) = d1; since d1 ∉ {M.inv d1, d2}, M.inv a = d1, i.e., a = M.inv d1!
      have ha_eq : a = M.inv d1 := by
        have h1 : t1 d1 = d1 := Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1).symm hd2_ne1.symm
        have hia : M.inv a = d1 := t1.injective (hp1.trans h1.symm)
        rw [← hia, M.inv_apply_inv]
      rw [if_pos hp1]
      by_cases hx_id1 : x = M.inv d1
      · subst hx_id1
        rw [if_pos rfl]
        have hne_d1 : M.nxt (M.inv d2) ≠ d1 := by
          intro h; have : M.inv d2 = a := M.nxt.injective (h.trans (perm_apply_inv M.nxt d1).symm)
          exact hinvd1_ne_invd2 (ha_eq.symm.trans this.symm)
        rw [if_neg hne_d1]
        change M.vn (t1 (M.inv d1)) = M.nxt (M.inv d2)
        rw [Equiv.swap_apply_left]; rfl
      · rw [if_neg hx_id1]
        by_cases hx_id2 : x = M.inv d2
        · subst hx_id2
          rw [if_pos rfl]
          have h_d1 : M.nxt (M.inv d1) = d1 := by rw [← ha_eq, perm_apply_inv]
          rw [if_pos h_d1]
          change M.vn (t1 (M.inv d2)) = M.nxt d2
          rw [Equiv.swap_apply_of_ne_of_ne hinvd1_ne_invd2.symm (M.inv_ne d2)]
          change M.nxt (M.inv (M.inv d2)) = M.nxt d2; rw [M.inv_apply_inv]
        · rw [if_neg hx_id2]
          have hne_d1 : M.nxt (M.inv x) ≠ d1 := by
            intro h; have : M.inv x = a := M.nxt.injective (h.trans (perm_apply_inv M.nxt d1).symm)
            rw [ha_eq] at this; exact hx1 (M.inv.injective this)
          rw [if_neg hne_d1]
          change M.vn (t1 x) = M.nxt (M.inv x)
          rw [Equiv.swap_apply_of_ne_of_ne hx_id1 hx2]; rfl
    · -- p ≠ d1, i.e., a ≠ M.inv d1!
      have ha_ne_id1 : a ≠ M.inv d1 := by
        intro h; apply hp1; dsimp only [p]; rw [h, M.inv_apply_inv]
        exact Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1).symm hd2_ne1.symm
      rw [if_neg hp1]
      change vn1 (Equiv.swap p d1 (Equiv.swap p (M.inv d2) x)) = _
      by_cases hx_id1 : x = M.inv d1
      · subst hx_id1
        rw [if_pos rfl]
        by_cases ha_id2 : a = M.inv d2
        · -- Then M.inv a = d2, so p = t1 d2 = M.inv d1!
          have hp_eq : p = M.inv d1 := by dsimp only [p]; rw [ha_id2, M.inv_apply_inv]; exact Equiv.swap_apply_right _ _
          have h_d1 : M.nxt (M.inv d2) = d1 := by rw [← ha_id2, perm_apply_inv]
          rw [if_pos h_d1, ← hp_eq, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hp_ne_invd2.symm hinvd2_ne_d1]
          change M.vn (t1 (M.inv d2)) = M.nxt d2
          rw [Equiv.swap_apply_of_ne_of_ne hinvd1_ne_invd2.symm (M.inv_ne d2)]
          change M.nxt (M.inv (M.inv d2)) = M.nxt d2; rw [M.inv_apply_inv]
        · have hp_eq : p = M.inv a := by
            dsimp only [p]
            exact Equiv.swap_apply_of_ne_of_ne (fun h => haP.1 (M.inv.injective h))
              (fun h => ha_id2 (by have := congrArg M.inv h; simpa [M.inv_apply_inv] using this))
          have hp_ne_id1 : M.inv d1 ≠ p := fun h => haP.1 (M.inv.injective (hp_eq ▸ h).symm)
          have hne_d1 : M.nxt (M.inv d2) ≠ d1 := fun h => ha_id2 (by
            apply M.nxt.injective; rw [perm_apply_inv]; exact h.symm)
          rw [if_neg hne_d1, Equiv.swap_apply_of_ne_of_ne hp_ne_id1 hinvd1_ne_invd2,
              Equiv.swap_apply_of_ne_of_ne hp_ne_id1 (M.inv_ne d1)]
          change M.vn (t1 (M.inv d1)) = M.nxt (M.inv d2)
          rw [Equiv.swap_apply_left]; rfl
      · rw [if_neg hx_id1]
        by_cases hx_id2 : x = M.inv d2
        · subst hx_id2
          rw [if_pos rfl]
          have hne_d1 : M.nxt (M.inv d1) ≠ d1 := fun h => ha_ne_id1 (by
            apply M.nxt.injective; rw [perm_apply_inv]; exact h.symm)
          rw [if_neg hne_d1, Equiv.swap_apply_right, Equiv.swap_apply_left]
          change M.vn (t1 d1) = M.nxt (M.inv d1)
          rw [Equiv.swap_apply_of_ne_of_ne (M.inv_ne d1).symm hd2_ne1.symm]; rfl
        · rw [if_neg hx_id2]
          by_cases hx_ia : x = M.inv a
          · subst hx_ia
            have h_d1 : M.nxt (M.inv (M.inv a)) = d1 := by rw [M.inv_apply_inv, perm_apply_inv]
            rw [if_pos h_d1]
            have hp_eq : p = M.inv a := by
              dsimp only [p]; exact Equiv.swap_apply_of_ne_of_ne hx_id1 hx2
            rw [← hp_eq, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hp_ne_invd2.symm hinvd2_ne_d1]
            change M.vn (t1 (M.inv d2)) = M.nxt d2
            rw [Equiv.swap_apply_of_ne_of_ne hinvd1_ne_invd2.symm (M.inv_ne d2)]
            change M.nxt (M.inv (M.inv d2)) = M.nxt d2; rw [M.inv_apply_inv]
          · have hne_d1 : M.nxt (M.inv x) ≠ d1 := fun h => hx_ia (by
              have : M.inv x = a := M.nxt.injective (h.trans (perm_apply_inv M.nxt d1).symm)
              rw [← this, M.inv_apply_inv])
            have hx_ne_p : x ≠ p := by
              intro h
              by_cases ha_id2 : a = M.inv d2
              · have hp_eq : p = M.inv d1 := by
                  dsimp only [p]; rw [ha_id2, M.inv_apply_inv]; exact Equiv.swap_apply_right _ _
                exact hx_id1 (h.trans hp_eq)
              · have hp_eq : p = M.inv a := by
                  dsimp only [p]
                  exact Equiv.swap_apply_of_ne_of_ne (fun h' => haP.1 (M.inv.injective h'))
                    (fun h' => ha_id2 (by have := congrArg M.inv h'; simpa [M.inv_apply_inv] using this))
                exact hx_ia (h.trans hp_eq)
            rw [if_neg hne_d1, Equiv.swap_apply_of_ne_of_ne hx_ne_p hx_id2,
                Equiv.swap_apply_of_ne_of_ne hx_ne_p hx1]
            change M.vn (t1 x) = M.nxt (M.inv x)
            rw [Equiv.swap_apply_of_ne_of_ne hx_id1 hx2]; rfl
  have hP_vn_ext : ∀ x, P (vn_ext x) ↔ P x := by
    intro x; simp only [P]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (h ▸ hvn_ext_fix.1), fun h => h2 (h ▸ hvn_ext_fix.2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (vn_ext.injective (h.trans hvn_ext_fix.1.symm)),
        fun h => h2 (vn_ext.injective (h.trans hvn_ext_fix.2.symm))⟩
  have hfix : ∀ x, ¬ P x → vn_ext x = x := by
    intro x hx; simp only [P, not_and_or, not_not] at hx
    rcases hx with rfl | rfl; exact hvn_ext_fix.1; exact hvn_ext_fix.2
  have hperm_eq : vn_ext.subtypePerm hP_vn_ext = M'.vn := by ext x; exact hvn_ext_agree x
  have hsplit := numCycles_of_fixes_compl vn_ext P hP_vn_ext hfix
  have hpair : Fintype.card {x : M.D // ¬ P x} = 2 := by
    have hset : (Finset.univ.filter (fun x : M.D => ¬ P x)) = {d1, d2} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, P]; tauto
    rw [Fintype.card_subtype, hset, Finset.card_pair hd2_ne1.symm]
  have hV'_eq : M'.V + 2 = numCycles vn_ext := by
    unfold V; rw [← hperm_eq]; omega
  constructor
  · by_cases hp1 : p = d1
    · left
      have h1 : vn_ext = vn1 := if_pos hp1
      rw [h1, hvn1_cnt] at hV'_eq; omega
    · have hvn2_cnt : numCycles (vn1 * Equiv.swap p d1) = M.V + 2 := by
        have := numCycles_mul_swap_of_sameCycle vn1 hp1 ⟨1, by simpa using hvn1_p⟩
        omega
      have h1 : vn_ext = (vn1 * Equiv.swap p d1) * Equiv.swap p (M.inv d2) := if_neg hp1
      rw [h1] at hV'_eq
      rcases numCycles_mul_swap (vn1 * Equiv.swap p d1) hp_ne_invd2 with hinc | hdec
      · right; omega
      · left; omega
  · intro ha_ne_id1 ha_ne_id2 hnotsc
    have hp_eq : p = M.inv a := by
      dsimp only [p]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => haP.1 (M.inv.injective h))
        (fun h => ha_ne_id2 (by have := congrArg M.inv h; simpa [M.inv_apply_inv] using this))
    have hp1 : p ≠ d1 := by
      rw [hp_eq]; intro h; exact ha_ne_id1 (by rw [← h, M.inv_apply_inv])
    have hvn2_cnt : numCycles (vn1 * Equiv.swap p d1) = M.V + 2 := by
      have := numCycles_mul_swap_of_sameCycle vn1 hp1 ⟨1, by simpa using hvn1_p⟩
      omega
    have h1 : vn_ext = (vn1 * Equiv.swap p d1) * Equiv.swap p (M.inv d2) := if_neg hp1
    have h2 : vn1 * Equiv.swap p d1 = vn_ext * Equiv.swap p (M.inv d2) := by
      rw [h1, mul_assoc]; simp
    -- Show ¬ vn_ext.SameCycle p (M.inv d2) from hnotsc!
    have hinv_a_eq : (M'.inv ⟨a, haP⟩).1 = p := by
      rw [M.zipFold_inv_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_neg ha_ne_id1, if_neg ha_ne_id2, hp_eq]
    have hnotsc_ext : ¬ vn_ext.SameCycle p (M.inv d2) := by
      intro hsc
      apply hnotsc
      rcases (sameCycle_iff_exists_nat vn_ext).mp hsc with ⟨n, hn⟩
      refine (sameCycle_iff_exists_nat M'.vn).mpr ⟨n, ?_⟩
      apply Subtype.ext
      have hpow : ∀ k : ℕ, ((M'.vn ^ k) (M'.inv ⟨a, haP⟩)).1 = (vn_ext ^ k) p := by
        intro k; induction k with
        | zero => exact hinv_a_eq
        | succ k ihk =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← hvn_ext_agree, ihk]
      rw [hpow n, hn]
    have hmerge := numCycles_mul_swap_of_not_sameCycle vn_ext hnotsc_ext
    rw [← h2, hvn2_cnt] at hmerge
    omega

lemma reach_inv_iff (M : CombMap X) (x y : M.D) :
    M.Reach x (M.inv y) ↔ M.Reach x y :=
  ⟨fun h => h.trans (by
    have h1 : M.Reach (M.inv y) (M.inv (M.inv y)) := M.reach_step_inv (M.inv y)
    rwa [M.inv_apply_inv] at h1),
   fun h => h.trans (M.reach_step_inv y)⟩

lemma reach_nxt_iff (M : CombMap X) (x y : M.D) :
    M.Reach x (M.nxt y) ↔ M.Reach x y :=
  ⟨fun h => h.trans (M.reach_sameCycle_nxt ⟨-1, by simp⟩),
   fun h => h.trans (M.reach_step_nxt y)⟩

/-- Zip-folding a connected planar map yields either 1 connected planar map, or 2 connected planar
    components `M1` (containing `a`) and `M2` (containing `M.inv d1`)! -/
lemma zipFold_planar_dichotomy (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2))
    (hp : M.IsPlanar) :
    let M' := M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl
    let a := M.nxt⁻¹ d1
    have haP : a ≠ d1 ∧ a ≠ M.nxt d1 :=
      ⟨fun h => hd2_ne1 (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm),
       fun h => hlong (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm)⟩
    let CW : M'.D → Prop := fun x => M'.Reach ⟨a, haP⟩ x
    M'.IsPlanar ∨
    ((M'.subMap CW (M'.reach_inv_iff ⟨a, haP⟩) (M'.reach_nxt_iff ⟨a, haP⟩)).IsPlanar ∧
     (M'.subMap (fun x => ¬ CW x) (fun x => not_congr (M'.reach_inv_iff ⟨a, haP⟩ x))
       (fun x => not_congr (M'.reach_nxt_iff ⟨a, haP⟩ x))).IsPlanar ∧
     (M'.subMap CW (M'.reach_inv_iff ⟨a, haP⟩) (M'.reach_nxt_iff ⟨a, haP⟩)).F +
       (M'.subMap (fun x => ¬ CW x) (fun x => not_congr (M'.reach_inv_iff ⟨a, haP⟩ x))
         (fun x => not_congr (M'.reach_nxt_iff ⟨a, haP⟩ x))).F = M.F) := by
  intro M' a haP CW
  have hCW_inv : ∀ x, CW (M'.inv x) ↔ CW x := M'.reach_inv_iff ⟨a, haP⟩
  have hCW_nxt : ∀ x, CW (M'.nxt x) ↔ CW x := M'.reach_nxt_iff ⟨a, haP⟩
  let d2 := M.nxt d1
  let P : M.D → Prop := fun x => x ≠ d1 ∧ x ≠ d2
  have hid1P : P (M.inv d1) := ⟨M.inv_ne d1, hd2_ne_inv.symm⟩
  have hid2P : P (M.inv d2) := ⟨fun h => hd2_ne_inv (by
    have := congrArg M.inv h; simpa [M.inv_apply_inv] using this), M.inv_ne d2⟩
  let Cinv : M'.D → Prop := fun x => M'.Reach ⟨M.inv d1, hid1P⟩ x
  have hCinv_inv : ∀ x, Cinv (M'.inv x) ↔ Cinv x := M'.reach_inv_iff ⟨M.inv d1, hid1P⟩
  have hCinv_nxt : ∀ x, Cinv (M'.nxt x) ↔ Cinv x := M'.reach_nxt_iff ⟨M.inv d1, hid1P⟩
  -- Key fact: EVERY x : M'.D lies in CW ∪ Cinv!
  have hcover : ∀ x : M'.D, CW x ∨ Cinv x := by
    let S : M.D → Prop := fun z => if hz : P z then CW ⟨z, hz⟩ ∨ Cinv ⟨z, hz⟩ else True
    have hS_ne : ∃ z, S z := ⟨a, by dsimp only [S]; rw [dif_pos haP]; exact Or.inl (M'.reach_refl _)⟩
    have hS_inv : ∀ z, S z → S (M.inv z) := by
      intro z hz
      by_cases hPz : P z
      · dsimp only [S] at hz; rw [dif_pos hPz] at hz
        by_cases hPiz : P (M.inv z)
        · dsimp only [S]; rw [dif_pos hPiz]
          by_cases h1 : z = M.inv d1
          · exfalso; exact hPiz.1 (by rw [h1, M.inv_apply_inv])
          · by_cases h2 : z = M.inv d2
            · exfalso; exact hPiz.2 (by rw [h2, M.inv_apply_inv])
            · have heq : M'.inv ⟨z, hPz⟩ = ⟨M.inv z, hPiz⟩ := by
                apply Subtype.ext
                rw [M.zipFold_inv_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_neg h1, if_neg h2]
              rw [← heq]
              rcases hz with h | h
              · exact Or.inl ((hCW_inv _).mpr h)
              · exact Or.inr ((hCinv_inv _).mpr h)
        · dsimp only [S]; rw [dif_neg hPiz]; trivial
      · dsimp only [S] at hz ⊢
        simp only [P, not_and_or, not_not] at hPz
        rcases hPz with rfl | rfl
        · rw [dif_pos hid1P]; exact Or.inr (M'.reach_refl _)
        · rw [dif_pos hid2P]; right
          have hstep : M'.inv ⟨M.inv d1, hid1P⟩ = ⟨M.inv d2, hid2P⟩ := by
            apply Subtype.ext
            rw [M.zipFold_inv_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_pos rfl]
          exact hstep ▸ M'.reach_step_inv ⟨M.inv d1, hid1P⟩
    have hS_nxt : ∀ z, S z → S (M.nxt z) := by
      intro z hz
      by_cases hPz : P z
      · dsimp only [S] at hz; rw [dif_pos hPz] at hz
        by_cases hPnz : P (M.nxt z)
        · dsimp only [S]; rw [dif_pos hPnz]
          have heq : M'.nxt ⟨z, hPz⟩ = ⟨M.nxt z, hPnz⟩ := by
            apply Subtype.ext
            rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_neg hPnz.1]
          rw [← heq]
          rcases hz with h | h
          · exact Or.inl ((hCW_nxt _).mpr h)
          · exact Or.inr ((hCinv_nxt _).mpr h)
        · dsimp only [S]; rw [dif_neg hPnz]; trivial
      · dsimp only [S] at hz ⊢
        simp only [P, not_and_or, not_not] at hPz
        rcases hPz with rfl | rfl
        · rw [dif_neg (by simp [P, d2])]; trivial
        · have hbP : P (M.nxt d2) := ⟨hlong, fun h => hd2_ne1 (M.nxt.injective h)⟩
          rw [dif_pos hbP]; left
          have hstep : M'.nxt ⟨a, haP⟩ = ⟨M.nxt d2, hbP⟩ := by
            apply Subtype.ext
            rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_pos (perm_apply_inv M.nxt d1)]
          exact hstep ▸ M'.reach_step_nxt ⟨a, haP⟩
    intro x
    have hall := ((connected_iff_closed M).mp hp.1).2 S hS_ne hS_inv hS_nxt x.1
    dsimp only [S] at hall; rw [dif_pos x.2] at hall; exact hall
  have hcard' : M'.cardD + 2 = M.cardD := M.zipFold_cardD d1 hd2_ne1 hd2_ne_inv hlong hlbl
  have hF' : M'.F = M.F := M.zipFold_F d1 hd2_ne1 hd2_ne_inv hlong hlbl
  have hV_both := M.zipFold_V d1 hd2_ne1 hd2_ne_inv hlong hlbl
  have hV_cases : M'.V + 1 = M.V ∨ M'.V = M.V + 1 := hV_both.1
  have hV_split : a ≠ M.inv d1 → a ≠ M.inv d2 →
      ¬ M'.vn.SameCycle (M'.inv ⟨a, haP⟩) ⟨M.inv d2, hid2P⟩ → M'.V = M.V + 1 := hV_both.2
  by_cases hsame : CW ⟨M.inv d1, hid1P⟩
  · -- Single connected component!
    left
    have hconn' : M'.Connected := by
      refine ⟨⟨⟨a, haP⟩⟩, fun x y => ?_⟩
      have hx : CW x := by
        rcases hcover x with h | h; exact h; exact hsame.trans h
      have hy : CW y := by
        rcases hcover y with h | h; exact h; exact hsame.trans h
      exact (M'.reach_symm hx).trans hy
    have he_le := euler_le M' hconn'
    have he := hp.2
    change M'.IsPlanar
    refine ⟨hconn', ?_⟩
    rcases hV_cases with hVdec | hVinc <;> omega
  · -- Two connected components M1 = subMap CW and M2 = subMap (¬ CW)!
    right
    let M1 := M'.subMap CW hCW_inv hCW_nxt
    let M2 := M'.subMap (fun x => ¬ CW x) (fun x => not_congr (hCW_inv x)) (fun x => not_congr (hCW_nxt x))
    -- Connectedness of M1:
    have hconn1 : M1.Connected := by
      refine ⟨⟨⟨⟨a, haP⟩, M'.reach_refl _⟩⟩, fun x y => ?_⟩
      have hreach : ∀ u v : M'.D, M'.Reach u v → ∀ (hu : CW u) (hv : CW v),
          M1.Reach ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v huv
        induction huv with
        | refl => intro hu hv; exact M1.reach_refl _
        | @tail b c hub hstep ih =>
          intro hu hc
          have hb : CW b := hu.trans hub
          refine (ih hu hb).trans ?_
          rcases hstep with rfl | rfl
          · exact Relation.ReflTransGen.single (Or.inl (Subtype.ext rfl))
          · exact Relation.ReflTransGen.single (Or.inr (Subtype.ext rfl))
      exact hreach x.1 y.1 ((M'.reach_symm x.2).trans y.2) x.2 y.2
    -- Connectedness of M2:
    have hnotCW_iff_Cinv : ∀ x : M'.D, ¬ CW x ↔ Cinv x := by
      intro x
      constructor
      · intro h; rcases hcover x with h1 | h2; exact (h h1).elim; exact h2
      · intro h hCW; exact hsame (hCW.trans (M'.reach_symm h))
    have hconn2 : M2.Connected := by
      refine ⟨⟨⟨⟨M.inv d1, hid1P⟩, hsame⟩⟩, fun x y => ?_⟩
      have hreach : ∀ u v : M'.D, M'.Reach u v → ∀ (hu : ¬ CW u) (hv : ¬ CW v),
          M2.Reach ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v huv
        induction huv with
        | refl => intro hu hv; exact M2.reach_refl _
        | @tail b c hub hstep ih =>
          intro hu hc
          have hb : ¬ CW b := fun h => hu (h.trans (M'.reach_symm hub))
          refine (ih hu hb).trans ?_
          rcases hstep with rfl | rfl
          · exact Relation.ReflTransGen.single (Or.inl (Subtype.ext rfl))
          · exact Relation.ReflTransGen.single (Or.inr (Subtype.ext rfl))
      have hx0_c : Cinv x.1 := (hnotCW_iff_Cinv x.1).mp x.2
      have hy_c : Cinv y.1 := (hnotCW_iff_Cinv y.1).mp y.2
      exact hreach x.1 y.1 ((M'.reach_symm hx0_c).trans hy_c) x.2 y.2
    -- Prove M'.V = M.V + 1 using hV_split!
    have hinvd1_ne_invd2 : M.inv d1 ≠ M.inv d2 := fun h => hd2_ne1 (M.inv.injective h).symm
    have ha_ne_id1 : a ≠ M.inv d1 := fun h => hsame (by
      have : (⟨a, haP⟩ : M'.D) = ⟨M.inv d1, hid1P⟩ := Subtype.ext h
      rw [← this]; exact M'.reach_refl _)
    have hid2_notCW : ¬ CW ⟨M.inv d2, hid2P⟩ := by
      intro h
      have hstep : M'.inv ⟨M.inv d2, hid2P⟩ = ⟨M.inv d1, hid1P⟩ := by
        apply Subtype.ext
        rw [M.zipFold_inv_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, if_neg hinvd1_ne_invd2.symm, if_pos rfl]
      exact hsame (hstep ▸ (hCW_inv _).mpr h)
    have ha_ne_id2 : a ≠ M.inv d2 := fun h => hid2_notCW (by
      have : (⟨a, haP⟩ : M'.D) = ⟨M.inv d2, hid2P⟩ := Subtype.ext h
      rw [← this]; exact M'.reach_refl _)
    have hnotsc : ¬ M'.vn.SameCycle (M'.inv ⟨a, haP⟩) ⟨M.inv d2, hid2P⟩ := by
      intro hsc
      apply hid2_notCW
      have h1 : CW (M'.inv ⟨a, haP⟩) := (hCW_inv _).mpr (M'.reach_refl _)
      have hCW_vn : ∀ u, CW u → CW (M'.vn u) := fun u hu => (hCW_nxt _).mpr ((hCW_inv _).mpr hu)
      rcases (sameCycle_iff_exists_nat M'.vn).mp hsc with ⟨n, hn⟩
      rw [← hn]
      clear hn hsc
      induction n with
      | zero => exact h1
      | succ n ihn => rw [pow_succ', Equiv.Perm.mul_apply]; exact hCW_vn _ ihn
    have hV_inc : M'.V = M.V + 1 := hV_split ha_ne_id1 ha_ne_id2 hnotsc
    -- Split cardD, F, V across M1 and M2!
    have hcard_split : M1.cardD + M2.cardD = M'.cardD := by
      have h1 := Fintype.card_subtype_compl CW
      have hle : Fintype.card {x : M'.D // CW x} ≤ Fintype.card M'.D := Fintype.card_subtype_le CW
      change Fintype.card {x : M'.D // CW x} + Fintype.card {x : M'.D // ¬ CW x} = Fintype.card M'.D
      omega
    have hF_split : M1.F + M2.F = M'.F := (numCycles_split M'.nxt CW hCW_nxt).symm
    have hV_split_sum : M1.V + M2.V = M'.V := by
      have hCW_vn : ∀ x, CW (M'.vn x) ↔ CW x := fun x => (hCW_nxt (M'.inv x)).trans (hCW_inv x)
      have h1 : M'.V = numCycles (M'.vn.subtypePerm hCW_vn) +
          numCycles (M'.vn.subtypePerm (p := fun x => ¬ CW x) (fun x => not_congr (hCW_vn x))) :=
        numCycles_split M'.vn CW hCW_vn
      have hV1 : M1.V = numCycles (M'.vn.subtypePerm hCW_vn) := by
        unfold V; rw [subMap_vn]
      have hV2 : M2.V = numCycles (M'.vn.subtypePerm (p := fun x => ¬ CW x) (fun x => not_congr (hCW_vn x))) := by
        unfold V; rw [subMap_vn]
      omega
    have he1 := euler_le M1 hconn1
    have he2 := euler_le M2 hconn2
    have he := hp.2
    change M1.IsPlanar ∧ M2.IsPlanar ∧ M1.F + M2.F = M.F
    exact ⟨⟨hconn1, by omega⟩, ⟨hconn2, by omega⟩, by omega⟩

/-- Deleting `[d1, d2]` from `cycleList M.nxt d0` via `zipFold` shrinks `W` by 2, preserves `wordOfCycle`,
    keeps all other `nxt`-cycles identical, and places `d0'` in the `a`-component `CW`! -/
lemma zipFold_cycleList_outer (M : CombMap X) (d1 : M.D)
    (hd2_ne1 : M.nxt d1 ≠ d1) (hd2_ne_inv : M.nxt d1 ≠ M.inv d1)
    (hlong : M.nxt (M.nxt d1) ≠ d1)
    (hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2))
    (d0 : M.D) (A B : List M.D)
    (hsplit : cycleList M.nxt d0 = A ++ [d1, M.nxt d1] ++ B) :
    let M' := M.zipFold d1 hd2_ne1 hd2_ne_inv hlong hlbl
    let a := M.nxt⁻¹ d1
    have haP : a ≠ d1 ∧ a ≠ M.nxt d1 :=
      ⟨fun h => hd2_ne1 (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm),
       fun h => hlong (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm)⟩
    ∃ (d0' : M'.D),
      M'.Reach ⟨a, haP⟩ d0' ∧
      (cycleList M'.nxt d0').map Subtype.val = A ++ B ∧
      M'.wordOfCycle d0' = M.wordOfCycle d0 ∧
      (∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
        (cycleList M'.nxt x).map Subtype.val = cycleList M.nxt x.1) := by
  intro M' a haP
  let d2 := M.nxt d1
  have hnodup := cycleList_nodup M.nxt d0
  rw [hsplit] at hnodup
  have hAB_ne : A ++ B ≠ [] := by
    intro h
    have hA : A = [] := (List.append_eq_nil_iff.mp h).1
    have hB : B = [] := (List.append_eq_nil_iff.mp h).2
    rw [hA, hB] at hsplit
    have hlast := cycleList_last_apply M.nxt d0
    have hd0 : d0 = d1 := by
      have h0 : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d0 := by
        simp [cycleList]
      have h0' : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d1 := by
        simp [hsplit]
      exact h0.symm.trans h0'
    have hlast' : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = d2 := by
      simp [hsplit, d2]
    rw [hlast', hd0] at hlast
    exact hlong hlast
  have hP_AB : ∀ z ∈ A ++ B, z ≠ d1 ∧ z ≠ d2 := by
    intro z hz
    have hnd_perm : (A ++ B ++ [d1, d2]).Nodup := by
      have hperm : (A ++ [d1, d2] ++ B).Perm (A ++ B ++ [d1, d2]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left A List.perm_append_comm
      exact hperm.nodup_iff.mp hnodup
    have hdisj := List.disjoint_of_nodup_append hnd_perm
    exact ⟨fun h => hdisj hz (by simp [h]), fun h => hdisj hz (by simp [h])⟩
  let L' : List M'.D := (A ++ B).attach.map (fun z => ⟨z.1, hP_AB z.1 z.2⟩)
  have hL'_map : L'.map Subtype.val = A ++ B := map_val_attach_subtype (A ++ B) hP_AB
  have hL'_len : L'.length = A.length + B.length := by
    have := congrArg List.length hL'_map
    simpa [List.length_map, List.length_append] using this
  have hL'_ne : L' ≠ [] := fun h => hAB_ne (by rw [← hL'_map, h]; rfl)
  let d0' : M'.D := L'.head hL'_ne
  have hL'_nodup : L'.Nodup := by
    have hAB_nodup : (A ++ B).Nodup := by
      have hperm : (A ++ [d1, d2] ++ B).Perm (A ++ B ++ [d1, d2]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left A List.perm_append_comm
      exact (List.nodup_append.mp (hperm.nodup_iff.mp hnodup)).1
    exact List.Nodup.of_map Subtype.val (by rwa [hL'_map])
  have hL'_get : ∀ i (hi : i < L'.length), (L'[i]'hi).1 = (A ++ B)[i]'(by rw [List.length_append, ← hL'_len]; exact hi) := by
    intro i hi
    have h1 := List.getElem_map (f := Subtype.val) (l := L') (i := i) (h := by simpa using hi)
    rw [← h1]; simp only [hL'_map]
  have hcl_len : (cycleList M.nxt d0).length = A.length + 2 + B.length := by
    rw [hsplit]; simp; omega
  have hcl_A : ∀ i (hi : i < A.length), (cycleList M.nxt d0)[i]'(by omega) = A[i]'hi := by
    intro i hi
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> first | rfl | omega
  have hcl_d1 : (cycleList M.nxt d0)[A.length]'(by omega) = d1 := by
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    simp
  have hcl_d2 : (cycleList M.nxt d0)[A.length + 1]'(by omega) = d2 := by
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    have h1 : A.length + 1 - A.length = 1 := by omega
    simp [h1, d2]
  have hcl_B : ∀ j (hj : j < B.length), (cycleList M.nxt d0)[A.length + 2 + j]'(by omega) = B[j]'hj := by
    intro j hj
    simp only [hsplit, List.getElem_append, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> try omega
    congr 1; omega
  have hstep : ∀ i (hi : i + 1 < L'.length), M'.nxt (L'[i]'(Nat.lt_of_succ_lt hi)) = L'[i + 1]'hi := by
    intro i hi
    apply Subtype.ext
    rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, hL'_get i, hL'_get (i + 1)]
    by_cases h1 : i + 1 < A.length
    · have hiA : i < A.length := by omega
      rw [List.getElem_append_left hiA, List.getElem_append_left h1, ← hcl_A i hiA, ← hcl_A (i + 1) h1]
      have hsucc := cycleList_succ_getElem M.nxt d0 i (by omega)
      have hne_d : M.nxt ((cycleList M.nxt d0)[i]'(by omega)) ≠ d1 := by
        rw [hsucc, hcl_A (i + 1) h1]
        exact (hP_AB _ (List.mem_append_left B (List.getElem_mem h1))).1
      rw [if_neg hne_d, hsucc]
    · by_cases h2 : i + 1 = A.length
      · have hiA : i < A.length := by omega
        have hBpos : 0 < B.length := by omega
        rw [List.getElem_append_left hiA, List.getElem_append_right (by omega)]
        have hsub0 : i + 1 - A.length = 0 := by omega
        rw [← hcl_A i hiA]
        have hsucc1 := cycleList_succ_getElem M.nxt d0 i (by omega)
        have hnx_d : M.nxt ((cycleList M.nxt d0)[i]'(by omega)) = d1 := by
          rw [hsucc1]; convert hcl_d1 using 2
        rw [if_pos hnx_d]
        have hsucc2 := cycleList_succ_getElem M.nxt d0 (A.length + 1) (by omega)
        change M.nxt d2 = _
        rw [← hcl_d2, hsucc2]
        have hB0 := hcl_B 0 hBpos
        simpa [hsub0] using hB0
      · have hAi : A.length ≤ i := by omega
        have hj1 : i - A.length < B.length := by omega
        have hj2 : i + 1 - A.length < B.length := by omega
        rw [List.getElem_append_right hAi, List.getElem_append_right (by omega)]
        rw [← hcl_B (i - A.length) hj1, ← hcl_B (i + 1 - A.length) hj2]
        have hsucc := cycleList_succ_getElem M.nxt d0 (i + 2) (by omega)
        have heq1 : (cycleList M.nxt d0)[A.length + 2 + (i - A.length)]'(by omega) =
            (cycleList M.nxt d0)[i + 2]'(by omega) := by congr 1; omega
        have heq2 : (cycleList M.nxt d0)[A.length + 2 + (i + 1 - A.length)]'(by omega) =
            (cycleList M.nxt d0)[i + 2 + 1]'(by omega) := by congr 1; omega
        have hne_d : M.nxt ((cycleList M.nxt d0)[A.length + 2 + (i - A.length)]'(by omega)) ≠ d1 := by
          rw [heq1, hsucc, ← heq2, hcl_B (i + 1 - A.length) hj2]
          exact (hP_AB _ (List.mem_append_right A (List.getElem_mem hj2))).1
        rw [if_neg hne_d, heq1, hsucc, heq2]
  have hlast : M'.nxt (L'.getLast hL'_ne) = d0' := by
    apply Subtype.ext
    rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, List.getLast_eq_getElem, hL'_get]
    have hhd : d0'.1 = (A ++ B)[0]'(List.length_pos_of_ne_nil hAB_ne) := by
      dsimp only [d0']; rw [List.head_eq_getElem, hL'_get]
    rw [hhd]
    have hlast_M := cycleList_last_apply M.nxt d0
    have hd0_M : (cycleList M.nxt d0)[0]'(by rw [cycleList_length]; exact orbit_card_pos M.nxt d0) = d0 := by
      simp [cycleList]
    by_cases hB : B = []
    · have hA_ne : A ≠ [] := by intro hA; exact hAB_ne (by simp [hA, hB])
      have hApos : 0 < A.length := List.length_pos_of_ne_nil hA_ne
      have hB0 : B.length = 0 := by simp [hB]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hApos]
      have hgetL : A[L'.length - 1]'(by omega) = (cycleList M.nxt d0)[A.length - 1]'(by omega) := by
        rw [hcl_A (A.length - 1) (by omega)]; congr 1; omega
      rw [hgetL]
      have hsucc := cycleList_succ_getElem M.nxt d0 (A.length - 1) (by omega)
      have hnx_d : M.nxt ((cycleList M.nxt d0)[A.length - 1]'(by omega)) = d1 := by
        rw [hsucc]; convert hcl_d1 using 2; omega
      rw [if_pos hnx_d]
      have hlast_eq : (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) = d2 := by
        simp [hsplit, hB, d2]
      rw [hlast_eq] at hlast_M
      rw [hlast_M, ← hd0_M, hcl_A 0 hApos]
    · have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
      rw [List.getElem_append_right (by omega)]
      have hgetL : B[L'.length - 1 - A.length]'(by omega) =
          (cycleList M.nxt d0).getLast (cycleList_ne_nil M.nxt d0) := by
        rw [List.getLast_eq_getElem]
        have h1 : B[L'.length - 1 - A.length]'(by omega) = B[B.length - 1]'(by omega) := by congr 1; omega
        rw [h1, ← hcl_B (B.length - 1) (by omega)]
        congr 1; omega
      rw [hgetL, hlast_M]
      by_cases hA : A = []
      · have hA0 : A.length = 0 := by simp [hA]
        have hd0_d : d0 = d1 := by rw [← hd0_M]; convert hcl_d1 using 2; omega
        rw [if_pos hd0_d]
        have hsucc := cycleList_succ_getElem M.nxt d0 (A.length + 1) (by omega)
        change M.nxt d2 = _
        rw [← hcl_d2, hsucc]
        have hB0 := hcl_B 0 hBpos
        rw [List.getElem_append_right (by omega)]
        simpa [hA0] using hB0
      · have hApos : 0 < A.length := List.length_pos_of_ne_nil hA
        rw [List.getElem_append_left hApos]
        have hd0_A : d0 = A[0]'hApos := by rw [← hd0_M, hcl_A 0 hApos]
        have hne_d : d0 ≠ d1 := by rw [hd0_A]; exact (hP_AB _ (List.mem_append_left B (List.getElem_mem hApos))).1
        rw [if_neg hne_d, hd0_A]
  have hcyc : cycleList M'.nxt d0' = L' :=
    cycleList_eq_of_spec M'.nxt d0' L' hL'_ne rfl hL'_nodup hstep hlast
  -- Show a ∈ A ++ B, hence ⟨a, haP⟩ ∈ L', hence M'.Reach ⟨a, haP⟩ d0'!
  have ha_in_AB : a ∈ A ++ B := by
    have ha_sc : M.nxt.SameCycle d0 a := by
      have hd1_in : M.nxt.SameCycle d0 d1 := (mem_cycleList_iff M.nxt d0 d1).mp (by rw [hsplit]; simp)
      exact hd1_in.trans ⟨-1, by simp [a]⟩
    have ha_mem : a ∈ A ++ [d1, d2] ++ B := hsplit ▸ (mem_cycleList_iff M.nxt d0 a).mpr ha_sc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha_mem ⊢
    rcases ha_mem with ((h | h | h) | h)
    · exact Or.inl h
    · exact (haP.1 h).elim
    · exact (haP.2 h).elim
    · exact Or.inr h
  have ha_reach : M'.Reach ⟨a, haP⟩ d0' := by
    have ha_L' : (⟨a, haP⟩ : M'.D) ∈ L' := by
      rw [← hL'_map, List.mem_map] at ha_in_AB
      rcases ha_in_AB with ⟨y, hy, hya⟩
      have hy_eq : y = ⟨a, haP⟩ := Subtype.ext hya
      exact hy_eq ▸ hy
    have hsc : M'.nxt.SameCycle d0' ⟨a, haP⟩ := (mem_cycleList_iff M'.nxt d0' ⟨a, haP⟩).mp (hcyc ▸ ha_L')
    exact M'.reach_sameCycle_nxt hsc.symm
  refine ⟨d0', ha_reach, by rw [hcyc]; exact hL'_map, ?_, ?_⟩
  · -- Word equality: FreeGroup.mk [M.lbl d1, M.lbl d2] = 1
    unfold wordOfCycle
    have hmap_lbl : (cycleList M'.nxt d0').map M'.lbl = (A ++ B).map M.lbl := by
      rw [hcyc, ← hL'_map]
      induction L' with
      | nil => rfl
      | cons z zs ihz => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl z.1)) ihz
    change FreeGroup.mk ((cycleList M'.nxt d0').map M'.lbl) = M.wordOfList (cycleList M.nxt d0)
    rw [hmap_lbl, hsplit]
    change M.wordOfList (A ++ B) = M.wordOfList (A ++ [d1, d2] ++ B)
    rw [M.wordOfList_append, M.wordOfList_append, M.wordOfList_append]
    have hpair : M.wordOfList [d1, d2] = 1 := by
      have h1 : M.wordOfList ([d1] ++ [d2]) = M.wordOfList [d1] * M.wordOfList [d2] :=
        M.wordOfList_append [d1] [d2]
      have h2 : M.wordOfList [d2] = (M.wordOfList [d1])⁻¹ := by
        change FreeGroup.mk [M.lbl (M.nxt d1)] = (FreeGroup.mk [M.lbl d1])⁻¹
        rw [hlbl]; rfl
      rw [h2, mul_inv_cancel] at h1
      exact h1
    rw [hpair, mul_one]
  · -- Non-outer cycles unchanged!
    intro x hx
    have hx_not_d0 : ¬ M.nxt.SameCycle d0 x.1 := by
      intro hsc
      have hmem : x.1 ∈ A ++ [d1, d2] ++ B := hsplit ▸ (mem_cycleList_iff M.nxt d0 x.1).mpr hsc
      have hmem_AB : x.1 ∈ A ++ B := by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        rcases hmem with ((h | h | h) | h)
        · exact Or.inl h
        · exact (x.2.1 h).elim
        · exact (x.2.2 h).elim
        · exact Or.inr h
      have hmem_L' : x ∈ L' := by
        rw [← hL'_map, List.mem_map] at hmem_AB
        rcases hmem_AB with ⟨y, hy, hyx⟩
        exact Subtype.ext hyx ▸ hy
      exact hx ((mem_cycleList_iff M'.nxt d0' x).mp (hcyc ▸ hmem_L'))
    have hP_cyc : ∀ z ∈ cycleList M.nxt x.1, z ≠ d1 ∧ z ≠ d2 := by
      intro z hz
      rw [mem_cycleList_iff] at hz
      have hd1_in : M.nxt.SameCycle d0 d1 := (mem_cycleList_iff M.nxt d0 d1).mp (by rw [hsplit]; simp)
      have hd2_in : M.nxt.SameCycle d0 d2 := hd1_in.trans ⟨1, by simp [d2]⟩
      exact ⟨fun h => hx_not_d0 (hd1_in.trans (h ▸ hz.symm)),
        fun h => hx_not_d0 (hd2_in.trans (h ▸ hz.symm))⟩
    let K : List M'.D := (cycleList M.nxt x.1).attach.map (fun z => ⟨z.1, hP_cyc z.1 z.2⟩)
    have hK_map : K.map Subtype.val = cycleList M.nxt x.1 := map_val_attach_subtype _ hP_cyc
    have hK_len : K.length = (cycleList M.nxt x.1).length := by
      have := congrArg List.length hK_map; simpa [List.length_map] using this
    have hK_ne : K ≠ [] := fun h => cycleList_ne_nil M.nxt x.1 (by rw [← hK_map, h]; rfl)
    have hK_get : ∀ i (hi : i < K.length), (K[i]'hi).1 = (cycleList M.nxt x.1)[i]'(by omega) := by
      intro i hi
      have h1 := List.getElem_map (f := Subtype.val) (l := K) (i := i) (h := by simpa using hi)
      rw [← h1]; simp only [hK_map]
    have hK_head : K.head hK_ne = x := by
      apply Subtype.ext; rw [List.head_eq_getElem, hK_get 0 (List.length_pos_of_ne_nil hK_ne)]; simp [cycleList]
    have hK_nodup : K.Nodup := List.Nodup.of_map Subtype.val (by rw [hK_map]; exact cycleList_nodup M.nxt x.1)
    have hK_step : ∀ i (hi : i + 1 < K.length), M'.nxt (K[i]'(Nat.lt_of_succ_lt hi)) = K[i + 1]'hi := by
      intro i hi
      apply Subtype.ext
      rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, hK_get i, hK_get (i + 1)]
      have hsucc := cycleList_succ_getElem M.nxt x.1 i (by omega)
      have hne_d : M.nxt ((cycleList M.nxt x.1)[i]'(by omega)) ≠ d1 := by
        rw [hsucc]; exact (hP_cyc _ (List.getElem_mem _)).1
      rw [if_neg hne_d, hsucc]
    have hK_last : M'.nxt (K.getLast hK_ne) = x := by
      apply Subtype.ext
      rw [M.zipFold_nxt_eq d1 hd2_ne1 hd2_ne_inv hlong hlbl, List.getLast_eq_getElem, hK_get]
      have hlast_M := cycleList_last_apply M.nxt x.1
      rw [List.getLast_eq_getElem] at hlast_M
      have hpos_x : 0 < (cycleList M.nxt x.1).length := by
        rw [cycleList_length]; exact orbit_card_pos M.nxt x.1
      have hgetL : (cycleList M.nxt x.1)[K.length - 1]'(by omega) =
          (cycleList M.nxt x.1)[(cycleList M.nxt x.1).length - 1]'(by omega) := by congr 1; omega
      rw [hgetL, hlast_M, if_neg x.2.1]
    rw [cycleList_eq_of_spec M'.nxt x K hK_ne hK_head hK_nodup hK_step hK_last]
    exact hK_map

/-- Helper: if a list `w : List (X × Bool)` has no adjacent inverse pair, then `FreeGroup.reduce w = w`. -/
lemma reduce_eq_self_of_no_adj_inv [DecidableEq X] (w : List (X × Bool))
    (hno : ∀ i (hi : i + 1 < w.length),
      w[i + 1]'hi ≠ ((w[i]'(Nat.lt_of_succ_lt hi)).1, !(w[i]'(Nat.lt_of_succ_lt hi)).2)) :
    FreeGroup.reduce w = w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    have hno_l : ∀ i (hi : i + 1 < l.length),
        l[i + 1]'hi ≠ ((l[i]'(Nat.lt_of_succ_lt hi)).1, !(l[i]'(Nat.lt_of_succ_lt hi)).2) := by
      intro i hi
      simpa using hno (i + 1) (Nat.succ_lt_succ hi)
    have hred_l : FreeGroup.reduce l = l := ih hno_l
    cases l with
    | nil => rfl
    | cons b t =>
      have hne : b ≠ (a.1, !a.2) := by simpa using hno 0 (by simp)
      have hnot : ¬ (a.1 = b.1 ∧ a.2 = !b.2) := by
        rintro ⟨h1, h2⟩
        apply hne
        cases a; cases b; simp at h1 h2 ⊢; exact ⟨h1.symm, by cases ‹Bool› <;> simp_all⟩
      change FreeGroup.reduce (a :: b :: t) = a :: b :: t
      rw [FreeGroup.reduce.cons]
      rw [hred_l]
      simp [hnot]

/-- Main boundary-folding strong induction on `(cycleList M.nxt d0).length`:
    for any planar map with `wordOfCycle d0 = w ≠ 1` and inner faces in `R ∪ R⁻¹` of length ≤ `m`,
    we peel one boundary face to get `u, r, L'` with `L'.length = M.F - 2` and `2|u| < 2|w| + m`! -/
theorem planar_peel_bound [DecidableEq X] (R : Finset (FreeGroup X))
    (M : CombMap X) (d0 : M.D)
    (hp : M.IsPlanar)
    (hw_ne : M.wordOfCycle d0 ≠ 1)
    (hfaces : ∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
      ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0) ∧
        (orbit M.nxt f0).card ≤ maxRelatorLength R) :
    ∃ (u r : FreeGroup X) (L' : List (FreeGroup X × FreeGroup X)),
      IsRelator R r ∧
      L'.length = M.F - 2 ∧
      (∀ p ∈ L', IsRelator R p.2) ∧
      M.wordOfCycle d0 = u * r * u⁻¹ * (L'.map conjTerm).prod ∧
      2 * FreeGroup.norm u < 2 * FreeGroup.norm (M.wordOfCycle d0) + maxRelatorLength R := by
  suffices h : ∀ (len : ℕ) (M : CombMap X) (d0 : M.D),
      (cycleList M.nxt d0).length = len →
      M.IsPlanar →
      M.wordOfCycle d0 ≠ 1 →
      (∀ x : M.D, ¬ M.nxt.SameCycle d0 x →
        ∃ f0 : M.D, M.nxt.SameCycle x f0 ∧ IsRelator R (M.wordOfCycle f0) ∧
          (orbit M.nxt f0).card ≤ maxRelatorLength R) →
      ∃ (u r : FreeGroup X) (L' : List (FreeGroup X × FreeGroup X)),
        IsRelator R r ∧
        L'.length = M.F - 2 ∧
        (∀ p ∈ L', IsRelator R p.2) ∧
        M.wordOfCycle d0 = u * r * u⁻¹ * (L'.map conjTerm).prod ∧
        2 * FreeGroup.norm u < 2 * FreeGroup.norm (M.wordOfCycle d0) + maxRelatorLength R from
    h (cycleList M.nxt d0).length M d0 rfl hp hw_ne hfaces
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro M d0 hlen hp hw_ne hfaces
    -- First note M.F ≥ 2 (since M.F = 1 would imply wordOfCycle d0 = 1!)
    have hF_ge2 : 2 ≤ M.F := by
      have hFpos : 1 ≤ M.F := by
        unfold F numCycles
        exact Finset.card_pos.mpr ⟨orbit M.nxt d0, Finset.mem_image_of_mem _ (Finset.mem_univ d0)⟩
      by_contra hlt
      have hF1 : M.F = 1 := by omega
      exact hw_ne (M.planar_F1_word_eq_one hp hF1 d0)
    -- Check whether `(cycleList M.nxt d0).map M.lbl` has an adjacent inverse pair!
    let W := cycleList M.nxt d0
    by_cases hadj : ∃ i, ∃ (hi : i + 1 < W.length),
        M.lbl (W[i + 1]'hi) = ((M.lbl (W[i]'(Nat.lt_of_succ_lt hi))).1, !(M.lbl (W[i]'(Nat.lt_of_succ_lt hi))).2)
    · -- Case 1: There is an adjacent cancelling pair `(d1, d2)` in `W`!
      rcases hadj with ⟨i, hi, hlbl_i⟩
      let d1 := W[i]'(Nat.lt_of_succ_lt hi)
      let d2 := W[i + 1]'hi
      have hd2_eq : d2 = M.nxt d1 := (cycleList_succ_getElem M.nxt d0 i hi).symm
      have hlbl : M.lbl (M.nxt d1) = ((M.lbl d1).1, !(M.lbl d1).2) := hd2_eq ▸ hlbl_i
      have hW_len3 : 3 ≤ W.length := by
        by_contra hlt3
        have hlen2 : W.length = 2 := by omega
        have hi0 : i = 0 := by omega
        have hW2 : W = [d1, d2] := by
          apply List.ext_getElem (by simp [hlen2])
          intro j hj1 hj2
          have hj : j = 0 ∨ j = 1 := by omega
          rcases hj with rfl | rfl
          · simp [d1, hi0]
          · simp [d2, hi0]
        apply hw_ne
        change M.wordOfList W = 1
        rw [hW2]
        have h1 : M.wordOfList ([d1] ++ [d2]) = M.wordOfList [d1] * M.wordOfList [d2] :=
          M.wordOfList_append [d1] [d2]
        have h2 : M.wordOfList [d2] = (M.wordOfList [d1])⁻¹ := by
          change FreeGroup.mk [M.lbl d2] = (FreeGroup.mk [M.lbl d1])⁻¹
          rw [hlbl_i]; rfl
        rw [h2, mul_inv_cancel] at h1
        exact h1
      have hd2_ne1 : M.nxt d1 ≠ d1 := by
        intro heq
        have hnd := cycleList_nodup M.nxt d0
        have heq' : W[i + 1]'hi = W[i]'(Nat.lt_of_succ_lt hi) := hd2_eq.trans heq
        have := (List.Nodup.getElem_inj_iff hnd).mp heq'
        omega
      have hlong : M.nxt (M.nxt d1) ≠ d1 := by
        intro heq
        have h2 : (M.nxt ^ 2) d1 = d1 := by
          rw [pow_succ', Equiv.Perm.mul_apply, pow_one]; exact heq
        have hd1_sc : M.nxt.SameCycle d0 d1 := (mem_cycleList_iff M.nxt d0 d1).mp (List.getElem_mem _)
        have hcard_eq : (orbit M.nxt d1).card = W.length := by
          rw [orbit_eq_iff.mpr hd1_sc.symm, ← cycleList_length]
        have hsub : orbit M.nxt d1 ⊆ {d1, M.nxt d1} := by
          intro y hy
          rcases (sameCycle_iff_exists_nat M.nxt).mp (mem_orbit.mp hy) with ⟨n, rfl⟩
          rw [perm_pow_mod M.nxt d1 2 h2 n]
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hmod with h0 | h1
          · simp [h0]
          · simp [h1]
        have hle := Finset.card_le_card hsub
        have hle2 : ({d1, M.nxt d1} : Finset M.D).card ≤ 2 := Finset.card_le_two
        omega
      -- Split W = A ++ [d1, M.nxt d1] ++ B!
      let A := W.take i
      let B := W.drop (i + 2)
      have hsplit : cycleList M.nxt d0 = A ++ [d1, M.nxt d1] ++ B := by
        apply List.ext_getElem
        · simp only [A, B, List.length_append, List.length_take, List.length_drop,
            List.length_cons, List.length_nil]
          change W.length = _
          omega
        · intro j hj1 hj2
          change W[j]'hj1 = (A ++ [d1, M.nxt d1] ++ B)[j]'hj2
          have hAlen : A.length = i := by simp [A]; omega
          rw [List.getElem_append]
          split_ifs with h1
          · rw [List.getElem_append]
            split_ifs with h2
            · simp [A]
            · simp only [List.length_append, List.length_cons, List.length_nil, hAlen] at h1 h2
              have hcases : j = i ∨ j = i + 1 := by omega
              rcases hcases with rfl | rfl
              · simp [hAlen, d1]
              · have hsub1 : i + 1 - A.length = 1 := by omega
                simp [hsub1, ← hd2_eq, d2]
          · simp only [List.length_append, List.length_cons, List.length_nil, hAlen] at h1
            simp only [B, List.getElem_drop, List.length_append, List.length_cons, List.length_nil, hAlen]
            congr 1; omega
      -- Now branch on whether `M.nxt d1 = M.inv d1` (spur deletion) or `M.nxt d1 ≠ M.inv d1` (zip-fold)!
      by_cases hspur : M.nxt d1 = M.inv d1
      · -- Subcase 1a: Spur deletion!
        have hlong_spur : M.nxt (M.inv d1) ≠ d1 := hspur ▸ hlong
        have hsplit_spur : cycleList M.nxt d0 = A ++ [d1, M.inv d1] ++ B := hspur ▸ hsplit
        rcases M.delSpur_cycleList_outer d1 hspur hlong_spur d0 A B hsplit_spur with
          ⟨d0', hcyc', hword', hother'⟩
        let M' := M.delSpur d1 hspur hlong_spur
        have hp' : M'.IsPlanar := M.delSpur_isPlanar d1 hspur hlong_spur hp
        have hF' : M'.F = M.F := M.delSpur_F d1 hspur hlong_spur
        have hlen' : (cycleList M'.nxt d0').length < len := by
          have h1 : (cycleList M'.nxt d0').length = (A ++ B).length := by
            have := congrArg List.length hcyc'; simpa [List.length_map] using this
          have h2 := congrArg List.length hsplit_spur
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
          omega
        have hfaces' : ∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
            ∃ f0 : M'.D, M'.nxt.SameCycle x f0 ∧ IsRelator R (M'.wordOfCycle f0) ∧
              (orbit M'.nxt f0).card ≤ maxRelatorLength R := by
          intro x hx
          have hcx := hother' x hx
          have hx_not : ¬ M.nxt.SameCycle d0 x.1 := by
            intro hsc
            have hmem : d1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 d1).mpr
              (hsc.symm.trans ((mem_cycleList_iff M.nxt d0 d1).mp (by rw [hsplit_spur]; simp)))
            rw [← hcx, List.mem_map] at hmem
            rcases hmem with ⟨y, _, hy⟩; exact y.2.1 hy
          rcases hfaces x.1 hx_not with ⟨f1, hf1_sc, hf1_rel, hf1_len⟩
          have hf1_mem : f1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 f1).mpr hf1_sc
          rw [← hcx, List.mem_map] at hf1_mem
          rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
          have hsc' : M'.nxt.SameCycle x f1' := (mem_cycleList_iff M'.nxt x f1').mp hf1'_mem
          have hnf1' : ¬ M'.nxt.SameCycle d0' f1' := fun h => hx (h.trans hsc'.symm)
          have hcf1' := hother' f1' hnf1'
          refine ⟨f1', hsc', ?_, ?_⟩
          · have hw_eq : M'.wordOfCycle f1' = M.wordOfCycle f1 := by
              unfold wordOfCycle wordOfList; rw [← hf1'_val, ← hcf1']
              congr 1
              induction cycleList M'.nxt f1' with
              | nil => rfl
              | cons a t iht => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl a.1)) iht
            rwa [hw_eq]
          · have hc_eq : (orbit M'.nxt f1').card = (orbit M.nxt f1).card := by
              rw [← cycleList_length, ← cycleList_length, ← hf1'_val, ← hcf1', List.length_map]
            omega
        rcases ih (cycleList M'.nxt d0').length hlen' M' d0' rfl hp' (hword'.symm ▸ hw_ne) hfaces' with
          ⟨u, r, L', hr, hL'len, hL'rel, hprod', hbound'⟩
        have hword'' : M'.wordOfCycle d0' = M.wordOfCycle d0 := hword'
        rw [hF'] at hL'len
        rw [hword''] at hprod' hbound'
        exact ⟨u, r, L', hr, hL'len, hL'rel, hprod', hbound'⟩
      · -- Subcase 1b: Zip-folding (`M.nxt d1 ≠ M.inv d1`)!
        rcases M.zipFold_cycleList_outer d1 hd2_ne1 hspur hlong hlbl d0 A B hsplit with
          ⟨d0', ha_reach, hcyc', hword', hother'⟩
        let M' := M.zipFold d1 hd2_ne1 hspur hlong hlbl
        have hlen' : (cycleList M'.nxt d0').length < len := by
          have h1 : (cycleList M'.nxt d0').length = (A ++ B).length := by
            have := congrArg List.length hcyc'; simpa [List.length_map] using this
          have h2 := congrArg List.length hsplit
          simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
          omega
        have hfaces' : ∀ x : M'.D, ¬ M'.nxt.SameCycle d0' x →
            ∃ f0 : M'.D, M'.nxt.SameCycle x f0 ∧ IsRelator R (M'.wordOfCycle f0) ∧
              (orbit M'.nxt f0).card ≤ maxRelatorLength R := by
          intro x hx
          have hcx := hother' x hx
          have hx_not : ¬ M.nxt.SameCycle d0 x.1 := by
            intro hsc
            have hmem : d1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 d1).mpr
              (hsc.symm.trans ((mem_cycleList_iff M.nxt d0 d1).mp (by rw [hsplit]; simp)))
            rw [← hcx, List.mem_map] at hmem
            rcases hmem with ⟨y, _, hy⟩; exact y.2.1 hy
          rcases hfaces x.1 hx_not with ⟨f1, hf1_sc, hf1_rel, hf1_len⟩
          have hf1_mem : f1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 f1).mpr hf1_sc
          rw [← hcx, List.mem_map] at hf1_mem
          rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
          have hsc' : M'.nxt.SameCycle x f1' := (mem_cycleList_iff M'.nxt x f1').mp hf1'_mem
          have hnf1' : ¬ M'.nxt.SameCycle d0' f1' := fun h => hx (h.trans hsc'.symm)
          have hcf1' := hother' f1' hnf1'
          refine ⟨f1', hsc', ?_, ?_⟩
          · have hw_eq : M'.wordOfCycle f1' = M.wordOfCycle f1 := by
              unfold wordOfCycle wordOfList; rw [← hf1'_val, ← hcf1']
              congr 1
              induction cycleList M'.nxt f1' with
              | nil => rfl
              | cons a t iht => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl a.1)) iht
            rwa [hw_eq]
          · have hc_eq : (orbit M'.nxt f1').card = (orbit M.nxt f1).card := by
              rw [← cycleList_length, ← cycleList_length, ← hf1'_val, ← hcf1', List.length_map]
            omega
        rcases M.zipFold_planar_dichotomy d1 hd2_ne1 hspur hlong hlbl hp with hp' | ⟨hp1, hp2, hFsum⟩
        · -- 1 connected component!
          have hF' : M'.F = M.F := M.zipFold_F d1 hd2_ne1 hspur hlong hlbl
          rcases ih (cycleList M'.nxt d0').length hlen' M' d0' rfl hp' (hword'.symm ▸ hw_ne) hfaces' with
            ⟨u, r, L', hr, hL'len, hL'rel, hprod', hbound'⟩
          have hword'' : M'.wordOfCycle d0' = M.wordOfCycle d0 := hword'
          rw [hF'] at hL'len
          rw [hword''] at hprod' hbound'
          exact ⟨u, r, L', hr, hL'len, hL'rel, hprod', hbound'⟩
        · -- 2 connected components `M1` (containing `d0'`) and `M2` (a pinched-off sphere of `M2.F` faces)!
          let a := M.nxt⁻¹ d1
          have haP : a ≠ d1 ∧ a ≠ M.nxt d1 :=
            ⟨fun h => hd2_ne1 (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm),
             fun h => hlong (by have := congrArg (⇑M.nxt) h; rw [perm_apply_inv] at this; exact this.symm)⟩
          let CW : M'.D → Prop := fun x => M'.Reach ⟨a, haP⟩ x
          have hCW_inv : ∀ x, CW (M'.inv x) ↔ CW x := M'.reach_inv_iff ⟨a, haP⟩
          have hCW_nxt : ∀ x, CW (M'.nxt x) ↔ CW x := M'.reach_nxt_iff ⟨a, haP⟩
          let M1 := M'.subMap CW (M'.reach_inv_iff ⟨a, haP⟩) (M'.reach_nxt_iff ⟨a, haP⟩)
          let M2 := M'.subMap (fun x => ¬ CW x) (fun x => not_congr (M'.reach_inv_iff ⟨a, haP⟩ x))
            (fun x => not_congr (M'.reach_nxt_iff ⟨a, haP⟩ x))
          let d0_1 : M1.D := ⟨d0', ha_reach⟩
          have hcyc_M1 : (cycleList M1.nxt d0_1).map Subtype.val = cycleList M'.nxt d0' :=
            M'.subMap_cycleList CW hCW_inv hCW_nxt d0_1
          have hword_M1 : M1.wordOfCycle d0_1 = M.wordOfCycle d0 := by
            rw [← hword']
            unfold wordOfCycle wordOfList
            rw [← hcyc_M1]
            congr 1; rw [List.map_map]; rfl
          have hlen_M1 : (cycleList M1.nxt d0_1).length < len := by
            have := congrArg List.length hcyc_M1; simp only [List.length_map] at this; omega
          have hfaces_M1 : ∀ x : M1.D, ¬ M1.nxt.SameCycle d0_1 x →
              ∃ f0 : M1.D, M1.nxt.SameCycle x f0 ∧ IsRelator R (M1.wordOfCycle f0) ∧
                (orbit M1.nxt f0).card ≤ maxRelatorLength R := by
            intro x hx
            have hcx := M'.subMap_cycleList CW hCW_inv hCW_nxt x
            have hx_not : ¬ M'.nxt.SameCycle d0' x.1 := by
              intro hsc
              have hmem : x.1 ∈ (cycleList M1.nxt d0_1).map Subtype.val := by
                rw [hcyc_M1]; exact (mem_cycleList_iff M'.nxt d0' x.1).mpr hsc
              rw [List.mem_map] at hmem
              rcases hmem with ⟨y, hy, hyx⟩
              have : y = x := Subtype.ext hyx
              exact hx ((mem_cycleList_iff M1.nxt d0_1 x).mp (this ▸ hy))
            rcases hfaces' x.1 hx_not with ⟨f1, hf1_sc, hf1_rel, hf1_len⟩
            have hf1_mem : f1 ∈ (cycleList M1.nxt x).map Subtype.val := by
              rw [hcx]; exact (mem_cycleList_iff M'.nxt x.1 f1).mpr hf1_sc
            rw [List.mem_map] at hf1_mem
            rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
            have hcf1' := M'.subMap_cycleList CW hCW_inv hCW_nxt f1'
            refine ⟨f1', (mem_cycleList_iff M1.nxt x f1').mp hf1'_mem, ?_, ?_⟩
            · have hw_eq : M1.wordOfCycle f1' = M'.wordOfCycle f1 := by
                unfold wordOfCycle wordOfList; rw [← hf1'_val, ← hcf1']
                congr 1; rw [List.map_map]; rfl
              rwa [hw_eq]
            · have hc_eq : (orbit M1.nxt f1').card = (orbit M'.nxt f1).card := by
                rw [← cycleList_length, ← cycleList_length, ← hf1'_val, ← hcf1', List.length_map]
              omega
          -- Apply IH to M1!
          rcases ih (cycleList M1.nxt d0_1).length hlen_M1 M1 d0_1 rfl hp1 (hword_M1.symm ▸ hw_ne) hfaces_M1 with
            ⟨u, r, L1, hr, hL1_len, hL1_rel, hprod1, hbound1⟩
          -- Note M1.F ≥ 2 (since M1.wordOfCycle d0_1 = w ≠ 1)!
          have hM1_F2 : 2 ≤ M1.F := by
            have hpos : 1 ≤ M1.F := by
              unfold F numCycles
              exact Finset.card_pos.mpr ⟨orbit M1.nxt d0_1, Finset.mem_image_of_mem _ (Finset.mem_univ d0_1)⟩
            by_contra hlt
            exact (hword_M1.symm ▸ hw_ne) (M1.planar_F1_word_eq_one hp1 (by omega) d0_1)
          -- Extract an exact length-`M2.F` factorization of `1` from the pinched-off sphere `M2`!
          rcases hp2.1.1 with ⟨e_star⟩
          have he_not_d0' : ¬ M'.nxt.SameCycle d0' e_star.1 := by
            intro hsc
            exact e_star.2 (ha_reach.trans (M'.reach_sameCycle_nxt hsc))
          have hfaces_M2_all : ∀ x : M2.D,
              ∃ f0 : M2.D, M2.nxt.SameCycle x f0 ∧ IsRelator R (M2.wordOfCycle f0) := by
            intro x
            have hx_not : ¬ M'.nxt.SameCycle d0' x.1 := fun hsc =>
              x.2 (ha_reach.trans (M'.reach_sameCycle_nxt hsc))
            rcases hfaces' x.1 hx_not with ⟨f1, hf1_sc, hf1_rel, _⟩
            have hcx := M'.subMap_cycleList (fun z => ¬ CW z)
              (fun z => not_congr (hCW_inv z)) (fun z => not_congr (hCW_nxt z)) x
            have hf1_mem : f1 ∈ (cycleList M2.nxt x).map Subtype.val := by
              rw [hcx]; exact (mem_cycleList_iff M'.nxt x.1 f1).mpr hf1_sc
            rw [List.mem_map] at hf1_mem
            rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
            have hcf1' := M'.subMap_cycleList (fun z => ¬ CW z)
              (fun z => not_congr (hCW_inv z)) (fun z => not_congr (hCW_nxt z)) f1'
            refine ⟨f1', (mem_cycleList_iff M2.nxt x f1').mp hf1'_mem, ?_⟩
            have hw_eq : M2.wordOfCycle f1' = M'.wordOfCycle f1 := by
              unfold wordOfCycle wordOfList; rw [← hf1'_val, ← hcf1']
              congr 1; rw [List.map_map]; rfl
            rwa [hw_eq]
          rcases hfaces_M2_all e_star with ⟨f_star, _, hf_star_rel⟩
          have hM2_Fpos : 1 ≤ M2.F := by
            unfold F numCycles
            exact Finset.card_pos.mpr ⟨orbit M2.nxt f_star, Finset.mem_image_of_mem _ (Finset.mem_univ f_star)⟩
          rcases M2.planar_factorization R hp2 f_star (fun x _ => hfaces_M2_all x) with
            ⟨L2_tail, hL2_len, hL2_rel, hL2_prod⟩
          let L2 : List (FreeGroup X × FreeGroup X) := (1, (M2.wordOfCycle f_star)⁻¹) :: L2_tail
          have hL2_prod1 : (L2.map conjTerm).prod = 1 := by
            simp only [L2, List.map_cons, List.prod_cons, conjTerm, one_mul, inv_one, mul_one]
            rw [← hL2_prod, inv_mul_cancel]
          -- Combine L1 ++ L2!
          refine ⟨u, r, L1 ++ L2, hr, ?_, ?_, ?_, ?_⟩
          · have hFsum' : M1.F + M2.F = M.F := hFsum
            simp only [List.length_append, L2, List.length_cons, hL1_len, hL2_len]
            omega
          · intro p hp_mem
            simp only [List.mem_append, L2, List.mem_cons] at hp_mem
            rcases hp_mem with h1 | rfl | h2
            · exact hL1_rel p h1
            · exact isRelator_inv hf_star_rel
            · exact hL2_rel p h2
          · rw [← hword_M1, List.map_append, List.prod_append, hL2_prod1, mul_one]
            exact hprod1
          · rw [← hword_M1]; exact hbound1
    · -- Case 2: `W.map M.lbl` is FREELY REDUCED! So `FreeGroup.norm (M.wordOfCycle d0) = W.length`!
      push Not at hadj
      have hred : FreeGroup.reduce (W.map M.lbl) = W.map M.lbl := by
        apply reduce_eq_self_of_no_adj_inv
        intro i hi
        have hi' : i + 1 < W.length := by simpa using hi
        simpa using hadj i hi'
      have hnorm_w : FreeGroup.norm (M.wordOfCycle d0) = W.length := by
        unfold wordOfCycle wordOfList FreeGroup.norm
        rw [FreeGroup.toWord_mk, hred, List.length_map]
      have hW_pos : 1 ≤ W.length := by
        dsimp only [W]; rw [cycleList_length]; exact orbit_card_pos M.nxt d0
      -- Since M.F ≥ 2 and M is connected, find d ∈ W with ¬ M.nxt.SameCycle d (M.inv d)!
      have hex : ∃ d : M.D, M.nxt.SameCycle d0 d ∧ ¬ M.nxt.SameCycle d (M.inv d) := by
        by_contra hall
        push Not at hall
        have hclosed := ((connected_iff_closed M).mp hp.1).2 (fun x => M.nxt.SameCycle d0 x)
          ⟨d0, Equiv.Perm.SameCycle.refl M.nxt d0⟩
          (fun x hx => hx.trans (hall x hx))
          (fun x hx => hx.trans ⟨1, by simp⟩)
        have hF1 : M.F = 1 := by
          unfold F numCycles
          have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d0} := by
            ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨x, rfl⟩; exact (orbit_eq_iff.mpr (hclosed x)).symm
            · rintro rfl; exact ⟨d0, rfl⟩
          rw [himg, Finset.card_singleton]
        omega
      rcases hex with ⟨d, hd_in, hd⟩
      have hinvd_out : ¬ M.nxt.SameCycle d0 (M.inv d) := fun h => hd (hd_in.symm.trans h)
      rcases hfaces (M.inv d) hinvd_out with ⟨f0, hf0_sc, hf0_rel, hf0_len⟩
      by_cases hrem : ∃ x : M.D, x ≠ d ∧ x ≠ M.inv d
      · rcases M.peel_cycleList_and_word d0 d f0 hd_in hd hf0_sc.symm hp.1 hrem with
          ⟨u, d0', hword, hnorm_u, hother⟩
        have hp' : (M.peel d hd hp.1 hrem).IsPlanar := by
          refine ⟨M.peel_connected d hd hp.1 hrem, ?_⟩
          have hc := M.peel_cardD d hd hp.1 hrem
          have hF' := M.peel_F d hd hp.1 hrem
          have hV' := M.peel_V d hd hp.1 hrem
          have he := hp.2; omega
        have hfaces' : ∀ x : (M.peel d hd hp.1 hrem).D, ¬ (M.peel d hd hp.1 hrem).nxt.SameCycle d0' x →
            ∃ f' : (M.peel d hd hp.1 hrem).D, (M.peel d hd hp.1 hrem).nxt.SameCycle x f' ∧
              IsRelator R ((M.peel d hd hp.1 hrem).wordOfCycle f') := by
          intro x hx
          have hcx : (cycleList (M.peel d hd hp.1 hrem).nxt x).map (fun y => y.1) = cycleList M.nxt x.1 :=
            hother x hx
          have hx_not : ¬ M.nxt.SameCycle d0 x.1 := by
            intro hsc
            have hmem : d ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 d).mpr (hsc.symm.trans hd_in)
            rw [← hcx, List.mem_map] at hmem
            rcases hmem with ⟨y, _, hyd⟩; exact y.2.1 hyd
          rcases hfaces x.1 hx_not with ⟨f1, hf1_sc, hf1_rel, _⟩
          have hf1_mem : f1 ∈ cycleList M.nxt x.1 := (mem_cycleList_iff M.nxt x.1 f1).mpr hf1_sc
          rw [← hcx, List.mem_map] at hf1_mem
          rcases hf1_mem with ⟨f1', hf1'_mem, hf1'_val⟩
          have hsc' : (M.peel d hd hp.1 hrem).nxt.SameCycle x f1' :=
            (mem_cycleList_iff (M.peel d hd hp.1 hrem).nxt x f1').mp hf1'_mem
          have hnf1' : ¬ (M.peel d hd hp.1 hrem).nxt.SameCycle d0' f1' := fun h => hx (h.trans hsc'.symm)
          have hcf1' := hother f1' hnf1'
          refine ⟨f1', hsc', ?_⟩
          have hw_eq : (M.peel d hd hp.1 hrem).wordOfCycle f1' = M.wordOfCycle f1 := by
            unfold wordOfCycle wordOfList; rw [← hf1'_val, ← hcf1']
            congr 1
            induction cycleList (M.peel d hd hp.1 hrem).nxt f1' with
            | nil => rfl
            | cons a t iht => simp only [List.map_cons]; exact congrArg (List.cons (M.lbl a.1)) iht
          rwa [hw_eq]
        rcases (M.peel d hd hp.1 hrem).planar_factorization R hp' d0' hfaces' with
          ⟨L', hL'_len, hL'_rel, hL'_prod⟩
        have hF' := M.peel_F d hd hp.1 hrem
        refine ⟨u, (M.wordOfCycle f0)⁻¹, L', isRelator_inv hf0_rel, by omega, hL'_rel,
          by rw [← hL'_prod]; exact hword, ?_⟩
        have hWlen : (cycleList M.nxt d0).length = W.length := rfl
        rw [hnorm_w]; omega
      · -- M.D = {d, M.inv d}: M.F = 2, W.length = 1, w = (M.wordOfCycle f0)⁻¹, take u = 1, L' = []!
        push Not at hrem
        have hnxtd : M.nxt d = d := by
          by_contra h; exact hd ⟨1, by simpa using hrem (M.nxt d) h⟩
        have hnxtid : M.nxt (M.inv d) = M.inv d := by
          by_contra h
          by_cases h2 : M.nxt (M.inv d) = d
          · exact hd ⟨-1, by simpa using (congrArg (⇑M.nxt⁻¹) h2).symm⟩
          · exact h (hrem (M.nxt (M.inv d)) h2)
        have hF2 : M.F = 2 := by
          unfold F numCycles
          have himg : Finset.univ.image (orbit M.nxt) = {orbit M.nxt d, orbit M.nxt (M.inv d)} := by
            ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨x, rfl⟩
              by_cases hxd : x = d; exact Or.inl (by rw [hxd])
              exact Or.inr (by rw [hrem x hxd])
            · rintro (rfl | rfl); exact ⟨d, rfl⟩; exact ⟨M.inv d, rfl⟩
          rw [himg, Finset.card_pair (fun h => hd (orbit_eq_iff.mp h))]
        have hd0_eq : d0 = d := by
          by_contra h; exact hd (hd_in.symm.trans (by rw [hrem d0 h]))
        have hf0_eq : f0 = M.inv d := by
          by_cases h : f0 = d; exact (hd (h ▸ hf0_sc.symm)).elim; exact hrem f0 h
        have hcyc_d : cycleList M.nxt d = [d] :=
          cycleList_eq_of_spec M.nxt d [d] (by simp) rfl (by simp) (by intro i hi; simp at hi) (by simpa using hnxtd)
        have hcyc_id : cycleList M.nxt (M.inv d) = [M.inv d] :=
          cycleList_eq_of_spec M.nxt (M.inv d) [M.inv d] (by simp) rfl (by simp) (by intro i hi; simp at hi) (by simpa using hnxtid)
        refine ⟨1, (M.wordOfCycle f0)⁻¹, [], isRelator_inv hf0_rel, by simp [hF2], by simp, ?_, ?_⟩
        · simp only [List.map_nil, List.prod_nil, one_mul, inv_one, mul_one]
          rw [hd0_eq, hf0_eq]; unfold wordOfCycle
          rw [hcyc_d, hcyc_id, M.wordOfList_singleton_inv d, _root_.inv_inv]
        · have hnorm1 : FreeGroup.norm (1 : FreeGroup X) = 0 := by simp [FreeGroup.norm]
          rw [hnorm1, hnorm_w]; omega

end CombMap

/-! ## Section 5: Main Theorem -/

lemma filter_conjTerm_prod {X : Type*} [DecidableEq X] (L : List (FreeGroup X × FreeGroup X)) :
    ((L.filter (fun p => decide (p.2 ≠ 1))).map conjTerm).prod = (L.map conjTerm).prod := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    by_cases h : p.2 = 1
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        conjTerm, mul_one, mul_inv_cancel, one_mul]
      exact ih
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [ih]

lemma filter_eq_one_prod {X : Type*} [DecidableEq X] (L : List (FreeGroup X × FreeGroup X)) :
    ((L.filter (fun p => decide (p.2 = 1))).map conjTerm).prod = 1 := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases h : p.2 = 1
    · simp only [h, decide_true, ↓reduceIte, List.map_cons, List.prod_cons, conjTerm,
        mul_one, mul_inv_cancel, one_mul]
      exact ih
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih

lemma filter_length_add {α : Type*} (P : α → Prop) [DecidablePred P] (L : List α) :
    (L.filter (fun x => decide (P x))).length + (L.filter (fun x => decide (¬ P x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons]
    by_cases h : P a
    · simp only [h, decide_true, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte,
        List.length_cons]
      omega

theorem main_proof :
    ∀ (X : Type*) [Fintype X] [DecidableEq X] (R : Finset (FreeGroup X)) (w : FreeGroup X)
      (k : ℕ),
      1 ≤ maxRelatorLength R →
      1 ≤ k →
      IsFactorization R w k →
      ∃ (u r : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)),
        IsRelator R r ∧
        L.length = k - 1 ∧
        (∀ p ∈ L, IsRelator R p.2) ∧
        w = u * r * u⁻¹ * (L.map conjTerm).prod ∧
        2 * FreeGroup.norm u < 2 * FreeGroup.norm w + maxRelatorLength R := by
  intro X _ _ R w k hm hk ⟨L, hL_len, hL_rel, hL_prod⟩
  by_cases hw : w = 1
  · -- Trivial word `w = 1`: conjugate entire factorization by `u_1⁻¹`!
    cases L with
    | nil => simp at hL_len; omega
    | cons p rest =>
      rcases p with ⟨u1, r1⟩
      let L' := rest.map (fun q => (u1⁻¹ * q.1, q.2))
      refine ⟨1, r1, L', hL_rel (u1, r1) List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · simp only [L', List.length_map]; simp only [List.length_cons] at hL_len; omega
      · intro q hq
        simp only [L', List.mem_map] at hq
        rcases hq with ⟨q0, hq0, rfl⟩
        exact hL_rel q0 (List.mem_cons_of_mem _ hq0)
      · have hconj_list : (L'.map conjTerm).prod = u1⁻¹ * (rest.map conjTerm).prod * u1 := by
          dsimp only [L']
          clear hL_len hL_rel hL_prod
          induction rest with
          | nil => simp
          | cons q qs ih =>
            simp only [List.map_cons, List.prod_cons, conjTerm] at ih ⊢
            rw [ih]; group
        rw [hconj_list]
        simp only [List.map_cons, List.prod_cons, conjTerm] at hL_prod
        have hrest : (rest.map conjTerm).prod = (u1 * r1 * u1⁻¹)⁻¹ * w := by
          rw [hL_prod]; group
        rw [hrest, hw]; group
      · have hnorm1 : FreeGroup.norm (1 : FreeGroup X) = 0 := by simp [FreeGroup.norm]
        rw [hnorm1]; omega
  · -- Nontrivial word `w ≠ 1`: drop trivial relators (`r = 1`), build bouquet, fold, and peel!
    let Ln := L.filter (fun p => decide (p.2 ≠ 1))
    let Lt := L.filter (fun p => decide (p.2 = 1))
    have hLn_prod : (Ln.map conjTerm).prod = w := by
      rw [hL_prod]; exact filter_conjTerm_prod L
    have hLt_prod : (Lt.map conjTerm).prod = 1 := filter_eq_one_prod L
    have hlen_sum : Ln.length + Lt.length = L.length := by
      have h1 := filter_length_add (fun p : FreeGroup X × FreeGroup X => p.2 = 1) L
      have hEq1 : (L.filter (fun p => decide (¬ p.2 = 1))) = Ln := rfl
      have hEq2 : (L.filter (fun p => decide (p.2 = 1))) = Lt := rfl
      rw [hEq1, hEq2] at h1
      omega
    have hLn_ne : Ln ≠ [] := by
      intro h; apply hw; rw [← hLn_prod, h]; rfl
    have hLn_rel : ∀ p ∈ Ln, IsRelator R p.2 ∧ p.2 ≠ 1 := by
      intro p hp
      simp only [Ln, List.mem_filter, decide_eq_true_eq] at hp
      exact ⟨hL_rel p hp.1, hp.2⟩
    have hLt_rel : ∀ p ∈ Lt, IsRelator R p.2 := by
      intro p hp
      simp only [Lt, List.mem_filter, decide_eq_true_eq] at hp
      exact hL_rel p hp.1
    rcases CombMap.exists_bouquetMap R Ln hLn_ne hLn_rel with ⟨M0, d0, hp0, hF0, hw0, hfaces0⟩
    rw [hLn_prod] at hw0
    rcases M0.planar_peel_bound R d0 hp0 (hw0.symm ▸ hw) hfaces0 with
      ⟨u, r, L1, hr, hL1_len, hL1_rel, hprod1, hbound1⟩
    rw [hw0] at hprod1 hbound1
    refine ⟨u, r, L1 ++ Lt, hr, ?_, ?_, ?_, hbound1⟩
    · have hLn_pos : 1 ≤ Ln.length := List.length_pos_of_ne_nil hLn_ne
      simp only [List.length_append, hL1_len, hF0]
      omega
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with h1 | h2
      · exact hL1_rel p h1
      · exact hLt_rel p h2
    · rw [List.map_append, List.prod_append, hLt_prod, mul_one]
      exact hprod1

end OMA.P_mo_144220

theorem OMA.solution : type_of% @OMA.S_mo_144220.main :=
  OMA.P_mo_144220.main_proof

