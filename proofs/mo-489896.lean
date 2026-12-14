import OMAStatements.S_mo_489896

namespace OMA.P_mo_489896

private lemma addEquiv_quot_bot {M : Type} [AddCommGroup M] [Module ℤ M]
    (S : Submodule ℤ M) (hS : S = ⊥) : Nonempty ((M ⧸ S) ≃+ M) := by
  subst hS
  refine ⟨{
    toFun := Submodule.liftQ ⊥ LinearMap.id (by simp)
    invFun := Submodule.Quotient.mk
    left_inv := fun q => Submodule.Quotient.induction_on ⊥ q fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun x y => map_add _ x y
  }⟩

private lemma addEquiv_quot_top {M : Type} [AddCommGroup M] [Module ℤ M]
    (S : Submodule ℤ M) (hS : S = ⊤) : Nonempty ((M ⧸ S) ≃+ PUnit) := by
  subst hS
  refine ⟨{
    toFun := fun _ => PUnit.unit
    invFun := fun _ => 0
    left_inv := fun q => Submodule.Quotient.induction_on ⊤ q fun _ => by
      symm
      rw [Submodule.Quotient.mk_eq_zero]
      trivial
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  }⟩

private lemma sum_fin_eq_range {m : ℕ} (f : ℕ → ℤ) :
    ∑ i : Fin m, f i.1 = ∑ i ∈ Finset.range m, f i := by
  refine Finset.sum_bij (fun i _ => i.1) (fun i _ => Finset.mem_range.mpr i.2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm n 2, pow_mul]
  norm_num

private lemma part1 (k : ℕ) :
    let C : ℕ → Type := fun n => ℤ ⧸ LinearMap.range
      ((1 - (-1 : ℤ) ^ n) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    let b : ∀ n : ℕ, C (n + 1) →ₗ[ℤ] C n := fun n =>
      Submodule.liftQ _
        ((Submodule.mkQ _).comp ((if Even (n + 1) then (1 : ℤ) else 0) • LinearMap.id))
        (by
          intro x hx
          rcases hx with ⟨y, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.smul_apply,
            LinearMap.id_apply, Submodule.mkQ_apply]
          rw [Submodule.Quotient.mk_eq_zero]
          by_cases h : Even (n + 1)
          · rcases h with ⟨m, hm⟩
            refine ⟨0, ?_⟩
            have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
              rw [hm, ← two_mul, pow_mul]
              norm_num
            simp [hpow]
          · refine ⟨0, ?_⟩
            simp [h])
    Nonempty ((LinearMap.ker (b (2 * k)) ⧸
      (LinearMap.range (b (2 * k + 1))).comap (LinearMap.ker (b (2 * k))).subtype) ≃+ PUnit) ∧
    Nonempty ((LinearMap.ker (b (2 * k + 1)) ⧸
      (LinearMap.range (b (2 * k + 2))).comap (LinearMap.ker (b (2 * k + 1))).subtype) ≃+ ℤ) ∧
    Nonempty ((C 0 ⧸ LinearMap.range (b 0)) ≃+ ℤ) := by
  intro C b
  have hodd : ∀ m : ℕ, ¬ Even (2 * m + 1) := by
    intro m ⟨r, hr⟩
    omega
  have hpow_even : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m) = 1 := by
    intro m
    rw [pow_mul]
    norm_num
  have hpow_odd : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m + 1) = -1 := by
    intro m
    rw [pow_succ, hpow_even]
    norm_num
  have hrange_even_bot : ∀ m : ℕ,
      LinearMap.range ((1 - (-1 : ℤ) ^ (2 * m)) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) = ⊥ := by
    intro m
    rw [eq_bot_iff]
    rintro x ⟨y, rfl⟩
    simp [hpow_even m]
  have hb_mk : ∀ n (z : ℤ),
      b n (Submodule.Quotient.mk z) =
        Submodule.Quotient.mk ((if Even (n + 1) then (1 : ℤ) else 0) * z) := fun _ _ => rfl
  have hb_odd_zero : ∀ m : ℕ, b (2 * m) = 0 := by
    intro m
    apply LinearMap.ext
    intro q
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    rw [hb_mk]
    simp [hodd m]
  refine ⟨?_, ?_, ?_⟩
  · refine addEquiv_quot_top _ ?_
    rw [eq_top_iff]
    intro x _
    rcases x with ⟨q, _⟩
    change q ∈ LinearMap.range (b (2 * k + 1))
    refine Submodule.Quotient.induction_on _ q fun z => ?_
    refine ⟨Submodule.Quotient.mk z, ?_⟩
    rw [hb_mk]
    have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    simp [hev]
  · have hcomap_bot :
        (LinearMap.range (b (2 * k + 2))).comap (LinearMap.ker (b (2 * k + 1))).subtype = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨x, _⟩ ⟨y, hy⟩
      have hbz : b (2 * k + 2) = 0 := hb_odd_zero (k + 1)
      have hx0 : x = 0 := by
        have : b (2 * k + 2) y = x := hy
        rw [hbz] at this
        exact this.symm
      exact Subtype.ext hx0
    rcases addEquiv_quot_bot _ hcomap_bot with ⟨eq1⟩
    let unmk : C (2 * k + 2) →ₗ[ℤ] ℤ :=
      Submodule.liftQ _ LinearMap.id (by
        intro x hx
        have h2k : 2 * k + 2 = 2 * (k + 1) := by ring
        rw [h2k, hrange_even_bot (k + 1)] at hx
        simpa using hx)
    have hunmk_mk : ∀ z : ℤ, unmk (Submodule.Quotient.mk z) = z := fun _ => rfl
    have hmk_unmk : ∀ q : C (2 * k + 2), Submodule.Quotient.mk (unmk q) = q := fun q =>
      Submodule.Quotient.induction_on _ q fun _ => rfl
    have hker_even : ∀ q : C (2 * k + 2), q ∈ LinearMap.ker (b (2 * k + 1)) →
        ∃ m : ℤ, unmk q = 2 * m := by
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun z hz => ?_) hq
      rw [LinearMap.mem_ker, hb_mk] at hz
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp only [hev, ↓reduceIte, one_mul] at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      simp only [hunmk_mk]
      have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := hpow_odd k
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hpow] at hm
      omega
    have htwo_mem : ∀ m : ℤ,
        (Submodule.Quotient.mk (2 * m) : C (2 * k + 2)) ∈ LinearMap.ker (b (2 * k + 1)) := by
      intro m
      rw [LinearMap.mem_ker, hb_mk]
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp only [hev, ↓reduceIte, one_mul]
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨m, ?_⟩
      have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := hpow_odd k
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, hpow]
      ring
    let eq2 : LinearMap.ker (b (2 * k + 1)) ≃+ ℤ :=
      { toFun := fun x => unmk x.1 / 2
        invFun := fun m => ⟨Submodule.Quotient.mk (2 * m), htwo_mem m⟩
        left_inv := fun ⟨q, hq⟩ => by
          obtain ⟨m, hm⟩ := hker_even q hq
          apply Subtype.ext
          change Submodule.Quotient.mk (2 * (unmk q / 2)) = q
          rw [hm, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0), ← hm, hmk_unmk]
        right_inv := fun m => by
          change unmk (Submodule.Quotient.mk (2 * m)) / 2 = m
          rw [hunmk_mk, Int.mul_ediv_cancel_left m (by norm_num : (2 : ℤ) ≠ 0)]
        map_add' := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ => by
          obtain ⟨m₁, hm₁⟩ := hker_even q₁ hq₁
          obtain ⟨m₂, hm₂⟩ := hker_even q₂ hq₂
          change unmk (q₁ + q₂) / 2 = unmk q₁ / 2 + unmk q₂ / 2
          rw [map_add, hm₁, hm₂]
          omega }
    exact ⟨eq1.trans eq2⟩
  · have hrb0 : LinearMap.range (b 0) = ⊥ := by
      rw [hb_odd_zero 0]
      exact LinearMap.range_zero
    rcases addEquiv_quot_bot _ hrb0 with ⟨eq1⟩
    rcases addEquiv_quot_bot _ (hrange_even_bot 0) with ⟨eq2⟩
    exact ⟨eq1.trans eq2⟩

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ (n * n) = (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) * (m + m) = 2 * (2 * m * m) := by ring
    have h2 : m + m = 2 * m := by ring
    rw [h1, h2, pow_mul, pow_mul]
    norm_num
  · have h1 : (2 * m + 1) * (2 * m + 1) = 2 * (2 * m * m + 2 * m) + 1 := by ring
    rw [h1, pow_succ, pow_succ, pow_mul, pow_mul]
    norm_num

private lemma sum_alt_range (k : ℕ) :
    ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i = if Even k then 0 else 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have he1 : Even (r + r) := ⟨r, rfl⟩
      have ho2 : ¬ Even (r + r + 1) := by rintro ⟨s, hs⟩; omega
      have hp : (-1 : ℤ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      simp [he1, ho2, hp]
    · have ho1 : ¬ Even (2 * r + 1) := by rintro ⟨s, hs⟩; omega
      have he2 : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
      have hp : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      simp [ho1, he2, hp]

private lemma mod_add_n_inj (n a b : ℕ) (ha : a < n + 1) (hb : b < n + 1)
    (h : (a + n) % (n + 1) = (b + n) % (n + 1)) : a = b := by
  have h1 : (a + n) % (n + 1) = if a = 0 then n else a - 1 := by
    cases a with
    | zero => simp [Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    | succ a' =>
      have : a' + 1 + n = a' + (n + 1) := by omega
      simp [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a' < n + 1)]
  have h2 : (b + n) % (n + 1) = if b = 0 then n else b - 1 := by
    cases b with
    | zero => simp [Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
    | succ b' =>
      have : b' + 1 + n = b' + (n + 1) := by omega
      simp [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : b' < n + 1)]
  rw [h1, h2] at h
  split_ifs at h <;> omega

private lemma part2 :
    let tW1 : ∀ n : ℕ, (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) := fun n =>
      { toFun := fun x j => (-1 : ℤ) ^ n * x ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
        map_add' := fun x y => by funext j; simp [mul_add]
        map_smul' := fun r x => by funext j; simp [mul_left_comm] }
    let CW1 : ℕ → Type := fun n => (Fin (n + 1) → ℤ) ⧸ LinearMap.range (LinearMap.id - tW1 n)
    let bW1Raw : ∀ n : ℕ, (Fin (n + 2) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) := fun n =>
      { toFun := fun x j =>
          (∑ i : Fin (n + 2),
            ((-1 : ℤ) ^ i.1 *
              (if i.1 < j.1 + 1 then
                (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
               else 0) +
             (-1 : ℤ) ^ i.1 *
              (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
          (-1 : ℤ) ^ (n + 1) *
            (if j.1 = 0 then x ⟨0, Nat.succ_pos _⟩ + x ⟨n + 1, Nat.lt_succ_self _⟩
             else x ⟨j.1, by omega⟩)
        map_add' := fun x y => by
          funext j
          simp only [Pi.add_apply]
          have hsum :
              (∑ i : Fin (n + 2),
                ((-1 : ℤ) ^ i.1 *
                  (if i.1 < j.1 + 1 then
                    (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ + y ⟨j.1 + 1, h⟩ else 0)
                   else 0) +
                 (-1 : ℤ) ^ i.1 *
                  (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ + y ⟨j.1, by omega⟩ else 0))) =
              (∑ i : Fin (n + 2),
                ((-1 : ℤ) ^ i.1 *
                  (if i.1 < j.1 + 1 then
                    (if h : j.1 + 1 < n + 2 then x ⟨j.1 + 1, h⟩ else 0)
                   else 0) +
                 (-1 : ℤ) ^ i.1 *
                  (if j.1 ≤ i.1 ∧ i.1 < n + 1 then x ⟨j.1, by omega⟩ else 0))) +
              (∑ i : Fin (n + 2),
                ((-1 : ℤ) ^ i.1 *
                  (if i.1 < j.1 + 1 then
                    (if h : j.1 + 1 < n + 2 then y ⟨j.1 + 1, h⟩ else 0)
                   else 0) +
                 (-1 : ℤ) ^ i.1 *
                  (if j.1 ≤ i.1 ∧ i.1 < n + 1 then y ⟨j.1, by omega⟩ else 0))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          rw [hsum]
          split_ifs <;> ring
        map_smul' := fun r x => by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> ring
          · split_ifs <;> ring }
    ∃ bW1 : ∀ n : ℕ, CW1 (n + 1) →ₗ[ℤ] CW1 n,
      (∀ n x, bW1 n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (bW1Raw n x)) ∧
      (∀ n x, bW1 n (bW1 (n + 1) x) = 0) ∧
      Nonempty ((CW1 0 ⧸ LinearMap.range (bW1 0)) ≃+ ℤ) ∧
      (∀ n : ℕ, Subsingleton (LinearMap.ker (bW1 n) ⧸
        (LinearMap.range (bW1 (n + 1))).comap (LinearMap.ker (bW1 n)).subtype)) := by
  intro tW1 CW1 bW1Raw
  let ψ : ∀ n : ℕ, (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ := fun n =>
    { toFun := fun x => ∑ j : Fin (n + 1), (-1 : ℤ) ^ (n * j.1) * x j
      map_add' := fun x y => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have hψ_tW1 : ∀ n x, ψ n (tW1 n x) = ψ n x := by
    intro n x
    simp only [ψ, tW1, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_bij (fun j _ => ⟨(j.1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact Fin.ext (mod_add_n_inj n j₁.1 j₂.1 j₁.2 j₂.2 (congrArg Fin.val h))
    · intro k _
      refine ⟨⟨(k.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have hk := k.2
      have hmod : ((k.1 + 1) % (n + 1) + n) % (n + 1) = k.1 := by
        rw [Nat.mod_add_mod]
        have : k.1 + 1 + n = k.1 + (n + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      exact hmod
    · intro j _
      rw [← mul_assoc]
      congr 1
      cases hj : j.1 with
      | zero =>
        simp [neg_one_pow_mul_self]
      | succ r =>
        have hr : r < n := by have := j.2; omega
        have hm : (r + 1 + n) % (n + 1) = r := by
          have : r + 1 + n = r + (n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hm]
        rw [mul_add, pow_add, mul_one, mul_assoc, ← pow_two, neg_one_pow_sq, mul_one]
  have hker_ψ : ∀ n : ℕ, LinearMap.ker (ψ n) = LinearMap.range (LinearMap.id - tW1 n) := by
    intro n
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      let y' : Fin (n + 1) → ℤ := fun j =>
        ∑ r ∈ Finset.range (j.1 + 1),
          (-1 : ℤ) ^ (n * (j.1 - r)) * (if h : r < n + 1 then x ⟨r, h⟩ else 0)
      refine ⟨y', ?_⟩
      funext j
      simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, tW1, LinearMap.coe_mk,
        AddHom.coe_mk]
      cases hj : j.1 with
      | zero =>
        have hmod : (0 + n) % (n + 1) = n := by
          rw [zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
        have hj0 : j = ⟨0, Nat.succ_pos n⟩ := Fin.ext hj
        have hy0 : y' j = x j := by
          simp [y', hj0]
        have hyn : (-1 : ℤ) ^ n * y' ⟨n, Nat.lt_succ_self n⟩ = ψ n x := by
          simp only [y', ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          rw [← sum_fin_eq_range (m := n + 1) (fun r => (-1 : ℤ) ^ n *
            ((-1 : ℤ) ^ (n * (n - r)) * (if h : r < n + 1 then x ⟨r, h⟩ else 0)))]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [r.2, ↓reduceDIte, ← mul_assoc]
          congr 1
          have hle : r.1 ≤ n := Nat.lt_succ_iff.mp r.2
          have h1 : (-1 : ℤ) ^ (n * (n - r.1)) * (-1 : ℤ) ^ (n * r.1) = (-1 : ℤ) ^ (n * n) := by
            rw [← pow_add, ← mul_add, Nat.sub_add_cancel hle]
          have h2 : (-1 : ℤ) ^ (n * (n - r.1)) = (-1 : ℤ) ^ (n * n) * (-1 : ℤ) ^ (n * r.1) := by
            calc (-1 : ℤ) ^ (n * (n - r.1))
                = (-1 : ℤ) ^ (n * (n - r.1)) * ((-1 : ℤ) ^ (n * r.1) * (-1 : ℤ) ^ (n * r.1)) := by
                  rw [← pow_two, neg_one_pow_sq, mul_one]
              _ = ((-1 : ℤ) ^ (n * (n - r.1)) * (-1 : ℤ) ^ (n * r.1)) * (-1 : ℤ) ^ (n * r.1) := by
                  ring
              _ = (-1 : ℤ) ^ (n * n) * (-1 : ℤ) ^ (n * r.1) := by rw [h1]
          rw [h2, neg_one_pow_mul_self, ← mul_assoc, ← pow_two, neg_one_pow_sq, one_mul]
        have hidx : (⟨(0 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
            ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hmod
        rw [hidx, hy0, hyn, hx, sub_zero]
      | succ k =>
        have hk : k < n := by have := j.2; omega
        have hmod : (k + 1 + n) % (n + 1) = k := by
          have : k + 1 + n = k + (n + 1) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hidx : (⟨(k + 1 + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
            ⟨k, by omega⟩ := Fin.ext hmod
        rw [hidx]
        have hyj : y' j =
            ∑ r ∈ Finset.range (k + 2),
              (-1 : ℤ) ^ (n * (k + 1 - r)) * (if h : r < n + 1 then x ⟨r, h⟩ else 0) := by
          simp only [y', hj]
        have hyk : y' ⟨k, by omega⟩ =
            ∑ r ∈ Finset.range (k + 1),
              (-1 : ℤ) ^ (n * (k - r)) * (if h : r < n + 1 then x ⟨r, h⟩ else 0) := rfl
        rw [hyj, hyk, Finset.sum_range_succ _ (k + 1), Finset.mul_sum]
        have hmatch :
            ∑ r ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ (n * (k + 1 - r)) * (if h : r < n + 1 then x ⟨r, h⟩ else 0) =
              ∑ r ∈ Finset.range (k + 1),
                (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n * (k - r)) *
                  (if h : r < n + 1 then x ⟨r, h⟩ else 0)) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : k + 1 - r = (k - r) + 1 := by omega
          rw [hsub, mul_add, pow_add, mul_one]
          ring
        rw [hmatch, add_sub_cancel_left]
        have hjlt : k + 1 < n + 1 := by rw [← hj]; exact j.2
        have hjeq : (⟨k + 1, hjlt⟩ : Fin (n + 1)) = j := Fin.ext hj.symm
        simp [hjlt, hjeq]
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hψ_tW1, sub_self]
  have hψ_bW1Raw : ∀ n x, ψ n (bW1Raw n x) = (if Even (n + 1) then (1 : ℤ) else 0) * ψ (n + 1) x := by
    intro n x
    have hcoeff_b : ∀ k : Fin (n + 2),
        ψ n (bW1Raw n (Pi.single k 1)) =
          (if Even (n + 1) then (1 : ℤ) else 0) * (-1 : ℤ) ^ ((n + 1) * k.1) := by
      intro k
      simp only [ψ, bW1Raw, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ j : Fin (n + 1),
          (∑ i : Fin (n + 2),
            ((-1 : ℤ) ^ i.1 *
              (if i.1 < j.1 + 1 then
                (if h : j.1 + 1 < n + 2 then (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1 + 1, h⟩ else 0)
               else 0) +
             (-1 : ℤ) ^ i.1 *
              (if j.1 ≤ i.1 ∧ i.1 < n + 1 then
                (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, by omega⟩
               else 0))) +
          (-1 : ℤ) ^ (n + 1) *
            (if j.1 = 0 then
              (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨0, Nat.succ_pos _⟩ +
              (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨n + 1, Nat.lt_succ_self _⟩
             else (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, by omega⟩) =
          (if j.1 + 1 = k.1 then ∑ i ∈ Finset.range (j.1 + 1), (-1 : ℤ) ^ i else 0) +
          (if j.1 = k.1 then (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i) -
            (∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i) else 0) +
          (if j.1 = 0 ∧ k.1 = n + 1 then (-1 : ℤ) ^ (n + 1) else 0) := by
        intro j
        rw [Finset.sum_add_distrib]
        have h1 :
            (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 *
              (if i.1 < j.1 + 1 then
                (if h : j.1 + 1 < n + 2 then (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1 + 1, h⟩ else 0)
               else 0)) =
            if j.1 + 1 = k.1 then ∑ i ∈ Finset.range (j.1 + 1), (-1 : ℤ) ^ i else 0 := by
          have hjlt : j.1 + 1 < n + 2 := by have := j.2; omega
          by_cases hjk : j.1 + 1 = k.1
          · have hfeq : (⟨j.1 + 1, hjlt⟩ : Fin (n + 2)) = k := Fin.ext hjk
            have hpt : (if h : j.1 + 1 < n + 2 then
                (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1 + 1, h⟩ else 0) = 1 := by
              rw [dif_pos hjlt, hfeq, Pi.single_eq_same]
            simp_rw [hpt]
            rw [if_pos hjk, hjk]
            rw [sum_fin_eq_range (m := n + 2) (fun i => (-1 : ℤ) ^ i * if i < k.1 then (1 : ℤ) else 0)]
            rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt k.2))]
            · refine Finset.sum_congr rfl fun i hi => ?_
              have : i < k.1 := Finset.mem_range.mp hi
              simp [this]
            · intro i _ hi
              have : ¬ i < k.1 := by simpa [Finset.mem_range] using hi
              simp [this]
          · have hfne : (⟨j.1 + 1, hjlt⟩ : Fin (n + 2)) ≠ k := fun h => hjk (congrArg Fin.val h)
            simp [hjlt, hfne, hjk]
        have h2 :
            (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 *
              (if j.1 ≤ i.1 ∧ i.1 < n + 1 then
                (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, by omega⟩
               else 0)) +
            (-1 : ℤ) ^ (n + 1) *
              (if j.1 = 0 then
                (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨0, Nat.succ_pos _⟩ +
                (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨n + 1, Nat.lt_succ_self _⟩
               else (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, by omega⟩) =
            (if j.1 = k.1 then (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i) -
              (∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i) else 0) +
            (if j.1 = 0 ∧ k.1 = n + 1 then (-1 : ℤ) ^ (n + 1) else 0) := by
          have hjlt : j.1 < n + 2 := by have := j.2; omega
          have hsum_tail :
              (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 *
                (if j.1 ≤ i.1 ∧ i.1 < n + 1 then (1 : ℤ) else 0)) + (-1 : ℤ) ^ (n + 1) =
              (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i) - ∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i := by
            rw [sum_fin_eq_range (m := n + 2) (fun i => (-1 : ℤ) ^ i *
              (if j.1 ≤ i ∧ i < n + 1 then (1 : ℤ) else 0))]
            have hsplit : ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i =
                (∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i) +
                (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i *
                  (if j.1 ≤ i ∧ i < n + 1 then (1 : ℤ) else 0)) +
                (-1 : ℤ) ^ (n + 1) := by
              rw [Finset.sum_range_succ (fun i => (-1 : ℤ) ^ i) (n + 1)]
              have h1' : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i =
                  (∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i) +
                  ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i *
                    (if j.1 ≤ i ∧ i < n + 1 then (1 : ℤ) else 0) := by
                rw [Finset.sum_range_succ (fun i => (-1 : ℤ) ^ i *
                  (if j.1 ≤ i ∧ i < n + 1 then (1 : ℤ) else 0)) (n + 1)]
                simp only [lt_self_iff_false, and_false, ↓reduceIte, mul_zero, add_zero]
                have hleft : ∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i =
                    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
                      (if i < j.1 then (1 : ℤ) else 0) := by
                  rw [← Finset.sum_subset (Finset.range_mono (Nat.le_of_lt j.2))]
                  · refine Finset.sum_congr rfl fun i hi => by
                      have : i < j.1 := Finset.mem_range.mp hi
                      simp [this]
                  · intro i _ hi
                    have : ¬ i < j.1 := by simpa [Finset.mem_range] using hi
                    simp [this]
                rw [hleft, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hi' : i < n + 1 := Finset.mem_range.mp hi
                by_cases hij : i < j.1
                · have hnot : ¬ j.1 ≤ i := by omega
                  simp [hij, hnot]
                · have hge : j.1 ≤ i := by omega
                  simp [hij, hge, hi']
              rw [h1']
            omega
          by_cases hjk : j.1 = k.1
          · have hfeq : (⟨j.1, hjlt⟩ : Fin (n + 2)) = k := Fin.ext hjk
            have hk_ne_top : k.1 ≠ n + 1 := by have := j.2; omega
            have h0_top : (⟨n + 1, Nat.lt_succ_self _⟩ : Fin (n + 2)) ≠ k :=
              fun h => hk_ne_top (congrArg Fin.val h).symm
            have hpt1 : (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, hjlt⟩ = 1 := by
              rw [hfeq, Pi.single_eq_same]
            simp_rw [hpt1]
            have hcond : ¬ (j.1 = 0 ∧ k.1 = n + 1) := fun h => hk_ne_top h.2
            rw [if_pos hjk, if_neg hcond, add_zero]
            by_cases hj0 : j.1 = 0
            · have hk0 : (⟨0, Nat.succ_pos _⟩ : Fin (n + 2)) = k := Fin.ext (hj0.symm.trans hjk)
              rw [if_pos hj0, hk0, Pi.single_eq_same, Pi.single_eq_of_ne h0_top, add_zero, mul_one]
              exact hsum_tail
            · rw [if_neg hj0, mul_one]
              exact hsum_tail
          · have hfne : (⟨j.1, hjlt⟩ : Fin (n + 2)) ≠ k := fun h => hjk (congrArg Fin.val h)
            have hsum0 : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 *
                (if j.1 ≤ i.1 ∧ i.1 < n + 1 then
                  (Pi.single k (1 : ℤ) : Fin (n + 2) → ℤ) ⟨j.1, hjlt⟩ else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              simp [hfne]
            rw [hsum0, zero_add, if_neg hjk, zero_add]
            by_cases hj0 : j.1 = 0
            · have h0ne : (⟨0, Nat.succ_pos _⟩ : Fin (n + 2)) ≠ k :=
                fun h => hjk (hj0.trans (congrArg Fin.val h))
              rw [if_pos hj0, Pi.single_eq_of_ne h0ne, zero_add]
              by_cases hktop : k.1 = n + 1
              · have hteq : (⟨n + 1, Nat.lt_succ_self _⟩ : Fin (n + 2)) = k := Fin.ext hktop.symm
                rw [hteq, Pi.single_eq_same, mul_one, if_pos ⟨hj0, hktop⟩]
              · have htne : (⟨n + 1, Nat.lt_succ_self _⟩ : Fin (n + 2)) ≠ k :=
                  fun h => hktop (congrArg Fin.val h).symm
                rw [Pi.single_eq_of_ne htne, mul_zero, if_neg (by intro h; exact hktop h.2)]
            · rw [if_neg hj0, Pi.single_eq_of_ne hfne, mul_zero, if_neg (by intro h; exact hj0 h.1)]
        rw [add_assoc, h1, h2, add_assoc]
      simp_rw [hterm]
      simp only [mul_add, Finset.sum_add_distrib]
      have hA :
          (∑ j : Fin (n + 1), (-1 : ℤ) ^ (n * j.1) *
            (if j.1 + 1 = k.1 then ∑ i ∈ Finset.range (j.1 + 1), (-1 : ℤ) ^ i else 0)) =
          if 0 < k.1 then (-1 : ℤ) ^ (n * (k.1 - 1)) * (if Even k.1 then 0 else 1) else 0 := by
        by_cases hk0 : 0 < k.1
        · let j0 : Fin (n + 1) := ⟨k.1 - 1, by have := k.2; omega⟩
          rw [Finset.sum_eq_single j0]
          · have h1 : j0.1 + 1 = k.1 := by simp [j0]; omega
            simp only [h1, ↓reduceIte, hk0, sum_alt_range, j0]
          · intro j _ hj
            have hne : j.1 + 1 ≠ k.1 := by
              intro heq
              apply hj
              apply Fin.ext
              simp [j0]; omega
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hk0, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.1 + 1 ≠ k.1 := by omega
          simp [hne]
      have hB :
          (∑ j : Fin (n + 1), (-1 : ℤ) ^ (n * j.1) *
            (if j.1 = k.1 then (∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i) -
              (∑ i ∈ Finset.range j.1, (-1 : ℤ) ^ i) else 0)) =
          if k.1 < n + 1 then (-1 : ℤ) ^ (n * k.1) *
            ((if Even (n + 2) then (0 : ℤ) else 1) - (if Even k.1 then 0 else 1)) else 0 := by
        by_cases hkn : k.1 < n + 1
        · let j0 : Fin (n + 1) := ⟨k.1, hkn⟩
          rw [Finset.sum_eq_single j0]
          · simp only [j0, ↓reduceIte, hkn, sum_alt_range]
          · intro j _ hj
            have hne : j.1 ≠ k.1 := fun heq => hj (Fin.ext heq)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkn, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : j.1 ≠ k.1 := by have := j.2; omega
          simp [hne]
      have hC :
          (∑ j : Fin (n + 1), (-1 : ℤ) ^ (n * j.1) *
            (if j.1 = 0 ∧ k.1 = n + 1 then (-1 : ℤ) ^ (n + 1) else 0)) =
          if k.1 = n + 1 then (-1 : ℤ) ^ (n + 1) else 0 := by
        by_cases hkt : k.1 = n + 1
        · rw [Finset.sum_eq_single (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))]
          · simp [hkt]
          · intro j _ hj
            have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hkt, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ => ?_
          simp
      rw [hA, hB, hC]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hn_odd : ¬ Even (r + r + 1) := by rintro ⟨s, hs⟩; omega
        have hn2_even : Even (r + r + 2) := ⟨r + 1, by ring⟩
        have hp_n : ∀ m : ℕ, (-1 : ℤ) ^ ((r + r) * m) = 1 := by
          intro m
          rw [← two_mul, mul_assoc, pow_mul]; norm_num
        have hp_n1 : (-1 : ℤ) ^ (r + r + 1) = -1 := by
          rw [pow_succ, ← two_mul, pow_mul]; norm_num
        simp only [hn_odd, hn2_even, ↓reduceIte, zero_mul, hp_n, one_mul, hp_n1]
        by_cases hk0 : 0 < k.1
        · by_cases hkn : k.1 < r + r + 1
          · have hkt : k.1 ≠ r + r + 1 := by omega
            simp [hk0, hkn, hkt]
          · have hkt : k.1 = r + r + 1 := by have := k.2; omega
            rw [if_pos hk0, if_neg hkn, if_pos hkt, hkt, if_neg hn_odd]
            ring
        · have hkn : k.1 < r + r + 1 := by omega
          have hkt : k.1 ≠ r + r + 1 := by omega
          have hke : Even k.1 := by
            have : k.1 = 0 := by omega
            rw [this]; exact ⟨0, rfl⟩
          simp [hk0, hkn, hkt, hke]
      · have hn_even : Even (2 * r + 1 + 1) := ⟨r + 1, by ring⟩
        have hn2_odd : ¬ Even (2 * r + 1 + 2) := by rintro ⟨s, hs⟩; omega
        have hp_n1 : (-1 : ℤ) ^ (2 * r + 1 + 1) = 1 := by
          have : 2 * r + 1 + 1 = 2 * (r + 1) := by ring
          rw [this, pow_mul]; norm_num
        have hp_n1k : (-1 : ℤ) ^ ((2 * r + 1 + 1) * k.1) = 1 := by
          rw [pow_mul, hp_n1, one_pow]
        simp only [hn_even, hn2_odd, ↓reduceIte, one_mul, hp_n1, hp_n1k]
        by_cases hk0 : 0 < k.1
        · by_cases hkn : k.1 < 2 * r + 1 + 1
          · have hkt : k.1 ≠ 2 * r + 1 + 1 := by omega
            simp only [hk0, hkn, hkt, ↓reduceIte, add_zero]
            rcases Nat.even_or_odd k.1 with ⟨s, hs⟩ | ⟨s, hs⟩
            · have hke : Even k.1 := ⟨s, hs⟩
              have hp : (-1 : ℤ) ^ ((2 * r + 1) * k.1) = 1 := by
                rw [hs, ← two_mul, mul_comm (2 * r + 1) (2 * s), mul_assoc, pow_mul]; norm_num
              simp [hke, hp]
            · have hko : ¬ Even k.1 := by rintro ⟨t, ht⟩; omega
              have hp : (-1 : ℤ) ^ ((2 * r + 1) * (k.1 - 1)) = 1 := by
                have hsub : k.1 - 1 = 2 * s := by omega
                rw [hsub, mul_comm (2 * r + 1) (2 * s), mul_assoc, pow_mul]; norm_num
              simp [hko, hp]
          · have hkt : k.1 = 2 * r + 1 + 1 := by have := k.2; omega
            rw [if_pos hk0, if_neg hkn, if_pos hkt, hkt, if_pos hn_even]
            ring
        · have hkn : k.1 < 2 * r + 1 + 1 := by omega
          have hkt : k.1 ≠ 2 * r + 1 + 1 := by omega
          have hk_eq0 : k.1 = 0 := by omega
          have hke : Even k.1 := by rw [hk_eq0]; exact ⟨0, rfl⟩
          rw [if_neg hk0, if_pos hkn, if_neg hkt, if_pos hke, hk_eq0]
          simp
    have hx_eq : x = ∑ k : Fin (n + 2), x k • Pi.single k (1 : ℤ) := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [hx_eq]
    rw [map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, hcoeff_b]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  let bW1 : ∀ n : ℕ, CW1 (n + 1) →ₗ[ℤ] CW1 n := fun n =>
    Submodule.liftQ _ ((Submodule.mkQ _).comp (bW1Raw n)) (by
      intro x hx
      rw [← hker_ψ (n + 1), LinearMap.mem_ker] at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← hker_ψ n, LinearMap.mem_ker, hψ_bW1Raw n x, hx, mul_zero])
  let ψQ : ∀ n : ℕ, CW1 n →ₗ[ℤ] ℤ := fun n =>
    Submodule.liftQ _ (ψ n) (by
      intro x hx
      rw [← hker_ψ n] at hx
      exact hx)
  have hψQ_mk : ∀ n x, ψQ n (Submodule.Quotient.mk x) = ψ n x := fun _ _ => rfl
  have hψQ_inj : ∀ n, Function.Injective (ψQ n) := by
    intro n
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    refine Submodule.Quotient.induction_on _ q (fun x hx => ?_) hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, ← hker_ψ n]
    exact hx
  have hψQ_surj : ∀ n, Function.Surjective (ψQ n) := by
    intro n z
    refine ⟨Submodule.Quotient.mk (Pi.single ⟨0, Nat.succ_pos n⟩ z), ?_⟩
    rw [hψQ_mk]
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hψQ_bW1 : ∀ n q, ψQ n (bW1 n q) = (if Even (n + 1) then (1 : ℤ) else 0) * ψQ (n + 1) q := by
    intro n q
    refine Submodule.Quotient.induction_on _ q fun x => ?_
    change ψ n (bW1Raw n x) = (if Even (n + 1) then (1 : ℤ) else 0) * ψ (n + 1) x
    exact hψ_bW1Raw n x
  refine ⟨bW1, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro n q
    apply hψQ_inj n
    rw [map_zero, hψQ_bW1, hψQ_bW1]
    rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have ho : ¬ Even (n + 1 + 1) := by rintro ⟨s, hs⟩; omega
      simp [ho]
    · have ho : ¬ Even (n + 1) := by rintro ⟨s, hs⟩; omega
      simp [ho]
  · have hb0_zero : bW1 0 = 0 := by
      apply LinearMap.ext
      intro q
      apply hψQ_inj 0
      rw [LinearMap.zero_apply, map_zero, hψQ_bW1]
      have ho : ¬ Even (0 + 1) := by rintro ⟨s, hs⟩; omega
      simp [ho]
    have hrb0 : LinearMap.range (bW1 0) = ⊥ := by
      rw [hb0_zero]; exact LinearMap.range_zero
    rcases addEquiv_quot_bot _ hrb0 with ⟨eq1⟩
    let eq2 : CW1 0 ≃+ ℤ := (LinearEquiv.ofBijective (ψQ 0) ⟨hψQ_inj 0, hψQ_surj 0⟩).toAddEquiv
    exact ⟨eq1.trans eq2⟩
  · intro n
    rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have he : Even (n + 1) := ⟨r, hr⟩
      have hker_bot : LinearMap.ker (bW1 n) = ⊥ := by
        rw [eq_bot_iff]
        intro q hq
        rw [LinearMap.mem_ker] at hq
        apply hψQ_inj (n + 1)
        have h1 := hψQ_bW1 n q
        rw [hq, map_zero, if_pos he, one_mul] at h1
        rw [map_zero]
        exact h1.symm
      refine ⟨fun a b => ?_⟩
      refine Submodule.Quotient.induction_on _ a fun ⟨x, hx⟩ => ?_
      refine Submodule.Quotient.induction_on _ b fun ⟨y, hy⟩ => ?_
      rw [hker_bot] at hx hy
      have hx0 : x = 0 := hx
      have hy0 : y = 0 := hy
      subst hx0; subst hy0
      rfl
    · have he2 : Even (n + 1 + 1) := ⟨r + 1, by omega⟩
      have hrange_top : LinearMap.range (bW1 (n + 1)) = ⊤ := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨p, hp⟩ := hψQ_surj (n + 2) (ψQ (n + 1) q)
        refine ⟨p, ?_⟩
        apply hψQ_inj (n + 1)
        rw [hψQ_bW1, if_pos he2, one_mul, hp]
      refine ⟨fun a b => ?_⟩
      refine Submodule.Quotient.induction_on _ a fun x => ?_
      refine Submodule.Quotient.induction_on _ b fun y => ?_
      rw [Submodule.Quotient.eq]
      change (x.1 - y.1) ∈ LinearMap.range (bW1 (n + 1))
      rw [hrange_top]
      trivial

private lemma part3 :
    let t1 : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
      { toFun := fun x p => -x (p.2, p.1)
        map_add' := fun x y => by funext p; simp only [Pi.add_apply]; ring
        map_smul' := fun r x => by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    let C1 : Type := (Fin 2 × Fin 2 → ℤ) ⧸ LinearMap.range (LinearMap.id - t1)
    let b1 : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
      { toFun := fun x a =>
          (if a = 0 then x (0, 0) - x (0, 0)
           else (x (0, 1) + x (1, 0)) - (x (1, 0) + x (0, 1)))
        map_add' := fun x y => by funext a; simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun r x => by funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    let b2 : (Fin 2 × Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
      { toFun := fun x p =>
          match p with
          | (0, 0) => x (0, 0, 0) - x (0, 0, 0) + x (0, 0, 0)
          | (0, 1) => x (0, 0, 1) - (x (0, 0, 1) + x (0, 1, 0)) + x (0, 1, 0)
          | (1, 0) => (x (0, 1, 0) + x (1, 0, 0)) - x (1, 0, 0) + (x (0, 0, 1) + x (1, 0, 0))
          | (1, 1) => (x (0, 1, 1) + x (1, 0, 1)) - (x (1, 0, 1) + x (1, 1, 0)) +
              (x (0, 1, 1) + x (1, 1, 0))
        map_add' := fun x y => by
          funext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp only [Pi.add_apply] <;> ring
        map_smul' := fun r x => by
          funext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring }
    (∀ x, b1 x = 0) ∧
    Nonempty (((Fin 2 → ℤ) ⧸ LinearMap.range b1) ≃+ (Fin 2 → ℤ)) ∧
    Nonempty ((C1 ⧸ LinearMap.range ((Submodule.mkQ _).comp b2)) ≃+ ZMod 2) := by
  intro t1 C1 b1 b2
  have hb1 : ∀ x, b1 x = 0 := by
    intro x
    funext a
    fin_cases a <;> simp [b1]
    ring
  have hrb1 : LinearMap.range b1 = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    simp [hb1 x]
  refine ⟨hb1, addEquiv_quot_bot _ hrb1, ?_⟩
  let idT : (Fin 2 × Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) := LinearMap.id - t1
  let φ0 : (Fin 2 × Fin 2 → ℤ) →+ ZMod 2 :=
    { toFun := fun x => (x (1, 1) : ZMod 2)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hφ0_t1 : ∀ y : Fin 2 × Fin 2 → ℤ, φ0 (idT y) = 0 := by
    intro y
    change ((y (1, 1) - (-y (1, 1)) : ℤ) : ZMod 2) = 0
    have h2 : y (1, 1) - -y (1, 1) = 2 * y (1, 1) := by ring
    rw [h2, Int.cast_mul, Int.cast_ofNat]
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, zero_mul]
  let φ1 : C1 →+ ZMod 2 :=
    QuotientAddGroup.lift (LinearMap.range (LinearMap.id - t1)).toAddSubgroup φ0 (by
      rintro _ ⟨y, rfl⟩
      exact hφ0_t1 y)
  have hφ1_b2 : ∀ z : Fin 2 × Fin 2 × Fin 2 → ℤ,
      φ1 (((Submodule.mkQ _).comp b2) z) = 0 := by
    intro z
    change φ0 (b2 z) = 0
    have h2 : b2 z (1, 1) = 2 * z (0, 1, 1) := by
      simp only [b2, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    simp only [φ0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h2, Int.cast_mul, Int.cast_ofNat]
    have h20 : (2 : ZMod 2) = 0 := rfl
    rw [h20, zero_mul]
  let S2 : Submodule ℤ C1 := LinearMap.range ((Submodule.mkQ _).comp b2)
  let φ2 : (C1 ⧸ S2) →+ ZMod 2 :=
    QuotientAddGroup.lift S2.toAddSubgroup φ1 (by
      rintro _ ⟨z, rfl⟩
      exact hφ1_b2 z)
  let e11 : Fin 2 × Fin 2 → ℤ := fun p => if p = (1, 1) then 1 else 0
  let g11 : C1 ⧸ S2 := Submodule.Quotient.mk (Submodule.Quotient.mk e11)
  let inv : ZMod 2 → C1 ⧸ S2 := fun a => if a = 0 then 0 else g11
  refine ⟨{
    toFun := φ2
    invFun := inv
    left_inv := fun q => by
      refine Submodule.Quotient.induction_on _ q fun c => ?_
      refine Submodule.Quotient.induction_on _ c fun x => ?_
      change inv (x (1, 1) : ZMod 2) = Submodule.Quotient.mk (Submodule.Quotient.mk x)
      let rem : ℤ := x (1, 1) % 2
      let quot2 : ℤ := x (1, 1) / 2
      have hdiv : x (1, 1) = 2 * quot2 + rem := by omega
      have hrem_cases : rem = 0 ∨ rem = 1 := by omega
      let z : Fin 2 × Fin 2 × Fin 2 → ℤ := fun t =>
        if t = (0, 0, 0) then x (0, 0)
        else if t = (0, 0, 1) then x (1, 0) - x (0, 1)
        else 0
      let y : Fin 2 × Fin 2 → ℤ := fun p =>
        if p = (0, 1) then x (0, 1)
        else if p = (1, 1) then quot2
        else 0
      have hdecomp : x - rem • e11 = idT y + b2 z := by
        funext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;>
          simp [e11, idT, t1, b2, y, z]
        omega
      have hmk_eq : (Submodule.Quotient.mk (Submodule.Quotient.mk x) : C1 ⧸ S2) =
          Submodule.Quotient.mk (Submodule.Quotient.mk (rem • e11)) := by
        symm
        rw [Submodule.Quotient.eq]
        refine ⟨-z, ?_⟩
        change (Submodule.Quotient.mk (b2 (-z)) : C1) =
          Submodule.Quotient.mk (rem • e11) - Submodule.Quotient.mk x
        rw [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
        refine ⟨y, ?_⟩
        change idT y = b2 (-z) - (rem • e11 - x)
        rw [map_neg]
        funext ⟨a, b⟩
        have hpt := congrFun hdecomp (a, b)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
        omega
      rw [hmk_eq]
      have hcast : (x (1, 1) : ZMod 2) = (rem : ZMod 2) := by
        rw [hdiv, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_mul, zero_add]
      rw [hcast]
      rcases hrem_cases with hr0 | hr1
      · simp [hr0, inv]
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rw [hr1]
        simp only [Int.cast_one, one_smul, inv, h10, ↓reduceIte, g11]
    right_inv := fun a => by
      fin_cases a
      · change φ2 (if (0 : ZMod 2) = 0 then 0 else g11) = 0
        simp
      · have h10 : (1 : ZMod 2) ≠ 0 := by decide
        change φ2 (if (1 : ZMod 2) = 0 then 0 else g11) = 1
        rw [if_neg h10]
        change ((e11 (1, 1) : ℤ) : ZMod 2) = 1
        simp [e11]
    map_add' := fun x y => map_add φ2 x y
  }⟩

end OMA.P_mo_489896

theorem OMA.solution : type_of% @OMA.S_mo_489896.main :=
  ⟨OMA.P_mo_489896.part1, OMA.P_mo_489896.part2, OMA.P_mo_489896.part3⟩
