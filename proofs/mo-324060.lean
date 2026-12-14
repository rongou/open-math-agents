import OMAStatements.S_mo_324060

open OMA.S_mo_324060

namespace OMA.P_mo_324060

abbrev A5 : Type := alternatingGroup (Fin 5)

def u : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    decide⟩

def v : A5 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 5) ≠ 4)]
    decide⟩

lemma u_ne_one : u ≠ 1 := by
  intro h
  have h0 : u.1 0 = (1 : A5).1 0 := congr_arg (fun x : A5 => x.1 0) h
  revert h0
  decide

lemma v_ne_one : v ≠ 1 := by
  intro h
  have h0 : v.1 0 = (1 : A5).1 0 := congr_arg (fun x : A5 => x.1 0) h
  revert h0
  decide

lemma uv2_ne_one : u * v ^ 2 ≠ 1 := by
  intro h
  have h1 : (u * v ^ 2).1 1 = (1 : A5).1 1 := congr_arg (fun x : A5 => x.1 1) h
  revert h1
  decide

lemma u_pow_three : u ^ 3 = 1 := by
  ext i
  fin_cases i <;> decide

lemma v_pow_five : v ^ 5 = 1 := by
  ext i
  fin_cases i <;> decide

lemma uv2_pow_two : (u * v ^ 2) ^ 2 = 1 := by
  ext i
  fin_cases i <;> decide

lemma uv_ne_vu : u * v ≠ v * u := by
  intro h
  have h2 : (u * v).1 2 = (v * u).1 2 := congr_arg (fun x : A5 => x.1 2) h
  revert h2
  decide

lemma comm_vu_ne_one : v * u * v⁻¹ * u⁻¹ ≠ 1 := by
  intro h
  apply uv_ne_vu
  have h1 : v * u * v⁻¹ = u := eq_of_mul_inv_eq_one h
  have h2 : v * u = u * v := eq_mul_of_mul_inv_eq h1
  exact h2.symm

lemma closure_uv_eq_top : Subgroup.closure ({u, v} : Set A5) = ⊤ := by
  set H : Subgroup A5 := Subgroup.closure ({u, v} : Set A5)
  have hu : u ∈ H := Subgroup.subset_closure (by simp)
  have hv : v ∈ H := Subgroup.subset_closure (by simp)
  have huv2 : u * v ^ 2 ∈ H := H.mul_mem hu (H.pow_mem hv 2)
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord_u : orderOf (⟨u, hu⟩ : H) = 3 := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_prime u_pow_three u_ne_one
  have hord_v : orderOf (⟨v, hv⟩ : H) = 5 := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_prime v_pow_five v_ne_one
  have hord_uv2 : orderOf (⟨u * v ^ 2, huv2⟩ : H) = 2 := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_prime uv2_pow_two uv2_ne_one
  have hd2 : 2 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨u * v ^ 2, huv2⟩ : H)
    rwa [hord_uv2] at h
  have hd3 : 3 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨u, hu⟩ : H)
    rwa [hord_u] at h
  have hd5 : 5 ∣ Nat.card H := by
    have h := orderOf_dvd_natCard (⟨v, hv⟩ : H)
    rwa [hord_v] at h
  have hd6 : 6 ∣ Nat.card H := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd2 hd3)
  have hd30 : 30 ∣ Nat.card H := (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hd6 hd5)
  have hcardA5 : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hmul : Nat.card H * H.index = 60 := by
    rw [H.card_mul_index, hcardA5]
  rcases hd30 with ⟨k, hk⟩
  have hk_mul : 30 * (k * H.index) = 60 := by
    rw [← mul_assoc, ← hk, hmul]
  have hprod : k * H.index = 2 := by omega
  have hidx_pos : 0 < H.index := by
    rcases Nat.eq_zero_or_pos H.index with h0 | hp
    · rw [h0, mul_zero] at hprod; omega
    · exact hp
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · rw [h0, zero_mul] at hprod; omega
    · exact hp
  have hidx_le : H.index ≤ 2 := by nlinarith
  have hidx_eq : H.index = 1 ∨ H.index = 2 := by omega
  rcases hidx_eq with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · have hnorm : H.Normal := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hnorm with hbot | htop
    · exfalso
      rw [hbot] at hu
      exact u_ne_one (Subgroup.mem_bot.mp hu)
    · exfalso
      rw [Subgroup.index_eq_one.mpr htop] at h2
      omega

lemma exists_not_comm_A5 {a : A5} (ha : a ≠ 1) : ∃ c : A5, a * c * a⁻¹ * c⁻¹ ≠ 1 := by
  have hcent : Subgroup.center A5 = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center A5) inferInstance with h | h
    · exact h
    · exfalso
      have hu : u ∈ Subgroup.center A5 := h.symm ▸ Subgroup.mem_top u
      exact uv_ne_vu ((Subgroup.mem_center_iff.mp hu v).symm)
  have hna : a ∉ Subgroup.center A5 := by
    rw [hcent, Subgroup.mem_bot]
    exact ha
  rw [Subgroup.mem_center_iff] at hna
  push Not at hna
  rcases hna with ⟨c, hc⟩
  refine ⟨c, fun h => hc ?_⟩
  have h1 : a * c * a⁻¹ = c := eq_of_mul_inv_eq_one h
  exact (eq_mul_of_mul_inv_eq h1).symm

def B : Subgroup (ℤ → A5) where
  carrier := { f | {i : ℤ | f i ≠ 1}.Finite }
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  inv_mem' {f} hf := by
    simpa [Set.mem_setOf_eq] using hf

def single (i : ℤ) (a : A5) : B :=
  ⟨fun j => if j = i then a else 1, by
    refine (Set.finite_singleton i).subset fun j hj => ?_
    by_contra h
    exact hj (if_neg h)⟩

@[simp]
lemma single_apply (i j : ℤ) (a : A5) : (single i a).1 j = if j = i then a else 1 := rfl

lemma single_one (i : ℤ) : single i 1 = 1 := by
  ext j
  simp

lemma single_mul (i : ℤ) (a b : A5) : single i (a * b) = single i a * single i b := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma single_inv (i : ℤ) (a : A5) : single i a⁻¹ = (single i a)⁻¹ := by
  ext j
  by_cases h : j = i <;> simp [h]

lemma single_comm {i j : ℤ} (hij : i ≠ j) (a b : A5) :
    single i a * single j b = single j b * single i a := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [hij.symm]
    · simp [hki, hkj]

def shiftFun (k : ℤ) (f : B) : B :=
  ⟨fun i => f.1 (i - k), by
    have hsub : {i : ℤ | f.1 (i - k) ≠ 1} ⊆ (fun j => j + k) '' {j : ℤ | f.1 j ≠ 1} := by
      intro i hi
      exact ⟨i - k, hi, sub_add_cancel i k⟩
    exact (f.2.image (fun j => j + k)).subset hsub⟩

@[simp]
lemma shiftFun_apply (k : ℤ) (f : B) (i : ℤ) : (shiftFun k f).1 i = f.1 (i - k) := rfl

def shiftAut (k : Multiplicative ℤ) : MulAut B where
  toFun := shiftFun (Multiplicative.toAdd k)
  invFun := shiftFun (-Multiplicative.toAdd k)
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  map_mul' f g := by ext i; rfl

def shift : Multiplicative ℤ →* MulAut B where
  toFun := shiftAut
  map_one' := by ext f i; simp [shiftAut]
  map_mul' k1 k2 := by
    ext f i
    simp [shiftAut, sub_sub, add_comm]

lemma shift_single (k : Multiplicative ℤ) (i : ℤ) (a : A5) :
    shift k (single i a) = single (i + Multiplicative.toAdd k) a := by
  ext j
  simp only [shift, MonoidHom.coe_mk, OneHom.coe_mk, shiftAut, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    shiftFun_apply, single_apply]
  have hiff : j - Multiplicative.toAdd k = i ↔ j = i + Multiplicative.toAdd k := sub_eq_iff_eq_add
  simp [hiff]

abbrev G : Type := B ⋊[shift] Multiplicative ℤ

def t : G := SemidirectProduct.inr (Multiplicative.ofAdd 1)

def inc (i : ℤ) (a : A5) : G := SemidirectProduct.inl (single i a)

lemma inc_one (i : ℤ) : inc i 1 = 1 := by
  simp [inc, single_one]

lemma inc_mul (i : ℤ) (a b : A5) : inc i (a * b) = inc i a * inc i b := by
  simp [inc, single_mul]

lemma inc_inv (i : ℤ) (a : A5) : inc i a⁻¹ = (inc i a)⁻¹ := by
  simp [inc, single_inv]

lemma inc_comm {i j : ℤ} (hij : i ≠ j) (a b : A5) :
    inc i a * inc j b = inc j b * inc i a := by
  simp only [inc, ← map_mul, single_comm hij]

lemma t_zpow (n : ℤ) : t ^ n = SemidirectProduct.inr (Multiplicative.ofAdd n) := by
  simp only [t, ← map_zpow]
  congr 1
  rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

lemma conj_inc (g : G) (i : ℤ) (a : A5) :
    g * inc i a * g⁻¹ =
      inc (i + Multiplicative.toAdd g.right)
        (g.left.1 (i + Multiplicative.toAdd g.right) * a *
          (g.left.1 (i + Multiplicative.toAdd g.right))⁻¹) := by
  ext j
  · simp only [inc, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
      mul_one, shift_single]
    have hsimp : shift g.right (shift g.right⁻¹ g.left⁻¹) = g.left⁻¹ := by
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [hsimp]
    by_cases h : j = i + Multiplicative.toAdd g.right
    · subst h
      simp [Subgroup.coe_mul, Subgroup.coe_inv]
    · simp [h, Subgroup.coe_mul, Subgroup.coe_inv]
  · simp [inc]

lemma t_zpow_conj_inc (n i : ℤ) (a : A5) :
    t ^ n * inc i a * (t ^ n)⁻¹ = inc (i + n) a := by
  rw [conj_inc, t_zpow]
  simp

lemma inl_conj_inc (f : B) (i : ℤ) (a : A5) :
    SemidirectProduct.inl f * inc i a * (SemidirectProduct.inl f)⁻¹ =
      inc i (f.1 i * a * (f.1 i)⁻¹) := by
  rw [conj_inc]
  simp

lemma inl_mem_of_inc_mem {H : Subgroup G} (hinc : ∀ i a, inc i a ∈ H) :
    ∀ f : B, SemidirectProduct.inl f ∈ H := by
  have hmain : ∀ s : Finset ℤ, ∀ f : B, {i : ℤ | f.1 i ≠ 1} ⊆ (s : Set ℤ) →
      SemidirectProduct.inl f ∈ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      have hf1 : f = 1 := Subtype.ext (funext fun i => by
        by_contra hne
        have := hf hne
        simp at this)
      rw [hf1, map_one]
      exact H.one_mem
    | @insert i s hi ih =>
      intro f hf
      let g : B := (single i (f.1 i))⁻¹ * f
      have hg : {j : ℤ | g.1 j ≠ 1} ⊆ (s : Set ℤ) := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          exfalso
          apply hj
          simp [g, Subgroup.coe_mul, Subgroup.coe_inv]
        · have hfj : f.1 j ≠ 1 := by
            intro h
            apply hj
            simp [g, hji, h, Subgroup.coe_mul, Subgroup.coe_inv]
          have hmem := hf hfj
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hmem
          exact hmem.resolve_left hji
      have hgm : SemidirectProduct.inl g ∈ H := ih g hg
      have hfg : f = single i (f.1 i) * g := by
        simp [g]
      rw [hfg, map_mul]
      exact H.mul_mem (hinc i (f.1 i)) hgm
  intro f
  have hf : {i : ℤ | f.1 i ≠ 1}.Finite := f.2
  exact hmain hf.toFinset f (fun i hi => by rw [Finset.mem_coe, hf.mem_toFinset]; exact hi)

lemma G_two_gen : ∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤ := by
  let x : G := SemidirectProduct.inl (single 0 u * single 1 v)
  refine ⟨x, t, ?_⟩
  set H : Subgroup G := Subgroup.closure ({x, t} : Set G)
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have ht : t ∈ H := Subgroup.subset_closure (by simp)
  have htxt : t * x * t⁻¹ = SemidirectProduct.inl (single 1 u * single 2 v) := by
    have h1 : x = inc 0 u * inc 1 v := by simp [x, inc, map_mul]
    rw [h1]
    have h2 : t * (inc 0 u * inc 1 v) * t⁻¹ =
        (t * inc 0 u * t⁻¹) * (t * inc 1 v * t⁻¹) := by group
    rw [h2]
    have ht1 : t = t ^ (1 : ℤ) := (zpow_one t).symm
    rw [ht1, t_zpow_conj_inc, t_zpow_conj_inc]
    simp [inc, map_mul]
  have htx_mem : SemidirectProduct.inl (single 1 u * single 2 v) ∈ H := by
    rw [← htxt]
    exact H.mul_mem (H.mul_mem ht hx) (H.inv_mem ht)
  let K : Subgroup A5 :=
    { carrier := {a : A5 | inc 1 a ∈ H}
      one_mem' := by simp [inc_one, H.one_mem]
      mul_mem' := fun ha hb => by simpa [inc_mul] using H.mul_mem ha hb
      inv_mem' := fun ha => by simpa [inc_inv] using H.inv_mem ha }
  have hcomm_mem : v * u * v⁻¹ * u⁻¹ ∈ K := by
    change inc 1 (v * u * v⁻¹ * u⁻¹) ∈ H
    have hcalc : x * SemidirectProduct.inl (single 1 u * single 2 v) * x⁻¹ *
        (SemidirectProduct.inl (single 1 u * single 2 v))⁻¹ = inc 1 (v * u * v⁻¹ * u⁻¹) := by
      ext j
      · simp only [x, inc, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, SemidirectProduct.inv_left, SemidirectProduct.mul_right,
          mul_one, map_one, MulAut.one_apply, inv_one]
        by_cases h0 : j = 0
        · subst h0; simp [Subgroup.coe_mul]
        · by_cases h1 : j = 1
          · subst h1; simp [Subgroup.coe_mul]
          · by_cases h2 : j = 2
            · subst h2; simp [Subgroup.coe_mul]
            · simp [h0, h1, h2, Subgroup.coe_mul]
      · simp [x, inc]
    rw [← hcalc]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx htx_mem) (H.inv_mem hx)) (H.inv_mem htx_mem)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcomm_mem
    exact comm_vu_ne_one (Subgroup.mem_bot.mp hcomm_mem)
  let NK : Subgroup A5 :=
    { carrier := {g : A5 | ∀ a : A5, a ∈ K ↔ g * a * g⁻¹ ∈ K}
      one_mem' := by simp
      mul_mem' := fun {g1 g2} h1 h2 a => by
        rw [h2 a, h1 (g2 * a * g2⁻¹)]
        have : g1 * (g2 * a * g2⁻¹) * g1⁻¹ = (g1 * g2) * a * (g1 * g2)⁻¹ := by group
        rw [this]
      inv_mem' := fun {g} hg a => by
        have h1 := hg (g⁻¹ * a * (g⁻¹)⁻¹)
        have h2 : g * (g⁻¹ * a * (g⁻¹)⁻¹) * g⁻¹ = a := by group
        rw [h2] at h1
        exact h1.symm }
  have hu_norm : u ∈ NK := by
    intro a
    constructor
    · intro ha
      have hconj := inl_conj_inc (single 1 u * single 2 v) 1 a
      have hval : (single 1 u * single 2 v).1 1 = u := by simp [Subgroup.coe_mul]
      rw [hval] at hconj
      change inc 1 (u * a * u⁻¹) ∈ H
      rw [← hconj]
      exact H.mul_mem (H.mul_mem htx_mem ha) (H.inv_mem htx_mem)
    · intro ha
      have hconj := inl_conj_inc (single 1 u * single 2 v)⁻¹ 1 (u * a * u⁻¹)
      have hval : ((single 1 u * single 2 v)⁻¹).1 1 = u⁻¹ := by
        simp [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hval] at hconj
      have ha' : u⁻¹ * (u * a * u⁻¹) * (u⁻¹)⁻¹ = a := by group
      rw [ha'] at hconj
      change inc 1 a ∈ H
      rw [← hconj, map_inv, inv_inv]
      exact H.mul_mem (H.mul_mem (H.inv_mem htx_mem) ha) htx_mem
  have hv_norm : v ∈ NK := by
    intro a
    constructor
    · intro ha
      have hconj := inl_conj_inc (single 0 u * single 1 v) 1 a
      have hval : (single 0 u * single 1 v).1 1 = v := by simp [Subgroup.coe_mul]
      rw [hval] at hconj
      change inc 1 (v * a * v⁻¹) ∈ H
      rw [← hconj]
      exact H.mul_mem (H.mul_mem hx ha) (H.inv_mem hx)
    · intro ha
      have hconj := inl_conj_inc (single 0 u * single 1 v)⁻¹ 1 (v * a * v⁻¹)
      have hval : ((single 0 u * single 1 v)⁻¹).1 1 = v⁻¹ := by
        simp [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [hval] at hconj
      have ha' : v⁻¹ * (v * a * v⁻¹) * (v⁻¹)⁻¹ = a := by group
      rw [ha'] at hconj
      change inc 1 a ∈ H
      rw [← hconj, map_inv, inv_inv]
      exact H.mul_mem (H.mul_mem (H.inv_mem hx) ha) hx
  have hNK_top : NK = ⊤ := by
    rw [eq_top_iff, ← closure_uv_eq_top, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact hu_norm
    · exact hv_norm
  have hK_norm : K.Normal := by
    constructor
    intro a ha g
    have hg : g ∈ NK := hNK_top.symm ▸ Subgroup.mem_top g
    exact (hg a).mp ha
  have hK_top : K = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK_norm).resolve_left hK_ne_bot
  have hinc : ∀ i a, inc i a ∈ H := by
    intro i a
    have h1 : inc 1 a ∈ H := by
      change a ∈ K
      rw [hK_top]
      exact Subgroup.mem_top a
    have hconj := t_zpow_conj_inc (i - 1) 1 a
    have hi : 1 + (i - 1) = i := by omega
    rw [hi] at hconj
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (H.zpow_mem ht (i - 1)) h1) (H.inv_mem (H.zpow_mem ht (i - 1)))
  have hinl : ∀ f : B, SemidirectProduct.inl f ∈ H := inl_mem_of_inc_mem hinc
  rw [eq_top_iff]
  intro g _
  have hg : g = SemidirectProduct.inl g.left * t ^ (Multiplicative.toAdd g.right) := by
    ext j
    · simp [t_zpow]
    · simp [t_zpow]
  rw [hg]
  exact H.mul_mem (hinl g.left) (H.zpow_mem ht (Multiplicative.toAdd g.right))

lemma G_normal_contains_inl {N : Subgroup G} [hNnorm : N.Normal] (hN : N ≠ ⊥) :
    ∀ f : B, SemidirectProduct.inl f ∈ N := by
  have hex : ∃ g ∈ N, g ≠ 1 := by
    by_contra h
    push Not at h
    apply hN
    rw [eq_bot_iff]
    exact h
  rcases hex with ⟨g, hgN, hg1⟩
  have hex_inl : ∃ f : B, f ≠ 1 ∧ SemidirectProduct.inl f ∈ N := by
    by_cases hr : g.right = 1
    · refine ⟨g.left, ?_, ?_⟩
      · intro hf1
        apply hg1
        exact SemidirectProduct.ext hf1 hr
      · have hgeq : SemidirectProduct.inl g.left = g := by
          ext j
          · rfl
          · exact hr.symm
        rw [hgeq]
        exact hgN
    · let g' : G := g * inc 0 u * g⁻¹ * (inc 0 u)⁻¹
      have hg'N : g' ∈ N := by
        have h1 : g * inc 0 u * g⁻¹ * (inc 0 u)⁻¹ = g * (inc 0 u * g⁻¹ * (inc 0 u)⁻¹) := by group
        rw [show g' = g * (inc 0 u * g⁻¹ * (inc 0 u)⁻¹) from h1]
        exact N.mul_mem hgN (hNnorm.conj_mem g⁻¹ (N.inv_mem hgN) (inc 0 u))
      have hg'r : g'.right = 1 := by simp [g', inc]
      refine ⟨g'.left, ?_, ?_⟩
      · intro hf1
        have hne0 : Multiplicative.toAdd g.right ≠ 0 := by
          intro h0
          apply hr
          simpa using congr_arg Multiplicative.ofAdd h0
        have hval := congr_arg (fun x : B => x.1 (Multiplicative.toAdd g.right)) hf1
        have hg'eq : g' = inc (0 + Multiplicative.toAdd g.right)
            (g.left.1 (0 + Multiplicative.toAdd g.right) * u *
              (g.left.1 (0 + Multiplicative.toAdd g.right))⁻¹) * (inc 0 u)⁻¹ := by
          simp only [g', conj_inc]
        rw [hg'eq] at hval
        simp only [inc, zero_add, ← map_inv, ← map_mul, SemidirectProduct.left_inl,
          Subgroup.coe_mul, Subgroup.coe_inv, single_apply, Pi.mul_apply, Pi.inv_apply,
          if_neg hne0, inv_one, mul_one, Subgroup.coe_one, Pi.one_apply] at hval
        have hu1 : u = 1 := by
          have h2 := congr_arg (fun z : A5 => (g.left.1 (Multiplicative.toAdd g.right))⁻¹ * z *
            g.left.1 (Multiplicative.toAdd g.right)) hval
          simpa [mul_assoc] using h2
        exact u_ne_one hu1
      · have hgeq : SemidirectProduct.inl g'.left = g' := by
          ext j
          · rfl
          · exact hg'r.symm
        rw [hgeq]
        exact hg'N
  rcases hex_inl with ⟨f, hf1, hfN⟩
  have hexi : ∃ i : ℤ, f.1 i ≠ 1 := by
    by_contra h
    push Not at h
    apply hf1
    exact Subtype.ext (funext h)
  rcases hexi with ⟨i0, hi0⟩
  rcases exists_not_comm_A5 hi0 with ⟨c, hc⟩
  let K : Subgroup A5 :=
    { carrier := {a : A5 | inc i0 a ∈ N}
      one_mem' := by simp [inc_one, N.one_mem]
      mul_mem' := fun ha hb => by simpa [inc_mul] using N.mul_mem ha hb
      inv_mem' := fun ha => by simpa [inc_inv] using N.inv_mem ha }
  have hK_norm : K.Normal := by
    constructor
    intro a ha d
    change inc i0 (d * a * d⁻¹) ∈ N
    have hconj : inc i0 d * inc i0 a * (inc i0 d)⁻¹ = inc i0 (d * a * d⁻¹) := by
      simp [inc_mul, inc_inv]
    rw [← hconj]
    exact hNnorm.conj_mem (inc i0 a) ha (inc i0 d)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have hmem : f.1 i0 * c * (f.1 i0)⁻¹ * c⁻¹ ∈ K := by
      change inc i0 (f.1 i0 * c * (f.1 i0)⁻¹ * c⁻¹) ∈ N
      have hcalc : SemidirectProduct.inl f * inc i0 c * (SemidirectProduct.inl f)⁻¹ *
          (inc i0 c)⁻¹ = inc i0 (f.1 i0 * c * (f.1 i0)⁻¹ * c⁻¹) := by
        rw [inl_conj_inc, ← inc_inv, ← inc_mul]
      rw [← hcalc]
      have h1 : SemidirectProduct.inl f * inc i0 c * (SemidirectProduct.inl f)⁻¹ * (inc i0 c)⁻¹ =
          SemidirectProduct.inl f * (inc i0 c * (SemidirectProduct.inl f)⁻¹ * (inc i0 c)⁻¹) := by
        group
      rw [h1]
      exact N.mul_mem hfN (hNnorm.conj_mem _ (N.inv_mem hfN) (inc i0 c))
    rw [hbot] at hmem
    exact hc (Subgroup.mem_bot.mp hmem)
  have hK_top : K = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K hK_norm).resolve_left hK_ne_bot
  have hinc : ∀ i a, inc i a ∈ N := by
    intro i a
    have h0 : inc i0 a ∈ N := by
      change a ∈ K
      rw [hK_top]
      exact Subgroup.mem_top a
    have hconj := t_zpow_conj_inc (i - i0) i0 a
    have hi : i0 + (i - i0) = i := by omega
    rw [hi] at hconj
    rw [← hconj]
    exact hNnorm.conj_mem (inc i0 a) h0 (t ^ (i - i0))
  exact inl_mem_of_inc_mem hinc

lemma G_quotient_cyclic (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : IsCyclic (G ⧸ N) := by
  refine ⟨QuotientGroup.mk t, fun q => ?_⟩
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  refine ⟨Multiplicative.toAdd g.right, ?_⟩
  dsimp only
  change QuotientGroup.mk' N t ^ Multiplicative.toAdd g.right = QuotientGroup.mk' N g
  rw [← map_zpow]
  symm
  change QuotientGroup.mk g = QuotientGroup.mk (t ^ Multiplicative.toAdd g.right)
  rw [QuotientGroup.eq]
  have hdiv2 : g⁻¹ * t ^ Multiplicative.toAdd g.right =
      SemidirectProduct.inl (shift g.right⁻¹ g.left⁻¹) := by
    ext j
    · simp [t_zpow]
    · simp [t_zpow]
  rw [hdiv2]
  exact G_normal_contains_inl hN _

lemma G_not_three_halves :
    ¬ (∀ a : G, a ≠ 1 → ∃ b : G, Subgroup.closure ({a, b} : Set G) = ⊤) := by
  intro h32
  have ha_ne : inc 0 u ≠ 1 := by
    intro h
    have h0 := congr_arg (fun g : G => g.left.1 0) h
    simp [inc] at h0
    exact u_ne_one h0
  rcases h32 (inc 0 u) ha_ne with ⟨b, hb⟩
  have hbr : b.right ≠ 1 := by
    intro hr1
    have hle : Subgroup.closure ({inc 0 u, b} : Set G) ≤ SemidirectProduct.rightHom.ker := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · simp [inc]
      · simp [hr1]
    have ht_mem : t ∈ SemidirectProduct.rightHom.ker := hle (hb.symm ▸ Subgroup.mem_top t)
    simp [t] at ht_mem
  have hbr_add : Multiplicative.toAdd b.right ≠ 0 := by
    intro h0
    apply hbr
    simpa using congr_arg Multiplicative.ofAdd h0
  let S : Set G := Set.range (fun n : ℤ => b ^ n * inc 0 u * (b ^ n)⁻¹)
  let H0 : Subgroup G := Subgroup.closure S
  have ha_H0 : inc 0 u ∈ H0 :=
    Subgroup.subset_closure ⟨0, by simp⟩
  have hH0_ne_bot : H0 ≠ ⊥ := by
    intro hbot
    rw [hbot] at ha_H0
    exact ha_ne (Subgroup.mem_bot.mp ha_H0)
  let NH0 : Subgroup G :=
    { carrier := {g : G | ∀ x : G, x ∈ H0 ↔ g * x * g⁻¹ ∈ H0}
      one_mem' := by simp
      mul_mem' := fun {g1 g2} h1 h2 x => by
        rw [h2 x, h1 (g2 * x * g2⁻¹)]
        have : g1 * (g2 * x * g2⁻¹) * g1⁻¹ = (g1 * g2) * x * (g1 * g2)⁻¹ := by group
        rw [this]
      inv_mem' := fun {g} hg x => by
        have h1 := hg (g⁻¹ * x * (g⁻¹)⁻¹)
        have h2 : g * (g⁻¹ * x * (g⁻¹)⁻¹) * g⁻¹ = x := by group
        rw [h2] at h1
        exact h1.symm }
  have ha_norm : inc 0 u ∈ NH0 := by
    intro x
    constructor
    · intro hx
      exact H0.mul_mem (H0.mul_mem ha_H0 hx) (H0.inv_mem ha_H0)
    · intro hx
      have heq : x = (inc 0 u)⁻¹ * (inc 0 u * x * (inc 0 u)⁻¹) * inc 0 u := by group
      rw [heq]
      exact H0.mul_mem (H0.mul_mem (H0.inv_mem ha_H0) hx) ha_H0
  have hb_norm : b ∈ NH0 := by
    intro x
    have hconj_fwd : ∀ y ∈ H0, b * y * b⁻¹ ∈ H0 := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨n, rfl⟩
        have heq : b * (b ^ n * inc 0 u * (b ^ n)⁻¹) * b⁻¹ =
            b ^ (n + 1) * inc 0 u * (b ^ (n + 1))⁻¹ := by
          rw [zpow_add_one, mul_inv_rev]
          group
        rw [heq]
        exact Subgroup.subset_closure ⟨n + 1, rfl⟩
      | one => simp [H0.one_mem]
      | mul y1 y2 _ _ ih1 ih2 =>
        have heq : b * (y1 * y2) * b⁻¹ = (b * y1 * b⁻¹) * (b * y2 * b⁻¹) := by group
        rw [heq]
        exact H0.mul_mem ih1 ih2
      | inv y _ ih =>
        have heq : b * y⁻¹ * b⁻¹ = (b * y * b⁻¹)⁻¹ := by group
        rw [heq]
        exact H0.inv_mem ih
    have hconj_bwd : ∀ y ∈ H0, b⁻¹ * y * b ∈ H0 := by
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨n, rfl⟩
        have heq : b⁻¹ * (b ^ n * inc 0 u * (b ^ n)⁻¹) * b =
            b ^ (n - 1) * inc 0 u * (b ^ (n - 1))⁻¹ := by
          rw [zpow_sub_one, mul_inv_rev]
          group
        rw [heq]
        exact Subgroup.subset_closure ⟨n - 1, rfl⟩
      | one => simp [H0.one_mem]
      | mul y1 y2 _ _ ih1 ih2 =>
        have heq : b⁻¹ * (y1 * y2) * b = (b⁻¹ * y1 * b) * (b⁻¹ * y2 * b) := by group
        rw [heq]
        exact H0.mul_mem ih1 ih2
      | inv y _ ih =>
        have heq : b⁻¹ * y⁻¹ * b = (b⁻¹ * y * b)⁻¹ := by group
        rw [heq]
        exact H0.inv_mem ih
    constructor
    · exact hconj_fwd x
    · intro hx
      have heq : x = b⁻¹ * (b * x * b⁻¹) * b := by group
      rw [heq]
      exact hconj_bwd _ hx
  have hNH0_top : NH0 = ⊤ := by
    rw [eq_top_iff, ← hb, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact ha_norm
    · exact hb_norm
  have hH0_norm : H0.Normal := by
    constructor
    intro x hx g
    have hg : g ∈ NH0 := hNH0_top.symm ▸ Subgroup.mem_top g
    exact (hg x).mp hx
  have hcomm_gen : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    by_cases hnm : n = m
    · subst hnm; rfl
    · dsimp only
      rw [conj_inc, conj_inc]
      have hidx : 0 + Multiplicative.toAdd (b ^ n).right ≠
          0 + Multiplicative.toAdd (b ^ m).right := by
        have hright : ∀ k : ℤ, Multiplicative.toAdd (b ^ k).right =
            k * Multiplicative.toAdd b.right := by
          intro k
          have h1 : (b ^ k).right = b.right ^ k :=
            map_zpow (SemidirectProduct.rightHom : G →* Multiplicative ℤ) b k
          rw [h1, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
        rw [zero_add, zero_add, hright n, hright m]
        intro heq
        exact hnm (mul_right_cancel₀ hbr_add heq)
      exact inc_comm hidx _ _
  have hH0_comm : ∀ x ∈ H0, ∀ y ∈ H0, x * y = y * x := by
    have hleft : ∀ x ∈ S, ∀ y ∈ H0, x * y = y * x := by
      intro x hx y hy
      induction hy using Subgroup.closure_induction with
      | mem z hz => exact hcomm_gen x hx z hz
      | one => simp
      | mul y1 y2 _ _ ih1 ih2 =>
        calc x * (y1 * y2) = (x * y1) * y2 := (mul_assoc _ _ _).symm
          _ = (y1 * x) * y2 := by rw [ih1]
          _ = y1 * (x * y2) := mul_assoc _ _ _
          _ = y1 * (y2 * x) := by rw [ih2]
          _ = (y1 * y2) * x := (mul_assoc _ _ _).symm
      | inv y _ ih =>
        have h1 : x * y⁻¹ = y⁻¹ * x := by
          calc x * y⁻¹ = y⁻¹ * (y * x) * y⁻¹ := by group
            _ = y⁻¹ * (x * y) * y⁻¹ := by rw [ih]
            _ = y⁻¹ * x := by group
        exact h1
    intro x hx y hy
    induction hx using Subgroup.closure_induction with
    | mem z hz => exact hleft z hz y hy
    | one => simp
    | mul x1 x2 _ _ ih1 ih2 =>
      calc (x1 * x2) * y = x1 * (x2 * y) := mul_assoc _ _ _
        _ = x1 * (y * x2) := by rw [ih2]
        _ = (x1 * y) * x2 := (mul_assoc _ _ _).symm
        _ = (y * x1) * x2 := by rw [ih1]
        _ = y * (x1 * x2) := mul_assoc _ _ _
    | inv x _ ih =>
      calc x⁻¹ * y = x⁻¹ * (y * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * y) * x⁻¹ := by rw [ih]
        _ = y * x⁻¹ := by group
  have hu_H0 : inc 0 u ∈ H0 := G_normal_contains_inl hH0_ne_bot (single 0 u)
  have hv_H0 : inc 0 v ∈ H0 := G_normal_contains_inl hH0_ne_bot (single 0 v)
  have hcomm_uv : inc 0 u * inc 0 v = inc 0 v * inc 0 u := hH0_comm _ hu_H0 _ hv_H0
  have h0 := congr_arg (fun g : G => g.left.1 0) hcomm_uv
  simp [inc, Subgroup.coe_mul] at h0
  exact uv_ne_vu h0

end OMA.P_mo_324060

theorem OMA.solution : type_of% @OMA.S_mo_324060.main := by
  intro hall
  have hiff := hall OMA.P_mo_324060.G OMA.P_mo_324060.G_two_gen
  exact OMA.P_mo_324060.G_not_three_halves (hiff.mpr OMA.P_mo_324060.G_quotient_cyclic)
