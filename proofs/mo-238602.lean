import OMAStatements.S_mo_238602

namespace OMA.Mo238602
open Equiv
open scoped BigOperators

abbrev I := Fin 5
abbrev P := Perm I

def aug : (I → ℤ) →+ ℤ where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

abbrev L := aug.ker
abbrev M := Multiplicative L

def act (p : P) (v : L) : L :=
  ⟨fun i => v.val (p.symm i), by
    change (∑ i, v.val (p.symm i)) = 0
    rw [Equiv.sum_comp p.symm v.val]
    exact v.property⟩

def phi : P →* MulAut M where
  toFun p := {
    toFun := fun v => act p v
    invFun := fun v => act p.symm v
    left_inv := by intro v; apply Subtype.ext; funext i; simp [act]
    right_inv := by intro v; apply Subtype.ext; funext i; simp [act]
    map_mul' := by intros; rfl }
  map_one' := by ext v; rfl
  map_mul' p q := by ext v; rfl

abbrev A := SemidirectProduct M P phi
abbrev tl : M →* A := SemidirectProduct.inl
abbrev pr : P →* A := SemidirectProduct.inr

def d (i j : I) : L := ⟨fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0), by
  change (∑ k : I, ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0))) = 0
  simp [Finset.sum_sub_distrib]⟩

lemma act_d (p : P) (i j : I) : act p (d i j) = d (p i) (p j) := by
  apply Subtype.ext
  funext k
  simp [act, d, Equiv.symm_apply_eq]

abbrev T (u : L) : A := tl (Multiplicative.ofAdd u)

lemma conj_tl (p : P) (v : L) : pr p * T v * (pr p)⁻¹ = T (act p v) := by
  apply mul_inv_eq_of_eq_mul
  apply SemidirectProduct.ext
  · change (0 : L) + act p v = act p v + act 1 0
    simp [show act 1 0 = 0 by rfl]
  · change p * 1 = 1 * p
    simp

lemma pair_mul (u : L) (p : P) : T u * pr p = ⟨Multiplicative.ofAdd u, p⟩ := by
  apply SemidirectProduct.ext
  · change u + act 1 0 = u
    simp [show act 1 0 = 0 by rfl]
  · change 1 * p = p
    simp

abbrev t : P := Equiv.swap 3 4
abbrev x : P := Equiv.swap 0 1
abbrev v : L := d 0 2
abbrev w : L := d 1 2
abbrev aa : A := T (w + w)
abbrev bb : A := T v * pr t

lemma tv : act t v = v := by rw [act_d]; rfl
lemma tw : act t w = w := by rw [act_d]; rfl
lemma t_sq : t ^ 2 = 1 := by simp [t, pow_two]

lemma commute_pr_tl (u : L) (hu : act t u = u) : Commute (T u) (pr t) := by
  have h := conj_tl t u
  rw [hu, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

lemma rel : pr x * aa * (pr x)⁻¹ = bb ^ 2 := by
  have h : act x w = v := by rw [act_d]; rfl
  rw [conj_tl, (commute_pr_tl v tv).mul_pow, ← pr.map_pow, t_sq, map_one, mul_one, ← tl.map_pow, pow_two]
  congr 1
  change act x w + act x w = v + v
  rw [h]

abbrev C := Multiplicative (ℤ × ℤ)

def em : C →* A where
  toFun z := aa ^ z.toAdd.1 * bb ^ z.toAdd.2
  map_one' := by change aa ^ (0 : ℤ) * bb ^ (0 : ℤ) = 1; simp
  map_mul' z y := by
    have hab : Commute aa bb :=
      ((Commute.all (Multiplicative.ofAdd (w+w)) (Multiplicative.ofAdd v)).map tl).mul_right
        (commute_pr_tl (w+w) (by change act t w + act t w = w + w; rw [tw]))
    change aa ^ (z.toAdd.1 + y.toAdd.1) * bb ^ (z.toAdd.2 + y.toAdd.2) = _
    rw [zpow_add, zpow_add]
    exact ((hab.symm.zpow_zpow _ _).mul_mul_mul_comm _ _).symm

lemma em_formula (z : C) : em z = ⟨Multiplicative.ofAdd (z.toAdd.1 • (w+w) + z.toAdd.2 • v), t ^ z.toAdd.2⟩ := by
  change aa ^ z.toAdd.1 * (T v * pr t) ^ z.toAdd.2 = _
  rw [(commute_pr_tl v tv).mul_zpow, ← mul_assoc, ← tl.map_zpow, ← tl.map_zpow, ← tl.map_mul, ← pr.map_zpow]
  exact pair_mul _ _

lemma em_inj : Function.Injective em := by
  intro z y h
  rw [em_formula, em_formula] at h
  have h0 := congrArg (fun a : A => a.left.toAdd.val 0) h
  have h1 := congrArg (fun a : A => a.left.toAdd.val 1) h
  change z.toAdd.1 * (0 + 0) + z.toAdd.2 * 1 = y.toAdd.1 * (0 + 0) + y.toAdd.2 * 1 at h0
  change z.toAdd.1 * (1 + 1) + z.toAdd.2 * 0 = y.toAdd.1 * (1 + 1) + y.toAdd.2 * 0 at h1
  change z.toAdd = y.toAdd
  exact Prod.ext (by omega) (by omega)

lemma em_not_surj : ¬ Function.Surjective em := by
  intro h
  obtain ⟨z, hz⟩ := h (pr x)
  rw [em_formula] at hz
  have hx := congrArg (fun a : A => a.right 0) hz
  change (t ^ z.toAdd.2) 0 = 1 at hx
  have hst : ∀ n : ℤ, (t ^ n) 0 = 0 := by
    let S : Subgroup P := MulAction.stabilizer P (0 : I)
    exact fun n => S.zpow_mem (show t ∈ S from rfl) n
  rw [hst] at hx
  exact (by decide : (0 : I) ≠ 1) hx

lemma sum_d (u : L) : (∑ i : I, u.val i • d i 0) = u := by
  apply Subtype.ext
  funext k
  have hu : (∑ i : I, u.val i) = 0 := u.property
  have hs (f : I → L) : (∑ i : I, f i).val k = ∑ i : I, (f i).val k := by
    let F : L →+ ℤ := {toFun := fun z => z.val k, map_zero' := rfl, map_add' := fun _ _ => rfl}
    exact map_sum F f Finset.univ
  rw [hs]
  change (∑ i : I, u.val i * ((if k = i then 1 else 0) - (if k = 0 then 1 else 0))) = _
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, zero_mul, sub_zero]
  simp

lemma trans_mem (S : Subgroup A) (h : ∀ i : I, T (d i 0) ∈ S) (u : L) : T u ∈ S := by
  let D : AddSubgroup L := (S.comap tl).toAddSubgroup
  change u ∈ D
  rw [← sum_d u]
  exact D.sum_mem (fun i _ => D.zsmul_mem (h i) _)

lemma fgA : Group.FG A := by
  let S : Set A := Set.range (fun i : I => T (d i 0)) ∪ Set.range pr
  apply Group.fg_iff.mpr
  refine ⟨S, ?_, (Set.finite_range _).union (Set.finite_range _)⟩
  apply top_unique
  rintro ⟨l, p⟩ _
  change (⟨Multiplicative.ofAdd l.toAdd, p⟩ : A) ∈ Subgroup.closure S
  rw [← pair_mul]
  exact (Subgroup.closure S).mul_mem (trans_mem _ (fun i => Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) _)
    (Subgroup.subset_closure (Or.inr ⟨p, rfl⟩))

lemma conj_order {G : Type*} [Group G] (a b : G) : orderOf (a * b * a⁻¹) = orderOf b :=
  (MulAut.conj a).orderOf_eq b

lemma ord_rel {G : Type*} [Group G] (g : A →* G) : orderOf (g aa) = orderOf (g bb ^ 2) := by
  have hr := congrArg g rel
  rw [g.map_pow, g.map_mul, g.map_mul, g.map_inv] at hr
  rw [← hr, conj_order]

lemma odd_order {G : Type*} [Group G] [Finite G] (g k : A →* G)
    (h : g aa = k bb) (h' : k aa = g bb) : orderOf (g bb) % 2 = 1 := by
  have hn := ord_rel k
  have hm := ord_rel g
  rw [h', orderOf_pow] at hn
  rw [h, orderOf_pow] at hm
  by_contra he
  have hz : orderOf (g bb) % 2 = 0 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec, hz, Nat.gcd_zero_left] at hm
  have hle := Nat.div_le_self (orderOf (k bb)) ((orderOf (k bb)).gcd 2)
  have hp := orderOf_pos (g bb)
  omega

lemma pair_perm (i j : I) (h : i ≠ j) : ∃ p : P, p 3 = i ∧ p 4 = j := by
  let q : P := Equiv.swap 3 i
  have hq : q 3 = i := Equiv.swap_apply_left _ _
  have hk : q 4 ≠ i := by rw [← hq]; exact q.injective.ne (by decide)
  refine ⟨Equiv.swap (q 4) j * q, ?_, ?_⟩
  · change Equiv.swap (q 4) j (q 3) = i
    rw [hq, Equiv.swap_apply_of_ne_of_ne hk.symm h]
  · exact Equiv.swap_apply_left _ _

lemma map_conj_tl {G : Type*} [Group G] (g : A →* G) (p : P) (u : L) :
    g (pr p) * g (T u) * (g (pr p))⁻¹ = g (T (act p u)) := by
  rw [← g.map_inv, ← g.map_mul, ← g.map_mul, conj_tl]

lemma kills_factor {G : Type*} [Group G] [Finite G] (g : A →* G)
    (h : orderOf (g bb) % 2 = 1) (y : A) : g y = 1 := by
  let n := orderOf (g bb)
  have hn : (pr t)^n = pr t := by
    have hsq : (pr t)^2 = 1 := by rw [← pr.map_pow, t_sq, map_one]
    calc
      (pr t)^n = (pr t)^(n % 2 + 2 * (n / 2)) := by rw [Nat.mod_add_div]
      _ = pr t := by rw [pow_add, pow_mul, hsq, one_pow, mul_one, h, pow_one]
  have hb := pow_orderOf_eq_one (g bb)
  rw [← g.map_pow, (commute_pr_tl v tv).mul_pow, hn, g.map_mul, g.map_pow] at hb
  have ht : g (pr t) = ((g (T v))^n)⁻¹ := eq_inv_of_mul_eq_one_right hb
  have hcom (u : L) : Commute (g (pr t)) (g (T u)) := by
    rw [ht]
    exact (((Commute.all (Multiplicative.ofAdd v) (Multiplicative.ofAdd u)).map tl).map g).pow_left n |>.inv_left
  have h34 : g (T (d 3 4)) = 1 := by
    have hh := map_conj_tl g t (d 3 0)
    rw [(hcom (d 3 0)).eq, mul_assoc, mul_inv_cancel, mul_one, act_d] at hh
    change g (T (d 3 0)) = g (T (d 4 0)) at hh
    have hd : d 3 4 + d 4 0 = d 3 0 := by
      apply Subtype.ext
      funext i
      change ((if i = 3 then (1 : ℤ) else 0) - (if i = 4 then 1 else 0)) +
        ((if i = 4 then 1 else 0) - (if i = 0 then 1 else 0)) = _
      change _ = (if i = 3 then 1 else 0) - (if i = 0 then 1 else 0)
      ring
    have hd' : T (d 3 4) * T (d 4 0) = T (d 3 0) := (tl.map_mul _ _).symm.trans (congrArg T hd)
    rw [← hd', g.map_mul] at hh
    exact mul_right_cancel (hh.trans (one_mul _).symm)
  have hall (i j : I) : g (T (d i j)) = 1 := by
    by_cases hij : i = j
    · subst j
      have hd : d i i = 0 := by apply Subtype.ext; funext a; simp [d]
      rw [hd]; exact (g.comp tl).map_one
    · obtain ⟨p, hp, hq⟩ := pair_perm i j hij
      have hh := map_conj_tl g p (d 3 4)
      rw [h34, mul_one, mul_inv_cancel, act_d, hp, hq] at hh
      exact hh.symm
  have htrans (u : L) : g (T u) = 1 := trans_mem g.ker (fun i => hall i 0) u
  have ht' : g (pr t) = 1 := by rw [ht, htrans, one_pow, inv_one]
  have hs (p : P) : g (pr p) = 1 := by
    let f := g.comp pr
    change p ∈ f.ker
    have hk : Subgroup.closure {s : P | s.IsSwap} ≤ f.ker := by
      rw [Subgroup.closure_le]
      rintro s ⟨i, j, hij, rfl⟩
      obtain ⟨q, hq, hq'⟩ := pair_perm i j hij
      have hc : q * t * q⁻¹ = Equiv.swap i j := by
        rw [← hq, ← hq']
        exact Equiv.symm_trans_swap_trans 3 4 q
      change f (Equiv.swap i j) = 1
      rw [← hc, f.map_mul, f.map_mul, f.map_inv]
      change g (pr q) * g (pr t) * (g (pr q))⁻¹ = 1
      rw [ht', mul_one, mul_inv_cancel]
    exact hk (mem_closure_isSwap'.mpr (Set.toFinite _))
  obtain ⟨l, p⟩ := y
  change g (⟨Multiplicative.ofAdd l.toAdd, p⟩ : A) = 1
  rw [← pair_mul, g.map_mul, htrans, hs, mul_one]

abbrev FA (_ : Fin 2) := A
instance : ∀ i, Group (FA i) := fun _ => inferInstanceAs (Group A)

def swapC : C ≃* C where
  toEquiv := Equiv.prodComm ℤ ℤ
  map_mul' := by intros; rfl

def lf (i : Fin 2) : C →* FA i :=
  em.comp (if i = 0 then MonoidHom.id _ else swapC.toMonoidHom)

lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

lemma lf_inj (i : Fin 2) : Function.Injective (lf i) := by
  rcases fin_two_cases i with rfl | rfl
  · exact em_inj
  · exact em_inj.comp swapC.injective

lemma lf_range (i : Fin 2) : (lf i).range ≠ ⊤ := by
  intro h
  apply em_not_surj
  intro a
  have ha : a ∈ (lf i).range := h.symm ▸ Subgroup.mem_top a
  obtain ⟨z, hz⟩ := ha
  exact ⟨(if i = 0 then MonoidHom.id _ else swapC.toMonoidHom) z, hz⟩

lemma virt : OMA.S_mo_238602.VirtuallyNilpotent A := by
  let R : A →* P := SemidirectProduct.rightHom
  have h : tl.range = R.ker := by
    ext a
    change (∃ l : M, tl l = a) ↔ R a = 1
    constructor
    · rintro ⟨l, rfl⟩; rfl
    · intro ha
      change a.right = 1 at ha
      refine ⟨a.left, ?_⟩
      apply SemidirectProduct.ext
      · rfl
      · exact ha.symm
  refine ⟨R.ker, inferInstance, ?_⟩
  rw [← h]
  exact Group.nilpotent_of_surjective tl.rangeRestrict tl.rangeRestrict_surjective

lemma trivial_push {K : Type*} [Group K] [Finite K]
    (f : Monoid.PushoutI lf →* K) (y : Monoid.PushoutI lf) : f y = 1 := by
  let g (i : Fin 2) : A →* K := f.comp (Monoid.PushoutI.of (φ := lf) i)
  have heq (z : C) : g 0 (em z) = g 1 (em (swapC z)) := by
    have hh (i : Fin 2) := Monoid.PushoutI.of_apply_eq_base (φ := lf) i z
    exact congrArg f ((hh 0).trans (hh 1).symm)
  have e1 : em (Multiplicative.ofAdd (1, 0)) = aa := by
    change aa ^ (1 : ℤ) * bb ^ (0 : ℤ) = aa
    simp
  have e2 : em (Multiplicative.ofAdd (0, 1)) = bb := by
    change aa ^ (0 : ℤ) * bb ^ (1 : ℤ) = bb
    simp
  have ha : g 0 aa = g 1 bb := by
    have hh : g 0 (em (Multiplicative.ofAdd (1, 0))) =
      g 1 (em (Multiplicative.ofAdd (0, 1))) := heq _
    rwa [e1, e2] at hh
  have hb : g 1 aa = g 0 bb := by
    have hh : g 0 (em (Multiplicative.ofAdd (0, 1))) =
      g 1 (em (Multiplicative.ofAdd (1, 0))) := heq _
    rw [e2, e1] at hh
    exact hh.symm
  have hg (i : Fin 2) (z : A) : g i z = 1 := by
    rcases fin_two_cases i with rfl | rfl
    · exact kills_factor _ (odd_order _ _ ha hb) z
    · exact kills_factor _ (odd_order _ _ hb ha) z
  induction y using Monoid.PushoutI.induction_on with
  | of i a => exact hg i a
  | base z =>
    rw [← Monoid.PushoutI.of_apply_eq_base (φ := lf) 0]
    exact hg 0 (lf 0 z)
  | mul a b ha hb => rw [map_mul, ha, hb, mul_one]

lemma no_finite_index {G : Type} [Group G]
    (h : ∀ (K : Type) [Group K] [Finite K], ∀ (f : G →* K) (x : G), f x = 1)
    (H : Subgroup G) (hi : H.FiniteIndex) : H = ⊤ := by
  let := hi
  have hh := h (G ⧸ H.normalCore) (QuotientGroup.mk' H.normalCore)
  apply top_unique
  intro g _
  apply H.normalCore_le
  rw [← QuotientGroup.ker_mk' H.normalCore]
  exact hh g

end OMA.Mo238602

open OMA.Mo238602

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238602.main) := by
  intro h
  obtain ⟨H, hi, hidx⟩ := h FA C lf lf_inj lf_range (fun _ => fgA) (fun _ => virt)
  have ht := no_finite_index (fun _ _ _ => trivial_push) H hi
  simp [ht] at hidx
