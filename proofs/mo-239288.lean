import OMAStatements.S_mo_239288
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Subgroup.Centralizer

open OMA.S_mo_239288

namespace OMA.P_mo_239288

variable {G : Type} [Group G]

def cj (a x : G) := a * x * a⁻¹

@[simp] lemma cj_one (x : G) : cj 1 x = x := by simp [cj]
lemma cj_mul (a x y : G) : cj a (x*y) = cj a x * cj a y := by unfold cj; group
lemma cj_comp (a b x : G) : cj (a*b) x = cj a (cj b x) := by unfold cj; group
lemma cj_comm (a x : G) (h : a*x=x*a) : cj a x = x := by simp [cj,h,mul_assoc]

lemma wl (a c b : G) : wedge (a*c) b = wedge (cj a c) (cj a b) * wedge a b := by
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := extSquareRels G) (by exact Or.inl ⟨a,c,b,rfl⟩)

lemma wr (a b d : G) : wedge a (b*d) = wedge a b * wedge (cj b a) (cj b d) := by
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := extSquareRels G) (by exact Or.inr (Or.inl ⟨a,b,d,rfl⟩))

@[simp] lemma wd (a : G) : wedge a a = 1 := PresentedGroup.one_of_mem (rels := extSquareRels G) (Or.inr (Or.inr ⟨a,rfl⟩))

@[simp] lemma w1l (b : G) : wedge 1 b = 1 := by
  have h := wl (1:G) 1 b
  simp only [one_mul,cj_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

@[simp] lemma w1r (a : G) : wedge a 1 = 1 := by
  have h := wr a (1:G) 1
  simp only [one_mul,cj_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

@[simp] lemma kap (a b : G) : kappa G (wedge a b) = a*b*a⁻¹*b⁻¹ := by
  simp [kappa,wedge]

lemma interchange (a b c d : G) :
    wedge (cj (a*b) c) (cj (a*b) d) * wedge a b =
    wedge a b * wedge (cj (b*a) c) (cj (b*a) d) := by
  have h1 : wedge (a*c) (b*d) =
      wedge (cj a c) (cj a b) * (wedge (cj (a*b) c) (cj (a*b) d) * wedge a b) * wedge (cj b a) (cj b d) := by
    rw [wl, cj_mul, wr (cj a c), wr a, ← cj_comp, ← cj_comp]
    have hc : cj a b * a = a*b := by unfold cj; group
    rw [hc]
    simp only [mul_assoc]
  have h2 : wedge (a*c) (b*d) =
      wedge (cj a c) (cj a b) * (wedge a b * wedge (cj (b*a) c) (cj (b*a) d)) * wedge (cj b a) (cj b d) := by
    rw [wr, wl a c b, cj_mul, wl (cj b a), ← cj_comp, ← cj_comp]
    have hc : cj b a * b = b*a := by unfold cj; group
    rw [hc]
    simp only [mul_assoc]
  exact mul_left_cancel (mul_right_cancel (h1.symm.trans h2))

lemma gen_action (a b c d : G) :
    wedge a b * wedge c d =
    wedge (cj (kappa G (wedge a b)) c) (cj (kappa G (wedge a b)) d) * wedge a b := by
  have h := interchange a b (cj (b*a)⁻¹ c) (cj (b*a)⁻¹ d)
  simp only [← cj_comp, mul_inv_cancel, cj_one] at h
  have he : a*b*(b*a)⁻¹ = a*b*a⁻¹*b⁻¹ := by group
  simpa only [he,kap] using h.symm

lemma all_action (z : NonAbelianExteriorSquare G) :
    ∀ c d : G, z * wedge c d = wedge (cj (kappa G z) c) (cj (kappa G z) d) * z := by
  let H : Subgroup (NonAbelianExteriorSquare G) :=
    { carrier := { z | ∀ c d : G, z * wedge c d = wedge (cj (kappa G z) c) (cj (kappa G z) d) * z }
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy c d
        change ∀ c d : G, x * wedge c d = _ at hx
        change ∀ c d : G, y * wedge c d = _ at hy
        change (x*y) * wedge c d = wedge (cj (kappa G (x*y)) c) (cj (kappa G (x*y)) d) * (x*y)
        rw [map_mul, cj_comp, cj_comp, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      inv_mem' := by
        intro x hx c d
        change ∀ c d : G, x * wedge c d = _ at hx
        have h := hx (cj (kappa G x)⁻¹ c) (cj (kappa G x)⁻¹ d)
        simp only [← cj_comp,mul_inv_cancel,cj_one] at h
        change x⁻¹ * wedge c d = wedge (cj (kappa G x⁻¹) c) (cj (kappa G x⁻¹) d) * x⁻¹
        rw [map_inv]
        simpa [mul_assoc] using (congrArg (fun v => x⁻¹ * v * x⁻¹) h).symm }
  exact PresentedGroup.generated_by _ H (fun p => gen_action p.1 p.2) z

lemma central (z : NonAbelianExteriorSquare G) (hz : kappa G z = 1) (w : NonAbelianExteriorSquare G) : z*w = w*z := by
  have hw : w ∈ Subgroup.centralizer ({z} : Set (NonAbelianExteriorSquare G)) :=
    PresentedGroup.generated_by _ _ (fun p => Subgroup.mem_centralizer_iff.mpr (by
      intro t ht
      have ht' : t = z := Set.mem_singleton_iff.mp ht
      subst t
      rcases p with ⟨p,q⟩
      change z * wedge p q = wedge p q * z
      simpa only [hz,cj_one] using all_action z p q)) w
  exact Subgroup.mem_centralizer_iff.mp hw _ (by simp)

lemma wpl (g h : G) (hc : Commute g h) (n : ℕ) : wedge (g^n) h = wedge g h ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',wl,cj_comm _ _ ((Commute.refl g).pow_right n),cj_comm _ _ hc,ih,pow_succ]

lemma wpr (g h : G) (hc : Commute g h) (n : ℕ) : wedge g (h^n) = wedge g h ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',wr,cj_comm _ _ hc.symm,cj_comm _ _ ((Commute.refl h).pow_right n),ih,pow_succ']

lemma wil (g h : G) (hc : Commute g h) : wedge g⁻¹ h = (wedge g h)⁻¹ := by
  have he := wl g g⁻¹ h
  rw [mul_inv_cancel,w1l,cj_comm _ _ (Commute.refl g).inv_right,cj_comm _ _ hc] at he
  exact eq_inv_of_mul_eq_one_left he.symm

lemma wir (g h : G) (hc : Commute g h) : wedge g h⁻¹ = (wedge g h)⁻¹ := by
  have he := wr g h h⁻¹
  rw [mul_inv_cancel,w1r,cj_comm _ _ hc.symm,cj_comm _ _ (Commute.refl h).inv_right] at he
  exact eq_inv_of_mul_eq_one_right he.symm

lemma wzl (g h : G) (hc : Commute g h) (a : ℤ) : wedge (g^a) h = wedge g h ^ a := by
  cases a with
  | ofNat n =>
    change wedge (g^(n:ℤ)) h = wedge g h ^ (n:ℤ)
    simpa only [zpow_natCast] using wpl g h hc n
  | negSucc n => rw [zpow_negSucc, wil _ _ (hc.pow_left _), wpl _ _ hc, zpow_negSucc]

lemma wzr (g h : G) (hc : Commute g h) (b : ℤ) : wedge g (h^b) = wedge g h ^ b := by
  cases b with
  | ofNat n =>
    change wedge g (h^(n:ℤ)) = wedge g h ^ (n:ℤ)
    simpa only [zpow_natCast] using wpr g h hc n
  | negSucc n => rw [zpow_negSucc, wir _ _ (hc.pow_right _), wpr _ _ hc, zpow_negSucc]

lemma gcd_bound (g h : G) (hc : Commute g h) : orderOf (wedge g h) ∣ Nat.gcd (orderOf g) (orderOf h) :=
  Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [← wpl g h hc, pow_orderOf_eq_one,w1l]))
    (orderOf_dvd_of_pow_eq_one (by rw [← wpr g h hc, pow_orderOf_eq_one,w1r]))

def det (m n : ℕ) (x y : Multiplicative (ZMod m × ZMod n)) : ZMod (Nat.gcd m n) :=
  let f := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))
  let g := ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))
  f x.toAdd.1 * g y.toAdd.2 - f y.toAdd.1 * g x.toAdd.2

def detHom (m n : ℕ) : NonAbelianExteriorSquare (Multiplicative (ZMod m × ZMod n)) →* Multiplicative (ZMod (Nat.gcd m n)) :=
  PresentedGroup.toGroup (f := fun p => Multiplicative.ofAdd (det m n p.1 p.2)) (by
    intro r hr
    rcases hr with ⟨a,c,b,rfl⟩ | ⟨a,b,d,rfl⟩ | ⟨a,rfl⟩
    all_goals simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    all_goals try simp only [mul_inv_cancel_comm]
    all_goals apply Multiplicative.toAdd.injective
    all_goals simp only [toAdd_mul,toAdd_inv,toAdd_ofAdd,toAdd_one,det,Prod.fst_add,Prod.snd_add,map_add]
    all_goals ring)

lemma sharp (m n : ℕ) :
    orderOf (wedge (G := Multiplicative (ZMod m × ZMod n))
      (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod n)))
      (Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod n)))) = Nat.gcd m n := by
  let x : Multiplicative (ZMod m × ZMod n) := Multiplicative.ofAdd (1,0)
  let y : Multiplicative (ZMod m × ZMod n) := Multiplicative.ofAdd (0,1)
  change orderOf (wedge x y) = _
  have hx : x ^ m = 1 := by
    apply Multiplicative.toAdd.injective
    simp [x,toAdd_pow,ZMod.natCast_self]
  have hy : y ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp [y,toAdd_pow,ZMod.natCast_self]
  have him : detHom m n (wedge x y) = Multiplicative.ofAdd 1 := by
    simp only [detHom,wedge,PresentedGroup.toGroup.of,det,x,y,toAdd_ofAdd,map_one,map_zero,mul_one,zero_mul,sub_zero]
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (by rw [← wpl x y (mul_comm x y),hx,w1l]))
      (orderOf_dvd_of_pow_eq_one (by rw [← wpr x y (mul_comm x y),hy,w1r]))
  · simpa only [him,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one] using orderOf_map_dvd (detHom m n) (wedge x y)

end OMA.P_mo_239288

open OMA.P_mo_239288

theorem OMA.solution : type_of% @OMA.S_mo_239288.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro G _ g h
    simpa only [kap] using orderOf_map_dvd (kappa G) (wedge g h)
  · intro G _
    refine ⟨central,?_⟩
    intro e he g h
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul]
    apply he
    rw [map_pow,kap,pow_orderOf_eq_one]
  · intro G _ g h hc
    exact ⟨wpl g h hc,wpr g h hc,gcd_bound g h hc⟩
  · intro G _ x a b
    have h : wedge (x^a) (x^b) = 1 := by
      rw [wzl _ _ ((Commute.refl x).zpow_right b), wzr _ _ (Commute.refl x),wd,one_zpow,one_zpow]
    exact ⟨h, by rw [h,orderOf_one]⟩
  · intro m n _ _
    exact sharp m n
