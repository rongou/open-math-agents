import OMAStatements.S_mo_120315

namespace OMA.X

abbrev V := Fin 4 → ℤ
abbrev W := Multiplicative V
abbrev N := Fin 3 → W

def zf (v : V) : V := ![-v 3, v 0 - v 3, v 1 - v 3, v 2 - v 3]
def zi (v : V) : V := ![v 1 - v 0, v 2 - v 0, v 3 - v 0, -v 0]

def zA : MulAut W where
  toFun x := Multiplicative.ofAdd (zf x.toAdd)
  invFun x := Multiplicative.ofAdd (zi x.toAdd)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf, zi]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf, zi]
  map_mul' v w := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp [zf] <;> ring

lemma zA_apply (v : W) : (zA v).toAdd = zf v.toAdd := rfl

lemma zA_pow5 : zA ^ (5 : ℕ) = 1 := by
  ext v i
  fin_cases i <;> simp [pow_succ, MulAut.mul_apply, zA_apply, zf] <;> ring

lemma zA_zpow_congr {m n : ℤ} (h : (5 : ℤ) ∣ m - n) : zA ^ m = zA ^ n := by
  rw [zpow_eq_zpow_emod' m zA_pow5, zpow_eq_zpow_emod' n zA_pow5]
  congr 1
  push_cast
  omega

lemma zA_fix (m : ℤ) (w : W) (hm : ¬ (5 : ℤ) ∣ m) (h : (zA ^ m) w = w) : w = 1 := by
  rw [zpow_eq_zpow_emod' m zA_pow5] at h
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m % ((5 : ℕ) : ℤ) = (k : ℤ) := ⟨(m % ((5:ℕ):ℤ)).toNat, by omega⟩
  rw [hk, zpow_natCast] at h
  have hk1 : k < 5 := by omega
  have hk2 : k ≠ 0 := by omega
  have e := fun i => congrFun (congrArg Multiplicative.toAdd h) i
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
  apply Multiplicative.toAdd.injective
  interval_cases k <;> simp [pow_succ, MulAut.mul_apply, zA_apply, zf] at e0 e1 e2 e3 <;>
    (funext i; fin_cases i <;> simp <;> omega)

def Θ (a b c : MulAut W) : MulAut N := MulEquiv.piCongrRight (fun i => (![a, b, c] : Fin 3 → MulAut W) i)

def T (m n : ℤ) : MulAut N := Θ (zA ^ m) (zA ^ n) (zA ^ (m + n))

lemma T_apply (m n : ℤ) (x : N) (i : Fin 3) :
    (T m n x) i = ((![zA ^ m, zA ^ n, zA ^ (m + n)] : Fin 3 → MulAut W) i) (x i) := rfl
lemma T0 (m n : ℤ) (x : N) : (T m n x) 0 = (zA ^ m) (x 0) := rfl
lemma T1 (m n : ℤ) (x : N) : (T m n x) 1 = (zA ^ n) (x 1) := rfl
lemma T2 (m n : ℤ) (x : N) : (T m n x) 2 = (zA ^ (m + n)) (x 2) := rfl

def phi (k : ℤ) : Multiplicative (ℤ × ℤ) →* MulAut N where
  toFun g := T (k * g.toAdd.1) g.toAdd.2
  map_one' := by
    ext x i; fin_cases i <;> simp [T0, T1, T2]
  map_mul' g h := by
    ext x i; fin_cases i <;>
      simp [T0, T1, T2, MulAut.mul_apply, mul_add, ← MulAut.mul_apply, ← zpow_add] <;>
      ring_nf

lemma phi_apply (k : ℤ) (g : Multiplicative (ℤ × ℤ)) : phi k g = T (k * g.toAdd.1) g.toAdd.2 := rfl

abbrev Grp (k : ℤ) := SemidirectProduct N (Multiplicative (ℤ × ℤ)) (phi k)

lemma prodZ (c : ℤ) (d : ℤ) (hd : d = 1 ∨ d = 2) (w : W) :
    ∏ a ∈ Finset.range 5, (zA ^ (c + d * (a : ℤ))) w = 1 := by
  have : ∀ a : ℕ, (zA ^ (c + d * (a : ℤ))) w = (zA ^ c) ((zA ^ (d * (a : ℤ))) w) := by
    intro a; rw [zpow_add, MulAut.mul_apply]
  simp only [this]
  rw [← map_prod]
  convert map_one (zA ^ c)
  rcases hd with rfl | rfl
  · apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [Finset.prod_range_succ, pow_succ, MulAut.mul_apply, zA_apply, zf, Matrix.vecHead, Matrix.vecTail] <;> ring
  · apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [Finset.prod_range_succ, pow_succ, MulAut.mul_apply, zA_apply, zf, Matrix.vecHead, Matrix.vecTail] <;> ring

lemma pow25 (y : Multiplicative (ℤ × ℤ)) (h : y ^ 25 = 1) : y = 1 := by
  have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
  have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) h
  simp at h1 h2
  apply Multiplicative.toAdd.injective
  ext <;> simp <;> omega

lemma kill_inl (k : ℤ) (hk : k = 1 ∨ k = 2) (f : Grp k →* Multiplicative (ℤ × ℤ)) (x : N) :
    f (SemidirectProduct.inl x) = 1 := by
  set F := f.comp SemidirectProduct.inl with hF
  have inv : ∀ g y, F (phi k g y) = F y := by
    intro g y
    simp only [F, MonoidHom.comp_apply, SemidirectProduct.inl_aut, map_mul, map_inv]
    exact mul_inv_cancel_comm _ _
  have prodid : ∏ a ∈ Finset.range 5, ∏ b ∈ Finset.range 5,
      phi k (Multiplicative.ofAdd ((a:ℤ), (b:ℤ))) x = 1 := by
    funext i
    simp only [Finset.prod_apply]
    fin_cases i
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow]
      have := prodZ 0 k hk (x 0)
      simp only [zero_add] at this
      simp [this]
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have := prodZ 0 1 (Or.inl rfl) (x 1)
      simp only [zero_add, one_mul, zpow_natCast] at this
      simp [this]
    · simp only [phi_apply, T_apply, toAdd_ofAdd]; simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      have : ∀ a : ℕ, ∏ b ∈ Finset.range 5, (zA ^ (k * (a:ℤ) + (b:ℤ))) (x 2) = 1 := by
        intro a
        have := prodZ (k * (a:ℤ)) 1 (Or.inl rfl) (x 2)
        simpa using this
      simp [this]
  have h25 : F x ^ 25 = 1 := by
    have := congrArg F prodid
    rw [map_one, map_prod] at this
    simp_rw [map_prod, inv] at this
    simpa [Finset.prod_const, ← pow_mul] using this
  exact pow25 _ h25

open SemidirectProduct in
lemma conj_inl (k : ℤ) (x : Grp k) (n : N) :
    x * inl n * x⁻¹ = inl (phi k x.right n) := by
  have hx := inl_left_mul_inr_right x
  calc x * inl n * x⁻¹
      = inl x.left * (inr x.right * inl n * inr x.right⁻¹) * (inl x.left)⁻¹ := by
        conv_lhs => rw [← hx]
        simp only [mul_inv_rev, map_inv, mul_assoc]
    _ = inl (phi k x.right n) := by
        rw [← inl_aut, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]

lemma final_contra (p q r s : ℤ) (hd : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (h1 : (5:ℤ) ∣ 2*p ∨ (5:ℤ) ∣ q ∨ (5:ℤ) ∣ 2*p+q)
    (h2 : (5:ℤ) ∣ 2*r ∨ (5:ℤ) ∣ s ∨ (5:ℤ) ∣ 2*r+s)
    (h3 : (5:ℤ) ∣ 2*(p-r) ∨ (5:ℤ) ∣ (q-s) ∨ (5:ℤ) ∣ 2*(p-r)+(q-s)) : False := by
  have key : ∀ a b c d : ZMod 5, (a*d - b*c = 1 ∨ a*d - b*c = -1) →
      (2*a = 0 ∨ b = 0 ∨ 2*a+b = 0) → (2*c = 0 ∨ d = 0 ∨ 2*c+d = 0) →
      (2*(a-c) = 0 ∨ (b-d) = 0 ∨ 2*(a-c)+(b-d) = 0) → False := by decide
  have hz : ∀ t : ℤ, (5:ℤ) ∣ t → ((t : ℤ) : ZMod 5) = 0 := fun t ht =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd t 5).mpr (by exact_mod_cast ht)
  apply key (p : ZMod 5) (q : ZMod 5) (r : ZMod 5) (s : ZMod 5)
  · rcases hd with hd | hd
    · left; have := congrArg (fun t : ℤ => (t : ZMod 5)) hd; push_cast at this; exact this
    · right; have := congrArg (fun t : ℤ => (t : ZMod 5)) hd; push_cast at this; exact this
  · rcases h1 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]
  · rcases h2 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]
  · rcases h3 with h | h | h <;> have := hz _ h <;> push_cast at this <;> simp [this]

lemma noFixH (g : Multiplicative (ℤ × ℤ)) (u : N) (hu : u ≠ 1) (h : phi 2 g u = u) :
    (5:ℤ) ∣ 2 * g.toAdd.1 ∨ (5:ℤ) ∣ g.toAdd.2 ∨ (5:ℤ) ∣ 2 * g.toAdd.1 + g.toAdd.2 := by
  by_contra hc
  simp only [not_or] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  apply hu
  funext i
  have hi := congrFun h i
  rw [phi_apply, T_apply] at hi
  fin_cases i
  · exact zA_fix _ _ c1 hi
  · exact zA_fix _ _ c2 hi
  · exact zA_fix _ _ c3 hi

def w1 : W := Multiplicative.ofAdd ![1, 0, 0, 0]
lemma w1_ne : w1 ≠ 1 := by
  intro h
  have := congrFun (congrArg Multiplicative.toAdd h) 0
  simp [w1] at this

lemma decomp (y : Multiplicative (ℤ × ℤ)) :
    y = Multiplicative.ofAdd ((1:ℤ), (0:ℤ)) ^ y.toAdd.1 * Multiplicative.ofAdd ((0:ℤ), (1:ℤ)) ^ y.toAdd.2 := by
  apply Multiplicative.toAdd.injective
  ext <;> simp

open SemidirectProduct in
lemma not_iso : IsEmpty (Grp 1 ≃* Grp 2) := by
  constructor
  intro e
  have hH : ∀ n, rightHom (e (inl n)) = 1 := fun n =>
    kill_inl 1 (Or.inl rfl) ((rightHom : Grp 2 →* _).comp e.toMonoidHom) n
  have hG : ∀ n, rightHom (e.symm (inl n)) = 1 := fun n =>
    kill_inl 2 (Or.inr rfl) ((rightHom : Grp 1 →* _).comp e.symm.toMonoidHom) n
  have eL : ∀ n, e (inl n) = inl (e (inl n)).left := by
    intro n
    conv_lhs => rw [← inl_left_mul_inr_right (e (inl n))]
    have h1 : (e (inl n)).right = 1 := by simpa using hH n
    rw [h1, map_one, mul_one]
  have key : ∀ g v, phi 1 g v = v → v ≠ 1 →
      ∃ u : N, u ≠ 1 ∧ phi 2 (e (inr g)).right u = u := by
    intro g v hv hne
    refine ⟨(e (inl v)).left, ?_, ?_⟩
    · intro hu
      apply hne
      have h0 : e (inl v) = 1 := by rw [eL v, hu, map_one]
      have h00 : (inl v : Grp 1) = 1 := e.injective (h0.trans e.map_one.symm)
      simpa using congrArg SemidirectProduct.left h00
    · have h1 : (inl v : Grp 1) = inr g * inl v * (inr g)⁻¹ := by
        rw [← map_inv, ← inl_aut, hv]
      have h2 := congrArg e h1
      rw [map_mul, map_mul, map_inv, eL v, conj_inl] at h2
      have h3 := congrArg SemidirectProduct.left h2
      simp only [left_inl] at h3
      exact h3.symm
  set Bh : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (rightHom : Grp 2 →* _).comp (e.toMonoidHom.comp inr) with hBh
  set Ch : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    (rightHom : Grp 1 →* _).comp (e.symm.toMonoidHom.comp inr) with hCh
  have BC : ∀ g, Bh (Ch g) = g := by
    intro g
    have hx := inl_left_mul_inr_right (e.symm (inr g))
    have : (inr (Ch g) : Grp 1) = (inl (e.symm (inr g)).left)⁻¹ * e.symm (inr g) := by
      rw [eq_inv_mul_iff_mul_eq]; exact hx
    show rightHom (e (inr (Ch g))) = g
    rw [this, map_mul, map_inv, MulEquiv.apply_symm_apply, map_mul, map_inv, hH, inv_one,
      one_mul, rightHom_inr]
  have keyB : ∀ g v, phi 1 g v = v → v ≠ 1 →
      ∃ u : N, u ≠ 1 ∧ phi 2 (Bh g) u = u := key
  set g1 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1:ℤ), (0:ℤ)) with hg1
  set g2 : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((0:ℤ), (1:ℤ)) with hg2
  have fix1 : phi 1 g1 ![1, w1, 1] = ![1, w1, 1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g1]
  have fix2 : phi 1 g2 ![w1, 1, 1] = ![w1, 1, 1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g2]
  have fix3 : phi 1 (g1 * g2⁻¹) ![1, 1, w1] = ![1, 1, w1] := by
    funext i; fin_cases i <;> simp [phi_apply, T_apply, g1, g2]
  have ne1 : (![1, w1, 1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 1)
  have ne2 : (![w1, 1, 1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 0)
  have ne3 : (![1, 1, w1] : N) ≠ 1 := fun h => w1_ne (by simpa using congrFun h 2)
  obtain ⟨u1, hu1, f1⟩ := keyB _ _ fix1 ne1
  obtain ⟨u2, hu2, f2⟩ := keyB _ _ fix2 ne2
  obtain ⟨u3, hu3, f3⟩ := keyB _ _ fix3 ne3
  have K1 := noFixH _ _ hu1 f1
  have K2 := noFixH _ _ hu2 f2
  have K3 := noFixH _ _ hu3 f3
  rw [map_mul, map_inv] at K3
  have E1 := BC g1
  have E2 := BC g2
  rw [decomp (Ch g1), map_mul, map_zpow, map_zpow] at E1
  rw [decomp (Ch g2), map_mul, map_zpow, map_zpow] at E2
  have E11 := congrArg (fun y => y.toAdd.1) E1
  have E12 := congrArg (fun y => y.toAdd.2) E1
  have E21 := congrArg (fun y => y.toAdd.1) E2
  have E22 := congrArg (fun y => y.toAdd.2) E2
  simp only [toAdd_mul, toAdd_zpow, toAdd_inv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, toAdd_ofAdd, g1, g2] at E11 E12 E21 E22 K3
  apply final_contra (Bh g1).toAdd.1 (Bh g1).toAdd.2 (Bh g2).toAdd.1 (Bh g2).toAdd.2
  · apply Int.eq_one_or_neg_one_of_mul_eq_one (v := (Ch g1).toAdd.1 * (Ch g2).toAdd.2 - (Ch g1).toAdd.2 * (Ch g2).toAdd.1)
    linear_combination ((Ch g2).toAdd.1 * (Bh g1).toAdd.2 + (Ch g2).toAdd.2 * (Bh g2).toAdd.2) * E11 + E22
      - ((Ch g2).toAdd.1 * (Bh g1).toAdd.1 + (Ch g2).toAdd.2 * (Bh g2).toAdd.1) * E12
  · exact K1
  · exact K2
  · simpa [sub_eq_add_neg] using K3

open SemidirectProduct in
lemma fg_sdp {N G : Type} [Group N] [Group G] [hN : Group.FG N] [hG : Group.FG G]
    (φ : G →* MulAut N) : Group.FG (N ⋊[φ] G) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 hN
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.1 hG
  refine Group.fg_iff.2 ⟨inl '' S ∪ inr '' T, ?_, (hSf.image _).union (hTf.image _)⟩
  refine eq_top_iff.2 fun x _ => ?_
  rw [← inl_left_mul_inr_right x]
  apply Subgroup.mul_mem
  · have : inl x.left ∈ (Subgroup.closure S).map (inl : N →* N ⋊[φ] G) := by
      rw [hS]; exact ⟨_, Subgroup.mem_top _, rfl⟩
    rw [MonoidHom.map_closure] at this
    exact Subgroup.closure_mono Set.subset_union_left this
  · have : inr x.right ∈ (Subgroup.closure T).map (inr : G →* N ⋊[φ] G) := by
      rw [hT]; exact ⟨_, Subgroup.mem_top _, rfl⟩
    rw [MonoidHom.map_closure] at this
    exact Subgroup.closure_mono Set.subset_union_right this

lemma tfN (n : N) (m : ℕ) (hm : 0 < m) (h : n ^ m = 1) : n = 1 := by
  funext i
  apply Multiplicative.toAdd.injective
  funext j
  have := congrFun (congrArg Multiplicative.toAdd (congrFun h i)) j
  simp at this
  simp
  rcases this with h1 | h1
  · omega
  · exact h1

open SemidirectProduct in
lemma tf (k : ℤ) : OMA.S_mo_120315.IsTorsionFree (Grp k) := by
  intro g hg hfin
  obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hr : g.right ^ m = 1 := by
    have := congrArg (rightHom : Grp k →* _) h
    rw [map_pow, map_one] at this
    exact this
  have hr1 : g.right = 1 := by
    have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hr
    have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) hr
    simp at h1 h2
    apply Multiplicative.toAdd.injective
    ext <;> simp <;> [rcases h1 with h1 | h1; rcases h2 with h1 | h1] <;> omega
  have hg' : g = inl g.left := by
    conv_lhs => rw [← inl_left_mul_inr_right g]
    rw [hr1, map_one, mul_one]
  rw [hg', ← map_pow] at h
  have : g.left ^ m = 1 := by
    have := congrArg SemidirectProduct.left h
    rw [left_inl] at this
    exact this
  apply hg
  rw [hg', tfN _ m hm this, map_one]

def red : Multiplicative (ℤ × ℤ) →* Multiplicative (ZMod 5 × ZMod 5) :=
  AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod 5)).prodMap (Int.castAddHom (ZMod 5)))

open SemidirectProduct in
lemma va (k : ℤ) : OMA.S_mo_120315.IsVirtuallyAbelian (Grp k) := by
  refine ⟨(red.comp (rightHom : Grp k →* _)).ker, inferInstance, ?_⟩
  have triv : ∀ g : Grp k, g ∈ (red.comp (rightHom : Grp k →* _)).ker → phi k g.right = 1 := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    have h1 := congrArg (fun z => (Multiplicative.toAdd z).1) hg
    have h2 := congrArg (fun z => (Multiplicative.toAdd z).2) hg
    simp [red] at h1 h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2
    push_cast at h1 h2
    refine MulEquiv.ext fun x => funext fun i => ?_
    fin_cases i
    · show (zA ^ (k * g.right.toAdd.1)) (x 0) = x 0
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact Dvd.dvd.mul_left h1 k)]; rfl
    · show (zA ^ (g.right.toAdd.2)) (x 1) = x 1
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact h2)]; rfl
    · show (zA ^ (k * g.right.toAdd.1 + g.right.toAdd.2)) (x 2) = x 2
      rw [zA_zpow_congr (n := 0) (by rw [sub_zero]; exact dvd_add (Dvd.dvd.mul_left h1 k) h2)]; rfl
  intro a ha b hb
  have hab : ∀ a b : Grp k, phi k a.right = 1 → phi k b.right = 1 → (a * b).left = a.left * b.left := by
    intro a b ha hb
    simp [ha]
  refine SemidirectProduct.ext ?_ ?_
  · rw [hab a b (triv a ha) (triv b hb), hab b a (triv b hb) (triv a ha), mul_comm]
  · show a.right * b.right = b.right * a.right
    exact mul_comm _ _

def fwdR (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : Multiplicative (ℤ × ℤ) × Multiplicative ℤ :=
  (Multiplicative.ofAdd (3 * g.1.toAdd.1 + 5 * g.2.toAdd, g.1.toAdd.2),
    Multiplicative.ofAdd (g.1.toAdd.1 + 2 * g.2.toAdd))

def bwdR (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : Multiplicative (ℤ × ℤ) × Multiplicative ℤ :=
  (Multiplicative.ofAdd (2 * g.1.toAdd.1 - 5 * g.2.toAdd, g.1.toAdd.2),
    Multiplicative.ofAdd (-g.1.toAdd.1 + 3 * g.2.toAdd))

lemma phi_fwd (g : Multiplicative (ℤ × ℤ) × Multiplicative ℤ) : phi 2 (fwdR g).1 = phi 1 g.1 := by
  refine MulEquiv.ext fun x => funext fun i => ?_
  fin_cases i
  · show (zA ^ (2 * (3 * g.1.toAdd.1 + 5 * g.2.toAdd))) (x 0) = (zA ^ (1 * g.1.toAdd.1)) (x 0)
    rw [zA_zpow_congr (n := 1 * g.1.toAdd.1) (by exact ⟨g.1.toAdd.1 + 2 * g.2.toAdd, by ring⟩)]
  · rfl
  · show (zA ^ (2 * (3 * g.1.toAdd.1 + 5 * g.2.toAdd) + g.1.toAdd.2)) (x 2) =
      (zA ^ (1 * g.1.toAdd.1 + g.1.toAdd.2)) (x 2)
    rw [zA_zpow_congr (n := 1 * g.1.toAdd.1 + g.1.toAdd.2) (by exact ⟨g.1.toAdd.1 + 2 * g.2.toAdd, by ring⟩)]

open SemidirectProduct in
def isoZ : Grp 1 × Multiplicative ℤ ≃* Grp 2 × Multiplicative ℤ where
  toFun p := (⟨p.1.left, (fwdR (p.1.right, p.2)).1⟩, (fwdR (p.1.right, p.2)).2)
  invFun p := (⟨p.1.left, (bwdR (p.1.right, p.2)).1⟩, (bwdR (p.1.right, p.2)).2)
  left_inv p := by
    obtain ⟨⟨n, g⟩, c⟩ := p
    simp only [fwdR, bwdR, toAdd_ofAdd]
    refine Prod.ext (SemidirectProduct.ext rfl ?_) ?_
    · apply Multiplicative.toAdd.injective; refine Prod.ext ?_ ?_ <;> simp <;> ring
    · apply Multiplicative.toAdd.injective; simp; ring
  right_inv p := by
    obtain ⟨⟨n, g⟩, c⟩ := p
    simp only [fwdR, bwdR, toAdd_ofAdd]
    refine Prod.ext (SemidirectProduct.ext rfl ?_) ?_
    · apply Multiplicative.toAdd.injective; refine Prod.ext ?_ ?_ <;> simp <;> ring
    · apply Multiplicative.toAdd.injective; simp; ring
  map_mul' p q := by
    refine Prod.ext (SemidirectProduct.ext ?_ ?_) ?_
    · show p.1.left * phi 1 p.1.right q.1.left = p.1.left * phi 2 (fwdR (p.1.right, p.2)).1 q.1.left
      rw [phi_fwd]
    · apply Multiplicative.toAdd.injective
      simp [fwdR]; ring
    · apply Multiplicative.toAdd.injective
      simp [fwdR]; ring

end OMA.X

theorem OMA.solution : type_of% @OMA.S_mo_120315.main := by
  have : Group.FG (OMA.X.Grp 1) := OMA.X.fg_sdp _
  have : Group.FG (OMA.X.Grp 2) := OMA.X.fg_sdp _
  exact ⟨OMA.X.Grp 1, OMA.X.Grp 2, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.X.tf 1, OMA.X.tf 2, OMA.X.va 1, OMA.X.va 2, OMA.X.not_iso, ⟨OMA.X.isoZ⟩⟩
