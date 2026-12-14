import OMAStatements.S_mo_422317

namespace OMA
open Function
universe u

def IsRed (A : Type*) [AddCommGroup A] : Prop :=
  ∀ D : AddSubgroup A, Nonempty (DivisibleBy D ℕ) → D = ⊥

def PT (p : ℕ) (A : Type*) [AddCommGroup A] : Prop := ∀ a : A, ∃ k : ℕ, p^k • a = 0

theorem pt_sub {A : Type*} [AddCommGroup A] {p : ℕ} (h : PT p A) (S : AddSubgroup A) : PT p S := by
  intro x
  obtain ⟨k, hk⟩ := h (x : A)
  exact ⟨k, Subtype.ext hk⟩

theorem red_sub {A : Type*} [AddCommGroup A] (h : IsRed A) (S : AddSubgroup A) : IsRed S := by
  intro D hD
  let e := D.equivMapOfInjective S.subtype Subtype.val_injective
  obtain ⟨di⟩ := hD
  let d : DivisibleBy (D.map S.subtype) ℕ := {
    div := fun x n => e (di.div (e.symm x) n)
    div_zero := fun x => by simp [di.div_zero]
    div_cancel := fun x hn => by rw [← map_nsmul, di.div_cancel _ hn, e.apply_symm_apply] }
  have hh := h (D.map S.subtype) ⟨d⟩
  apply bot_unique
  intro x hx
  exact AddSubgroup.mem_bot.mpr (Subtype.ext (AddSubgroup.mem_bot.mp (hh ▸ AddSubgroup.mem_map_of_mem S.subtype hx)))

theorem nat_div_of_p {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (h : PT p A)
    (hs : Surjective (fun a : A => p • a)) : Nonempty (DivisibleBy A ℕ) := by
  classical
  have hh : ∀ n : ℕ, n ≠ 0 → Surjective (fun a : A => n • a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn x
      by_cases hd : p ∣ n
      · obtain ⟨j, rfl⟩ := hd
        have hj : j ≠ 0 := by aesop
        have hlt : j < p * j := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hj]
        obtain ⟨y, hy⟩ := hs x
        obtain ⟨z, hz⟩ := ih j hlt hj y
        change p • y = x at hy
        change j • z = y at hz
        exact ⟨z, show (p * j) • z = x by rw [mul_smul, hz, hy]⟩
      · obtain ⟨k, hk⟩ := h x
        have hc := ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right k)
        refine ⟨n.gcdA (p^k) • x, ?_⟩
        have hb := Nat.gcd_eq_gcd_ab n (p^k)
        rw [hc.gcd_eq_one, Nat.cast_one] at hb
        have he : ((n : ℤ) * n.gcdA (p^k) + ((p^k : ℕ) : ℤ) * n.gcdB (p^k)) • x = x := by
          rw [← hb, one_smul]
        have hz : ((p^k : ℕ) : ℤ) • x = 0 := by simpa only [natCast_zsmul] using hk
        have hs' : (((p^k : ℕ) : ℤ) * n.gcdB (p^k)) • x = 0 := by
          rw [mul_comm, mul_smul, hz, smul_zero]
        rw [add_smul, hs', add_zero, mul_smul, natCast_zsmul] at he
        exact he
  exact ⟨{ div := fun a n => if hn : n = 0 then 0 else (hh n hn a).choose
           div_zero := fun _ => dif_pos rfl
           div_cancel := fun a hn => by simpa [hn] using (hh _ hn a).choose_spec }⟩

theorem pt_finite_height {A : Type*} [AddCommGroup A] [Nontrivial A] {p : ℕ}
    (hp : p.Prime) (h : PT p A) (hr : IsRed A) :
    ∃ x : A, p • x = 0 ∧ ∃ n : ℕ, ¬ ∃ y : A, p^n • y = x := by
  classical
  by_contra! hc
  have hh : ∀ k : ℕ, ∀ x : A, p^k • x = 0 → ∀ n : ℕ, ∃ y : A, p^n • y = x := by
    intro k
    induction k with
    | zero =>
      intro x hx n
      have : x = 0 := by simpa using hx
      exact ⟨0, by simp [this]⟩
    | succ k ih =>
      intro x hx n
      have hx' : p^k • (p • x) = 0 := by rwa [smul_smul, ← pow_succ]
      obtain ⟨z, hz⟩ := ih _ hx' (n+1)
      have hd : p • (x - p^n • z) = 0 := by
        rw [smul_sub, smul_smul, ← pow_succ', hz, sub_self]
      obtain ⟨y, hy⟩ := hc _ hd n
      exact ⟨y + z, by rw [smul_add, hy, sub_add_cancel]⟩
  have htop : Surjective (fun a : (⊤ : AddSubgroup A) => p • a) := by
    intro x
    obtain ⟨k, hk⟩ := h (x : A)
    obtain ⟨y, hy⟩ := hh k (x : A) hk 1
    exact ⟨⟨y, trivial⟩, Subtype.ext (by simpa using hy)⟩
  exact top_ne_bot (hr ⊤ (nat_div_of_p hp (pt_sub h ⊤) htop))

abbrev Circ := AddCircle (1 : ℚ)
abbrev CT (d : ℕ) := (nsmulAddMonoidHom (α := Circ) d).ker
abbrev cp (d : ℕ) : Circ := ((1 / (d : ℚ) : ℚ) : Circ)

theorem cp_order {d : ℕ} (hd : 0 < d) : addOrderOf (cp d) = d := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  exact AddCircle.addOrderOf_period_div hd

theorem cp_kill {d : ℕ} (hd : 0 < d) : d • cp d = 0 := by
  simpa only [cp_order hd] using addOrderOf_nsmul_eq_zero (cp d)

theorem cp_gen {d : ℕ} (hd : 0 < d) (x : CT d) : ∃ m : ℕ, m < d ∧ m • cp d = (x : Circ) := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have hx : d • (x : Circ) = 0 := x.property
  obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff hd).mp hx
  refine ⟨m, hm, ?_⟩
  rw [← he, ← natCast_zsmul, cp, ← AddCircle.intCast_div_mul_eq_zsmul]
  push_cast
  simp

theorem cyclic_map {A : Type*} {B : Type*} [AddGroup A] [AddGroup B]
    (a : A) (b : B) (ha : ∀ x : A, ∃ m : ℤ, m • a = x)
    (hab : addOrderOf a • b = 0) : ∃ f : A →+ B, f a = b := by
  let f := zmultiplesHom A a
  let g := zmultiplesHom B b
  have hf : Surjective f := ha
  have hk : f.ker ≤ g.ker := by
    intro m hm
    change m • a = 0 at hm
    change m • b = 0
    obtain ⟨k, hk⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hm
    rw [hk, mul_comm, mul_smul, natCast_zsmul, hab, smul_zero]
  refine ⟨(f.liftOfSurjective hf) ⟨g, hk⟩, ?_⟩
  have h := AddMonoidHom.liftOfRightInverse_comp_apply f (surjInv hf)
    (rightInverse_surjInv hf) ⟨g, hk⟩ 1
  simpa [f, g] using h

theorem circ_extend {A : Type u} [AddCommGroup A] (S : AddSubgroup A) (f : S →+ Circ) :
    ∃ F : A →+ Circ, ∀ x : S, F x = f x := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  let _ : Module.Injective ℤ (ULift.{u} Circ) := (Module.Baer.of_divisible _).injective
  obtain ⟨F, hF⟩ := Module.Injective.out S.subtype.toIntLinearMap Subtype.val_injective
    (AddEquiv.ulift.symm.toAddMonoidHom.comp f).toIntLinearMap
  refine ⟨AddEquiv.ulift.toAddMonoidHom.comp F.toAddMonoidHom, fun x => ?_⟩
  change (F (x : A)).down = f x
  have hh := congrArg (fun y : ULift.{u} Circ => y.down) (hF x)
  exact hh

theorem ct_finite {d : ℕ} (hd : 0 < d) : Finite (CT d) := by
  apply Finite.of_surjective (fun i : Fin d => (⟨(i : ℕ) • cp d, by
    change d • ((i : ℕ) • cp d) = 0
    rw [smul_smul, mul_comm, mul_smul, cp_kill hd, smul_zero]⟩ : CT d))
  intro x
  obtain ⟨m, hm, he⟩ := cp_gen hd x
  exact ⟨⟨m, hm⟩, Subtype.ext he⟩

theorem ct_nontrivial {d : ℕ} (hd : 1 < d) : Nontrivial (CT d) := by
  have hc : addOrderOf (cp d) = d := cp_order (by omega)
  refine ⟨⟨⟨cp d, cp_kill (by omega)⟩, 0, fun h => ?_⟩⟩
  have he : cp d = 0 := congrArg Subtype.val h
  rw [he, addOrderOf_zero] at hc
  omega

structure PSplit (p : ℕ) (A : Type*) [AddCommGroup A] where
  k : ℕ
  pos : 0 < k
  pr : A →+ CT (p^k)
  incl : CT (p^k) →+ A
  sec : ∀ x, pr (incl x) = x

theorem split_of_height {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (hh : ∃ x : A, p • x = 0 ∧ ∃ n : ℕ, ¬ ∃ y : A, p^n • y = x) : Nonempty (PSplit p A) := by
  classical
  obtain ⟨x, hx, hn⟩ := hh
  have hn' : ¬ ∃ y : A, p ^ (Nat.find hn) • y = x := Nat.find_spec hn
  have h0 : 0 < Nat.find hn := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz] at hn'
    exact hn' ⟨x, by simp⟩
  let k := Nat.find hn - 1
  have hk : k + 1 = Nat.find hn := by dsimp [k]; omega
  have hy := Nat.find_min hn (show k < Nat.find hn by omega)
  push Not at hy
  obtain ⟨y, hy⟩ := hy
  let d := p^(k+1)
  have hd : 0 < d := pow_pos hp.pos _
  let D := (nsmulAddMonoidHom (α := A) d).range
  let q := QuotientAddGroup.mk' D
  have hq (a : A) : q a = 0 ↔ a ∈ D := QuotientAddGroup.eq_zero_iff a
  have hz (a : A) : d • q a = 0 := by
    rw [← map_nsmul]
    exact (hq _).mpr ⟨a, rfl⟩
  have ho : addOrderOf (q y) = d := by
    obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hz y))
    have hj' : j = k+1 := by
      by_contra hne
      have hjle : j ≤ k := by omega
      have hdiv : addOrderOf (q y) ∣ p^k := he ▸ pow_dvd_pow p hjle
      have hkill := addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv
      rw [← map_nsmul, hy] at hkill
      obtain ⟨a, ha⟩ := (hq x).mp hkill
      apply hn'
      exact ⟨a, hk ▸ ha⟩
    simpa [hj', d] using he
  let C := AddSubgroup.zmultiples (q y)
  let t : C := ⟨q y, AddSubgroup.mem_zmultiples _⟩
  have hot : addOrderOf t = d := (addOrderOf_injective C.subtype Subtype.val_injective t).symm.trans ho
  have hcp : d • cp d = 0 := cp_kill hd
  obtain ⟨f, hf⟩ := cyclic_map t (cp d)
    (fun z => by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
      exact ⟨m, Subtype.ext hm⟩) (hot.symm ▸ hcp)
  obtain ⟨F, hF⟩ := circ_extend C f
  let P : A →+ CT d := (F.comp q).codRestrict _ (fun a => by
    change d • F (q a) = 0
    rw [← map_nsmul, hz, map_zero])
  let c : CT d := ⟨cp d, hcp⟩
  have hc (a : CT d) : ∃ m : ℕ, m • c = a := by
    obtain ⟨m, _, hm⟩ := cp_gen hd a
    exact ⟨m, Subtype.ext hm⟩
  have hco : addOrderOf c = d := (addOrderOf_injective (CT d).subtype Subtype.val_injective c).symm.trans (cp_order hd)
  have hdy : d • y = 0 := by rw [show d = p * p^k by exact pow_succ' p k, mul_smul, hy, hx]
  obtain ⟨I, hI⟩ := cyclic_map c y (fun a => by
    obtain ⟨m, hm⟩ := hc a
    exact ⟨m, by simpa using hm⟩) (hco.symm ▸ hdy)
  have hPc : P y = c := Subtype.ext ((hF t).trans hf)
  refine ⟨⟨k+1, Nat.succ_pos _, P, I, fun a => ?_⟩⟩
  obtain ⟨m, rfl⟩ := hc a
  rw [map_nsmul, hI, map_nsmul, hPc]

structure Res (A : Type*) [AddCommGroup A] where
  r : A →+ A
  idem : ∀ x, r (r x) = r x
  inf : Infinite r.range

theorem split_inf_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Infinite A] [Finite B]
    (f : A →+ B) (g : B →+ A) (h : ∀ y, f (g y) = y) : Infinite f.ker := by
  by_contra hf
  let _ : Finite f.ker := not_infinite_iff_finite.mp hf
  let e : A → f.ker × B := fun x => (⟨x - g (f x), by change f (x - g (f x)) = 0; simp [h]⟩, f x)
  have he : Injective e := by
    intro x y he
    have h1 := congrArg (fun z : f.ker × B => (z.1 : A)) he
    have h2 := congrArg Prod.snd he
    change f x = f y at h2
    change x - g (f x) = y - g (f y) at h1
    rwa [h2, sub_left_inj] at h1
  let _ : Finite A := Finite.of_injective e he
  exact not_finite A

def Res.init (A : Type*) [AddCommGroup A] [Infinite A] : Res A :=
  ⟨AddMonoidHom.id A, fun _ => rfl, Infinite.of_injective
    (AddMonoidHom.id A).rangeRestrict (fun _ _ h => congrArg Subtype.val h)⟩

def Res.liftSplit {A : Type*} [AddCommGroup A] (R : Res A) {p : ℕ} (s : PSplit p R.r.range) : PSplit p A :=
  ⟨s.k, s.pos, s.pr.comp R.r.rangeRestrict, R.r.range.subtype.comp s.incl, fun y => by
    obtain ⟨x, hx⟩ := (s.incl y).property
    have he : R.r.rangeRestrict (s.incl y) = s.incl y := Subtype.ext (by
      change R.r ↑(s.incl y) = ↑(s.incl y)
      rw [← hx, R.idem])
    exact (congrArg s.pr he).trans (s.sec y)⟩

theorem Res.lift_pr {A : Type*} [AddCommGroup A] (R : Res A) {p : ℕ} (s : PSplit p R.r.range) (x : A) :
    (R.liftSplit s).pr (R.r x) = (R.liftSplit s).pr x := by
  exact congrArg s.pr (Subtype.ext (R.idem x))

theorem Res.lift_incl {A : Type*} [AddCommGroup A] (R : Res A) {p : ℕ} (s : PSplit p R.r.range) (x : CT (p^s.k)) :
    R.r ((R.liftSplit s).incl x) = (R.liftSplit s).incl x := by
  obtain ⟨y, hy⟩ := (s.incl x).property
  change R.r ↑(s.incl x) = ↑(s.incl x)
  rw [← hy, R.idem]

def Res.next {A : Type*} [AddCommGroup A] (R : Res A) {p : ℕ} (hp : p.Prime)
    (s : PSplit p R.r.range) : Res A := by
  let t := R.liftSplit s
  let f := R.r - t.incl.comp t.pr
  have he (x : A) : f x = R.r x - t.incl (t.pr x) := rfl
  have hfr (x : A) : R.r (f x) = f x := by rw [he, map_sub, R.idem, R.lift_incl s (t.pr x)]
  have hfp (x : A) : t.pr (f x) = 0 := by rw [he, map_sub, R.lift_pr, t.sec, sub_self]
  refine ⟨f, fun x => by rw [he, hfr, hfp, map_zero, sub_zero], ?_⟩
  let _ : Infinite R.r.range := R.inf
  let _ : Finite (CT (p^s.k)) := ct_finite (pow_pos hp.pos _)
  let _ : Infinite s.pr.ker := split_inf_ker s.pr s.incl s.sec
  apply Infinite.of_injective (f.rangeRestrict ∘ Subtype.val ∘ Subtype.val : s.pr.ker → f.range)
  have hfix (x : s.pr.ker) : f (x : R.r.range) = (x : R.r.range).val := by
    obtain ⟨y, hy⟩ := (x : R.r.range).property
    have hx : t.pr (x : R.r.range) = 0 := by
      rw [← hy, show t.pr (R.r y) = t.pr y from R.lift_pr s y]
      exact (congrArg s.pr (Subtype.ext hy)).trans x.property
    rw [he, hx, map_zero, sub_zero, ← hy, R.idem]
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  have hh : f (x : R.r.range) = f (y : R.r.range) := congrArg Subtype.val h
  simpa only [hfix] using hh

theorem split_seq {A : Type*} [AddCommGroup A] [Infinite A] {p : ℕ} (hp : p.Prime)
    (E : ℕ → Set A)
    (H : ∀ n : ℕ, ∀ R : Res A, ∃ s : PSplit p R.r.range,
      ∀ x ∈ E n, s.pr (R.r.rangeRestrict x) = 0) :
    ∃ t : ℕ → PSplit p A,
      (∀ i j, i ≠ j → ∀ y, (t i).pr ((t j).incl y) = 0) ∧
      (∀ n, ∀ x ∈ E n, (t n).pr x = 0) := by
  choose s hs using H
  let R : ℕ → Res A := Nat.rec (Res.init A) (fun n R => R.next hp (s n R))
  let t (n : ℕ) : PSplit p A := (R n).liftSplit (s n (R n))
  have hstep (n : ℕ) (x : A) : (R (n+1)).r x = (R n).r x - (t n).incl ((t n).pr x) := rfl
  have hfix (n : ℕ) (y : CT (p^(t n).k)) : (R n).r ((t n).incl y) = (t n).incl y :=
    (R n).lift_incl (s n (R n)) y
  have hpr (n : ℕ) (x : A) : (t n).pr ((R n).r x) = (t n).pr x := (R n).lift_pr (s n (R n)) x
  have hleft (n i : ℕ) (hi : i < n) (x : A) : (t i).pr ((R n).r x) = 0 := by
    induction n generalizing x with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hlt
      · subst i
        rw [hstep, map_sub, hpr, (t n).sec, sub_self]
      · have hkill := ih hlt ((t n).incl ((t n).pr x))
        rw [hfix] at hkill
        rw [hstep, map_sub, ih hlt, hkill, sub_self]
  have hright (n i : ℕ) (hi : i < n) (y : CT (p^(t i).k)) : (R n).r ((t i).incl y) = 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he | hlt
      · subst i
        rw [hstep, hfix, (t n).sec, sub_self]
      · have hkill := hpr n ((t i).incl y)
        rw [ih hlt, map_zero] at hkill
        rw [hstep, ih hlt, ← hkill, map_zero, sub_self]
  refine ⟨t, ?_, fun n x hx => hs n (R n) x hx⟩
  intro i j hij y
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · simpa only [hfix] using hleft j i hlt ((t j).incl y)
  · simpa only [hright i j hlt y, map_zero] using (hpr i ((t j).incl y)).symm

theorem pow_kill {A : Type*} [AddCommGroup A] {p : ℕ} {i j : ℕ} {x : A}
    (h : i ≤ j) (hx : p^i • x = 0) : p^j • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx).trans (pow_dvd_pow p h))

theorem split_mix {A : Type*} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (h : PT p A) (t : ℕ → PSplit p A)
    (ht : ∀ i j, i ≠ j → ∀ y, (t i).pr ((t j).incl y) = 0)
    {F : Type*} [Fintype F] (xs : F → A) : ∃ s : PSplit p A, ∀ v, s.pr (xs v) = 0 := by
  classical
  choose ks hks using fun v => h (xs v)
  let k := Finset.univ.sup ks
  have hk (v : F) : p^k • xs v = 0 := pow_kill (Finset.le_sup (f := ks) (Finset.mem_univ v)) (hks v)
  let q (i : ℕ) := (CT (p^(t i).k)).subtype.comp (t i).pr
  let obs (i : ℕ) (v : F) : CT (p^k) := ⟨q i (xs v), by change p^k • q i (xs v) = 0; rw [← map_nsmul, hk, map_zero]⟩
  let _ : Finite (CT (p^k)) := ct_finite (pow_pos hp.pos _)
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite obs
  suffices H : ∀ i j, i ≠ j → (t i).k ≤ (t j).k → obs i = obs j → ∃ s : PSplit p A, ∀ v, s.pr (xs v) = 0 by
    rcases le_total (t i).k (t j).k with hle | hle
    · exact H i j hij hle he
    · exact H j i hij.symm hle he.symm
  intro i j hij hle he
  let P := (q j - q i).codRestrict (CT (p^(t j).k)) (fun x => by
    change p^(t j).k • (q j x - q i x) = 0
    have hkill (l : ℕ) : p^(t l).k • q l x = 0 := ((t l).pr x).property
    rw [smul_sub, hkill j, pow_kill hle (hkill i), sub_self])
  refine ⟨⟨(t j).k, (t j).pos, P, (t j).incl, fun x => ?_⟩, fun v => ?_⟩
  · apply Subtype.ext
    change ((t j).pr ((t j).incl x) : Circ) - ((t i).pr ((t j).incl x) : Circ) = (x : Circ)
    rw [(t j).sec, ht i j hij]
    exact sub_zero _
  · apply Subtype.ext
    change q j (xs v) - q i (xs v) = 0
    exact sub_eq_zero.mpr (congrArg (fun f : F → CT (p^k) => (f v : Circ)) he.symm)

theorem split_kill {A : Type*} [AddCommGroup A] [Infinite A] {p : ℕ} (hp : p.Prime)
    (h : PT p A) (hr : IsRed A) {F : Type*} [Fintype F] (xs : F → A) :
    ∃ s : PSplit p A, ∀ v, s.pr (xs v) = 0 := by
  obtain ⟨t, ht, _⟩ := split_seq hp (fun _ => (∅ : Set A)) (fun _ R => by
    let _ : Infinite R.r.range := R.inf
    obtain ⟨s⟩ := split_of_height hp (pt_finite_height hp (pt_sub h R.r.range) (red_sub hr R.r.range))
    exact ⟨s, by simp⟩)
  exact split_mix hp h t ht xs

theorem reindexed {A K : Type u} [AddCommGroup A] [AddCommGroup K]
    (C : ℕ → Type u) [∀ n, AddCommGroup (C n)] [∀ n, Nontrivial (C n)]
    (a : A ≃+ K × DirectSum ℕ C) :
    ∃ (L : ℕ+ → Type u) (hL : ∀ i, AddCommGroup (L i)),
      letI : ∀ i, AddCommGroup (L i) := hL
      (∀ i, Nontrivial (L i)) ∧ Nonempty (A ≃+ DirectSum ℕ+ L) := by
  let e : Option ℕ ≃ ℕ := {
    toFun := fun o => o.elim 0 Nat.succ
    invFun := fun n => n.casesOn none some
    left_inv := fun o => by cases o <;> rfl
    right_inv := fun n => by cases n <;> rfl }
  let e₀ : DirectSum ℕ C ≃+ C 0 × DirectSum ℕ (fun n => C (n+1)) :=
    (DirectSum.equivCongrLeft e.symm).trans (DirectSum.addEquivProdDirectSum (α := fun o => C (e o)))
  let D : Option ℕ → Type u := fun o => o.casesOn (K × C 0) (fun n => C (n+1))
  let dInst : ∀ o, AddCommGroup (D o) := fun o =>
    Option.rec (motive := fun o => AddCommGroup (D o))
      (inferInstanceAs (AddCommGroup (K × C 0))) (fun n => inferInstanceAs (AddCommGroup (C (n+1)))) o
  let m (i : Option ℕ) := (dInst i).toAddCommMonoid
  let eLast : (K × C 0) × DirectSum ℕ (fun n => C (n+1)) ≃+ @DirectSum (Option ℕ) D m :=
    (@DirectSum.addEquivProdDirectSum ℕ D m).symm
  let e₁ : A ≃+ @DirectSum (Option ℕ) D m := a.trans
    (((AddEquiv.refl K).prodCongr e₀).trans (AddEquiv.prodAssoc.symm.trans eLast))
  let e₂ : Option ℕ ≃ ℕ+ := e.trans Equiv.pnatEquivNat.symm
  have hD (o : Option ℕ) : Nontrivial (D o) := by
    cases o with
    | none => exact inferInstanceAs (Nontrivial (K × C 0))
    | some n => exact inferInstanceAs (Nontrivial (C (n+1)))
  exact ⟨fun i => D (e₂.symm i), fun i => dInst (e₂.symm i), fun i => hD (e₂.symm i),
    ⟨e₁.trans (@DirectSum.equivCongrLeft _ D m _ e₂)⟩⟩

theorem assemble {A : Type u} [AddCommGroup A] (C : ℕ → Type u) [∀ n, AddCommGroup (C n)]
    [∀ n, Nontrivial (C n)] (pr : ∀ n, A →+ C n) (incl : ∀ n, C n →+ A)
    (sec : ∀ n y, pr n (incl n y) = y)
    (orth : ∀ i j, i ≠ j → ∀ y, pr i (incl j y) = 0)
    (fin : ∀ x : A, ∃ n : ℕ, ∀ i ≥ n, pr i x = 0) :
    ∃ (L : ℕ+ → Type u) (hL : ∀ i, AddCommGroup (L i)),
      letI : ∀ i, AddCommGroup (L i) := hL
      (∀ i, Nontrivial (L i)) ∧ Nonempty (A ≃+ DirectSum ℕ+ L) := by
  classical
  let P₀ (x : A) : DirectSum ℕ C := DFinsupp.mk (Finset.range (fin x).choose) (fun i => pr i x)
  have hP₀ (x : A) (i : ℕ) : P₀ x i = pr i x := by
    change DFinsupp.mk (Finset.range (fin x).choose) (fun j => pr j x) i = _
    by_cases hi : i ∈ Finset.range (fin x).choose
    · exact DFinsupp.mk_of_mem hi
    · rw [DFinsupp.mk_of_notMem hi, (fin x).choose_spec i (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))]
  let P : A →+ DirectSum ℕ C := ⟨⟨P₀, by ext i; simp [hP₀]⟩, fun x y => by ext i; simp [hP₀]⟩
  let I := DirectSum.toAddMonoid incl
  have hsec' : P.comp I = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro j y
    apply DFinsupp.ext
    intro i
    change P₀ (I (DirectSum.of C j y)) i = (DirectSum.of C j y) i
    rw [hP₀, show I (DirectSum.of C j y) = incl j y from DirectSum.toAddMonoid_of incl j y]
    by_cases h : i = j
    · subst i
      simp [sec]
    · rw [orth i j h]
      symm
      exact DirectSum.of_eq_of_ne _ _ _ h
  have hsec (x : DirectSum ℕ C) : P (I x) = x := DFunLike.congr_fun hsec' x
  let K := P.ker
  let E : (K × DirectSum ℕ C) →+ A :=
    K.subtype.comp (AddMonoidHom.fst _ _) + I.comp (AddMonoidHom.snd _ _)
  have hE (x : K × DirectSum ℕ C) : E x = (x.1 : A) + I x.2 := rfl
  have hEP (x : K × DirectSum ℕ C) : P (E x) = x.2 := by
    rw [hE, map_add, show P (x.1 : A) = 0 from x.1.property, hsec, zero_add]
  have hb : Bijective E := by
    constructor
    · intro x y hxy
      have he := congrArg P hxy
      rw [hEP, hEP] at he
      apply Prod.ext _ he
      apply Subtype.ext
      rwa [hE, hE, he, add_left_inj] at hxy
    · intro x
      refine ⟨(⟨x - I (P x), by change P (x - I (P x)) = 0; rw [map_sub, hsec, sub_self]⟩, P x), ?_⟩
      rw [hE]
      exact sub_add_cancel _ _
  exact reindexed C (AddEquiv.ofBijective E hb).symm

theorem decompose {G : Type u} [AddCommGroup G] [Countable G] [Infinite G] {p : ℕ}
    (hp : p.Prime) (h : PT p G) (hr : IsRed G) :
    ∃ (L : ℕ+ → Type u) (hL : ∀ i, AddCommGroup (L i)),
      letI : ∀ i, AddCommGroup (L i) := hL
      (∀ i, Nontrivial (L i)) ∧ Nonempty (G ≃+ DirectSum ℕ+ L) := by
  obtain ⟨a, ha⟩ := exists_surjective_nat G
  let E (n : ℕ) : Set G := Set.range (fun i : Fin (n+1) => a i)
  obtain ⟨t, ht, hz⟩ := split_seq hp E (fun n R => by
    let _ : Infinite R.r.range := R.inf
    obtain ⟨s, hs⟩ := split_kill hp (pt_sub h R.r.range) (red_sub hr R.r.range)
      (fun i : Fin (n+1) => R.r.rangeRestrict (a i))
    refine ⟨s, ?_⟩
    rintro x ⟨i, rfl⟩
    exact hs i)
  let C (n : ℕ) : Type u := ULift.{u} (CT (p^(t n).k))
  let _ (n : ℕ) : Nontrivial (C n) := by
    have hd : 1 < p^(t n).k := by
      simpa using (pow_lt_pow_right₀ hp.one_lt (t n).pos : p^0 < p^(t n).k)
    have := ct_nontrivial hd
    exact inferInstanceAs (Nontrivial (ULift (CT (p^(t n).k))))
  let pr (n : ℕ) : G →+ C n := AddEquiv.ulift.symm.toAddMonoidHom.comp (t n).pr
  let incl (n : ℕ) : C n →+ G := (t n).incl.comp AddEquiv.ulift.toAddMonoidHom
  apply assemble C pr incl
  · intro n y
    exact ULift.ext _ _ ((t n).sec y.down)
  · intro i j hij y
    exact ULift.ext _ _ (ht i j hij y.down)
  · intro x
    obtain ⟨j, rfl⟩ := ha x
    exact ⟨j, fun i hi => ULift.ext _ _ (hz i _ ⟨⟨j, Nat.lt_succ_of_le hi⟩, rfl⟩)⟩

open Classical in
theorem internalize {G J : Type} [AddCommGroup G] (L : J → Type)
    [∀ j, AddCommGroup (L j)] (hn : ∀ j, Nontrivial (L j))
    (e : DirectSum J L ≃+ G) :
    ∃ H : J → AddSubgroup G, (∀ j, H j ≠ ⊥) ∧ DirectSum.IsInternal H := by
  let f (j : J) : L j →+ G := e.toAddMonoidHom.comp (DirectSum.of L j)
  let H (j : J) := (f j).range
  have hf (j : J) : Injective (f j) := e.injective.comp (DirectSum.of_injective j)
  let F (j : J) : L j →+ H j := (f j).rangeRestrict
  have hFi (j : J) : Injective (F j) := fun _ _ h => hf j (congrArg Subtype.val h)
  have hFs (j : J) : Surjective (F j) := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  refine ⟨H, ?_, ?_⟩
  · intro j hj
    letI := hn j
    obtain ⟨x, hx⟩ := exists_ne (0 : L j)
    have hmem : f j x ∈ H j := ⟨x, rfl⟩
    have hz := AddSubgroup.mem_bot.mp (hj ▸ hmem)
    exact hx (hf j (hz.trans (map_zero (f j)).symm))
  · let Q := DirectSum.toAddMonoid (fun j => (H j).subtype)
    let T := DirectSum.map F
    have hT : Bijective T := ⟨(DirectSum.map_injective F).2 hFi, (DirectSum.map_surjective F).2 hFs⟩
    have he : Q.comp T = e.toAddMonoidHom := by
      apply DirectSum.addHom_ext
      intro j x
      change Q (DirectSum.map F (DirectSum.of L j x)) = _
      rw [DirectSum.map_of]
      exact DirectSum.toAddMonoid_of (fun j => (H j).subtype) j (F j x)
    change Bijective Q
    have hQT : Bijective (Q ∘ T) := by
      change Bijective (Q.comp T)
      rw [he]
      exact e.bijective
    exact ⟨hQT.1.of_comp_right hT.2, hQT.2.of_comp⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_422317.main := by
  intro p G _ _ _ hp h hr
  have hr' : OMA.IsRed G := by
    intro S hS
    obtain ⟨ds⟩ := hS
    apply hr S
    intro x hx n hn
    let y := ds.div ⟨x, hx⟩ n
    exact ⟨y, y.property, congrArg Subtype.val (ds.div_cancel ⟨x, hx⟩ (Nat.ne_of_gt hn))⟩
  obtain ⟨L, hL, hN, ⟨e⟩⟩ := OMA.decompose hp h hr'
  letI := hL
  obtain ⟨H, hH, hI⟩ := OMA.internalize L hN e.symm
  exact ⟨ℕ+, Infinite.of_injective Equiv.pnatEquivNat.symm Equiv.pnatEquivNat.symm.injective, H, hH, hI⟩