import OMAStatements.S_mo_263793
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

/- Crux. For every field K of characteristic different from two and all a b c : K
with (a,b,c) nonzero, there exist x y r s : K with
a*x*x + 2*b*x*y + c*y*y = 0,
a*r*r + 2*b*r*s + c*s*s = 0, and a*x*r + b*(x*s+y*r)+c*y*s ≠ 0
if and only if there exists d : K with d ≠ 0 and d*d = b*b-a*c. -/

open OMA.S_mo_263793
open scoped BigOperators

namespace OMA.MO263793
noncomputable section

abbrev asField {K : Type} (F : FieldData K) : Field K := by
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨F.inv⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  exact Field.ofMinimalAxioms K F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul F.mul_inv_cancel F.inv_zero F.left_distrib
    ⟨F.zero, F.one, F.zero_ne_one⟩

abbrev fd (K : Type) [Field K] [DecidableEq K] [NeZero (2 : K)] : FieldData K where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  decEq := inferInstance
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  inv_zero := inv_zero
  two_ne_zero := by rw [one_add_one_eq_two]; exact NeZero.ne _

variable {K : Type} [Field K] [DecidableEq K] [NeZero (2 : K)]

def bil (a b c x y r s : K) := a*x*r + b*(x*s+y*r) + c*y*s

theorem splitForm (a b c : K) :
    (∃ x y r s : K, bil a b c x y x y = 0 ∧ bil a b c r s r s = 0 ∧
      bil a b c x y r s ≠ 0) ↔ ∃ d : K, d ≠ 0 ∧ d*d = b*b-a*c := by
  constructor
  · rintro ⟨x,y,r,s,hx,hr,h⟩
    have he : bil a b c x y r s ^ 2 =
        (b*b-a*c)*(x*s-y*r)^2 + bil a b c x y x y * bil a b c r s r s := by
      unfold bil
      ring
    rw [hx, hr, mul_zero, add_zero] at he
    have hn : x*s-y*r ≠ 0 := by
      intro hh
      simp [hh, h] at he
    refine ⟨bil a b c x y r s / (x*s-y*r), div_ne_zero h hn, ?_⟩
    rw [← sq, div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  · rintro ⟨d,hd,he⟩
    by_cases ha : a = 0
    · subst a
      have hb : b ≠ 0 := by intro hb; simp [hb, hd] at he
      refine ⟨1,0,-c,2*b,?_,?_,?_⟩
      · simp [bil]
      · unfold bil; ring
      · simpa [bil, mul_assoc] using mul_ne_zero hb (mul_ne_zero (NeZero.ne (2:K)) hb)
    · refine ⟨-b+d,a,-b-d,a,?_,?_,?_⟩
      · calc
          _ = a*(a*c-b*b+d*d) := by unfold bil; ring
          _ = 0 := by rw [he]; ring
      · calc
          _ = a*(a*c-b*b+d*d) := by unfold bil; ring
          _ = 0 := by rw [he]; ring
      · have hh : bil a b c (-b+d) a (-b-d) a = -(2*a*d*d) := by
          calc
            _ = a*(a*c-b*b-d*d) := by unfold bil; ring
            _ = _ := by linear_combination a * he
        rw [hh]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne _) ha) hd) hd)

theorem conicEquiv :
    ∃ eC : Proj1 (fd K) ≃ ConicLocus (fd K),
      ∀ u : NonzeroVec2 (fd K),
        eC (Quot.mk _ u) = Quot.mk _ ⟨veroneseVec (fd K) u, by
          change u.1.1*u.1.1*(u.1.2*u.1.2) = (u.1.1*u.1.2)*(u.1.1*u.1.2)
          ring⟩ := by
  let V (u : NonzeroVec2 (fd K)) : { w : NonzeroVec3 (fd K) // OnConicVec (fd K) w } :=
    ⟨veroneseVec (fd K) u, by
      change u.1.1*u.1.1*(u.1.2*u.1.2) = (u.1.1*u.1.2)*(u.1.1*u.1.2)
      ring⟩
  have vr (u v : NonzeroVec2 (fd K)) (h : Proj1Rel (fd K) u v) :
      Proj2Rel (fd K) (V u).1 (V v).1 := by
    rcases h with ⟨t, ht, h₁, h₂⟩
    change u.1.1 = t*v.1.1 at h₁
    change u.1.2 = t*v.1.2 at h₂
    refine ⟨t*t, mul_ne_zero ht ht, ?_, ?_, ?_⟩
    all_goals dsimp [V, veroneseVec]; simp only [h₁, h₂] <;> ring
  let U (v : { w : NonzeroVec3 (fd K) // OnConicVec (fd K) w }) : NonzeroVec2 (fd K) :=
    if h : v.1.1.1 ≠ 0 then ⟨(v.1.1.1,v.1.1.2.1), Or.inl h⟩
    else ⟨(0,1), Or.inr one_ne_zero⟩
  have ur (u v : { w : NonzeroVec3 (fd K) // OnConicVec (fd K) w })
      (h : Proj2Rel (fd K) u.1 v.1) : Proj1Rel (fd K) (U u) (U v) := by
    rcases h with ⟨t, ht, h₁, h₂, h₃⟩
    change u.1.1.1 = t*v.1.1.1 at h₁
    have hz : u.1.1.1 ≠ 0 ↔ v.1.1.1 ≠ 0 := by
      rw [h₁, mul_ne_zero_iff]
      simp [ht]
    by_cases hv : v.1.1.1 ≠ 0
    · dsimp only [U]; rw [dif_pos (hz.mpr hv), dif_pos hv]
      exact ⟨t, ht, h₁, h₂⟩
    · dsimp only [U]; rw [dif_neg (mt hz.mp hv), dif_neg hv]
      exact ⟨1, one_ne_zero, (one_mul (0:K)).symm, (one_mul (1:K)).symm⟩
  refine ⟨⟨Quot.lift (fun u => Quot.mk _ (V u)) (fun a b h => Quot.sound (vr a b h)),
    Quot.lift (fun v => Quot.mk _ (U v)) (fun a b h => Quot.sound (ur a b h)),
    ?_, ?_⟩, fun _ => rfl⟩
  · intro q
    induction q using Quot.ind with
    | _ u =>
      apply Quot.sound
      change Proj1Rel (fd K) (U (V u)) u
      by_cases h : u.1.1 = 0
      · have hn : u.1.2 ≠ 0 := u.2.resolve_left (not_not_intro h)
        have hz : (V u).1.1.1 = 0 := by change u.1.1*u.1.1 = 0; simp [h]
        dsimp only [U]; rw [dif_neg (not_not_intro hz)]
        refine ⟨u.1.2⁻¹, inv_ne_zero hn, ?_, ?_⟩
        · change 0 = u.1.2⁻¹*u.1.1
          simp [h]
        · exact (inv_mul_cancel₀ hn).symm
      · have hv : (V u).1.1.1 ≠ 0 := mul_ne_zero h h
        dsimp only [U]; rw [dif_pos hv]
        exact ⟨u.1.1, h, rfl, rfl⟩
  · intro q
    induction q using Quot.ind with
    | _ v =>
      apply Quot.sound
      change Proj2Rel (fd K) (V (U v)).1 v.1
      have hc : v.1.1.1*v.1.1.2.2 = v.1.1.2.1*v.1.1.2.1 := v.2
      by_cases ha : v.1.1.1 = 0
      · have hb : v.1.1.2.1 = 0 := by simpa [ha, eq_comm] using hc
        have hn : v.1.1.2.2 ≠ 0 := (v.1.2.resolve_left (not_not_intro ha)).resolve_left (not_not_intro hb)
        dsimp only [U]; rw [dif_neg (not_not_intro ha)]
        refine ⟨v.1.1.2.2⁻¹, inv_ne_zero hn, ?_, ?_, ?_⟩
        · change (0:K)*0 = _; simp [ha]
        · change (0:K)*1 = _; simp [hb]
        · change (1:K)*1 = _; simp [hn]
      · dsimp only [U]; rw [dif_pos ha]
        exact ⟨v.1.1.1, ha, rfl, rfl, hc.symm⟩


def bounded (K : Type) [Field K] (N : Nat) : Submodule K (Nat → Nat → K) where
  carrier := {f | ∀ i j, N ≤ i+j → f i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i j h
    change f i j + g i j = 0
    rw [hf i j h, hg i j h, add_zero]
  smul_mem' := by
    intro c f hf i j h
    change c * f i j = 0
    rw [hf i j h, mul_zero]

abbrev P (K : Type) [Field K] (N : Nat) := ↥(bounded K N)

def pol {N : Nat} (p : P K N) : TruncPoly (fd K) N := ⟨p.1, p.2⟩

def pack {N : Nat} (p : TruncPoly (fd K) N) : P K N := ⟨p.coeff, p.zero_above⟩

@[simp] theorem pol_pack {N : Nat} (p : TruncPoly (fd K) N) : pol (pack p) = p := by cases p; rfl

@[simp] theorem pack_pol {N : Nat} (p : P K N) : pack (pol p) = p := rfl

@[simp] theorem pol_zero {N : Nat} : pol (0 : P K N) = tpZero (fd K) N := rfl
@[simp] theorem pol_add {N : Nat} (f g : P K N) :
    pol (f+g) = tpAdd (fd K) N (pol f) (pol g) := rfl
@[simp] theorem pol_smul {N : Nat} (c : K) (f : P K N) :
    pol (c • f) = tpSmul (fd K) N c (pol f) := rfl
@[simp] theorem pol_sub {N : Nat} (f g : P K N) :
    pol (f-g) = tpSub (fd K) N (pol f) (pol g) := by
  have h : ∀ i j, (f-g).1 i j = f.1 i j + -(g.1 i j) := by
    intro i j; change f.1 i j - g.1 i j = _; rw [sub_eq_add_neg]
  apply (fun x y => by cases x; cases y; simp_all : ∀ x y : TruncPoly (fd K) N, x.coeff = y.coeff → x = y)
  exact funext fun i => funext fun j => h i j

def cf {N : Nat} (i j : Nat) : P K N →ₗ[K] K where
  toFun f := f.1 i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mon {N : Nat} (i j : Nat) : P K N :=
  ⟨fun a b => if a = i ∧ b = j ∧ i+j < N then 1 else 0, by
    intro a b h
    exact if_neg (by omega)⟩

@[simp] theorem cf_mon {N : Nat} (i j a b : Nat) :
    cf a b (mon (K := K) (N := N) i j) = if a = i ∧ b = j ∧ i+j < N then 1 else 0 := rfl

@[simp] theorem cf_pol {N : Nat} (i j : Nat) (f : P K N) :
    (pol f).coeff i j = cf i j f := rfl

def pmul {N : Nat} (f g : P K N) : P K N := pack (tpMul (fd K) N (pol f) (pol g))

theorem sum_range_data (m : Nat) (g : Nat → K) :
    natSum (fd K) m g = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp [natSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem cf_pmul {N : Nat} (f g : P K N) (i j : Nat) :
    cf i j (pmul f g) = if i+j < N then
      ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
        cf a b f * cf (i-a) (j-b) g
      else 0 := by
  simp only [cf, pmul, pack, tpMul, pol, LinearMap.coe_mk, AddHom.coe_mk, sum_range_data]

theorem pmul_mon_left {N : Nat} (a b : Nat) (f : P K N) (i j : Nat) :
    cf i j (pmul (mon a b) f) =
      if a ≤ i ∧ b ≤ j ∧ i+j < N then cf (i-a) (j-b) f else 0 := by
  rw [cf_pmul]
  by_cases hd : i+j < N
  · rw [if_pos hd]
    by_cases h : a ≤ i ∧ b ≤ j
    · rw [if_pos ⟨h.1,h.2,hd⟩]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [show a+b < N by omega]
        · intro z _ hz; simp [hz]
        · intro hb; simp at hb; omega
      · intro z _ hz; simp [hz]
      · intro ha; simp at ha; omega
    · rw [if_neg (fun hh => h ⟨hh.1,hh.2.1⟩)]
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      have hn : ¬(x = a ∧ y = b ∧ a+b < N) := by
        simp only [Finset.mem_range] at hx hy
        omega
      simp [hn]
  · simp [hd]

theorem pmul_mon_mon {N a b c d : Nat} (h : a+b+c+d < N) :
    pmul (mon (K := K) (N := N) a b) (mon c d) = mon (a+c) (b+d) := by
  apply Subtype.ext
  funext i j
  change cf i j (pmul (mon a b) (mon c d)) = cf i j (mon (a+c) (b+d))
  simp only [pmul_mon_left, cf_mon]
  have he : (a ≤ i ∧ b ≤ j ∧ i+j < N) ∧
      (i-a = c ∧ j-b = d ∧ c+d < N) ↔ i = a+c ∧ j = b+d ∧ a+c+(b+d) < N := by omega
  simp only [← he]
  split <;> simp_all

def lin {N : Nat} : P K N →ₗ[K] (Fin 3 → K) :=
  LinearMap.pi fun i => if i.val = 0 then cf 0 0 else if i.val = 1 then cf 1 0 else cf 0 1

theorem lin_zero_iff {N : Nat} (f : P K N) :
    lin f = 0 ↔ cf 0 0 f = 0 ∧ cf 1 0 f = 0 ∧ cf 0 1 f = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨h0,h1,h2⟩
    ext i
    fin_cases i
    exacts [h0,h1,h2]

theorem lin_surj {N : Nat} (hN : 2 ≤ N) :
    Function.Surjective (lin : P K N →ₗ[K] (Fin 3 → K)) := by
  intro v
  refine ⟨v 0 • mon 0 0 + v 1 • mon 1 0 + v 2 • mon 0 1, ?_⟩
  ext i
  fin_cases i
  · simp [lin, show 0 < N by omega]
  · simp [lin, show 1 < N by omega]
  · simp [lin, show 1 < N by omega]

theorem idealMap {n : Nat} (I : PunctualIdeal (fd K) n) :
    ∃ π : P K (max n 2) →ₗ[K] (Fin n → K),
      Function.Surjective π ∧ ∀ f, I.mem (pol f) ↔ π f = 0 := by
  obtain ⟨π, ha, hs, hm, hsurj⟩ := I.colength
  let p : P K (max n 2) →ₗ[K] (Fin n → K) :=
    { toFun := fun f => π (pol f)
      map_add' := fun f g => ha (pol f) (pol g)
      map_smul' := fun c f => hs c (pol f) }
  exact ⟨p, fun v => let ⟨f,h⟩ := hsurj v; ⟨pack f, by change π (pol (pack f)) = v; rwa [pol_pack]⟩, fun f => hm (pol f)⟩

def descend {R : Type} [Field R] {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (p : A →ₗ[R] B) (hp : Function.Surjective p)
    (q : A →ₗ[R] C) (h : p.ker ≤ q.ker) : B →ₗ[R] C :=
  (p.ker.liftQ q h).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap

@[simp] theorem descend_apply {R : Type} [Field R] {A B C : Type}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (p : A →ₗ[R] B) (hp : Function.Surjective p)
    (q : A →ₗ[R] C) (h : p.ker ≤ q.ker) (f : A) :
    descend p hp q h (p f) = q f := by
  change p.ker.liftQ q h ((p.quotKerEquivOfSurjective hp).symm (p f)) = _
  rw [show (p.quotKerEquivOfSurjective hp).symm (p f) = p.ker.mkQ f from
    (LinearEquiv.symm_apply_eq _).mpr rfl]
  rfl

theorem linFactors {n : Nat} (I : PunctualIdeal (fd K) n)
    (hn : IsNonCurvilinear (fd K) n I) :
    ∃ (p : P K (max n 2) →ₗ[K] (Fin n → K)) (q : (Fin n → K) →ₗ[K] (Fin 3 → K)),
      Function.Surjective p ∧ Function.Surjective q ∧
      (∀ f, I.mem (pol f) ↔ p f = 0) ∧ ∀ f, q (p f) = lin f := by
  obtain ⟨p, hp, hm⟩ := idealMap I
  have h : p.ker ≤ (lin (K := K)).ker := by
    intro f hf
    have hI := (hm f).mpr hf
    exact (lin_zero_iff f).mpr ⟨I.in_max _ hI, hn _ hI⟩
  refine ⟨p, descend p hp lin h, hp, ?_, hm, descend_apply p hp lin h⟩
  intro y
  obtain ⟨f,hf⟩ := lin_surj (K := K) (N := max n 2) (le_max_right n 2) y
  exact ⟨p f, (descend_apply p hp lin h f).trans hf⟩

theorem minLength {n : Nat} (x : NonCurvilinearLocus (fd K) n) : 3 ≤ n := by
  induction x using Quot.ind with
  | _ I =>
    obtain ⟨p,q,hp,hq,hm,he⟩ := linFactors I.1 I.2
    simpa using LinearMap.finrank_le_finrank_of_surjective hq

theorem memThree (I : PunctualIdeal (fd K) 3) (hI : IsNonCurvilinear (fd K) 3 I)
    (f : TruncPoly (fd K) 3) : I.mem f ↔ mSq3Mem (fd K) f := by
  obtain ⟨p,q,hp,hq,hm,he⟩ := linFactors I hI
  have hqi : Function.Injective q := LinearMap.injective_iff_surjective.mpr hq
  rw [← pol_pack f, hm]
  change p (pack f) = 0 ↔ cf 0 0 (pack f) = 0 ∧ cf 1 0 (pack f) = 0 ∧ cf 0 1 (pack f) = 0
  rw [← lin_zero_iff]
  constructor
  · intro h
    rw [← he, h, map_zero]
  · intro h
    apply hqi
    rw [he, h, map_zero]

theorem cf_small {N : Nat} (f g : P K N) (hN : 2 ≤ N) :
    cf 0 0 (pmul f g) = cf 0 0 f * cf 0 0 g ∧
    cf 1 0 (pmul f g) = cf 0 0 f * cf 1 0 g + cf 1 0 f * cf 0 0 g ∧
    cf 0 1 (pmul f g) = cf 0 0 f * cf 0 1 g + cf 0 1 f * cf 0 0 g := by
  simp [cf_pmul, of_decide_eq_true (rfl : decide (0 < 2) = true), show 0 < N by omega,
    show 1 < N by omega, Finset.sum_range_succ]

theorem cf_quad {N : Nat} (f g : P K N) (hN : 3 ≤ N) :
    cf 2 0 (pmul f g) = cf 0 0 f * cf 2 0 g + cf 1 0 f * cf 1 0 g + cf 2 0 f * cf 0 0 g ∧
    cf 1 1 (pmul f g) = cf 0 0 f * cf 1 1 g + cf 0 1 f * cf 1 0 g +
        cf 1 0 f * cf 0 1 g + cf 1 1 f * cf 0 0 g ∧
    cf 0 2 (pmul f g) = cf 0 0 f * cf 0 2 g + cf 0 1 f * cf 0 1 g + cf 0 2 f * cf 0 0 g := by
  simp [cf_pmul, show 2 < N by omega, Finset.sum_range_succ, add_assoc]

def kerIdeal {n : Nat} (p : P K (max n 2) →ₗ[K] (Fin n → K))
    (hp : Function.Surjective p)
    (hm : ∀ r f, p f = 0 → p (pmul r f) = 0)
    (hc : ∀ f, p f = 0 → cf 0 0 f = 0) : PunctualIdeal (fd K) n where
  mem f := p (pack f) = 0
  zero_mem := p.map_zero
  add_mem := fun f g hf hg => by
    change p (pack f + pack g) = 0
    rw [map_add, hf, hg, add_zero]
  smul_mem := fun c f hf => by
    change p (c • pack f) = 0
    rw [map_smul, hf, smul_zero]
  mul_mem := fun r f hf => by simpa [pmul] using hm (pack r) (pack f) hf
  in_max := fun f hf => hc (pack f) hf
  colength := ⟨fun f => p (pack f), fun f g => by
      change p (pack f + pack g) = p (pack f) + p (pack g)
      exact p.map_add (pack f) (pack g), fun c f => by
      change p (c • pack f) = c • p (pack f)
      exact p.map_smul c (pack f),
    fun _ => Iff.rfl, fun v => let ⟨f,h⟩ := hp v; ⟨pol f, by simpa using h⟩⟩

def idealThree : PunctualIdeal (fd K) 3 :=
  kerIdeal lin (lin_surj (by omega))
    (fun r f h => by
      obtain ⟨hc,hx,hy⟩ := (lin_zero_iff f).mp h
      obtain ⟨e0,ex,ey⟩ := cf_small r f (by omega)
      exact (lin_zero_iff _).mpr (by simp [e0, ex, ey, hc, hx, hy]))
    (fun f h => ((lin_zero_iff f).mp h).1)

theorem lengthThree :
    ∃ (m3 : PunctualIdeal (fd K) 3) (hm3 : IsNonCurvilinear (fd K) 3 m3),
      (∀ f, m3.mem f ↔ mSq3Mem (fd K) f) ∧
        ∀ x : NonCurvilinearLocus (fd K) 3, x = Quot.mk _ ⟨m3, hm3⟩ := by
  have hm (f : TruncPoly (fd K) 3) : idealThree.mem f ↔ mSq3Mem (fd K) f :=
    by
      unfold idealThree kerIdeal mSq3Mem
      exact lin_zero_iff (pack f)
  refine ⟨idealThree, fun f h => ((hm f).mp h).2, hm, ?_⟩
  intro x
  induction x using Quot.ind with
  | _ I =>
    apply Quot.sound
    exact fun f => (memThree I.1 I.2 f).trans (hm f).symm


theorem cf_mono_add {N : Nat} (i j a b : Nat) (f g : P K N) :
    cf i j (pmul (mon a b) (f+g)) =
      cf i j (pmul (mon a b) f) + cf i j (pmul (mon a b) g) := by
  simp only [pmul_mon_left, map_add]
  split <;> simp

def mulMon {N : Nat} (a b : Nat) : P K N →ₗ[K] P K N where
  toFun f := pmul (mon a b) f
  map_add' f g := by
    apply Subtype.ext
    funext i j
    exact cf_mono_add i j a b f g
  map_smul' c f := by
    apply Subtype.ext
    funext i j
    change cf i j (pmul (mon a b) (c • f)) = c * cf i j (pmul (mon a b) f)
    simp only [pmul_mon_left, map_smul, smul_eq_mul]
    split <;> simp

theorem pmul_mon_vanish {N a b c d : Nat} (h : N ≤ a+b+c+d) :
    pmul (mon (K := K) (N := N) a b) (mon c d) = 0 := by
  apply Subtype.ext
  funext i j
  change cf i j (pmul (mon a b) (mon c d)) = 0
  simp only [pmul_mon_left, cf_mon]
  split_ifs <;> first | rfl | omega

def wt (v : NonzeroVec3 (fd K)) {N : Nat} : P K N →ₗ[K] K :=
  v.1.1 • cf 2 0 + v.1.2.1 • cf 1 1 + v.1.2.2 • cf 0 2

@[simp] theorem wt_apply (v : NonzeroVec3 (fd K)) {N : Nat} (f : P K N) :
    wt v f = v.1.1 * cf 2 0 f + v.1.2.1 * cf 1 1 f + v.1.2.2 * cf 0 2 f := rfl

def eval4 (v : NonzeroVec3 (fd K)) : P K 4 →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun i => if i.val = 0 then cf 0 0 else if i.val = 1 then cf 1 0
    else if i.val = 2 then cf 0 1 else wt v

theorem eval4_eq (v : NonzeroVec3 (fd K)) (f g : P K 4) :
    eval4 v f = eval4 v g ↔
      cf 0 0 f = cf 0 0 g ∧ cf 1 0 f = cf 1 0 g ∧ cf 0 1 f = cf 0 1 g ∧ wt v f = wt v g := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

def top4 (v : NonzeroVec3 (fd K)) : P K 4 :=
  if _ : v.1.1 ≠ 0 then v.1.1⁻¹ • mon 2 0
  else if _ : v.1.2.1 ≠ 0 then v.1.2.1⁻¹ • mon 1 1
  else v.1.2.2⁻¹ • mon 0 2

theorem top4_coords (v : NonzeroVec3 (fd K)) :
    cf 0 0 (top4 v) = 0 ∧ cf 1 0 (top4 v) = 0 ∧ cf 0 1 (top4 v) = 0 ∧ wt v (top4 v) = 1 := by
  by_cases ha : v.1.1 ≠ 0
  · simp [top4, ha, inv_mul_cancel₀ ha]
  · by_cases hb : v.1.2.1 ≠ 0
    · simp [top4, ha, hb, inv_mul_cancel₀ hb]
    · have hc : v.1.2.2 ≠ 0 := (v.2.resolve_left (fun h => ha h)).resolve_left (fun h => hb h)
      simp [top4, ha, hb, inv_mul_cancel₀ hc]

def rep4 (v : NonzeroVec3 (fd K)) (d x y w : K) : P K 4 :=
  d • mon 0 0 + x • mon 1 0 + y • mon 0 1 + w • top4 v

theorem rep4_coords (v : NonzeroVec3 (fd K)) (d x y w : K) :
    cf 0 0 (rep4 v d x y w) = d ∧ cf 1 0 (rep4 v d x y w) = x ∧
    cf 0 1 (rep4 v d x y w) = y ∧ wt v (rep4 v d x y w) = w := by
  obtain ⟨hz,hx,hy,hw⟩ := top4_coords v
  refine ⟨?_,?_,?_,?_⟩
  · simp [rep4, hz]
  · simp [rep4, hx]
  · simp [rep4, hy]
  · simp only [rep4, map_add, map_smul, hw, smul_eq_mul]
    simp [wt_apply]

theorem eval4_surj (v : NonzeroVec3 (fd K)) : Function.Surjective (eval4 v) := by
  intro x
  refine ⟨rep4 v (x 0) (x 1) (x 2) (x 3), ?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := rep4_coords v (x 0) (x 1) (x 2) (x 3)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem eval4_zero (v : NonzeroVec3 (fd K)) (f : P K 4) :
    eval4 v f = 0 ↔ cf 0 0 f = 0 ∧ cf 1 0 f = 0 ∧ cf 0 1 f = 0 ∧ wt v f = 0 := by
  rw [← (eval4 v).map_zero, eval4_eq]
  simp

theorem wt_mul (v : NonzeroVec3 (fd K)) (f g : P K 4) :
    wt v (pmul f g) = cf 0 0 f * wt v g + cf 0 0 g * wt v f +
      bil v.1.1 v.1.2.1 v.1.2.2 (cf 1 0 f) (cf 0 1 f) (cf 1 0 g) (cf 0 1 g) := by
  obtain ⟨h1,h2,h3⟩ := cf_quad f g (by omega)
  simp only [wt_apply, h1, h2, h3, bil]
  ring

def mkFour (v : NonzeroVec3 (fd K)) : PunctualIdeal (fd K) 4 :=
  kerIdeal (eval4 v) (eval4_surj v)
    (fun r f h => by
      obtain ⟨h0,hx,hy,hw⟩ := (eval4_zero v f).mp h
      obtain ⟨e0,ex,ey⟩ := cf_small r f (by omega)
      exact (eval4_zero _ _).mpr (by simp only [e0, ex, ey, wt_mul, h0, hx, hy, hw, bil, mul_zero, zero_mul, add_zero, zero_add, and_self]))
    (fun f h => ((eval4_zero v f).mp h).1)

theorem mkFour_mem (v : NonzeroVec3 (fd K)) (f : TruncPoly (fd K) 4) :
    (mkFour v).mem f ↔ idealABCMem (fd K) v f := by
  unfold mkFour kerIdeal idealABCMem
  exact eval4_zero v (pack f)

theorem mkFour_nc (v : NonzeroVec3 (fd K)) : IsNonCurvilinear (fd K) 4 (mkFour v) :=
  fun f h => let hh := (mkFour_mem v f).mp h; ⟨hh.2.1,hh.2.2.1⟩

theorem mkFour_sub (v : NonzeroVec3 (fd K)) (f g : P K 4) :
    (mkFour v).mem (tpSub (fd K) 4 (pol f) (pol g)) ↔ eval4 v f = eval4 v g := by
  rw [← pol_sub]
  unfold mkFour kerIdeal
  change eval4 v (pack (pol (f-g))) = 0 ↔ _
  rw [pack_pol (K := K), map_sub, sub_eq_zero]

theorem pol4_expand (f : P K 4) :
    f = cf 0 0 f • mon 0 0 + cf 1 0 f • mon 1 0 + cf 0 1 f • mon 0 1 +
      cf 2 0 f • mon 2 0 + cf 1 1 f • mon 1 1 + cf 0 2 f • mon 0 2 +
      cf 3 0 f • mon 3 0 + cf 2 1 f • mon 2 1 + cf 1 2 f • mon 1 2 +
      cf 0 3 f • mon 0 3 := by
  apply Subtype.ext
  funext i j
  change cf i j f = cf i j (cf 0 0 f • mon 0 0 + cf 1 0 f • mon 1 0 + cf 0 1 f • mon 0 1 +
      cf 2 0 f • mon 2 0 + cf 1 1 f • mon 1 1 + cf 0 2 f • mon 0 2 +
      cf 3 0 f • mon 3 0 + cf 2 1 f • mon 2 1 + cf 1 2 f • mon 1 2 + cf 0 3 f • mon 0 3)
  by_cases h : i+j < 4
  · have hi : i < 4 := by omega
    have hj : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp_all
  · have hz (a b : Nat) (ha : a+b < 4) : cf i j (mon (K := K) (N := 4) a b) = 0 := by
      rw [cf_mon, if_neg (by omega)]
    have hf : cf i j f = 0 := f.2 i j (by omega)
    simp [hf, hz]

theorem lengthFourCover (I : PunctualIdeal (fd K) 4) (hI : IsNonCurvilinear (fd K) 4 I) :
    ∃ v : NonzeroVec3 (fd K), IdealEq (fd K) 4 I (mkFour v) := by
  obtain ⟨p,q,hp,hq,hm,he⟩ := linFactors I hI
  have hd : Module.finrank K ↥q.ker = 1 := by
    have h := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hq, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  let e : ↥q.ker ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by simpa using hd)
  let low : P K 4 →ₗ[K] P K 4 :=
    (cf 0 0).smulRight (mon 0 0) + (cf 1 0).smulRight (mon 1 0) +
      (cf 0 1).smulRight (mon 0 1)
  have low_cf (f : P K 4) :
      cf 0 0 (low f) = cf 0 0 f ∧ cf 1 0 (low f) = cf 1 0 f ∧ cf 0 1 (low f) = cf 0 1 f := by
    change _ = _ ∧ _ = _ ∧ _ = _
    simp [low, LinearMap.add_apply]
  let j : P K 4 →ₗ[K] ↥q.ker :=
    (p.comp (LinearMap.id - low)).codRestrict q.ker (fun f => by
      change q (p (f-low f)) = 0
      rw [he, lin_zero_iff]
      obtain ⟨h0,h1,h2⟩ := low_cf f
      simp [h0,h1,h2])
  let L := e.toLinearMap.comp j
  have Lj (f : P K 4) (hf : lin f = 0) : L f = 0 ↔ p f = 0 := by
    obtain ⟨h0,h1,h2⟩ := (lin_zero_iff f).mp hf
    have hz : low f = 0 := by simp [low, LinearMap.add_apply, h0,h1,h2]
    change e (j f) = 0 ↔ p f = 0
    rw [← e.map_zero, e.injective.eq_iff]
    change j f = 0 ↔ p f = 0
    rw [← Subtype.coe_inj]
    change p (f-low f) = 0 ↔ p f = 0
    rw [hz,sub_zero]
  have Lnon (f : P K 4) : p f = 0 ↔ lin f = 0 ∧ L f = 0 := by
    constructor
    · intro h
      have hz : lin f = 0 := by rw [← he, h, map_zero]
      exact ⟨hz,(Lj f hz).mpr h⟩
    · rintro ⟨hz,hL⟩
      exact (Lj f hz).mp hL
  have cube {a b c d : Nat} (hab : a+b = 1) (hcd : c+d = 2) :
      L (mon (a+c) (b+d)) = 0 := by
    let m : P K 4 := mon c d
    let z : P K 4 := mon (a+c) (b+d)
    have hmlin : lin m = 0 := by
      rw [lin_zero_iff]
      unfold m
      simp only [cf_mon]
      repeat' constructor
      all_goals exact if_neg (by omega)
    have hzlin : lin z = 0 := by
      rw [lin_zero_iff]
      unfold z
      simp only [cf_mon]
      repeat' constructor
      all_goals exact if_neg (by omega)
    by_contra hz
    let t := L m / L z
    have hx : p (m-t • z) = 0 := by
      apply (Lnon _).mpr
      have hzz : L z ≠ 0 := hz
      simp [hmlin,hzlin,t,smul_eq_mul,div_mul_cancel₀ _ hzz]
    have hy := I.mul_mem (pol (mon a b)) _ ((hm _).mpr hx)
    have hres : mulMon a b (m-t • z) = z := by
      rw [map_sub, map_smul]
      change pmul (mon a b) m - t • pmul (mon a b) z = z
      rw [show pmul (mon a b) m = z from pmul_mon_mon (by omega),
        show pmul (mon a b) z = 0 from pmul_mon_vanish (by omega), smul_zero, sub_zero]
    change I.mem (pol (mulMon a b (m-t • z))) at hy
    rw [hres] at hy
    exact hz ((Lj z hzlin).mpr ((hm z).mp hy))
  have h30 : L (mon 3 0) = 0 := cube (a := 1) (b := 0) (c := 2) (d := 0) rfl rfl
  have h21 : L (mon 2 1) = 0 := cube (a := 0) (b := 1) (c := 2) (d := 0) rfl rfl
  have h12 : L (mon 1 2) = 0 := cube (a := 1) (b := 0) (c := 0) (d := 2) rfl rfl
  have h03 : L (mon 0 3) = 0 := cube (a := 0) (b := 1) (c := 0) (d := 2) rfl rfl
  have form (f : P K 4) (hf : lin f = 0) :
      L f = L (mon 2 0)*cf 2 0 f + L (mon 1 1)*cf 1 1 f + L (mon 0 2)*cf 0 2 f := by
    obtain ⟨h0,h1,h2⟩ := (lin_zero_iff f).mp hf
    conv_lhs => rw [pol4_expand f]
    simp [h0,h1,h2,h30,h21,h12,h03, smul_eq_mul, mul_comm]
  have hn : L (mon 2 0) ≠ 0 ∨ L (mon 1 1) ≠ 0 ∨ L (mon 0 2) ≠ 0 := by
    by_contra! hz
    have hq0 : q.ker = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨f,rfl⟩ := hp x
      have hf : lin f = 0 := by rw [← he]; exact hx
      exact (Lj f hf).mp (by simp [form f hf,hz.1,hz.2.1,hz.2.2])
    rw [hq0, finrank_bot] at hd
    omega
  let v : NonzeroVec3 (fd K) := ⟨(L (mon 2 0), L (mon 1 1), L (mon 0 2)), hn⟩
  refine ⟨v, fun f => ?_⟩
  rw [← pol_pack f, hm, Lnon]
  change (lin (pack f) = 0 ∧ L (pack f) = 0) ↔ eval4 v (pack f) = 0
  rw [eval4_zero]
  rw [show (cf 0 0 (pack f) = 0 ∧ cf 1 0 (pack f) = 0 ∧ cf 0 1 (pack f) = 0 ∧ wt v (pack f) = 0) ↔
      (lin (pack f) = 0 ∧ wt v (pack f) = 0) by rw [lin_zero_iff]; tauto]
  exact and_congr_right (fun h => by rw [form _ h]; rfl)


theorem same_four (u v : NonzeroVec3 (fd K)) :
    IdealEq (fd K) 4 (mkFour u) (mkFour v) ↔ Proj2Rel (fd K) u v := by
  constructor
  · intro h
    let t := wt u (top4 v)
    have hv := top4_coords v
    have form (f : P K 4) (hl : lin f = 0) : wt u f = t * wt v f := by
      obtain ⟨h0,h1,h2⟩ := (lin_zero_iff f).mp hl
      have hz : (mkFour v).mem (pol (f - wt v f • top4 v)) := by
        change eval4 v (f - wt v f • top4 v) = 0
        rw [eval4_zero]
        simp only [map_sub, map_smul, h0,h1,h2,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,
          smul_eq_mul, mul_zero, mul_one, sub_self, and_self]
      have hu := (h _).mpr hz
      change eval4 u (f - wt v f • top4 v) = 0 at hu
      rw [eval4_zero] at hu
      simpa only [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm (wt v f)] using hu.2.2.2
    have he (i j : Nat) (hi : i+j = 2) : wt u (mon (N := 4) i j) = t * wt v (mon (N := 4) i j) := by
      apply form
      rw [lin_zero_iff]
      simp only [cf_mon]
      repeat' constructor
      all_goals exact if_neg (by omega)
    have ht : t ≠ 0 := by
      intro hz
      have hh := form (top4 u) ((lin_zero_iff _).mpr
        ⟨(top4_coords u).1,(top4_coords u).2.1,(top4_coords u).2.2.1⟩)
      simp [hz, (top4_coords u).2.2.2] at hh
    exact ⟨t, ht, by simpa using he 2 0 rfl, by simpa using he 1 1 rfl,
      by simpa using he 0 2 rfl⟩
  · rintro ⟨t,ht,ha,hb,hc⟩ f
    simp only [mkFour_mem, idealABCMem]
    change u.1.1 = t*v.1.1 at ha
    change u.1.2.1 = t*v.1.2.1 at hb
    change u.1.2.2 = t*v.1.2.2 at hc
    change (_ ∧ _ ∧ _ ∧ u.1.1 * f.coeff 2 0 + u.1.2.1*f.coeff 1 1 + u.1.2.2*f.coeff 0 2 = 0) ↔ _
    rw [ha,hb,hc, mul_assoc, mul_assoc, mul_assoc, ← mul_add, ← mul_add]
    simp only [mul_eq_zero, or_iff_right ht]

theorem planeEquiv :
    ∃ e : NonCurvilinearLocus (fd K) 4 ≃ Proj2 (fd K),
      ∀ v, e (Quot.mk _ ⟨mkFour v, mkFour_nc v⟩) = Quot.mk _ v := by
  let inv : Proj2 (fd K) → NonCurvilinearLocus (fd K) 4 :=
    Quot.lift (fun v => Quot.mk _ ⟨mkFour v, mkFour_nc v⟩)
      (fun a b h => Quot.sound ((same_four a b).mpr h))
  have hs : Function.Surjective inv := by
    intro q
    induction q using Quot.ind with
    | _ I =>
      obtain ⟨v,hv⟩ := lengthFourCover I.1 I.2
      exact ⟨Quot.mk _ v, (Quot.sound (a := I) (b := ⟨mkFour v, mkFour_nc v⟩) hv).symm⟩
  have hi : Function.Injective inv := by
    intro a b h
    induction a using Quot.ind with
    | _ u =>
      induction b using Quot.ind with
      | _ v =>
        apply Quot.sound
        apply (same_four u v).mp
        exact Quotient.exact (s := {
          r := fun a b : { I : PunctualIdeal (fd K) 4 // IsNonCurvilinear (fd K) 4 I } =>
            IdealEq (fd K) 4 a.1 b.1
          iseqv := ⟨fun _ _ => Iff.rfl, fun h2 f => (h2 f).symm,
            fun h2 h3 f => (h2 f).trans (h3 f)⟩ }) h
  let e := Equiv.ofBijective inv ⟨hi,hs⟩
  exact ⟨e.symm, fun v => e.symm_apply_apply (Quot.mk _ v)⟩

theorem socle_sub {n : Nat} (p : P K (max n 2) →ₗ[K] (Fin n → K))
    (hp : Function.Surjective p)
    (hm : ∀ r f, p f = 0 → p (pmul r f) = 0)
    (hc : ∀ f, p f = 0 → cf 0 0 f = 0) (f g : P K (max n 2)) :
    (kerIdeal p hp hm hc).mem (tpSub (fd K) _ (pol f) (pol g)) ↔ p f = p g := by
  rw [← pol_sub]
  change p (pack (pol (f-g))) = 0 ↔ _
  rw [pack_pol (K := K), map_sub, sub_eq_zero]

theorem socle_dimensions {n : Nat} (I : PunctualIdeal (fd K) n) (p : P K (max n 2) →ₗ[K] (Fin n → K))
    (hm : ∀ f, I.mem (pol f) ↔ p f = 0) :
    (SocleDimOne (fd K) n I ↔ ∃ s : P K (max n 2), p s ≠ 0 ∧ InSocle (fd K) n I (pol s) ∧
      ∀ f, InSocle (fd K) n I (pol f) → ∃ c : K, p f = c • p s) ∧
    (SocleDimTwo (fd K) n I ↔ ∃ s t : P K (max n 2), InSocle (fd K) n I (pol s) ∧
      InSocle (fd K) n I (pol t) ∧ (∀ a b : K, a • p s + b • p t = 0 → a = 0 ∧ b = 0) ∧
      ∀ f, InSocle (fd K) n I (pol f) → ∃ a b : K, p f = a • p s + b • p t) := by
  have hsub (f g : P K (max n 2)) :
      I.mem (tpSub (fd K) _ (pol f) (pol g)) ↔ p f = p g := by
    rw [← pol_sub, hm, map_sub, sub_eq_zero]
  constructor <;> constructor
  · rintro ⟨s,hn,hs,he⟩
    refine ⟨pack s, fun h => hn (by simpa using (hm _).mpr h), by simpa, ?_⟩
    intro f hf
    obtain ⟨c,hc⟩ := he (pol f) hf
    refine ⟨c, ?_⟩
    rw [← map_smul]
    apply (hsub _ _).mp
    simpa using hc
  · rintro ⟨s,hn,hs,he⟩
    refine ⟨pol s, fun h => hn ((hm _).mp h), hs, ?_⟩
    intro f hf
    obtain ⟨c,hc⟩ := he (pack f) (by simpa)
    refine ⟨c, ?_⟩
    simpa using (hsub (pack f) (c • s)).mpr (by simpa using hc)
  · rintro ⟨s,t,hs,ht,hi,he⟩
    refine ⟨pack s, pack t, by simpa, by simpa, ?_, ?_⟩
    · intro a b h
      apply hi
      simpa using (hm (a • pack s + b • pack t)).mpr (by simpa using h)
    · intro f hf
      obtain ⟨a,b,h⟩ := he (pol f) hf
      refine ⟨a,b,?_⟩
      rw [← map_smul, ← map_smul, ← map_add]
      apply (hsub _ _).mp
      simpa using h
  · rintro ⟨s,t,hs,ht,hi,he⟩
    refine ⟨pol s, pol t, hs, ht, ?_, ?_⟩
    · intro a b h
      apply hi
      simpa using (hm (a • s + b • t)).mp (by simpa using h)
    · intro f hf
      obtain ⟨a,b,h⟩ := he (pack f) (by simpa)
      refine ⟨a,b,?_⟩
      simpa using (hsub (pack f) (a • s + b • t)).mpr (by simpa using h)

theorem socle_incompatible {n : Nat} (I : PunctualIdeal (fd K) n)
    (h1 : SocleDimOne (fd K) n I) (h2 : SocleDimTwo (fd K) n I) : False := by
  obtain ⟨p,hp,hm⟩ := idealMap I
  obtain ⟨s,hn,hs,he⟩ := (socle_dimensions I p hm).1.mp h1
  obtain ⟨x,y,hx,hy,hi,_⟩ := (socle_dimensions I p hm).2.mp h2
  obtain ⟨a,ha⟩ := he x hx
  obtain ⟨b,hb⟩ := he y hy
  have hz : b • p x + (-a) • p y = 0 := by rw [ha,hb,smul_smul,smul_smul,neg_mul,mul_comm b a,neg_smul,add_neg_cancel]
  obtain ⟨_,ha0⟩ := hi b (-a) hz
  have hx0 : p x = 0 := by simp [ha, neg_eq_zero.mp ha0]
  have hh := hi 1 0 (by simp [hx0])
  exact one_ne_zero hh.1

theorem socle4_test (v : NonzeroVec3 (fd K)) (f : P K 4) :
    InSocle (fd K) 4 (mkFour v) (pol f) ↔
      cf 0 0 f = 0 ∧
      v.1.1 * cf 1 0 f + v.1.2.1 * cf 0 1 f = 0 ∧
      v.1.2.1 * cf 1 0 f + v.1.2.2 * cf 0 1 f = 0 := by
  let a := v.1.1
  let b := v.1.2.1
  let c := v.1.2.2
  have hprod (g : P K 4) (hg : cf 0 0 g = 0) :
      (mkFour v).mem (pol (pmul g f)) ↔
        cf 1 0 g * cf 0 0 f = 0 ∧ cf 0 1 g * cf 0 0 f = 0 ∧
        (cf 0 0 f * wt v g + bil a b c (cf 1 0 g) (cf 0 1 g) (cf 1 0 f) (cf 0 1 f) = 0) := by
    obtain ⟨h0,h1,h2⟩ := cf_small g f (by omega)
    change eval4 v (pmul g f) = 0 ↔ _
    rw [eval4_zero v, h0,h1,h2,wt_mul]
    simp only [hg, zero_mul, zero_add, true_and] <;> rfl
  constructor
  · intro h
    have hx := (hprod (mon 1 0) (by simp)).mp (h (pol (mon 1 0)) (by simp))
    have hy := (hprod (mon 0 1) (by simp)).mp (h (pol (mon 0 1)) (by simp))
    have hd : cf 0 0 f = 0 := by simpa using hx.1
    exact ⟨hd, by simpa [hd,bil] using hx.2.2, by simpa [hd,bil] using hy.2.2⟩
  · rintro ⟨hd,hx,hy⟩ g hg
    have h := (hprod (pack g) hg).mpr (by
      simp only [hd, mul_zero, zero_mul, zero_add, true_and]
      calc
        _ = cf 1 0 (pack g) * (a * cf 1 0 f + b * cf 0 1 f) +
            cf 0 1 (pack g) * (b * cf 1 0 f + c * cf 0 1 f) := by unfold bil; ring
        _ = 0 := by rw [hx,hy]; simp)
    simpa [pmul] using h

theorem socle4 (v : NonzeroVec3 (fd K)) :
    (¬ OnConicVec (fd K) v ↔ SocleDimOne (fd K) 4 (mkFour v)) ∧
    (OnConicVec (fd K) v ↔ SocleDimTwo (fd K) 4 (mkFour v)) := by
  let a := v.1.1
  let b := v.1.2.1
  let c := v.1.2.2
  have hm (f : P K 4) : (mkFour v).mem (pol f) ↔ eval4 v f = 0 := by
    unfold mkFour kerIdeal
    exact iff_of_eq (congrArg (fun x : P K 4 => eval4 v x = 0) (pack_pol f))
  have hh := socle_dimensions (mkFour v) (eval4 v) hm
  have h1 (hv : ¬ OnConicVec (fd K) v) : SocleDimOne (fd K) 4 (mkFour v) := by
    apply hh.1.mpr
    obtain ⟨hd,hx,hy,hw⟩ := top4_coords v
    refine ⟨top4 v, ?_, (socle4_test _ _).mpr (by simp [hd,hx,hy]), ?_⟩
    · intro h
      exact one_ne_zero (hw.symm.trans ((eval4_zero v _).mp h).2.2.2)
    · intro f hf
      obtain ⟨h0,h1,h2⟩ := (socle4_test _ _).mp hf
      have hdet : a*c-b*b ≠ 0 := sub_ne_zero.mpr hv
      have xx : cf 1 0 f = 0 := (mul_eq_zero.mp (show (a*c-b*b)*cf 1 0 f = 0 by
        linear_combination c*h1-b*h2)).resolve_left hdet
      have yy : cf 0 1 f = 0 := (mul_eq_zero.mp (show (a*c-b*b)*cf 0 1 f = 0 by
        linear_combination a*h2-b*h1)).resolve_left hdet
      refine ⟨wt v f, ?_⟩
      rw [← map_smul,eval4_eq]
      simp [h0,xx,yy,hd,hx,hy,hw]
  have h2 (hv : OnConicVec (fd K) v) : SocleDimTwo (fd K) 4 (mkFour v) := by
    apply hh.2.mpr
    obtain ⟨hd,hx,hy,hw⟩ := top4_coords v
    have make (x y : K) (hn : x ≠ 0 ∨ y ≠ 0)
        (hr : a*x+b*y = 0 ∧ b*x+c*y = 0)
        (span : ∀ X Y : K, a*X+b*Y = 0 → b*X+c*Y = 0 → ∃ t, X=t*x ∧ Y=t*y) :
        ∃ s t : P K 4, InSocle (fd K) 4 (mkFour v) (pol s) ∧
          InSocle (fd K) 4 (mkFour v) (pol t) ∧
          (∀ A B : K, A • eval4 v s + B • eval4 v t = 0 → A = 0 ∧ B = 0) ∧
          ∀ f, InSocle (fd K) 4 (mkFour v) (pol f) → ∃ A B : K, eval4 v f = A • eval4 v s + B • eval4 v t := by
      obtain ⟨h0,h1,h2,h3⟩ := rep4_coords v 0 x y 0
      refine ⟨top4 v,rep4 v 0 x y 0,(socle4_test _ _).mpr (by simp [hd,hx,hy]),
        (socle4_test _ _).mpr (by simpa [h0,h1,h2] using hr), ?_, ?_⟩
      · intro A B h
        rw [← map_smul, ← map_smul, ← map_add, eval4_zero] at h
        simp only [map_add, map_smul, smul_eq_mul, hd,hx,hy,hw,h0,h1,h2,h3, mul_zero, mul_one, zero_add, add_zero, true_and] at h
        exact ⟨h.2.2, hn.elim (fun h' => (mul_eq_zero.mp h.1).resolve_right h')
          (fun h' => (mul_eq_zero.mp h.2.1).resolve_right h')⟩
      · intro f hf
        obtain ⟨hz,hf1,hf2⟩ := (socle4_test _ _).mp hf
        obtain ⟨B,hB1,hB2⟩ := span _ _ hf1 hf2
        refine ⟨wt v f,B,?_⟩
        rw [← map_smul, ← map_smul, ← map_add, eval4_eq]
        simp only [map_add, map_smul, smul_eq_mul, hd,hx,hy,hw,h0,h1,h2,h3,hz,hB1,hB2, mul_zero, mul_one, zero_add, add_zero, and_self]
    change a*c = b*b at hv
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha,eq_comm] using hv
      have hvn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := v.2
      have hc : c ≠ 0 := (hvn.resolve_left (not_not_intro ha)).resolve_left (not_not_intro hb)
      apply make 1 0 (Or.inl one_ne_zero) (by simp [ha,hb])
      intro X Y _ h
      have hy0 : Y = 0 := (mul_eq_zero.mp (by simpa [hb] using h : c*Y = 0)).resolve_left hc
      exact ⟨X,by simp [hy0]⟩
    · apply make (-b) a (Or.inr ha)
      · constructor
        · ring
        · linear_combination hv
      · intro X Y h _
        refine ⟨Y/a,?_,div_mul_cancel₀ _ ha |>.symm⟩
        field_simp
        linear_combination h
  refine ⟨⟨h1,?_⟩,⟨h2,?_⟩⟩
  · exact fun h hc => socle_incompatible _ h (h2 hc)
  · intro h
    by_contra hc
    exact socle_incompatible _ (h1 hc) h



abbrev A4 (K : Type) := K × K × K × K

def read4 (v : NonzeroVec3 (fd K)) : P K 4 →ₗ[K] A4 K :=
  (cf 0 0).prod ((cf 1 0).prod ((cf 0 1).prod (wt v)))

def write4 (v : NonzeroVec3 (fd K)) (x : A4 K) : P K 4 :=
  rep4 v x.1 x.2.1 x.2.2.1 x.2.2.2

@[simp] theorem read_write (v : NonzeroVec3 (fd K)) (x : A4 K) :
    read4 v (write4 v x) = x := by
  obtain ⟨a,b,c,d⟩ := rep4_coords v x.1 x.2.1 x.2.2.1 x.2.2.2
  exact Prod.ext a (Prod.ext b (Prod.ext c d))

theorem read_mem (v : NonzeroVec3 (fd K)) (f : P K 4) :
    (mkFour v).mem (pol f) ↔ read4 v f = 0 := by
  change eval4 v f = 0 ↔ _
  rw [eval4_zero]
  exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)),
    fun h => ⟨congrArg Prod.fst h, congrArg (fun x : A4 K => x.2.1) h,
      congrArg (fun x : A4 K => x.2.2.1) h, congrArg (fun x : A4 K => x.2.2.2) h⟩⟩

theorem read_sub (v : NonzeroVec3 (fd K)) (f g : P K 4) :
    (mkFour v).mem (tpSub (fd K) 4 (pol f) (pol g)) ↔ read4 v f = read4 v g := by
  rw [← pol_sub, read_mem, map_sub, sub_eq_zero]

def unit4 : A4 K := (1,0,0,0)

def prod4 (v : NonzeroVec3 (fd K)) (p q : A4 K) : A4 K :=
  (p.1*q.1, p.1*q.2.1+p.2.1*q.1, p.1*q.2.2.1+p.2.2.1*q.1,
    p.1*q.2.2.2 + q.1*p.2.2.2 + bil v.1.1 v.1.2.1 v.1.2.2 p.2.1 p.2.2.1 q.2.1 q.2.2.1)

theorem read_mul (v : NonzeroVec3 (fd K)) (f g : P K 4) :
    read4 v (pmul f g) = prod4 v (read4 v f) (read4 v g) := by
  obtain ⟨h0,h1,h2⟩ := cf_small f g (by omega)
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (wt_mul v f g)))

theorem read_one (v : NonzeroVec3 (fd K)) : read4 v (pack (tpOne (fd K) 4)) = unit4 := by
  change read4 v (mon 0 0) = unit4
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [unit4,read4,wt]

theorem liftIso {v w : NonzeroVec3 (fd K)} (i : AlgIso (fd K) 4 (mkFour v) (mkFour w)) :
    ∃ L : A4 K ≃ₗ[K] A4 K, L unit4 = unit4 ∧
      ∀ p q, L (prod4 v p q) = prod4 w (L p) (L q) := by
  let T (f : P K 4) := pack (i.toFun (pol f))
  let S (f : P K 4) := pack (i.invFun (pol f))
  have hmax : max 4 2 = (4 : Nat) := rfl
  have ha (f g : P K 4) := (read_sub w (T (f+g)) (T f+T g)).mp (by simpa [T,hmax] using! i.map_add (pol f) (pol g))
  have hs (c : K) (f : P K 4) := (read_sub w (T (c • f)) (c • T f)).mp (by simpa [T,hmax] using! i.map_smul c (pol f))
  let l : P K 4 →ₗ[K] A4 K :=
    { toFun := fun f => read4 w (T f)
      map_add' := fun f g => (ha f g).trans (map_add _ _ _)
      map_smul' := fun c f => (hs c f).trans (map_smul _ _ _) }
  have hk : (read4 v).ker ≤ l.ker := by
    intro f hf
    exact (read_mem w (T f)).mp (by
      simpa [T] using i.map_mem (pol f) ((read_mem v f).mpr hf))
  let L := descend (read4 v) (fun x => ⟨write4 v x, read_write v x⟩) l hk
  have hL (f : P K 4) : L (read4 v f) = read4 w (T f) := descend_apply _ _ _ _ _
  have hsurj : Function.Surjective L := by
    intro x
    let g := write4 w x
    refine ⟨read4 v (S g), ?_⟩
    rw [hL, ← read_write w x]
    apply (read_sub w _ _).mp
    simpa [T,S,g,hmax] using! i.right_inv (pol g)
  refine ⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩, ?_, ?_⟩
  · change L unit4 = unit4
    nth_rw 1 [← read_one v]
    rw [hL]
    apply (Eq.trans ?_ (read_one w))
    exact (read_sub w _ _).mp (by simpa [T,hmax] using! i.map_one)
  · intro p q
    change L (prod4 v p q) = prod4 w (L p) (L q)
    let f := write4 v p
    let g := write4 v q
    have hf : read4 v f = p := read_write v p
    have hg : read4 v g = q := read_write v q
    rw [← hf, ← hg, ← read_mul, hL, hL, hL, ← read_mul]
    apply (read_sub w _ _).mp
    simpa [T,pmul,hmax] using! i.map_mul (pol f) (pol g)

def makeIso {v w : NonzeroVec3 (fd K)} (L : A4 K ≃ₗ[K] A4 K)
    (hu : L unit4 = unit4) (hm : ∀ p q, L (prod4 w p q) = prod4 v (L p) (L q)) :
    AlgIso (fd K) 4 (mkFour v) (mkFour w) := by
  let T (f : P K 4) := write4 w (L.symm (read4 v f))
  let S (g : P K 4) := write4 v (L (read4 w g))
  have hT (f : P K 4) : read4 w (T f) = L.symm (read4 v f) := read_write _ _
  have hS (g : P K 4) : read4 v (S g) = L (read4 w g) := read_write _ _
  refine {
    toFun := fun f => pol (T (pack f))
    invFun := fun g => pol (S (pack g))
    map_mem := ?_
    inv_mem := ?_
    left_inv := ?_
    right_inv := ?_
    map_one := ?_
    map_add := ?_
    map_smul := ?_
    map_mul := ?_ }
  · intro f h
    apply (read_mem w _).mpr
    rw [hT, (read_mem v (pack f)).mp (by simpa), map_zero]
  · intro g h
    apply (read_mem v _).mpr
    rw [hS, (read_mem w (pack g)).mp (by simpa), map_zero]
  · intro f
    rw [← pol_pack f, pack_pol, pack_pol]
    apply (read_sub v _ _).mpr
    rw [hS,hT,L.apply_symm_apply]
  · intro g
    rw [← pol_pack g, pack_pol, pack_pol]
    apply (read_sub w _ _).mpr
    rw [hT,hS,L.symm_apply_apply]
  · change (mkFour w).mem (tpSub (fd K) 4 (pol (T (pack (tpOne (fd K) 4)))) (pol (pack (tpOne (fd K) 4))))
    apply (read_sub w _ _).mpr
    rw [hT,read_one,read_one]
    apply L.injective
    rw [L.apply_symm_apply,hu]
  · intro f g
    change (mkFour w).mem (tpSub (fd K) 4 (pol (T (pack f+pack g))) (pol (T (pack f)+T (pack g))))
    apply (read_sub w _ _).mpr
    simp [hT]
  · intro c f
    change (mkFour w).mem (tpSub (fd K) 4 (pol (T (c • pack f))) (pol (c • T (pack f))))
    apply (read_sub w _ _).mpr
    simp [hT]
  · intro f g
    change (mkFour w).mem (tpSub (fd K) 4 (pol (T (pmul (pack f) (pack g)))) (pol (pmul (T (pack f)) (T (pack g)))))
    apply (read_sub w _ _).mpr
    rw [hT, read_mul, read_mul, hT, hT]
    apply L.injective
    rw [hm, L.apply_symm_apply, L.apply_symm_apply, L.apply_symm_apply]

def basis4 (x y r s t : K) : A4 K →ₗ[K] A4 K where
  toFun a := (a.1, x*a.2.1 + r*a.2.2.1, y*a.2.1+s*a.2.2.1, t*a.2.2.2)
  map_add' a b := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [mul_add] <;> ring
  map_smul' c a := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals simp [mul_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem basisIso (v w : NonzeroVec3 (fd K)) (x y r s t : K)
    (hd : x*s-y*r ≠ 0) (ht : t ≠ 0)
    (h1 : bil v.1.1 v.1.2.1 v.1.2.2 x y x y = t*w.1.1)
    (h2 : bil v.1.1 v.1.2.1 v.1.2.2 x y r s = t*w.1.2.1)
    (h3 : bil v.1.1 v.1.2.1 v.1.2.2 r s r s = t*w.1.2.2) :
    Nonempty (AlgIso (fd K) 4 (mkFour v) (mkFour w)) := by
  have hi : Function.Injective (basis4 x y r s t) := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro p hp
    change basis4 x y r s t p = 0 at hp
    obtain ⟨d,a,b,c⟩ := p
    change (d,x*a+r*b,y*a+s*b,t*c) = (0,0,0,0) at hp
    have e1 := congrArg (fun p : A4 K => p.2.1) hp
    have e2 := congrArg (fun p : A4 K => p.2.2.1) hp
    dsimp at e1 e2
    have ha : a = 0 := (mul_eq_zero.mp (show (x*s-y*r)*a = 0 by
      linear_combination s*e1-r*e2)).resolve_left hd
    have hb : b = 0 := (mul_eq_zero.mp (show (x*s-y*r)*b = 0 by
      linear_combination x*e2-y*e1)).resolve_left hd
    have hc : c = 0 := (mul_eq_zero.mp (congrArg (fun p : A4 K => p.2.2.2) hp)).resolve_left ht
    have hz : d = 0 := congrArg Prod.fst hp
    change (d,a,b,c) = (0,0,0,0)
    simp [hz,ha,hb,hc]
  let L := LinearEquiv.ofBijective (basis4 x y r s t) ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨makeIso L ?_ ?_⟩
  · change (1,x*0+r*0,y*0+s*0,t*0) = unit4
    simp [unit4]
  · rintro ⟨d,a,b,z⟩ ⟨e,c,f,wz⟩
    change (_,_,_,_) = (_,_,_,_)
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change x*(d*c+a*e)+r*(d*f+b*e) = d*(x*c+r*f)+(x*a+r*b)*e
      ring
    · change y*(d*c+a*e)+s*(d*f+b*e) = d*(y*c+s*f)+(y*a+s*b)*e
      ring
    · change t*(d*wz+e*z+bil w.1.1 w.1.2.1 w.1.2.2 a b c f) =
        d*(t*wz)+e*(t*z)+bil v.1.1 v.1.2.1 v.1.2.2 (x*a+r*b) (y*a+s*b) (x*c+r*f) (y*c+s*f)
      unfold bil at *
      linear_combination -(a*c)*h1-(a*f+b*c)*h2-(b*f)*h3

theorem const_zero_of_sq {v : NonzeroVec3 (fd K)} {p : A4 K} (h : prod4 v p p = 0) :
    p.1 = 0 := by
  have h' : p.1*p.1 = 0 := congrArg Prod.fst h
  simpa using h'

theorem const_pres {v w : NonzeroVec3 (fd K)} (L : A4 K ≃ₗ[K] A4 K)
    (hm : ∀ p q, L (prod4 v p q) = prod4 w (L p) (L q)) (p : A4 K) (h : p.1 = 0) :
    (L p).1 = 0 := by
  have hz : prod4 v p (prod4 v p p) = 0 := by
    obtain ⟨a,b,c,d⟩ := p
    change a = 0 at h
    subst a
    simp [prod4,bil]
  have hh := congrArg L hz
  rw [hm,hm,map_zero] at hh
  have hh' : (L p).1 * ((L p).1 * (L p).1) = 0 := congrArg Prod.fst hh
  simpa using hh'

theorem top_pres {v w : NonzeroVec3 (fd K)} (L : A4 K ≃ₗ[K] A4 K)
    (hm : ∀ p q, L (prod4 v p q) = prod4 w (L p) (L q)) (z : K) :
    (L (0,0,0,z)).2.1 = 0 ∧ (L (0,0,0,z)).2.2.1 = 0 := by
  have h (p q : A4 K) (hp : p.1 = 0) (hq : q.1 = 0)
      (he : prod4 v p q = (0,0,0,z)) :
      (L (0,0,0,z)).2.1 = 0 ∧ (L (0,0,0,z)).2.2.1 = 0 := by
    rw [← he, hm]
    simp [prod4, const_pres L hm _ hp, const_pres L hm _ hq]
  have hn : v.1.1 ≠ 0 ∨ v.1.2.1 ≠ 0 ∨ v.1.2.2 ≠ 0 := v.2
  rcases hn with ha | hb | hc
  · exact h (0,z/v.1.1,0,0) (0,1,0,0) rfl rfl (by simp [prod4,bil]; field_simp)
  · exact h (0,z/v.1.2.1,0,0) (0,0,1,0) rfl rfl (by simp [prod4,bil]; field_simp)
  · exact h (0,0,z/v.1.2.2,0) (0,0,1,0) rfl rfl (by simp [prod4,bil]; field_simp)

theorem isoA1 (v : NonzeroVec3 (fd K)) :
    (∃ d : K, d ≠ 0 ∧ d*d = v.1.2.1*v.1.2.1-v.1.1*v.1.2.2) ↔
      Nonempty (AlgIso (fd K) 4 (mkFour v) (mkFour (vecA1 (fd K)))) := by
  rw [← splitForm]
  constructor
  · rintro ⟨x,y,r,s,hx,hy,hb⟩
    have hd : x*s-y*r ≠ 0 := by
      intro h
      have he : bil v.1.1 v.1.2.1 v.1.2.2 x y r s ^ 2 =
          (v.1.2.1*v.1.2.1-v.1.1*v.1.2.2)*(x*s-y*r)^2 +
          bil v.1.1 v.1.2.1 v.1.2.2 x y x y * bil v.1.1 v.1.2.1 v.1.2.2 r s r s := by
        unfold bil
        ring
      simp [h,hx,hy,hb] at he
    exact basisIso v _ x y r s _ hd hb (by simpa [vecA1] using hx) (by simp [vecA1])
      (by simpa [vecA1] using hy)
  · rintro ⟨i⟩
    obtain ⟨L,_,hm⟩ := liftIso i
    let p : A4 K := L.symm (0,1,0,0)
    let q : A4 K := L.symm (0,0,1,0)
    have hp : L p = (0,1,0,0) := L.apply_symm_apply _
    have hq : L q = (0,0,1,0) := L.apply_symm_apply _
    have hx : prod4 v p p = 0 := L.injective (by rw [hm,hp,map_zero]; simp [prod4,bil,vecA1])
    have hy : prod4 v q q = 0 := L.injective (by rw [hm,hq,map_zero]; simp [prod4,bil,vecA1])
    have hxy : prod4 v p q ≠ 0 := by
      intro h
      have hh := congrArg L h
      rw [hm,hp,hq,map_zero] at hh
      have hz : (1 : K) = 0 := by simpa [prod4,bil,vecA1] using congrArg (fun a : A4 K => a.2.2.2) hh
      exact one_ne_zero hz
    have hpc := const_zero_of_sq hx
    have hqc := const_zero_of_sq hy
    refine ⟨p.2.1,p.2.2.1,q.2.1,q.2.2.1,?_,?_,?_⟩
    · simpa [prod4,hpc] using congrArg (fun a : A4 K => a.2.2.2) hx
    · simpa [prod4,hqc] using congrArg (fun a : A4 K => a.2.2.2) hy
    · intro h
      exact hxy (by ext <;> simp [prod4,hpc,hqc,h])

theorem isoA2 (v : NonzeroVec3 (fd K)) :
    OnConicVec (fd K) v ↔ Nonempty (AlgIso (fd K) 4 (mkFour v) (mkFour (vecA2 (fd K)))) := by
  let a := v.1.1
  let b := v.1.2.1
  let c := v.1.2.2
  change a*c = b*b ↔ _
  constructor
  · intro h
    by_cases ha : a = 0
    · have hb : b = 0 := by simpa [ha,eq_comm] using h
      have hv : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := v.2
      have hc : c ≠ 0 := (hv.resolve_left (not_not_intro ha)).resolve_left (not_not_intro hb)
      apply basisIso v _ 0 1 1 0 c (by simp) hc
      · change bil a b c 0 1 0 1 = c*1; simp [bil]
      · change bil a b c 0 1 1 0 = c*0; simp [bil,hb]
      · change bil a b c 1 0 1 0 = c*0; simp [bil,ha]
    · apply basisIso v _ 1 0 (-b) a a (by simpa) ha
      · change bil a b c 1 0 1 0 = a*1; simp [bil]
      · change bil a b c 1 0 (-b) a = a*0; unfold bil; ring
      · change bil a b c (-b) a (-b) a = a*0; unfold bil; linear_combination a*h
  · rintro ⟨i⟩
    obtain ⟨L,_,hm⟩ := liftIso i
    let q : A4 K := L.symm (0,0,1,0)
    have hq : L q = (0,0,1,0) := L.apply_symm_apply _
    have hqq : prod4 v q q = 0 := L.injective (by rw [hm,hq,map_zero]; simp [prod4,bil,vecA2])
    have hqc := const_zero_of_sq hqq
    let x := q.2.1
    let y := q.2.2.1
    have hnx : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hh
      have hz : q = (0,0,0,q.2.2.2) := Prod.ext hqc (Prod.ext hh.1 (Prod.ext hh.2 rfl))
      have htop := (top_pres L hm q.2.2.2).2
      rw [← hz,hq] at htop
      exact one_ne_zero htop
    have he (p : A4 K) (hp : p.1 = 0) : prod4 v p q = 0 := by
      have hz := const_pres L hm p hp
      apply L.injective
      rw [hm,hq,map_zero]
      ext <;> simp [prod4,bil,vecA2,hz]
    have h1 := congrArg (fun p : A4 K => p.2.2.2) (he (0,1,0,0) rfl)
    have h2 := congrArg (fun p : A4 K => p.2.2.2) (he (0,0,1,0) rfl)
    have e1 : a*x+b*y = 0 := by simpa [prod4,bil,hqc,a,b,x,y] using h1
    have e2 : b*x+c*y = 0 := by simpa [prod4,bil,hqc,b,c,x,y] using h2
    rcases hnx with hx | hy
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a*c-b*b)*x = 0 by linear_combination c*e1-b*e2)).resolve_right hx)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a*c-b*b)*y = 0 by linear_combination a*e2-b*e1)).resolve_right hy)

section Family

open Polynomial

def bi {N : Nat} (f : P K N) : Polynomial (Polynomial K) :=
  ∑ i ∈ Finset.range N, monomial i (∑ j ∈ Finset.range N, monomial j (cf i j f))

def bcf (p : Polynomial (Polynomial K)) (i j : Nat) : K := (p.coeff i).coeff j

theorem bcf_bi {N : Nat} (f : P K N) (i j : Nat) : bcf (bi f) i j = cf i j f := by
  unfold bi bcf
  by_cases hi : i < N
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_monomial, if_pos rfl, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
      · intro hj
        rw [Polynomial.coeff_monomial,if_pos rfl]
        exact f.2 i j (by simp at hj; omega)
    · intro b _ hb; simp [Polynomial.coeff_monomial, hb]
    · simp [hi]
  · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    · exact (f.2 i j (by omega)).symm
    · intro b hb
      have hh : i ≠ b := by simp at hb; omega
      simp [Polynomial.coeff_monomial, Ne.symm hh]

theorem bcf_mul (p q : Polynomial (Polynomial K)) (i j : Nat) :
    bcf (p*q) i j = ∑ a ∈ Finset.range (i+1), ∑ b ∈ Finset.range (j+1),
      bcf p a b * bcf q (i-a) (j-b) := by
  unfold bcf
  rw [Polynomial.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => p.coeff a * q.coeff b)]
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun b c => (p.coeff a).coeff b * (q.coeff (i-a)).coeff c) j

def Vpoly (n : Nat) (v : Fin (n-3) → K) : Polynomial K :=
  ∑ r : Fin (n-3), monomial (r.val+1) (v r)

theorem V_coeff (n : Nat) (v : Fin (n-3) → K) (k : Nat) :
    (Vpoly n v).coeff k =
      if h : 0 < k ∧ k ≤ n-3 then v ⟨k-1, by omega⟩ else 0 := by
  unfold Vpoly
  rw [Polynomial.finsetSum_coeff]
  split
  · rename_i h
    rw [Finset.sum_eq_single (⟨k-1, by omega⟩ : Fin (n-3))]
    · rw [Polynomial.coeff_monomial, if_pos (by simp; omega)]
    · intro b _ hb
      rw [Polynomial.coeff_monomial, if_neg]
      intro he
      apply hb
      apply Fin.ext
      simp
      omega
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro b _
    rw [Polynomial.coeff_monomial, if_neg]
    have hb := b.isLt
    omega

theorem sum_min {m k : Nat} (f : Nat → K)
    (hm : ∀ i, m ≤ i → f i = 0) (hk : ∀ i, k ≤ i → f i = 0) :
    (∑ i ∈ Finset.range m, f i) = ∑ i ∈ Finset.range k, f i := by
  rcases le_total m k with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    exact hm _ (by simpa using hi)
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    exact hk _ (by simpa using hi)

theorem pow_coeff (n : Nat) (v : Fin (n-3) → K) (j k : Nat) :
    polyPowCoeff (fd K) n v j k = (Vpoly n v ^ j).coeff k := by
  induction j generalizing k with
  | zero => simp [polyPowCoeff, Polynomial.coeff_one]
  | succ j ih =>
    rw [polyPowCoeff, sum_range_data, pow_succ', Polynomial.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (Vpoly n v).coeff a * (Vpoly n v ^ j).coeff b)]
    rw [Finset.sum_range_succ']
    simp only [V_coeff n v 0, Nat.lt_irrefl, false_and, dite_false, zero_mul, add_zero]
    let g (r : Nat) := if h : r < n-3 ∧ r+1 ≤ k then
      v ⟨r,h.1⟩ * (Vpoly n v ^ j).coeff (k-(r+1)) else 0
    calc
      _ = ∑ r ∈ Finset.range (n-3), g r := by
        apply Finset.sum_congr rfl
        intro r _
        simp only [g]
        split
        · rename_i h
          simp [h, ih]
        · rfl
      _ = ∑ r ∈ Finset.range k, g r := by
        apply sum_min
        · intro r hr; simp [g, show ¬r < n-3 by omega]
        · intro r hr; simp [g, show ¬r < k by omega]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r hr
        have rk : r+1 ≤ k := by simp at hr; omega
        rw [V_coeff]
        by_cases h : r < n-3
        · have hh : 0 < r+1 ∧ r+1 ≤ n-3 := by omega
          simp [g,h,hh,rk, show r < k by omega]
        · have hh : ¬(0 < r+1 ∧ r+1 ≤ n-3) := by omega
          simp [g,h,hh]

theorem V_pow_vanish (n : Nat) (v : Fin (n-3) → K) (j k : Nat) (h : k < j) :
    (Vpoly n v ^ j).coeff k = 0 := by
  rw [← pow_coeff]
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rw [polyPowCoeff, sum_range_data]
    apply Finset.sum_eq_zero
    intro r _
    split
    · rename_i hr
      rw [ih _ (by omega)]
      exact mul_zero _
    · rfl

def evalB (V : Polynomial K) : Polynomial (Polynomial K) →+* Polynomial K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom Polynomial.C V) Polynomial.X

theorem evalB_monomial (V : Polynomial K) (i j : Nat) (c : K) :
    evalB V (monomial i (monomial j c)) = Polynomial.C c * V^j * Polynomial.X^i := by
  exact (Polynomial.eval₂_monomial _ _).trans (by rw [show
    Polynomial.eval₂RingHom Polynomial.C V (monomial j c) = Polynomial.C c * V^j
      from Polynomial.eval₂_monomial _ _])

theorem evcoeff (n : Nat) (v : Fin (n-3) → K) (k : Nat) (p : Polynomial (Polynomial K)) :
    (evalB (Vpoly n v) p).coeff k =
      ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
        bcf p i j * (Vpoly n v ^ j).coeff (k-i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq, bcf, add_mul, Finset.sum_add_distrib]
  | monomial i p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, Polynomial.coeff_add, hp, hq, bcf, add_mul, Finset.sum_add_distrib]
      | monomial j c =>
        rw [evalB_monomial, Polynomial.coeff_mul_X_pow']
        by_cases hi : i ≤ k
        · rw [if_pos hi, Polynomial.coeff_C_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp [bcf, Polynomial.coeff_monomial]
            · intro b _ hb; simp [bcf, Polynomial.coeff_monomial, Ne.symm hb]
            · intro hj
              have hh : k-i < j := by simp at hj; omega
              simp [V_pow_vanish _ _ _ _ hh]
          · intro b _ hb; simp [bcf, Polynomial.coeff_monomial, Ne.symm hb]
          · intro h; simp at h; omega
        · rw [if_neg hi]
          symm
          apply Finset.sum_eq_zero
          intro a ha
          have he : a ≠ i := by simp at ha; omega
          simp [bcf, Polynomial.coeff_monomial, he, Ne.symm he]

def ev {N : Nat} (n : Nat) (v : Fin (n-3) → K) (f : P K N) : Polynomial K :=
  evalB (Vpoly n v) (bi f)

theorem ev_mul {N : Nat} (n : Nat) (v : Fin (n-3) → K) (f g : P K N)
    (k : Nat) (hk : k < N) :
    (ev n v (pmul f g)).coeff k = (ev n v f * ev n v g).coeff k := by
  unfold ev
  rw [← map_mul, evcoeff, evcoeff]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : i+j < N
  · rw [bcf_bi, bcf_mul, cf_pmul, if_pos h]
    simp only [bcf_bi]
  · have hv : k-i < j := by simp at hi; omega
    simp [V_pow_vanish _ _ _ _ hv]

theorem ev_mon {N : Nat} (n : Nat) (v : Fin (n-3) → K) (i j : Nat) (h : i+j < N) :
    ev n v (mon (K := K) (N := N) i j) = Vpoly n v ^ j * Polynomial.X^i := by
  have he : bi (mon (K := K) (N := N) i j) = monomial i (monomial j (1:K)) := by
    ext a b
    change bcf (bi (mon i j : P K N)) a b = bcf (monomial i (monomial j (1:K))) a b
    rw [bcf_bi, cf_mon]
    rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb <;>
      simp [bcf, Polynomial.coeff_monomial, *, Ne.symm]
  simp [ev, he, evalB_monomial]

theorem ev_mon_left {N : Nat} (n : Nat) (v : Fin (n-3) → K) (a b : Nat)
    (h : a+b < N) (f : P K N) (k : Nat) (hk : k < N) :
    (ev n v (pmul (mon a b) f)).coeff k =
      ((Vpoly n v ^ b * Polynomial.X^a) * ev n v f).coeff k := by
  rw [ev_mul _ _ _ _ _ hk, ev_mon _ _ _ _ h]

theorem family_formula {n : Nat} (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (f : P K (max n 2)) (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n-2) :
    familyEvalX (fd K) n u v (pol f) k =
      (ev n v f).coeff k - cf 0 1 f * (Vpoly n v).coeff k +
        (if k=n-2 then u*cf 0 2 f else 0) := by
  unfold familyEvalX ev
  rw [evcoeff]
  simp only [sum_range_data, cf_pol, pow_coeff, bcf_bi]
  change (∑ j ∈ Finset.range (k+1), ∑ i ∈ Finset.range (k+1),
    if i+j ≥ 1 ∧ i+j < n ∧ (i ≥ 1 ∨ j ≥ 2) then
      cf i j f * (Vpoly n v ^ j).coeff (k-i) else 0) + _ = _
  rw [add_left_inj, eq_sub_iff_add_eq]
  rw [Finset.sum_comm (s := Finset.range (k+1)) (t := Finset.range (k+1))]
  let G (i j : Nat) := if i+j ≥ 1 ∧ i+j < n ∧ (i ≥ 1 ∨ j ≥ 2) then
    cf i j f * (Vpoly n v ^ j).coeff (k-i) else 0
  let H (i j : Nat) := if i=0 ∧ j=1 then cf 0 1 f * (Vpoly n v).coeff k else 0
  have hH : (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), H i j) =
      cf 0 1 f * (Vpoly n v).coeff k := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 1]
      · simp [H]
      · intro b _ hb; simp [H,hb]
      · intro hb; simp at hb; omega
    · intro b _ hb; simp [H,hb]
    · simp
  change (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1), G i j) + _ = _
  rw [← hH, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hd : i+j ≥ 1 ∧ i+j < n ∧ (i ≥ 1 ∨ j ≥ 2)
  · have hh : ¬(i=0 ∧ j=1) := by omega
    simp [G,H,hd,hh]
  · by_cases hz : i=0 ∧ j=1
    · obtain ⟨rfl,rfl⟩ := hz
      simp [G,H]
    · by_cases hz' : i=0 ∧ j=0
      · obtain ⟨rfl,rfl⟩ := hz'
        simp [G,H,Polynomial.coeff_one,show k ≠ 0 by omega]
      · have hv : k-i < j := by simp at hi hj; omega
        simp [G,H,hd,hz,V_pow_vanish _ _ _ _ hv]


def E {N : Nat} (n : Nat) (v : Fin (n-3) → K) (k : Nat) : P K N →ₗ[K] K where
  toFun f := (ev n v f).coeff k
  map_add' f g := by
    simp only [ev, evcoeff, bcf_bi, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [ev, evcoeff, bcf_bi, map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

def J (n : Nat) (u : K) (v : Fin (n-3) → K) (k : Nat) : P K (max n 2) →ₗ[K] K :=
  E n v k - (Vpoly n v).coeff k • cf 0 1 + if k=n-2 then u • cf 0 2 else 0

theorem J_apply (n : Nat) (u : K) (v : Fin (n-3) → K) (k : Nat) (f : P K (max n 2)) :
    J n u v k f = (ev n v f).coeff k - cf 0 1 f * (Vpoly n v).coeff k +
      (if k=n-2 then u*cf 0 2 f else 0) := by
  by_cases h : k=n-2 <;> simp [J, E, h, mul_comm, LinearMap.add_apply, LinearMap.sub_apply]

theorem E_zero (n N : Nat) (v : Fin (n-3) → K) (f : P K N) :
    (ev n v f).coeff 0 = cf 0 0 f := by
  simp [ev, evcoeff, bcf_bi]

def familyPi (n : Nat) (u : K) (v : Fin (n-3) → K) : P K (max n 2) →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i => if i.val=0 then cf 0 0 else if i.val=1 then cf 0 1 else J n u v (i.val-1)

theorem familyPi_eq (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (f g : P K (max n 2)) :
    familyPi n u v f = familyPi n u v g ↔
      cf 0 0 f = cf 0 0 g ∧ cf 0 1 f = cf 0 1 g ∧
      ∀ k, 1 ≤ k → k ≤ n-2 → J n u v k f = J n u v k g := by
  constructor
  · intro h
    refine ⟨congrFun h ⟨0,by omega⟩,congrFun h ⟨1,by omega⟩,?_⟩
    intro k hk hkn
    have hh := congrFun h ⟨k+1,by omega⟩
    simpa [familyPi,show k+1 ≠ 1 by omega,show k ≠ 0 by omega] using hh
  · rintro ⟨h0,h1,h⟩
    ext i
    by_cases hi : i.val=0
    · simpa [familyPi,hi] using h0
    · by_cases hi' : i.val=1
      · simpa [familyPi,hi,hi'] using h1
      · have hit := i.isLt
        simpa [familyPi,hi,hi'] using h (i.val-1) (by omega) (by omega)

theorem familyPi_zero (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) (f : P K (max n 2)) :
    familyPi n u v f = 0 ↔
      cf 0 0 f = 0 ∧ cf 0 1 f = 0 ∧
      ∀ k, 1 ≤ k → k ≤ n-2 → J n u v k f = 0 := by
  rw [← (familyPi n u v).map_zero, familyPi_eq n hn]
  simp

theorem J_x (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (i : Nat) (hi : i ≤ n-2) (k : Nat) :
    J n u v k (mon i 0) = if k=i then 1 else 0 := by
  rw [J_apply, ev_mon _ _ _ _ (by omega)]
  simp [Polynomial.coeff_X_pow]

theorem J_y (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) (k : Nat) :
    J n u v k (mon 0 1) = 0 := by
  rw [J_apply, ev_mon _ _ _ _ (by omega)]
  simp [show 1 < max n 2 by omega]

def basicFam (n : Nat) (i : Fin n) : P K (max n 2) :=
  if i.val = 0 then mon 0 0 else if i.val = 1 then mon 0 1 else mon (i.val-1) 0

theorem pi_basicFam (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) (i j : Fin n) :
    familyPi n u v (basicFam n i) j = if j=i then 1 else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hmax : 1 < max n 2 := by omega
  have hmax0 : 0 < max n 2 := by omega
  simp only [familyPi, LinearMap.pi_apply, basicFam, Fin.ext_iff]
  split_ifs <;> simp_all [J_x n hn, J_y n hn] <;> try omega
  all_goals rw [J_x n hn _ _ _ (by omega)]
  all_goals split_ifs <;> first | rfl | contradiction | omega

def familyRep (n : Nat) (y : Fin n → K) : P K (max n 2) :=
  ∑ i : Fin n, y i • basicFam n i

theorem pi_familyRep (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) (y : Fin n → K) :
    familyPi n u v (familyRep n y) = y := by
  ext j
  simp only [familyRep,map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pi_basicFam n hn]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

theorem coeff_product_zero {p q : Polynomial K} {m k : Nat}
    (hp : p.coeff 0 = 0) (hq : ∀ i, i < m → q.coeff i = 0) (hk : k ≤ m) :
    (p*q).coeff k = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => p.coeff a*q.coeff b)]
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : a=0
  · simp [h,hp]
  · simp only [Finset.mem_range] at ha
    rw [hq _ (by omega),mul_zero]

theorem family_closed (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (g f : P K (max n 2)) (h : familyPi n u v f = 0) :
    familyPi n u v (pmul g f) = 0 := by
  obtain ⟨h0,h1,h⟩ := (familyPi_zero n hn u v f).mp h
  obtain ⟨e0,_,e1⟩ := cf_small g f (by omega)
  obtain ⟨_,_,e2⟩ := cf_quad g f (by omega)
  apply (familyPi_zero n hn u v _).mpr
  refine ⟨by simp [e0,h0], by simp [e1,h0,h1], ?_⟩
  intro k hk hk'
  have hev (i : Nat) (hi : i < n-2) : (ev n v f).coeff i = 0 := by
    by_cases hh : i=0
    · simp [hh,E_zero,h0]
    · have ht := h i (by omega) (by omega)
      rwa [J_apply, h1,zero_mul,sub_zero,if_neg (by omega),add_zero] at ht
  have hevtop := h k hk hk'
  rw [J_apply,h1,zero_mul,sub_zero] at hevtop
  have hh : (ev n v g * ev n v f).coeff k = cf 0 0 g * (ev n v f).coeff k := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (ev n v g).coeff a*(ev n v f).coeff b)]
    rw [Finset.sum_eq_single 0]
    · simp [E_zero]
    · intro a _ ha
      rw [hev _ (by omega),mul_zero]
    · simp
  rw [J_apply, ev_mul n v g f k (by omega), hh,e1,e2]
  simp only [h0,h1,mul_zero,zero_mul,add_zero,sub_zero]
  by_cases he : k=n-2 <;> simp only [he, if_true, if_false,add_zero] at hevtop ⊢
  · linear_combination (cf 0 0 g)*hevtop
  · simp [hevtop]

def familyIdeal (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) :
    PunctualIdeal (fd K) n :=
  kerIdeal (familyPi n u v) (fun y => ⟨familyRep n y, pi_familyRep n hn u v y⟩)
    (family_closed n hn u v) (fun f h => ((familyPi_zero n hn u v f).mp h).1)

theorem familyIdeal_mem (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (f : TruncPoly (fd K) (max n 2)) :
    (familyIdeal n hn u v).mem f ↔ familyMem (fd K) n u v f := by
  change familyPi n u v (pack f) = 0 ↔ _
  rw [familyPi_zero n hn]
  unfold familyMem
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  apply forall_congr'
  intro k
  refine imp_congr_right (fun hk => imp_congr_right (fun hkn => ?_))
  have h := family_formula hn u v (pack f) k hk hkn
  rw [pol_pack, ← J_apply] at h
  rw [h]

theorem family_nc (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) :
    IsNonCurvilinear (fd K) n (familyIdeal n hn u v) := by
  intro f hf
  change familyPi n u v (pack f) = 0 at hf
  obtain ⟨_,hy,h⟩ := (familyPi_zero n hn u v _).mp hf
  have hx := h 1 (by omega) (by omega)
  rw [J_apply,hy,zero_mul,sub_zero,if_neg (by omega),add_zero] at hx
  rw [ev,evcoeff] at hx
  simp [Finset.sum_range_succ,bcf_bi,V_coeff,Polynomial.coeff_one,hy] at hx
  exact ⟨hx,hy⟩

theorem family_inj (n : Nat) (hn : 4 ≤ n) (u t : K) (v w : Fin (n-3) → K)
    (h : IdealEq (fd K) n (familyIdeal n hn u v) (familyIdeal n hn t w)) :
    u = t ∧ v = w := by
  have he (f : P K (max n 2)) : familyPi n u v f = familyPi n t w f := by
    let y := familyPi n u v f
    let g := familyRep n y
    have hh : (familyIdeal n hn u v).mem (pol (f-g)) := by
      change familyPi n u v (f-g) = 0
      rw [map_sub,pi_familyRep n hn,sub_self]
    have hh' := (h _).mp hh
    change familyPi n t w (f-g) = 0 at hh'
    rw [map_sub,pi_familyRep n hn,sub_eq_zero] at hh'
    exact hh'.symm
  have v_eq : v = w := by
    funext i
    have hi := i.isLt
    have hval (a : K) (z : Fin (n-3) → K) :
        J n a z (i.val+2) (mon 1 1) = z i := by
      rw [J_apply,ev_mon _ _ _ _ (by omega)]
      simp [Polynomial.coeff_mul_X_pow', V_coeff, show 0 < i.val+1 ∧ i.val+1 ≤ n-3 by omega]
    have hh := congrFun (he (mon 1 1)) ⟨i.val+3,by omega⟩
    simpa [familyPi,hval,show i.val+3-1=i.val+2 by omega] using hh
  subst w
  have hh := congrFun (he (mon 0 2)) ⟨n-1,by omega⟩
  have hval (a : K) : J n a v (n-2) (mon 0 2) = (Vpoly n v ^ 2).coeff (n-2) + a := by
    rw [J_apply,ev_mon _ _ _ _ (by omega)]
    simp [show 2 < max n 2 by omega]
  have hh' : J n u v (n-2) (mon 0 2) = J n t v (n-2) (mon 0 2) := by
    simpa [familyPi,show n-1 ≠ 0 by omega,show n-1 ≠ 1 by omega,show n-1-1=n-2 by omega] using hh
  rw [hval,hval] at hh'
  exact ⟨add_left_cancel hh',rfl⟩
theorem familySocle (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (f : P K (max n 2)) :
    InSocle (fd K) n (familyIdeal n hn u v) (pol f) ↔
      (∀ k, k < n-2 → (ev n v f).coeff k = 0) ∧ u*cf 0 1 f = 0 := by
  have hmax : 2 < max n 2 := by omega
  have hx (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ n-2) :
      J n u v k (pmul (mon 1 0) f) = (ev n v f).coeff (k-1) := by
    obtain ⟨_,_,h1⟩ := cf_small (mon 1 0) f (by omega)
    obtain ⟨_,_,h2⟩ := cf_quad (mon 1 0) f (by omega)
    rw [J_apply,h1,h2,ev_mon_left n v 1 0 (by omega) f k (by omega)]
    have hstep : (Polynomial.X * ev n v f).coeff k = (ev n v f).coeff (k-1) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      simpa using Polynomial.coeff_X_mul (ev n v f) j
    simp [hstep]
  have hy (g : P K (max n 2)) (hg : cf 0 0 g = 0) (hf : cf 0 0 f = 0)
      (low : ∀ k, k < n-2 → (ev n v f).coeff k = 0) (k : Nat) (hk : k ≤ n-2) :
      J n u v k (pmul g f) = if k=n-2 then cf 0 1 g * (u * cf 0 1 f) else 0 := by
    obtain ⟨_,_,h1⟩ := cf_small g f (by omega)
    obtain ⟨_,_,h2⟩ := cf_quad g f (by omega)
    rw [J_apply,h1,h2,ev_mul n v g f k (by omega),
      coeff_product_zero (by rwa [E_zero]) low hk]
    simp only [hg,hf,zero_mul,mul_zero,zero_add,add_zero,sub_zero]
    split_ifs <;> ring
  constructor
  · intro h
    have hh (g : P K (max n 2)) (hg : cf 0 0 g = 0) : familyPi n u v (pmul g f) = 0 := h (pol g) hg
    have hl (k : Nat) (hk : k < n-2) : (ev n v f).coeff k = 0 := by
      have h' := ((familyPi_zero n hn u v _).mp (hh (mon 1 0) (by simp))).2.2 (k+1) (by omega) (by omega)
      rw [hx (k+1) (by omega) (by omega)] at h'
      simpa using h'
    have hf : cf 0 0 f = 0 := by simpa [E_zero] using hl 0 (by omega)
    have h' := ((familyPi_zero n hn u v _).mp (hh (mon 0 1) (by simp))).2.2 (n-2) (by omega) (by omega)
    rw [hy (mon 0 1) (by simp) hf hl _ le_rfl] at h'
    exact ⟨hl, by simpa [hmax] using h'⟩
  · rintro ⟨hl,hu⟩ g hg
    let p := pack g
    change familyPi n u v (pmul p f) = 0
    have hg' : cf 0 0 p = 0 := hg
    have hf : cf 0 0 f = 0 := by simpa [E_zero] using hl 0 (by omega)
    obtain ⟨h0,_,h1⟩ := cf_small p f (by omega)
    refine (familyPi_zero n hn u v _).mpr ⟨by simp [h0,hg'], by simp [h1,hg',hf], ?_⟩
    intro k hk hk'
    rw [hy p hg' hf hl k hk']
    simp [hu]

def socVec (n : Nat) (v : Fin (n-3) → K) (a b : K) (i : Fin n) : K :=
  if i.val=0 then 0 else if i.val=1 then b else if i.val=n-1 then a
    else -(b * (Vpoly n v).coeff (i.val-1))

theorem family_socle_profile (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K)
    (f : P K (max n 2)) :
    InSocle (fd K) n (familyIdeal n hn u v) (pol f) ↔
      ∃ a b, familyPi n u v f = socVec n v a b ∧ u*b=0 := by
  rw [familySocle n hn]
  constructor
  · rintro ⟨hl,hu⟩
    refine ⟨J n u v (n-2) f, cf 0 1 f, ?_,hu⟩
    funext i
    have hi := i.isLt
    simp only [familyPi, LinearMap.pi_apply, socVec]
    split_ifs with h0 h1 ht
    · simpa [E_zero] using hl 0 (by omega)
    · rfl
    · rw [show i.val-1=n-2 by omega]
    · rw [J_apply,hl _ (by omega),if_neg (by omega),add_zero,zero_sub]
  · rintro ⟨a,b,h,hu⟩
    have h0 : cf 0 0 f = 0 := congrFun h ⟨0,by omega⟩
    have h1 : cf 0 1 f = b := congrFun h ⟨1,by omega⟩
    refine ⟨?_,by rwa [h1]⟩
    intro k hk
    by_cases hz : k=0
    · simpa [hz,E_zero] using h0
    · have hj := congrFun h ⟨k+1,by omega⟩
      have hj' : J n u v k f = -(b*(Vpoly n v).coeff k) := by
        simpa [familyPi,socVec,hz,show k+1 ≠ n-1 by omega] using hj
      rw [J_apply,h1,if_neg (by omega),add_zero] at hj'
      linear_combination hj'

theorem familyDims (n : Nat) (hn : 4 ≤ n) (u : K) (v : Fin (n-3) → K) :
    (u ≠ 0 ↔ SocleDimOne (fd K) n (familyIdeal n hn u v)) ∧
    (u = 0 ↔ SocleDimTwo (fd K) n (familyIdeal n hn u v)) := by
  let I := familyIdeal n hn u v
  let p := familyPi n u v
  have hdim := socle_dimensions I p (fun f => Iff.rfl)
  let s := familyRep n (socVec n v 1 0)
  let t := familyRep n (socVec n v 0 1)
  have hs : p s = socVec n v 1 0 := pi_familyRep n hn _ _ _
  have ht : p t = socVec n v 0 1 := pi_familyRep n hn _ _ _
  have he : ∀ f, InSocle (fd K) n I (pol f) ↔ ∃ a b, p f = socVec n v a b ∧ u*b=0 :=
    family_socle_profile n hn u v
  have htop : (n-1 : Nat) ≠ 0 ∧ (n-1 : Nat) ≠ 1 := by omega
  have hst (a b : K) : a • p s + b • p t = socVec n v a b := by
    rw [hs,ht]
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,socVec]
    split_ifs <;> ring
  have hs' : InSocle (fd K) n I (pol s) := (he s).mpr ⟨1,0,hs,mul_zero _⟩
  have one (hu : u ≠ 0) : SocleDimOne (fd K) n I := by
    apply hdim.1.mpr
    refine ⟨s, ?_,hs',?_⟩
    · intro hz
      have hh := congrFun (hs.symm.trans hz) ⟨n-1,by omega⟩
      simpa [socVec,htop.1,htop.2] using hh
    · intro f hf
      obtain ⟨a,b,h,hu'⟩ := (he f).mp hf
      have hb : b=0 := (mul_eq_zero.mp hu').resolve_left hu
      refine ⟨a,?_⟩
      rw [h,hb,← hst a 0,zero_smul,add_zero]
  have two (hu : u=0) : SocleDimTwo (fd K) n I := by
    apply hdim.2.mpr
    refine ⟨s,t,hs',(he t).mpr ⟨0,1,ht,by simp [hu]⟩,?_,?_⟩
    · intro a b h
      rw [hst] at h
      have ha := congrFun h ⟨n-1,by omega⟩
      have hb := congrFun h ⟨1,by omega⟩
      exact ⟨by simpa [socVec,htop.1,htop.2] using ha, hb⟩
    · intro f hf
      obtain ⟨a,b,h,_⟩ := (he f).mp hf
      exact ⟨a,b,h.trans (hst a b).symm⟩
  exact ⟨⟨one,fun h hz => socle_incompatible I h (two hz)⟩,
    ⟨two,fun h => by_contradiction fun hz => socle_incompatible I (one hz) h⟩⟩

theorem lengthFamily (n : Nat) (hn : 4 ≤ n) :
    ∃ fam : K → (Fin (n-3) → K) → PunctualIdeal (fd K) n,
      (∀ u v f, (fam u v).mem f ↔ familyMem (fd K) n u v f) ∧
      (∀ u v, IsNonCurvilinear (fd K) n (fam u v)) ∧
      (∀ u v a b, IdealEq (fd K) n (fam u v) (fam a b) → u=a ∧ v=b) ∧
      (∀ u v, (u ≠ 0 ↔ SocleDimOne (fd K) n (fam u v)) ∧
        (u = 0 ↔ SocleDimTwo (fd K) n (fam u v))) :=
    ⟨familyIdeal n hn,familyIdeal_mem n hn,family_nc n hn,
      fun u v a b => family_inj n hn u a v b,familyDims n hn⟩

theorem family_overlap (u : K) (v : Fin 1 → K) (f : TruncPoly (fd K) 4) :
    familyMem (fd K) 4 u v f ↔
      idealABCMem (fd K) ⟨(1,v 0,v 0*v 0+u), Or.inl one_ne_zero⟩ f := by
  have h1 : familyEvalX (fd K) 4 u v f 1 = f.coeff 1 0 := by
    change _ = _
    simp [familyEvalX,natSum,polyPowCoeff]
  have h2 : familyEvalX (fd K) 4 u v f 2 =
      f.coeff 2 0 + v 0*f.coeff 1 1 + (v 0*v 0+u)*f.coeff 0 2 := by
    simp [familyEvalX,natSum,polyPowCoeff]
    ring
  unfold familyMem idealABCMem
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ 1 * _ + _ + _ = 0)
  rw [one_mul, ← h2, ← h1]
  constructor
  · rintro ⟨h0,hy,h⟩
    exact ⟨h0,h 1 (by omega) (by omega),hy,h 2 (by omega) (by omega)⟩
  · rintro ⟨h0,hx,hy,hz⟩
    refine ⟨h0,hy,?_⟩
    intro k hk hkn
    interval_cases k <;> assumption
end Family

end
end OMA.MO263793

open OMA.MO263793

theorem OMA.solution : type_of% @OMA.S_mo_263793.main := by
  constructor
  · intro K F
    letI : Field K := asField F
    letI : DecidableEq K := F.decEq
    letI : NeZero (2 : K) := ⟨by rw [← one_add_one_eq_two]; exact F.two_ne_zero⟩
    have bridge : fd K = F := by cases F; rfl
    rw [← bridge]
    refine ⟨fun x => by have := minLength x; omega, fun x => by have := minLength x; omega,
      lengthThree, ?_, lengthFamily, family_overlap⟩
    obtain ⟨e,he⟩ := planeEquiv (K := K)
    obtain ⟨ec,hc⟩ := conicEquiv (K := K)
    refine ⟨mkFour,mkFour_nc,e,ec,mkFour_mem,he,hc,?_,fun v => ?_⟩
    · intro i
      have h := (isoA2 (vecA1 (fd K))).mpr ⟨i⟩
      change (0:K)*0 = 1*1 at h
      simpa using h
    · refine ⟨(socle4 v).1,(socle4 v).2,isoA2 v,?_⟩
      simpa [fSub,sub_eq_add_neg] using isoA1 v
  · exact f5Data.two_ne_zero
