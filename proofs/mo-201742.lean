import OMAStatements.S_mo_201742
import Mathlib

-- Problem: mo-201742
-- Upstream: https://mathoverflow.net/questions/201742
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_201742

open OMA.S_mo_201742
open AddMonoidAlgebra

variable {R : Type} [CommRing R]

noncomputable def encode : RawLaurent R → LaurentPolynomial R
  | [] => 0
  | (d,c) :: xs => single d c + encode xs

theorem encode_coeff (f : RawLaurent R) (k : Int) :
    (encode f).coeff k = lCoeff f k := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rcases a with ⟨d,c⟩
    simp only [encode, lCoeff, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply, ih]

theorem encode_eq (f g : RawLaurent R) : LEq f g ↔ encode f = encode g := by
  simp only [LEq, ← encode_coeff]
  exact ⟨LaurentPolynomial.ext, fun h k => by rw [h]⟩

theorem encode_append (f g : RawLaurent R) :
    encode (f ++ g) = encode f + encode g := by
  induction f with
  | nil => simp [encode]
  | cons a f ih =>
    rcases a with ⟨d,c⟩
    simp [encode, ih, add_assoc]

theorem encode_map (d : Int) (c : R) (g : RawLaurent R) :
    encode (g.map fun t => (d + t.1, c * t.2)) = single d c * encode g := by
  induction g with
  | nil => simp [encode]
  | cons a g ih =>
    rcases a with ⟨e,b⟩
    simp only [List.map_cons, encode, ih, mul_add, single_mul_single]

theorem encode_mul (f g : RawLaurent R) :
    encode (lMul f g) = encode f * encode g := by
  induction f with
  | nil => simp [lMul, encode]
  | cons a f ih =>
    rcases a with ⟨d,c⟩
    rw [show lMul ((d,c)::f) g = (g.map fun t => (d+t.1,c*t.2)) ++ lMul f g from rfl,
      encode_append, encode_map, ih, encode, add_mul]

theorem encode_mono (c : R) (d : Int) :
    encode (lMonomial c d) = single d c := by simp [lMonomial, encode]

theorem encode_one : encode (lOne R) = 1 := by change single 0 (1 : R) + 0 = 1; rw [add_zero, ← one_def]

theorem unit_encode (f : RawLaurent R) :
    IsLaurentUnit f → ∃ g : LaurentPolynomial R, encode f * g = 1 := by
  rintro ⟨g,h⟩
  exact ⟨encode g, by simpa [encode_mul, encode_one] using (encode_eq _ _).mp h⟩

variable [IsDomain R]

omit [IsDomain R] in
theorem extreme_coeff (p q : LaurentPolynomial R) (d e : Int)
    (hd : d ∈ p.coeff.support) (he : e ∈ q.coeff.support)
    (hu : (∀ i ∈ p.coeff.support, i ≤ d) ∧ (∀ j ∈ q.coeff.support, j ≤ e) ∨
      (∀ i ∈ p.coeff.support, d ≤ i) ∧ (∀ j ∈ q.coeff.support, e ≤ j)) :
    (p*q).coeff (d+e) = p.coeff d * q.coeff e := by
  rw [coeff_mul]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single_of_mem d hd]
  · rw [Finset.sum_eq_single_of_mem e he]
    · simp
    · intro j hj hje
      have hn : d+j ≠ d+e := by omega
      simp [hn]
  · intro i hi hid
    apply Finset.sum_eq_zero
    intro j hj
    have hn : i+j ≠ d+e := by
      rcases hu with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · have := hp i hi; have := hq j hj; omega
      · have := hp i hi; have := hq j hj; omega
    simp [hn]

theorem upper_lower (p q : LaurentPolynomial R) (h : p*q = 1) :
    ∃ d e : Int, d+e=0 ∧
      (∀ i ∈ p.coeff.support, i=d) ∧ (∀ i ∈ q.coeff.support, i=e) := by
  have hp : p ≠ 0 := by intro hp; simp [hp] at h
  have hq : q ≠ 0 := by intro hq; simp [hq] at h
  have hpn : p.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hp
  have hqn : q.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hq
  let d := p.coeff.support.max' hpn
  let e := q.coeff.support.max' hqn
  let a := p.coeff.support.min' hpn
  let b := q.coeff.support.min' hqn
  have hd : d ∈ p.coeff.support := Finset.max'_mem _ _
  have he : e ∈ q.coeff.support := Finset.max'_mem _ _
  have ha : a ∈ p.coeff.support := Finset.min'_mem _ _
  have hb : b ∈ q.coeff.support := Finset.min'_mem _ _
  have pu (i : Int) (hi : i ∈ p.coeff.support) : i ≤ d := Finset.le_max' _ _ hi
  have qu (i : Int) (hi : i ∈ q.coeff.support) : i ≤ e := Finset.le_max' _ _ hi
  have pl (i : Int) (hi : i ∈ p.coeff.support) : a ≤ i := Finset.min'_le _ _ hi
  have ql (i : Int) (hi : i ∈ q.coeff.support) : b ≤ i := Finset.min'_le _ _ hi
  have hde := extreme_coeff p q d e hd he (Or.inl ⟨pu,qu⟩)
  have hab := extreme_coeff p q a b ha hb (Or.inr ⟨pl,ql⟩)
  have hzero (i : Int) (hi : i ≠ 0) : (1 : LaurentPolynomial R).coeff i = 0 := by
    rw [one_def, coeff_single, Finsupp.single_apply, if_neg (Ne.symm hi)]
  have hde0 : d+e=0 := by
    by_contra hn
    rw [h, hzero _ hn] at hde
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hd) (Finsupp.mem_support_iff.mp he) hde.symm
  have hab0 : a+b=0 := by
    by_contra hn
    rw [h, hzero _ hn] at hab
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) hab.symm
  have had := pu a ha
  have hbe := qu b hb
  exact ⟨d,e,hde0,fun i hi => by have := pu i hi; have := pl i hi; omega,
    fun i hi => by have := qu i hi; have := ql i hi; omega⟩

omit [IsDomain R] in
theorem single_of_support (p : LaurentPolynomial R) (d : Int)
    (h : ∀ i ∈ p.coeff.support, i=d) : p = single d (p.coeff d) := by
  apply LaurentPolynomial.ext
  intro i
  by_cases hi : d = i
  · subst i; rw [coeff_single, Finsupp.single_eq_same]
  · rw [coeff_single, Finsupp.single_apply, if_neg hi]
    by_contra hn
    exact hi (h i (Finsupp.mem_support_iff.mpr hn)).symm

theorem unit_mono (f : RawLaurent R) :
    IsLaurentUnit f ↔ ∃ (c v : R) (d : Int), c*v=1 ∧ LEq f (lMonomial c d) := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := unit_encode f h
    obtain ⟨d,e,hde,hd,he⟩ := upper_lower (encode f) q hq
    have hf := single_of_support (encode f) d hd
    have hg := single_of_support q e he
    have hx := hq
    rw [hf, hg, single_mul_single, hde, one_def] at hx
    have hc := congrArg (fun p : LaurentPolynomial R => p.coeff 0) hx
    refine ⟨(encode f).coeff d,q.coeff e,d, by simpa only [coeff_single, Finsupp.single_eq_same] using hc, ?_⟩
    exact (encode_eq _ _).mpr (hf.trans (encode_mono _ _).symm)
  · rintro ⟨c,v,d,hcv,hf⟩
    refine ⟨lMonomial v (-d), (encode_eq _ _).mpr ?_⟩
    rw [encode_mul, (encode_eq _ _).mp hf, encode_mono, encode_mono,
      single_mul_single, hcv, add_neg_cancel, encode_one, one_def]


omit [IsDomain R] in
theorem mono_unit (c v : R) (d : Int) (h : c*v=1) :
    IsLaurentUnit (lMonomial c d) := by
  refine ⟨lMonomial v (-d), (encode_eq _ _).mpr ?_⟩
  rw [encode_mul, encode_mono, encode_mono, single_mul_single, h, add_neg_cancel,
    encode_one, one_def]

omit [IsDomain R] in
theorem const_chart (c v : R) (h : c*v=1) :
    IsU0Unit (lMonomial c 0) ∧ IsU1Unit (lMonomial c 0) := by
  have hmul : LEq (lMul (lMonomial c 0) (lMonomial v 0)) (lOne R) := by
    apply (encode_eq _ _).mpr
    rw [encode_mul, encode_mono, encode_mono, single_mul_single, h, add_zero,
      encode_one, one_def]
  have h0 (a : R) : IsRegU0 (lMonomial a 0) := by
    intro k hk
    have hn : (0 : Int) ≠ k := by omega
    simp [lMonomial, lCoeff, hn]
  have h1 (a : R) : IsRegU1 (lMonomial a 0) := by
    intro k hk
    have hn : (0 : Int) ≠ k := by omega
    simp [lMonomial, lCoeff, hn]
  exact ⟨⟨h0 c, lMonomial v 0, h0 v, hmul⟩, ⟨h1 c, lMonomial v 0, h1 v, hmul⟩⟩

theorem reg_const (f g : RawLaurent R) (h : LEq (lMul f g) (lOne R))
    (P : Int → Prop) (hf : ∀ i, lCoeff f i ≠ 0 → P i)
    (hg : ∀ i, lCoeff g i ≠ 0 → P i)
    (hP : ∀ i j, i+j=0 → P i → P j → i=0) :
    ∃ c : R, c ≠ 0 ∧ encode f = single 0 c := by
  have hmul : encode f * encode g = 1 := by
    simpa only [encode_mul, encode_one] using (encode_eq _ _).mp h
  obtain ⟨d,e,hde,hd,he⟩ := upper_lower (encode f) (encode g) hmul
  have hfn : encode f ≠ 0 := by intro hh; simp [hh] at hmul
  have hgn : encode g ≠ 0 := by intro hh; simp [hh] at hmul
  have hfs := single_of_support (encode f) d hd
  have hgs := single_of_support (encode g) e he
  have hn : (encode f).coeff d ≠ 0 := by
    intro hh
    exact hfn (by rw [hfs, hh, single_zero])
  have hm : (encode g).coeff e ≠ 0 := by
    intro hh
    exact hgn (by rw [hgs, hh, single_zero])
  have hdz : d=0 := hP d e hde (hf d (by rwa [← encode_coeff])) (hg e (by rwa [← encode_coeff]))
  exact ⟨_,hn,by simpa only [hdz] using hfs⟩

theorem chart0 (f : RawLaurent R) (h : IsU0Unit f) :
    ∃ c : R, c ≠ 0 ∧ encode f = single 0 c := by
  obtain ⟨hf,g,hg,h⟩ := h
  exact reg_const f g h (fun i => 0 ≤ i)
    (fun i hi => by by_contra! hn; exact hi (hf i hn))
    (fun i hi => by by_contra! hn; exact hi (hg i hn))
    (by intros; omega)

theorem chart1 (f : RawLaurent R) (h : IsU1Unit f) :
    ∃ c : R, c ≠ 0 ∧ encode f = single 0 c := by
  obtain ⟨hf,g,hg,h⟩ := h
  exact reg_const f g h (fun i => i ≤ 0)
    (fun i hi => by by_contra! hn; exact hi (hf i hn))
    (fun i hi => by by_contra! hn; exact hi (hg i hn))
    (by intros; omega)

omit [IsDomain R] in
theorem same_exp {c b : R} {d e : Int} (hc : c ≠ 0)
    (h : single d c = single e b) : d=e := by
  have hh := congrArg (fun p : LaurentPolynomial R => p.coeff d) h
  by_contra hn
  rw [coeff_single, coeff_single, Finsupp.single_eq_same, Finsupp.single_apply,
    if_neg (Ne.symm hn)] at hh
  exact hc hh

theorem iso_mono {f g : RawLaurent R} {c v b w : R} {d e : Int}
    (hc : c*v=1) (hb : b*w=1)
    (hf : encode f = single d c) (hg : encode g = single e b) :
    LineBundleIso f g ↔ d=e := by
  constructor
  · rintro ⟨u₀,u₁,h₀,h₁,h⟩
    obtain ⟨x,hx,hx'⟩ := chart0 u₀ h₀
    obtain ⟨y,_,hy'⟩ := chart1 u₁ h₁
    have he := (encode_eq _ _).mp h
    rw [encode_mul, encode_mul, hf, hg, hx', hy',
      single_mul_single, single_mul_single, add_zero, zero_add] at he
    have hcn : c ≠ 0 := by intro hh; simp [hh] at hc
    exact same_exp (mul_ne_zero hcn hx) he
  · intro h
    subst e
    refine ⟨lMonomial b 0,lMonomial c 0,(const_chart b w hb).1,
      (const_chart c v hc).2,(encode_eq _ _).mpr ?_⟩
    rw [encode_mul, encode_mul, hf, hg, encode_mono, encode_mono,
      single_mul_single, single_mul_single, add_zero, zero_add]

theorem square_iff (d : Int) :
    HasSquareRootBundle (lMonomial (1 : R) d) ↔ ∃ k : Int, d=2*k := by
  constructor
  · rintro ⟨h,hu,hi⟩
    obtain ⟨c,v,k,hcv,hmono⟩ := (unit_mono h).mp hu
    have hh : encode h = single k c := ((encode_eq _ _).mp hmono).trans (encode_mono _ _)
    have hs : encode (lMul h h) = single (k+k) (c*c) := by rw [encode_mul, hh, single_mul_single]
    have hv : (c*c)*(v*v)=1 := by calc
      _ = (c*v)*(c*v) := by ring
      _ = 1 := by rw [hcv, mul_one]
    have he := (iso_mono hv (one_mul (1 : R)) hs (encode_mono 1 d)).mp hi
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    refine ⟨lMonomial (1 : R) k, mono_unit 1 1 k (one_mul 1), ?_⟩
    have hs : encode (lMul (lMonomial (1 : R) k) (lMonomial 1 k)) = single (k+k) 1 := by
      rw [encode_mul, encode_mono, single_mul_single, one_mul]
    exact (iso_mono (one_mul (1 : R)) (one_mul (1 : R)) hs (encode_mono 1 d)).mpr (by omega)

theorem gerbe_iff (g : RawLaurent R) (c v : R) (d e : Int)
    (hc : c*v=1) (hg : encode g = single d c) :
    GerbeClassEq g (lMonomial (1 : R) e) ↔ ∃ k : Int, d=2*k+e := by
  constructor
  · rintro ⟨h,hu,hi⟩
    obtain ⟨a,b,k,hab,hm⟩ := (unit_mono h).mp hu
    have hh : encode h = single k a := ((encode_eq _ _).mp hm).trans (encode_mono _ _)
    have hs : encode (lMul (lMul h h) (lMonomial (1 : R) e)) = single (k+k+e) (a*a) := by
      rw [encode_mul, encode_mul, hh, encode_mono, single_mul_single, single_mul_single, mul_one]
    have hv : (a*a)*(b*b)=1 := by calc
      _ = (a*b)*(a*b) := by ring
      _ = 1 := by rw [hab, mul_one]
    have he := (iso_mono hc hv hg hs).mp hi
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    refine ⟨lMonomial (1 : R) k, mono_unit 1 1 k (one_mul 1), ?_⟩
    have hs : encode (lMul (lMul (lMonomial (1 : R) k) (lMonomial 1 k)) (lMonomial 1 e)) =
        single (k+k+e) 1 := by
      rw [encode_mul, encode_mul, encode_mono, encode_mono, single_mul_single, single_mul_single, one_mul, one_mul]
    exact (iso_mono hc (one_mul (1 : R)) hg hs).mpr (by omega)


theorem square_one (s : R) : s*s=1 ↔ s=1 ∨ s= -1 := by
  constructor
  · intro h
    have hz : (s-1)*(s+1)=0 := by calc
      _ = s*s-1 := by ring
      _ = 0 := by rw [h, sub_self]
    rcases mul_eq_zero.mp hz with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · exact Or.inr (eq_neg_of_add_eq_zero_left he)
  · rintro (rfl | rfl) <;> simp

omit [IsDomain R] in
theorem projective_self (p : R × R) : ProjEq p p := by
  exact ⟨1,1,one_mul 1,by simp,by simp⟩

omit [IsDomain R] in
theorem weighted_self (p : R × R) : P22Hom p p 1 := by
  exact ⟨⟨1,one_mul 1⟩,by simp,by simp⟩

omit [IsDomain R] in
theorem weighted_comp (p q r : R × R) (s₁ s₂ : R)
    (h₁ : P22Hom p q s₁) (h₂ : P22Hom q r s₂) :
    P22Hom p r (s₂*s₁) := by
  obtain ⟨⟨t₁,ht₁⟩,h₁a,h₁b⟩ := h₁
  obtain ⟨⟨t₂,ht₂⟩,h₂a,h₂b⟩ := h₂
  refine ⟨⟨t₁*t₂,?_⟩,?_,?_⟩
  · calc
      _ = (s₁*t₁)*(s₂*t₂) := by ring
      _ = 1 := by rw [ht₁,ht₂,one_mul]
  · rw [h₂a,h₁a]; ring
  · rw [h₂b,h₁b]; ring

omit [IsDomain R] in
theorem weighted_inv (p q : R × R) (s : R) (h : P22Hom p q s) :
    ∃ t, P22Hom q p t ∧ s*t=1 := by
  obtain ⟨⟨t,ht⟩,ha,hb⟩ := h
  have ht' : t*s=1 := by rwa [mul_comm]
  refine ⟨t,⟨⟨s,ht'⟩,?_,?_⟩,ht⟩
  · rw [ha]
    calc
      _ = (1*1)*p.1 := by simp
      _ = _ := by rw [← ht']; ring
  · rw [hb]
    calc
      _ = (1*1)*p.2 := by simp
      _ = _ := by rw [← ht']; ring

theorem weighted_stab (p : R × R) (hp : IsNonZeroPair p) (s : R) :
    P22Hom p p s ↔ s=1 ∨ s= -1 := by
  constructor
  · rintro ⟨_,ha,hb⟩
    apply (square_one s).mp
    rcases hp with h | h
    · apply mul_right_cancel₀ h
      simpa only [one_mul] using ha.symm
    · apply mul_right_cancel₀ h
      simpa only [one_mul] using hb.symm
  · intro hs
    have h := (square_one s).mpr hs
    exact ⟨⟨s,h⟩,by rw [h,one_mul],by rw [h,one_mul]⟩

omit [IsDomain R] in
theorem weighted_proj (p q : R × R)
    (hsq : ∀ u : R, (∃ v : R, u*v=1) → ∃ r : R, r*r=u) :
    (∃ s : R, P22Hom p q s) ↔ ProjEq p q := by
  constructor
  · rintro ⟨s,⟨t,ht⟩,ha,hb⟩
    refine ⟨s*s,t*t,?_,ha,hb⟩
    calc
      _ = (s*t)*(s*t) := by ring
      _ = 1 := by rw [ht,one_mul]
  · rintro ⟨u,v,hu,ha,hb⟩
    obtain ⟨s,hs⟩ := hsq u ⟨v,hu⟩
    refine ⟨s,⟨s*v,?_⟩,by rwa [hs],by rwa [hs]⟩
    rw [← mul_assoc,hs,hu]

theorem cob_zero (β : Fin 6 → Bool) :
    sphereIntegral (cechCoboundary β) = false := by
  have h : ∀ a b c d e f : Bool,
      xor (xor (xor (xor d e) f) (xor (xor b c) f))
          (xor (xor (xor a c) e) (xor (xor a b) d)) = false := by decide
  exact h (β 0) (β 1) (β 2) (β 3) (β 4) (β 5)

theorem cob_iff (α : Fin 4 → Bool) :
    (∃ β : Fin 6 → Bool, ∀ f : Fin 4, α f = cechCoboundary β f) ↔
      sphereIntegral α = false := by
  constructor
  · rintro ⟨β,hβ⟩
    have h : α = cechCoboundary β := funext hβ
    rw [h,cob_zero]
  · intro h
    let β : Fin 6 → Bool := fun j =>
      match j.val with
      | 3 => α 3
      | 4 => α 2
      | 5 => α 1
      | _ => false
    refine ⟨β,?_⟩
    intro f
    fin_cases f
    · have hh : ∀ a b c d : Bool, xor (xor a b) (xor c d) = false →
          a = xor (xor d c) b := by decide
      exact hh (α 0) (α 1) (α 2) (α 3) h
    · change α 1 = xor (xor false false) (α 1)
      cases α 1 <;> rfl
    · change α 2 = xor (xor false false) (α 2)
      cases α 2 <;> rfl
    · change α 3 = xor (xor false false) (α 3)
      cases α 3 <;> rfl

theorem integral_xor (α₁ α₂ : Fin 4 → Bool) :
    sphereIntegral (fun f => xor (α₁ f) (α₂ f)) =
      xor (sphereIntegral α₁) (sphereIntegral α₂) := by
  have h : ∀ a b c d e f g i : Bool,
      xor (xor (xor a e) (xor b f)) (xor (xor c g) (xor d i)) =
        xor (xor (xor a b) (xor c d)) (xor (xor e f) (xor g i)) := by decide
  exact h (α₁ 0) (α₁ 1) (α₁ 2) (α₁ 3) (α₂ 0) (α₂ 1) (α₂ 2) (α₂ 3)

theorem cocycle_iff (α₁ α₂ : Fin 4 → Bool) :
    Cohomologous α₁ α₂ ↔ sphereIntegral α₁ = sphereIntegral α₂ := by
  unfold Cohomologous
  rw [cob_iff (fun f => xor (α₁ f) (α₂ f)),integral_xor]
  have h : ∀ a b : Bool, xor a b = false ↔ a=b := by decide
  exact h _ _

end OMA.Aux_mo_201742

open OMA.S_mo_201742 OMA.Aux_mo_201742 in
theorem OMA.solution : type_of% @OMA.S_mo_201742.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R inst hn htwo hd
    have : Nontrivial R := ⟨⟨1,0,hn⟩⟩
    have : NoZeroDivisors R := ⟨fun {a b} => hd a b⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    refine ⟨?_,?_,?_⟩
    · intro p _
      refine ⟨?_,⟨one_mul 1,projective_self p⟩,?_⟩
      · intro ε
        exact ⟨fun h => (square_one ε).mp h.1,fun h => ⟨(square_one ε).mpr h,projective_self p⟩⟩
      · intro h
        exact htwo (by nth_rw 2 [h]; simp)
    · intro p hp
      exact ⟨weighted_self p,weighted_comp p,weighted_inv p,weighted_stab p hp⟩
    · intro hs p q _ _
      exact weighted_proj p q hs
  · intro R inst hn hd
    have : Nontrivial R := ⟨⟨1,0,hn⟩⟩
    have : NoZeroDivisors R := ⟨fun {a b} => hd a b⟩
    have : IsDomain R := NoZeroDivisors.to_isDomain R
    refine ⟨unit_mono,?_,?_,square_iff,?_,?_,?_,?_⟩
    · intro g hg
      obtain ⟨c,v,d,hcv,hm⟩ := (unit_mono g).mp hg
      exact ⟨d,(iso_mono hcv (one_mul (1 : R))
        (((encode_eq _ _).mp hm).trans (encode_mono _ _)) (encode_mono 1 d)).mpr rfl⟩
    · intro d e
      exact iso_mono (one_mul (1 : R)) (one_mul (1 : R)) (encode_mono 1 d) (encode_mono 1 e)
    · exact (square_iff 0).mpr ⟨0,by omega⟩
    · intro h
      obtain ⟨k,hk⟩ := (square_iff 1).mp h
      omega
    · intro h
      obtain ⟨k,hk⟩ := (gerbe_iff (lMonomial (1 : R) 0) 1 1 0 1 (one_mul 1) (encode_mono 1 0)).mp h
      omega
    · intro g hg
      obtain ⟨c,v,d,hcv,hm⟩ := (unit_mono g).mp hg
      have henc := ((encode_eq _ _).mp hm).trans (encode_mono _ _)
      rw [gerbe_iff g c v d 0 hcv henc,gerbe_iff g c v d 1 hcv henc]
      constructor
      · by_cases h : d % 2 = 0
        · exact Or.inl ⟨d / 2,by omega⟩
        · exact Or.inr ⟨d / 2,by omega⟩
      · rintro ⟨⟨k,hk⟩,⟨j,hj⟩⟩
        omega
  · refine ⟨cob_iff,cocycle_iff,?_,?_,?_⟩
    · rw [cocycle_iff]
      rfl
    · rw [cocycle_iff]
      decide
    · intro α
      have ht : sphereIntegral trivCocycle = false := rfl
      have hp : sphereIntegral p22Cocycle = true := rfl
      rw [cocycle_iff,cocycle_iff,ht,hp]
      cases sphereIntegral α <;> decide
  · exact ⟨Int,inferInstance,by decide,by decide,fun a b => mul_eq_zero.mp⟩
