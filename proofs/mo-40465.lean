import OMAStatements.S_mo_40465


/-! Signed paths and their nullity generating series for MathOverflow 40465.
Question by Łukasz Grabowski (CC BY-SA 3.0). -/

namespace SignedPath
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

/-- Equation at internal vertex i+1 of a signed path with m edges. -/
def Harmonic (m : ℕ) (s u : ℕ → ℚ) : Prop :=
  u 0 = 0 ∧ u m = 0 ∧ ∀ i, i + 1 < m →
    (s i + s (i+1))*u (i+1) - s i*u i - s (i+1)*u (i+2) = 0

/-- Every potential satisfying the Dirichlet matrix equation is a unique
scalar multiple on the path of the sequence of partial sums. -/
theorem dirichlet {m : ℕ} (hm : 0 < m) (s u : ℕ → ℚ)
    (hs : ∀ i < m, s i * s i = 1) :
    Harmonic m s u ↔ ∃! c : ℚ,
      (∀ j ≤ m, u j = c * ∑ i ∈ range j, s i) ∧
      c * ∑ i ∈ range m, s i = 0 := by
  constructor
  · rintro ⟨h0, hm0, hrow⟩
    let c := s 0 * (u 1 - u 0)
    have hflux : ∀ i < m, s i * (u (i+1) - u i) = c := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have h := ih (by omega)
        have he := hrow i hi
        linarith
    have hdiff (i : ℕ) (hi : i < m) : u (i+1)-u i = c * s i := by
      calc
        _ = (s i*s i)*(u (i+1)-u i) := by rw [hs i hi,one_mul]
        _ = (s i*(u (i+1)-u i))*s i := by ring
        _ = _ := by rw [hflux i hi]
    have hu (j : ℕ) (hj : j ≤ m) : u j = c * ∑ i ∈ range j,s i := by
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        rw [sum_range_succ]
        linarith [hdiff j (by omega), ih (by omega)]
    refine ⟨c, ⟨hu, (hu m le_rfl).symm.trans hm0⟩, ?_⟩
    rintro b ⟨hb,_⟩
    have he := hb 1 (by omega)
    simp only [sum_range_one] at he
    dsimp [c]
    rw [h0,sub_zero,he]
    calc
      b = b * (s 0 * s 0) := by rw [hs 0 hm,mul_one]
      _ = _ := by ring
  · rintro ⟨c, ⟨hu, hfinal⟩, _⟩
    refine ⟨by simpa using hu 0 (by omega), (hu m le_rfl).trans hfinal, ?_⟩
    intro i hi
    have hdiff (j : ℕ) (hj : j < m) : u (j+1)-u j = c * s j := by
      rw [hu (j+1) (by omega), hu j (by omega), sum_range_succ]
      ring
    have hflux (j : ℕ) (hj : j < m) : s j * (u (j+1)-u j) = c := by
      rw [hdiff j hj,← mul_assoc,mul_comm (s j) c,mul_assoc,hs j hj,mul_one]
    linarith [hflux i (by omega), hflux (i+1) hi]

def central : PowerSeries ℚ := PowerSeries.mk fun n => (n.centralBinom : ℚ)

theorem differential : derivative ℚ central =
    C 4 * (derivative ℚ central * X) + C 2 * central := by
  ext n
  rw [map_add,coeff_C_mul,coeff_C_mul,coeff_derivative]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero]
    norm_num [central, coeff_mk, Nat.centralBinom]
  | succ n =>
    have h : ((n+1:ℕ)+1 : ℚ) * (((n+1)+1).centralBinom : ℚ) =
        2 * (2*(n+1:ℕ)+1 : ℚ) * ((n+1).centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
    rw [show coeff (n+1) (derivative ℚ central * X) = coeff n (derivative ℚ central) by simp, coeff_derivative]
    simp only [central,coeff_mk,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem central_algebraic : (1-C 4*X)*central^2 = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz,derivative_pow,map_sub,derivative_one,Derivation.leibniz,
      derivative_C,derivative_X]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul, mul_zero,
      add_zero, mul_one, zero_sub]
    have h := differential
    have hc : (C (4:ℚ) : PowerSeries ℚ) = 4 := map_natCast _ 4
    have hb : (C (2:ℚ) : PowerSeries ℚ) = 2 := map_natCast _ 2
    rw [hc,hb] at h
    rw [hc]
    linear_combination (2*central) * h
  · simp [central,constantCoeff_mk, Nat.centralBinom]

end
end SignedPath


namespace SignedWindows
abbrev Block := Matrix (Fin 2) (Fin 2) ℚ
abbrev Triple := Bool × Bool × Bool
def sign (t : Bool) : ℚ := if t then 1 else -1

def block (a b c : Bool) : Block :=
  !![sign a + sign b, -sign b; -sign b, sign b + sign c]

def triple (w : Block) : Triple :=
  (decide (w 0 0 + w 0 1 = 1), decide (w 0 1 = -1), decide (w 1 1 + w 0 1 = 1))

@[simp] theorem triple_block (a b c : Bool) : triple (block a b c) = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> norm_num [triple,block,sign,Matrix.of_apply]

def decode (w : Block) : Option Triple :=
  let t := triple w
  if w = block t.1 t.2.1 t.2.2 then some t else none

@[simp] theorem decode_block (a b c : Bool) : decode (block a b c) = some (a,b,c) := by
  simp [decode]

theorem recover {w : Block} {a b c : Bool} (h : decode w = some (a,b,c)) :
    w = block a b c := by
  unfold decode at h
  dsimp only at h
  split at h
  next ht =>
    rw [Option.some.inj h] at ht
    exact ht
  next => contradiction

inductive State | start | dead | pair (a b : Bool)
  deriving DecidableEq, Fintype

def next (s : State) (w : Block) : State :=
  match s,decode w with
  | .start, some (_,b,c) => .pair b c
  | .pair a b,some (a',b',c) => if a=a' ∧ b=b' then .pair b c else .dead
  | _,_ => .dead

def machine : DFA Block State where
  step := next
  start := .start
  accept := {s | ∃ a b, s = .pair a b}

/-- The finite alphabet is the eight valid rational matrix blocks; all other
matrices go to the dead state in the ambient rational-matrix recognizer. -/
def finiteMachine : DFA Triple State where
  step s t := next s (block t.1 t.2.1 t.2.2)
  start := .start
  accept := machine.accept

theorem sizes : Fintype.card State = 6 ∧ Fintype.card Triple = 8 := by decide

def trail (a b : Bool) : List Bool → List Block
  | [] => []
  | c :: tail => block a b c :: trail b c tail

theorem dead (w : List Block) : machine.evalFrom .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [DFA.evalFrom_cons]
    have hd : machine.step .dead x = .dead := by cases h : decode x <;> rfl
    simpa only [hd] using ih

theorem accepts_pair (a b : Bool) (w : List Block) :
    w ∈ machine.acceptsFrom (.pair a b) ↔ ∃ rest, w = trail a b rest := by
  induction w generalizing a b with
  | nil =>
    exact ⟨fun _ => ⟨[],rfl⟩, fun _ => ⟨a,b,rfl⟩⟩
  | cons x xs ih =>
    constructor
    · intro hw
      change machine.evalFrom (.pair a b) (x::xs) ∈ machine.accept at hw
      rw [DFA.evalFrom_cons] at hw
      cases hd : decode x with
      | none =>
        have hd' : machine.step (.pair a b) x = .dead := by simp [machine,next,hd]
        rw [hd',dead] at hw
        obtain ⟨_,_,h⟩ := hw
        cases h
      | some t =>
        rcases t with ⟨a',b',c⟩
        by_cases h : a=a' ∧ b=b'
        · obtain ⟨rfl,rfl⟩ := h
          have hstep : machine.step (.pair a b) x = .pair b c := by simp [machine,next,hd]
          rw [hstep] at hw
          obtain ⟨rest,hr⟩ := (ih b c).mp hw
          exact ⟨c::rest,by rw [recover hd,hr]; rfl⟩
        · have hstep : machine.step (.pair a b) x = .dead := by simp [machine,next,hd,h]
          rw [hstep,dead] at hw
          obtain ⟨_,_,he⟩ := hw
          cases he
    · rintro ⟨rest,hr⟩
      cases rest with
      | nil => contradiction
      | cons c rest =>
        change x::xs = block a b c :: trail b c rest at hr
        obtain ⟨rfl,rfl⟩ := List.cons.inj hr
        change machine.evalFrom (.pair a b) _ ∈ machine.accept
        rw [DFA.evalFrom_cons]
        have hstep : machine.step (.pair a b) (block a b c) = .pair b c := by simp [machine,next]
        rw [hstep]
        exact (ih b c).mpr ⟨rest,rfl⟩

theorem accepts_iff (w : List Block) : w ∈ machine.accepts ↔
    ∃ a b c rest, w = block a b c :: trail b c rest := by
  cases w with
  | nil =>
    constructor
    · rintro ⟨a,b,he⟩
      cases he
    · rintro ⟨a,b,c,rest,he⟩
      cases he
  | cons x xs =>
    constructor
    · intro hw
      change machine.evalFrom .start (x::xs) ∈ machine.accept at hw
      rw [DFA.evalFrom_cons] at hw
      cases hd : decode x with
      | none =>
        have hs : machine.step .start x = .dead := by simp [machine,next,hd]
        rw [hs,dead] at hw
        obtain ⟨_,_,he⟩ := hw
        cases he
      | some t =>
        rcases t with ⟨a,b,c⟩
        have hs : machine.step .start x = .pair b c := by simp [machine,next,hd]
        rw [hs] at hw
        obtain ⟨rest,hr⟩ := (accepts_pair b c xs).mp hw
        exact ⟨a,b,c,rest,by rw [recover hd,hr]⟩
    · rintro ⟨a,b,c,rest,h⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      change machine.evalFrom .start _ ∈ machine.accept
      rw [DFA.evalFrom_cons]
      have hs : machine.step .start (block a b c) = .pair b c := by simp [machine,next]
      rw [hs]
      exact (accepts_pair b c _).mpr ⟨rest,rfl⟩

end SignedWindows


namespace SignedPath
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

def tailSeries : PowerSeries ℚ := PowerSeries.mk fun j => ((j+2).centralBinom : ℚ)
def nullitySeries : PowerSeries ℚ := X^3 * expand 2 (by decide) tailSeries

theorem coeff_nullity (n : ℕ) (hn : 2 ≤ n) :
    coeff n nullitySeries =
      ((if Even (n+1) then (n+1).choose ((n+1)/2) else 0 : ℕ) : ℚ) := by
  by_cases he : Even (n+1)
  · obtain ⟨j,hj⟩ := he
    have jj : 2 ≤ j := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le jj
    have nn : n = 2*k+3 := by omega
    rw [nn, nullitySeries, coeff_X_pow_mul, coeff_expand_mul]
    simp only [tailSeries,coeff_mk,Nat.centralBinom]
    rw [if_pos (show Even (2*k+3+1) from ⟨k+2,by omega⟩)]
    congr 2; omega
  · rw [if_neg he,Nat.cast_zero]
    by_cases h2 : n = 2
    · subst n
      simp [nullitySeries,coeff_X_pow_mul',show ¬3 ≤ 2 by decide]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have hdiv : ¬ 2 ∣ k := by
        rintro ⟨t,ht⟩
        exact he ⟨t+2,by omega⟩
      have nn : n = k+3 := by omega
      rw [nn,nullitySeries,coeff_X_pow_mul,coeff_expand_of_not_dvd _ _ _ hdiv]

theorem central_split : central = 1 + C 2*X + X^2*tailSeries := by
  ext n
  cases n with
  | zero => norm_num [central,coeff_mk,coeff_zero_eq_constantCoeff_apply,Nat.centralBinom]
  | succ n =>
    cases n with
    | zero => norm_num [central,coeff_mk,coeff_C_mul, Nat.centralBinom, coeff_mul, Finset.Nat.antidiagonal_succ]
    | succ n =>
      simp only [map_add, coeff_C_mul, coeff_X, coeff_one, central, coeff_mk]
      rw [show coeff (n+2) (X^2*tailSeries) = coeff n tailSeries by exact coeff_X_pow_mul _ _ _]
      simp [tailSeries]

theorem series_certificate :
    (1 - C 4*X^2) * (1 + C 2*X^2 + X*nullitySeries)^2 = 1 := by
  have h := congrArg (expand 2 (by decide) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) central_algebraic
  change _ = _ at h
  simp only [map_mul,map_sub,map_one,map_pow,expand_C,expand_X] at h
  have hh := congrArg (expand 2 (by decide) : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) central_split
  simp only [map_add,map_mul,map_one,map_pow,expand_C,expand_X] at hh
  rw [hh] at h
  convert h using 1
  unfold nullitySeries
  ring

theorem no_rational_square (p q : ℚ[X]) (hq : q ≠ 0) :
    (1 - 4*Polynomial.X^2)*p^2 ≠ q^2 := by
  intro he
  have hp : p ≠ 0 := by
    rintro rfl
    simp at he
    exact pow_ne_zero 2 hq he.symm
  let a : ℚ := 1/2
  let b : ℚ[X] := Polynomial.C (-4) * Polynomial.X - Polynomial.C 2
  have hb : ¬ b.IsRoot a := by norm_num [b,a,Polynomial.IsRoot]
  have hb0 : b ≠ 0 := by intro hz; simp [hz,Polynomial.IsRoot] at hb
  have factor : (1-4*Polynomial.X^2 : ℚ[X]) = (Polynomial.X - Polynomial.C a)*b := by
    apply Polynomial.funext
    intro x
    simp [a,b]
    ring
  have hdiff := congrArg (Polynomial.rootMultiplicity a) he
  have hf := Polynomial.X_sub_C_ne_zero a
  rw [factor,pow_two,pow_two,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hb0) (mul_ne_zero hp hp)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hf hb0),
    Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero hb,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp hp),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hq hq)] at hdiff
  omega

theorem series_irrational (p q : ℚ[X]) (hq : q ≠ 0) :
    (q : PowerSeries ℚ) * nullitySeries ≠ p := by
  intro he
  let a : ℚ[X] := (1 + 2*Polynomial.X^2)*q + Polynomial.X*p
  apply no_rational_square a q hq
  apply Polynomial.coe_injective (R := ℚ)
  have hc : (C (4:ℚ) : PowerSeries ℚ) = 4 := map_natCast _ 4
  have hb : (C (2:ℚ) : PowerSeries ℚ) = 2 := map_natCast _ 2
  have cert := series_certificate
  rw [hc,hb] at cert
  dsimp [a]
  push_cast
  have h4 : ((4 : ℚ[X]) : PowerSeries ℚ) = 4 :=
    map_natCast Polynomial.coeToPowerSeries.ringHom 4
  have h2 : ((2 : ℚ[X]) : PowerSeries ℚ) = 2 :=
    map_natCast Polynomial.coeToPowerSeries.ringHom 2
  rw [h4,h2]
  rw [← he]
  linear_combination (q : PowerSeries ℚ)^2 * cert

end
end SignedPath


namespace SignedPath
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

theorem coeff_square (n : ℕ) : coeff n (central^2) = (4:ℚ)^n := by
  induction n with
  | zero => norm_num [central,coeff_zero_eq_constantCoeff_apply,constantCoeff_mk,Nat.centralBinom]
  | succ n ih =>
    have h := congrArg (coeff (R:=ℚ) (n+1)) central_algebraic
    rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul] at h
    have shift : coeff (n+1) (X*central^2) = coeff n (central^2) := by simp
    rw [shift,ih, coeff_one] at h
    simp only [Nat.add_one_ne_zero,if_false] at h
    rw [pow_succ (4:ℚ) n]
    linarith

theorem convolution (n : ℕ) :
    ∑ z ∈ antidiagonal n, (z.1.centralBinom : ℝ)*z.2.centralBinom = 4^n := by
  have h := coeff_square n
  rw [pow_two,coeff_mul] at h
  simp only [central,coeff_mk] at h
  exact_mod_cast h

def term (r : ℝ) (n : ℕ) := (n.centralBinom : ℝ)*r^n

theorem sum_term {r : ℝ} (hr : 0≤r) (hl : 4*r<1) :
    Summable (term r) ∧ (∑' n,term r n)^2 = (1-4*r)⁻¹ := by
  have hge : 0≤4*r := by positivity
  have hov : ∀ n, 0 ≤ term r n := fun n => by dsimp [term]; positivity
  have hb : Summable (fun n => (4*r)^n) := summable_geometric_of_lt_one hge hl
  have hs : Summable (term r) := by
    apply Summable.of_nonneg_of_le hov _ hb
    intro n
    rw [term,mul_pow]
    gcongr
    exact_mod_cast Nat.centralBinom_le_four_pow n
  have habs : Summable (fun n => ‖term r n‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hov _)] using hs
  refine ⟨hs,?_⟩
  rw [pow_two,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm habs habs]
  calc
    _ = ∑' n, (4*r)^n := by
      apply tsum_congr
      intro n
      rw [mul_pow,← convolution n,Finset.sum_mul]
      apply sum_congr rfl
      intro z hz
      have he : z.1+z.2=n := mem_antidiagonal.mp hz
      rw [← he,pow_add]
      simp only [term]
      ring
    _ = _ := tsum_geometric_of_lt_one hge hl

/-- The convergent real nullity series grouped in pairs, with the first two
central-binomial terms omitted because matrices have at least two rows. -/
def realValue (x : ℝ) := (∑' j, term (x^2) (j+2))/x

theorem real_formula {x : ℝ} (hx : 0<x) (hsmall : x<1/2) :
    realValue x = (1/Real.sqrt (1-4*x^2)-1-2*x^2)/x := by
  have hlt : 4*x^2<1 := by nlinarith [mul_pos (show 0<1/2-x by linarith) (show 0<1/2+x by linarith)]
  obtain ⟨hs,he⟩ := sum_term (sq_nonneg x) hlt
  have hpos : 0 < 1-4*x^2 := by linarith
  have hsq := Real.sq_sqrt hpos.le
  have hv : 0 ≤ ∑' n,term (x^2) n :=
    tsum_nonneg (fun n => by dsimp [term]; positivity)
  have hroot : (∑' n,term (x^2) n) = 1/Real.sqrt (1-4*x^2) := by
    have hn := Real.sqrt_pos.mpr hpos
    apply (eq_div_iff hn.ne').mpr
    have hpow : ((∑' n,term (x^2) n)*Real.sqrt (1-4*x^2))^2=1 := by
      rw [mul_pow,he,hsq,inv_mul_cancel₀ hpos.ne']
    nlinarith [mul_nonneg hv hn.le]
  have hadd := hs.sum_add_tsum_nat_add 2
  rw [hroot] at hadd
  have first : ∑ j ∈ range 2, term (x^2) j = 1+2*x^2 := by
    norm_num [Finset.sum_range_succ,term,Nat.centralBinom]
  rw [first] at hadd
  unfold realValue
  congr 1
  linarith [hadd]

end
end SignedPath


/-! Actual finite signed Dirichlet matrices, their nullities, and their total
at each dimension. Source: Łukasz Grabowski, MathOverflow 40465 (CC BY-SA 3.0). -/

namespace SignedPathCounts
open Finset Matrix Module
noncomputable section

def sign (S : Finset ℕ) (i : ℕ) : ℚ := if i ∈ S then 1 else -1

theorem sign_sq (S : Finset ℕ) (i : ℕ) : sign S i * sign S i = 1 := by
  by_cases h : i ∈ S <;> simp [sign,h]

def vertex (n : ℕ) : ℕ → (Fin n → ℚ) →ₗ[ℚ] ℚ
  | 0 => 0
  | j+1 => if h : j<n then LinearMap.proj (R:=ℚ) (φ:=fun _ : Fin n => ℚ) ⟨j,h⟩ else 0

@[simp] theorem vertex_zero (n : ℕ) (u : Fin n → ℚ) : vertex n 0 u=0 := rfl
@[simp] theorem vertex_end (n : ℕ) (u : Fin n → ℚ) : vertex n (n+1) u=0 := by simp [vertex]
theorem vertex_inside {n j : ℕ} (u : Fin n → ℚ) (hj : j < n) :
    vertex n (j+1) u=u ⟨j,hj⟩ := by simp [vertex,hj]

def pathMap (n : ℕ) (S : Finset ℕ) : (Fin n → ℚ) →ₗ[ℚ] Fin n → ℚ :=
  LinearMap.pi fun i => (sign S i + sign S (i.val+1)) • vertex n (i.val+1) -
    sign S i • vertex n i.val - sign S (i.val+1) • vertex n (i.val+2)

def pathMatrix (n : ℕ) (S : Finset ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  LinearMap.toMatrix' (pathMap n S)

def nullity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :=
  Module.finrank ℚ (LinearMap.ker A.mulVecLin)

theorem path_map_row (n : ℕ) (S : Finset ℕ) (u : Fin n → ℚ) (i : Fin n) :
    (pathMap n S) u i =
    (sign S i + sign S (i.val+1))*vertex n (i.val+1) u -
    sign S i * vertex n i.val u - sign S (i.val+1) * vertex n (i.val+2) u := rfl

theorem matrix_mulVecLin (n : ℕ) (S : Finset ℕ) :
    (pathMatrix n S).mulVecLin = pathMap n S := by
  apply LinearMap.ext
  exact LinearMap.toMatrix'_mulVec (pathMap n S)

private theorem harmonic_iff (n : ℕ) (S : Finset ℕ) (u : Fin n → ℚ) :
    SignedPath.Harmonic (n+1) (sign S) (fun j => vertex n j u) ↔ u ∈ LinearMap.ker (pathMap n S) := by
  constructor
  · rintro ⟨_,_,h⟩
    apply LinearMap.mem_ker.mpr
    ext i
    exact h i.val (by omega)
  · intro h
    refine ⟨rfl,vertex_end n u,?_⟩
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp h) ⟨i,by omega⟩

def partialSums (n : ℕ) (S : Finset ℕ) : Fin n → ℚ := fun i => ∑ j ∈ range (i.val+1), sign S j

theorem ker_mem_iff (n : ℕ) (hn : 0<n) (S : Finset ℕ) (u : Fin n → ℚ) :
    u ∈ LinearMap.ker (pathMap n S) ↔
      ∃ c : ℚ, c • partialSums n S = u ∧ c*(∑ i ∈ range (n+1), sign S i) = 0 := by
  rw [← harmonic_iff,SignedPath.dirichlet (by omega) _ _ (fun i _ => sign_sq S i)]
  constructor
  · rintro ⟨c,⟨hc,he⟩,_⟩
    refine ⟨c,?_,he⟩
    ext i
    exact (vertex_inside u i.isLt) ▸ (hc (i.val+1) (by omega)).symm
  · rintro ⟨c,hc,he⟩
    have hall (j : ℕ) (hj : j ≤ n+1) : vertex n j u = c * ∑ i ∈ range j, sign S i := by
      cases j with
      | zero => simp
      | succ j =>
        by_cases hjn : j<n
        · rw [vertex_inside u hjn]
          exact (congrFun hc ⟨j,hjn⟩).symm
        · have : j=n := by omega
          subst j
          rw [vertex_end,he]
    refine ⟨c,⟨hall,he⟩,?_⟩
    rintro d ⟨hd,_⟩
    have eq := (hd 1 (by omega)).symm.trans (hall 1 (by omega))
    simp only [sum_range_one] at eq
    exact mul_right_cancel₀ (by have := sign_sq S 0; intro e; rw [e] at this; norm_num at this) eq

theorem nullity_eq (n : ℕ) (hn : 0<n) (S : Finset ℕ) :
    nullity (pathMatrix n S) =
      if (∑ i ∈ range (n+1), sign S i)=0 then 1 else 0 := by
  rw [nullity,matrix_mulVecLin]
  split_ifs with hs
  · have K : LinearMap.ker (pathMap n S) = Submodule.span ℚ {partialSums n S} := by
      ext u
      simp [ker_mem_iff n hn,Submodule.mem_span_singleton,hs]
    rw [K]
    apply finrank_span_singleton
    intro h
    let i : Fin n := ⟨0,hn⟩
    have e : sign S 0=0 := by simpa [partialSums,i] using congrFun h i
    have hsq := sign_sq S 0
    rw [e] at hsq
    norm_num at hsq
  · have K : LinearMap.ker (pathMap n S) = ⊥ := by
      ext u
      simp [ker_mem_iff n hn,hs,eq_comm]
    rw [K]
    simp

theorem sign_sum {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range m) :
    ∑ i ∈ range m, sign S i = 2*(S.card:ℚ)-m := by
  have posCount : ∑ i ∈ range m, (if i∈S then (1:ℚ) else 0) = S.card := by
    rw [← Finset.sum_filter]
    have eq : (range m).filter (· ∈ S) = S := by
      ext i
      exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hS h,h⟩⟩
    simp [eq]
  have e (i : ℕ) : sign S i = 2*(if i∈S then (1:ℚ) else 0)-1 := by
    by_cases h : i∈S <;> norm_num [sign,h]
  simp_rw [e]
  rw [sum_sub_distrib,← mul_sum,posCount]
  simp

def total (n : ℕ) := ∑ S ∈ (range (n+1)).powerset, nullity (pathMatrix n S)

theorem total_eq (n : ℕ) (hn : 2 ≤ n) :
    total n = if Even (n+1) then (n+1).choose ((n+1)/2) else 0 := by
  classical
  unfold total
  by_cases he : Even (n+1)
  · rw [if_pos he]
    have hcard : ∀ S ∈ (range (n+1)).powerset, nullity (pathMatrix n S) =
        if S.card = (n+1)/2 then 1 else 0 := by
      intro S hS
      rw [nullity_eq n (by omega),sign_sum (mem_powerset.mp hS)]
      congr 1
      apply propext
      rw [sub_eq_zero]
      obtain ⟨k,hk⟩ := he
      constructor
      · intro h
        have : 2*S.card=n+1 := by exact_mod_cast h
        omega
      · intro h
        exact_mod_cast (show 2*S.card=n+1 by omega)
    rw [sum_congr rfl hcard,← sum_filter,← powersetCard_eq_filter]
    simp
  · rw [if_neg he]
    apply sum_eq_zero
    intro S hS
    rw [nullity_eq n (by omega),sign_sum (mem_powerset.mp hS),if_neg]
    intro h
    have eq : 2*S.card=n+1 := by exact_mod_cast (sub_eq_zero.mp h)
    exact he ⟨S.card,by omega⟩

theorem total_odd_dimension (j : ℕ) (hj : 2≤j) : total (2*j-1) = j.centralBinom := by
  rw [total_eq _ (by omega),show 2*j-1+1=2*j by omega,if_pos ⟨j,by omega⟩]
  simp [Nat.centralBinom]

theorem total_even_dimension (j : ℕ) (hj : 0<j) : total (2*j) = 0 := by
  rw [total_eq _ (by omega),if_neg]
  rintro ⟨k,hk⟩
  omega

private theorem vertex_basis (n : ℕ) (j : Fin n) (k : ℕ) :
    vertex n k (Pi.single j (1:ℚ)) = if j.val+1=k then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k<n
    · rw [vertex_inside _ hk]
      simp [Pi.single_apply,Fin.ext_iff,eq_comm]
    · have hne : j.val ≠ k := by omega
      simp [vertex,hk,hne]

theorem matrix_entry (n : ℕ) (S : Finset ℕ) (i j : Fin n) :
    pathMatrix n S i j =
    (sign S i + sign S (i.val+1))*(if j.val=i.val then 1 else 0) -
      sign S i * (if j.val+1=i.val then 1 else 0) -
      sign S (i.val+1) * (if j.val=i.val+1 then 1 else 0) := by
  rw [pathMatrix,LinearMap.toMatrix'_apply,path_map_row]
  simp [vertex_basis]

theorem off_band (n : ℕ) (S : Finset ℕ) (i j : Fin n)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : pathMatrix n S i j=0 := by
  rw [matrix_entry]
  have h₁ : j.val ≠ i.val := by omega
  have h₂ : j.val+1 ≠ i.val := by omega
  have h₃ : j.val ≠ i.val+1 := by omega
  simp [h₁,h₂,h₃]

theorem integral_entries (n : ℕ) (S : Finset ℕ) (i j : Fin n) :
    ∃ z : ℤ, |z|≤2 ∧ pathMatrix n S i j=z := by
  have sc (k : ℕ) : sign S k=1 ∨ sign S k= -1 := by by_cases h : k∈S <;> simp [sign,h]
  rw [matrix_entry]
  rcases sc i with h|h <;> rcases sc (i.val+1) with k|k <;> rw [h,k] <;>
    split_ifs <;> first | omega | (use 0; norm_num <;> done) |
      (use -1; norm_num <;> done) | (use 1; norm_num <;> done) |
      (use -2; norm_num <;> done) | (use 2; norm_num)

def windowAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) (hi : i+1<n) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  let f (k : Fin 2) : Fin n := ⟨i+k.val,by omega⟩
  A.submatrix f f

def signWindow (a b c : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![a+b, -b; -b, b+c]

theorem path_window (n : ℕ) (S : Finset ℕ) (i : ℕ) (hi : i+1<n) :
    windowAt (pathMatrix n S) i hi = signWindow (sign S i) (sign S (i+1)) (sign S (i+2)) := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [windowAt,matrix_entry,signWindow] <;> omega

theorem window_injective {a b c d e f : ℚ} (h : signWindow a b c = signWindow d e f) :
    a=d ∧ b=e ∧ c=f := by
  have diag := congrFun (congrFun h 0) 0
  have off := congrFun (congrFun h 0) 1
  have diag' := congrFun (congrFun h 1) 1
  change a+b = d+e at diag
  change -b = -e at off
  change b+c = e+f at diag'
  exact ⟨by linarith,by linarith,by linarith⟩

theorem matrix_injective (n : ℕ) (hn : 2≤n) :
    Set.InjOn (pathMatrix n) ((range (n+1)).powerset : Set (Finset ℕ)) := by
  intro S hS T hT eq
  have allSigns (j : ℕ) (hj : j<n+1) : sign S j = sign T j := by
    let i := min j (n-2)
    have hi : i+1<n := by dsimp [i]; omega
    have win := congrArg (fun A => windowAt A i hi) eq
    simp only [path_window] at win
    obtain ⟨ha,hb,hc⟩ := window_injective win
    have cases : j=i ∨ j=i+1 ∨ j=i+2 := by dsimp [i]; omega
    rcases cases with h | h | h <;> rw [h] <;> assumption
  ext j
  by_cases hj : j<n+1
  · have e := allSigns j hj
    by_cases hs : j∈S <;> by_cases ht : j∈T <;> simp [hs,ht] <;> norm_num [sign,hs,ht] at e
  · have hs : j∉S := fun h => hj (mem_range.mp (mem_powerset.mp hS h))
    have ht : j∉T := fun h => hj (mem_range.mp (mem_powerset.mp hT h))
    simp [hs,ht]

def acceptedMatrices (n : ℕ) : Finset (Matrix (Fin n) (Fin n) ℚ) :=
  if 2≤n then (range (n+1)).powerset.image (pathMatrix n) else ∅

theorem sum_distinct_matrices (n : ℕ) (hn : 2≤n) :
    (∑ A ∈ acceptedMatrices n, nullity A) = total n := by
  rw [acceptedMatrices,if_pos hn,total]
  exact sum_image (fun S hS T hT e => matrix_injective n hn hS hT e)

def banded {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :=
  ∀ i j : Fin n, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j=0

theorem ext_windows {n : ℕ} (hn : 2≤n) {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : banded A) (hB : banded B) (hw : ∀ i (hi : i+1<n), windowAt A i hi=windowAt B i hi) :
    A=B := by
  ext k l
  by_cases far : k.val + 1 < l.val ∨ l.val + 1 < k.val
  · rw [hA k l far,hB k l far]
  · let i := min (min k.val l.val) (n-2)
    have hi : i+1<n := by dsimp [i]; omega
    let u : Fin 2 := ⟨k.val-i,by dsimp [i]; omega⟩
    let v : Fin 2 := ⟨l.val-i,by dsimp [i]; omega⟩
    let idx (j : Fin 2) : Fin n := ⟨i+j.val,by omega⟩
    have ek : idx u = k := by apply Fin.ext; dsimp [idx,u,i]; omega
    have el : idx v = l := by apply Fin.ext; dsimp [idx,v,i]; omega
    have e := congrFun (congrFun (hw i hi) u) v
    change A (idx u) (idx v) = B (idx u) (idx v) at e
    simpa only [ek,el] using e

/-- Among tridiagonal matrices, the lists of physical windows with one
consistent sign sequence characterize precisely the counted matrices. -/
theorem mem_accepted_iff {n : ℕ} (hn : 2≤n) (A : Matrix (Fin n) (Fin n) ℚ) :
    A ∈ acceptedMatrices n ↔ banded A ∧
      ∃ S ∈ (range (n+1)).powerset, ∀ i (hi : i+1<n),
        windowAt A i hi = signWindow (sign S i) (sign S (i+1)) (sign S (i+2)) := by
  rw [acceptedMatrices,if_pos hn,mem_image]
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact ⟨off_band n S,S,hS,path_window n S⟩
  · rintro ⟨hband,S,hS,hw⟩
    exact ⟨S,hS,ext_windows hn (off_band n S) hband (fun i hi => (path_window n S i hi).trans (hw i hi).symm)⟩

end
end SignedPathCounts


/-! The accepted words of the six-state machine are exactly the physical
ordered windows of the tridiagonal matrices used in the nullity series. -/

namespace SignedPathCounts
open Finset SignedWindows
noncomputable section

def physicalWindows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : List Block :=
  List.ofFn fun k : Fin (n-1) => windowAt A k.val (by omega)

private theorem physical_get {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) (hi : i+1<n) :
    (physicalWindows A).getD i 0 = windowAt A i hi := by
  rw [List.getD_eq_getElem _ _ (by simp [physicalWindows]; omega)]
  simp [physicalWindows]

private theorem trail_len (a b : Bool) (l : List Bool) : (trail a b l).length = l.length := by
  induction l generalizing a b with
  | nil => rfl
  | cons c cs ih => simp [trail,ih]

private theorem trail_get (a b : Bool) (l : List Bool) (i : ℕ) (hi : i<l.length) :
    (trail a b l).getD i 0 = block ((a::b::l).getD i false)
        ((a::b::l).getD (i+1) false) ((a::b::l).getD (i+2) false) := by
  induction l generalizing a b i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih b c i (by simpa using hi)

private def blocks (k : ℕ) (b : ℕ → Bool) : List Block :=
  List.ofFn fun i : Fin k => block (b i.val) (b (i.val+1)) (b (i.val+2))

private theorem trail_blocks (k : ℕ) (b : ℕ → Bool) :
    trail (b 0) (b 1) (List.ofFn fun i : Fin k => b (i.val+2)) = blocks k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ,blocks,trail,Fin.val_zero,Fin.val_succ,Nat.zero_add]
    exact congrArg (fun l => block (b 0) (b 1) (b 2)::l) (ih (fun i => b (i+1)))

private theorem blocks_accepted (k : ℕ) (hk : 0<k) (b : ℕ → Bool) :
    blocks k b ∈ machine.accepts := by
  cases k with
  | zero => omega
  | succ k =>
    rw [← trail_blocks, List.ofFn_succ]
    exact (accepts_iff _).mpr ⟨b 0,b 1,b 2,_,rfl⟩

theorem physical_machine_iff {n : ℕ} (hn : 2≤n) (A : Matrix (Fin n) (Fin n) ℚ) :
    physicalWindows A ∈ machine.accepts ↔ ∃ b : ℕ → Bool, ∀ i (hi : i+1<n),
      windowAt A i hi = block (b i) (b (i+1)) (b (i+2)) := by
  constructor
  · intro h
    obtain ⟨a,b,c,rest,hw⟩ := (accepts_iff _).mp h
    change physicalWindows A = trail a b (c::rest) at hw
    refine ⟨fun i => (a::b::c::rest).getD i false,fun i hi => ?_⟩
    have len := congrArg List.length hw
    simp only [physicalWindows,List.length_ofFn,trail_len] at len
    have hget := congrArg (fun l : List Block => l.getD i 0) hw
    exact (physical_get A i hi).symm.trans (hget.trans (trail_get a b (c::rest) i (by omega)))
  · rintro ⟨b,h⟩
    have eq : physicalWindows A = blocks (n-1) b := by
      unfold physicalWindows blocks
      congr 1
      exact funext fun i => h i.val (by omega)
    rw [eq]
    exact blocks_accepted _ (by omega) b

theorem mem_accepted_iff_machine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A ∈ acceptedMatrices n ↔ banded A ∧ physicalWindows A ∈ machine.accepts := by
  by_cases hn : 2 ≤ n
  · rw [mem_accepted_iff hn,physical_machine_iff hn]
    apply and_congr_right'
    constructor
    · rintro ⟨S,_,h⟩
      let b (i : ℕ) := decide (i ∈ S)
      have sig (i : ℕ) : SignedPathCounts.sign S i=SignedWindows.sign (b i) := by
        by_cases h : i∈S <;> simp [SignedPathCounts.sign,SignedWindows.sign,b,h]
      refine ⟨b,fun i hi => (h i hi).trans ?_⟩
      simp only [signWindow,block,sig]
    · rintro ⟨b,h⟩
      let S := (range (n+1)).filter (fun i => b i)
      have sig (i : ℕ) (hi : i<n+1) : SignedPathCounts.sign S i=SignedWindows.sign (b i) := by
        cases e : b i <;> simp [S,SignedPathCounts.sign,SignedWindows.sign,e,hi]
      refine ⟨S,mem_powerset.mpr (filter_subset _ _),fun i hi => (h i hi).trans ?_⟩
      rw [sig i (by omega),sig (i+1) (by omega),sig (i+2) (by omega)]
      rfl
  · have empty : physicalWindows A = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp [physicalWindows]; omega
    simp [acceptedMatrices,hn,empty,accepts_iff]

end
end SignedPathCounts
open PowerSeries Finset
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_40465.main := by
  refine ⟨SignedWindows.State,inferInstance,SignedWindows.machine,SignedPathCounts.acceptedMatrices,
    SignedPath.nullitySeries,SignedWindows.sizes.1,?_,?_,?_,SignedPath.series_certificate,
    SignedPath.series_irrational,?_⟩
  · intro n A
    exact SignedPathCounts.mem_accepted_iff_machine A
  · intro n A hA i j
    by_cases hn : 2≤n
    · rw [SignedPathCounts.acceptedMatrices,if_pos hn,mem_image] at hA
      obtain ⟨S,_,rfl⟩ := hA
      exact SignedPathCounts.integral_entries n S i j
    · simp [SignedPathCounts.acceptedMatrices,hn] at hA
  · intro n
    by_cases hn : 2≤n
    · change _ = ((∑ A ∈ SignedPathCounts.acceptedMatrices n,SignedPathCounts.nullity A : ℕ) : ℚ)
      rw [SignedPathCounts.sum_distinct_matrices n hn,SignedPathCounts.total_eq n hn,
        SignedPath.coeff_nullity n hn]
    · interval_cases n <;> simp [SignedPathCounts.acceptedMatrices,SignedPath.nullitySeries,
        coeff_X_pow_mul']
  · intro x hx hsmall
    rw [← SignedPath.real_formula hx hsmall]
    unfold SignedPath.realValue
    congr 1
    apply tsum_congr
    intro j
    unfold SignedPath.nullitySeries SignedPath.term
    rw [coeff_X_pow_mul, coeff_expand_mul]
    simp [SignedPath.tailSeries,PowerSeries.coeff_mk]


