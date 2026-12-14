import OMAReductions.R_oeis_a066023_R1_H1_R1_H1_R1
import Mathlib

/-!
# No dominant fifth block in the integral three-residue case

For n >= 110, write F = P Q T where P is block 5 and Q,T are the
other two occupied blocks. Each chart supplies an integer polynomial
H(n,t) of weight at most 53 (weights 1,2) with contacts of orders
12,6,6 at the three shifted roots. Thus P^6 F^6 divides H(n,t).
The two signs after t = n^2 z / (1+z) give |H(n,t)| < n^18 F^6.
If P >= n^3 every such polynomial vanishes, contradicting a small
finite-field check. All identities and inequalities are checked here.
Below 110 we test the divisibility (n^2 A + L) | F directly.
-/

namespace A066023.Branches

def phi (x : ℤ) := x^6-x^5+x^4-x^3+x^2-x+1

/-- The seven residues s_j = ∑_{k<j} (−x)^k. -/
def root (x : ℤ) : Fin 7 → ℤ :=
  ![0, 1, 1-x, x^2-x+1, -x^3+x^2-x+1,
    x^4-x^3+x^2-x+1, -x^5+x^4-x^3+x^2-x+1]

end A066023.Branches

/-! # Exact identities from evaluations in a large integer base

A signed list with total coefficient mass below the base has zero encoding
only if every coefficient sum is zero. Exponents encode the two variables
by Kronecker substitution. Expansion is used in the soundness proof only.
-/

namespace A066023.Kronecker

abbrev Digits := List (ℕ × ℤ)

private def linear {R : Type*} [CommRing R] (d : Digits) (f : ℕ → R) : R :=
  (d.map (fun p => (p.2:R)*f p.1)).sum

private def mass (d : Digits) : ℤ := (d.map (fun p => |p.2|)).sum

private def zeroCoeff : Digits → ℤ
  | [] => 0
  | (0,c)::l => c+zeroCoeff l
  | (_+1,_)::l => zeroCoeff l

private def tail : Digits → Digits
  | [] => []
  | (0,_)::l => tail l
  | (i+1,c)::l => (i,c)::tail l

private lemma split {R : Type*} [CommRing R] (d : Digits) (f : ℕ → R) :
    linear d f=(zeroCoeff d:R)*f 0+linear (tail d) (fun k => f (k+1)) := by
  induction d with
  | nil => simp [linear,zeroCoeff,tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    cases i <;> simp [linear,zeroCoeff,tail,add_mul] at ih ⊢ <;> linear_combination ih

private lemma code_split (d : Digits) (B : ℤ) :
    linear d (B^·)=zeroCoeff d+B*linear (tail d) (B^·) := by
  rw [split]
  simp only [Int.cast_id, pow_zero, mul_one]
  congr 1
  unfold linear
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [pow_succ]
  ring

private lemma finite_mass (d : Digits) : |zeroCoeff d| ≤ mass d ∧ mass (tail d) ≤ mass d := by
  induction d with
  | nil => simp [zeroCoeff,mass,tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    cases i <;> simp [zeroCoeff,mass,tail] at ih ⊢
    · constructor
      · exact (abs_add_le _ _).trans (by linarith only [ih.1])
      · linarith only [ih.2,abs_nonneg c]
    · constructor <;> linarith only [ih.1,ih.2,abs_nonneg c]

private lemma tail_degree {h : ℕ} (d : Digits) (hd : ∀ p∈d, p.1<h+1) :
    ∀ p∈tail d, p.1<h := by
  induction d with
  | nil => simp [tail]
  | cons p l ih =>
    obtain ⟨i,c⟩ := p
    have hl := ih (fun z hz => hd z (List.mem_cons_of_mem _ hz))
    cases i with
    | zero => exact hl
    | succ i =>
      intro z hz
      rcases List.mem_cons.mp hz with he|hh
      · subst z;exact Nat.lt_of_succ_lt_succ (hd _ (List.mem_cons_self ..))
      · exact hl z hh

private theorem code_zero {R : Type*} [CommRing R] (h : ℕ) (d : Digits) (B : ℤ)
    (hdeg : ∀ p∈d, p.1<h) (hb : 0<B) (hm : mass d<B) (hz : linear d (B^·)=0) :
    ∀ f : ℕ → R, linear d f=0 := by
  induction h generalizing d with
  | zero =>
    cases d with
    | nil => simp [linear]
    | cons p l => exact False.elim (Nat.not_lt_zero _ (hdeg p (by simp)))
  | succ h ih =>
    rw [code_split] at hz
    have hc : zeroCoeff d=0 := by
      apply @Int.eq_zero_of_abs_lt_dvd B (zeroCoeff d)
      · exact ⟨-linear (tail d) (B^·),by linear_combination hz⟩
      · exact (finite_mass d).1.trans_lt hm
    rw [hc,zero_add] at hz
    have ht := (mul_eq_zero.mp hz).resolve_left hb.ne'
    intro f
    rw [split,hc,Int.cast_zero,zero_mul,zero_add]
    exact ih (tail d) (tail_degree d hdeg) ((finite_mass d).2.trans_lt hm) ht _

abbrev Terms := List (ℕ × ℕ × ℤ)

private def evalTerms {R : Type*} [CommRing R] (t : Terms) (x y : R) : R :=
  (t.map (fun z => (z.2.2:R)*x^z.1*y^z.2.1)).sum

private def termMass (t : Terms) : ℤ := (t.map (fun z => |z.2.2|)).sum

private def times (t s : Terms) : Terms :=
  t.flatMap fun a => s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2)

private lemma eval_append {R : Type*} [CommRing R] (t s : Terms) (x y : R) :
    evalTerms (t++s) x y=evalTerms t x y+evalTerms s x y := by simp [evalTerms]

private lemma mass_append (t s : Terms) : termMass (t++s)=termMass t+termMass s := by simp [termMass]

private lemma single_times {R : Type*} [CommRing R] (a : ℕ × ℕ × ℤ) (s : Terms) (x y : R) :
    evalTerms (s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2)) x y =
      ((a.2.2:R)*x^a.1*y^a.2.1)*evalTerms s x y := by
  induction s with
  | nil => simp [evalTerms]
  | cons b l ih => simp [evalTerms,pow_add] at ih ⊢; rw [ih];ring

private lemma single_mass (a : ℕ × ℕ × ℤ) (s : Terms) :
    termMass (s.map fun b => (a.1+b.1,a.2.1+b.2.1,a.2.2*b.2.2))=|a.2.2| * termMass s := by
  induction s with
  | nil => simp [termMass]
  | cons b l ih => simp [termMass,abs_mul] at ih ⊢; rw [ih];ring

private lemma eval_times {R : Type*} [CommRing R] (t s : Terms) (x y : R) :
    evalTerms (times t s) x y=evalTerms t x y*evalTerms s x y := by
  induction t with
  | nil => simp [times,evalTerms]
  | cons a l ih =>
    change evalTerms (_ ++ times l s) x y=_
    rw [eval_append,single_times,ih]
    simp [evalTerms]; ring

private lemma mass_times (t s : Terms) : termMass (times t s)=termMass t*termMass s := by
  induction t with
  | nil => simp [times,termMass]
  | cons a l ih =>
    change termMass (_ ++ times l s)=_
    rw [mass_append,single_mass,ih]
    simp [termMass]; ring

private def termPow (t : Terms) : ℕ → Terms
  | 0 => [(0,0,1)]
  | h+1 => times (termPow t h) t

private lemma eval_pow {R : Type*} [CommRing R] (t : Terms) (x y : R) (h : ℕ) :
    evalTerms (termPow t h) x y=(evalTerms t x y)^h := by
  induction h with
  | zero => simp [termPow,evalTerms]
  | succ h ih => rw [termPow,eval_times,ih,pow_succ]

private lemma mass_pow (t : Terms) (h : ℕ) : termMass (termPow t h)=(termMass t)^h := by
  induction h with
  | zero => simp [termPow,termMass]
  | succ h ih => rw [termPow,mass_times,ih,pow_succ]

inductive Expr where
  | c (a : ℤ) | x | y
  | add (a b : Expr) | mul (a b : Expr) | pow (a : Expr) (k : ℕ)
  deriving Inhabited

namespace Expr

def ev {R : Type*} [CommRing R] (x y : R) : Expr → R
  | .c a => a
  | .x => x
  | .y => y
  | .add a b => ev x y a+ev x y b
  | .mul a b => ev x y a*ev x y b
  | .pow a k => (ev x y a)^k

def bound : Expr → ℤ
  | .c a => |a|
  | .x | .y => 1
  | .add a b => bound a+bound b
  | .mul a b => bound a*bound b
  | .pow a k => (bound a)^k

def degreeX : Expr → ℕ
  | .c _ | .y => 0
  | .x => 1
  | .add a b => max a.degreeX b.degreeX
  | .mul a b => a.degreeX+b.degreeX
  | .pow a k => a.degreeX*k

private def expanded : Expr → Terms
  | .c a => [(0,0,a)]
  | .x => [(1,0,1)]
  | .y => [(0,1,1)]
  | .add a b => a.expanded++b.expanded
  | .mul a b => times a.expanded b.expanded
  | .pow a k => termPow a.expanded k

private lemma expand_ev {R : Type*} [CommRing R] (e : Expr) (x y : R) :
    evalTerms e.expanded x y=e.ev x y := by
  induction e <;> simp [expanded,ev,eval_append,eval_times,eval_pow, *]
  all_goals simp [evalTerms]

private lemma expand_mass (e : Expr) : termMass e.expanded=e.bound := by
  induction e <;> simp [expanded,bound,mass_append,mass_times,mass_pow, *]
  all_goals simp [termMass]
private def Fits (t : Terms) (n : ℕ) := ∀ z∈t, z.1≤n

private lemma fits_times {t s : Terms} {a b : ℕ} (ht : Fits t a) (hs : Fits s b) :
    Fits (times t s) (a+b) := by
  intro z hz
  obtain ⟨u,hu,hz'⟩ := List.mem_flatMap.mp hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz'
  exact Nat.add_le_add (ht u hu) (hs v hv)

private lemma fits_pow {t : Terms} {a : ℕ} (h : Fits t a) (k : ℕ) :
    Fits (termPow t k) (a*k) := by
  induction k with
  | zero => simp [termPow,Fits]
  | succ k ih => simpa [termPow,Nat.mul_succ] using fits_times ih h

private lemma fits (e : Expr) : Fits e.expanded e.degreeX := by
  induction e with
  | c a => simp [expanded,degreeX,Fits]
  | x => simp [expanded,degreeX,Fits]
  | y => simp [expanded,degreeX,Fits]
  | add a b ha hb =>
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact (ha p h).trans (Nat.le_max_left _ _)
    · exact (hb p h).trans (Nat.le_max_right _ _)
  | mul _ _ ha hb => exact fits_times ha hb
  | pow _ k h => exact fits_pow h k

private def pack (s : ℕ) (t : Terms) : Digits := t.map fun z => (z.1+s*z.2.1,z.2.2)

private lemma pack_mass (s : ℕ) (t : Terms) : mass (pack s t)=termMass t := by
  simp [mass,pack,termMass,List.map_map,Function.comp_def]

private lemma pack_at (s : ℕ) (t : Terms) (b : ℤ) :
    linear (pack s t) (b^·)=evalTerms t b (b^s) := by
  induction t with
  | nil => simp [linear,pack,evalTerms]
  | cons p t ih =>
    change _ +linear (pack s t) (b^·)=_+evalTerms t b (b^s)
    rw [ih]
    simp only [Int.cast_id,pow_add,pow_mul]
    ring

private lemma unpack_at {R : Type*} [CommRing R] {s : ℕ} (t : Terms)
    (h : ∀ p∈t, p.1<s) (x y : R) :
    linear (pack s t) (fun k => x^(k%s)*y^(k/s))=evalTerms t x y := by
  induction t with
  | nil => simp [linear,pack,evalTerms]
  | cons p t ih =>
    have hp := h p (List.mem_cons_self ..)
    have hs : 0<s := Nat.zero_lt_of_lt hp
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (p.2.2:R)*(x^((p.1+s*p.2.1)%s)*y^((p.1+s*p.2.1)/s)) + linear (pack s t) (fun k => x^(k%s)*y^(k/s)) = (p.2.2:R)*x^p.1*y^p.2.1+evalTerms t x y
    rw [ht]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hp,Nat.add_mul_div_left _ _ hs,Nat.div_eq_of_lt hp,zero_add]
    ring

private lemma forall_zero {R : Type*} [CommRing R] (d : Digits) (B : ℤ) (hb : 0<B)
    (hm : mass d<B) (hz : linear d (B^·)=0) : ∀ f : ℕ→R, linear d f=0 := by
  apply code_zero ((d.map Prod.fst).sum+1) d B _ hb hm hz
  intro z hz
  have hm : z.1∈d.map Prod.fst := List.mem_map_of_mem hz
  exact Nat.lt_succ_of_le (List.le_sum_of_mem hm)

/-- One evaluation verifies any bivariate integer-polynomial identity with the stated bounds. -/
theorem zero_of_encoding {R : Type*} [CommRing R] (e : Expr) (B : ℤ) (s : ℕ) (hs : e.degreeX<s)
    (hb : 0<B) (hm : e.bound<B) (hz : e.ev B (B^s)=0) (x y : R) : e.ev x y=0 := by
  let t := e.expanded
  have hbound : mass (pack s t)<B := by rw [pack_mass,expand_mass];exact hm
  have hcode : linear (pack s t) (B^·)=0 := by rw [pack_at,expand_ev];exact hz
  have hall := forall_zero (R:=R) _ _ hb hbound hcode (fun k => x^(k%s)*y^(k/s))
  rw [unpack_at t (fun p hp => (fits e p hp).trans_lt hs),expand_ev] at hall
  exact hall

end Expr
end A066023.Kronecker

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr

abbrev Rows := List (List ℤ)
def horner (a : Expr) : List Expr → Expr
  | [] => .c 0
  | [v] => v
  | v :: l => .add v (.mul a (horner a l))

def univ (arg : Expr) (l : List ℤ) : Expr := horner arg (l.map .c)
def polynomial (v : Rows) (arg param : Expr) : Expr := horner param (v.map (univ arg))

def negE (a : Expr) := Expr.mul (.c (-1)) a
def subE (a b : Expr) := Expr.add a (negE b)
def phi (arg : Expr) : Expr := univ arg [1,-1,1,-1,1,-1,1]
def homog (x a d : Expr) : ℕ → Rows → Expr
  | _, [] => .c 0
  | j, [row] => .mul (univ x row) (.pow d j)
  | j, row::tail => .add (.mul (univ x row) (.pow d j)) (.mul a (homog x a d (j-1) tail))

end A066023.Kronecker

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr

def checkZero (e : Expr) (bits : ℕ := 512) (s : ℕ := 83) : Bool :=
  let B : ℤ := 2^bits
  decide (e.degreeX<s ∧ 0 < B ∧ e.bound < B ∧ e.ev B (B^s)=0)

theorem checkZero_sound {R : Type*} [CommRing R] {e : Expr} {bits s : ℕ} (h : checkZero e bits s=true) (x y : R) :
    e.ev x y=0 := by
  unfold checkZero at h
  rw [decide_eq_true_eq] at h
  exact zero_of_encoding _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 _ _

theorem equal_of_check {R : Type*} [CommRing R] {f g : Expr} {bits s : ℕ} (h : checkZero (subE f g) bits s=true) (x y : R) :
    f.ev x y=g.ev x y := by
  simpa [subE,negE,ev,←sub_eq_add_neg,sub_eq_zero] using checkZero_sound h x y

theorem horner_ev {R : Type*} [CommRing R] (f : Expr) (v : List Expr) (a b : R) :
    (horner f v).ev a b=v.foldr (fun c s => c.ev a b+ f.ev a b*s) 0 := by
  induction v with
  | nil => simp [horner,ev]
  | cons q v ih => cases v <;> simp_all [horner,ev]

theorem polynomial_comp {R : Type*} [CommRing R] (v : Rows) (f g : Expr) (a b : R) :
    (polynomial v f g).ev a b=(polynomial v .x .y).ev (f.ev a b) (g.ev a b) := by
  have un (q : List ℤ) : (univ f q).ev a b = (univ .x q).ev (f.ev a b) (g.ev a b) := by
    simp [univ,horner_ev,List.foldr_map,ev]
  induction v with
  | nil => simp [polynomial,horner,ev]
  | cons q v ih =>
    simp only [polynomial,horner_ev,List.foldr_map] at ih ⊢
    simp only [List.foldr_cons, un, ev]

def localRhs (F : Expr) : ℕ → Rows → Expr
  | _, [] => .c 0
  | k, a::v => .add (.mul (univ .x a) (.pow F k)) (.mul .y (localRhs F (k-1) v))

theorem localRhs_dvd (F : Expr) (a z q : ℤ) (hf : q∣F.ev a z) (hz : q∣z) (n : ℕ) (v : Rows) :
    q^n ∣ (localRhs F n v).ev a z := by
  induction v generalizing n with
  | nil => simp [localRhs,ev]
  | cons c v ih =>
    simp only [localRhs,ev]
    apply dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hf n) _)
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ']
      exact mul_dvd_mul hz (ih k)

def rootE (j : ℕ) := negE (.pow (negE .x) j)
theorem phi_ev {R : Type*} [CommRing R] (a b : R) : (phi .x).ev a b=a^6-a^5+a^4-a^3+a^2-a+1 := by
  simp [phi,univ,horner,ev];ring

end A066023.Kronecker

namespace A066023.Kronecker
open _root_.A066023.Kronecker.Expr

def univNatEval (x : ℤ) (q : List ℤ) : ℤ := q.foldr (fun c s => c+x*s) 0
def positiveSuffix (q : List ℤ) : Bool × ℤ :=
  q.foldr (fun c ⟨ok,s⟩ => let v := c+110*s; (ok && decide (0 ≤ v),v)) (true,0)

private theorem univ_eq {R : Type*} [CommRing R] (q : List ℤ) (f : Expr) (a b : R) :
    (univ f q).ev a b=q.foldr (fun (c : ℤ) v => (c:R)+f.ev a b*v) 0 := by
  simp [univ,horner_ev,List.foldr_map,ev]

private theorem suffix_bound (q : List ℤ) (h : (positiveSuffix q).1=true) (x y : ℚ) (hx : 110≤x) :
    0≤(positiveSuffix q).2 ∧ ((positiveSuffix q).2:ℚ) ≤ (univ .x q).ev x y := by
  induction q with
  | nil => simp [positiveSuffix,univ,horner,ev]
  | cons c q ih =>
    simp only [positiveSuffix,List.foldr_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hn,he⟩ := ih h.1
    refine ⟨h.2,?_⟩
    rw [univ_eq] at he ⊢
    change ((c+110*(positiveSuffix q).2:ℤ):ℚ) ≤ c+x*_
    push_cast
    apply add_le_add_right
    exact mul_le_mul hx he (by exact_mod_cast hn) (by linarith)

def positiveRows (q : Rows) : Bool :=
  q.all (fun r => (positiveSuffix r).1) && decide (0<(positiveSuffix (q.headD [])).2)

theorem positiveRows_sound {q : Rows} (hq : positiveRows q=true) {x y : ℚ}
    (hx : 110 ≤ x) (hy : 0≤y) : 0 < (polynomial q .x .y).ev x y := by
  simp only [positiveRows,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hq
  have bound (v : Rows) (hv : ∀ r∈v, (positiveSuffix r).1=true) : 0 ≤ (polynomial v .x .y).ev x y := by
    induction v with
    | nil => simp [polynomial,horner,ev]
    | cons r v ih =>
      have h := suffix_bound r (hv r (List.mem_cons_self ..)) x y hx
      have hh : 0 ≤ (univ .x r).ev x y := le_trans (by exact_mod_cast h.1) h.2
      have htail := ih (fun r' hr => hv r' (List.mem_cons_of_mem _ hr))
      simp only [polynomial,horner_ev,List.foldr_map,ev] at htail ⊢
      exact add_nonneg hh (mul_nonneg hy htail)
  cases q with
  | nil => simp [positiveSuffix] at hq
  | cons c q =>
    have h := suffix_bound c (hq.1 c (List.mem_cons_self ..)) x y hx
    have h' : (0:ℚ) < (positiveSuffix c).2 := by exact_mod_cast hq.2
    have ht := bound q (fun r hr => hq.1 r (List.mem_cons_of_mem _ hr))
    simp only [polynomial,horner_ev,List.foldr_map,List.foldr_cons,ev] at ht ⊢
    exact add_pos_of_pos_of_nonneg (h'.trans_le h.2) (mul_nonneg hy ht)

theorem homog_value {R : Type*} [Field R] (v : Rows) (n : ℕ) (hv : v.length ≤ n+1)
    (X A D : Expr) (a b : R) (hd : D.ev a b≠0) :
    (homog X A D n v).ev a b = (D.ev a b)^n *
      (polynomial v .x .y).ev (X.ev a b) (A.ev a b / D.ev a b) := by
  have hu (row : List ℤ) : (univ X row).ev a b =
      (univ .x row).ev (X.ev a b) (A.ev a b / D.ev a b) := by simp [univ_eq,ev]
  induction v generalizing n with
  | nil => simp [homog,polynomial,horner,ev]
  | cons r v ih =>
    cases v with
    | nil => simp [homog,polynomial,horner,ev,hu,mul_comm]
    | cons s v =>
      cases n with
      | zero => simp at hv
      | succ n =>
        have hlen : (s::v).length ≤ n+1 := by simpa using hv
        have hrec := ih n hlen
        change (univ X r).ev a b*D.ev a b^(n+1)+A.ev a b*(homog X A D n (s::v)).ev a b=_
        rw [hrec,hu]
        simp only [polynomial,horner_ev,List.foldr_map,List.foldr_cons,ev]
        field_simp
        ring

end A066023.Kronecker

namespace A066023.Kronecker
def unpackRow (bits : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, v =>
    let r := v % (2^bits)
    (if r%2=0 then (r/2:ℕ) else -((r+1)/2:ℕ) : ℤ) :: unpackRow bits k (v/(2^bits))

def unpackRows (v : List (ℕ×ℕ×ℕ)) : Rows := v.map (fun t => unpackRow t.1 t.2.1 t.2.2)
end A066023.Kronecker


namespace A066023.Kronecker.Weighted
open _root_.A066023.Kronecker.Expr

def root (j : Fin 7) : Expr :=
  univ .x (([[],[1],[1,-1],[1,-1,1],[1,-1,1,-1],[1,-1,1,-1,1],
    [1,-1,1,-1,1,-1]] : List (List ℤ))[j.val]?.getD [])

theorem root_ev (j : Fin 7) (n t : ℤ) : (root j).ev n t = Branches.root n j := by
  fin_cases j <;> simp [root,univ,horner,ev,Branches.root] <;> ring

end A066023.Kronecker.Weighted

/-! A bound for a large component among three cyclotomic residue classes.
The independent variable is n, and t is the integral ratio (m+1)/(n+1).
No primality assumption is made on any component. -/

namespace A066023.TripleCap
open _root_.A066023.Kronecker _root_.A066023.Kronecker.Expr

/-- Clear the denominator in t = n² z/(1+z), and test both signs of the
difference from the required lower bound for a nonzero multiple. -/
def envelope (v : Rows) (sign : ℤ) : Expr :=
  let d := Expr.add (.c 1) .y
  let bound := Expr.mul (.pow .x 18) (.pow (phi .x) 6)
  .add (.mul bound (.pow d 26))
    (.mul (.c sign) (homog .x (.mul (.pow .x 2) .y) d 26 v))

def positive (v c : Rows) (s : ℤ) : Bool :=
  positiveRows c && checkZero (subE (envelope v s) (polynomial c .x .y)) 144 55

theorem size {v plus minus : Rows} (len : v.length ≤ 27)
    (hp : positive v plus 1 = true) (hm : positive v minus (-1) = true)
    {n t : ℤ} (hn : 110 ≤ n) (ht : 0 ≤ t) (hi : t < n^2) :
    |(polynomial v .x .y).ev n t| < n^18 * (Branches.phi n)^6 := by
  let a : ℚ := n
  let b : ℚ := t
  let z := b / (a^2-b)
  have ha : 110 ≤ a := by dsimp [a]; exact_mod_cast hn
  have hb : 0 ≤ b := by dsimp [b]; exact_mod_cast ht
  have hd : 0 < a^2-b := sub_pos.mpr (by dsimp [a,b]; exact_mod_cast hi)
  have hz : 0 ≤ z := div_nonneg hb hd.le
  have h1 : 0 < 1+z := by linarith
  have he : a^2*z/(1+z) = b := by
    rw [div_eq_iff h1.ne']
    dsimp only [z]
    field_simp
    ring
  have side (s : ℤ) {c : Rows} (h : positive v c s = true) :
      0 < a^18*(a^6-a^5+a^4-a^3+a^2-a+1)^6 + s*(polynomial v .x .y).ev a b := by
    simp only [positive,Bool.and_eq_true] at h
    have pos := positiveRows_sound h.1 ha hz
    rw [← equal_of_check h.2] at pos
    have heq : (envelope v s).ev a z = (1+z)^26 *
        (a^18*(a^6-a^5+a^4-a^3+a^2-a+1)^6 + s*(polynomial v .x .y).ev a b) := by
      simp only [envelope, ev, phi_ev]
      rw [homog_value v 26 len _ _ _ a z (by simpa [ev] using h1.ne')]
      simp only [ev, Int.cast_one, he]
      ring
    rw [heq] at pos
    exact pos_of_mul_pos_right pos (pow_nonneg h1.le _)
  have hq : |(polynomial v .x .y).ev a b| <
      a^18*(a^6-a^5+a^4-a^3+a^2-a+1)^6 := by
    have l := side 1 hp
    have r := side (-1) hm
    norm_num at l r
    exact abs_lt.mpr ⟨by linarith only [l], by linarith only [r]⟩
  have castpoly (e : Expr) : ((e.ev n t:ℤ):ℚ)=e.ev a b := by
    induction e <;> simp [ev,a,b, *]
  rw [← castpoly] at hq
  dsimp [a] at hq
  unfold Branches.phi
  exact_mod_cast hq

def contact (v : Rows) (i : Fin 7) (order : ℕ) (q : Rows) : Bool :=
  checkZero (subE (polynomial v .x (.add .y (Weighted.root i)))
    (localRhs (phi .x) order q)) 160 136

theorem transfer {v q : Rows} {i : Fin 7} {order : ℕ} (h : contact v i order q = true)
    {n t P : ℤ} (hf : P ∣ Branches.phi n) (ht : P ∣ t - Branches.root n i) :
    P^order ∣ (polynomial v .x .y).ev n t := by
  let z := t - Branches.root n i
  have eq := equal_of_check h n z
  rw [polynomial_comp] at eq
  simp only [ev, Weighted.root_ev, z, sub_add_cancel] at eq
  rw [eq]
  exact localRhs_dvd (phi .x) n z P (by simpa [phi_ev, Branches.phi] using hf) ht order q

def separated (p : ℕ) (vs : List Rows) : Bool :=
  (List.range p).all fun a => (List.range p).all fun b =>
    vs.any fun v => decide ((polynomial v .x .y).ev (a:ℤ) (b:ℤ) % (p:ℤ) ≠ 0)

theorem nonzero {p : ℕ} {vs : List Rows} (hp : 0 < p) (sep : separated p vs = true)
    (n t : ℕ) : ∃ v ∈ vs, (polynomial v .x .y).ev (n:ℤ) (t:ℤ) ≠ 0 := by
  simp only [separated,List.all_eq_true,List.mem_range,List.any_eq_true,decide_eq_true_eq] at sep
  obtain ⟨v,hv,ne⟩ := sep (n%p) (Nat.mod_lt _ hp) (t%p) (Nat.mod_lt _ hp)
  refine ⟨v,hv,fun he => ne ?_⟩
  have hc (e : Expr) : e.ev ((n%p:ℕ):ℤ) ((t%p:ℕ):ℤ) ≡ e.ev (n:ℤ) (t:ℤ) [ZMOD (p:ℤ)] := by
    induction e with
    | c z => rfl
    | x => simp only [ev];exact_mod_cast Nat.mod_modEq n p
    | y => simp only [ev];exact_mod_cast Nat.mod_modEq t p
    | add _ _ ha hb => exact ha.add hb
    | mul _ _ ha hb => exact ha.mul hb
    | pow _ k he => exact he.pow k
  have h := hc (polynomial v .x .y)
  rwa [he,Int.ModEq,Int.zero_emod] at h

def Valid (i j k : Fin 7) (v : Rows) : Prop :=
  v.length ≤ 27 ∧ (∃ a, positive v a 1 = true) ∧ (∃ b, positive v b (-1) = true) ∧
    (∃ d, contact v i 12 d = true) ∧ (∃ d, contact v j 6 d = true) ∧
    (∃ d, contact v k 6 d = true)

def Cover (i j k : Fin 7) : Prop :=
  ∃ (p : ℕ) (vs : List Rows), 0 < p ∧ separated p vs = true ∧ ∀ v ∈ vs, Valid i j k v

/-- The cap uses only the indicated three congruences. -/
theorem bound {i j k : Fin 7} (h : Cover i j k)
    {n t P Q T : ℤ} (hn : 110 ≤ n) (ht : 0 ≤ t) (hi : t < n^2)
    (fac : Branches.phi n = P*Q*T) (pq : IsCoprime P Q) (pt : IsCoprime P T)
    (qt : IsCoprime Q T) (hp : P ∣ t-Branches.root n i)
    (hq : Q ∣ t-Branches.root n j) (hr : T ∣ t-Branches.root n k) :
    P^6 < n^18 := by
  obtain ⟨p,vs,pp,sep,ok⟩ := h
  obtain ⟨v,hv,ne⟩ := nonzero pp sep n.toNat t.toNat
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ n),Int.toNat_of_nonneg ht] at ne
  obtain ⟨len,⟨_,plus⟩,⟨_,minus⟩,⟨_,d⟩,⟨_,e⟩,⟨_,f⟩⟩ := ok v hv
  have dp := transfer d (by rw [fac]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) hp
  have dq := transfer e (by rw [fac]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _) hq
  have dr := transfer f (by rw [fac]; exact dvd_mul_left ..) hr
  have all : P^6 * (Branches.phi n)^6 ∣ (polynomial v .x .y).ev n t := by
    rw [fac, show P^6*(P*Q*T)^6=P^12*(Q^6*T^6) by ring]
    exact (pq.pow.mul_right pt.pow).mul_dvd dp (qt.pow.mul_dvd dq dr)
  have cap := size len plus minus hn ht hi
  by_contra! bad
  exact ne (Int.eq_zero_of_abs_lt_dvd all
    (cap.trans_le (mul_le_mul_of_nonneg_right bad (by positivity))))

end A066023.TripleCap


namespace A066023.TripleCap
open _root_.A066023.Kronecker _root_.A066023.Kronecker.Expr

/- The quotient tables are reconstructed, not trusted. Recover signed
base-B digits from a large integer, then check the polynomial identity
with degree and coefficient bounds via zero_of_encoding. -/
def digits (b : ℕ) : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k+1, z =>
    let a := z.bmod b
    a :: digits b k ((z-a)/b)

def reconstruct (b width f : ℕ) : ℕ → ℕ → ℤ → Rows
  | 0, _, _ => []
  | k+1, d, z =>
    let W := b^width
    let a := z.bmod W
    digits b (width-6*d) (a/((f:ℤ)^d)) :: reconstruct b width f k (d-1) ((z-a)/W)

def recover (bits width d : ℕ) (e : Expr) : Rows :=
  let b : ℕ := 2^bits
  reconstruct b width ((b^7+1)/(b+1)) 27 d (e.ev (b:ℤ) ((b:ℤ)^width))

def sideTable (p : Rows) (s : ℤ) := recover 144 55 0 (envelope p s)
def localTable (p : Rows) (i : Fin 7) (d : ℕ) :=
  recover 160 136 d (polynomial p .x (.add .y (Weighted.root i)))

def witness (n u v : ℤ) : Fin 7 → ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u]

theorem witness_root {n u v q : ℤ} {i : Fin 7} (fac : q ∣ Branches.phi n)
    (hit : q ∣ witness n u v i) : q ∣ v-u*Branches.root n i := by
  have co : IsCoprime q n := by
    apply IsCoprime.mono fac (dvd_refl _)
    refine ⟨1,-n^5+n^4-n^3+n^2-n+1,?_⟩
    unfold Branches.phi
    ring
  fin_cases i <;> simp [witness, Branches.root, Matrix.cons_val] at hit ⊢
  · exact hit
  · exact hit
  · convert hit using 1
    ring
  · obtain ⟨w,hw⟩ := hit
    exact ⟨-w, by linear_combination -hw⟩
  · convert hit using 1
    ring
  · apply (co.pow_right (n:=2)).dvd_of_dvd_mul_left
    convert dvd_sub hit (dvd_mul_of_dvd_right fac u) using 1
    unfold Branches.phi
    ring
  · apply co.dvd_of_dvd_mul_left
    convert dvd_add hit (dvd_mul_of_dvd_right fac u) using 1
    unfold Branches.phi
    ring

/-- With the fifth class distinguished, the fifteen checks suffice for
arbitrary composite factors. -/
def FifthCovers : Prop :=
  ∀ j k : Fin 7, j ≠ 5 → k ≠ 5 → j < k → Cover 5 j k

/-- The integral witness convention in open-math-agents PR 225444. -/
def integralWitness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

theorem integral_witness_eq (n t : ℤ) (i : Fin 7) :
    integralWitness n t i = witness n 1 t i := by
  fin_cases i <;> simp [integralWitness, witness, Matrix.cons_val] <;> ring

theorem fifth_bound_of_covers (covers : FifthCovers) {n t : ℤ} (q : Fin 7 → ℤ)
    (hn : 110 ≤ n) (lo : 1 < t) (hi : t ≤ n^2-n)
    (hits : ∀ i, q i ∣ witness n 1 t i)
    (fac : (∏ i, q i) = Branches.phi n)
    (cop : ∀ i j, i ≠ j → IsCoprime (q i) (q j))
    (card : (Finset.univ.filter fun i => q i ≠ 1).card = 3) :
    q 5 ^ 6 < n^18 := by
  let S := Finset.univ.filter fun i => q i ≠ 1
  by_cases h5 : q 5 = 1
  · rw [h5,one_pow]
    have h : (2:ℤ)^18 ≤ n^18 := pow_le_pow_left₀ (by decide) (by omega) _
    exact lt_of_lt_of_le (by decide) h
  have mem : (5 : Fin 7) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h5⟩
  have size : (S.erase 5).card = 2 := by
    have := Finset.card_erase_add_one mem
    change S.card = 3 at card
    omega
  have sub : ∃ j k : Fin 7, j < k ∧ S.erase 5 = {j,k} := by
    obtain ⟨j,k,ne,e⟩ := Finset.card_eq_two.mp size
    rcases ne.lt_or_gt with h | h
    · exact ⟨j,k,h,e⟩
    exact ⟨k,j,h,by rw [e,Finset.pair_comm]⟩
  obtain ⟨j,k,jk,e⟩ := sub
  have j5 := (Finset.mem_erase.mp (show j ∈ S.erase 5 by rw [e]; simp)).1
  have k5 := (Finset.mem_erase.mp (show k ∈ S.erase 5 by rw [e]; simp)).1
  have prod : Branches.phi n = q 5 * q j * q k := by
    have f : (∏ i ∈ S, q i) = Branches.phi n := by
      dsimp [S]
      rwa [Finset.prod_filter_ne_one]
    rw [← f, ← Finset.mul_prod_erase S q mem, e, Finset.prod_pair jk.ne, mul_assoc]
  have root (i : Fin 7) : q i ∣ t - Branches.root n i := by
    have d : q i ∣ Branches.phi n := fac ▸ Finset.dvd_prod_of_mem q (Finset.mem_univ i)
    simpa using witness_root d (hits i)
  exact bound (covers j k j5 k5 jk) (by omega) (by omega) (by linarith) prod
    (cop _ _ j5.symm) (cop _ _ k5.symm) (cop _ _ jk.ne) (root 5) (root j) (root k)


-- No divisor of the cyclotomic value of the required complementary form
-- occurs with 0 < L < A < n < 110.
def noSmall (n : ℕ) : Bool :=
    (List.range n).all fun a =>
      (List.range a).all fun l =>
        l == 0 || decide ((Branches.phi n).natAbs % (n^2*a+l) ≠ 0)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem noSmall_checked (n : ℕ) (h : n < 110) : noSmall n = true := by
  interval_cases n <;> decide +kernel

theorem small {n a l : ℤ} (hn : n < 110) (hl : 0 < l) (ha : l < a) (an : a < n)
    (dvd : n^2*a+l ∣ Branches.phi n) : False := by
  have h := noSmall_checked n.toNat (by omega)
  simp only [noSmall, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  have bad := (h a.toNat (by omega) l.toNat (by omega)).resolve_left (by omega)
  apply bad
  apply Nat.mod_eq_zero_of_dvd
  have d := Int.natAbs_dvd_natAbs.mpr dvd
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ n)]
  have eq : (n^2*a+l).natAbs = n.toNat^2*a.toNat+l.toNat := by
    have pn : 0 < n := by omega
    have pa : 0 < a := by omega
    zify
    rw [abs_of_pos (by positivity), Int.toNat_of_nonneg pn.le,
        Int.toNat_of_nonneg pa.le, Int.toNat_of_nonneg hl.le]
  rwa [eq] at d


theorem finish (covers : FifthCovers) : OMA.R_oeis_a066023_R1_H1_R1_H1_R1.H2 := by
  intro n t Q A L hn ht hi _ _ _ _ hits fac cop _ card large hL hA hAn rest
  change (∏ i, Q i) = Branches.phi n at fac
  by_cases early : n < 110
  · have d : n^2*A+L ∣ Branches.phi n := by
      rw [← fac, ← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ (5 : Fin 7)), rest]
      exact dvd_mul_left _ _
    exact (small early hL hA hAn d).elim
  have hits' (i : Fin 7) : Q i ∣ witness n 1 t i := by
    rw [← integral_witness_eq]
    exact hits i
  have cap := fifth_bound_of_covers covers Q (by omega) (by omega) hi hits' fac cop card
  have pn : 0 < n := by omega
  have ge : n^18 ≤ Q 5 ^ 6 := calc
    _ = (n^3)^6 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) large.le 6
  exact (not_lt_of_ge ge cap).elim

namespace Case501
private def p0 : Rows := unpackRows [
(40,54,305225492600843482566030631158657585540212914951947848641512643451644693227640196409924931548069632210698967381150949313252085886747743507012667470891173883152155770133361333657472996457477059406375418865374139226815478220053918371904927103155849354986762980732804939124276099049337290590826208145382738346522840919970814128730230684236712726740864410750703564061754673543288530170364808430057737808610616629662237021007142042056087195039961097372812220986093650765503106199468577439355378042218888237689928547627215735149883765282119855093449527139241858107470848199437828633809538225156870302568344049206932309532380154330605499464228413),
(43,52,41800212442961393805371646044519261678890696426286145551103113011936959939704661443373892489979380703405032381697754939556071223999916253773372832228947466777750525862633050656060940358453019440176927641100999353491715164375676228130062700561696589651628666864746477007841329008708603232519061499784045106149367913227518403775263597652860944538895663576695567758149242915481623407742699133456604243329342005441923544197576417233703908756524632588615200963892682846525615487403347217517798344848348186949971518161123751556139453007549523102777663971929023152759906926416376706589741788397003037735475772230426875851050404306493022379468871664538076290615588452913),
(44,50,18080394950679947769564909616268967636283117456447767968722852392663163769432431516421383582653126892522959397059001784477677800062723577926974590139631127554039631222932934119941162353028645388916048716453526959966886550881467124508787211852346288144905930480548853939803635773552841846592497887849638644787578960870727822728759442284308554174869346457008282161985625058177264586207895263317619898453689521466222819731295186727664826575271496394034855078313421406704073216041823457549213295165940232959726539106924075364730220923074120482024360567957580264194858856305746220285157088696479067217971372014653453518523505769458006954626292077240780140890),
(45,48,145406563183646967195294567604223410591107839713659569302019615219174223492778907096865629118298858677663641493177486472585514709789230767950977073139926903092895160994057120362374592084093743644719314723331042361398078213742941682597796783755679331163371141829852469337544813743041160300494140574933688201363956837595326163321248730510102493558126154770307992244284827284438742562418162647408061996639130374751384712330505239955594428093875638673618324504717779853863198679327972928423263748111643853095737010032600131501642371731622950359081473613412947266562275157512087498752933223149843552652886181530534903453319557641647107666890066173),
(46,46,32650645145999914462949016646539063180563004755939264981136765429394551699792503872933969369433789123606385880422889418058051038943819081473134105592114671106100772169648516375603379951480261205689636857095168930484265717437842330775354990095307234195178907658720312065630633675398018199580830600176269836187416095411941726763329300254516571053542965898212684004171387149196927868926199012160155973557438398872390672606405401546296339593518678516111731520105026197135073868525412973087745045569776817951743955262053658639669380556307365848126742215059532204719729970856071389443632442837271372708604133536751825034754793256831188),
(46,44,29581603087123451554763313205276266968666580002849020389775695261632563634202702025521432350335893090208217522005743662470478785165765570421155697428149134911751368194718851764338002360967062688785681594184047599249180483717466130452959366620148733425496336314844804089246392336044716560026515532513058332476193713882311497386769003297425929805676810490212032733460982536640232318604092348019277697358144492441648300292598708500429537560006760439077351662889624674328973347659732523919046674710434569709936419687751392165987466842292107909610426924120729613676462322131893721076995304202032120288962885),
(45,42,7512450090297250717293052412558531210588604774111552468751436497625273125995957416470274894073657924796292648710205253464254425890940560664917845272453679557482865312370284117591430769822246182024033302311679636420472135885476579150056858138865818663422998012802229291889518807909138167372001640766408305682928237479662691144922038468340952582978326013204676131141409577781713870813574466409128187109649449568121063540287339373248604998444390077830523541811793280826720776527588734825129245825834415734771392383143568497011979124960342625348306352113975375661376),
(45,40,9905691754732208838971211983499661953936777973273178497031032699165416851138827790886116361759482078934693956302084506225530985205293280717178605344199611366600917749651987747163813886264381229808677227866933401257646949309789458381813285678013920334987382157340078887097371494427508215218981640249974383380407096695301565551072722277832139814742272800794588480754056299765429349280113998395328655177677669539407658308255371996243318309412057118166892361701066191745444839620486451446661039007683073710259804909902103153296873027721303),
(43,38,270557798933524398539628836198150121835044514895784664396638833910298512180850329975681976848407708636074692945828260630197860710780946443247492333808390998799246851896987574755439150601366555198605456479131382069371990341946155224366488298779817926514567726291648501006191887602116528441009746792331017023298560669138374419193811085515289572658519401753727491028693199351135166161166401397555234046117996277780667760029478459544890692615224149719491088353514222121801367809033231763468),
(42,36,127599766786108423511776586255753957563680331519839183889435646859078726995661926397055804242187010769879629404948993642737892927627482836125346370320749586952455149340659464574116019498205704551291879443962650744245465639940956066545364482945246006828964905134942925751046959904014867412240254636868284335147734635971965671125434175097197153102191231183689135957480064052746428671776418928070798789885362811906084803328766326645636633167556597750433),
(40,34,208288185521591832577835907266635224939848101213080776051387236518377468102281471618900213411364368839519667975852668587915837344215138829894873016769655645999909553357473112232294472887096663640613610391904842198938134235697726726620421952762791363952343532839493106695843326020692868561367451086255292691129471377084804055185716769061082713630665881175061874593729917918052677083420436618061911516031872),
(40,32,94073497545934255049252965003822059530182359625365593938069852253654808540789549354003400455036638095234888692297378294380813270051618482204240070413712452239512265728904712653262224956802290330694464360689952165477890245454537804066200908840189610173779693589987305667030962032726550157808493172716036895061962126517698518431558800570554506054972851739628716195539617157257324367),
(40,30,23388696206631352580903002113363748638437597486295911336584748520695144358086052182588590212317689642714685497206665733681275770417642858412271711882298685066238874286163386544401840510560951723906613803497464639752786272052573561526805297250313666070713025393284035361608108706201796421309718331710900087095974044272083715073679688304311576490101737587080),
(39,28,152113523211555001075250593157437200718605527150466066747825153133873623245894947893942345480380817138076192561907886658107695768468868391634844660867335617650312845643192012274082250636957912432865921675011736153099687142943415750640471724696591949196642463872817961958377107158389176095527483532751460212941492580116315405),
(38,26,22526045899074487387069979402769644805594227181140693399446401379792199447634127973820751454533539312949304952418467329783626935352502784052938819211564082274435264060293917060956878692458686935585636745646076967207348774846697251530103733793728707095031398080295870806218028430826610961945490),
(37,24,114111478022930866655883608357029663475226725469544075874578320487349681365266144545908230832797036316234703998473848994924266485232882575011048222093384864404078822890188014520379421920957158230019102632492934038208819534910731326065138070522030030355201573283397),
(35,22,1331121797664452189338555777864641256469237830653153258562862962559330969114573806158895380967568337926890284815265909176563076542105251306182433040430010253046930555345744166923687449354764626677086905695379863726081033572948661),
(33,20,533210185187919055791376409634191745811655386540623647528896300807004522365452902059410983274294273446344042358793908142589629370748441595992365388383367810030188332495045274182581159102259378960),
(30,18,8569590415490671888023933586057448970806744371056329908882835671000468298946507566420041740767504267008715521304246769257901215747727613500529653888495092367491),
(28,16,5485970769786882436171620853076742776712457627822725693104154425798293445591133289033500347128440605942382443260657746426380905089302),
(27,14,4879377153695652274492275205165943227983230469935326095547944377537125218450070000363276698751141993683446252063),
(25,12,29081269629012256482543838047376257713423994552291085669679907574155683579725110044082374),
(22,10,48190090141932360213168407721429526885870949759297866945639695763),
(19,8,183808743599782480059469068601413446398980502),
(16,6,10427268511792010515878971858),
(13,4,1561341184723161),
(9,2,32540)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 0 1 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 0 6, by decide +kernel⟩,
    ⟨localTable p0 1 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 0 1 := by
  refine ⟨2, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case501

namespace Case502
private def p0 : Rows := unpackRows [
(41,54,1374613414753636828251921537004158328450996288966403691985817123840021071360277796423259424555593429212906415547497119621056843575181808677651923851956344078834512031504236286608705761525744811463806932316838326752165980596394105517610554644542874312272728213120631693571206637890865438501671930251128634056400813908867341456013234082422372076754400514907865142084918039215256941503422812284671161395333515217220722104340642184558165344084848982058575625644047665597478397942861858895481687932555375003759681097586171837939041000657448334231097547661957035054913567951419877704509640768343056896670933577604142058614123898025931587313810015935905071730873),
(43,52,113869544241275692463154236570145489910112104231498069986775255471267781858119266149726829059825328897719552835124459066320417944324460527002130948523685139810513859818560434825146506906668579602968387192620144111970656410795073912075510088757830936821773939663535394523650913149957230383275514366974246764423204613144915282669354484031468190444869093306542804786316693032549856924639766493623482743908016264904356875617220740910782862060343351765859266161890572837218764143419687648536609428819142514728941270032209939682045568742079578820901025959998642541446048345336353866456855617909351235172474385328977050465924185334198760231931173172705241398641925494916),
(45,50,3754892904312214235508763966276090971515438594023371599426449996544289656568014867691756454106024232887481750327652246302325806719978571435820746040685970153473938757335891920187819900410859540206809402084495971090743137668010376741112495577764583113808925312799329774308168461424457847669176947421985257065111279628169105403979295232128554609158406968651112237646731414838410681196131115240327835529543634443821102011846589351559682266378906082022183034367683629039277581099962265916573077338415615930750325835170510701279025603628774748777646863429880867160402629246741390845482927176273075840198061905024594414829028249462095635870361710319480778470987335866964791),
(46,48,7133491880676886385769786212847364724658743187797691950987848004787229059909726361927801176676939403372255687271503246423651750062018183206010709893384537882180751574050488089736623631394790620641580083439553602061773190095653138802640492626571519558122000542484187863301355936589904374105183824116081428516872733836010717473235635067658228484440018274816225149215832967227727401240552255333950431689456392344447131867812190039139148514744391782150634304974834342829901379141136427446758272923823094731306703950957010400963718229849265379710319572391244921603852998826590750356421436908972460690815032776482251386193289513916832390412128306696664327180482),
(46,46,24765449280516792595801681338352085433285540597015914574576630022770335673143138548283035076475913176312171505595838446496459980457310330459657829534534398631197604559545483585228042745915100046850924801664598699435743917913570783107484009602562136053125791857220059503763196274793667965495853159867631177985284932461167577178385984758815926078275731070979670612360641209398417827420677452102457318320746069590019294102933281984117824701563106071869625604495740405807889396666855431404488660810508986396096129029273204516056423891721982023743079549791225423901091347227334930202674854223856240931289223856789012513844992694397939),
(46,44,34054800101622322350232976090158337010971990818163187560479167455508199241133359532792280964972844943768435321811251086196773073008645347954257738562089151927170148751378297286976099456671682483269421922738143286228970408048499532592804894650613858391291486750800281064031497848111436458278306707494201445314049009154830463601616956367580727003831814284727326308160859997944889347061616239423392320865476062697809719301452244260730153005668487647739109969574947781017638182258658460400509912351247529752002349238289813285347619394813227294071542146345527527376725561142826196369996846504371691759054100),
(45,42,11794852277509534341749036957523255483990405149987273600874892925699309837286274401579402899614150201454270265474357077452251250765882466469621118091862954430490785671064613238293309143791587869460478409728917178621174187331546370516537126120325870929470796242354913625921994730973784339401492120585701711808232754796627744504243757271143374964705535682890821234671206847024422594556251545442819956546408426133511964681355591700080845645519582687931042564349933375010275021038725094165060946765547921463884027739399105825464184959586899145566848561767721583745093),
(44,40,38605884876363876478794485311747379928244398049405179807619335440694310760459952825085552921403969853084885351270738250160008577242259531131142377013605711663986392622839448051201751746055212448891922118287148866635027709582647502540960151625029825319374965831167362889282215047719499861643017655375251868425516895813137298478677189127259211289195726307650528196667239114871781930151406703364219953338616813644126746705507603965496883780843846815327181148519872066678130949087042386291955332348942627386747041319335042920548),
(43,38,1156789370886621070227634698095122959767776098705645096309139368872851023835888136642826677483719842162295647128508023821722999003950476453559053035156986028744102633104731773517347794378968062029232709323784909997223083443485006399561490126039055443246322321110821708823001873935063476443026315475370498067981041179542077910679185364882474776656404533159553272073615165360323608734790273235832797190398290066261285796987432261775185233562312822509602648378345551880306183911155258634063),
(42,36,254044731339755354291168306203159228985213828822739542746467224157815846376822152944096289768273737222587635473815886625873917636430366709425940029272581131210450208728409141179179221470977246573232922197886324258494977418034347514598427618776152399686998414708762908163802943251170503192360127378488906198031718425848105756798071658454589556135523242204387520268423309126813332852877559772156889109939545566453293206236436357602228577267547149248176),
(41,34,54524335424981912470465760868874245384110822062370869996239577361920153123660554816174022336407642720763487924507538254349001824053231292531871134897604876726609963600366311775578767899141608090217637781010083849167878798449528070959632954444680633215660100265227863982397138655195065942491589035098239074869911233549729008651214546877718709086324648275122994035492662030325398593572027060807420486739994321179867),
(39,32,12217620320785625116417037677659882235663414291290120513736958250213949062259652743504879294972197693076837619191716782188679160282335996307176356737758377921697919555828003061743439706308613803856808444270551586462238219265438862624343223365393301883084119967977017443339336596167385344856801685052229906809910598946316332247581709136759440782660614793836611213870223254),
(39,30,297355624910915694185803508558263021532705783228706647820639463946040249399969953537204954895045318442831532472368656237550304325037012670960634136930529823243896181896920905875082977998502483203418605649082270216583839535021575542478167194337488084856570604779469730744517358248422145179748953321905790239394521989004345973565359789740993286434041),
(39,28,1083142443261407618389145357810438370563525422650965698222300550758403632147364859242139938904813468574130460575032431451056839269345829052545958447291157917573707364776629091240033260105408388195064124885579996095127327509538448657568574535392640346560191992602758528273453664112044049932806664576097486517322176855176181086),
(38,26,21214815801705114944408997045372048684474807304597354017381423359770259049349811539187892065732806656628655756134313991139271252401786256272737752207526731065796731273490815945622046668448350914815086007713420393539233295750893472941834203188844628759609827522095993712506261077505205945368391),
(36,24,9197700812647626642201241756936099394276765698284775253283029656501919195684478774854067346706180974489541402234831468798551468434049913379864899528114958194061581452922538392251541497217117314387668986343243511412221394646649395731907019400322777323814544),
(35,22,1009469409214852314686602015380790545673373976922224240061852049252348420619241573347027208416933188745626789403398799045049235272014539038659865763452685052485035853329044745545860718084713430992653959927907226468109353775279265),
(33,20,1823439654998690105384664057508110498890814319658177562230431160526600838634195695681861330583909836336061039716646221593418333226577054579510881326896241853278907907366240088986245875725313636571),
(31,18,648099288096038466311483921861971226009918433213605172335790203082871607142733252845824970849385561427387420704702887398285122958023214480819482658725303400233122910),
(29,16,45057524503609754828481432870842246861490820640811845782199302410592433991905627313886337542160250614469988969384105432982756756032434761),
(26,14,109860614223089327610826604116592453083682715222030029610203507666153086513836857741369066794776931516277492),
(24,12,3950463981478951313419317828576904591930453588218126510701987059976028605452214768899),
(21,10,38364102836287129892250075925884465750622925290857928954259046),
(18,8,271468040265357604404830006156204795242774),
(15,6,36502971897120065556255455),
(11,4,5491617327974),
(7,2,3269)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 0 2 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 0 6, by decide +kernel⟩,
    ⟨localTable p0 2 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 0 2 := by
  refine ⟨2, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case502

namespace Case503
private def p0 : Rows := unpackRows [
(44,54,31139496222765790169208057791296298619258280774770417672513394625095429071139998599316388996492251478739039197622808686347331310525852336768618179688805084252639092250827383002174898518643302427357467533770767490788622837497228281345907675419201746392466518875864528480820603201479598015764637591486490035273162317684726145380660318664707132966111179134770671109073739254122408370694464416444573471853791292776389260786737310893491013611961129393550897886609777510922333555252074024501491966871834166243563816309237980800019676885824294487864927835859431780241103954975200646938221823146726513386115287739492697253821236054121254132067931565644732286079081709790791801568629241351595615230636922168003183),
(46,52,7208483989607579088330036352288427383051075190444567461870795156761088458457702092610833493614478403931265520128933095404855082125211844962642372545231422495707537983362882759544979005882426925590222904015078778192394246953299690871569367882922952135286379957087013621857671585438296817454817189594977375049828220334576206436499719999849101761714774914235730507535967534209962423109037276917998976025127789067282856854904033839367091662949062077124231350307069270402435579606661878029667639593563614643014413212985908225420735368475024791014424897774531032537615524173955174955474253084327288134758760510196155876030653368482201914147757741905398845725875145928384838600587088529310814745854423039665480460648),
(47,50,6123870799685590312843658776266820954743181572925889923822969185636111494014508397665805290846216423342771261992565276188402207176163325417485350849178191976571500199381726777425863251446301891367385972316421180816837587907008183845737637023954904808710155123622070279523948261915748136046245311103833755336304810810161638722456233822985866511752319631520321671520948115233123585195824831255337413840783310397624120363613979284081750813725110910434432956117388410285192862742653038347206064267738014485018228386894248536744796048042056041200434040232508774115521434194897949145207467766747668719797012807792844763486385919855302933018211337547512130587253371189848470161843656688806951181936287422),
(47,48,331091814581540551977826194707100677754243770912717318938335203304801924762513917057697482126709967296422069575177169846841600474546720943757958098098560254507962560935542012678569328761794316288221755298928507177723247068318431720654656966837190218596361877977792061853994592034283322609137601300918822120757809378482949660017719738547277763156317958420883746742417726404607428767470496723557322321309466599791733699502760726450013913146577984987980023812404392698273770803078634778654573881462662220182492377446618588497906436857650968131960832848530006474059525602163743526773896528921522755900139257785169430400534714961819458320828649739829877201186394217282218373),
(47,46,1405353550877389914771211402175242909229610219000540106671164204147692048273424366018895069332204705104612232124381480211495002287464828563202551222822118001133777364094897767016730277480612684326158261075852182698325473408429203421463347239211207127341510272482263181153064278811778323589843608096988269650004744180853654487504128749171986575467455135006642346781886963046416483822011679694349759901593897836622007027663834897751151627539987548528115131177736659038859120952649318125783853634194808535830426877391673871815829045733487269803472874133446754763142025398611077349654750841294702091673875855955299060518889726473118699649802622336),
(47,44,583237929518759692877912914074208168242617863834453734904549916879424992545323868967557805074732774351760358654906030145371105961277613528247066705945604332679573089485474400725637094565205517559940599854584000075024824518908688562063326556110282394024915430232254190864850130024965869133017882632224328076400988159872056255974199155978420668544537615058354359541522548873285006638399264620390076331782902808181905937272167463171371052512038550894290357681192217998710306758785804544382613652509479925246948897645310715288660113142671416978892926666694523260728329172239609513937088880969286852145803726461390612563),
(47,42,125300084663373134265718670841126653029909007139570376801093748879280556178751071471688203060832294762267798233873802949383410203725887850259525233789806272153885325451202398015940220397136325635953112475353996613129546291420819059903001508593336232323971102564009759042518715557173030121008084266052377744060568879566830800646533438572345150447073871003213765451244017556926787505895329482200142218392219710716813422018001379743079233582802301568325096696138854974934063464887280164078632673781945263127948542575344752097477197784352335358146962482953109836421262735753745859550991535494),
(47,40,16988232063552518703765872029118688366642532904507594725258915998286372070665492126566950721697771860114584457631985929001419606404476069969117999299884741620997864506464806719244965870600895069299347239191508777506476749432055796857664596197445294202873477440530833059454449990560350837620303309127715180379235394033941490568602452167550497990971010254937143219746126793366852312015472204140817093707642268607916364305489910148662027882527391188678780030599496052683019557517567451248021722241011808343521623329850983364681522029992056905335404313432695957357),
(47,38,1592653448829320150156013809124679954171905825127728566551638696181145967053558511694968589586711663479038842346251795764721012049509535656382762075173273214697953842423821532220215420585900953839900656992812681493596658627898823799364477917005059848307182832366270250487601941095005590867295288648949169461104970506931908763801817257006273610362775411925424868255143110465138656006595736387225816258248975043724659383022078969697704956658356460418762013065932146440537562755735403176623166446167863836471460949047045340935851515006),
(46,36,3273017040265536512186166899767492405800328512937930628367013615773770984834855898420124525611089843551560070468100093004133368666932106531748298254553288162511130318647899004790195956317074772256514412957350652021829796309871465865379817566084419570915541834414615982378619855947219623178193537247834993361498263316812067721919430183924713881325409337638773517631485122582041036016176589384257569486472720144562557251386366288554764152832584784394270435619979200442014441522596489702330844329),
(45,34,93065801279018261994323341069674257303805564157848485036220778646519679208925264831596320451312788347959055349767714129246640274098907333154486792349976182935753832009664058085613488047321780512664335731282056808269562889043565081775298242793261780928764826641157217304621338377451881272199824782996125169960717839945639323688988923911385023614918863015181311832429779451142025624650007045406170459033926725074013764947272640228006079776608695259437674860),
(44,32,42981060206609889272906891502576596057890436551473741171808289491674982302991711656701721504270244137549734789503909493194958880265227865003682951249333885574686331522785072577810729185027213698640311396721939406529309642781903429826412486329658441934882145589105904765634592067830803387894434146925933670831421044278239065780424076639205999852265321197373727536923026337121198691250812668921436387002187608078978172261),
(43,30,322865568443712595597639005253053628874405907683374726682478908744743946001458164970898778901794236008091197137657375656499402665996136988213930114974582182410771576376847576027168378546865351720208659504492897892370696249146316354156358397118029901678483821367153770655960568746920734611627880250063874973877356736472182270453513866602475869777223685120444615206865041544215755600624),
(42,28,34495933142242746181037619294575504556284429137168306294172036018590632392473812690524060435217880887049849157204548041139235646463597625555697796811905888681659940793743647437021843374889712728802466682123759177036959662153321410326502069081299910251440647875435403302018903712636742413023199841802852942756731904765695088787668607018819696262631665),
(41,26,48340040304343028768487897236177702702707685533828086617104227855345253603074310190483150544100609215917651088270513141088783031646432274364398941023044072313023445569251564806618467564491137319086001688956165521933997077275872002257917010707937676314333327905945894307699983912193702610694320690176428229389212651364),
(39,24,103941032939587821862300271468199590691838202046507015457634904976003809497844764655956738939284335902611529431117972956721067321115592617429619659410068153913649041776012473126547004557983207291696831420878886768443771611337110769747506891132079764909733980873529692798513119815),
(38,22,91334014138044198205019506395980449635257137568134754027468982504165014758728315121569738546980432105630360250955071675930106105519760325942038207539928101076778214235558372399483619102801717976142434438548794874250930281812704025647545667735903936),
(36,20,1420995743586928889064663598609600366453154012975883999189172748290228148091959047997484362700334301878374422356215847773224609003007132029436570077458333972747543171864953829786671686746460612157042490297327809910),
(33,18,20775882053502591000740419468410705040068505327590952534482420246327567379190735090677676628558513176739626402834522246490039443662692872599396232458750577598307248343051135417),
(31,16,672305820468440278319237693244382356126023977479094356226937031871647678274114831597620787724054584989989310117347866901510561576238103577647423866),
(28,14,165058994223671537219750991629455026843357588150757184751833679515012453409516320901177447855165554363073284231095421),
(25,12,105288535029237410111559568011891597379872125585625638073670776062500579540366876338902978),
(23,10,110462962386115730969373621272221603680846573767584133157176701312285),
(20,8,211210786030856544110340273287035539261746328898),
(17,6,1421127924917692261885287240535),
(13,4,3008316015135104),
(9,2,148000)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 0 3 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 0 6, by decide +kernel⟩,
    ⟨localTable p0 3 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 0 3 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case503

namespace Case504
private def p0 : Rows := unpackRows [
(43,54,5687616354094454084114974778552714804980818251271635960490377718405430432618495124881910746317078370348664049914528404297137356189038924644045827486140093615530969995799502759607663719996421017324840434722624415014257612327201492912901920731223858235649019339870380501406296681898539605369782013532760516817389891390976199280765584169200565172226534831766921609692395537436766929085901422378457328232053311703402133951735067582739876445534174333823369305449685404323282478932723967121259171859546022743907986061736199613904346731437275227442660046445281014802106447066843151812537587972134546146203964013488896794345249740776472182266340605317660038173988048520673105571289034539309163244),
(44,52,4888045522382008786767599985845547570087340303049466586280700191713891735042947565398477872070547719808918176072718586567933687939783391940024434130932952480608534351869495799723483373029322558789171056117671869612768873041196672145845739548498459011267577603166527870523281671217701659465829832110367196618119776262012159655373868856433475095164083559297643908885761943467917099853371379104859222685466658811858405152529451821540604626686482023740739025728773326047243960767535629923794107608095564615774072758193210023196124194282550536757864587665107371681179208021727136986404160160367528324824592579006994582106475821733405726379149200736706523201278823083403808419755048856),
(47,50,5106032206644374926015291517322635015368074470040973681115686903083118977927650033776849968625584761807523031258600528631823326464608520629695928699055449869548588159622305430121044955819446755915330070915088837586498394751636658088015452170369639593739024645193293454219651534007566163627526933015045403724212571196148312757986491626078370073551640428236176133505111593978249698228274039831682458611053604187449959429665807935182306381604588323964615869602129601464584875497993454061332202949678249025417107411779307208106375551132484197912148723291473863635366907940945052656148000674057610630032665995207331836501760710002514301777882837454638361666846643400930376559294237601113759069843963753),
(48,48,2978128550869618765458951584058677560751392452344771327184274371032687034814179358788959247654400180472104653025126723949996270444477001119105607773928650230489024173098688908465931140879449123736313557055830289392052551670317138732509446031658337177466386494609319162259191087161075122715139764467642810558468048533088447058756833189343374906933459237678520319996718652948387508309877402266550173422866986667386595314726400116246934653708562814997553654749827764868153292448231850243837899755449662077422881719132067472804155422724882868431285886121809923336174379467625507031524312752575093090076913077183769258688024376223605790462688128304655445539151440951950174048610107364975772),
(49,46,17130175664619092532756585404996411116489680688216234117255393366323374974766343840486027425025690226426229127629179632789364630281634692579531588951055550289914370140471554697158526247042020314059472484135910757222123295981429703944039224029891535051841988528960735030628460978730204467258762720306981333874243645409508282978341563880665772414337504181198730120068370195764184656833434821085780396409838600724933188432365004146456865339235438527316427586743410583012971857739327488223826090814681643862149348883071565560353511762856075225410055919492362400059150112245273834641316901397931895546466804671300022311386616485526514847293221332137271535798166871873187586583),
(49,44,314463463301458409707135031210176656331418488944701741871281431632003834876279273905330054788538854701278543066435957825276957241224334655864132037507344845512032844210514573521442657577750879766029501705383291513280616596336722847372523096137780926139328687194411604456792605208115064369167234706710963721961612051118638348239662354902941905438053455536961581457681794931837566931551705136076336056156078376395687330625360242365984097160099695792025018131399130181947698047851441049163729357294623374026659651049831054209714525559447683072731863093696102088280281106311300813603674985594422516598660968369868309438794721159976814041852047642),
(48,42,1435538547378806550599803752085099677756953279531752472005809287497913990841538278784185104707722147592872496492211136145752952444317020344939846935833049359905707583300224073403912864039329494142662445556157397219859727084340966592548012299326993633900514768804140179481454592961457327428272637087499689787623418136111964853295305216839814758532608601473028854113816842822886029161801750909343203903936004735384128660746258693306397190276909667173807465972381486782063185487311744133236138360027543495005475883470025388166412711623839331912811508226847023634671098736418747193593786655266412723126255),
(47,40,54006138081012484619715195690179147365293563149122160824432549218612877903528589509266666053897182787054326387433935097391273394061849775653289944107860750431697474074230205722763846136778061854326477494783810111063784892244126851301007839366215864000857855156566869743175634620418167661489009261234549632719503893208444783245425165186368532091266385200123396949741351380960552763179365262523963968240449821655334582537065120812717437069806674950216466109666648210677557845584927150905411625249395989770297009504672891562532882834710986063187248989985848094082),
(47,38,499121019890111335414783537642816429557223352357772520139600609544659608565472470201773791172340615650204388613093201845749758762219974842759161260429156939106796844835646504694191470358679834113153188232362051098246105434554428658245418975795741364517868686072821526085786403384636476191529554038907967733763713029263685021351695247418395355427559409442301527275271472184416982321576806919191259935220797118192489359825307767114140820626440564910770367979971309714468505497537912177635606589079354268860727766796981653220564662465),
(47,36,385469651205197423611972519085575318961539185658783512970334509906262372256260274042593164423467481666183130777124584778720080926327511021928621424241230020897262644247203664346873290510411740993507570185172954854586879795601485483104527996855464617467120937001895275043590372787957110489782309388719873684082737587467651615636014459774961453815556562682653759645590430408974416872581577438020269627654243719687162786495796261748192352022911250214666553248617464116740942033644050381911464312037236935942),
(46,34,5093400725104510649895316893048514386224215594238689058759659471336959417572300196924246983408094788254001894284415042143206434972866307948357407126828976523956161751681709734358356080123503834259502202627878501264565632835516775364348359524750199726805897799854374328983228806476636394599093023402555067752395253854836490893486234062390244097550488478686160113324447172162287309928899467137418361468652460328032163084938920708213686927078785411301537776117175045955),
(45,32,510465828686068470656939109535623547946898247265489196250270988760249376942037922564400171421234699691055160366448204269097813415312739332090480557552565295782553732141097255479746802822083453527913495139362009313326375151857954465297917259843167568446852061770177241158350025717306413053429410899067115931525868810278833968090113141121901293423103364328583762435822949787379934049319778280002225326980089847655906053317358618198),
(43,30,711538322798375926054849394361267604942086941570234790269681094078435202566230536201678275472568557476503762623443574933134696534793039171621378211187853417510800583958464487459512299619490505972425735280658250389830018254365346206596285506678174165138217990640484309924678491038754285965934643264159236405714524451860049119371767364274299674279862654121639262861313071789306202895187),
(41,28,13909444626933341768890040811302949109366124826803119254526425730736636786560249213220780888947552651548389072826871131351478646986089296059879618233646291458905614781694303179268552838193123833884176623182336023241589814122004268173780756602150288121010473109419469341298174824275362725156600282311769331698856829560104378410226225515860042),
(38,26,559537177696618313335626440617993130639199723147298996104552486869551274873293702948561946081462713970290764631540031950632424519347056851075060555354077317811019780908044235919651921799740006228547197547901880326911393340408025050565752851050332650151354264995696253769857396591316208890094919),
(37,24,345627846552562665674291157570292486977884187924596322752188721989464290892203724209159389388394023615363726445589573165835488635007665072228938256304066628027238130976255100611358858443585672952836428046338481163092419759422778643578568102845833665381252813024422),
(36,22,18136661524744889209452229959288548951622222258618030396376482393779431668181180616758974604524631916212813078667534795525145669024650475156544160105437559362384098295801269531589968070822161891313164683340734543975553533772195914918865),
(33,20,11266327796751274924983148289921543531197594389653156132987466329601345107528202817325768823938795780208601309594410918276542404486711509173847122056152364141754587157917069552941536744017324191728),
(31,18,2461819259474497565392855426916619174314387358809201649206126221154221250968866288767342560359250482559101987402664534102949804927600351640842080278488603555745205661),
(30,16,14232955966843466190456446722784514857748396811215024319798676129872777849796268888520443004099764840508599990825719526446703202878643201575534),
(27,14,13675614231813863031077236122319856406019845634826760963226461763204204500849616775520777188959825848201388202453),
(25,12,49406445676527938852638219305348492251984769087529583004226939538452756264328009664398048),
(22,10,53951782518989891394793709704430583160394492974306704642157853671),
(18,8,1338847903513335730407192128826426326032757),
(15,6,72989131749351832847627084),
(11,4,7331666111993),
(6,2,2860)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 0 4 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 0 6, by decide +kernel⟩,
    ⟨localTable p0 4 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 0 4 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case504

namespace Case506
private def p0 : Rows := unpackRows [
(46,54,162989423805547356812009458143947977081662320265767606880757311933396668144240557379225766376832815445206764566659526545731212569233745643084201572153559370267702318618188232001867794825923913006280924646390131055417971060004098299303763506339453567964895653989685315139245046389668802143209993915065645172203316444034322368021231634344946994969335363690130258465840726475113109879991997173437250341011943295681750472863122741576474992150699146724692027983451938568896716037007699689709550107948371606961220147598848013777435979757614023739855442510196596571061616925157259586731209698032020056697604274465700905860923557142034140856341915055450180450844374445829992107162855783035764588963412760606917836480469218549878875947249548632),
(47,52,20975679461392160064503589199110565323064221833659314149017721824824809699404417203244671058898300284696672984140118705570746121724789975600634034110122826979007531714641476330696196296223697632075046712741013731951435908774497878973301208750807676184825381835557998171923799285676701533679602234992664246326806743723083595267467457307089465069083076436141151808549551447309960791630213370260584809807619912502757152171444236236563309704085616651858185711982664599410270706003321644784656389416401492872785221297983697642797588863077811267391141596199871999535360187199334561880738489360112457221253447114959929063196043343465637877036000150327044163533112632114311756222255314203293157443050681221893253952305818805632950117),
(48,50,24239465505437653345830195052232573298688457962494860926512075665749782538505753358909379527190919474761297215274304139773172893017830232394911732546214597684808726158466629801727853313720931170986411473386702192695095548132427263557352814077804451956682195118364485950012708653551497162056012109045579757561510377685594607480319352165969138885924351668113339994808668238998420527018776449750700767780642090779218328857409963695160559299910903361374748437435244481841341011655286468693363481591233513682394582028111530921928399433653859117583840420036197850798038139349472397499974584353179537117707558764663046037060316205070299263313435712189584333509516251588442049352116773842531957296176346140097153930297875),
(46,48,260195257384190385665244797777996381021676296957172109754911208839106779946751186043191600298339991164656959349490965006755846230210330502690221583209311205198053472875385059313622718317263997467797422696267635476329658796663214577629301893514707525393229088614811629259549467124304124904442516596925746308710260249286994325797485943201835203562021112211488017914566659278480167165492026897865131218512344928792600106849911690172445534842526703363672837862425641677175864801864022782966540024434877476789240289579624359766859435317359327394617604550973500991815533488128075638696824394924332014596447475114994267515344078518861035598537755673581414710451780),
(48,46,638159075998703394033810680148537126327096109646776336637093364883927436436942689768516185806963300890168852609491356224175175570996709220047751576394405386955088970052210849996176951882698904145861157643538651304605015210381511359708696017939969256522720348386564601412358837263504619694828902125659665390885989363404125830691597027875526771168263692635905843818465440014350585142256632193066638103728541701623687846369726802780801562619401337318391473213721635645385557569074247921186676677579730397815861849925297420708948734438591049408348298895624843608644064260873320145078349002669068330796036556469884753566664936578066530341001489894902372440120565),
(49,44,447533562470026064698434588287406375752993948733009545269503253589557790603512754406734397518587807997292205115212689705001949797727444833372906373301133079149490159181607725363452903658647061399102299731085460062115594824588974838835645577242361242123244220135137371849909985168981256235647077355729807472566717360551182684617476244417176688831698497483027489587460913300189959383400544427245274928102485866025752226477122113001627732788283514164158387064852722839900384280251733974459589579307569858504546857871631470772799276370699768495388050330827375765562515467640672253700011463073220734796688761698944628993178951476459484571953060974),
(48,42,2686686783217766898755740460233313975225343198920452257543958989039666863825932497564086526075989477901230540493123292182340525161377679030397530246893198435666031130147155673633173316661722809815566852761805567253857282688543721076236706952158493393350043412189839721136394635619115693536299283929384583149833649667694136611496825761674631297871139291265258954675380354048759829931675949798012523315363302567231729752315013659470343910310037880587969909655681426976796912988413015456482505767804491247107453264365045611311392893866405768047387134991086839047140994850984953523061782340172562052055553),
(47,40,170797632732203287123222543319150244036828758070080807907830215183918890460706527744001004171742425989821888937555926021432972649039201664753352088545836437964832239938991107493663356939755937157345731253136154107263521422006333433441487006500294297967368464858775704746462068385640579068681350272964429724721802712669844801767294210478615578889539729269628804024645586578131827209588145330279222493224189425741526779064742172398286725898718543919886406772955184710860037816462676851083122523382423867129859978839368571151636621807752684342498395507981690458566),
(46,38,110625966387865911758002832633358106216281722974072023019369650429450819950092547476053783249802105951707889413171401938842537213781371454292505232732943127501588098348967258563947095006610866818354991870629260686977288808801760368858536341619505436078091883821591921665568867451240778521835846447823011642864354058342393226948985676890775707649406330878956857141223119241742731340519256017562275890214864507426758867911249279605872192720258657664479607708162990096637994074328538545434774810558682878631635915421453927357),
(47,36,731680383193688565779952687438088441963351180427319689876127934167117755958744435494970431017469154594953752713285423368167679123773119139696435874111258513150312372083533722612083816632637273212554560657012869562643124386194029113561783893557733483386973076483972021404507078849261061721615606513307527073872418796141403878992412091592662261305425516424599661363486147207214777856718901128791803444294970964969088386247877811190011260256331940878013016688917208732415321092635344394713391395425236231154),
(46,34,24268434202678616356711361576831519165963756879079206927404834267155274527373431580401351664031864703868291617927780872502461264211416318712370671899290918389280889120674762856034452597052960550350727227118565844991274486862577355019342996986741666558625075322823080820144010862493650001729986694248756020794849644041480140197121023390225689785482711140851803540812290848000949534495694625802989418122301625955186745712870542172891058654694973826268037701097340455),
(45,32,515212749038335462717826944028086236758880299692072970367764732048025851969246302682475215336513127528249188998379735561986381573209672399439950366411660236007855496502357900810537016374205311608076863208382247701631802341511690363647591099398867404626309684237012151822732565578937084881412021764188473208606266827557579308490812187002690595040337206420513523598105969682784355936780150713542747816184845268776316946241348048006),
(44,30,957392970456686252880191525037412798787004974995585284932730630361882887654022523636345463291934681203418611775311902274967260626583853660382424013708713573379010213018775774420970349623524165307471326230191637611338482520510368129901375688404542479455850707680761014613692038432183703703534890363290747926661978344412383596848725860838709301874914382038657921726131728374814890281612930817875),
(43,28,11631934680325544419133228167992938453506730513436643603010125859465887527188967522347124580774354521378133762919589078358012765567718816309411066351721290016832513525224891700184214079431949877449448467418561947418866840981503813262752179477058162780693996286947856054132925182973284187783798378133351329821693970125277118435310471975163267182535453384051404),
(40,26,223867357367464036534521812759005305203212565584938727128708090280843908816564517527009990995882312770119773012415456585794566496602414783652829371975790523462701543149746161376469801218173760471385720820507652874896516411576040358228987482400412869370388849559877153990727282164331462645535648167495240051395),
(38,24,7180462132980575289446223000084455627940683020378973152393494873360763512837382172662747348256320043733075003832817230730500627504029087592696829215527060759706177098542504043045822338481871922905830331062320672815546557158324995381461889126320778426389028986271374372048),
(35,22,5709298267474649556769267215725942140350437894480711346709542539817759796369014800239021533288865922092467820961631548951112931692315930139377140501743372661193320809991293803114791051454836234229084388601622923847932318089572113),
(33,20,11241923860973267799400890368687584055244223568555649924958614323002311930069747083788036202366789964219158594691958074529841030853559372063391821865519397951006094144347593273956702289096025934398),
(30,18,18506626360050624430874033368750765586588381167252969015296204042742880453337509611992238737608027265916385922627635040108185297322849493369125505072125075958725),
(28,16,13276980428888120393548569018540312067977686522480280656228637464202874781196289640986545695568889181547971895749005291082425784301496),
(25,14,160564575690609139872694611851662908842664821855176733586505073914827260037599731528413276033491937897097),
(23,12,5145105867955917558039196733656720998309041663313900705096133210749003435556261095),
(21,10,131269110671200336285945574951320803015659849368237570427006010),
(18,8,2244606882442718277257045631881260297394569),
(15,6,398803012876198147244034100),
(11,4,10645131436499),
(6,2,3504)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 0 6 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 0 6, by decide +kernel⟩,
    ⟨localTable p0 6 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 0 6 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case506

namespace Case512
private def p0 : Rows := unpackRows [
(47,54,16882899491133997271038182483626029870907863353830548861585329123727875134675310072869390272238131608501999092323819525332090850487833423439656610230548228506062600806024204449104105314454986752739516854583060481578667578903820633178903505423859925791705488210163389124980306511786549780257661000892307660505621006580808195330518460524976481034402575965312225968726587244547446628464375634471728992901463855985404122692107128391316652707614546452499809427430336496691803681177800004644068363031337377856459309802291016423928584116144155428056614619746022493573298763678875800601020981879432738609984528084277505483887462445770007833503101970828353024892242173815413083170716753880825125865320198944795059955519773002436522272883551289904918576166408117),
(49,52,131539808209182983222135971397269283615197600596494644537888819249860510265732563957328361772845367301359120269725708698442226259221780915474305146603695085825861598501524997240735271731588750752290360903576775450031136987822917242198341907829079039877856975255036326129685471718504686295311111201094134321130892484553299560287318440574080136546899104652751353461116788982295906766369007746563785908444487825466737886672016181777948403992636029971040126782542695951018658194135089564960260656281740196053266522429499169513215834430138897790091162102772231745174754374167674356355458572813207088564247767096925546411907497561427729479431173496539057770091063568542932047851201856297588653472718341595145773896691627062081281780171694061465672478768385599626),
(50,50,1957750723813256083281314527560646091704086980111857200517265534918280143764736667532918099831391206085982857534003490543380005504359284621873610812249865345392293018678370484493382029884629526839923353700604773395988246368940708318309099040898878607234586870242607503720302741033678023875434306083029954429545102250606406008156983416703147067143739656524432929431738052304427335455662149085303288971250482748794004391949417636357969856177896274364725026970888828482361481695355081395840487065933534270482877410074432052897455427989383178234269572157501552690868458013349457286350679445350577069997025545287972141264316870297101821151908496073682517963058260466799190115362160310401303177940985124747286699502994641039201344015112436858742949),
(51,48,127781170994493755877194385538965581232056784831092660757993665071565177409779528917198513395886104893566253537150124348684729093957141325255705649921179814085318494359081781336604068924787850450644637908647128894840313221219648135484650792944181932728175844374020010486212758311009908867170458745675968301705272745882495904215488791711172344895422389215434769689042849948962052812455821435582255356106789088920014549619198671468164736405596555174879198265116594852138601563654405968681416754333914488143135026912070853851384946628791654102294589215096866912648771256670292755004337180427157625669436543197385978360646049960887956857270070232786448652037314936178320727934838822248429981239912432057940335474702121698909734136),
(51,46,2076503576112475851130461881970999560528789096772986948880153543807797617851804651120622110471808325533279890392220083399722399615269971984180986163195904234044989791015789214518237288696071791006674885620287872243071470659113537539292456715729506791770458483244309694023240579077777663701943437543989534248213631546274735872579156509133422131559847690933000599967794063942819581331432629221570322891614660306805621930107336567359810671829994111267793477403970450305213098237870148522552125895737756949726772244729181089697720146496675576129280005667948440919241435760727688982339969500049448640597423494595143442028672833555934813036797015223865527983750952879799758037125961343905088206359294979),
(51,44,3759673983776374784486906710633613241720617778388121631918638127466747609510376759733000927302783763803833702212393960995363997323089760351773154057072211627647083660684148935376261769318756002888849520164690654943011441802980168002495154786668159379242711217789316168322240265904643395102479149595773776621254691984313795893648728768674542978978906431657833120182631256047984757259387134624338185722175918795324832447667267783517073205081024694367048242581577303931960814063261358482356324729059333734639982063010533278187753672106194816490148995265240077379775381794988592183689243907921198333636780815904130704142874317399802361384082972136229660655052458755328524),
(50,42,1704617621698069027736752662178396772450203567869363864861331353928824946330921450901696651368877789536199978126656745492369750638947442254332947989888083222247942773434935389900156349834337745430915702428219732976674112817937715593337105881968551809732180713344274876080044476815255676997035279097790956542808285878944668662599996071609316356280034557575303052803802061451571837653873203660785407028518724428403445793435786726738115972294813546678567079820617012985331451039401388174113601025529939557801498380228049695034064408030814799414978931836941669710236807785857295344937410448666475263029457932588220409256236795762),
(50,40,4624618102400057264875865463710992348332541414098002383386843437967644187936942710484189176644382084478452026166099564865794410420147737762193298645019001792905382139790773600188534350233310422667073769185761573032848387639633948804493918045646609464858263364077668044032849288584013372423032299263992734437999329236865479756453073529615051448303815668647300276650191182049966085484579490743212125472911173652890255474677438218252839008560519338575996042378922832928964570621052786532493628097183427192040013569439820598746909109705106566588344517547466304995184015025557625836029971771808052141),
(49,38,66828305152280822901009686629274203147810541213017805808276605164633550253454149630966386876227471663978033677175572124699604747737124636809634123252075286867420970607352801523177918754011525777968315838005366111983423434536792269032078927818522422295126028011489700953182610077288381383436536150410901593234767837961997659537886664617079555738844796597594947731203660261918173212060287954786382618928901329232195842720544053797757168047250632961187047169851421875536771091899533165064704008175804639871099028807430447384464178953749812471465942297182188),
(48,36,11723156314584174407430995873294840230445873382264202320456582315074982340132189988666112642111961109679329204329241027284448019218056441364413574302965497089741053897429340225027534522541234536781313810571219404004168152482047993937844585104396204671074515650933547844060528652299682300956062006253861739448530473165124482628609759037431825677563524799964997378113547546672060002793543944998633471280498891816729257998121839689316825078878467661036334355944662230547095267411817363598304408107888001185451622215455),
(47,34,25480253785503027174887122886538985521215775151890637825059793977845312524608264612784144691732552248333346648340106369529859874173479117843403254582494067486661683429730278560381900971952341576824737586684241481360477319999657310205839957577764681378492799526733850056477444765817830306763079560154498122162231102711103903706699817646712896132899824125173749496081165861924236951319370560585464672541087438532146965595691835487959335891155145694852775856949415554308184296512),
(46,32,696072466790487998367271079976858799995099217435332365437026957008792240471874371106487985417160959672828724106959716333022162083023060615684949077269951035958814755251470467516084002423248437495305807266085204929211807491443968735924124200693154787644945791677561697866235408429205133487836826608873945293741742793659087783031127892253825722444997590577627878512103458475705378438549889462753932679783294056918550986656045650025730548459),
(45,30,241248591338511756452515901668570361738240235527901814322135100228414766960186982870835248586010717837165696650094795515488574782881988285563131084555769955820043140470292287401354357043998122040856946986796564646112241522352454045521168730332329028648956836133036679046754816525458554636013003734300776000428468975740111642762299599799519070563681791387819148803074032786973575807146575643802263570034),
(44,28,1057348523230022577741995579649306402962725122628842784857723046261596666536517022680218638623996518819001055033687322714032266913701568892690613963536069327234820479981381282308083308873329353631538413701214101155354303459655472844186451198055393185104560293044606203278470486459311177537256949000829329548488050638875092463574855914601844813591472077897588331361585),
(43,26,57124880949706420355596870906174592837192657735494212576964205350788617469016818898595321785201344944559479307575542240942666243695823577645613926269123035068906049961355433583222053655082518392053172284206061923172546881876111187579129604977370290933100164596809007660492377815593252021674104536407879737256392210962885171320979798),
(41,24,4374629243318414797513121545427637874823934716787815312595514927521200248323342016287502334745148223870792540222956222127402032339767289285178474934591597336103821793814624094153701665876989919713795778527132865726999713615067762157302543635937477311794466000742668639597124180633700713036371),
(39,22,67659424491825941125813300589125872540917582289079655092105193125852313746970090593493392035437209108512976545972744523662089300260676521001593296512961897170411505084867667096815796312757774913243545129156460579737668704311645143519341626861847396583202),
(37,20,315783674316360285566669867293118306126710234159271230946871490494432431224548184594418041882358929670843388019864603760196855108437943243959196894687144652435800472034179743763164928892776011473757775738378059822319323),
(35,18,500937559194076156123586151730752132178371555489815955853137731515444982831198815689912684413984986184505346385177809896445628973767980834965250844123989123452966334882263944033051991430),
(32,16,4507327280224503031629730051159941952879392227908747302872518854313176554008442564417408886423358975881262670579085537597051701786011574131192134910351),
(29,14,89510891945373975631148321360523492106394254072170729479013947772565396107477262561661176161364014500438818565079530940),
(26,12,6797041445190094494845183152759571669158145127447161136954171822391440969772171475746775219),
(23,10,954808341563860301204732509995071444509677116421784607704550408152),
(20,8,13349827417866335563621768117494814707798274479),
(16,6,1979032320690943549969658724),
(13,4,75351057740171),
(8,2,42642)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 1 2 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 1 6, by decide +kernel⟩,
    ⟨localTable p0 2 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 1 2 := by
  refine ⟨2, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case512

namespace Case513
private def p0 : Rows := unpackRows [
(45,54,72381844431163720278561763287534815842460314619790308573540941964289652079246833440533662489006130458498273646481149831421064751908018476413423316752895314212838861184495049567167311547717890997946912899289889596398625031017789886604563889067829680611930752239503092373199142155475883036789538225738446593178317998591562586711853942324016584366484939508802310147100381217000904230172867568267191364848776265652639244463136694932067552034127406268956216352021799478658339857024755531954448579153912403484609134795836285379661320127663412494204155597068923578828191226883881854338636198311473772786311012300414428456340643477328985597553058341215959123016323134376718991564407166133662252852719063110392385426116601963397),
(47,52,12192576930737896584027657534136784921965468484961925936205946672879819098666125889012658996864727583214154200504134437556127243613137618827058641185503117136862896476399998888459091974239121753271787216655482012688054278242819402127456848190518538507068346002127780124407334357355763257146388733449538884048288012889669244749755820426882688358561511351988812290282940633599290374951316559250986728161091702151571126149265998359777404122236231078547035539042180021326826412538534245750881852588313085802530888560627714157858751932852605116616705958858695129707056154561646717400776520183246935816897702071452625673413122736205969458066403279049107214154594668363422265181878423010341073671324070178468214687156029017423031646),
(49,50,2033825598659288373692702949745222261157451925285217052206773703434689815232324420388374443040271218519244516380813126036279577817109148215870396072342697698562949393000878040610157733026159940231673959814754590498258197110113454532950101537390883149182954110207472666194096252256010421278256409938496348877641545853646518589392851235787237797305546890347525648080910886463895454702459564153506817835069586089744218932141196224222821327545071847811131193504045726029166111560059559845031148840659454794437691079788073988731122149765545669360631444069876300325502309283060050658886385155037802124777683507240028282443476439857905533848482279727845070026393903766603975275387451991012077689174514961245480972763908264347745947671),
(49,48,5734697219994764756694384930092662257291647851541206407195446828678006717872413274935603270987545338450409890304168099746497560518979254466733290482175995453893045638298603079775254696238167490829621932926468847232894505440258700492795533439313877582792620418394377608886612459506490689511024855222241998359595373998811251947873986784694640772105791971779503619981066768824239054458482868276737270267920418548261611884128464145130196659655474405014947570719519789499030083128094364798265197993276137028794048472734310157091777038816021070094236079429977647048691016572027513975300204398952620148476440795092685136506310374742130229750249803692721255366444493601197851568955119036953747941071392250),
(49,46,1138128112621728967237567545125577591224890828366567761386277323628434044323589184789867756750418447995026246749906666828078316672405818851007349625147056145031598176024894844972822727981786889371270029390513402840617715718764206187542688900903251242816168298817756553471756944014455981555005984887176521234240821243876413269930413324073383315532254479863521463914544464296867915248307136969682755575973538615441585036869715830652246759208971673025291121122752376907531279134570633194806588946739675690185985232677038118197892111178309890123246921984818091001319613318065017747036157557187671854093074998854019669554213770873890478666476414734555851648279584525064042921),
(48,44,3929708227134660696276998035382895988480613502605109034633860962800724264407795086576412805024366680596429138485918200758454622974397033920061850958992666151737503166073411583064913641735481169061601625164064054073653608706179420475654733611735847245838072248574491857674929862527454033147061135101221344051113993855904037306412313099241267407783264926665868032941807421530568449884353101177976270062415124743591039449229637316538565785318774445641131013505457711875583207610921311669325992997816010295696298754756913151270689124747462155045289895931577761110497558285658824860322838751460410151353676856482821245300343305842790),
(49,42,559224782948885401404905542463115505055081406679231790247883024118463250957949332410328792381956871587577343686375758078778648592069317372712723981554171488245257555355288255307749737515351561451670243974023929201132391736778341219784971423224343630071236904882456041434850639022296831047252677408187197624938228334819706813986384034735246060052943333443817093335580973013545387751776624503392171233336164895546516851608842341651695536296622641000371660949424818887060155900182571654447997165027059721790792076429639501753261206076216695896179362130563223808341724327602492379528727679688984377886493520790017943),
(49,40,6062701931426985507906817174405608642623155836482155908733753400845396978516777392871237922427213124465007528072120882878952507190726568995626133619765294121718456991906204727450697352378187614756087988031837896366241646543589542877806718599942167542352531742541443935921512357042204219125943933665337034729409853188857079580038160143211582280673276033209914260063226894988577845377666801080481619424980746287896216129560726482186433892929939757982175350702704825314406431459467512020413338125515391186282451767351208537852363127181814282289197317603517194870173344211207631466457482),
(49,38,47502853474056531996560703511034911245237439870318290905975026755249007291674260300266594671510511375829109804844996198826485554309361266203908771417066071083937355010753894258698250513811156732370245013449162010872953818192907738205706117432766208357032457603413807524298981440065679863400572240432801208645401364271769952368669112950177579699795405971657049327706594860343633400042790620019039578534571682258588831516194474511413289743187360000666287177610104514074690188274487236492188410898451586068766522187361549894552703892671474139392416659449757),
(48,36,7998740982005308956559851280976088354027515808465510186284006358253570908889607420645866049182354007207971879061807766979180798535260508202869327998306727241339849662349689824082814363511075169371378691627785190812359714632977743648177917273612376885125953103914274741928447330520539601869131855018418299060262828339817259708515533135010354117434477129748820399094626609012419896699831354464388421362571501108720792428246767551050404921386704499922039080466155343694847263575468334567049812945279818095802451779172),
(47,34,15567707848408721765860433164558145573880730738038738739107069160524515745245007163144081899623019826890961217725772272904454226237174734291777222710221670381112740513056528327248420971936498443236817171436383142741580151802679882729384489806306729524614113323535834813809856862474473216417694796037130965366639925222615821863988610094817550697710632003604812953206082160768668472404555237804016115882744687972200908719210815849848142687298924834150374486965102299613277885779),
(46,32,316181832766095384783204423725888027342377713438356536597859594299178059718994082092000073931381537183321295994071207124821790858258137945863188047073953527490488831777240479814576087665904093086163867125572283221338882725151484625449599777735723295063128831577133911854901299559489728786585091223450187742572443620050266651241137458426161237439926228570522956034001006084623384774344200990198847269943851822298342802536968353941172001286),
(45,30,35323534175678394490596294352784830609186375226213874941459481550718247299865321861487645592686104396241587523765165483582966065195921864352124840539695986011765363024214360838260379272579305965934798895730463229367072806424420086082599333644886719419493638150656443258037700215855636043099294570097251204020429920564123419771746058393886573276373889715089934544828622874027072573198555807660889534509),
(43,28,3347459537825369371619764774132231986729141125071184010584518059016201632085468564286716321607514204729335221601863140740037292408244576870142135463354844603163573890185842510287859486567817317455053511194068424367926563874615747726957432228725159362563729957536609977253910702003895956033456749474558842804843107969528216976598892170344078233967871483904874),
(42,26,2609990347196698547986308714950396580279599730413209941255936970608146309370779014517111427380647103216155636927596159032657759176570784361997547287035643641911155734116054273770865893095457198321134409385221205419107310906866263962012287389281870359435846053017207080296120707914143783871605684326178683891943765329881256533),
(41,24,17450421716262379901200637421229291489339104142700782171807322708972782895799264619121276510892199317071632503172896874923484426024792680664250177011860444017625673610471825513471041564066150233359425207947266873815151109067267955507427812083179058211234200569145487432490169161915617017654501),
(39,22,640836447834433470602689212757077817498607475834443249791790474314040411609114124108787554640636694031018825202548787692445779190687733565069088626342349689992419533993963873415418971770294252815154842198367921630607536401296624451875109793349410710096020),
(38,20,2470798052178090872872380834360814180998259049972051816249334034639730683423908399353013914856225981101278294506911312413592115817759293154067791798744913055645538443908153634394621046129164273277305463611335477171476258972649),
(35,18,7253239622543277403602910541761547095692194361388032478370004095233355154654118591230972400649009822671753222190102452157770751535111172590342864827593510606331167247881050834097895167320),
(33,16,2377068644747757351430687484781557880489300557313933708733986088817547696142529763143949483510774808163833258794001161234186883695421106946215511318179200703),
(30,14,19743650639775114934525591371022351218307743223431437284822480159571178385302316992990439926930238166873769902942353769652930),
(27,12,517724673915390540253591505611481259150318313634707547023443515009725901123220779108774384395373),
(24,10,42735525596358482832907433649567411384089280449602421960859165475280168),
(21,8,13634338419082987684307962307978492081060314132634),
(17,6,655264239944818709859145637221),
(13,4,1268317982027230),
(8,2,6369)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 1 3 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 1 6, by decide +kernel⟩,
    ⟨localTable p0 3 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 1 3 := by
  refine ⟨2, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case513

namespace Case514
private def p0 : Rows := unpackRows [
(48,53,4110619006541444066523599312364021792693417164505577609862062050125182196535124984086257944044990165607238009413285162910610464596274932430570461370215574815355592565796581027401116194629358613145911729019186734529586354412499510362684259311351690433166102012691248495107436857979405892106396353791881998909625716700303948813046094942361971278348663778833418764554564190822112831731885356248802299511968811223432662068246153733221513570394429304627745144530082545690243684901152805023409907572126705868235943983551515101251449766822186154841612680806850249205754613573838706268436318431630900167703195862004233432584650992351396243114534580492851889923553238889057480771587830138528211211383572602806804215529288937149955487646521653229179898272377080571),
(49,52,135110174432004706552722291767231128393777448288308944504165720819745584073606114416556020902070028031971762893627601989073758632208367056412951664437794632591458981463607490490478621735187986376759733397500052323391901630702744607024530601944861990003810499193477135753872760027192944013947961012846433806095247549830588874074925546607462376965836521751442180178949472502744157240939220746238577296836319869270116964464581284858382184412795556128665128991658369472313157732250205442499161593958712582552127165585391585987356894290053396051617857468381613822997430984402084801282722725094341160857510834008190250429647695184490918527630929814612833971208829966018981479375960249077772215458820460676879352973323537105921379178247363989414832832317786826126),
(50,50,5589186380141443173448047654165602805984950554508655338386956855148855244324418723120574378379339623634990564226975551645075163621257228082028398985428957478025528260131814441545635642640585864541154185513197962886722482134966649458850690352400044276945674045131041411889205458331022106957779720560683169384826937665448641622317848226062560932452330261675000882731886455962158460782496153488125508251033108274565471392457343368901549506957506755132556619950410330023642235710272393714610706899192138791346082223859024289936460988276284698443705692404475784989520576657092343352735654871061888218058918967582032969118264488613506710911317009046032554654329542774216694393856262995701853026467243585085189617429768348382730675586246531226722967),
(50,48,55397232375587078839301486761879426656794918041522491797825883030736628167409331433495120299254101804247259233840903068364818248387578572525569617227852617218936609587807232720285246809884465357408877940430648827595627002993552134314572465556636833115088620045348248807144820822616804450353454300131184042318330943338799042405926463604242086681143223148742217036297539938823234599231722095763392257733470767073246831936534937881383782021439225293261047284952884404307005258796432450800260228463484898725616333047118957861256396281633271330244339065009248358559281808068845545694426819202549728332223161789861646147238004290182106518294262760465437292459280310430008526677682630922630839925982715188146363735900875),
(48,46,272908753475432615707172157330946159558420429853584562077412877286072228565543827554254534705198228990645332320072281856286567335478966197467853752091567444088836804246081031378735919176790717584021179649398165297449155800038118305949680877175178072899865475860958296631457836180019540240923116082928978863099051836286857152711550115240324821321295670516448660203855041737667604729900625302685972304280911933195114780003693399484911428155857293510421730663565190072552140176667779664548840038187442378100488488570137953245635853318880963126340321704931191225337900075380226785407724560611572565042111645157570857243821956351915741309762519584672419335548478),
(51,44,12122976888864790381948485264542615806344170240437836721687901969296167850827381198775454661639428962604073231245017006045673137783297900745800313381667047546815487776909133439516829193696162017521249516204143638546650220857801900028987454699783161116332576962619764802383651393703680296894992701756752801459025940179220033500402995252563957998760571544272864810187366359476088600275851770367027043937972323279957717689181199847520232283906758462478558106123568629018856973441225302149293604160865656038817168049091537525128519106065236142099707289340724082990059595774529292980887382771664249965973293043599957294655417134754944438064785483412303797760845517325643793),
(51,42,8583044866358846658850808592704365841559502880034156941417040451160123889304886728847304883449060965577277648790060607333425037179342591374713911601135290180956209482210984067537644503121817260469629537946621614289247341023936370783229870062268473018090246135590451916648485775764559033317229587892016837199244026206785061552999609876339209372215230585012684466780881152823344252172042495551297940272768580111338897186284291587853091649202684505953020313950360355148110745270235905078548362409478845785815941856957860752632007195331962028726168141682048941894235667407457154799826537088238980549721574283541146655633761887379003139466872),
(51,40,4122527464253645574823730132424028686148362459490951380462607546106802042662946762610774289850938959940534370302585280237870360584746945807118131431954316216586309439639217924893729448155092631477030236157650748717844885184514754318558242789114294676172520730047060955248252073366706668726135169691682229179630776818019235261161038632200351382860228088384226652013818926623431105039021985730041958767634034971909216920222144141631722716077590677801542964620161561632884989764881174579044923318946278111012362818861822612511056768007807200113760404813076273599268327840142377383541733195596621977095631955471),
(51,38,1207488011593368999636945663747284823666144727519483568990004270642990012031050780613202007215546939794820355447141776713802295388277943649012667062595620701405242002748921960402491304723092082200449086680400251503059512998493736335116995253039688035221138430556706529328021124969378996218707439910505963673090324605063683839020846046720542589538525221957914076273454587593936479208472698828203878051639746356711243297504792666881300865221064246954182788259392735048554862355690336641294674803812518507727687764394032317651436151266517570306189064018389971774510585616024418452),
(50,36,3781026803060396020908703662206543914684821836940966466706539099499099873793659720973214943220810059979361788260442934972976599027696675646065523097712424352266484103737693002554166946558297575205761723646459102054275073135046590254114048702628970977829549871402065368484284616795238376532718971738357650382937692150063150322231154693020290544938850127937990475307797757611964974585567935178451146246807140479096016800115319569521896579899125946563824170715078848245790498867978785915968858551753695032476402552378064364929218293906153),
(49,34,582520191639729633725381264813025562187703186982939869242225199556458564221817103890318914698155855883179049681665448406213958933432155985658039515544066018374485184990399317111890997777894324755042785280248609859785926857888310985194586169148860533989204076132056069010435474669279237795916029350912898339330052238317470217111558782306769818460172036233531757031914180547987806807011009544077662693016769899316431429766515464941985450609273569556592905794072230864821500822450228153479467376756),
(48,32,1928119530170895395963514351953856733582754234593650556031957545275786377762324647480748056446719751704079760248417223295271008236842271530095470318370055137952401184517943029103235621825749558444950618929390085821686033345925257865786023280850514042156182937337807787893661401514076500472573930296880272358420175764800780986245518996752322863410651646299291841171298575042702575914168785936564793558180201535107740075535694190269000246609650083638221996337),
(46,30,58596176881372486798135384555349937051726970792713736831066015503515370284581260294400375487690144298719734871308205806705189312875662673853280910782464651895511746060623015393208358952986616802161069664077506992914038851536861160987618867463190689671178515033620408055810527428428252326981389518561051481331444764852409034566655286651121021508827672915611545665015612258560491708884862854675282688591985029256),
(44,28,81265123421441228625399899739837596850961658172678394970875388673031272447642946551907979301714135818200125262728933359309852281991238202729809541357837177167698277982308300942048375395447367295887495722599503479128906534224572585156626579450828554419720605208164345400164172720599514216380606508076296170973416199542597740820254246767128876296623930512433116214219),
(42,26,1143151592255973853506173801390383353039125306966745613815494221844018614741090112943134591274265620421227570163856348628733336691857008032135938943388186066013874803496717316067986985840684858407702480486489273400233558933391036648477905459522076911533099671876623790583301862190532840969325702540753378235160999158038186244),
(39,24,55893093325699716953279335072908170599236421016366431880454161463824634412838115064126311679709450244435142479464060837617781417299443283524801590293031664031860555026779900824831432579233032059345286900259746297567304621145779947112417893255078799750480031308599230880760272939),
(37,22,5755360735827140413435757867290178826241701359235335993433632174783970487060046662878758160405319064409605447137309120478981539645711382170243876881269862273848428212407164524204084956398061612895282807505384065608537624461245960089616147264),
(35,20,538216733473635118129209023784052226447249878679281582039748162737913995705260118350849222717187685042710434985457854599042066188015375794545736121648335602870937302645800305921440148797746073798852884307933),
(33,18,12249127200348937268308737750714351970072231050305311761752683258827804992812367741299654778067179509680080796655368929849686072906410679440529624552043580249170585774253547300),
(31,16,42786761299401557590065482994821600797736779363791918154024114224357958061398544691545988847586240376308979109540645218342785478907349192104017175),
(28,14,27709420962096274554878033660871454595145677741421221482836632479820051349743443291774437280724012834159505369588612),
(25,12,16682731837211071855822340866393043857797027867883166712997644799384872226524046997909048),
(22,10,37490686992535371824875005928165086939188904298200472508856622807),
(18,8,2116812845796718150350072593664590156297082),
(15,6,47302743795173497517103789),
(11,4,6289940866830),
(7,2,9897)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 1 4 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 1 6, by decide +kernel⟩,
    ⟨localTable p0 4 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 1 4 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case514

namespace Case516
private def p0 : Rows := unpackRows [
(49,54,476418619515069516167661185533108598511113443275755232961257552665710982613602783204519951481153536702743210226889880465855690870764803384863529638364294369954197656225054023113861270104716641231101769203237810280025167922962519204968704656536057064635229827467032005273845176414410636334009308539495218642869837899110806365463656366223628248228279453401077163115367448664370196191217171148006277647253811286528816606516285891917629540731497245682846830540239087189365645208260886650071397116750773260892508501308423086889377986178534923643610632954784088249392539338861766851229973941237594220405163564710738700604345712960337193731962682360075236537887643519781667556387333484186724327294210206660790991478082343135331737091381187249746287049353246173382243585408903206575075627980),
(51,52,182944749893805698061647183773562356991556835093243112457444805893816873520614120777702845741539554086556658942246743404472536700914352493830099869038674307046641301037751522946271923600332430842191008954830557388504728078059783021333899261650839234798004675322180448510230900157094323088207206776301144550652118839949554354099144551847838466420768925429100107109423848220306285615548811745338519544812473743684805120763554348963823449788460162748965468733613153992769891240580427195610896303462209834317810628304919044917052714141886736742994525201105008709616023274723372101968522488853046823615071224187746095985800127366086838306672706888358257727934287664000230758804713889211761812210789863268981870987343388638420414069960257507311016232409620343759044111365745660970749446274550),
(51,50,3691946588408336688763131066512433053445889971379788134620278913192454398914630405831537861884126656253485073151370292082000787778703106694668567461676330599487896933929852077550270949378917900097627349684376368170383749689352671416173498444243472477145762752236104308719919054248921961877767588850749042832265088627492987678724444909819169369028792170727405475166586751727765215533456962130179777025139211899627870396389865283715335859826674608833796215434441028292264743505992466967049163794376560349558895342670188783132947666011323179733863679311886758095459346466685198559580811190185832679389742885916324860218675868902771889336408703698083350124676263256574803230643759810616889773344872839973707002529569932730214934524512013936320159296972976489473),
(52,48,2151439531569887789884731304186537058523838770909776836874217974138770304566621344169158911713863814229580498158614861280502778804546613066007842374042548816733962294366057757974777897603609838531747899739263189851239550696809952646299145160360511284499005791866618025056386967170365499433520563206330750776609794277396347162821368246587934781702454229758786165155342708206125684248064397514450157635232291107067499734330372920096708994358643188595987333635603373289662313464115339320468324410785279808375455250852951362996105556724751910131736446535158791133598810379840060887553976603357853263295126259981211779576695922866304365554870898414422141223035116126451343114369977060041300835584470611271025733752600679132005828744140989741166942),
(52,46,1088430937796823807121097348358331787993161275377233213395129798418094411740987859134002569511363154811795302288067525083849251634457678179501241736857332040400785231735612992481397482952704944155474255546407769959015487681241852899677668352054700341971574104894763333124182420713517504378611924747156082950588703801746688591160313019828544720280549476915149244586077979357845186255521944296052347652743492530683670078762798859285744588985788928143077621684304739170516449263485870661738718291747130157879077952955847902530735478624530782248495562658969497746098731433612048967764928933632034708024749801350219477071671947018719655584154835341183616989657051807635308897650360031844343315598182021704438820864949),
(52,44,337537029605035402678796998981310589650641948524936335516347401160024085918546316393825681013942667236127091020732629226057923322616397669370129156147642846158127426008949063656511650896532329778089502368025631096779884625733089378974136642096314314430645926925582426719060085626286878153886223734876979762259838359670949984844007941000278942345730000400568681274833854809550602556509357996592729166956341182484285956829183266943606390444678473492582476436074232305486054851764741529055117575931417500910213059681307052277233670640657839661601862855887405940409705640552321011367637742373037756828684974003220063011748884276431658554017502041995287690546873463967338367023247033470),
(52,42,71225167147562897617570022704544924193511241012931242266877245049786888795631273312093980847889153465104716106892972492610379762143162035663697959278701472502109519167055965235641494111312684949860207647329195567134173781372420751447566318108201687363247398410911363134665256149009591200966756805247362286945691871696893010110088126371440110437917666638453778523454069258209836175617696140324089285675548179409896271211333989566338598934510175310016346199321440216485050129039871274852764023207329979137039418500878855270696915347704087583897575961319605797265299659674105036101337010817137515896718089030154993893623407674735565200047473951988297903),
(51,40,19550395042977641480198664366844205677484214623839901918307375299801746639772725903203841328494847621677251996926979041171132703204454759717887271473366048579446407473908526911112384663251014362180617297287645901925937815078704441664888533152862325174447731056839613551795904131438568730382221484827290901501345868656014321540790668541651485912743162832111227894504319495851416656632825508843984015766887219830233016432061794058061855014950191979579045719806737341692840931097584240333325447762963960604064000141345674264709343659172819451596074453500342902040389320257748650377415645473360397597454734390928),
(50,38,62652575392549212245968309729643056552049356065462549168385202712458439252483745833119670630771528837127581790331679345706955282187213307510663129369445346949074120216740882975780289471674973805957054848140842742160732930275526267451728567828084391867608130119963595372072975011472139963617776281352944854135432480988253459674709318978165585951603592324535590900016763348870926580059721075630608918142860762755568074751880093224536623911349391233686616761166599264906836292480246994661403826455428604457221509014196961029320629828770060616494644459297670643064185229),
(50,36,80883602076046348677252073391982639759019822007898949061778216352266912408604033660974223095984270191826960398370616016709267474544252009308643849536466509319682059417024533613699007878411240235782422437771187072683764899067601198910693033510006955117897043761931515742559565169050513273608609675137632981028463554094403279472314922499118005785322071936930669011069045432642959071501567896963830021791431459036981966436214267953705314851498064669639728600768134858572582600939260665383734587889805006030415417761629993855278946259156048),
(48,34,1033164225055249090905527439108900611599086651772876153455476957699502620050429934446358592914157642376802148942511378434620126181853814454377173729304801976415772968402137197112707713741462135123977278669459393592009752414219344169225840448285683658137008324713585046909223150758763655480644416209691457482248307337003977119618111989139202197791029257894618720791027784026518236183359566380368019242452257892919446957940475979447091168458016888340908360004858133281569479699897361946121),
(47,32,5278850707483738360267661154199074022036572538421586684260389096152748422810705336618216980492074133833820171192866165427458121875240413285342232553207414935928688858922504539667925972136572312184121748003340803909593902127060921223638830011603696392547841042702381592411424237007857373638072962704628037398883930709076826524690909137444855936224352548555802397157835916892661539728119526422639120394916256734428061290875178135511254374439311843914),
(45,30,594980824237353728060569025846217813146658815302710451628101477874455695011140549588958679719705036134769093963388335038366017455381948805619406014293874618467883263435087621968780992214487404654192487495201736548389363169331448578797503724960424178322688197400690408038974250790500604167690042458562375615886361774585548953300575835454157947232358037755603918769746149528165534753354575148556342381697),
(43,28,13860654460089556223208819188603332006297385959946170691494512429920848209659931764373851608176753611913732121700030311545915342400751298323793463806607756244556864596181006323008080021228734989003924381114587012074875241201858047760579474064575363940542036204904843736522669350288868143152173081107487246199863579552336232315673020096533035756818024090671294),
(41,26,78361223351672043900758388547760481912280056510389544795178468845201284844744580734851469529033322948556964941894382763785172431990481846830616937869565635566165939609724501502068234361928349857507841714987873439180018318027986063093166512971174184973552817938898465742140322236839014084715437589161854382288897315031),
(39,24,102307276818651339000970075718234693728910329615735752794577043635858220973114949023044630678238757747840071039461233882400059208598605061294145846030226961920362648636662806447271677059633198093780259938399102075853714197291969466603101884030385455903730919511472014147213749513),
(36,22,6114798321667218356339572170929847650682942984460268947920760924171499889215072227928783004338763872935234355692394905050176681924587019770143157951148920879876185476268443408498224303539623836796405383031425078837254372781133870211642),
(34,20,7392840664468154026028333091860506774748183305798871464861539191264146197152491782730989427828599778334375713065990447743041358289663924202172515886389416427032138788037353699148002068050582247060544241),
(31,18,13445495088441796355257893727196865924922834800126769904706034139939804676802962624473818581646750838440913702473248133268763342816843311146094261505167917936318878924),
(30,16,52982144319223352688577848869991224897622551332444714091834463091532367406356328597504558685035203054845423040345725243246544040975275530272501),
(28,14,227406336518199251576171701322724371571356594174348569264252889025761825307528730898257446599450798838694168338552566),
(25,12,54207083984787425402439360538975574776542380447733894826830607024517340919939183412805557),
(22,10,7777633707307791566285087895123908080613872008599753560349565128),
(19,8,44243100212276953467852831797188385210686207),
(16,6,718313878592566856809841040),
(12,4,111948853703228),
(7,2,9311)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 1 6 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 1 6, by decide +kernel⟩,
    ⟨localTable p0 6 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 1 6 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case516

namespace Case523
private def p0 : Rows := unpackRows [
(45,54,45238652769489250596654582744532625639834585643940024250372253312026731296534166004698961228981658821789285612483181547792950787704997977429016505946023261111171243908085143606238565360728211692669919578312145500570599124141506458474523234538130858663396088030807700350465055352643640269249549590257066363916507942560620532294855154379440746430086105516283799802797380325699738311068340810633571707438684358795442772308860884083329653099029488926288513457955970058762834321386569557614766144825747846879280355715747724263200231406920351782087155193077531855413244272635355985370722011053060487619746672980842949314314858597444853412673378597240404967234975414342756227445225954705306838855440241973618890878350196278760),
(47,52,14379087687313962414014061606997134707982580138307302535005200833257545592473883693531297588459360006872858812883749608049799484657807401303150749889180225796096241423761086936523029968101345344203592688777280497648631070698313675899149930339370371761245342729364079284612579473872814171535253799892349357032587115626646082192128292559794611117728226793636400807787739732859531738827778890781923700897967060982853519625097237039060622913249850891011118879623139683155620660700698082305889262397349569162898213997072062266971086153690684788204471274788179145287636886753149894053241813535465365765623945107422467708140617276240294618020975789353911905798772839722169996981473212027007135223008668735433965426974239186444812225),
(49,50,4084846807336356168108418916460082872248859728003260180106446147808833116853948284552403770046169831747738909378003320917215609330606796392048547739357530881919293306807803266199005992936108324235972757284833578442149664164820401935367424530346973261832432628087559389302750433214039058717754893985393623040440557144337618394021086161454402189917044401687313938050326502045319350238845918730454952224744991583999726605537029800597472054895764703802087382564939130133439694640414831693617364737041759419471462640236665103374295371470778319638180932572328876713071545418686118132186098997973765090872095644649142072380031029162089839482538134762956116625176876926156324538740356781035009742671616832633179444584375103798386956098),
(49,48,108448456856506440855157891722901817110281334407357829004963307376248637962199917246650447424919811054818534886823157974776525689246744208950529294669282062545619111212766618817532440598484522383087908193629797078422664524894970773072310734366935438200826570510400313351422795561277444917591121177831485028735604135807286272844995903045102854621148082201072565847580109628977420781783646275375916855807434617742287731544324845460209404188955471405847560514364145092500347493420326392810370118462416940008069390959600245478237339496861321434274654191389023727405124708599272924931436784980378925709737004104244453996145105086695564608921893322257686399015427855540546109241043424741861214138330592475),
(50,46,60863008719017214359806792298022068723415410983306397906994134131424765177488593688716150431473400920598400926225111600435805136514839685626646593559233519548492650816802226161441228260769684970549261101015639234141859077099078540645276852547715250625855245427365092020135057921509722677587637616830169398733696627909961980044010970028919947633944669844959398581293875178369895052024883465838523320448109113127494048190397622146122148517851508796891412721553061738248020495475929463844085876909678218916458904646698700119511692626894316254261019010619129490729742394692212118222022763705224488451790120164165635125859872641833248138378434828436508678282791239520430194710316262177422),
(51,44,1255000930056484986894310693183901500698047501041213197795774721775222941080749030533570852965794159323633142029874333168406862252507562601901998505005644374731685404171456788076681852380031668025392469520066300790724112213256180109544631056751843647712856762703002512662214005057731687524669273649661717139031855967186680939908739212217236381588822311585066511999780138877532121941776495746077016354911339148211956093513161044486180322728258959843546713700134611930434538387518018323029010238707207834319373081931339309387453873747281380890514535345829745336131516202810601933504548038641369994248531789302730247179360347991106845412492342219555788543575760181714835),
(52,42,204916499259961769670496911555319557742659981694048814320545261492607368882919566051949874141893041719362908173506402642158462560242135004294837191011046238828630203564402847421278259649162989688264526077832564247954805885841555759370164586701682907044074823356185830190584608276397331135909963800666145966745113166452816287612718150519819004728037010516924423442227638668801303175409941069265793779003378560391107026909415741174630659502208060298315600038482841929199580223711877455996372428875086965560398640101392655967689322650747729635114553773258226853089205073442323519448503366947408110243968689721847285250967757946320359649493168681875336),
(52,40,359300690226365436628518584592669436903808612714556550949347242508287614784716018154398466005989593761866557091038786222026355967454993609107194666724320312567872834386341998393345771288724957359362925902813438328175269706627107287005542650460192648828550853223139935324131768829064617082037739095045206965439469408671159901535678278437261043150201267268277463948184389797848546361780961926521081107138727053461593012284172018812529741720189058790948778532640964481738368481448396199810232774059893561108801248027327336652790571293638630650958322855817723529885308032964835876313979539140974087039570850977490368762683),
(52,38,103982274874287749605921823371277857768673561970443388169376011664503736408886276026210154153017445137452308646285188805637119231232117273018261628528306450851329938527199111870502832715869775014005744884115671953182733582270478936922183967605000690300200702417025764489150700192949004236524599566624145011041736977381910646438341317396936478569550841956159441357012961953094712061266614763507809333780269968839661922186969596669945605520306376180210941595484879611221414769760530473465789439628468528013984036631842304499436378797536126860497272711800409361673957944938708034751111017870),
(52,36,17122658100580992873913196915688631744843873538912571928493221562330641318493085273165973525622803559563848905196794767990364569523737025740246227980358915277974884822507306710760324060181289097416838162234965238744895807126340650406907708637295232147201954661092185777186041400836061080834669250555003528727967513841667938603248448674418606324766927293726904351145943285298884553075788222517997229114314376512701176043521563728040336199559448330862217689025301163763890214618117592082978895980351201954648887407297310010966598329158836960659487787657673069),
(51,34,227840419914332534326735924735005019046762883328082752103740201291744432362396752126726257369016759980766552190291144912502740757600232846137986339175031909138720353751332459022407200409712323813874090716852142918266187754190770804311505424407429090858677380064494719625995707431744128880824484599607188256193855794528551359653056306667194521598653818862351299091202521690999262200697087429785890934511314245782601758122841568780952847333780088919410475989296135844172486416812332010155017645840154745501804863044102),
(50,32,35862524794668327142871314019702771654000539825197812386831385287103270033246736579501506141840936678078612129309240188484115787270762283609746419381682257011438047567960596864492052000045781614562007785942909672850837946107604844724466758297010533652673750638501703451782758346689804856695115993737070540292706705563828467717948862202424671524763677135074741712601354092920286849006525629110380569510693811629501837115457772502613801577524698514914271786270537057716495159985),
(49,30,68897010368012867505186176486460100183784674761350589566387982768778389708904071514714651543934485034531119939203157228525594255814088527423301922837663563135663136677037094618102646161120496696462170185722416485509787900944348524229868620101756939918976012366244089911400561145011300369752225936866841757862602820135789959370225841322843716785483013441841746890110070065463758241608855948061366680400855592397098053376235800877983248247),
(48,28,1651351814777314181435520541261214787578207473291353116054396706289729502722820487554031881952822882082145533733900015524427915641112586436136873247393986455556742322738828825088293566282026372846474518877693512626591775532739523343983350518641765691461210737341716882135249254508663930769435984248118456138115690443891379765987216034885685090561460738113812000962166415289092911887574746489472014928),
(46,26,15029384638851641296859610608378021566781532810814397916988393794907122257079713789881983144502850296448829783498693102711021658315778717086167170154867183702703811812140835735356655459668699714369393280893588741740730047224330506257289369380088559955287968504617052167782339258660951664605840966415046365332090022654510522267630935226252293074939054820879),
(45,24,239264656004778314463184627771916445500337880379857696658757706212699496347490576390387136768652373402231088921937402673212276509843636660741773985311265697243710184031892864671526113146159067488599546764716852098979427401578411593186078701294414027406979310164458830750488079408348280393341719399289977180605434549591418),
(43,22,24147806575290413226900497143284814816020188180470053995799779239599885521478623007451409755173794886662537487138999637497916721199009630495849669295189690882406723767916689740249320483035034877318729064213418332821755496056687206640930326366023833278455824674229565905291979820817),
(40,20,994413945901074093553940421615531534208814300391900917566435872670589610110540416995575010756924520880498156029518555357942141075370472605654070574537816088827025047852553758194159123803500353267063695007490095514804149047461195597003058),
(38,18,17904964014690153736654566440343212113963872587952964385443699240086620602124282680639329421919649550537081063667781788260372546887401268731506001921804635417363287853745703229743906763385244052709356481),
(35,16,1879867065449765927623058863772644232377743021841966352555131347043431579152781852442280830515497051547202717865987792775630625047981397079616974243863807107759474300),
(32,14,445953730293365408289613435372371975792677870520760648982425238584941585031491910015789370704296969911814972477958218745961733646773),
(29,12,343804201814410536250198301246284931027166879371985671006783990964393234684561790221994920502273220714),
(26,10,9427261236419693698698823927784131199462473317000530828043475130169836227839),
(22,8,2522278797710767553867026418175505096404140312314140),
(18,6,28558241413550449617315060952153),
(14,4,21005724346660326),
(10,2,548355)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 2 3 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 2 6, by decide +kernel⟩,
    ⟨localTable p0 3 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 2 3 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case523

namespace Case524
private def p0 : Rows := unpackRows [
(48,54,290912006410177732855411637670315036341252449250652011140981170926026182744733473446752237270223245366280651184274627578672676979339525728737153089779571555927667236788434241418344021348456664224458426342586196032127551268209237114308445803286879029978426470276964806566393023233295614681489633840652529462160004493930853697527785839201376333016101416103336254767532717946860959307931152191373941639366755614092560802325913748966947456640451615079931327583221049506373998970667791560531500110510685316045756756765813493975289019762773911891433743661141964675123365206791333276056557979204982686606690480985487500221785121360606539873734115869267642820555598897098381900985453961442654568974343823806094268300178608592217347504032585668563542010317719881396395047167476),
(49,52,166303900378762237480748749615547397470676871210659130647984613072468671439776614012391737841287012552175532511325663149457857911200442789535960548174604968839272848275852637005373151496246874857432270479687643426649719214733973600964860458614457445473385598996744690620150603240267360060713132366682707900747466769266538291696027088444281195536392219183740763885442178611026595543475775887647660873868268446802882987539279091442571194866422892909680895869909559672063281249814089093200887656166547886853532483303008721906558170012192296868432068810694090249838636662910131510009186544185158760309744552578753231952582818693180104901677794175515738048124329137451981303332583795057897546189797090842221590044531428519659696048124166896977674279286411017547),
(51,50,425813150574358802609111178875254875987366581204429618265468174993552036654266725725062831819357570428774147053190480590410220608188532738690775746347674100268279509253087873426759419336564414396300483147696601616811999354745650216947710785543350846144894891990683013877020139958657248234198955447476412556948635532615353980149863264024139174250532613970701176905071621513256424248255565325770828120625303287085586449301431570820937425421800249824019428020040680799670277347819456873565124050491317061586201236079837121432035653677244333159375464772733405131008958964178865921766943760771155439679920867578424667834054804844853056348078364198984196674246056309676946329231137288290631495443840960744206826596132655846778030548843182213420741580881544608104),
(52,48,305773374718346385074890987518579695439064050326353228339602075642868879815659069723702238368032838948283996554418455247672490069907299345617617931889132285122115947616684399399030630261326231955346742453191307201989558683786506769846769674815240614691291950838306356234493013120688532807560605436699163340934703816235577043412653051948147677047394517020504650922423325455372959486326090618595926942148488488064231247116663263140783837500446039058106310616212484948468822086700286346390920756850330622344080689535975964439587166906573177316806257543033183612689552295305429607440455886048459751840371083032339125420548052711009450615352716202712780220253088674928302759374373035112678357321639201946072865225810153664123799021777402410566379),
(53,46,7392348724022539512945096110766896809923942242692768568517310718113073270922835261109987377857798629563550990152761013992888609750106030473558936344191070627107305462634183957862016002506816535074354698616793498073143884747859171486516609614182829137968343364335108348165591851684099976109067824829991647563315738588728060168731775022671704721734960623568453745000992088527357531117998593202277767154563950804150152309857934999827399523642176087675134119152945629925901565249739359365843811559677818546922579553307226158324440900617556701799341004745417217372673254044836418894270580324765538197760163113077823430418020476283173206593292144146730597083694933622880037836327519452776463614419754016424021033941662499936787086),
(54,44,6474660917745614485878655339301913558418656565105999626152814564224388178755812213854320756952675912744406532954875866487741060368570324790764669464526294051392243789433942382537055625668825015153225991556374180771572171101442103397106210347305341945508345140684174366184648879765493035030652115252503624147554334128350902137868920775461617817409817620869198904149354376811516815794546866964880103913089436900618745325173836942547610477357396124443214175429770233388826560572156837892789446974936857953480354215917917546619709204427211338267384457120315629559598531475944636403291966734189406855038033432858884713331055474619358779209249878971415634417931120974969814315610566789195816546453632086994205037),
(54,42,114625679735435571100541483689640595862796079490134295027353109176229144434199040241137870270916956464597262929038727183813961131356533079315338299983704143926905398707076897814473044220317466641273525643476583386484786219970204626189901406062874575963640865028852782134614623304310945433013880423509813739381429737600480922422562542487607976934465811141838479540872066312727744148415770412044654465293336676121230147401858646637365603521659314961458909018204845665944285292389460522629753942271455113129170002680953707257890081591527253269260950402294449764182622532343682463155929211078968022451440479975792661812474879769939607712231705834261471651465202277642656207782060),
(54,40,1466855556160830598582274777754513019123849786346480134832580543809706370016433259649665253742788188497219026902904481162117186428614174015605961704172722372464783037028490377128338119195022402340156662569028427335989562331062236258289774610339232391200046706849629731117903929591956805393417597585140592928803468597563214385401296720500973010468770350621050323497123720448595802597142711024425936640036203109204094464787270601927281364914382620736155238687434968660464093421400275213152280162833981651687846602828267202935207983581055450567282277619998887874839031735581362553112591543309506834364591342066830212792264731942161799633730993376),
(53,38,99904995840478330854307889206363120486627305356602292551207840643675377706038906106658893119281961570592062786840573866144789795544936971252460855696698627910950405167922162180308149838539343919610661840389666784538512914094914783547398601182265576951418027152381378470259966109749140795141629914170269753518876227772048906056162425601614740667250217324949358265590583180515263899285811138642540424582557295324431169169397657104994033623363735398303471854404222275043628648448297523278426271995214900219334638981882680978857296505953713940173871032377887151921194439420906227430116694322794775629339),
(53,36,2772922538804233819151545160428625492923074515469576461926592729255281472896980285152237189021654810059621342054062600898161066602934057063243941635190255626708019119065197960177584954706829612764492520171510180096537146411953984703937771413747637316347101729826018294014452404381984810485942315950162873672387934860746143245202213092947772749670300139844906083924785991815442065396751349939954806743569488946646760032786163711982787830771646043773011281222248321584289404238023311860021400736050597855942270639881575266654028231706513224161775082798120688229694717106),
(52,34,6674504025138162092435167527652023997485833855096110042600604972763883042947934466214606596874981924108213349838541260698635582125642663832935442409763571718942362820161627036090196270749463559292231677233254754483168625900451634820963627638839829464363867301237176689568033854390188539834251011961569650340402702550679141696293425419419985247977593931246489487396330606748104955088263306277690996620259358769215885061622450541598933643647040198499476408085206765908700138489916190916728997273299861569179666843416343794802097),
(51,32,189984581237716150722226528833055694044577777497504956595168383984230373895736309573544432862011698319651141738558051240222710421069777714778029304081377823301842886912563379783771015692420125226763791071936389559071310859214947277055679764269268948100793622324736445373366164735913139419483982605065676656509490890443970227475722574125300533267240329426525890035202458114113984593075285767839320668901311630891629373517186648080643487045985837882350979569142675817806778898189258435200),
(49,30,116206478841723467042254829090121009947492426430854122482705779955772260263081117279893265168059781842635418285854765707157116911132829233007871213308079911632729369938145511305896744341036625981722061403057828306723048982827287025533952146978639482293679027896076287744395103324740895979431128317195159470775423011698490363825719580470777803345131058580846541350555506262586993096731880422341653281619400796933850463004989326454301846852),
(47,28,12380330826135226291203883950933129626945834450400547736954431931947672963961411975120359789966722678187973744515001744332858513453849132560129755898042488424941528077926174724772513517570156573023390015412357218665587115796877357215422387887579411755295316737090822599225174253552617930543353257640967182516838889274422433568862669643973979640817828411317719746558542045976128246393087715533),
(46,26,6369314169190325086910343455062600735002992702658233906746792671022060037025783750742985486206262300769248196354002205544487541467772344918965069120063056956803124057399351552586793060334724918173295448688136461268428921879024651874761567026384656521763260621705064469002914654158387703865900922449676054707874991826490555200624570353705015754403069152686),
(43,24,138953408835369204109290081717900855645152462884178572050257953191321839189452376591515532992949458448161668131104430209243242665459777257737823709998468527187996688803099212338786455711355541435820650633068195053710355709899497212822283142138366826976510851924701535796032876899067633908931179014491552333),
(41,22,2136695505772425305728765045586931569591572132512112024073794898502719851835720878744239158999799299345672337886754745007725746378877327537584280737005455408973330797396692019897378431899387041007271439359209297915730147356442662007002102837271590953423449029780090764),
(38,20,2398354372237200024666243462335211255765180665553500813994110799674719259843374276365141036092870908019041242026247305673738567480332811201297202944924031905809000792939628730819223422160265213338774769710810283748942000418063),
(35,18,7295310005134271972314409463550383632032854754747196010972055718283445083636334570326046427482709195567402149819815482205030072222397050652291771267193940684095597164150778772901594872358),
(33,16,2189828860958380262832529108646066305539063252237840683633029640191769512850354735396824169292362175664199878235025501802762944868104386347424233257760996185),
(30,14,15587549728845958609731881994401701873483810336763445744928652662709346417622165154197251897381750569488626003253844805337304),
(27,12,345819206992862260107503545476095910665693367795412516894259990844206965098552664539659957572807),
(24,10,21580811081246742316696118440884617953972910605042672804689159093025126),
(21,8,2761910722368945142055287223673436527841956157979),
(17,6,144887157771837349641008978881),
(13,4,186397185910606),
(8,2,5535)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 2 4 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 2 6, by decide +kernel⟩,
    ⟨localTable p0 4 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 2 4 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case524

namespace Case526
private def p0 : Rows := unpackRows [
(47,54,19819055924381657170938111620184767759608292475052698160788480805516607428045862189527412074154026966797440114836928198018124729771915517253744243894227517327756236907766082563470450646016645204936738228929006004999617515156918857744167331750743083637358545157958113107614240738107209465639496310251535742884670145079671562733901247809704462179546720196419351409705845548485513566547109938633942527891307261050809538640553562702347531194698873904913393081818582821320995395872724125232167419328084881311364881340242198948561190641626376534486368262823601606799688652906906400655677163075773798727130874784611283382264285017625986579774766343458527937964395783228117911838578873163413153659328594310657119876644817158782127747921627666681510547051128075),
(49,52,115567117212360001927342739886661436358936438758751509160319452139133980011480682854282325839250584911177558090743625473100405106290170869241502831891893453210095202764019339245918694856222579238560963476455350294834033820353173586030347813819529448671329392313243673782634120450472498203993566214871499896342732423144261904358861696022746035071439981782548345080634863721403533508363668304281506565559441112785290973529036598118827769003778967137215302321589503952547476991853024586788371715619363139653939348350302143965190053847836279784239264282185936398008251624747362625782839843222874806585803211658654290351104038243587995118910883813738156482617394866168297493397635974995787533639934273757146088030511934743527995009965387397972262814800080851890),
(50,50,4798074834457223396036004331808894677117757288321019180845738190091777510167929818537901034055935283755987658731966172754453080028565407693390682821412823545735935525622335011132213655029472831994820854647259289109201767550574011186683811068847824694414113277656693351011196078581667534167712587736996701135187039345753416028445255365612914318482611990165136378459599246641488927702355194709617332909886921021035483072247075683881669716735185337534285511667293651069237163265219581074154096560354768675550634855146040294611476465323748144881675084609157489718039751701422980452713062697524925502877130343131206496525109428222860930172827103389492225853566666514794669746182662464835915244999334761646924090700312037286712072169965155545364433),
(50,48,45489417997760755626233817173231761630264981480244888933346680593938549511475413655186754528454896275807313069034486816276135815962181417492476865109436864070432396418564104342263532862590771250997620285759629783907044513051837259977417325152299094598277341509386268414850928406094127334959768984800520496054711242627233451560981615694473944997103610418832876011933715943500524094179294738716591571983873888335750620523713756242646631961815201348858258143818142462896769157330013412013628923878239806357059558000691158726394321644887977897233519286503583328863927087091724510814402583096841986707129573083199863920132996903178430636261394420859694872686203881375215344865199982099578833656978256829188649339415620),
(49,46,8427845315873191761445025795736445355470939454465468868245975485505224628447994004629479518690873193043307387144102418243611199332096258762551829013404684497223782876663425118927894705776161793138939008386120479214465612549917161760462828951902041792134817779630094879272886567769819434602903520919560084447975356247161095506576375745083732927910925670050244056985623978439457423296639135458990090197965268927811659538250616009767106347218214804280712713230339826552934848484850799453075370239560928843714273923167849510243527846193224064306832146942535439042865650978035827829509696925221858609832511491525521039265836048389981948591615851541990934278496845855811168773),
(49,44,150059295849699549026749466557410971967413815676255790939394287888688956969462431670796237550889976228149625284064519338293822867810951558315123806214868661011928319606273575015815283962401251111528612111187926953821994674839455419418758587081333464040770919167604268769092729774930596406807275796410085357050553513458047965607655899646047181579886212990451138001838360774852903933663178894713382470746479381120806897150631080640737423849693482254102019772774190133556048354300492324760711946153475150013118088631427580810626451892444093341363962488382225789789161396925076202493782053583633885457858759158683158904047335349013208249895339812),
(50,42,4124441353544018178787887368369265766688657178507099837623172401869713257038001820570849787356386548497171855130205360282862530020855716012879232651001562967268522418843045634988037740473988273168894554765604010467127360411058330893988067782129195514456799981661888586912502051620077484258486783758537557838196902850805671818516587009058738561134203091148487236568224018032993193039934666896272698598045430805303145426662811577191418473755202654535819054827182491872631275291424194971666453140390434487991564461202228764077529749594740908124390963034096498987811100477459084344397848099613066522998569834523612746537823302881),
(50,40,9461223529282432549731860155897579957237216734076805198242926304210416806278615227649274979089566810417555628280460161488245701836455409624792667993902495111077694584335290757974081534701038327963202557591180156047298004381009915237154054405766243461818982677984947634583069206645468892161070478251481731110185078753812343913026427910325912430432976279204789661239671629537466204693062851724921511237596011158277786750591735234821777853749598301013005997899880423351846774879472465281132320017070028086937956501299229998539419874717652228812258504677795013013069443276404328207851765496861825870),
(50,38,16236204597809034830873865626593493251232209976341336921268275554635015219620054329085730739509659635759712030942252868996678864447579170566002672170931686749492782583846745039210171693293314212121477640330181162471951855333016611224504223875869857026251816651888733025964053551443618935765080954419538603844481253638766822116277441814004484905146963193710694963004075529278411602837106365396411463513264183699420835211198381987692115984720419856970885465397753087240457133124495617415896667657512847786164120313124998412685491502555974910050328104293945441164024021),
(49,36,592865520966612585928111802584295918894417905314612119022424083932966426356941464892089802818417018324768355719543749960603491118880143253080642627385719589909047049104135145278577899128628383400566330880999968274807768169824305925069797230261661740056558193642186436842172567341155226443301781024789518596668776364610228126491192043729423457568132759880187719924742573085181767945482812462880111783200239933323910337969452113212206536086636163116997659840948443556818228672905447794687793655390416337592135501837369998139594),
(48,34,239526364742564467419952795300517397400455665674941299959365337251752978922484843203514058958965507121851015314615643182560702757855849416390810386264448298558728116594900784396930734409107746190707919765654450410710961696726147044879909953332618294240045939953639954535124916257238908006662396375208433923381583416916952665829405180091977708812280762241252871334901963702439509965505059394408203138519771903840608810645609681316861556386151700803049256991876765599858941041273724572789),
(47,32,1015779397280356494684740452701459873793164635954719313061289549979963636226466340818962493912481361000241118181338270613046934304721236776576879773758302992649529340355698604214823694675228124978609102772910975182585327999408172074257290877022114223295962156161524988246142018346368611373124811069391670482244054437176764908183141591267190299861497088558334908198672442752690004003786300711719985653704171363393943831000959932253774291082256108090),
(45,30,106903275452985612213804191286872883407633177112127728997850104622851894767829267237135452191915837430129178437097188605159525035987712956673431878358431835794171283215564648487136077345513729473037293571370710166287471893358431424278067639058244064413674479338606060405055287080647831756255870667953453207716213102171610266170291608742398574698555810462044050986510990439667840551775003156263858449389),
(43,28,6040023962058465078720661057434004017351544128879503238063680253401559091913043524999334040333305247207250929973768089762447593396240101942436498447594092904919226378204864737292156874603121266616921265912013603368816141788239757409528134403321413734977067002674250332231518264561020308922030261039226892741497251458367122215557899562748145637315807119308726),
(42,26,3610142058449643570741836149611619963957847300450965960452905967707188192525331336744549673386104049142350794715846656035272471194773570512242666803572685334086861214968601454619480760480005640180979919041451616605145527768504059110720666858785359303285493939347751100607607814157795809228726182080155944753354224571975713603),
(40,24,2625403269253192731167052607293205424367191507217321852565715538569675736898619343581778064145818066202239583679659190683984268877838625865995440495451858744592004136895979236099652383803748449076167048871585813069851517002223634753017751494862246617914619071734816875438826470280827948),
(39,22,613262420308194099621299030160589866626424856482629354551657498765449354679220246724137661494879598799679803547299165895223365231614875975348122175838120594207028390448934738740534847328713966152233237503302101306739556251108353633207486984586831396630169),
(37,20,2449104252918562851143136959364530353062320537029626830545899535220996206390345205984238163157914173729588933419280119514552099264045544847841971818413935421080709936796909132305166975336715216274722240944606496528840992),
(35,18,865623959439165341621857950319556875657964452069049415015027765585946706509982215908210960326379882491575889486085596599388377691552347426439408102852870180734296212325929523332778554015),
(32,16,5932789473447477754114117642430958320163914648053667551495563776604794773657084133725812022031977006800961690461509101534969511065188289599313406415968),
(29,14,161640266445892357372255837123348726561295078474864064254592653227082478581304499857788821591852464549112549172827231405),
(26,12,13268585511619758707310682255875527292737711920226203237038475554420787075544225195510554948),
(23,10,28557120467122626294814216281409771068121632030789047357049048338025),
(20,8,49329269672245508563562048539950480983760073262),
(16,6,234918741131127302756542225),
(13,4,852260777775264),
(9,2,164539)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 2 6 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 2 6, by decide +kernel⟩,
    ⟨localTable p0 6 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 2 6 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case526

namespace Case534
private def p0 : Rows := unpackRows [
(45,53,104918003273400832997768796113346126105617099550129814086528225973440849991607264424448314455395773975693738242428135618958112815066141276863726927123705850413146665159247020406626766789074507169006602493507141846205352268526482293393361797073083341165137288613805489526853976770915862764995005067154951876018563311920892755181401594530869099051584486814108789048864975251981775696183479707905723631398238332791818638469604692262196672531886468831756803700301370980225696088527202777669751635003509201206217207754888742406846002325958501814694167283418825107582589287577361311689031420413723158079678156867740344910372530483048329403263139091387527388026487961392053145575752826294061801415086190105635190723),
(49,52,581593866296309262548646239065751073908288201684708675187355113063424256161133103831679165223978224477655989437470276990497545393453810196461953850697013435706733497187428914653461542226246124038987637171558683641330609256311127882762655195874612226193408929532450958928148018679117272797109579221590820437124387440016358857154968843358048848296016213251778846706208387658790951055419014117170242767179839695243112848626382085908954100275428859920091178982173231175716495077434924369972837989628406780173005612499820954665083317753173806088933947429927708150292272204952257521305760729539617565277997772499970079173057839214103069784308491596072237921982068753442643354342053902137530026065558984688261541484404389074567451294677210865007031732378472267622),
(51,50,4963560705767565442232743166588352154273970057856052241911115348075995008795895318810752770355902821071671734982281358348473244886373828303601982959651273314362960978350408248050062231515735455081299535190521313503577291850778198883189500587900505523751397439240985566842081973321967705153973893336823206352033730107699602130548136707098797069607952707938129056145620960913719067263174859230023410811308842559449901314697083433750398897141466388947216680714920033435941970748496229027299926031848286521305339746401183526278389503395472430606474423038428615105858649352580719210780374916747333053338142975093128565383430068442337981406767669658933116132056610352611818114730413045130103044997075094453796335746978363099645731265121121448912376205330042730507),
(52,48,198320315223451782468408632328037493804092607389205988021906204017183991214500608812012775363344440475353510528564950678823339803535462720784172377068915364262491828759122771519540037410275954711121589853854758835184332408177332497936165515160536478188641376499099268584478482475116881782922078806872444362359883441713623037568147479496464080663071388785911669115870408625106542898377527872074212575456992289200532390785012206597489071581094165852024599584329798314903584679995142081615294386516450120880255874393994840155703224725029633444873587539537770229052251707044052940811015945619564081566112560705786411201845594687568800481877509851166902123943807095053966923538908284579707120640012301807476058168284412053482027142517845530443086),
(53,46,12152866441336817309388681592478823994528566608008891471658682196042311805383316077299790511059369596785920589702557055684231654685881797655969508097444506601379860043541346277605682289759794217852269788110269878762590582246671604465789484887648265395387314459673752634494203435219218360042834372365095824380347767894212412422423154546562099015039971764140099383870353858371890516267190238744221103656027819756740704144240392166336193173183740149326053422459140952140202882852251043658684916118134847929385593010429406069434625445924519228858776100566479909436287785237026672577526767200926015239380101171419795817873891659748345524544259987568477271279654305317638081205083575803428962482192488391393429595404280392167930511),
(53,44,845508333704074016166474025515389844740595574252153566438616579575769155558995076318081914391412608452227377617811170776823104686105560864954466274177268475964782735518603160520332389046735515363361285691458967956858632075223372334775459748485965621277459453669460681099110878369954296412880585885423285464517359897054598273866462410608910762729711194527558013215832137687196692690236185083805945873295645280521584488045837089724893973152051578033107947796456975426155388175879419866481399051456477867873039614728354702964305834894196932349998638576412328983532303937110025198529705037650937943665620610199493047206039749020909387489944450674205491009479037760921239998576615791377576085088730),
(53,42,25925383577485270026316724143777359086721675433244656684462282253186845545722177467915879636512352377868195112218690580707807374006983464365436722426914834305190229241453892139637251498171715330029824876000333996388516426295448452826529872288940560855762908203211851678063905918729963731658118696849284061384929672809916481894783320718328371914954607878528450581473822308347487572509038107303761084361901571827637333035245628710210467459465259174982124625463955167743217611080490183094407322116973024352901103921081492092278327002541228254629035063515400084815240363150785000998709331761629674180543494367176814007574001970911445861567769829049863517925606467381),
(52,40,90326003615013096878960928997508392178692760126819453466661417136222152445932920093701196546240071552910449393759818266069744491413148722999176956580756669766852514851431442204897593003979564245716304416643440119628505937656427129945748067468157858747553741017477872741328611572132297183549020758720084195738973061291716717615341106955550463160085224805748410178043419441930066341234080824053714152202637011271674788824884164655598244201693725088258964167351191580754699020535342164709461048687505411039131173794596612569962828244649882062538060637763014379631654551826449815455232682505389633099404081532204522436660),
(52,38,273009399672517618223194697644705937244806703937114762033868147816659561693689792889914802745411331937514678942370268260517537509477938758059204492050083641445101180452688028817902242363551705777634616605856774273039962055879592565554179257374889742476452291966889150816459215764827074565578103847524032636945226383418814048288915870165602876771761176165168610872227717819543981502424756920362042958387817510012559166002658949265653648683544918402750276179234971265865363035674916713663202121235920464548277391866809061112891997193143287423565876677063515890281784443460859671028263988649),
(51,36,1402969421057909335008290785365696471511215785958906341075432887221813578781660871469553365963940375684698460235292859457627590036344333084818732514949932649160170478282362229728162381231354622237825363079826605217506591460883589526652830324464426680858935370372694317647446124377109300037242410384665299974686863377412003827585622591183117812488195256292112430229824574169186523849167736896835951622885407880954675783236518440604150071902460397148659063390656664106851589646711388441839833550084007331366081541838207589106586414168073048197540149),
(49,34,7611363716194553242224153585919682624654015642115601562117181687149534809135477748429157481960690957591217204584749627223357205505629178337950104752482752119375772786712181690001704845921374790969673591545384180933924488306954563288437001108631350003044704513432561427376036640550804823243960888223403630863748616107773761312963486541653508176063949401942532141658498964279696112040926509162565015912908674532586924857157074490620255792209597614302662583363413069266449324949549989308938760478276),
(47,32,7285803933761461439753134439200181440533638459199227589312667846607706120719212303729881675002955842530146074394855077782537273191010381953398106384611904790506563453118629747848541066078455131830204127139662904598142756401363397971124349500108740948338421139950234509108710725666069565381806904490138076712699915278546772272370858190683610936409852273498777014527873170614756224692632766288263491305814852318713630998386148276457020435927557828144),
(45,30,1386727355714247577223447308888621781304528676963286818028504406845551602537655922337475313843672518277240643265977415683288004896161330573906903521058868731175184673295077521670000797730577635566996077066356172784646404774482531904230082320443353861731203863848297372897678362778070172912967683456538900071189215921422838549898295443994399691327981021849522322842007898317124792887526277058278951209239),
(44,28,7909451620664478626074497662282987722183464567155384437929805603609557133767765833382485326509183884769586012140135366976704921507590573251417594442544916633381069383243767920560487145485746284149390141901469523020130789814882647004022856440176463316386439845249703201894221202371781294287162426015272215246024531029288085168953910448244516452007253014301982056402986),
(43,26,665164341553750083913368972228966956230628659813256573773899807988854282482191508512803200287860430540763186833281871940101198238305817200204229705575707697911794182396032500522265381293377196279453450036600662035466572784408939796025061683289680155231365926756569658048962367818259331735229005697544357789940566575024020779014176809),
(42,24,783090813411346372129876753692923549658193420610597955021295678189629591073634450252369913734423052898542910680619912643894340008112579267988707198281466806901564640252534164743590649188471578602935141530122205207175456614890556003769641454673214810197197277868407454521580093745564114623153085371868),
(40,22,5617973056598602822535298932017590726304445362648618948651916465666111246687694213706315780509592397927931327453074932375154533985847846430476402118560683216431542380991142697081135668075411879206748800973553107540573946698704835829331292996238442211663375347643),
(38,20,7599007558193342827517469234615445372092046098699870390800503619987620100833716549900378504676494321831363797520149585350761652100966064141613561218360188598490855972123510472842970706840078689583610051831033917208272551514174),
(36,18,1724360620377500513820092145572164264376727475438524597319663335600637718610130089666660038816528086806965904151921887261415439168595311035397229484618995972444732938747334738296455724804911409),
(34,16,43119413120956105415427566431079546126176591715308114189988720138583548745329013141905762881910219379271037721622974895062420066632813843110064696017628995539922),
(31,14,58485914769556501724233298125599969585391767496608267578383828692292761244287060760007249604184975615403747347997059295163315426),
(28,12,807890165727477467335961628464162643782258485268131793554435854391621200781798017723218821106102161),
(24,10,32697045183960872818693898699429515086938937891436129835258905589610686),
(20,8,67772066473264346358382601681668172045786052228),
(16,6,12564566080629895642426792703),
(12,4,123972339588224),
(8,2,38297)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 3 4 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 3 6, by decide +kernel⟩,
    ⟨localTable p0 4 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 3 4 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case534

namespace Case536
private def p0 : Rows := unpackRows [
(47,54,5138273758175793870690913284500440959270189525239411502074112505227580272067322679633712012115491352590684112349863041306845594560855174189473647589434480208405222554720770048325500157449055825912976863266557616499538611324994939365440089017367033422050625828060532038703068951306739546024498584771181644430576440317700279661612403322403661056500767145291816386361816590245008976161425633691670230852464629035573026110769962663263879581345917281880843706754521273074974101721340728451541018020726083313518673643828441729660909228631067454672802787130003918865652225853232867330864414758551878009330166314942976503277547428132259492499910546587071204872885054393142720228298499128489509506852318726427519585524030200563533447146586722124518927962695372),
(50,52,306356789295964759324946128535956766396229002158220708598580646826538726273438255686548561527036948733153258791444830037142860333480363832925377998795610388801620260836010208911347260933728518853424906976530246880838599166891470861606383436947405485093150684828203670356439949216726706393544114064697965754720923205801599022947284694308564547969998980849652270490270382363967248713448193988059489093069969989356282120545133262206860721427933028915729486442389511594934441125663624837184570602375349537800881137937879299284416483349298499216777525920505919985576942264930249128582710639915272950447373297358127240087853505449870163485635550395474018648890029641456215280519691193331975186624367392727416060357551972181500893799474403635508131113177679903325299747777172323),
(52,50,1622865851032159909387119294843447107176622697645976960666020304923758025804278552077124665559812225910089817891072161992459439258102862251309342952223592475774581740429341901490162430562237101308212421087498226009157073686518810017135197889500893413203742872383968520028282259594483232443757218268396812286067705597454843524838833045127882639863279549068806324443043666680504769209963279831228230612196409530189893370521287526414856374991326266180673269657479227099856356006745998677872433529696625362484924698751661758911958232397766870631696111556319618673080476272684729375483222452484095678122502736628015335095291617129061348769797187560003966505617307703190007592692974545952473161986825236923842689001002588775387689196024386722870457333552764405218328232257236752),
(53,48,119488354128944791248151712452547216431704861606578971574626624760232178023398200458536726078322694831855763962921891888265060528338454851045133175666089329220115939051652858813419558181709128352472068045870065222717147284219861174881362851677259938459614466104501248237061644537261852107416353363425108306359464079981158502110673735751202288112768254379340942633739847292027472953373131430045596339511065841089005470486645685873912765984874159332442804569012594171707971721838789438169676881842653959307080420871463175398180358298538551588621696125931542566842448986112176770719905825576420340958686201326897191235002755356471463525620673910546403401649413229463560405579942922091593746958290447493565539423709724246887224279626620907121814010367892504233),
(53,46,12007957988785693357482660429699185092064192074718981439459832015719539323150402359714962008800352284286057450688668760084375378023713077566739433718616105473259720904779359241440204320371692602543885877021351476448136008546549912407395535754629479163475365796255681221336507603914981301008662050346810841398254724475710693590833257306063366055473390977303762447919276184595086290759400000005345348802591343168240085233547055971336663987639415107352544714835374133282102574877956703157751204242227602910124524191759364857582727896780125010992521672138347608870751930662641997581791252632881624429381676733299779387731313761216565798150418359219339873195650553180512773110836285457536526277223942169387331119910948934662623666),
(53,44,1003336341873475130774132053428845035987895797223556333501858388984386693306487328102109083438914239588547264288545595352121913750928858470353463821732773948890283634208369123356105204996548610424467248689311047410044674277517488985118924968031816690688284007612666610323423432615607999777412310453935051276158892572640912036087660470604278705812251546299014620734249044242105056187700157719082568513320415775383795506227016075372400247528935811604653223142196322803379445467320412428634924669601190947010380043329004811505690566826430209093725481858334775180773176870920983148167499977227525066704723710279476064576631796926978114500824954869297055467683971800608384158283690485737015624490179),
(53,42,65315205898912743336125419478385347075723002453024898948535890932041394998320621577269411408649823336706122005261740620217708377736047273952814532667571326609556299800850126205606277407627227991741378417718177791666613895291045203389904899925481924880244341556563840939477702349890292284611341099388165407319554604665852687672655770215312476380322340116277305894234884166898083184166493409468859806989516833859179271057931059088382663847192982530674905807492788467950334507254755922549331367954496416383460011590126954162191509023243431130660871841491463707526517405721019236264027800302141054200685193819649561535175981741000893559431331753792568925254902458097),
(52,40,5784493027870088862989592391566370551776071103638722537987404152577234606899157542449981718897640469799081276261290999443937590815461536295207701113866539010217475455635119011951704215188812191736935523771850910194127197861868135877341528251412644663329775885066244210760159458027411772714896277153393040975282545734121636446628021850010277888101633897183186719865257354530711192322277974032309434137305063763986645765456429574657085895262807449022039406955921479150025860781894083815229947909459875923154550507096585344802308621198237245939021199669183968287197743345902114160453193582229028488679424965542922590601586),
(51,38,6087198716486360940178477914474828594729943813261177732977320087374374630473211619218371508494667455771459403956845774550320320814206131043411481941264740587755302691941307742243876949149771213023657975663783084238351595055224858933892893285568694422819535845763226889424549686350861688985593917405941328128679047420980808987655664554539952200493075576574342956475241352882334980963662438821266333639353828419409549975650098512451881146287692568378687367666689380990870735263273522945843935967181738067410081523234524965466804652870193958919129454904389822950979714300546181137),
(50,36,76350678211977883387373114553066730118128083191596420972722904074931333078196480142375059688968764765791142885146810053263683544483813510078991544532107989311174690541069634312238792794684456752577910489712848828883923274169821406616264564293977446509874172150168320536722961817742462287007224699464670390775420268448041706458418275008389958682143720690337044391004678724525605545674213232047619626822624748355424065354544017208581871545700379101523536986015810887170091397771608308187482906520974516593334471618560929011494915582261518),
(49,34,11442964831918487856029533597050388090671008325260928919080467794676803160119173168543865028900611467134670036976969845554872392855076288860238132819726170620682842559665662875387526407697918667456195441566863358255617376224133167998060764973911681000052713719008850919271147409620244199359491497815153941437570371157464656083310023897880997089044399790205642792404771425844379611608546646759342051460971343092450358436240970927022168410907881692378135259347003802068673413931515211724590138225283),
(47,32,9545402710434019003287327218724945421775138633195462418032033337374233161181803193572740282350202143470817843824881494243278305425049618652112962877596400047498088531695287057593578728464546710223680683176059747730017476827203370217867528483409732736604758373402603665542102239658002473350765682890899680432131702639567454952421760826833294168501056274809376774591631619292755353134800180165591653179856705902193083675387907988479555536357598019756),
(45,30,1526704067523894984830700866877220167564206007452987620153619736160430526551211178220185930275917071068290898131745039895278165373895286445681654780346828085609770427281915165824484264058050358848308494379121477167577214491489382594471707762277042075709968535374998916158851636867657680485479020723895121785286265087984781581442313639441910779023924804511996660113438170551715999454057405565927834676401),
(44,28,6404742073035348628119207120728830214677090330342921433967333144048429588223230945666978564110418480177075088734367799923164873008677596720100764541910620678822057032893517071239540486741420433250607511417369800726170551959399269272276534811362500166090028478706762867464708953422828154935056985585861106578065759551814724469866633244891247680168174780163689283335986),
(42,26,10382826382330568124079702847867101575020856643232224166224291446528545484764949530339303672512910434629376911072881432197969724984216879633472950476891593512150227717819925921306144493266105872663841087843587824041901815813401995469749110820755775060178665380771384111552608274377563807044067761020670250478836417699009064599),
(40,24,3777770652958063599412784723054467684329125149762218591482026549142469055784510685487889860986840031068417604944041989443635034287180603412428295956449096225908217385035398801615672931516651136863211893063061370339486975603449149139502441982615014741009629195249966548708239472329602380),
(38,22,283863857387215108090436056657287002170894871328943214627203633097308601181390877217491712392983420703924600612530803985080758047660248045968116125828253492785608714326794126536504822801382161042338779976832639661884627699966901920387762471278334687),
(35,20,4298771942547081321633414407155253919037477761763217063803309196748427836575864458968328563712493260961874123493986922388208066820816172701538908000335249527744571179740670799257998218369177970068460708350282),
(32,18,878246135732905456801822223625286637942955970865435108859773016416774140984498508505630209785636489087652344101987037669066021846480058286677296470266922211601450223697439),
(30,16,16987299628254887041697143668873124068867977739489853284092802299544420003476224356997011456679112141398707375003766267711867784929902649327392),
(28,14,124069898185023193056021682979410536708452924054990347838665750211699681399682795429439117558205390512070460099303761),
(25,12,122850495957628828745365664611215699503851808913994303176408552562662828275058040033742960),
(22,10,19739271812314914848487595248685853074527526361734645038113109596),
(18,8,10892366235125883277098614793813048112220672),
(15,6,634913160969576136954685277),
(11,4,719166398064),
(8,2,21937)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 3 6 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 3 6, by decide +kernel⟩,
    ⟨localTable p0 6 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 3 6 := by
  refine ⟨3, [p0], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl
  · exact ok0
end Case536

namespace Case546
private def p0 : Rows := unpackRows [
(49,54,7563145584802953361601700220251802616755814606105341855829967901962029537422344390284905904617596715850699482327429474980511653996613827917007314546718707510396629202487273641697548839197956080024175473760278813225323086295859661893606848870785771408636416249819914584334111401421390693629305711207432968985569755388504628756165822537305022307315898371931919711964260834025891734426232274397034791468405296528477975194784553321011657254613474449337833677850466804562849104632397879060327354669597649561975162080105537091553161929523525509728991369318331691617493879661011440004404673920875696409405488807155022714989755156400897675554517579968862581451505914795687064874267611603927193148514949251324146893621131404734425428852513670592990749507651926577086210501809341202978435013743),
(50,52,775201157445071187983573550342726506176546130626098887193443628249884828411300750678219382167945851635376674795725124850387341151748337735125976523558157891313310939290353345806739884989409971230100183641400176985050966220296648741520587789514731905481731601611727238749069041214878485405610313289403172406217110190135956120560698338087127109323894344310544759163765618654635982896427409788959399708019017569153995683020879735048188047703707515159179058804641252848891574869218870760266431069617176370587038762749637361540172347183447618920330447864861344215079724321263302380889840541313786848609385862595201377010366932715895638093842331857399862077120193441152324956842073881572454024151393875651668731142760321533310753564521853623826734503540930209620257868248211412),
(53,50,353562168007634722853561074445307119843508483843165380339734615585949646935487925133859203799128826256710458333570288076526058863062126915146929347803833120064251013173513867230827243910727759156861477286531954638414234349170410290769661188624181581247433649516107288828966693113372246459443425091196010162906820648960630017771267389541104457821181562348226161677132127181375134116603553794251637611625827533098343060052237416818086379756650295238043810977583695653414312560848416216995148812429764948953651369826697892010988586176597194084484337395206043673239353226477079530631083728125109155252390862177461244262365992412501938136607854063876755823117360467547643177125454345227817011048811440626598227332556864040256079994499595310687614529736318094651959450038958739795651477597249),
(54,48,20781406617003794294645135068685687848462223049991238566996448128586530228048431632419355185429413227822147980136126400592492307926047752795773083017654988801713754939721530542932052005306153825178543257441644268827702407918395052185524189300437515169594796136375331255546945480014339586218880679511310534233786625253004058217270933102303912369431887714340779335845305900883663572463376643513966153658260314207376764364414367552386881642592071988642395090049974462406767986700006585367819689347787612235341422489084896618564083624580762558114388067678399193627168373164549582917981017764854701168189732051864558215689736600276069904364245489956016830644524690208525792842041391683250794311221677692701308360194814478875429552124370082096684342437533510299450189662394739),
(54,46,1702277777486243440187173114791898601874669824810403940464843837667569596547141624638839252568854020465328813375627950773394004090803683796997790182499315913782073864023654761064074990633146388901062812191430771456721752299972719667759192681556131551244099572569354417776358671009680004192545248348959175613322131950553258021469440201049026922574715434190499480799714444932349054441427589646641120179747962912269802209519398480975385283727571431502617089377672943432921515116172257123535821820380989660250530201447989616936307033729612580852280957021279218901212293810186585218261482180487843357476294185546953608360794698022393645062355777613108065878682245598632755995120959153364772250043469920768183078445394513480906707783794048208826),
(55,44,506155023151203705236963488070356092459658711071269751981230210750645986113985539985115992750187193907125440708945509111925733126717852792422066003696881429128844966158122738414843923081138686842123638833010471280436567939262796333955443913886471786544499650249598760936043671642898194200653531284799735348652966682249569740403665140993631918333841919483396727964145588330696832866679649981687108978538208434664139442308594562997152309690070604369755912022928129883099586586806826646201239278267657474803519044555622184494893094087118423272891585610769264514751371253199176331956116955893797446592275141059340610817029685969343155485346797165718889924732791567073734230364281608931648518914805410774714873872139333070803),
(54,42,1076903254726570636876044886541547837463058086755758606335166453525567538972872518413287583761377913595406011224997707380892328854605891650019023742645628214898155544179041311176477047379379501468682660798432952836231404249095858265837215565039092697965876874490642338720638495287146401038937063467424645644584718328902916154534000151048792898250344123376155879449034095260154775238171997205828543729794152960049985562660605141921076950799244306752325274716044610067141761242289949126253895192512120245149738124527085191988923616449115136389185550546447329709273915551424327830092883671612142502538402163308217569995945915704169049842548560068990320378933911773983781051614798),
(54,40,12583644110260819531103681898037593920903785343186028284930077257056208674779069464977012538414247667637693482568276303322179983226434657652743078114898909591042214473816811936979603860909275730631990307381452172341400949165287296937379978297267975722898717342823066676210152776616265062400141091708161335697380305376922525792607813796667499376488025903470800706967430667131735018151763334735737697779507640169884074874188144012165825081987529269068398497615807401060421516943269935233095525448181081805582149429392476835927984227599465324173677833560702440961069292308598880167833351660205602580132839796786679205334161548350697210150740788585),
(53,38,702300504614368552297293752046129469398575139762284283407900326794718896033591070341516681824037906462712799028738492250771507642998502094133533016678885754636267445298467052528006201534997958797709152213698078150577540691472576148102208024290139525568306021171083079949123454325722589720302649809959689203051334860414558460089832820844994030862773879203419021073656523530437111712115954757016384598404578472508077213193168335860309384678432703355236249149468824994583055519633908326663509878087177182111681509070418248486031215728313702216614801074641550418388903047809398437125164932851816147055356),
(52,36,414210817342782825767980647763172355513277149113779452225550924053219324173574230426066738280572974645236277715899357937135637367085984181286662899786322570452263515100118179705851338563571989578833714032939578356095450312927354960673564057993845112767866574149374543667650760388475958940385155188747483027620981103867493101648224279658679026229116765379991591193760717992964873261648860272513948101953071598787425930815858535770468075971369306235783301221126684054935876212441861215656328557204228647547303608826433073011191584182800085737386660396180436637),
(51,34,2448972255895698670954313025062427769933609329888255827153826993505917233026786626918091140045578755235157399941115907619753149113291646168856540764083286649063820205050925549252931289820022888407947270834599063119010912212323168569485450258464385288622859495447745055190933884029580418322915359093594965823467565145847069716206833746217646727181276510145976383376880751042526049261161945200347250074747690697875429928429515708996652151685028304705471526477431624946499086456201582197446453261258353036065660061568218),
(49,32,52124795540485361405338963999194458019873028144887545307880607809400102604888075175091962867373059461521716731725720538796568127419634521233564663991303980739632354615408076815774173428971165430259058307374313977594018109752573483303252437496787586860511236884498966796566563764335638408503464491516262796607802630463916572134965669175979291537441490975833555229359579461048568006704714008098342637654173893131169833220177004515777337027686560398266198486111617821651),
(47,30,175877014474301252068154703897386733565226957915215737573932326290898061565488601948439345314045207992061113085710508307681655020413300066677543577676627813658200558461688817677731663443336546594600572357786112704972546835159550512168373012059366474290166346229746038412349392889033594519240433338111380009347073036973500320260680198981530457615730822206950688510602049911116763421161215116004139891032957009430188965492),
(45,28,1361077742508712784580054754150503301063453907994696451601450487141662878089035703434388757159409593611067971415496425966446884991350254830263838247415427167365429410925304752477588723234176068976287987007829468039314332724739237185845530610908569222373539722524296398506990958158891380618645753950590265705656156849495105418135420473039236500735814126465404594952615858738027),
(43,26,672634828180262402416227502936122039074637126096781482568454096991584297735022340741608426009263659994447097105603420752253585374267211140052019497175897172638210537254815706115842651929830823149723831179542473352452037778633146065375195540075678610791055900195535515764625319893953336566820669560702145248670430864804560876515294628),
(40,24,5500458324489610543675622091042102252591942590757668453193145336905251391940859324215566091852913435931642504493721653298586431872209943477288156244126658333239875234599541037608207568131239638813201345888466938828004348304653859450980647799712985114262374987631349834207213275501919843),
(37,22,204576680015232158826386720604376554418771738706717322652863729787224288192646085761472277089353248644374065481871581459883603353465089936587114587549751957611740630583820316479168681437840168903725591560809045294243787440804740119368629421588),
(34,20,55314188818474265741872163166908541213963786146163933676840157448316306672948106592597817063573142461952470257646387303200378005827134361360843247367877343492789169776892627777790002161425684564801212141),
(32,18,6075170684596468831746535574929636946108422783415578168657233075247190168355075368968316198118084873036246324632030580149471495587870141038370281409845310435789455211396458),
(30,16,112649225060474412407478157276820042949844805608776093631227807744815575981996638992947084175889294714595180918151368885831921782457619175466397),
(28,14,446076772264376364881601039197072656346222111643169898282406640457001483728551945974211522981133404547431466893230144),
(25,12,175159477754295941174917476545931148450796474209119654754832096476324895957003934581098687),
(22,10,200092024430325541869730502010358123122752085737702079692643687870),
(20,8,159309754607826106600583510817767358755754803683),
(17,6,945171630242510830850387216203),
(11,4,9083739466424),
(6,2,1195)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok0 : Valid 5 4 6 p0 :=
  ⟨by decide +kernel, ⟨sideTable p0 1, by decide +kernel⟩,
    ⟨sideTable p0 (-1), by decide +kernel⟩,
    ⟨localTable p0 5 12, by decide +kernel⟩,
    ⟨localTable p0 4 6, by decide +kernel⟩,
    ⟨localTable p0 6 6, by decide +kernel⟩⟩
private def p1 : Rows := unpackRows [
(45,54,144763688867160097506924531784466805006117890715434033609372207016267774763072637106614563491757500237212385535180960055789871910150656584400473474255648125915870588830783682045001208622875787495842089691373410109416889791024795422595038859019658519665584174824480126731647027819394275790363823012218572772503091582800195052858464841539233989220618124638976731888756078429917658655809261207684177113052329807458543277688593529111937723532575971020946261053844447404786831481155998950004833061606942139362928262178569637626950476187366659321253634158562409809484184674899724557416839824161042694714066694805543189098441610868524032503079014527134161567967029828267627816291546255171454987187083027127216112254533876364272),
(48,52,55744990771920359175646014169435667270189619609344037598664405634890017730634630861351409604433079859598241097904851250542281841395785278989664686050815623684189785700413346687470772096911396221650632221899445846504719210863173485509646849427781527348778416502883746453965406919781217956691857786338402821714973417405707767157776578874604738593520237899798286040274575084096437455590755776267060462520822859998512662831270906935385940345008030834506914375280603532363489245613777348628901731742541226397421987708411217616856348226023633111775720719739107805237966159919817883892823174234950868710445735401134324383773643585287946375095899126558966883412899388876674257707009040069447437182152678046979157884176064525515978338929039914277043),
(51,50,9391378564100318519433376376939458901443267417253083266760324273390943003515405157214529976394539451999490040683884477015835219286690832118106391657679650326940983033072436648981504435293364497812137105208357214355915812156864123747312718652961496580330404443099216249665430408143938252594737071343257683688570152716796979319245359534314859890274217608905649007993882550301211511446594953007443088781460467016106637683725131186925541541492586248220291822694118863165881875307481986342228925292207880761437725753360103985949363769531066995765768167844538194133812392993274411104341084967521297138462512188212236486732185977525883315657510651275504571508089730334280517639472229398792496209481843760511320464779571778763323958216369653338906915832995670326109),
(53,48,775390467437705367394335946706972096857197654841974103124105577822145597020612059445248378718452509434220298832437138693399928291891880217914381231671191621944839129151938730321002894934336508679319231226822818149611372298525687788583795951120935327687212693191527513597356955394087157384075595740285343978092125060489768968129753820730109464376659258446528130284227696736031853144528069825286123589881935193627683304455059983336886480536939748661322530101124645219528886459826036093081267118773632806626100079863428590481577163381695559561849271596047047070037513164046294914428979670722978164550709653656368924747194051405025744022780073376079897445089684588751426534080092362652392261345318557255586886060016117666283767036076187171811371567254070774508),
(54,46,3603297281897889172349252283774487032622535696732397692504248011365846798495848344114572533152623356366446580330030667680063980393085735686959053284875338312537528514404656611288875969509842996460432356313172985472303848815617251510449597593349660135513749110990177555882149300224253561741067867665911881597550489924814387435182410788901305253492037032046804148889015790715156071638026467422308629103358741696052450795690438308280525528433706066485403272650685492684814210587590293651282519687036731175092738987051625695757938248500634659336945173326943329635753071611292994510097479257240512183119199465992573920607867999933922707557697299682672030219548271733917966176291749385585411437106663700963782160794316278251977168780529854443935),
(54,44,73841276521534300449754371658678368307137939449933777614049563461424043324682258876581166589420712303908605312441861110573352983352333748182458325400343531017620392719441146496981559009486006340173699983101839056841024012583720749422564548585613188542469544252900710133509607038537241784011719183805171021897613113808473052906106916152113322210401572572590241911874948020245610807077955548928932669858119098982449078750470653367974421833433818615527657424010061925011168316192264656877452170458073120686247656616905748588336393681151126924755421108238678558786913231455307866731879602584135743241760507277898585621578199000054653294617584181937398415644340858936664108708967043056205916574823255225878132308),
(54,42,1024069475558517233764840744435964368938493557153335815746602552446117191378266078347933437854765623905036316813657342114694650076761920402157628784910285671109268533743916884630544717999866872878748105122301460597539914229599650272972436003668526811312751541724355741741765875782065176195808689118592555801179096280345615591813236868677407129368480346105338993134526271764288706699459013334660477969686365661823070256110245990210009482228011400100039076541054999328035915296106516650408825951511143436897790517157682653493295297746458225820094476887298665048725100069610869876820480118135602677867808463495657948465393602239073629906194817169696503116358283335812746336469741),
(54,40,10069831395127714927895475241864903340034729431830730508592098146058607723873077071400103372975776951404478581975359216350354818996128742690465153466383392150278085840622657937226569457260363736915388635391998315599253363986453832326892618717890686524832711837533959409353104646523173076852697007120406164680386406837267016798308385154919118042997825629230339972733391585358122305841736410108158225470078395212704322102499145269235773207358320579228966763461652196161110578317298588513675678378066202205973567450610122760885114045362709946506786869585283500465323372310316858297338102556633368585483622818162265602082105781879287610569236282298),
(53,38,526102464938388630345202453329830319929221199333840829528579325492871999415606716321381689077825253439386242488594476003369596385887192469425809979952279391187736235852866675658613768171599666825312714860502583487388620747937900996434201946625632782574762177508162323860692994960895917897014074736172741581388166092708843000035990078637563012632555454872728392942809063718265551879136425099803780149927511885434605658819013060147986439697150464025940795604091227652266766945372623064241889169303018549538626770553207542381702037616422872869200133439942907800667820788037578936345827853413780457633543),
(53,36,11220662857506232155375337093186072759056555438634151966723589560333648896453616626803746597111802945663843786142472864227598611167142749345000509146073156693962385779102446623506494974313806441598000276105626885779609858955458657280443948357321898849940687850399872379674810251734730817869528130002590773535613173122243015263087148840846625311500320955365312115043804731948974701428991486824015348681997290849386905036661561832186833511147296312513578079746693521645460034851556578762141828476354719500784066291996321893020450364430019876178397486857810421312869919635),
(52,34,20738061372981484492821570077575047970523939690876036930515679160171687624233206623840162774420678713576547511834475273364866096027062688715123281045401532246740396589269884409843594971612611465471483025787721433761511074092507882870104737057550778472663004227355497132228908190256644469751274507188637048431648584564292212231474638632320286008612297208872964147955926414891620170782505063889838226335032433741013399446445848556843392275090307363718582635525019008225715386884520373084429229905124746959851424003971966089601724),
(50,32,209492081722109104153636736388950437446383601550547558858735927652764608089205002658362198504839280295389445496633830816002769001969561803679577931846067687470031123510079431592434089655283328139010008214304686604112118663244357242690502223809653822594130095810505693858149964780905695688896907425122193681977842039265145805930579911036675977638764142558422067585630194062972711545014707237606925950266729215218128052724983838265554362477035430904542425964277415062921342062641),
(49,30,206966867454307437157279679373770249526863370247751704961717330507477565749918396212505502473922850332231557227945000182705390120619782033170655973525498397725915579489470261667075419997523381163084807319443564598907028565497288776230316638038471393678615681824120105845181400982667653403085574807167944775754680140065197914475801868529276415066426735970161487922115329248817386368316976761712288930548542588688854184904912887873890587904),
(47,28,17134554154878461161303120692943628229597353521063059289806202427892040317904236832560508315758701447198938014540254589661630884249736316119464240958515831848626886834327221732627562841031168056594520948935013573349479103171729653871451260900612247677766243941270164180239528005626860675039172005334958786759691947873054770343832181502136387581910051924698204533638931196405795754111204128573),
(45,26,321985743202970497146465940727831205641699444922971079134718114617475665401255002714638933517102079322411512341990237131333661689788755021293865996631706574811254216755141330295498289356244585724865811822388658810741479989586727702215563383902429993967049995593212500088550642239585695465992546942079040019688667959025307150540438839787241035514866),
(43,24,2543537243307700804513076748068217540664735376866154583349325339477015542910644778529335274463797143968588779918542673408384550240677835875658177538805020160391905391005950341131790090215926477290131913376118337327538848767530301865785666884013223460108611262017182878269113632565085431869954251005765801847),
(41,22,6079054997112492476288909045549764752844601430061898279986791368569929968464161587055384473184321122088819290191472646850960940148309347730048133141025796973054300426015765421563717546924484996422787301204026291808191502652246481933501123397274806068448955453608177172),
(38,20,4905355930328734089981623906160745232345197160237698606462851410110797756026531974642447420565638356379417135003786413172071123888929398456098388007640323182149802695868765249083102359860385000224472435546833231077548239056603),
(35,18,9576246455201126161649092252200019839731681795515162700814040475465956860171341043175634422362835451690652822637173063976468390386239068169838155335651859348391559436404537996811439599050),
(32,16,20156593488192988024940581656816652477543414356078716254672312394918496586620116427895643813582104994157129852521662718155753766360933377411598136555111),
(29,14,2007526677258618634379293412066293345013758616601454333876871726632682288141136272763842793692013097115804035399073355400),
(27,12,688870823532282091968650461316621800587471464680610540655510850714570657208303109508618642746705),
(25,10,29823310716090435053384377085181075848264646299429358489301089459412039102),
(23,8,1039779551571545330714742585140010984707365579072153765),
(19,6,5133126061563459697461241287073302),
(14,4,43844922667978337),
(9,2,224496)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem ok1 : Valid 5 4 6 p1 :=
  ⟨by decide +kernel, ⟨sideTable p1 1, by decide +kernel⟩,
    ⟨sideTable p1 (-1), by decide +kernel⟩,
    ⟨localTable p1 5 12, by decide +kernel⟩,
    ⟨localTable p1 4 6, by decide +kernel⟩,
    ⟨localTable p1 6 6, by decide +kernel⟩⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem verified : Cover 5 4 6 := by
  refine ⟨3, [p0,p1], by decide, by decide +kernel, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact ok0
  · exact ok1
end Case546

theorem fifthCovers : FifthCovers := by
  intro j k j5 k5 jk
  fin_cases j <;> fin_cases k <;> simp [Fin.lt_def] at j5 k5 jk
  · exact Case501.verified
  · exact Case502.verified
  · exact Case503.verified
  · exact Case504.verified
  · exact Case506.verified
  · exact Case512.verified
  · exact Case513.verified
  · exact Case514.verified
  · exact Case516.verified
  · exact Case523.verified
  · exact Case524.verified
  · exact Case526.verified
  · exact Case534.verified
  · exact Case536.verified
  · exact Case546.verified

end A066023.TripleCap

theorem OMA.solution : OMA.R_oeis_a066023_R1_H1_R1_H1_R1.H2 := by
  exact A066023.TripleCap.finish A066023.TripleCap.fifthCovers
