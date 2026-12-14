import OMAStatements.S_mo_435603

/-!
# Sharp second return-time q1 on a finite rooted tree
Credit: @Oceanswave

For a forest of k edges, adjoining a parent edge above it increases the
degree-weighted second q1 by 8k²+8k+4. Contributions of siblings add.
The path accumulates these increments at every size; splitting into
siblings can only decrease the result.
-/

namespace ReturnForest
open OMA.S_mo_435603 Filter
open scoped Topology

/-- A function and its first two derivatives at one, with a local formula for
the first derivative so that the usual product and inverse rules can be used. -/
private def q0 (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, f 1=a ∧ d 1=b ∧ (∀ᶠ x in 𝓝 1, HasDerivAt f (d x) x) ∧ HasDerivAt d c 1

private lemma q0.const (a : ℝ) : q0 (fun _ => a) a 0 0 :=
  ⟨fun _ => 0,rfl,rfl,Eventually.of_forall (fun x => hasDerivAt_const x a),hasDerivAt_const 1 0⟩

private lemma q0.var : q0 (fun z => z) 1 1 0 :=
  ⟨fun _ => 1,rfl,rfl,Eventually.of_forall (fun x => hasDerivAt_id x),hasDerivAt_const 1 1⟩

private lemma q0.plus {f g : ℝ → ℝ} {a b c A B C : ℝ} (hf : q0 f a b c) (hg : q0 g A B C) :
    q0 (fun z => f z+g z) (a+A) (b+B) (c+C) := by
  obtain ⟨d,fa,db,df,dd⟩ := hf
  obtain ⟨e,ga,eb,eg,ee⟩ := hg
  exact ⟨fun z => d z+e z,by dsimp; rw [fa,ga],by dsimp; rw [db,eb],
    (df.and eg).mono (fun _ h => h.1.add h.2),dd.add ee⟩

private lemma q0.times {f g : ℝ → ℝ} {a b c A B C : ℝ} (hf : q0 f a b c) (hg : q0 g A B C) :
    q0 (fun z => f z*g z) (a*A) (b*A+a*B) (c*A+2*b*B+a*C) := by
  obtain ⟨d,fa,db,df,dd⟩ := hf
  obtain ⟨e,ga,eb,eg,ee⟩ := hg
  refine ⟨fun z => d z*g z+f z*e z,by dsimp; rw [fa,ga],by dsimp; rw [db,ga,fa,eb],
    (df.and eg).mono (fun _ h => h.1.mul h.2),?_⟩
  have H := (dd.mul eg.self_of_nhds).add (df.self_of_nhds.mul ee)
  convert H using 1 <;> first | rfl | (rw [db,ga,fa,eb]; ring)

private lemma q0.inverse {f : ℝ → ℝ} {b c : ℝ} (hf : q0 f 1 b c) :
    q0 (fun z => (f z)⁻¹) 1 (-b) (2*b^2-c) := by
  obtain ⟨d,fa,db,df,dd⟩ := hf
  have nz : f 1 ≠ 0 := by rw [fa]; norm_num
  have near := df.self_of_nhds.continuousAt.eventually_ne nz
  refine ⟨fun z => -d z / (f z)^2,by simp [fa],by simp [db,fa],
    (df.and near).mono (fun _ h => h.1.inv h.2),?_⟩
  have H := dd.neg.div (df.self_of_nhds.pow 2) (pow_ne_zero _ nz)
  convert H using 1 <;> first | rfl | (simp [fa,db]; ring)

private lemma q0.read {f : ℝ → ℝ} {a b c : ℝ} (h : q0 f a b c) :
    deriv f 1=b ∧ deriv (deriv f) 1=c := by
  obtain ⟨d,_,db,df,dd⟩ := h
  have eqn : deriv f =ᶠ[𝓝 1] d := df.mono (fun _ hx => hx.deriv)
  exact ⟨eqn.self_of_nhds.trans db,eqn.deriv_eq.trans dd.deriv⟩

private def q1 : Forest → ℝ
  | .nil => 0
  | .cons k s => q1 k + q1 s + 8*(count k:ℝ)^2+8*(count k:ℝ)+4

private lemma q2 (f : Forest) : q0 (branchSum f) (width f) (2*(count f:ℝ)-(width f:ℝ))
    (q1 f - 3*(2*(count f:ℝ)-(width f:ℝ))-(width f:ℝ)) := by
  induction f with
  | nil => simpa [width,count,q1,branchSum] using q0.const 0
  | cons k s ih is =>
    have denominator := (q0.const ((width k:ℝ)+1)).plus ((q0.const (-1)).times (q0.var.times ih))
    have normed : q0 (fun z => ((width k:ℝ)+1)+(-1)*(z*branchSum k z)) 1
        (-(2*(count k:ℝ)))
        (-(2*(2*(count k:ℝ)-(width k:ℝ))+(q1 k-3*(2*(count k:ℝ)-(width k:ℝ))-(width k:ℝ)))) := by
      convert denominator using 1 <;> ring
    have H := (q0.var.times normed.inverse).plus is
    simp only [branchSum,width,count,Nat.cast_add,Nat.cast_one,q1]
    convert H using 1 <;> ring

private lemma q3 (f : Forest) (h : 0 < width f) :
    (width f:ℝ)*secondMoment f = q1 f := by
  have H := ((q0.const (1/(width f:ℝ))).times (q0.var.times (q2 f))).read
  change deriv (returnGen f) 1 = _ ∧ deriv (deriv (returnGen f)) 1 = _ at H
  rw [secondMoment,H.1,H.2]
  have nz : (width f:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp
  ring

private noncomputable def q4 (n : ℕ) : ℝ := (8*(n:ℝ)^3+4*(n:ℝ))/3

private lemma q5 (k : ℕ) : q4 (k+1) = q4 k+8*(k:ℝ)^2+8*(k:ℝ)+4 := by
  unfold q4; push_cast; ring

private lemma q6 (f : Forest) : q1 f ≤ q4 (count f) := by
  induction f with
  | nil => simp [q1,count,q4]
  | cons k s ih is =>
    have cross : q4 (count k+1)+q4 (count s) ≤ q4 (count k+1+count s) := by
      unfold q4; push_cast
      nlinarith [mul_nonneg (sq_nonneg ((count k:ℝ)+1)) (Nat.cast_nonneg (α:=ℝ) (count s)),
        mul_nonneg (show (0:ℝ) ≤ (count k:ℝ)+1 by positivity) (sq_nonneg (count s:ℝ))]
    rw [q5] at cross
    change q1 k+q1 s+8*(count k:ℝ)^2+8*(count k:ℝ)+4 ≤ q4 (count k+1+count s)
    linarith

private lemma q7 (m : ℕ) : count (path m)=m ∧ q1 (path m)=q4 m := by
  induction m with
  | zero => simp [path,count,q1,q4]
  | succ m ih => simp [path,count,q1,ih.1,ih.2,q5]

end ReturnForest

open OMA.S_mo_435603 ReturnForest

theorem OMA.solution : type_of% @OMA.S_mo_435603.main := by
  constructor
  · intro f hf
    rw [q3 f hf]
    exact q6 f
  · rintro (_ | m) hm
    · omega
    · have width_one : width (path (m+1))=1 := by simp [path,width]
      have H := q3 (path (m+1)) (by omega)
      rw [width_one,Nat.cast_one,one_mul,(q7 _).2] at H
      exact H
