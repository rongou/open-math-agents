import OMAStatements.S_mo_292826
import Mathlib
open OMA.S_mo_292826 Filter Topology
namespace Counter
noncomputable section
private def a (p : P) := p.2 * Real.sin p.1 - p.2^2/2 * Real.cos p.1
private def t (p : P) := p.2 * Real.cos p.1 + p.2^2/2 * Real.sin p.1
private def s (p : P) := Real.cos p.1 + p.2 * Real.sin p.1
private def r (p : P) := Real.sin p.1 - p.2 * Real.cos p.1
private def F (p : P) : V := ![a p, t p + p.1*a p, -p.1^2/2, p.1]
private def U : Set P := {p | s p ≠ 0}
private lemma op : IsOpen U := isOpen_ne.preimage (f := s) (by unfold s; fun_prop)
private lemma xx (p : P) : fx F p = ![t p,p.1*t p,-p.1,1] := by
  ext i; fin_cases i <;> simp (disch := fun_prop) [fx,X,F,a,t,deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow] <;> ring
private lemma yy (p : P) : fy F p = ![r p,s p+p.1*r p,0,0] := by
  ext i; fin_cases i <;> simp (disch := fun_prop) [fy,Y,F,a,t,r,s,deriv_fun_add,deriv_fun_sub,deriv_fun_mul,deriv_fun_pow] <;> ring_nf <;> simp
private lemma mm : m F = s := by
  funext p; simp [m,xx,yy,pair]
private lemma hh (p : P) (hp : p ∈ U) : H F p = ![1,p.1,0,0] := by
  have hn : s p ≠ 0 := hp
  unfold s at hn
  have hn' : Real.sin p.1 * p.2 + Real.cos p.1 ≠ 0 := by simpa [add_comm,mul_comm] using hn
  ext i
  change X (fun q => fy F q i) p / m F p = _
  simp only [yy,mm]; fin_cases i <;> simp (disch := fun_prop) [X,r,s,deriv_fun_add,deriv_fun_sub,deriv_fun_mul,hn] <;> ring_nf <;> field_simp [hn',hn] <;> ring
private lemma harm (p : P) (hp : p ∈ U) (i : Fin 4) : X (Y (fun q => H F q i)) p = 0 := by
  have hy (q : P) (hq : q ∈ U) : Y (fun z => H F z i) q = 0 := by
    have he : (fun y : ℝ => H F (q.1,y) i) =ᶠ[nhds q.2] (fun _ => (![1,q.1,0,0] : V) i) := by
      have hc : Continuous (fun y : ℝ => (q.1,y)) := by fun_prop
      filter_upwards [hc.continuousAt.preimage_mem_nhds (op.mem_nhds hq)] with y hy using congrFun (hh (q.1,y) hy) i
    exact he.deriv_eq.trans (deriv_const ..)
  have he : (fun x : ℝ => Y (fun q => H F q i) (x,p.2)) =ᶠ[nhds p.1] (fun _ => 0) := by
    have hc : Continuous (fun x : ℝ => (x,p.2)) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (op.mem_nhds hp)] with x hx using hy (x,p.2) hx
  exact he.deriv_eq.trans (deriv_const ..)
end
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292826.main) := by
  intro h
  have hc : ContDiff ℝ ⊤ F := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [F,a,t] <;> fun_prop
  have h0 : ((0,0) : P) ∈ U := by simp [U,s]
  have bad := h U F op hc.contDiffOn (by intro p hp; rw [xx,yy,mm]; refine ⟨?_,?_,hp⟩ <;> simp [pair] <;> ring) (by
    intro p hp; rw [hh p hp]; constructor
    · intro he; have := congrFun he 0; simpa using this
    · simp [pair]) harm (0,0) h0
  rw [mm] at bad
  simp (disch := fun_prop) [X,Y,s,deriv_fun_add,deriv_fun_mul] at bad
