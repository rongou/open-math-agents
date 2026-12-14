import OMAStatements.S_mo_369017
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Weak perturbation transfer and a four-coordinate obstruction

Clear the two factors around the perturbation term to obtain its differential
identity. The two homotopy equations then follow in the endomorphism ring.
For the obstruction, take contractible pairs in disjoint degrees and cancel
the first differential. Grading and corner support force the proposed map
to vanish on a vector on which the homotopy identity requires the identity.

The positive perturbation formulas are related to M. Crainic,
"On the perturbation lemma, and deformations", §2, arXiv:math/0403266.
-/
-- Credit: @William7743

namespace OMA.M369
open OMA.S_mo_369017

/-- Identities for the perturbation term, by clearing the invertible factors on both sides. -/
theorem perturbId {E : Type*} [Ring E] (e d i f h t u : E)
    (ht : Corner e e t) (hd : d*d=0) (hs : (d+t)*(d+t)=0)
    (hif : i*f = e-(d*h+h*d))
    (hul : u*(1+t*h)=1) (hru : (1+t*h)*u=1) :
    let a := u*t
    a=t-t*h*a ∧ a=t-a*h*t ∧ d*a+a*d+a*i*f*a=0 ∧ Corner e e a := by
  let a := u*t
  change a=t-t*h*a ∧ a=t-a*h*t ∧ d*a+a*d+a*i*f*a=0 ∧ Corner e e a
  have hl : (1+t*h)*a=t := by
    dsimp only [a]
    rw [← mul_assoc,hru,one_mul]
  have hr : a*(1+h*t)=t := by
    calc
      a*(1+h*t)=u*(1+t*h)*t := by dsimp only [a]; noncomm_ring
      _ = t := by rw [hul,one_mul]
  have ha : a=t-t*h*a := by rw [add_mul,one_mul] at hl; exact eq_sub_of_add_eq hl
  have hb : a=t-a*h*t := by rw [mul_add,mul_one,← mul_assoc] at hr; exact eq_sub_of_add_eq hr
  have hi : (1+h*t)*(1-h*a)=1 := by
    calc
      _ = 1+h*(t-(a+t*h*a)) := by noncomm_ring
      _ = 1 := by rw [show a+t*h*a=t by simpa only [add_mul,one_mul] using hl]; simp
  have hc : (1+t*h)*(d*a+a*d+a*i*f*a)*(1+h*t)=0 := by
    calc
      _ = (1+t*h)*d*(a*(1+h*t))+((1+t*h)*a)*d*(1+h*t)+
        ((1+t*h)*a)*(i*f)*(a*(1+h*t)) := by noncomm_ring
      _ = (d+t)*(d+t)-d*d := by rw [hl,hr,hif]; noncomm_ring [ht.2]
      _ = 0 := by rw [hs,hd,sub_self]
  have hm : d*a+a*d+a*i*f*a=0 := by
    have hh := congrArg (fun z : E => u*z*(1-h*a)) hc
    simpa only [← mul_assoc, hul, one_mul, mul_zero, zero_mul,
      show ∀ z : E, z*(1+h*t)*(1-h*a)=z by intro z; rw [mul_assoc,hi,mul_one]] using hh
  refine ⟨ha,hb,hm,?_,?_⟩
  · calc
      e*a = e*(t-t*h*a) := congrArg (fun z => e*z) ha
      _ = t-t*h*a := by rw [mul_sub,← mul_assoc e (t*h) a,← mul_assoc e t h,ht.1]
      _ = a := ha.symm
  · dsimp only [a]; rw [mul_assoc,ht.2]

end OMA.M369

namespace OMA.S_mo_369017

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {G : ℤ → Submodule R V}

private theorem hgOne : Homogeneous G 0 (1 : Module.End R V) := by
  intro n x hx
  simpa using hx

private theorem hgAdd {k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G k x) (hy : Homogeneous G k y) :
    Homogeneous G k (x + y) := by
  intro n v hv
  exact (G (n + k)).add_mem (hx n v hv) (hy n v hv)

private theorem hgSub {k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G k x) (hy : Homogeneous G k y) :
    Homogeneous G k (x - y) := by
  intro n v hv
  exact (G (n + k)).sub_mem (hx n v hv) (hy n v hv)

private theorem hgMul {j k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G j x) (hy : Homogeneous G k y) :
    Homogeneous G (k + j) (x * y) := by
  intro n v hv
  simpa only [add_assoc, Module.End.mul_apply] using hx (n + k) (y v) (hy n v hv)

private theorem commuteInverse {s x u : Module.End R V} (hl : u * s = 1)
    (hr : s * u = 1) (hs : s * x = x * s) : x * u = u * x := by
  calc
    x * u = u * (s * x) * u := by rw [← mul_assoc u s x, hl, one_mul]
    _ = u * (x * s) * u := by rw [hs]
    _ = u * x := by rw [← mul_assoc u x s, mul_assoc (u * x) s u, hr, mul_one]

private theorem hgInverse (hG : DirectSum.IsInternal G) {s u : Module.End R V}
    (hs : Homogeneous G 0 s) (hl : u * s = 1) (hr : s * u = 1) :
    Homogeneous G 0 u := by
  intro n v hv
  simp only [add_zero]
  let iso := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) hG
  let proj : Module.End R V :=
    (G n).subtype.comp ((DirectSum.component R ℤ (fun j ↦ G j) n).comp iso.symm.toLinearMap)
  have hproj (z : V) : proj z ∈ G n := (iso.symm z n).property
  have hsame {z : V} (hz : z ∈ G n) : proj z = z := by
    change (↑(iso.symm z n) : V) = z
    rw [hG.ofBijective_coeLinearMap_of_mem hz]
  have hne {j : ℤ} (hjn : j ≠ n) {z : V} (hz : z ∈ G j) : proj z = 0 := by
    change (↑(iso.symm z n) : V) = 0
    rw [hG.ofBijective_coeLinearMap_of_mem_ne hjn hz]
    rfl
  have hc : s * proj = proj * s := by
    have hc' : (s * proj).comp (DirectSum.coeLinearMap G) =
        (proj * s).comp (DirectSum.coeLinearMap G) := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro z
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, Module.End.mul_apply]
      have hsz : s (z : V) ∈ G j := by simpa using hs j z z.property
      by_cases hj : j = n
      · subst j
        rw [hsame z.property, hsame hsz]
      · rw [hne hj z.property, hne hj hsz, map_zero]
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := hG.2 z
    exact LinearMap.congr_fun hc' w
  have heq := LinearMap.congr_fun (commuteInverse hl hr hc) v
  change proj (u v) = u (proj v) at heq
  rw [hsame hv] at heq
  rw [← heq]
  exact hproj _

private theorem cornerMul {l m r x y : Module.End R V}
    (hx : Corner l m x) (hy : Corner m r y) : Corner l r (x * y) :=
  ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

private theorem cornerAdd {l r x y : Module.End R V}
    (hx : Corner l r x) (hy : Corner l r y) : Corner l r (x + y) :=
  ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩

private theorem cornerSub {l r x y : Module.End R V}
    (hx : Corner l r x) (hy : Corner l r y) : Corner l r (x - y) :=
  ⟨by rw [mul_sub, hx.1, hy.1], by rw [sub_mul, hx.2, hy.2]⟩

theorem grades (G : ℤ → Submodule R V) (hG : DirectSum.IsInternal G)
    {e d b i f h p t u : Module.End R V} (initial : Initial G e d b i f h p)
    (ht : GradedCorner G e e (-1) t) (hleft : u * (1 + t * h) = 1)
    (hright : (1 + t * h) * u = 1) :
    let a := u * t
    let q := (1 - e) - f * i
    let B := b + f * a * i
    let I := i - h * a * i
    let F := f - f * a * h
    let H := h - h * a * h
    let P := q * p * q + f * a * h ^ 3 * a * i
    GradedCorner G (1 - e) (1 - e) (-1) B ∧
      GradedCorner G e (1 - e) 0 I ∧ GradedCorner G (1 - e) e 0 F ∧
      GradedCorner G e e 1 H ∧ GradedCorner G (1 - e) (1 - e) 1 P := by
  dsimp only
  have hs : Homogeneous G 0 (1 + t * h) :=
    hgAdd hgOne (by simpa using hgMul ht.2 initial.h_grade.2)
  have hu := hgInverse hG hs hleft hright
  have hea : e * u = u * e :=
    commuteInverse hleft hright (by
      rw [add_mul, mul_add, one_mul, mul_one, mul_assoc t h e, initial.h_grade.1.2,
        ← mul_assoc e t h, ht.1.1])
  have ha : GradedCorner G e e (-1) (u * t) :=
    ⟨⟨by rw [← mul_assoc, hea, mul_assoc, ht.1.1], by rw [mul_assoc, ht.1.2]⟩,
      by simpa using hgMul hu ht.2⟩
  have hq : GradedCorner G (1 - e) (1 - e) 0 ((1 - e) - f * i) := by
    have he : Corner (1 - e) (1 - e) (1 - e) := by
      have he' : (1 - e) * (1 - e) = 1 - e := by
        rw [sub_mul, one_mul, mul_sub, mul_one, initial.projection, sub_self, sub_zero]
      exact ⟨he', he'⟩
    exact ⟨cornerSub he (cornerMul initial.f_grade.1 initial.i_grade.1),
      hgSub (hgSub hgOne initial.projection_degree) (by simpa using hgMul initial.f_grade.2 initial.i_grade.2)⟩
  have hh3 : GradedCorner G e e 3 (h ^ 3) := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    refine ⟨cornerMul (cornerMul initial.h_grade.1 initial.h_grade.1) initial.h_grade.1, ?_⟩
    convert hgMul (hgMul initial.h_grade.2 initial.h_grade.2) initial.h_grade.2 using 1
    decide
  refine ⟨⟨cornerAdd initial.b_grade.1 (cornerMul (cornerMul initial.f_grade.1 ha.1) initial.i_grade.1), ?_⟩,
    ⟨cornerSub initial.i_grade.1 (cornerMul (cornerMul initial.h_grade.1 ha.1) initial.i_grade.1), ?_⟩,
    ⟨cornerSub initial.f_grade.1 (cornerMul (cornerMul initial.f_grade.1 ha.1) initial.h_grade.1), ?_⟩,
    ⟨cornerSub initial.h_grade.1 (cornerMul (cornerMul initial.h_grade.1 ha.1) initial.h_grade.1), ?_⟩,
    ⟨cornerAdd (cornerMul (cornerMul hq.1 initial.p_grade.1) hq.1)
      (cornerMul (cornerMul (cornerMul (cornerMul initial.f_grade.1 ha.1) hh3.1) ha.1) initial.i_grade.1), ?_⟩⟩
  · exact hgAdd initial.b_grade.2 (by simpa using hgMul (hgMul initial.f_grade.2 ha.2) initial.i_grade.2)
  · exact hgSub initial.i_grade.2 (by simpa using hgMul (hgMul initial.h_grade.2 ha.2) initial.i_grade.2)
  · exact hgSub initial.f_grade.2 (by simpa using hgMul (hgMul initial.f_grade.2 ha.2) initial.h_grade.2)
  · exact hgSub initial.h_grade.2 (by simpa using hgMul (hgMul initial.h_grade.2 ha.2) initial.h_grade.2)
  · apply hgAdd (by simpa using hgMul (hgMul hq.2 initial.p_grade.2) hq.2)
    convert hgMul (hgMul (hgMul (hgMul initial.f_grade.2 ha.2) hh3.2) ha.2) initial.i_grade.2 using 1
    decide


end OMA.S_mo_369017

namespace OMA.S_mo_369017
theorem transferredHomotopyM {E : Type*} [Ring E] (e d b i f h p a : E)
    (ee : e*e=e) (ie : i*(1-e)=i) (ef : (1-e)*f=f) (ei : e*i=i) (fe : f*e=f) (eh : e*h=h) (he : h*e=h)
    (eb : (1-e)*b=b) (be : b*(1-e)=b)
    (di : d*i=i*b) (bf : b*f=f*d)
    (ha : i*f=e-(d*h+h*d)) (hm : f*i=(1-e)-(b*p+p*b))
    (hi : h*i=0) (fh : f*h=0)
    (mc : d*a+a*d+a*i*f*a=0) :
    let q := (1-e)-f*i
    let B := b+f*a*i
    let P := q*p*q + f*a*h^3*a*i
    (f-f*a*h)*(i-h*a*i) = (1-e)-(B*P+P*B) := by
  let q := (1-e)-f*i
  change _ = (1-e)-((b+f*a*i)*(q*p*q+f*a*h^3*a*i)+(q*p*q+f*a*h^3*a*i)*(b+f*a*i))
  have ifi : i*f*i=i := by
    linear_combination (norm := noncomm_ring) ha*i + ei - d*hi - h*di - hi*b
  have fif : f*i*f=f := by
    linear_combination (norm := noncomm_ring) f*ha + fe + bf*h - b*fh - fh*d
  have iq : i*q=0 := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) ie - ifi
  have qf : q*f=0 := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) ef - fif
  have bq : b*q=q*b := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) be-eb-bf*i-f*di
  have qq : q*q=q := by
    have qe : q*(1-e)=q := by
      dsimp [q]
      linear_combination (norm := noncomm_ring) ee - f*ie
    change q*((1-e)-f*i)=q
    linear_combination (norm := noncomm_ring) qe-qf*i
  have hp : b*(q*p*q)+(q*p*q)*b=q := by
    have hp0 : b*p+p*b=q := by dsimp [q]; linear_combination (norm := noncomm_ring) hm
    linear_combination (norm := noncomm_ring) bq*p*q - q*p*bq + q*hp0*q + qq*q + qq
  have dh2 : d*h^2=h^2*d := by
    linear_combination (norm := noncomm_ring) ha*h - h*ha - i*fh + hi*f + eh-he
  have dh3 : d*h^3+h^3*d=h^2 := by
    linear_combination (norm := noncomm_ring) dh2*h + h^2*ha - h*hi*f + h*he
  have hq : q=(1-e)-f*i := rfl
  linear_combination (norm := noncomm_ring) hq + hp + f*a*iq*p*q + q*p*qf*a*i + bf*a*h^3*a*i - f*a*h^3*a*di + f*mc*h^3*a*i + f*a*h^3*mc*i - f*a*dh3*a*i - fh*a*i - f*a*hi
end OMA.S_mo_369017

namespace OMA.S_mo_369017

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem transfer_chain {G : ℤ → Submodule R V} {e d b i f h p t a : Module.End R V}
    (init : Initial G e d b i f h p) (ha : Corner e e a)
    (hleft : a = t - t * h * a) (hright : a = t - a * h * t)
    (hdelta : d * a + a * d + a * i * f * a = 0) :
    let B := b + f * a * i
    let I := i - h * a * i
    let F := f - f * a * h
    let H := h - h * a * h
    B * B = 0 ∧ (d + t) * I = I * B ∧ B * F = F * (d + t) ∧
      I * F = e - ((d + t) * H + H * (d + t)) ∧
      (h * h = 0 → H * I = 0 ∧ F * H = 0) := by
  dsimp only
  have hom : i * f + d * h + h * d = e := by
    rw [init.hom_A]
    abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := noncomm_ring)
      init.b_sq + init.chain_f * a * i - f * a * init.chain_i + f * hdelta * i
  · linear_combination (norm := noncomm_ring)
      init.chain_i - hleft * i - hom * a * i - ha.1 * i - h * a * init.chain_i +
        h * hdelta * i
  · linear_combination (norm := noncomm_ring)
      init.chain_f + f * hright - init.chain_f * a * h + f * a * hom + f * ha.2 -
        f * hdelta * h
  · linear_combination (norm := noncomm_ring)
      hom - hleft * h - h * hright - hom * a * h - h * a * hom - ha.1 * h -
        h * ha.2 + h * hdelta * h
  · intro hh
    constructor
    · linear_combination (norm := noncomm_ring)
        init.h_i - hh * a * i - h * a * init.h_i + h * a * hh * a * i
    · linear_combination (norm := noncomm_ring)
        init.f_h - init.f_h * a * h - f * a * hh + f * a * hh * a * h

private theorem transferredFormula {G : ℤ → Submodule R V} (hg : DirectSum.IsInternal G)
    {e d b i f h p t u : Module.End R V} (X : Initial G e d b i f h p)
    (ht : GradedCorner G e e (-1) t) (hs : (d+t)*(d+t)=0)
    (hl : u*(1+t*h)=1) (hr : (1+t*h)*u=1) : Formula G e d b i f h p t u := by
  obtain ⟨hL,hR,mc,ac⟩ := OMA.M369.perturbId e d i f h t u ht.1 X.d_sq hs X.hom_A hl hr
  obtain ⟨gB,gI,gF,gH,gP⟩ := grades G hg X ht hl hr
  obtain ⟨sqB,cI,cF,hA,hann⟩ := transfer_chain X ac hL hR mc
  have hM := transferredHomotopyM e d b i f h p (u*t) X.projection
    X.i_grade.1.2 X.f_grade.1.1 X.i_grade.1.1 X.f_grade.1.2 X.h_grade.1.1 X.h_grade.1.2
    X.b_grade.1.1 X.b_grade.1.2 X.chain_i X.chain_f X.hom_A X.hom_M X.h_i X.f_h mc
  exact ⟨⟨gB,gI,gF,gH,gP,sqB,cI,cF,hA,hM⟩,hann⟩

end OMA.S_mo_369017

namespace OMA.S_mo_369017.Counterexample

def G (n : ℤ) : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {x | ∀ j : Fin 4, (j.val : ℤ) ≠ n → x j = 0}
  zero_mem' := by intro j hj; rfl
  add_mem' := by
    intro a b ha hb j hj
    change a j + b j = 0
    rw [ha j hj, hb j hj, add_zero]
  smul_mem' := by
    intro c a ha j hj
    change c * a j = 0
    rw [ha j hj, mul_zero]

theorem g_mem {n : ℤ} {x : Fin 4 → ℚ} :
    x ∈ G n ↔ ∀ j : Fin 4, (j.val : ℤ) ≠ n → x j = 0 := Iff.rfl

theorem g_internal : DirectSum.IsInternal G := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hxOther
    ext j
    change x j = 0
    by_cases hj : (j.val : ℤ) = n
    · have hle : (⨆ (m : ℤ) (_ : m ≠ n), G m) ≤
          LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 4 => ℚ) j) := by
        refine iSup_le fun m => iSup_le fun hm y hy => ?_
        exact LinearMap.mem_ker.mpr (g_mem.mp hy j (fun h => hm (h.symm.trans hj)))
      exact LinearMap.mem_ker.mp (hle hxOther)
    · exact g_mem.mp hx j hj
  · apply top_unique
    intro x _
    have hdecomp : x = ∑ j : Fin 4, Pi.single j (x j) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hdecomp]
    apply Submodule.sum_mem
    intro j _
    apply (le_iSup G (j.val : ℤ))
    apply g_mem.mpr
    intro k hk
    change (Pi.single j (x j) : Fin 4 → ℚ) k = 0
    simp [show k ≠ j from fun h =>
      hk (congrArg (fun b : Fin 4 => (b.val : ℤ)) h)]


end OMA.S_mo_369017.Counterexample

namespace OMA.S_mo_369017.Counterexample

private abbrev V₄ := Fin 4 → ℚ
private abbrev E₄ := Module.End ℚ V₄

private def arrow (a b : Fin 4) : E₄ where
  toFun x j := if j = a then x b else 0
  map_add' x y := by
    funext j
    by_cases hj : j = a <;> simp [hj]
  map_smul' r x := by
    funext j
    by_cases hj : j = a <;> simp [hj]

@[simp] private theorem arrow_apply (a b : Fin 4) (x : V₄) (j : Fin 4) :
    arrow a b x j = if j = a then x b else 0 := rfl

private def e : E₄ := arrow 0 0 + arrow 1 1
private def d : E₄ := arrow 0 1
private def b : E₄ := arrow 2 3
private def h : E₄ := arrow 1 0
private def p : E₄ := arrow 3 2

private theorem arrow_degree (a b : Fin 4) (k : ℤ)
    (hab : (a.val : ℤ) = (b.val : ℤ) + k) : Homogeneous G k (arrow a b) := by
  intro n x hx
  rw [g_mem] at hx ⊢
  intro j hj
  by_cases hja : j = a
  · subst j
    simp only [arrow_apply]
    apply hx
    omega
  · simp [hja]

private theorem e_degree : Homogeneous G 0 e := by
  intro n x hx
  unfold e
  rw [LinearMap.add_apply]
  exact (G (n + 0)).add_mem (arrow_degree 0 0 0 (by decide) n x hx)
    (arrow_degree 1 1 0 (by decide) n x hx)

private theorem zero_degree (k : ℤ) : Homogeneous G k (0 : E₄) := by
  intro n x hx
  simpa only [LinearMap.zero_apply] using (G (n+k)).zero_mem

private theorem neg_degree {k : ℤ} {a : E₄} (ha : Homogeneous G k a) :
    Homogeneous G k (-a) := by
  intro n x hx
  simpa only [LinearMap.neg_apply] using (G (n+k)).neg_mem (ha n x hx)

private theorem initial : Initial G e d b 0 0 h p := by
  refine
    { projection := ?_
      projection_degree := e_degree
      d_grade := ⟨⟨?_, ?_⟩, arrow_degree 0 1 (-1) (by decide)⟩
      b_grade := ⟨⟨?_, ?_⟩, arrow_degree 2 3 (-1) (by decide)⟩
      i_grade := ⟨⟨mul_zero _, zero_mul _⟩, zero_degree 0⟩
      f_grade := ⟨⟨mul_zero _, zero_mul _⟩, zero_degree 0⟩
      h_grade := ⟨⟨?_, ?_⟩, arrow_degree 1 0 1 (by decide)⟩
      p_grade := ⟨⟨?_, ?_⟩, arrow_degree 3 2 1 (by decide)⟩
      d_sq := ?_
      b_sq := ?_
      chain_i := by simp
      chain_f := by simp
      hom_A := ?_
      hom_M := ?_
      h_i := by simp
      f_h := by simp }
  all_goals
    ext x j
    fin_cases j <;> simp [e, d, b, h, p, Module.End.mul_apply, Module.End.one_apply]

set_option maxHeartbeats 600000 in
/-- Two contractible pairs on disjoint degrees cease to be homotopy equivalent
when the perturbation cancels the differential on the first pair. -/
theorem negative :
    ¬ (∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
      (G : ℤ → Submodule R V), DirectSum.IsInternal G →
      ∀ (e d b i f h p t : Module.End R V), Initial G e d b i f h p →
        f * i ≠ 1 - e → GradedCorner G e e (-1) t → d * t + t * d = 0 → t * t = 0 →
        ∃ B I F H P, Transfer G e (d + t) B I F H P) := by
  intro allTransfer
  have ht : GradedCorner G e e (-1) (-d) := by
    refine ⟨⟨?_, ?_⟩, neg_degree initial.d_grade.2⟩
    all_goals
      ext x j
      fin_cases j <;> simp [e, d, Module.End.mul_apply]
  let x : V₄ := fun j => if j = 0 then 1 else 0
  have hx : x ∈ G 0 := by
    rw [g_mem]
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      exact (hj rfl).elim
    · exact if_neg hj0
  have hne : (0 : E₄) * 0 ≠ 1 - e := by
    intro heq
    have hor := congrArg (fun A : E₄ => A (fun _ => 1) 2) heq
    norm_num [e, Module.End.one_apply, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide] at hor
  have hPerturbation :
      d * (-d) + (-d) * d = 0 ∧ (-d) * (-d) = 0 := by
    constructor <;> (ext x j; fin_cases j <;> simp [d, Module.End.mul_apply])
  obtain ⟨B, I, F, H, P, hT⟩ :=
    allTransfer G g_internal e d b 0 0 h p (-d) initial hne ht
      hPerturbation.1 hPerturbation.2
  have hFx : F x = 0 := by
    have hm : F x ∈ G 0 := by simpa using hT.F_grade.2 0 x hx
    rw [g_mem] at hm
    have hc := congrArg (fun A : E₄ => A x 0) hT.F_grade.1.1
    have hz : F x 0 = 0 := by
      simpa [e, Module.End.mul_apply, Module.End.one_apply] using hc.symm
    funext j
    fin_cases j
    · exact hz
    all_goals
      apply hm
      decide
  have heq := congrArg (fun A : E₄ => A x 0) hT.hom_A
  norm_num [e, x, Module.End.mul_apply, hFx] at heq


end OMA.S_mo_369017.Counterexample
   
theorem OMA.solution : type_of% @OMA.S_mo_369017.main := by
  constructor
  · intro R V _ _ _ G hg e d b i f h p t u X ht hs hl hr
    exact OMA.S_mo_369017.transferredFormula hg X ht hs hl hr
  · exact OMA.S_mo_369017.Counterexample.negative
