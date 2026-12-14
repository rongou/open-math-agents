import OMAStatements.S_mo_233856

open OMA.S_mo_233856
open MvPolynomial

namespace OMA.P_mo_233856

variable {K : Type*} [Field K] {N : ℕ}

abbrev I (N : ℕ) := Fin (N+1)
abbrev P (K : Type*) [Field K] (N : ℕ) := MvPolynomial (Fin 3 × I N) K

noncomputable def T (a : Fin 3) (i : I N) : P K N := X (a,i)

def det {R : Type*} [CommRing R] (u v : I N → R) (j k : I N) :=
  u j * v k - u k * v j

lemma pair_ne (x y : Point K N) (h : x ≠ y) :
    ∃ j k, det x.rep y.rep j k ≠ 0 := by
  by_contra! hh
  have hy : ∃ k, y.rep k ≠ 0 := by
    by_contra! hc
    exact y.rep_nonzero (funext hc)
  obtain ⟨k,hk⟩ := hy
  apply h
  rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨x.rep k / y.rep k, ?_⟩
  funext j
  change (x.rep k / y.rep k) * y.rep j = x.rep j
  field_simp [hk]
  have hhj := hh j k
  unfold det at hhj
  linear_combination -hhj

lemma secant_lin {a b c : Coordinates K N} {ha : a ≠ 0} {hb : b ≠ 0} {hc : c ≠ 0}
    (h : OnSecant (Projectivization.mk K a ha) (Projectivization.mk K b hb)
      (Projectivization.mk K c hc)) :
    ∃ s t : K, ∀ i, c i = s * a i + t * b i := by
  have hh := h.2
  simp only [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hh
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hh
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨s,t,fun i => (congrFun he i).symm⟩

lemma closed_eval {X Y : Set (Point K N)} {p : Fin 3 → Point K N}
    (h : secantIncidenceClosure X Y p) (q : P K N)
    (hq : ∀ v ∈ secantRepresentatives X Y, eval v q = 0) :
    eval (Function.uncurry (fun i => (p i).rep)) q = 0 :=
  h.2.2 q hq

lemma scaled_vanish {X : Set (Point K N)} {f : MvPolynomial (I N) K}
    (hf : f ∈ coneIdeal X) {a : Coordinates K N} {ha : a ≠ 0}
    (h : Projectivization.mk K a ha ∈ X) {s : K} (hs : s ≠ 0) :
    eval (s • a) f = 0 := by
  apply hf
  have hn : s • a ≠ 0 := smul_ne_zero hs ha
  refine ⟨hn, ?_⟩
  have he : Projectivization.mk K (s • a) hn = Projectivization.mk K a ha :=
    (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨s,rfl⟩
  rwa [he]

lemma divided (A B : I N → P K N) (f : MvPolynomial (I N) K) :
    ∃ D : I N → P K N, (∀ v,
      eval (fun i => eval v (A i)) f - eval (fun i => eval v (B i)) f =
        ∑ i, (eval v (A i) - eval v (B i)) * eval v (D i)) ∧
      (∀ v, (∀ i, eval v (A i) = eval v (B i)) → ∀ i,
        eval v (D i) = eval (fun i => eval v (A i)) (pderiv i f)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _ => 0, by simp, by simp [pderiv_C]⟩
  | add f g hf hg =>
    obtain ⟨D,hD,hD'⟩ := hf
    obtain ⟨E,hE,hE'⟩ := hg
    refine ⟨fun i => D i + E i, ?_, ?_⟩
    · intro v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ← hD, ← hE]
      ring
    · intro v h i
      simp [hD' v h i, hE' v h i]
  | mul_X f j hf =>
    obtain ⟨D,hD,hD'⟩ := hf
    let F := eval₂Hom C B f
    have hF (v : Fin 3 × I N → K) : eval v F = eval (fun i => eval v (B i)) f := by
      unfold F
      rw [map_eval₂Hom]
      congr 1
      ext a <;> simp [eval₂Hom_X']
    refine ⟨fun i => D i * A j + if i = j then F else 0, ?_, ?_⟩
    · intro v
      simp only [map_mul, eval_X, map_add, apply_ite (eval v), map_zero, mul_add,
        Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, ← hD, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hF]
      ring
    · intro v h i
      simp only [map_add, map_mul, hD' v h i, apply_ite (eval v), map_zero,
        hF, pderiv_mul, eval_X]
      have he : (fun i => eval v (B i)) = (fun i => eval v (A i)) := funext fun i => (h i).symm
      rw [he]
      by_cases hij : i = j
      · subst i
        simp
      · simp [hij, pderiv_X_of_ne (Ne.symm hij)]

end OMA.P_mo_233856

open OMA.P_mo_233856

theorem OMA.solution : type_of% @OMA.S_mo_233856.main := by
  classical
  intro K _ _ N X Y hYX hproj hsX hsY z hz hn
  obtain ⟨p,hp,rfl⟩ := hz
  let x := p 0
  let y := p 1
  let z := p 2
  have hx : x ∈ X := hp.1
  have hy : y ∈ Y := hp.2.1
  let v := Function.uncurry (fun i => (p i).rep)
  have hmin (j k i : I N) :
      det x.rep y.rep j k * z.rep i =
        det z.rep y.rep j k * x.rep i - det z.rep x.rep j k * y.rep i := by
    let q : P K N := det (T 0) (T 1) j k * T 2 i -
      (det (T 2) (T 1) j k * T 0 i - det (T 2) (T 0) j k * T 1 i)
    apply sub_eq_zero.mp
    have hq := closed_eval hp q (by
      intro w hw
      obtain ⟨hw, h0,h1,hh⟩ := hw
      obtain ⟨s,t,hh'⟩ := secant_lin hh
      simp only [q, det, T, map_sub, map_mul, eval_X]
      simp only [Function.curry] at hh'
      rw [hh' i, hh' j, hh' k]
      ring)
    simpa [q, det, T, x, y, z, Function.uncurry] using hq
  have he : x = y := by
    by_contra hne
    obtain ⟨j,k,hjk⟩ := pair_ne x y hne
    apply hn
    refine ⟨x,hx,y,hy,hne,?_⟩
    rw [Projectivization.submodule_eq z, Projectivization.submodule_eq x,
      Projectivization.submodule_eq y, Submodule.span_singleton_le_iff_mem]
    apply Submodule.mem_sup.mpr
    refine ⟨(det z.rep y.rep j k / det x.rep y.rep j k) • x.rep,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      (- det z.rep x.rep j k / det x.rep y.rep j k) • y.rep,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩, ?_⟩
    funext i
    change (det z.rep y.rep j k / det x.rep y.rep j k) * x.rep i +
      (-det z.rep x.rep j k / det x.rep y.rep j k) * y.rep i = z.rep i
    field_simp [hjk]
    linear_combination -(hmin j k i)
  have hzy : z ≠ y := by
    intro h
    have hnon : (secantRepresentatives X Y).Nonempty := by
      by_contra! hnone
      have hh := closed_eval hp (1 : P K N) (by simp [hnone])
      simpa using hh
    obtain ⟨w,hw⟩ := hnon
    obtain ⟨hw,h0,h1,hsec⟩ := hw
    have hall (a : Point K N) (ha : a ∈ X) : a = y := by
      by_contra hne
      exact hn ⟨a,ha,y,hy,hne,by change z.submodule ≤ _; rw [h]; exact le_sup_right⟩
    exact hsec.1 ((hall _ h0).trans (hall _ (hYX h1)).symm)
  obtain ⟨j,k,hjk⟩ := pair_ne z y hzy
  let c := (det z.rep y.rep j k)⁻¹
  let A : I N → P K N := fun i => C c * det (T 2) (T 1) j k * T 0 i
  let B : I N → P K N := fun i => C c * det (T 2) (T 0) j k * T 1 i
  have hA (i : I N) : eval v (A i) = y.rep i := by
    simp only [v,A,T,det,map_mul,map_sub,eval_C,eval_X,Function.uncurry]
    change c * det z.rep y.rep j k * x.rep i = _
    rw [he]
    simp [c, hjk]
  have hB (i : I N) : eval v (B i) = y.rep i := by
    simp only [v,B,T,det,map_mul,map_sub,eval_C,eval_X,Function.uncurry]
    change c * det z.rep x.rep j k * y.rep i = _
    rw [he]
    simp [c, hjk]
  refine ⟨y,hy,?_⟩
  intro f hf
  obtain ⟨D,hD,hD'⟩ := divided A B f
  let q := det (T 2) (T 1) j k * det (T 2) (T 0) j k *
      ∑ i, T 2 i * D i
  have hq := closed_eval hp q (by
    intro w hw
    obtain ⟨hw,h0,h1,hsec⟩ := hw
    obtain ⟨s,t,hl⟩ := secant_lin hsec
    let a := Function.curry w 0
    let b := Function.curry w 1
    let d := Function.curry w 2
    change ∀ i, d i = s * a i + t * b i at hl
    have ea (i : I N) : eval w (A i) = (c * det d b j k) * a i := by
      simp [A,T,det,a,b,d,Function.curry]
    have eb (i : I N) : eval w (B i) = (c * det d a j k) * b i := by
      simp [B,T,det,a,b,d,Function.curry]
    simp only [q, det, T, map_mul, map_sub, map_sum, eval_X]
    change det d b j k * det d a j k * (∑ i, d i * eval w (D i)) = 0
    by_cases hn1 : det d b j k = 0
    · simp [hn1]
    by_cases hn2 : det d a j k = 0
    · simp [hn2]
    have hc : c ≠ 0 := inv_ne_zero hjk
    have hfa : eval (fun i => eval w (A i)) f = 0 := by
      simp_rw [ea]
      exact scaled_vanish hf h0 (mul_ne_zero hc hn1)
    have hfb : eval (fun i => eval w (B i)) f = 0 := by
      simp_rw [eb]
      exact scaled_vanish hf (hYX h1) (mul_ne_zero hc hn2)
    have hd : det a b j k ≠ 0 := by
      intro hh
      apply hn1
      unfold det at *
      rw [hl j, hl k]
      linear_combination s * hh
    have hh (i : I N) : eval w (A i) - eval w (B i) = (c * det a b j k) * d i := by
      rw [ea, eb]
      unfold det
      rw [hl i, hl j, hl k]
      ring
    have hsum := hD w
    rw [hfa,hfb,sub_self] at hsum
    simp_rw [hh,mul_assoc,← Finset.mul_sum] at hsum
    have hzero := (mul_eq_zero.mp ((mul_eq_zero.mp hsum.symm).resolve_left hc)).resolve_left hd
    simp [hzero])
  have hq' : det z.rep y.rep j k * det z.rep x.rep j k *
      (∑ i, z.rep i * eval v (D i)) = 0 := by
    simpa [q,det,T,v,x,y,z, Function.uncurry] using hq
  rw [he] at hq'
  have hsum := (mul_eq_zero.mp hq').resolve_left (mul_ne_zero hjk hjk)
  have hde (i : I N) : eval v (D i) = eval y.rep (pderiv i f) := by
    rw [hD' v (fun i => (hA i).trans (hB i).symm) i]
    rw [show (fun i => eval v (A i)) = y.rep from _root_.funext hA]
  simpa only [hde,mul_comm] using hsum
