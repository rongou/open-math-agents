import OMAReductions.R_oeis_a295344_R1

/-! The two boundary sites of a closed disk determine its center up to reflection
in their midpoint. Lattice point counts consequently need only one of the two
centers. This is the boundary-event idea also used in the TriangleSweep programs
on OEIS A295344. Here the incidence test uses only integer quadratic comparisons.
The finite Helly formulation is due to @nixhound. -/
namespace LatticeChord
open Finset Set

/-- On a connected family of centers, pass from a covering disk to a disk at
which the largest site distance is exactly r. Keep the attaining site. -/
theorem first_contact {P : Type*} [PseudoMetricSpace P] (S : Finset P)
    (hs : S.Nonempty) (U : Set P) (hu : IsPreconnected U)
    (a b : P) (ha : a∈U) (hb : b∈U) (r : ℝ)
    (fits : ∀ p∈S,dist a p≤r) (out : ∃ p∈S,r≤dist b p) :
    ∃ c∈U, (∀ p∈S,dist c p≤r) ∧ ∃ p∈S,dist c p=r := by
  let f (z : P) := S.sup' hs (dist z)
  have cont : Continuous f := Continuous.finset_sup'_apply hs (fun i _ => continuous_id.dist continuous_const)
  obtain ⟨p,hp,far⟩ := out
  have ha' : f a≤r := Finset.sup'_le hs _ fits
  have hb' : r≤f b := far.trans (Finset.le_sup' _ hp)
  obtain ⟨c,hc,eq⟩ := hu.intermediate_value ha hb cont.continuousOn ⟨ha',hb'⟩
  obtain ⟨p,hp,hmax⟩ := S.exists_mem_eq_sup' hs (dist c)
  exact ⟨c,hc,fun z hz => (Finset.le_sup' (dist c) hz).trans eq.le,p,hp,hmax.symm.trans eq⟩

/-- Move away from q along the ray through p, by distance r past p. -/
theorem across {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) (ne : p≠q) (r : ℝ) (hr : 0≤r) :
    ∃ b, dist b p=r ∧ r<dist b q := by
  have h : 0<‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let t := r/‖p-q‖
  have ht : 0≤t := div_nonneg hr h.le
  have mul : t*‖p-q‖=r := div_mul_cancel₀ _ h.ne'
  refine ⟨p + t • (p-q),?_,?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,mul]
  · have eq : p+t • (p-q)-q = (t+1) • (p-q) := by rw [add_smul,one_smul];abel
    rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤t+1),add_mul,mul]
    linarith

/-- Any finite configuration of at least two distinct sites in a closed disk
can be covered at the same radius with two of its sites on the boundary.
Used twice, the intermediate value theorem includes tangency and multiple hits. -/
theorem two_pins {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dim : 1<Module.rank ℝ E) (S : Finset E) (hs : 1<S.card)
    (a : E) (r : ℝ) (hr : 0≤r) (fits : ∀ p∈S,dist a p≤r) :
    ∃ c, (∀ p∈S,dist c p≤r) ∧ ∃ p∈S,∃ q∈S,p≠q ∧ dist c p=r ∧ dist c q=r := by
  classical
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp hs
  obtain ⟨y,_,far⟩ := across p q ne r hr
  obtain ⟨b,_,hcover,u,hu,touch⟩ := first_contact S ⟨p,hp⟩ univ isPreconnected_univ
    a y (mem_univ _) (mem_univ _) r fits ⟨q,hq,far.le⟩
  obtain ⟨v,hv,vu⟩ := S.exists_mem_ne hs u
  obtain ⟨z,hz,far'⟩ := across u v vu.symm r hr
  have hv' : v∈S.erase u := Finset.mem_erase.mpr ⟨vu,hv⟩
  obtain ⟨c,hc,cover,w,hw,endw⟩ := first_contact (S.erase u) ⟨v,hv'⟩ (Metric.sphere u r)
    (isPreconnected_sphere dim u r) b z touch hz r
    (fun p hp => hcover p (Finset.mem_of_mem_erase hp)) ⟨v,hv',far'.le⟩
  exact ⟨c,fun p hp => by
    by_cases h : p=u
    · exact h ▸ hc.le
    · exact cover p (Finset.mem_erase.mpr ⟨h,hp⟩),
    u,hu,w,Finset.mem_of_mem_erase hw,(Finset.ne_of_mem_erase hw).symm,hc,endw⟩

/-- Center reconstruction from two contacts. The signed factor t reverses
under reflection in the midpoint of the two sites. -/
theorem center_from_contacts (a b x y r : ℝ) (hd : 0<a^2+b^2)
    (origin : x^2+y^2=r^2) (other : (x-a)^2+(y-b)^2=r^2) :
    ∃ t, 2*x=a-b*t ∧ 2*y=b+a*t ∧ (a^2+b^2)*t^2=4*r^2-(a^2+b^2) := by
  let D := a^2+b^2
  have pos : 0<D := hd
  have dot : 2*(a*x+b*y)=D := by dsimp [D]; linarith only [origin,other]
  let t := 2*(a*y-b*x)/D
  have hx : 2*x=a-b*t := by
    dsimp [t];field_simp;dsimp [D] at *;linear_combination a*dot
  have hy : 2*y=b+a*t := by
    dsimp [t];field_simp;dsimp [D] at *;linear_combination b*dot
  refine ⟨t,hx,hy,?_⟩
  have e : (2*x)^2+(2*y)^2=4*r^2 := by nlinarith only [origin]
  rw [hx,hy] at e
  nlinarith only [e]

/-- Square the radical comparison with separate signs. Equalities are included
on both branches since the disk is closed. -/
theorem signed_test (k c D F t : ℝ) (hd : 0<D) (ht : 0≤t) (hf : F=D*t^2) :
    k≤c*t ↔ if 0≤c then k≤0 ∨ k^2*D≤c^2*F
              else k≤0 ∧ c^2*F≤k^2*D := by
  have eq : c^2*F=(c*t)^2*D := by rw [hf];ring
  rw [eq]
  simp only [mul_le_mul_iff_left₀ hd]
  split_ifs with hc
  · have hct := mul_nonneg hc ht
    by_cases hk : k≤0
    · simp [hk,hk.trans hct]
    · simp [hk,sq_le_sq₀ (le_of_not_ge hk) hct]
  · have hct := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) ht
    by_cases hk : k≤0
    · have hsq := sq_le_sq₀ (neg_nonneg.mpr hct) (neg_nonneg.mpr hk)
      simpa only [neg_sq,neg_le_neg_iff, hk,true_and] using hsq.symm
    · simp [hk, show ¬ k≤c*t from fun h => hk (h.trans hct)]

/-- The nonnegative center of the chord (0,0)--(a,b) covers exactly the
sites satisfying the integer score test. -/
theorem site_test (a b u v n : ℤ)
    (hd : 0<a^2+b^2)
    (t : ℝ) (ht : 0≤t) (ht2 : ((a:ℝ)^2+(b:ℝ)^2)*t^2=4*(n:ℝ)^2-((a:ℝ)^2+(b:ℝ)^2)) :
    let D := a^2+b^2
    let F := 4*n^2-D
    let K := u^2+v^2-u*a-v*b
    let C := a*v-b*u
    ((u:ℝ)-(a-b*t)/2)^2+((v:ℝ)-(b+a*t)/2)^2≤(n:ℝ)^2 ↔
      (if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D) := by
  intro D F K C
  have hD : 0<(D:ℝ) := by exact_mod_cast hd
  have hF : (F:ℝ)=(D:ℝ)*t^2 := by dsimp [D,F];push_cast;linarith only [ht2]
  have threshold : ((u:ℝ)-(a-b*t)/2)^2+((v:ℝ)-(b+a*t)/2)^2≤(n:ℝ)^2 ↔
      (K:ℝ)≤(C:ℝ)*t := by
    dsimp [K,C];push_cast
    constructor <;> intro H <;> nlinarith only [H,ht2]
  rw [threshold,signed_test _ _ _ _ _ hD ht hF]
  split_ifs <;> norm_cast at *
/-- Transfer the two boundary contacts back to the original integer sites. -/
theorem lattice_contacts (n : ℕ) (S : Finset (ℤ × ℤ)) (hs : 1<S.card)
    (w : ℝ × ℝ) (hw : ∀ p∈S,((p.1:ℝ)-w.1)^2+((p.2:ℝ)-w.2)^2≤(n:ℝ)^2) :
    ∃ c : ℝ × ℝ, (∀ p∈S,((p.1:ℝ)-c.1)^2+((p.2:ℝ)-c.2)^2≤(n:ℝ)^2) ∧
      ∃ p∈S,∃ q∈S,p≠q ∧ ((p.1:ℝ)-c.1)^2+((p.2:ℝ)-c.2)^2=(n:ℝ)^2 ∧
        ((q.1:ℝ)-c.1)^2+((q.2:ℝ)-c.2)^2=(n:ℝ)^2 := by
  classical
  let pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
  have inj : Function.Injective pt := by
    intro p q eq
    have h0 : (p.1:ℝ)=q.1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) eq
    have h1 : (p.2:ℝ)=q.2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) eq
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
  have geom (c : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
      dist c (pt p)^2=((p.1:ℝ)-c 0)^2+((p.2:ℝ)-c 1)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    simp [pt,Fin.sum_univ_two,Real.dist_eq,sq_abs,sub_sq_comm]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1,w.2]
  have fit : ∀ z∈S.image pt,dist a z≤(n:ℝ) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    apply (sq_le_sq₀ dist_nonneg (Nat.cast_nonneg n)).mp
    rw [geom];exact hw p hp
  have dim : 1<Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin];norm_num
  have size : 1<(S.image pt).card := by rwa [Finset.card_image_of_injective _ inj]
  obtain ⟨c,cover,u,hu,v,hv,uv,du,dv⟩ := two_pins dim _ size a _ (Nat.cast_nonneg n) fit
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨(c 0,c 1),fun z hz => ?_,p,hp,q,hq,(fun h => uv (congrArg pt h)),?_,?_⟩
  · rw [←geom];exact pow_le_pow_left₀ dist_nonneg (cover _ (Finset.mem_image_of_mem pt hz)) _
  · rw [←geom,du]
  · rw [←geom,dv]

/-- Every admissible set in the parent's box with two contacts embeds in the
integer score of one chord. For the negative center t use z ↦ q-z instead
of z ↦ z-p. These two maps are injective even when endpoints are diametrical. -/
theorem score_upper (n : ℕ) (S : Finset (ℤ × ℤ))
    (bounds : ∀ z∈S, 0≤z.1 ∧ z.1≤2*(n:ℤ) ∧ 0≤z.2 ∧ z.2≤2*(n:ℤ))
    (hs : 1<S.card) (w : ℝ × ℝ)
    (hw : ∀ p∈S,((p.1:ℝ)-w.1)^2+((p.2:ℝ)-w.2)^2≤(n:ℝ)^2) :
  let good (n : ℕ) (e z : ℤ × ℤ) :=
    let D := e.1^2+e.2^2
    let F := 4*(n:ℤ)^2-D
    let K := z.1^2+z.2^2-z.1*e.1-z.2*e.2
    let C := e.1*z.2-e.2*z.1
    if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D
  let V (n : ℕ) := (Finset.Icc (-(2*(n:ℤ))) (2*n)).product (Finset.Icc (-(2*(n:ℤ))) (2*n))
  let chords (n : ℕ) := (V n).filter (fun e => 0<e.1^2+e.2^2 ∧ e.1^2+e.2^2≤4*(n:ℤ)^2)
  S.card ≤ (chords n).sup (fun e => ((V n).filter (good n e)).card) := by
  intro good V chords
  obtain ⟨c,cover,p,hp,q,hq,pq,op,oq⟩ := lattice_contacts n S hs w hw
  let a := q.1-p.1
  let b := q.2-p.2
  let x := c.1-(p.1:ℝ)
  let y := c.2-(p.2:ℝ)
  have di : 0<a^2+b^2 := by
    by_contra! h
    have h1 : a=0 := by by_contra ha;nlinarith [sq_nonneg b,sq_pos_of_ne_zero ha]
    have h2 : b=0 := by by_contra hb;nlinarith [sq_nonneg a,sq_pos_of_ne_zero hb]
    exact pq (Prod.ext (by dsimp [a] at h1;omega) (by dsimp [b] at h2;omega))
  have dr : 0<(a:ℝ)^2+(b:ℝ)^2 := by exact_mod_cast di
  have origin : x^2+y^2=(n:ℝ)^2 := by dsimp [x,y];nlinarith only [op]
  have other : (x-a)^2+(y-b)^2=(n:ℝ)^2 := by dsimp [x,y,a,b];push_cast;nlinarith only [oq]
  obtain ⟨t,hx,hy,ht⟩ := center_from_contacts a b x y n dr origin other
  have hi : a^2+b^2≤4*(n:ℤ)^2 := by
    have non := mul_nonneg dr.le (sq_nonneg t)
    exact_mod_cast (show (a:ℝ)^2+(b:ℝ)^2≤4*(n:ℝ)^2 by linarith)
  have pb := bounds p hp
  have qb := bounds q hq
  have ch : (a,b)∈chords n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩,di,hi⟩
    · simp [a,Finset.mem_Icc];omega
    · simp [b,Finset.mem_Icc];omega
  let f (z : ℤ × ℤ) := if 0≤t then z-p else q-z
  have inj : Function.Injective f := by
    intro z z' e
    dsimp [f] at e
    split_ifs at e <;> simpa using e
  apply le_trans _ (Finset.le_sup (f:=fun e => ((V n).filter (good n e)).card) ch)
  rw [←Finset.card_image_of_injective S inj]
  apply Finset.card_le_card
  intro e he
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
  have zb := bounds z hz
  have coverz := cover z hz
  have bounds' : f z∈V n := by
    apply Finset.mem_product.mpr
    dsimp [f];split_ifs <;> simp only [Prod.fst_sub,Prod.snd_sub,Finset.mem_Icc] <;> omega
  apply Finset.mem_filter.mpr ⟨bounds',?_⟩
  by_cases sign : 0≤t
  · simp only [f,if_pos sign]
    apply (site_test a b (z.1-p.1) (z.2-p.2) n di t sign ht).mp
    push_cast
    dsimp [x,y] at hx hy
    rw [←hx,←hy]
    nlinarith only [coverz]
  · simp only [f,if_neg sign]
    have ht' : ((a:ℝ)^2+(b:ℝ)^2)*(-t)^2=4*(n:ℝ)^2-((a:ℝ)^2+(b:ℝ)^2) := by simpa using ht
    apply (site_test a b (q.1-z.1) (q.2-z.2) n di (-t) (by linarith) ht').mp
    push_cast
    have hx' : (a:ℝ)-b*(-t)=2*((q.1:ℝ)-c.1) := by dsimp [a,x] at *;push_cast at *;linarith
    have hy' : (b:ℝ)+a*(-t)=2*((q.2:ℝ)-c.2) := by dsimp [b,y] at *;push_cast at *;linarith
    rw [hx',hy']
    nlinarith only [coverz]
open OMA.S_oeis_a295344

/-- For the original real-center extremum, the integer maximum formula is
unconditional. The bounded-rational re-embedding only enters the transfer
back to the assigned three-site-certificate problem. We reuse @nixhound's
translation into the (2n+1)-by-(2n+1) box. -/
theorem exact_chord_max (n : ℕ) :
  let good (n : ℕ) (e z : ℤ × ℤ) :=
    let D := e.1^2+e.2^2
    let F := 4*(n:ℤ)^2-D
    let K := z.1^2+z.2^2-z.1*e.1-z.2*e.2
    let C := e.1*z.2-e.2*z.1
    if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D
  let V (n : ℕ) := (Finset.Icc (-(2*(n:ℤ))) (2*n)).product (Finset.Icc (-(2*(n:ℤ))) (2*n))
  let chords (n : ℕ) := (V n).filter (fun e => 0<e.1^2+e.2^2 ∧ e.1^2+e.2^2≤4*(n:ℤ)^2)
  maximumCount n = max 1 ((chords n).sup (fun e => ((V n).filter (good n e)).card)) := by
  classical
  intro good V chords
  let inside (n : ℕ) (c : ℝ × ℝ) (p : ℤ × ℤ) : Prop :=
    ((p.1:ℝ)-c.1)^2 + ((p.2:ℝ)-c.2)^2 ≤ (n:ℝ)^2
  let box (n : ℕ) : Finset (ℤ × ℤ) :=
    (Finset.Icc 0 (2*(n:ℤ))).product (Finset.Icc 0 (2*(n:ℤ)))

  have axis {u v : ℝ} {a : ℤ} {n : ℕ}
      (h : ((a:ℝ)-u)^2+v^2 ≤ (n:ℝ)^2) :
      a - ⌈u-n⌉ ∈ Finset.Icc (0:ℤ) (2*(n:ℤ)) := by
    have h₁ : u-n ≤ (a:ℝ) := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < u-a by linarith)]
    have h₂ : (a:ℝ) ≤ u+n := by
      by_contra! hh
      nlinarith [sq_nonneg v, mul_self_lt_mul_self (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) < a-u by linarith)]
    have hlo := Int.ceil_le.mpr h₁
    have hhi : (a:ℝ) ≤ ⌈u-n⌉ + 2*(n:ℝ) := by linarith [Int.le_ceil (u-n)]
    have hhi' : a ≤ ⌈u-n⌉ + 2*(n:ℤ) := by exact_mod_cast hhi
    simp only [Finset.mem_Icc]
    omega

  have normal (n : ℕ) (c : ℝ × ℝ) :
      ∃ (s : Finset (ℤ × ℤ)) (w : ℝ × ℝ), s ⊆ box n ∧
        (∀ p ∈ s, inside n w p) ∧ s.card = pointCount n c.1 c.2 ∧
        {p | inside n c p}.Finite := by
    classical
    let a := ⌈c.1-n⌉
    let b := ⌈c.2-n⌉
    let w : ℝ × ℝ := (c.1-a,c.2-b)
    let s := (box n).filter (inside n w)
    let shift (p : ℤ × ℤ) : ℤ × ℤ := (p.1+a,p.2+b)
    have he (p : ℤ × ℤ) : inside n c (shift p) ↔ inside n w p := by
      simp only [inside,shift,w, Int.cast_add]
      ring_nf
    have hset : {p | inside n c p} = shift '' (↑s : Set _) := by
      ext p
      constructor
      · intro hp
        change ((p.1:ℝ)-c.1)^2+((p.2:ℝ)-c.2)^2 ≤ (n:ℝ)^2 at hp
        let q : ℤ × ℤ := (p.1-a,p.2-b)
        have hq : shift q = p := by simp [shift,q]
        refine ⟨q,mem_filter.mpr ⟨mem_product.mpr ⟨axis hp,axis (v := (p.1:ℝ)-c.1) (by linarith only [hp])⟩,
          (he q).mp (hq ▸ hp)⟩,hq⟩
      · rintro ⟨q,hq,rfl⟩
        exact (he q).mpr (mem_filter.mp hq).2
    have hinj : Function.Injective shift := by
      rintro ⟨x,y⟩ ⟨u,v⟩ hh
      simpa [shift] using hh
    refine ⟨s,w,filter_subset ..,fun p hp => (mem_filter.mp hp).2,?_,?_⟩
    · change s.card = {p | inside n c p}.ncard
      rw [hset,Set.ncard_image_of_injective _ hinj,Set.ncard_coe_finset]
    · rw [hset]
      exact s.finite_toSet.image _
  let M := (chords n).sup (fun e => ((V n).filter (good n e)).card)
  have up (c : ℝ × ℝ) : pointCount n c.1 c.2 ≤ max 1 M := by
    obtain ⟨s,w,boxs,cover,hcard,_⟩ := normal n c
    rw [←hcard]
    by_cases small : s.card≤1
    · exact small.trans (le_max_left _ _)
    apply le_trans _ (le_max_right 1 M)
    apply score_upper n s _ (by omega) w cover
    intro z hz
    obtain ⟨x,y⟩ := Finset.mem_product.mp (boxs hz)
    exact ⟨(Finset.mem_Icc.mp x).1,(Finset.mem_Icc.mp x).2,Finset.mem_Icc.mp y⟩
  have bdd : BddAbove (Set.range fun c : ℝ × ℝ => pointCount n c.1 c.2) :=
    ⟨max 1 M,Set.forall_mem_range.mpr up⟩
  have attain (c : ℝ × ℝ) (s : Finset (ℤ × ℤ)) (cover : ∀ p∈s, inside n c p) :
      s.card ≤ maximumCount n := by
    obtain ⟨_,_,_,_,_,ff⟩ := normal n c
    apply le_trans _ (le_csSup bdd (Set.mem_range_self c))
    change s.card ≤ {p | inside n c p}.ncard
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun p hp => cover p hp) ff
  apply le_antisymm (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr up))
  apply max_le
  · have one := attain (0,0) {(0,0)} (by intro p hp;obtain rfl := Finset.mem_singleton.mp hp;simp [inside])
    change 1 ≤ maximumCount n
    simpa using one
  · apply Finset.sup_le
    intro e he
    obtain ⟨_,hd,hf⟩ := Finset.mem_filter.mp he
    let D : ℝ := (e.1:ℝ)^2+(e.2:ℝ)^2
    let F : ℝ := 4*(n:ℝ)^2-D
    have pos : 0<D := by dsimp [D];exact_mod_cast hd
    have nn : 0≤F := by
      apply sub_nonneg.mpr
      dsimp [D];exact_mod_cast hf
    let t := Real.sqrt (F/D)
    have ht : 0≤t := Real.sqrt_nonneg _
    have ht2 : D*t^2=F := by
      dsimp only [t]
      rw [Real.sq_sqrt (div_nonneg nn pos.le)]
      field_simp
    let c : ℝ × ℝ := ((e.1-e.2*t)/2,(e.2+e.1*t)/2)
    apply attain c
    intro z hz
    apply (site_test e.1 e.2 z.1 z.2 (n:ℤ) hd t ht (by simpa only [Int.cast_natCast] using ht2)).mpr
    exact (Finset.mem_filter.mp hz).2

/-- The triple Helly step for closed Euclidean disks, from @nixhound's parent
reduction. Converting a rational certificate to a real center only uses d>0. -/
theorem center_of_triples (n : ℕ) (s : Finset (ℤ × ℤ))
    (h : ∀ t ⊆ s, t.card≤3 → ∃ d u v : ℕ,0<d ∧ ∀ z∈t,
      ((d:ℤ)*z.1-u)^2+((d:ℤ)*z.2-v)^2≤((n:ℤ)*d)^2) :
    ∃ c : ℝ × ℝ, ∀ z∈s,((z.1:ℝ)-c.1)^2+((z.2:ℝ)-c.2)^2≤(n:ℝ)^2 := by
  let inside (n : ℕ) (c : ℝ × ℝ) (p : ℤ × ℤ) := ((p.1:ℝ)-c.1)^2+((p.2:ℝ)-c.2)^2≤(n:ℝ)^2
  have helly (n : ℕ) (s : Finset (ℤ × ℤ))
      (h : ∀ t ⊆ s, t.card ≤ 3 → ∃ w, ∀ p ∈ t, inside n w p) :
      ∃ w, ∀ p ∈ s, inside n w p := by
    let pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1:ℝ),(p.2:ℝ)]
    let F (p : ℤ × ℤ) := Metric.closedBall (pt p) (n:ℝ)
    have he (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
        x ∈ F p ↔ inside n (x 0,x 1) p := by
      change dist x (pt p) ≤ (n:ℝ) ↔ _
      rw [← sq_le_sq₀ dist_nonneg (Nat.cast_nonneg n),EuclideanSpace.dist_sq_eq]
      simp [inside,Fin.sum_univ_two,pt,Real.dist_eq,sq_abs,sub_sq_comm]
    obtain ⟨x,hx⟩ := Convex.helly_theorem' (F := F) (s := s)
      (fun p _ => convex_closedBall (pt p) (n:ℝ)) (fun t ht hcard => by
        obtain ⟨w,hw⟩ := h t ht (by simpa using hcard)
        let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1,w.2]
        exact ⟨x,Set.mem_iInter₂.mpr fun p hp => (he x p).mpr (by simpa [x] using hw p hp)⟩)
    exact ⟨_, fun p hp => (he x p).mp (Set.mem_iInter₂.mp hx p hp)⟩
  apply helly n s
  intro t sub size
  obtain ⟨d,u,v,hd,cover⟩ := h t sub size
  refine ⟨((u:ℝ)/d,(v:ℝ)/d),fun z hz => ?_⟩
  have hh : ((d:ℝ)*z.1-u)^2+((d:ℝ)*z.2-v)^2≤((n:ℝ)*d)^2 := by exact_mod_cast cover z hz
  have ne : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  dsimp only [inside]
  field_simp
  nlinarith only [hh]

end LatticeChord

namespace OMA.R_oeis_a295344_R1_H2_R1
open Finset LatticeChord

/-- Uniform rational realization. After a lattice translation, all sites scored
by a single chord fit in the original box and admit one common bounded
rational-center certificate. The parent's H1 only covers at most three sites. -/
def H1 : Prop :=
  let good (n : ℕ) (e z : ℤ × ℤ) :=
    let D := e.1^2+e.2^2
    let F := 4*(n:ℤ)^2-D
    let K := z.1^2+z.2^2-z.1*e.1-z.2*e.2
    let C := e.1*z.2-e.2*z.1
    if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D
  let V (n : ℕ) := (Finset.Icc (-(2*(n:ℤ))) (2*n)).product (Finset.Icc (-(2*(n:ℤ))) (2*n))
  let chords (n : ℕ) := (V n).filter (fun e => 0<e.1^2+e.2^2 ∧ e.1^2+e.2^2≤4*(n:ℤ)^2)
  ∀ n : ℕ, 1≤n → ∀ e∈chords n, ∃ j : ℤ × ℤ, ∃ d u v : ℕ,
    1≤d ∧ d≤16*n^2+2 ∧ u≤2*n*d ∧ v≤2*n*d ∧
    ∀ z∈(V n).filter (good n e), let p := z+j
      (0≤p.1 ∧ p.1≤2*(n:ℤ) ∧ 0≤p.2 ∧ p.2≤2*(n:ℤ)) ∧
      ((d:ℤ)*p.1-u)^2+((d:ℤ)*p.2-v)^2≤((n:ℤ)*d)^2

/-- Infinitude for an explicit integer maximum over at most (4n+1)^2 chords.
There are no subsets, triple checks, center parameters or square roots. -/
def H2 : Prop :=
  let good (n : ℕ) (e z : ℤ × ℤ) :=
    let D := e.1^2+e.2^2
    let F := 4*(n:ℤ)^2-D
    let K := z.1^2+z.2^2-z.1*e.1-z.2*e.2
    let C := e.1*z.2-e.2*z.1
    if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D
  let V (n : ℕ) := (Finset.Icc (-(2*(n:ℤ))) (2*n)).product (Finset.Icc (-(2*(n:ℤ))) (2*n))
  let chords (n : ℕ) := (V n).filter (fun e => 0<e.1^2+e.2^2 ∧ e.1^2+e.2^2≤4*(n:ℤ)^2)
  Set.Infinite {n : ℕ | 1≤n ∧ 4 ∣ max 1 ((chords n).sup (fun e => ((V n).filter (good n e)).card))}

/-- The arithmetic leaf alone implies the original conjecture on real centers. -/
theorem arithmetic_implies_original (h : H2) : type_of% @OMA.S_oeis_a295344.main := by
  apply h.mono
  intro n hn
  change 4 ∣ OMA.S_oeis_a295344.maximumCount n
  rw [exact_chord_max]
  exact hn.2

theorem main : H1 → H2 → OMA.R_oeis_a295344_R1.H2 := by
  classical
  intro realize infinite
  let good (n : ℕ) (e z : ℤ × ℤ) :=
    let D := e.1^2+e.2^2
    let F := 4*(n:ℤ)^2-D
    let K := z.1^2+z.2^2-z.1*e.1-z.2*e.2
    let C := e.1*z.2-e.2*z.1
    if 0≤C then K≤0 ∨ K^2*D≤C^2*F else K≤0 ∧ C^2*F≤K^2*D
  let V (n : ℕ) := (Finset.Icc (-(2*(n:ℤ))) (2*n)).product (Finset.Icc (-(2*(n:ℤ))) (2*n))
  let chords (n : ℕ) := (V n).filter (fun e => 0<e.1^2+e.2^2 ∧ e.1^2+e.2^2≤4*(n:ℤ)^2)
  change ∀ n : ℕ, 1≤n → ∀ e∈chords n, ∃ j : ℤ × ℤ, ∃ d u v : ℕ,
    1≤d ∧ d≤16*n^2+2 ∧ u≤2*n*d ∧ v≤2*n*d ∧
    ∀ z∈(V n).filter (good n e), let p := z+j
      (0≤p.1 ∧ p.1≤2*(n:ℤ) ∧ 0≤p.2 ∧ p.2≤2*(n:ℤ)) ∧
      ((d:ℤ)*p.1-u)^2+((d:ℤ)*p.2-v)^2≤((n:ℤ)*d)^2 at realize
  change Set.Infinite {n : ℕ | 1≤n ∧ 4 ∣ max 1 ((chords n).sup (fun e => ((V n).filter (good n e)).card))} at infinite
  apply infinite.mono
  intro n hn
  obtain ⟨npos,divides⟩ := hn
  let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
  let A (t : Finset (ℤ × ℤ)) := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧ ∃ u v : ℕ,
    u≤2*n*d ∧ v≤2*n*d ∧ ∀ z∈t,((d:ℤ)*z.1-u)^2+((d:ℤ)*z.2-v)^2≤((n:ℤ)*d)^2
  let fam := B.powerset.filter fun s => ∀ t∈s.powerset,t.card≤3 → A t
  change 4 ∣ fam.sup card
  let M := (chords n).sup (fun e => ((V n).filter (good n e)).card)
  change 4 ∣ max 1 M at divides
  have up : fam.sup card ≤ max 1 M := by
    apply Finset.sup_le
    intro s h
    obtain ⟨box,admiss⟩ := Finset.mem_filter.mp h
    by_cases small : s.card≤1
    · exact small.trans (le_max_left _ _)
    obtain ⟨w,cover⟩ := center_of_triples n s fun t sub size => by
      obtain ⟨d,hd,_,u,v,_,_,cert⟩ := admiss t (Finset.mem_powerset.mpr sub) size
      exact ⟨d,u,v,hd,cert⟩
    apply le_trans _ (le_max_right 1 M)
    apply score_upper n s _ (by omega) w cover
    intro z hz
    obtain ⟨x,y⟩ := Finset.mem_product.mp ((Finset.mem_powerset.mp box) hz)
    exact ⟨(Finset.mem_Icc.mp x).1,(Finset.mem_Icc.mp x).2,Finset.mem_Icc.mp y⟩
  have low : M≤fam.sup card := by
    apply Finset.sup_le
    intro e he
    obtain ⟨j,d,u,v,hd,dd,ub,vb,realized⟩ := realize n npos e he
    let points := (V n).filter (good n e)
    let sites := points.image (fun z => z+j)
    have corr {p} (hp : p∈sites) : (0≤p.1 ∧ p.1≤2*(n:ℤ) ∧ 0≤p.2 ∧ p.2≤2*(n:ℤ)) ∧
        ((d:ℤ)*p.1-u)^2+((d:ℤ)*p.2-v)^2≤((n:ℤ)*d)^2 := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
      exact realized z hz
    have mem : sites∈fam := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (fun z hz => ?_), fun t ht _ => ?_⟩
      · obtain ⟨⟨ha,hb,hc,hd⟩,_⟩ := corr hz
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha,hb⟩,Finset.mem_Icc.mpr ⟨hc,hd⟩⟩
      · exact ⟨d,hd,dd,u,v,ub,vb,fun z hz => (corr ((Finset.mem_powerset.mp ht) hz)).2⟩
    have eq : sites.card=points.card := Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)
    exact eq ▸ (Finset.le_sup (f:=card) mem)
  have gt : 1<M := by
    by_contra! h
    rw [max_eq_left h] at divides
    norm_num at divides
  rw [max_eq_right gt.le] at divides up
  rwa [le_antisymm up low]
end OMA.R_oeis_a295344_R1_H2_R1
