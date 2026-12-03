import OMAStatements.S_arxiv_2507_16399
/- Formalization of the known m-by-2 biquadratic SOS bound. Problem: arXiv:2507.16399; Lean statement by @max-otc. Mathematical sources: Blekherman, Plaumann, Sinn and Vinzant (arXiv:1606.04387), Hanselka and Sinn (arXiv:1707.08261). Constructive rational Gram factorization and columnwise reflection argument. No original open-problem solution or priority claimed. -/

section
open OMA.S_arxiv_2507_16399
namespace Port

def raw {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ)
    (y : Fin 2 → ℝ) (i j : Fin m) := ∑ k, ∑ l, a i j k l * y k * y l

theorem expandRaw {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (x y) :
    biq a x y = ∑ i, ∑ j, x i * x j * raw a y i j := by
  simp only [biq, raw, Finset.mul_sum]
  congr! 4 <;> ring

noncomputable def pencil {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ)
    (i j : Fin m) := (raw a y i j + raw a y j i) / 2

theorem expandSymm {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (x y) :
    biq a x y = ∑ i, ∑ j, x i * x j * pencil a y i j := by
  rw [expandRaw]
  have h (i j : Fin m) : x i * x j * pencil a y i j =
      (x i * x j * raw a y i j + x j * x i * raw a y j i) / 2 := by unfold pencil; ring
  simp_rw [h, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => x j * x i * raw a y j i)]
  ring

end Port
end

section
open OMA.S_arxiv_2507_16399
namespace Port

def entry {m : ℕ} (c : Fin m → Fin 2 → ℝ) (y : Fin 2 → ℝ) (i : Fin m) := ∑ k, c i k * y k

theorem bil_entry {m : ℕ} (c : Fin m → Fin 2 → ℝ) (x y) :
    bil c x y = ∑ i, x i * entry c y i := by
  simp only [bil, entry, Finset.mul_sum]
  congr! 2; ring

theorem gramConsumer {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ)
    (c : Fin (m+1) → Fin m → Fin 2 → ℝ)
    (h : ∀ y i j, pencil a y i j = ∑ t, entry (c t) y i * entry (c t) y j) (x y) :
    biq a x y = ∑ t, (bil (c t) x y)^2 := by
  rw [expandSymm]
  simp_rw [h, Finset.mul_sum, bil_entry, sq, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_comm (f := fun j (t : Fin (m+1)) => x _ * x j * (entry (c t) y _ * entry (c t) y j))]
  rw [Finset.sum_comm]
  congr! 3; ring

end Port
end

section
open Polynomial
namespace Port

theorem factorDegree {n : ℕ} (q : Fin n → ℝ[X])
    (h : (∑ i, (q i)^2).natDegree ≤ 2) (j : Fin n) : (q j).natDegree ≤ 1 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => (q i).natDegree) ⟨j, Finset.mem_univ _⟩
  let d := (q k).natDegree
  have hb (i : Fin n) : (q i).natDegree ≤ d := hk i (Finset.mem_univ _)
  by_contra! hn
  have hd : 1 < d := lt_of_lt_of_le hn (hb j)
  have hz := coeff_eq_zero_of_natDegree_lt (p := ∑ i, (q i)^2) (show (∑ i, (q i)^2).natDegree < d+d by omega)
  rw [finsetSum_coeff] at hz
  have he (i : Fin n) : ((q i)^2).coeff (d+d) = ((q i).coeff d)^2 := by
    simpa only [sq] using coeff_mul_add_eq_of_natDegree_le (hb i) (hb i)
  simp_rw [he] at hz
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((q i).coeff d))).mp hz k (Finset.mem_univ _)
  have hnz : q k ≠ 0 := by intro h0; simp [d, h0] at hd
  have hnz' : (q k).coeff d ≠ 0 := by simpa [d, coeff_natDegree] using (leadingCoeff_ne_zero.mpr hnz)
  exact hnz' (by nlinarith [hk0])
end Port
end

section
open OMA.S_arxiv_2507_16399 Matrix
namespace Port

theorem pencilPSD {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ)
    (h : ∀ x y, 0 ≤ biq a x y) (y) :
    Matrix.PosSemidef (Matrix.of (pencil a y)) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, pencil, add_comm, Matrix.of_apply]
  · intro x
    have hx := h x y
    rw [expandSymm] at hx
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using hx
end Port
end

section
open OMA.S_arxiv_2507_16399 Polynomial
namespace Port
noncomputable def polyP {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (i j : Fin m) : ℝ[X] :=
  C (pencil a ![1,0] i j) + C (pencil a ![1,1] i j - pencil a ![1,0] i j - pencil a ![0,1] i j) * X + C (pencil a ![0,1] i j) * X^2

theorem homog {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (y : Fin 2 → ℝ) (i j : Fin m) :
    pencil a y i j = pencil a ![1,0] i j * y 0^2 + (pencil a ![1,1] i j - pencil a ![1,0] i j - pencil a ![0,1] i j)*y 0*y 1 + pencil a ![0,1] i j * y 1^2 := by
  simp [pencil, raw, Fin.sum_univ_two]; ring

theorem polyConsumer {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ)
    (Q : Fin (m+1) → Fin m → ℝ[X]) (h : ∀ i j, polyP a i j = ∑ t, Q t i * Q t j) :
    ∃ c : Fin (m+1) → Fin m → Fin 2 → ℝ, ∀ x y, biq a x y = ∑ t, (bil (c t) x y)^2 := by
  classical
  have hd (t i) : (Q t i).natDegree ≤ 1 := by
    apply factorDegree (fun u => Q u i) _ t
    simp_rw [sq, ← h]
    unfold polyP
    compute_degree
  choose b d hbd using fun t i => exists_eq_X_add_C_of_natDegree_le_one (hd t i)
  refine ⟨fun t i => ![d t i,b t i], gramConsumer a _ ?_⟩
  intro y i j
  have hh := h i j
  simp_rw [hbd] at hh
  let f (k : ℕ) := congrArg (fun p : ℝ[X] => p.coeff k) hh
  have h0 := f 0
  have h1 := f 1
  have h2 := f 2
  simp [polyP, finsetSum_coeff, add_mul, mul_add, mul_assoc, coeff_mul_X, coeff_C, coeff_X] at h0 h1 h2
  rw [homog a y]
  simp [entry, Fin.sum_univ_two]
  rw [h1,h0,h2]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros; ring
end Port
end

section
open OMA.S_arxiv_2507_16399 Polynomial
namespace Port
theorem polyPSD {m : ℕ} (a : Fin m → Fin m → Fin 2 → Fin 2 → ℝ) (h : ∀ x y, 0 ≤ biq a x y) (u : ℝ) :
    Matrix.PosSemidef (Matrix.of (fun i j => (polyP a i j).eval u)) := by
  convert pencilPSD a h ![1,u] using 1
  ext i j
  simp only [Matrix.of_apply]
  rw [homog a ![1,u]]
  simp [polyP]
  <;> ring
end Port
end

section
namespace Port
-- Norm composition makes the two quadratic-form arguments multiplicative.
def IsNorm {K : Type*} [Field K] (a b : K) := ∃ x y : K, b = x^2-a*y^2

theorem normMul {K : Type*} [Field K] {a b c : K} (hb : IsNorm a b) (hc : IsNorm a c) : IsNorm a (b*c) := by
  obtain ⟨x,y,rfl⟩ := hb
  obtain ⟨u,v,rfl⟩ := hc
  exact ⟨x*u+a*y*v,x*v+y*u,by ring⟩

theorem normSwap {K : Type*} [Field K] [CharZero K] {a b : K} (hn : b ≠ 0) (hb : IsNorm a b) : IsNorm b a := by
  obtain ⟨x,y,h⟩ := hb
  by_cases hy : y = 0
  · subst y
    simp at h
    subst b
    by_cases hx : x = 0
    · subst x
      -- zero is not a positive generator
      simp at hn
    · exact ⟨(a+1)/2,(a-1)/(2*x),by field_simp; ring⟩
  · exact ⟨x/y,1/y,by rw [h]; field_simp; ring⟩
theorem normFromPencil {K : Type*} [Field K] [CharZero K] {a b x y u v : K}
    (ha : a ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0) (h : b = x^2+a*y^2) (hb : b = u^2+v^2) : IsNorm a b := by
  have hm : IsNorm b (-1) := ⟨u/v,1/v,by rw [hb]; field_simp; ring⟩
  have hn : IsNorm b (-a) := ⟨x/y,1/y,by rw [h]; field_simp; ring⟩
  exact normSwap ha (by simpa using normMul hm hn)
end Port
end

section
namespace Port
-- Least generalized eigenvalue for two monic positive quadratics, in coordinates.
theorem quadraticPencil (d s v : ℝ) (hs : 0 < s) (hv : 0 < v) :
    ∃ k u w : ℝ, 0 < k ∧ ∀ t : ℝ, (t-d)^2+v^2 = (u*t+w)^2 + k*(t^2+s^2) := by
  by_cases hd : d = 0
  · subst d
    by_cases h : s ≤ v
    · refine ⟨1,0,Real.sqrt (v^2-s^2),by norm_num,?_⟩
      intro t
      have := Real.sq_sqrt (show 0 ≤ v^2-s^2 by nlinarith)
      nlinarith
    · refine ⟨v^2/s^2,Real.sqrt (1-v^2/s^2),0,by positivity,?_⟩
      intro t
      have h1 : v^2/s^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      have h2 := Real.sq_sqrt (sub_nonneg.mpr h1)
      have h3 : v^2/s^2*s^2 = v^2 := by field_simp
      nlinarith [congrArg (· * t^2) h2]
  let f := fun k : ℝ => (1-k)*(d^2+v^2-k*s^2)-d^2
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨k,hk,hz⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 0) by constructor <;> dsimp [f] <;> nlinarith)
  change (1-k)*(d^2+v^2-k*s^2)-d^2=0 at hz
  obtain ⟨hk0,hk1⟩ := hk
  have hk' : k < 1 := lt_of_le_of_ne hk1 (by rintro rfl; nlinarith [sq_pos_of_ne_zero hd])
  have hk'' : 0 < k := lt_of_le_of_ne hk0 (by rintro rfl; nlinarith)
  let u := Real.sqrt (1-k)
  have hu : u^2 = 1-k := Real.sq_sqrt (by linarith)
  have hnu : u ≠ 0 := by intro hz; rw [hz] at hu; linarith
  refine ⟨k,u,-d/u,hk'',?_⟩
  intro t
  field_simp
  linear_combination (t^2*u^2-d^2-v^2+k*s^2)*( -hu) + hz
end Port
end

section
open Polynomial
namespace Port
abbrev F := RatFunc ℝ
noncomputable abbrev R := algebraMap ℝ F
noncomputable def quad (z : F) (c s : ℝ) := (z-R c)^2+(R s)^2

theorem quadPair (z : F) (a b s v : ℝ) (hs : 0<s) (hv : 0<v) (ha : quad z a s ≠ 0) : IsNorm (quad z a s) (quad z b v) := by
  obtain ⟨k,u,w,hk,H⟩ := quadraticPencil (b-a) s v hs hv
  have hp : (X-C (b-a))^2+C v^2 = (C u*X+C w)^2+C k*(X^2+C s^2) := by
    apply Polynomial.funext
    intro x
    simpa using H x
  have he := congrArg (fun p : ℝ[X] => aeval (z-R a) p) hp
  simp only [map_add,map_sub,map_pow,map_mul,aeval_C,aeval_X] at he
  apply normFromPencil (x:=R u*(z-R a)+R w) (y:=R (Real.sqrt k)) (u:=z-R b) (v:=R v) ha
  · exact (map_ne_zero R).mpr (Real.sqrt_pos.mpr hk).ne'
  · exact (map_ne_zero R).mpr hv.ne'
  · have hsq : R (Real.sqrt k)^2=R k := by rw [←map_pow,Real.sq_sqrt hk.le]
    rw [hsq]; unfold quad; change (z-R a-(R b-R a))^2+(R v)^2 = _ at he
    linear_combination he
  · rfl

theorem normProd {K : Type*} [Field K] {a : K} (l : List K) (h : ∀ b ∈ l, IsNorm a b) : IsNorm a l.prod := by
  induction l with
  | nil => exact ⟨1,0,by simp⟩
  | cons b l ih => exact normMul (h b (by simp)) (ih (fun c hc => h c (by simp [hc])))

theorem normProdPair {K : Type*} [Field K] [CharZero K] (l r : List K) (hl : l.prod ≠ 0) (hr : ∀ b ∈ r, b ≠ 0) (h : ∀ a ∈ l, ∀ b ∈ r, IsNorm a b) : IsNorm l.prod r.prod := by
  apply normProd r
  intro b hb
  exact normSwap hl (normProd l (fun a ha => normSwap (hr b hb) (h a ha b hb)))
end Port
end

section
namespace Port
variable {K : Type*} [Field K]
theorem squareNorm (a t : K) : IsNorm a (t^2) := ⟨t,0,by ring⟩
theorem squareTwist {a b : K} (h : IsNorm a b) {t : K} (ht : t ≠ 0) (u : K) : IsNorm (t^2*a) (u^2*b) := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨u*x,u*y/t,?_⟩
  field_simp

theorem factoredNorm (z : F) (l r : List (ℝ × ℝ)) (t u : F) (ht : t ≠ 0)
    (hl : ∀ p ∈ l, 0 < p.2 ∧ quad z p.1 p.2 ≠ 0)
    (hr : ∀ p ∈ r, 0 < p.2 ∧ quad z p.1 p.2 ≠ 0) :
    IsNorm (t^2*(l.map (fun p => quad z p.1 p.2)).prod) (u^2*(r.map (fun p => quad z p.1 p.2)).prod) := by
  apply squareTwist _ ht
  apply normProdPair
  · apply List.prod_ne_zero
    intro hz
    obtain ⟨p,hp,h⟩ := List.mem_map.mp hz
    exact (hl p hp).2 h
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact (hr p hp).2
  · intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact quadPair z _ _ _ _ (hl p hp).1 (hr q hq).1 (hl p hp).2
end Port
end

section
open Polynomial Filter Topology
namespace Port
-- A real zero of a globally nonnegative polynomial can be peeled off twice.
theorem splitAtZero (p : ℝ[X]) (a : ℝ) (hn : ∀ x : ℝ, 0 ≤ p.eval x) (hz : p.eval a = 0) :
    ∃ q : ℝ[X], p = (X-C a)^2*q ∧ ∀ x : ℝ, 0 ≤ q.eval x := by
  have hm : IsLocalMin p.eval a := Filter.Eventually.of_forall (fun x => show p.eval a ≤ p.eval x by rw [hz]; exact hn x)
  have hd := (p.hasDerivAt a).deriv.symm.trans hm.deriv_eq_zero
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hz)
  have hr0 : r.eval a = 0 := by simpa [hr, derivative_mul] using hd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show r.IsRoot a from hr0)
  have h : p = (X-C a)^2*q := by rw [hr,hq]; ring
  refine ⟨q,h,?_⟩
  have hpos (x : ℝ) (hx : x ≠ a) : 0 ≤ q.eval x := by
    have hh := hn x
    rw [h] at hh
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  intro x
  by_cases hx : x = a
  · subst x
    exact le_of_tendsto_of_tendsto (g:=q.eval) (f:=fun _ : ℝ => (0:ℝ)) (b:=𝓝[≠] a) tendsto_const_nhds (q.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin] with y hy using hpos y hy)
  · exact hpos x hx
end Port
end

section
open Polynomial
namespace Port
noncomputable def pq (v : ℝ × ℝ) : ℝ[X] := (X-C v.1)^2+C v.2^2

theorem polyPosFactors (p : ℝ[X]) (hn : ∀ x : ℝ, 0 ≤ p.eval x) :
    ∃ (t : ℝ[X]) (l : List (ℝ × ℝ)), (∀ v ∈ l, 0 < v.2) ∧ p=t^2*(l.map pq).prod := by
  by_cases h0 : p.natDegree = 0
  · have he := eq_C_of_natDegree_eq_zero h0
    have hh := hn 0
    rw [he] at hh
    simp at hh
    exact ⟨C (Real.sqrt (p.coeff 0)),[],by simp,by simpa [←map_pow,Real.sq_sqrt hh] using he⟩
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hdeg : p.degree ≠ 0 := by intro h; exact h0 (natDegree_eq_of_degree_eq_some h)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p hdeg
  by_cases hi : z.im = 0
  · have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hi])
    have hroot : p.eval z.re = 0 := by
      rw [← he] at hz
      change aeval (algebraMap ℝ ℂ z.re) p = 0 at hz
      rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz
      exact (map_eq_zero _).mp hz
    obtain ⟨q,hq,hnq⟩ := splitAtZero p z.re hn hroot
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hd : q.natDegree < p.natDegree := by rw [hq,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hq0,natDegree_pow]; simp
    obtain ⟨t,l,hl,ht⟩ := polyPosFactors q hnq
    exact ⟨(X-C z.re)*t,l,hl,by rw [hq,ht];ring⟩
  · obtain ⟨q,hq⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
    let v : ℝ × ℝ := (z.re,|z.im|)
    have hv : 0 < v.2 := abs_pos.mpr hi
    have he : X^2-C (2*z.re)*X+C (‖z‖^2) = pq v := by
      unfold pq; dsimp [v]; rw [←map_pow,sq_abs,Complex.sq_norm]; simp [Complex.normSq_apply]; rw [show C (2:ℝ) = (2:ℝ[X]) by exact map_ofNat C 2]; ring
    rw [he] at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp [hq] at hp
    have hpq : (pq v).natDegree=2 := by
      rw [←he]; compute_degree!
    have hpq0 : pq v ≠ 0 := by intro h; simp [h] at hpq
    have hd : q.natDegree < p.natDegree := by rw [hq,natDegree_mul hpq0 hq0,hpq];omega
    have hnq (x : ℝ) : 0 ≤ q.eval x := by
      have hh := hn x
      rw [hq,eval_mul] at hh
      apply nonneg_of_mul_nonneg_right hh
      simp only [pq,eval_add,eval_pow,eval_sub,eval_X,eval_C]; positivity
    obtain ⟨t,l,hl,ht⟩ := polyPosFactors q hnq
    refine ⟨t,v::l,?_,?_⟩
    · simpa using And.intro hv hl
    · rw [hq,ht];simp;ring
termination_by p.natDegree
end Port
end

section
open Polynomial
namespace Port
noncomputable abbrev P := algebraMap ℝ[X] F
noncomputable def gen (v : ℝ × ℝ) := quad RatFunc.X v.1 v.2

theorem map_pq (v : ℝ × ℝ) : P (pq v) = gen v := by
  simp only [pq,gen,quad,map_add,map_pow,map_sub,RatFunc.algebraMap_X,RatFunc.algebraMap_C]; rfl

theorem gen_ne_zero (v : ℝ × ℝ) (hv : 0<v.2) : gen v ≠ 0 := by
  rw [←map_pq]; apply RatFunc.algebraMap_ne_zero
  intro h
  have := congrArg (eval v.1) h
  simpa [pq,hv.ne'] using this

end Port
end

section
namespace Port
end Port
end

section
namespace Port
-- Square times a list of positive generators; multiplicatively closed without evaluation at poles.
def Good (a : F) := ∃ t : F, ∃ l : List (ℝ × ℝ), (∀ v ∈ l, 0<v.2) ∧ a=t^2*(l.map gen).prod

theorem goodMul {a b : F} (ha : Good a) (hb : Good b) : Good (a*b) := by
  obtain ⟨t,l,hl,ht⟩ := ha
  obtain ⟨u,r,hr,hu⟩ := hb
  refine ⟨t*u,l++r,?_,?_⟩
  · intro v hv; rcases List.mem_append.mp hv with h|h
    · exact hl v h
    · exact hr v h
  · rw [ht,hu];simp;ring

theorem goodRep {a b : F} (ha : Good a) (hb : Good b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) : ∃ x y : F, a*x^2+b*y^2=1 := by
  obtain ⟨t,l,hl,ht⟩ := ha
  obtain ⟨u,r,hr,hu⟩ := hb
  have ht0 : t ≠ 0 := by rintro rfl; simp [ht] at ha0
  have hn : IsNorm a b := by
    rw [ht,hu]; exact factoredNorm _ l r t u ht0 (fun p h => ⟨hl p h,gen_ne_zero p (hl p h)⟩) (fun p h => ⟨hr p h,gen_ne_zero p (hr p h)⟩)
  have hm : IsNorm a (-a) := ⟨0,1,by ring⟩
  have hh : IsNorm a (-(a*b)) := by simpa using normMul hm hn
  obtain ⟨x,y,h⟩ := normSwap (neg_ne_zero.mpr (mul_ne_zero ha0 hb0)) hh
  exact ⟨x/a,y,by field_simp; linear_combination -h⟩

theorem gramFuse {a b : F} (ha : Good a) (hb : Good b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ x y : F, ∀ u v w z : F, a*u*w+b*v*z=(a*x*u+b*y*v)*(a*x*w+b*y*z)+(a*b)*(y*u-x*v)*(y*w-x*z) := by
  obtain ⟨x,y,h⟩ := goodRep ha hb ha0 hb0
  exact ⟨x,y,fun u v w z => by linear_combination -(a*u*w+b*v*z)*h⟩
end Port
end

section
open scoped BigOperators
namespace Port
-- Turn n extra weighted rows and one distinguished row into n unit rows and one weighted row.
theorem foldRows {ι : Type*} (n : ℕ) (a : Fin n → F) (A : Fin n → ι → F)
    (hg : ∀ k, Good (a k)) (b : F) (hb : Good b) (hb0 : b ≠ 0) (B : ι → F) :
    ∃ (U : Fin n → ι → F) (d : F) (D : ι → F), Good d ∧ d ≠ 0 ∧ ∀ i j,
    (∑ k, a k*A k i*A k j)+b*B i*B j=(∑ k, U k i*U k j)+d*D i*D j := by
  induction n generalizing b with
  | zero => exact ⟨Fin.elim0,b,B,hb,hb0,by simp⟩
  | succ n ih =>
    obtain ⟨U,d,D,hd,hd0,H⟩ := ih (fun k => a k.succ) (fun k => A k.succ) (fun k => hg k.succ) b hb hb0
    by_cases hz : a 0 = 0
    · refine ⟨Fin.cons (fun _ => 0) U,d,D,hd,hd0,?_⟩
      intro i j
      simpa [Fin.sum_univ_succ,hz] using H i j
    · obtain ⟨x,y,h⟩ := gramFuse (hg 0) hd hz hd0
      let V := fun i => a 0*x*A 0 i+d*y*D i
      let W := fun i => y*A 0 i-x*D i
      refine ⟨Fin.cons V U,a 0*d,W,goodMul (hg 0) hd,mul_ne_zero hz hd0,?_⟩
      intro i j
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      dsimp [V,W];linear_combination H i j + h (A 0 i) (D i) (A 0 j) (D j)
end Port
end

section
open scoped BigOperators
namespace Port
theorem goodTwo {a : F} (ha : Good a) : ∃ x y : F, a=x^2+y^2 := by
  obtain ⟨t,l,hl,ht⟩ := ha
  have h : IsNorm (-1:F) a := by
    rw [ht]; apply normMul (squareNorm _ _)
    apply normProd
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact ⟨RatFunc.X-R p.1,R p.2,by unfold gen quad; ring⟩
  simpa [IsNorm] using h

theorem diagGram {ι : Type*} (m : ℕ) (a : Fin m → F) (A : Fin m → ι → F) (hg : ∀ k, Good (a k)) :
    ∃ U : Fin (m+1) → ι → F, ∀ i j, (∑ k, a k*A k i*A k j)=∑ k, U k i*U k j := by
  classical
  cases m with
  | zero => exact ⟨fun _ _ => 0,by simp⟩
  | succ n =>
    let b := if a 0 = 0 then (1:F) else a 0
    let B := fun i => if a 0 = 0 then (0:F) else A 0 i
    have hb : Good b := by
      by_cases h : a 0 = 0
      · exact ⟨1,[],by simp,by simp [b,h]⟩
      · simpa [b,h] using hg 0
    have hb0 : b ≠ 0 := by simp [b]; split_ifs <;> simp_all
    obtain ⟨U,d,D,hd,_,H⟩ := foldRows n (fun k => a k.succ) (fun k => A k.succ) (fun k => hg k.succ) b hb hb0 B
    obtain ⟨x,y,hh⟩ := goodTwo hd
    refine ⟨Fin.cons (fun i => x*D i) (Fin.cons (fun i => y*D i) U),?_⟩
    intro i j
    have h0 : b*B i*B j = a 0*A 0 i*A 0 j := by by_cases h : a 0=0 <;> simp [b,B,h]
    have H' := H i j
    rw [hh,h0] at H'
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    linear_combination H'
end Port
end

section
open scoped BigOperators
open Polynomial
namespace Port

theorem clearVec {ι : Type*} [Finite ι] (v : ι → F) : ∃ d : ℝ[X], d ≠ 0 ∧ ∃ w : ι → ℝ[X], ∀ i, P (w i) = P d*v i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℝ[X]) v
  choose w hw using hd
  exact ⟨d,nonZeroDivisors.ne_zero d.property,w,fun i => (hw i).trans (Algebra.smul_def _ _)⟩

theorem goodQuot (p d : ℝ[X]) (hp : ∀ x : ℝ, 0 ≤ p.eval x) : Good (P p/(P d)^2) := by
  obtain ⟨s,l,hl,h⟩ := polyPosFactors p hp
  refine ⟨P s / P d,l,hl,?_⟩
  rw [h];simp only [map_mul,map_pow,map_list_prod,List.map_map,Function.comp_def,map_pq,div_pow];ring

theorem goodPencil {m : ℕ} (M : Fin m → Fin m → ℝ[X])
    (h : ∀ (x : ℝ) (w : Fin m → ℝ), 0 ≤ ∑ i, ∑ j, (M i j).eval x*w i*w j) (v : Fin m → F) :
    Good (∑ i, ∑ j, P (M i j)*v i*v j) := by
  obtain ⟨d,hd,w,hw⟩ := clearVec v
  let p := ∑ i, ∑ j, M i j*w i*w j
  have hp (x : ℝ) : 0 ≤ p.eval x := by simpa [p,eval_finsetSum] using h x (fun i => (w i).eval x)
  convert goodQuot p d hp using 1
  apply (eq_div_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hd))).mpr
  simp only [p,map_sum,map_mul,hw,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _;ring
end Port
end

section
open scoped BigOperators
open Polynomial Module
namespace Port
theorem rationalGram {m : ℕ} (M : Fin m → Fin m → ℝ[X]) (hs : ∀ i j, M j i=M i j)
    (h : ∀ (x : ℝ) (w : Fin m → ℝ), 0 ≤ ∑ i, ∑ j, (M i j).eval x*w i*w j) :
    ∃ U : Fin (m+1) → Fin m → F, ∀ i j, P (M i j)=∑ k, U k i*U k j := by
  classical
  let N := Matrix.of fun i j => P (M i j)
  let B := N.toBilin'
  have hs' : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.ext (fun i j => congrArg P (hs i j)))
  obtain ⟨e,he⟩ : ∃ e : Basis (Fin m) F (Fin m → F), B.IsOrthoᵢ e := by
    have hbase := LinearMap.BilinForm.exists_orthogonal_basis (B:=B) (LinearMap.BilinForm.isSymm_iff.mp hs')
    have hd : finrank F (Fin m → F) = m := Module.finrank_fin_fun F
    rw [hd] at hbase; exact hbase
  let a := fun k => B (e k) (e k)
  have hg (k) : Good (a k) := by
    simpa [a,B,N,Matrix.toBilin'_apply,mul_comm,mul_left_comm,mul_assoc] using goodPencil M h (e k)
  let A := fun k i => e.repr (Pi.single i 1) k
  obtain ⟨U,hu⟩ := diagGram m a A hg
  refine ⟨U,fun i j => Eq.trans ?_ (hu i j)⟩
  change N i j = _
  rw [←N.toBilin'_single];change B _ _ = _
  conv_lhs => rw [← e.sum_repr (Pi.single i 1), ← e.sum_repr (Pi.single j 1)]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum];rw [Finset.sum_eq_single k]
  · dsimp [A,a];ring
  · intro l _ hl;rw [show B (e l) (e k)=0 from he hl];ring
  · simp
end Port
end

section
open Polynomial
namespace Port
-- Real-linear denominator step in Hanselka–Sinn, Thm 2.6.
theorem linearPole {r m : ℕ} (Q : Fin r → Fin m → ℝ[X]) (z : ℝ)
    (h : ∀ j, X - C z ∣ ∑ i, (Q i j)^2) (i : Fin r) (j : Fin m) :
    X - C z ∣ Q i j := by
  have he := dvd_iff_isRoot.mp (h j)
  change eval z _ = 0 at he
  simp only [eval_finsetSum, eval_pow] at he
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ((Q k j).eval z))).mp he i (Finset.mem_univ _)
  apply dvd_iff_isRoot.mpr
  change (Q i j).eval z = 0
  nlinarith
end Port
end

section
open Polynomial
namespace Port
-- Fraction-free version of rationalGram; the denominator need not be minimal.
theorem clearedGram {m : ℕ} (M : Fin m → Fin m → ℝ[X]) (hs : ∀ i j, M j i=M i j)
    (h : ∀ (x : ℝ) (w : Fin m → ℝ), 0 ≤ ∑ i, ∑ j, (M i j).eval x*w i*w j) :
    ∃ (d : ℝ[X]) (Q : Fin (m+1) → Fin m → ℝ[X]), d ≠ 0 ∧ ∀ i j, d^2*M i j=∑ k,Q k i*Q k j := by
  obtain ⟨U,hu⟩ := rationalGram M hs h
  obtain ⟨d,hd,q,hq⟩ := clearVec (fun k : Fin (m+1) × Fin m => U k.1 k.2)
  refine ⟨d,fun k i => q (k,i),hd,fun i j => RatFunc.algebraMap_injective ℝ ?_⟩
  simp only [map_sum,map_mul,map_pow,hq,hu,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;ring

theorem stripLinear {m n : ℕ} (M : Fin m → Fin m → ℝ[X]) (Q : Fin n → Fin m → ℝ[X])
    (z : ℝ) (d : ℝ[X]) (h : ∀ i j, ((X-C z)*d)^2*M i j=∑ k,Q k i*Q k j) :
    ∃ Q' : Fin n → Fin m → ℝ[X], ∀ i j, d^2*M i j=∑ k,Q' k i*Q' k j := by
  have hp (j) : X-C z ∣ ∑ k,(Q k j)^2 := by
    simp only [sq]; rw [←h j j];exact ⟨(X-C z)*d^2*M j j,by ring⟩
  choose q hq using linearPole Q z hp
  refine ⟨q,fun i j => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero z))
  calc
    (X-C z)^2*(d^2*M i j) = ((X-C z)*d)^2*M i j := by ring
    _ = _ := h i j
    _ = _ := by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _; rw [hq k i,hq k j];ring
end Port
end

section
open Polynomial Matrix
namespace Port

theorem normVectorNonzero {n : ℕ} (v : Fin n → ℝ[X]) (hv : v ≠ 0) : v ⬝ᵥ v ≠ 0 := by
  intro h
  apply hv
  ext i : 1
  apply Polynomial.funext;intro x
  have he := congrArg (Polynomial.eval x) h
  simp only [dotProduct,eval_finsetSum,eval_mul,eval_zero] at he
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg ((v k).eval x))).mp he i (Finset.mem_univ _)
  simpa using this

theorem residueNorm {n : ℕ} (v : Fin n → ℝ[X]) (p : ℝ[X]) (hp : p.natDegree=2)
    (hv : v ≠ 0) (hd : ∀ i, (v i).natDegree < 2) (hh : p ∣ v ⬝ᵥ v) :
    ∃ c : ℝ, c ≠ 0 ∧ v ⬝ᵥ v = p*C c := by
  obtain ⟨b,h⟩ := hh
  have hn := normVectorNonzero v hv
  have hb : b ≠ 0 := by rintro rfl; simp [h] at hn
  have hp0 : p ≠ 0 := by intro hz; simp [hz] at hp
  have hdeg : (v ⬝ᵥ v).natDegree ≤ 2 := by
    apply natDegree_sum_le_of_forall_le
    intro i _; have := natDegree_mul_le (p:=v i) (q:=v i); have := hd i; omega
  rw [h,natDegree_mul hp0 hb,hp] at hdeg
  have he := eq_C_of_natDegree_eq_zero (show b.natDegree=0 by omega)
  exact ⟨_,fun hz => hb (by simpa [hz] using he),h.trans (congrArg (p*·) he)⟩
end Port
end

section
open Polynomial Matrix
namespace Port
-- One polynomial Householder step, with exact preservation of columns already cleared.
theorem peelColumn {n m : ℕ} (p : ℝ[X]) (hp : p.natDegree=2) (Q : Fin m → Fin n → ℝ[X])
    (M : Fin m → Fin m → ℝ[X]) (H : ∀ j k, Q j ⬝ᵥ Q k=p^2*M j k) (j : Fin m) :
    ∃ T : Fin m → Fin n → ℝ[X], (∀ i k, T i ⬝ᵥ T k=p^2*M i k) ∧ (∀ i, p ∣ T j i) ∧
      ∀ k, (∀ i, p ∣ Q k i) → ∀ i, p ∣ T k i := by
  classical
  let v := fun i => Q j i % p
  let u := fun i => Q j i / p
  have hq : Q j = v+p • u := funext (fun i => (EuclideanDomain.mod_add_div _ _).symm)
  by_cases hv : v = 0
  · refine ⟨Q,H,fun i => ⟨u i,?_⟩,fun _ h => h⟩
    have h := congrFun hq i;simpa [hv] using h
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  let L := fun k => p*M j k-u ⬝ᵥ Q k
  have hL (k) : v ⬝ᵥ Q k=p*L k := by
    have h := H j k
    conv at h => lhs;arg 1;rw [hq]
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at h
    dsimp [L];linear_combination h
  have hnorm : v ⬝ᵥ v = p*(L j-v ⬝ᵥ u) := by
    have h := hL j; rw [hq,dotProduct_add,dotProduct_smul,smul_eq_mul] at h;linear_combination h
  obtain ⟨c,hc,hn⟩ := residueNorm v p hp hv (fun i => (natDegree_mod_lt _ (show p.natDegree ≠ 0 by omega)).trans_le hp.le) ⟨_,hnorm⟩
  let a := C c⁻¹
  have hac : a*C c=1 := by simp [a,←map_mul,hc]
  let T := fun k => Q k-(2*a*L k) • v
  refine ⟨T,?_,?_,?_⟩
  · intro k l
    simp only [T,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,hn,hL,H,dotProduct_comm (Q k) v]
    linear_combination 4*p*a*L k*L l*hac
  · have hl := hL j
    rw [hq,dotProduct_add,dotProduct_smul,smul_eq_mul,hn] at hl
    have hl' : L j=C c+v ⬝ᵥ u := mul_left_cancel₀ hp0 (by linear_combination -hl)
    have hj : L j = p*M j j - (v ⬝ᵥ u + p*(u ⬝ᵥ u)) := by
      change _ = _;conv_lhs => dsimp [L];rw [hq,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm u v]
    intro i
    refine ⟨u i-a*(M j j-u ⬝ᵥ u)*v i,?_⟩
    change Q j i-2*a*L j*v i=_
    rw [congrFun hq i];simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -a*v i*(hl'+hj)-v i*hac
  · intro k hk i
    choose W hW using hk
    have he : Q k=p • W := funext hW
    have he' : L k=p*(M j k-u ⬝ᵥ W) := by simp [L,he,dotProduct_smul];ring
    exact ⟨W i-2*a*(M j k-u ⬝ᵥ W)*v i,by change Q k i-2*a*L k*v i=_;rw [hW,he'];ring⟩
end Port
end

section
open Polynomial Matrix
namespace Port
theorem stripQuad {n m : ℕ} (p : ℝ[X]) (hp : p.natDegree=2) (Q : Fin m → Fin n → ℝ[X])
    (M : Fin m → Fin m → ℝ[X]) (H : ∀ j k, Q j ⬝ᵥ Q k=p^2*M j k) :
    ∃ T : Fin m → Fin n → ℝ[X], ∀ i j, T i ⬝ᵥ T j=M i j := by
  classical
  have clear (s : Finset (Fin m)) : ∃ T : Fin m → Fin n → ℝ[X], (∀ i j, T i ⬝ᵥ T j=p^2*M i j) ∧ ∀ j ∈ s, ∀ i, p ∣ T j i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Q,H,by simp⟩
    | insert j s _ ih =>
      obtain ⟨R,hR,hs⟩ := ih
      obtain ⟨T,hT,hj,hr⟩ := peelColumn p hp R M hR j
      exact ⟨T,hT,fun k hk => (Finset.mem_insert.mp hk).elim (fun e => e ▸ hj) (fun e => hr k (hs k e))⟩
  obtain ⟨T,hT,ht⟩ := clear Finset.univ
  choose R hR using fun j => ht j (Finset.mem_univ j)
  have he (j) : T j=p • R j := funext (hR j)
  refine ⟨R,fun i j => mul_left_cancel₀ (pow_ne_zero 2 (show p ≠ 0 by intro h; simp [h] at hp)) ?_⟩
  simpa only [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_two,mul_assoc] using hT i j
end Port
end

section
open Polynomial Matrix
namespace Port
theorem cancelDen {m n : ℕ} (M : Fin m → Fin m → ℝ[X]) (d : ℝ[X]) (hd : d ≠ 0)
    (Q : Fin n → Fin m → ℝ[X]) (H : ∀ i j, d^2*M i j=∑ k,Q k i*Q k j) :
    ∃ T : Fin n → Fin m → ℝ[X], ∀ i j, M i j=∑ k,T k i*T k j := by
  by_cases h0 : d.natDegree=0
  · have he := eq_C_of_natDegree_eq_zero h0
    have hc : d.coeff 0 ≠ 0 := by intro hz;exact hd (by simpa [hz] using he)
    let a := C (d.coeff 0)⁻¹
    have ha : a*d=1 := by
      conv_lhs => arg 2;rw [he]
      simp [a,←map_mul,hc]
    refine ⟨fun k i => a*Q k i,fun i j => ?_⟩
    calc
      M i j = (a*d)^2*M i j := by rw [ha];ring
      _ = a^2*(d^2*M i j) := by ring
      _ = _ := by rw [H,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  have deg : d.degree ≠ 0 := by intro h;exact h0 (natDegree_eq_of_degree_eq_some h)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ d deg
  by_cases hi : z.im=0
  · have he : (z.re : ℂ)=z := Complex.ext (by simp) (by simp [hi])
    rw [←he] at hz
    change aeval (algebraMap ℝ ℂ z.re) d=0 at hz
    rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hz
    obtain ⟨e,h⟩ := dvd_iff_isRoot.mpr (show d.IsRoot z.re from (map_eq_zero _).mp hz)
    have he0 : e ≠ 0 := by rintro rfl; simp [h] at hd
    have hlt : e.natDegree < d.natDegree := by rw [h,natDegree_mul (X_sub_C_ne_zero _) he0];simp
    obtain ⟨T,hT⟩ := stripLinear M Q z.re e (by simpa [←h] using H)
    exact cancelDen M e he0 T hT
  · obtain ⟨e,h⟩ := d.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz hi
    let p : ℝ[X] := X^2-C (2*z.re)*X+C (‖z‖^2)
    change d=p*e at h
    have hp : p.natDegree=2 := by unfold p; compute_degree!
    have hp0 : p ≠ 0 := by intro h; simp [h] at hp
    have he0 : e ≠ 0 := by rintro rfl; simp [h] at hd
    have hlt : e.natDegree < d.natDegree := by rw [h,natDegree_mul hp0 he0,hp];omega
    obtain ⟨T,hT⟩ := stripQuad p hp (fun i k => Q k i) (fun i j => e^2*M i j) (by intro i j;change (∑ k,Q k i*Q k j)=_;rw [←H,h];ring)
    exact cancelDen M e he0 (fun k i => T i k) (fun i j => (hT i j).symm)
termination_by d.natDegree
end Port
end

section
open OMA.S_arxiv_2507_16399 Polynomial Matrix Port
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_16399.main := by
  intro m a h
  have hs (i j) : polyP a j i=polyP a i j := by simp [polyP,pencil,add_comm]
  have hn (x : ℝ) (v : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j, ((polyP a i j).eval x)*v i*v j := by
    have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (polyPSD a h x)).2 v
    simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using hh
  obtain ⟨d,Q,hd,H⟩ := clearedGram (polyP a) hs hn
  obtain ⟨T,hT⟩ := cancelDen (polyP a) d hd Q H
  exact polyConsumer a T hT
end
