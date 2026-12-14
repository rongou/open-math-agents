import OMAStatements.S_oeis_a367147

namespace G
abbrev I := ℤ × ℤ
abbrev P := I × I
def tr (p : I) : I := (p.1-p.2,p.1+2*p.2)
def tb (p : I) : I := (2*p.1+p.2,p.2-p.1)
def T (v : P) : P := (v.1+v.1+tr v.2, tb v.1+v.2+v.2)
def U (v : P) : P := (v.1+v.1-tr v.2,v.2+v.2-tb v.1)
def E (n : ℕ) : I := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)][n%6]!
def a (n : ℕ) : P := (E ((n+1)/2), E (n/2))
def D : List P := 0 :: ((List.range 6).map fun k => a (2*k)) ++ ((List.range 12).map fun k => a k + a (k+1))
def N (r : I) := r.1^2+r.1*r.2+r.2^2
def K (v : P) := v.1.1*v.2.1+v.1.2*v.2.1+v.1.2*v.2.2
def ok (v : P) : Bool := (100*(N v.1 + N v.2-2) ≤ 173*K v) || (100*(N v.1+N v.2-2) ≤ 174*K v)
lemma Tadd (v w : P) : T (v+w) = T v+T w := by ext <;> simp [T,tr,tb] <;> ring
lemma Uinv (v w d e : P) : U ((T v+d-(T w+e))-d+e) = v-w := by ext <;> simp [T,U,tr,tb] <;> ring
lemma Tzero : T 0 = 0 := by decide
lemma Dzero : (0:P) ∈ D := by decide
inductive V : P → Prop
| zero : V 0
| step {v : P} (hv : V v) {d : P} (hd : d ∈ D) : V (T v+d)
abbrev offset {α β : Type} [Ring α] [Div α] (s : α) (mk : α → α → β) (p : P) : β := mk (p.1.1 + (p.1.2 : α)/2 - s*p.2.1/2) (s*p.1.2/2-((p.2.1 : α)/2+p.2.2))
section
variable (t : ℝ)
lemma dSq (ht : t^2=3) (v : P) : ‖offset t Complex.mk v‖ ^ 2 = ((N v.1 + N v.2 : ℤ):ℝ) - t * K v := by
  rw [pow_two, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  simp only [N,K,Int.cast_add,Int.cast_mul,Int.cast_pow]
  linear_combination ((v.2.1:ℝ)^2/4+(v.1.2:ℝ)^2/4)*ht
lemma dAdd (v w : P) : offset t Complex.mk (v+w) = offset t Complex.mk v + offset t Complex.mk w := by apply Complex.ext <;> simp [offset] <;> ring
lemma dSub (v w : P) : offset t Complex.mk (v-w) = offset t Complex.mk v - offset t Complex.mk w := by apply Complex.ext <;> simp [offset] <;> ring
lemma dT (ht : t^2=3) (v : P) : offset t Complex.mk (T v) = (2-t) • offset t Complex.mk v := by
  apply Complex.ext <;> simp [offset,T,tr,tb,Complex.real_smul] <;> ring_nf <;> rw [ht] <;> ring
lemma digit_cert : ∀ d ∈ D, (N d.1 + N d.2,K d) ∈ ([(0,0),(2,1),(7,4)] : List I) := by decide +kernel
lemma vbound {v : P} (hv : V v) : ‖offset (Real.sqrt 3) Complex.mk v‖ ≤ Real.sqrt 2 / 2 := by
  let t := Real.sqrt 3
  let rad := Real.sqrt 2 / 2
  have ht : t^2=3 := Real.sq_sqrt (by norm_num)
  have tbds : 173/100 ≤ t ∧ t ≤ 174/100 := by constructor <;> nlinarith [ht, Real.sqrt_nonneg 3]
  have rsq : rad ^ 2 = 1/2 := by dsimp [rad]; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hr : 0 ≤ rad := by dsimp [rad]; positivity
  have digit_bound {d : P} (hd : d ∈ D) : ‖offset t Complex.mk d‖ ≤ (t-1)*rad := by
    have hh : 0 ≤ (t-1)*rad := mul_nonneg (by linarith [tbds.1]) hr
    apply (sq_le_sq₀ (norm_nonneg _) hh).mp
    rw [mul_pow,rsq,dSq t ht]
    have h := digit_cert d hd
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h|h|h <;> rw [h.1,h.2] <;> norm_num <;> nlinarith [ht,tbds.1]
  change ‖offset t Complex.mk v‖ ≤ rad
  induction hv with
  | zero => have h0 : offset t Complex.mk 0 = 0 := by apply Complex.ext <;> simp
            rwa [h0,norm_zero]
  | @step v hv d hd ih =>
    rw [dAdd,dT t ht]
    apply (norm_add_le ..).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2-t by linarith [tbds.2])]
    nlinarith [digit_bound hd,mul_nonneg (show 0 ≤ 2-t by linarith [tbds.2]) (sub_nonneg.mpr ih)]
lemma dok {x y : P} (hx : V x) (hy : V y) : ok (x-y) := by
  let v := x-y
  let s := Real.sqrt 3
  have ht : s^2=3 := Real.sq_sqrt (by norm_num)
  have tbds : 173/100 ≤ s ∧ s ≤ 174/100 := by constructor <;> nlinarith [ht, Real.sqrt_nonneg 3]
  have hb : ‖offset s Complex.mk v‖ ≤ Real.sqrt 2 := by dsimp [v]; rw [dSub]; linarith [norm_sub_le (offset s Complex.mk x) (offset s Complex.mk y), vbound hx,vbound hy]
  have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mpr hb
  rw [dSq s ht,Real.sq_sqrt (by norm_num)] at h
  change ok v
  simp only [ok,Bool.or_eq_true,decide_eq_true_eq]
  by_cases hk : 0 ≤ (K v:ℝ)
  · right; exact_mod_cast (show 100*((N v.1 + N v.2 : ℤ)- (2:ℝ)) ≤ 174*K v by nlinarith [mul_nonneg (sub_nonneg.mpr tbds.2) hk])
  · left; exact_mod_cast (show 100*((N v.1 + N v.2 : ℤ)- (2:ℝ)) ≤ 173*K v by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr tbds.1) (le_of_not_ge hk)])
lemma bridge (p q : I) : dist (OMA.S_oeis_a367147.triangularPoint p) (OMA.S_oeis_a367147.rotatedTriangularPoint q) = ‖offset (Real.sqrt 3) Complex.mk (p,q)‖ := by
  rw [EuclideanSpace.dist_eq,Complex.norm_def,Complex.normSq_apply,Fin.sum_univ_two]
  congr 1
  simp [OMA.S_oeis_a367147.triangularPoint, OMA.S_oeis_a367147.rotatedTriangularPoint,Real.dist_eq,pow_two]
end

def prev (s : P) := ((D.flatMap fun d => D.map fun e => U (s-d+e)).filter ok).eraseDups
def start : List P := (List.range 6).flatMap fun k => [(E k,0),(0,E k)]
def bad : ℕ → List P
| 0 => start
| n+1 => ((bad n) ++ (bad n).flatMap prev).eraseDups
def F := bad 3
set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
lemma sepCert : (F.all fun s => (prev s).all fun z => F.contains z) && !(F.contains 0) && (start.all fun z => F.contains z) := by decide +kernel
lemma sepFacts : (∀ s ∈ F, ∀ z ∈ prev s, z ∈ F) ∧ (0:P) ∉ F ∧ ∀ z ∈ start, z ∈ F := by
  simpa [and_assoc] using sepCert
lemma parent {x y d e : P} (hx : V x) (hy : V y) (hd : d ∈ D) (he : e ∈ D) (hf : T x+d-(T y+e) ∈ F) : x-y ∈ F := by
  apply sepFacts.1 _ hf
  simp only [prev,List.mem_eraseDups,List.mem_filter,List.mem_flatMap,List.mem_map]
  exact ⟨⟨d,hd,e,he,Uinv ..⟩,dok hx hy⟩
lemma sep {x : P} (hx : V x) : ∀ {y}, V y → x-y ∉ F := by
  induction hx with
  | zero =>
    intro y hy
    induction hy with
    | zero => simpa using sepFacts.2.1
    | step hy he ih => exact fun h => ih (parent V.zero hy Dzero he (by simpa only [Tzero,add_zero] using h))
  | step hx hd ih =>
    intro y hy
    cases hy with
    | zero => exact fun h => ih V.zero (parent hx V.zero hd Dzero (by simpa only [Tzero,add_zero] using h))
    | step hy he => exact fun h => ih hy (parent hx hy hd he h)
lemma small {x : I} (h : N x ≤ 2) : x=0 ∨ ∃ k ∈ List.range 6, x=E k := by
  obtain ⟨i,j⟩ := x
  change i^2+i*j+j^2 ≤ 2 at h
  have bound (a b : ℤ) (hh : a^2+a*b+b^2 ≤ 2) : -1 ≤ a ∧ a ≤ 1 := by
    have h2 : 3*a^2 ≤ 8 := by nlinarith [sq_nonneg (a+2*b)]
    constructor <;> by_contra! hh <;> first | nlinarith [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)] | nlinarith [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]
  obtain ⟨i1,i2⟩ := bound i j h
  obtain ⟨j1,j2⟩ := bound j i (by linarith)
  interval_cases i <;> interval_cases j <;> first | decide | norm_num at h
lemma equal_aux {w : P} (hw : ok w) (hs : w ∉ F) (hz : w.1=0 ∨ w.2=0) : w=0 := by
  obtain ⟨i,j⟩ := w
  rcases hz with hi|hj
  · change i=0 at hi; subst i
    have h : N j ≤ 2 := by simp [ok,K,N] at hw; unfold N; omega
    rcases small h with rfl|⟨k,hk,rfl⟩
    · rfl
    · exfalso; apply hs; apply sepFacts.2.2; exact List.mem_flatMap.mpr ⟨k,hk,by simp⟩
  · change j=0 at hj; subst j
    have h : N i ≤ 2 := by simp [ok,K,N] at hw; unfold N; omega
    rcases small h with rfl|⟨k,hk,rfl⟩
    · rfl
    · exfalso; apply hs; apply sepFacts.2.2; exact List.mem_flatMap.mpr ⟨k,hk,by simp⟩
lemma unique {x y : P} (hx : V x) (hy : V y) (h : x.1=y.1 ∨ x.2=y.2) : x=y := by
  apply sub_eq_zero.mp (equal_aux (dok hx hy) (sep hx hy) ?_)
  simpa only [Prod.fst_sub,Prod.snd_sub,sub_eq_zero] using h

def steps : ℕ → List (List ℕ)
| 0 => [[]]
| 1 => []
| n+2 => ((steps n).map (2 :: ·)) ++ (match n with | 0 => [] | k+1 => (steps k).map (3 :: ·))
def patch (n : ℕ) : List ℕ → List P
| [] => []
| k :: ks => a n :: (if k=3 then [a n+a (n+k)] else []) ++ patch (n+k) ks
def patches := ((List.range 3).flatMap fun n => (steps 12).map (patch n))
def child (L : List P) := (0::L).flatMap fun x => D.map fun d => T x + d
def extendsP (L : List P) := D.all fun d => patches.any fun l => l.all fun y => (child L).contains (d+y)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma localCert : patches.all extendsP = true := by decide +kernel
lemma around {v : P} (hv : V v) : ∃ L ∈ patches, ∀ y ∈ L, V (v+y) := by
  induction hv with
  | zero =>
    have h : patches.any (fun l => l.all (D.contains ·)) := by decide +kernel
    simp only [List.any_eq_true,List.all_eq_true,List.contains_iff_mem] at h
    obtain ⟨L,hL,h⟩ := h
    refine ⟨L,hL,fun y hy => ?_⟩
    simpa only [Tzero,zero_add] using V.step V.zero (h y hy)
  | @step v hv d hd ih =>
    obtain ⟨L,hL,h⟩ := ih
    have h' := (List.all_eq_true.mp localCert) L hL
    simp only [extendsP,List.all_eq_true,List.any_eq_true,List.contains_iff_mem] at h'
    obtain ⟨M,hM,hm⟩ := h' d hd
    refine ⟨M,hM,fun y hy => ?_⟩
    have hmem := hm y hy
    simp only [child,List.mem_flatMap,List.mem_map,List.mem_cons] at hmem
    obtain ⟨x,hx,e,he,heq⟩ := hmem
    have hx' : V (v+x) := by rcases hx with rfl|hx; simpa using hv; exact h x hx
    have hz := V.step hx' he
    rwa [Tadd,add_assoc,heq,← add_assoc] at hz

def proj (b : Bool) (v : P) := if b then v.1 else v.2
lemma proj_add (b : Bool) (v w : P) : proj b (v+w) = proj b v+proj b w := by cases b <;> rfl
lemma fill (C : I → Prop) (h0 : C (0,0)) (hmove : ∀ p, C p → ∀ k < 6, C (p + E k)) : ∀ p, C p := by
  intro (i,j)
  have hx : C (i,0) := by
    induction i using Int.induction_on with
    | zero => exact h0
    | succ k ih => exact hmove _ ih 0 (by decide)
    | pred k ih => simpa [E,sub_eq_add_neg] using hmove _ ih 3 (by decide)
  induction j using Int.induction_on with
  | zero => exact hx
  | succ k ih => simpa [E] using hmove _ ih 1 (by decide)
  | pred k ih => simpa [E,sub_eq_add_neg] using hmove _ ih 4 (by decide)
lemma cover (b : Bool) : ∀ p : I, ∃ v, V v ∧ proj b v = p := by
  have hcert : ∀ b : Bool, patches.all fun L => (List.range 6).all fun k => L.any fun y => proj b y == E k := by decide +kernel
  refine fill (fun p => ∃ v, V v ∧ proj b v = p) ⟨0,V.zero, by cases b <;> rfl⟩ ?_
  intro p hp k hk
  obtain ⟨v,hv,rfl⟩ := hp
  obtain ⟨L,hL,hy⟩ := around hv
  have h := hcert b
  simp only [List.all_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨y,h1,h2⟩ := h L hL k hk
  exact ⟨v+y,hy y h1,by rw [proj_add,h2]⟩
end G

open G

theorem OMA.solution : type_of% @OMA.S_oeis_a367147.main := by
  let H (b : Bool) : {v // V v} ≃ I := Equiv.ofBijective (fun v => proj b v.val) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply unique x.property y.property
      cases b
      · exact Or.inr h
      · exact Or.inl h
    · intro p
      obtain ⟨v,hv,h⟩ := cover b p
      exact ⟨⟨v,hv⟩,h⟩)
  refine ⟨(H true).symm.trans (H false),fun p => ?_⟩
  let v := (H true).symm p
  have hp : v.val.1 = p := (H true).apply_symm_apply p
  change dist (S_oeis_a367147.triangularPoint p) (S_oeis_a367147.rotatedTriangularPoint v.val.2) ≤ _
  rw [←hp,bridge]
  exact vbound v.property