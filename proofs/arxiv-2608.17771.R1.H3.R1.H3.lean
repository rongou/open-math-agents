import OMAReductions.R_arxiv_2608_17771_R1_H3_R1

-- Credit: @longvvy

/-!
A filtered dimension proof of the affine point bound. Measure the length of prime
chains separately at each rational point. Cutting by a polynomial costs at most
one step of this length. In the other direction, sum the resulting inequalities
for the dimensions of spaces of polynomials of bounded total degree.
-/

open MvPolynomial Finset Module
open scoped Classical
noncomputable section
namespace AffinePointBound

section Chains
variable {R : Type} [CommRing R]

/-- A chain of length n ending at p and lying over I. The endpoint is assumed
prime separately. -/
private def Tall (I p : Ideal R) : ℕ → Prop
  | 0 => I ≤ p
  | n+1 => ∃ q : Ideal R, q.IsPrime ∧ q < p ∧ Tall I q n

private theorem Tall.le {I p : Ideal R} {n : ℕ} (h : Tall I p n) : I ≤ p := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    obtain ⟨q, _, hq, ht⟩ := h
    exact (ih ht).trans hq.le

private theorem Tall.mono {I J p : Ideal R} {n : ℕ} (h : Tall I p n) (e : J ≤ I) :
    Tall J p n := by
  induction n generalizing p with
  | zero => exact e.trans h.le
  | succ n ih =>
    obtain ⟨q, hq, lt, ht⟩ := h
    exact ⟨q, hq, lt, ih ht⟩

private theorem Tall.split {I J L p : Ideal R} {n : ℕ} [p.IsPrime] (h : Tall I p n)
    (hs : ∀ q : Ideal R, q.IsPrime → I ≤ q → J ≤ q ∨ L ≤ q) :
    Tall J p n ∨ Tall L p n := by
  induction n generalizing p with
  | zero => exact hs p inferInstance h.le
  | succ n ih =>
    obtain ⟨q, hq, lt, ht⟩ := h
    rcases ih ht with hj | hl
    · exact Or.inl ⟨q,hq,lt,hj⟩
    · exact Or.inr ⟨q,hq,lt,hl⟩

private theorem pull_push {I p : Ideal R} (h : I ≤ p) :
    (p.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr h]

private theorem prime_push {I p : Ideal R} [p.IsPrime] (h : I ≤ p) :
    (p.map (Ideal.Quotient.mk I)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

private theorem Tall.height {I p : Ideal R} {n : ℕ} [p.IsPrime] (h : Tall I p n) :
    (n : ℕ∞) ≤ (p.map (Ideal.Quotient.mk I)).height := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨q,hq,lt,ht⟩ := h
    have := prime_push ht.le
    have := prime_push (ht.le.trans lt.le)
    have hlt : q.map (Ideal.Quotient.mk I) < p.map (Ideal.Quotient.mk I) := by
      refine lt_of_le_not_ge (Ideal.map_mono lt.le) fun he => lt.not_ge ?_
      have h' := Ideal.comap_mono (f := Ideal.Quotient.mk I) he
      rwa [pull_push ht.le, pull_push (ht.le.trans lt.le)] at h'
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih ht) _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

private theorem chain_pull {T : Type} [CommRing T] (g : R →+* T)
    (hg : Function.Surjective g) (I : Ideal R) (hi : I ≤ RingHom.ker g)
    (p : Ideal T) [p.IsPrime] (n : ℕ) (hn : (n : ℕ∞) ≤ p.height) :
    Tall I (p.comap g) n := by
  induction n generalizing p with
  | zero =>
    rw [RingHom.ker_eq_comap_bot] at hi
    exact hi.trans (Ideal.comap_mono bot_le)
  | succ n ih =>
    have hne : ¬ p.height ≤ (n : ℕ∞) := by
      rw [Nat.cast_succ] at hn
      exact not_le.mpr (lt_of_lt_of_le (show (n : ℕ∞) < (n : ℕ∞) + 1 by exact ENat.lt_natCast_add_one_iff.mpr le_rfl) hn)
    rw [Ideal.height_le_iff] at hne
    push Not at hne
    obtain ⟨q,hq,hlt,hge⟩ := hne
    refine ⟨q.comap g, inferInstance, lt_of_le_not_ge (Ideal.comap_mono hlt.le) ?_, ih q hge⟩
    intro hh
    have h' := Ideal.map_mono (f := g) hh
    rw [Ideal.map_comap_of_surjective g hg, Ideal.map_comap_of_surjective g hg] at h'
    exact hlt.not_ge h'

private theorem singleton_le {a : R} {p : Ideal R} (h : a ∈ p) :
    Ideal.span {a} ≤ p := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)

private theorem Tall.cut [IsNoetherianRing R] {I p : Ideal R} [p.IsPrime]
    {n : ℕ} (h : Tall I p (n+1)) {a : R} (ha : a ∈ p) :
    Tall (I ⊔ Ideal.span {a}) p n := by
  let u := Ideal.Quotient.mk I
  let P := p.map u
  let J := Ideal.span ({u a} : Set (R ⧸ I))
  let v := Ideal.Quotient.mk J
  have : P.IsPrime := prime_push h.le
  have he : J ≤ P := singleton_le (Ideal.mem_map_of_mem u ha)
  have : (P.map v).IsPrime := prime_push he
  have hn : (n : ℕ∞) ≤ (P.map v).height := by
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    have hh := h.height
    rw [Nat.cast_succ] at hh
    exact hh.trans (Ideal.height_le_height_add_one_of_mem (Ideal.mem_map_of_mem u ha))
  have hk : I ⊔ Ideal.span {a} ≤ RingHom.ker (v.comp u) := by
    refine sup_le (fun x hx => ?_) (singleton_le ?_)
    · change v (u x) = 0
      rw [show u x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (u a)))
  have hc : (P.map v).comap (v.comp u) = p := by
    change ((P.map v).comap v).comap u = p
    rw [show (P.map v).comap v = P from pull_push he]
    exact pull_push h.le
  exact hc ▸ chain_pull (v.comp u)
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective) _ hk (P.map v) n hn

end Chains

variable {K : Type} [Field K] {m : ℕ}
private abbrev Poly (K : Type) [Field K] (m : ℕ) := MvPolynomial (Fin m) K

private abbrev V (K : Type) [Field K] (m n : ℕ) := restrictTotalDegree (Fin m) K n

private def qMap (I : Ideal (Poly K m)) (n : ℕ) : V K m n →ₗ[K] Poly K m ⧸ I :=
  (Ideal.Quotient.mkₐ K I).toLinearMap.comp (V K m n).subtype

private def H (I : Ideal (Poly K m)) (n : ℕ) : ℕ :=
  finrank K (qMap I n).range

private theorem H_mono (I : Ideal (Poly K m)) : Monotone (H I) := by
  intro n t h
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,(mem_restrictTotalDegree _ _ _).mpr
    (((mem_restrictTotalDegree _ _ _).mp x.property).trans h)⟩, rfl⟩

private theorem H_pos {I : Ideal (Poly K m)} (hi : I ≠ ⊤) (n : ℕ) : 1 ≤ H I n := by
  apply Submodule.one_le_finrank_iff.mpr
  intro eq
  let x : V K m n := ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
  have hx : qMap I n x ∈ (qMap I n).range := ⟨x,rfl⟩
  rw [eq, Submodule.mem_bot] at hx
  exact hi ((Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hx))

private def residual (I : Ideal (Poly K m)) (a : Poly K m) : Ideal (Poly K m) :=
  Submodule.comap (LinearMap.mul (Poly K m) (Poly K m) a) I

private theorem residual_prime {I : Ideal (Poly K m)} [hp : I.IsPrime]
    {a : Poly K m} (ha : a ∉ I) : residual I a = I := by
  ext x
  change a*x ∈ I ↔ x ∈ I
  exact ⟨fun h => (hp.mem_or_mem h).resolve_left ha, I.mul_mem_left a⟩

/-- Multiplication by a identifies the residual contribution inside the kernel
of the projection onto the cut. Both contributions fit in degree n+D. -/
private theorem H_step (I : Ideal (Poly K m)) (a : Poly K m) (n D : ℕ)
    (ha : a.totalDegree ≤ D) :
    H (I ⊔ Ideal.span {a}) n + H (residual I a) n ≤ H I (n+D) := by
  let J := I ⊔ Ideal.span {a}
  let W := (qMap I (n+D)).range
  let π : W →ₗ[K] Poly K m ⧸ J :=
    (Ideal.Quotient.factorₐ K (show I ≤ J from le_sup_left)).toLinearMap.comp W.subtype
  have hp : H J n ≤ finrank K π.range := by
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    let y : V K m (n+D) := ⟨x.val,(mem_restrictTotalDegree _ _ _).mpr
      (((mem_restrictTotalDegree _ _ _).mp x.property).trans (Nat.le_add_right _ _))⟩
    exact ⟨⟨qMap I (n+D) y,y,rfl⟩,rfl⟩
  let u : V K m n →ₗ[K] Poly K m ⧸ I :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp
      ((LinearMap.mul K (Poly K m) a).comp (V K m n).subtype)
  have hu (x : V K m n) : u x ∈ W := by
    have hx := (mem_restrictTotalDegree _ _ _).mp x.property
    have hd : (a * x.val).totalDegree ≤ n+D :=
      (totalDegree_mul _ _).trans ((Nat.add_le_add ha hx).trans (Nat.add_comm D n).le)
    exact ⟨⟨a*x.val,(mem_restrictTotalDegree _ _ _).mpr hd⟩,rfl⟩
  let b := u.codRestrict W hu
  have hk : b.ker = (qMap (residual I a) n).ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    change Ideal.Quotient.mk I (a*x.val) = 0 ↔ Ideal.Quotient.mk (residual I a) x.val = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have he : b.range ≤ π.ker := by
    rintro _ ⟨x,rfl⟩
    change Ideal.Quotient.mk J (a*x.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (J.mul_mem_right _ ((show Ideal.span {a} ≤ J from le_sup_right) (Ideal.subset_span (Set.mem_singleton a))))
  have hb := b.finrank_range_add_finrank_ker
  rw [hk] at hb
  have hr : H (residual I a) n = finrank K b.range :=
    Nat.add_right_cancel ((qMap (residual I a) n).finrank_range_add_finrank_ker.trans hb.symm)
  rw [hr]
  exact (Nat.add_le_add hp (Submodule.finrank_mono he)).trans
    π.finrank_range_add_finrank_ker.le

/-- Summing the differences F(i+D)-F(i) leaves at most D top terms. -/
private theorem telescope (F G : ℕ → ℕ) (hm : Monotone F) (D : ℕ)
    (h : ∀ i, G i + F i ≤ F (i+D)) (N : ℕ) :
    ∑ i ∈ range (N+1), G i ≤ D * F (N+D) := by
  have h1 := sum_le_sum (s := range (N+1)) fun i _ => h i
  rw [sum_add_distrib] at h1
  have h2 := sum_range_add F D (N+1)
  rw [Nat.add_comm D (N+1), sum_range_add F (N+1) D] at h2
  have he : (∑ i ∈ range (N+1), F (D+i)) = ∑ i ∈ range (N+1), F (i+D) :=
    sum_congr rfl fun i _ => by rw [Nat.add_comm D i]
  rw [he] at h2
  have h3 : (∑ i ∈ range D, F (N+1+i)) ≤ D * F (N+D) := by
    simpa using sum_le_sum (s := range D)
      (fun i hi => hm (show N+1+i ≤ N+D by have := mem_range.mp hi; omega))
  omega

open Filter

/-- Compare the top coefficients without assuming any Hilbert polynomial theorem. -/
private theorem compare_growth (a b c m : ℕ)
    (h : ∀ n : ℕ, a * (n+m).choose m ≤ b * (n+c+m).choose m) : a ≤ b := by
    have ht : Tendsto (fun n : ℕ => (b : ℝ) * (1 + ((c+m : ℕ) : ℝ) / (n : ℝ))^m)
        atTop (nhds (b : ℝ)) := by
      have hz : Tendsto (fun n : ℕ => ((c+m : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_nhds (x := (1:ℝ))).add hz).pow m).const_mul (b:ℝ)
    suffices (a : ℝ) ≤ b by exact_mod_cast this
    apply ge_of_tendsto ht
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hN : a * n^m ≤ b * (n+c+m)^m := by
      calc
        _ ≤ a * (n+m).descFactorial m := Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left (by omega : n ≤ n+m+1-m) m).trans
            (Nat.pow_sub_le_descFactorial _ _)
        _ ≤ b * (n+c+m).descFactorial m := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
            mul_left_comm a, mul_left_comm b]
          exact Nat.mul_le_mul_left _ (h n)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (1:ℝ) + ((c+m : ℕ) : ℝ) / n = ((n+c+m : ℕ) : ℝ) / n by
          push_cast; field_simp; ring, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hn' m)]
    exact_mod_cast hN

/-- Pad the exponent vector with one slack coordinate. -/
private theorem ambient (I : Ideal (Poly K m)) (n : ℕ) :
    H I n ≤ (n+m).choose m := by
  let A := (univ : Finset (Option (Fin m))).finsuppAntidiag n
  let v (a : Option (Fin m) →₀ ℕ) : Poly K m :=
    monomial (Finsupp.equivFunOnFinite.symm fun i => a (some i)) 1
  let T := A.image v
  have hle : V K m n ≤ Submodule.span K (T : Set (Poly K m)) := by
    intro p hp
    have hd := (mem_restrictTotalDegree _ _ _).mp hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hs' := (le_totalDegree hs).trans hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at hs'
    let a : Option (Fin m) →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i => Option.elim i (n - ∑ j, s j) s)
    have ha : a ∈ A := by
      refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel hs'
    have hv : v a = monomial s 1 := by
      have he : Finsupp.equivFunOnFinite.symm (fun i => a (some i)) = s := by
        ext i
        rfl
      unfold v
      rw [he]
    have hv' : v a ∈ Submodule.span K (T : Set (Poly K m)) :=
      Submodule.subset_span (mem_image_of_mem _ ha)
    simpa [hv, smul_monomial] using Submodule.smul_mem _ (coeff s p) hv'
  have ht : finrank K (Submodule.span K (T : Set (Poly K m))) ≤ T.card := by
    simpa using (finrank_span_le_card (R := K) (T : Set (Poly K m)))
  have hc : A.card = (n+m).choose m := by
    dsimp [A]
    rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_option, Fintype.card_fin,
      show m+1+n-1 = n+m by omega, ← Nat.choose_symm (show n ≤ n+m by omega)]
    simp
  exact (qMap I n).finrank_range_le.trans ((Submodule.finrank_mono hle).trans
    (ht.trans (card_image_le.trans hc.le)))

private def cost (d q k s : ℕ) : ℕ := d^(s-k) * q^(min s k)

private theorem cost_succ (d q k s : ℕ) :
    cost d q k (s+1) = cost d q k s * (if k ≤ s then d else q) := by
  unfold cost
  by_cases h : k ≤ s
  · rw [if_pos h, min_eq_right h, min_eq_right (by omega : k ≤ s+1),
      show s+1-k = (s-k)+1 by omega, pow_succ]
    ring
  · rw [if_neg h, min_eq_left (by omega : s ≤ k), min_eq_left (by omega : s+1 ≤ k),
      show s+1-k = s-k by omega, pow_succ, mul_assoc]

private def Growth (I : Ideal (Poly K m)) (s A B : ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, A * (n+s).choose s ≤ B * H I (n+c)

private theorem Growth.cut {I : Ideal (Poly K m)} [I.IsPrime]
    {s A B D : ℕ} {a : Poly K m} (ha : a ∉ I) (hd : a.totalDegree ≤ D)
    (hg : Growth (I ⊔ Ideal.span {a}) s A B) : Growth I (s+1) A (B*D) := by
  obtain ⟨c,hc⟩ := hg
  refine ⟨c+D, fun n => ?_⟩
  let J := I ⊔ Ideal.span {a}
  have he := telescope (fun i => H I (i+c)) (fun i => H J (i+c))
    (fun _ _ hij => H_mono I (Nat.add_le_add_right hij c)) D (fun i => by
      have ht := H_step I a (i+c) D hd
      rw [residual_prime ha, show i+c+D = i+D+c by omega] at ht
      exact ht) n
  have hh := sum_le_sum (s := range (n+1)) fun i _ => hc i
  rw [← mul_sum, ← mul_sum, Nat.sum_range_add_choose] at hh
  rw [show n+(s+1) = n+s+1 by omega, show n+(c+D) = n+D+c by omega, mul_assoc B]
  exact hh.trans (Nat.mul_le_mul_left B he)

private theorem Growth.join {I : Ideal (Poly K m)} {s A A' B : ℕ} {a : Poly K m}
    (hg : Growth (I ⊔ Ideal.span {a}) s A B)
    (hr : Growth (residual I a) s A' B) : Growth I s (A+A') B := by
  obtain ⟨c,hc⟩ := hg
  obtain ⟨e,he⟩ := hr
  refine ⟨c+e+a.totalDegree, fun n => ?_⟩
  rw [add_mul, ← Nat.add_assoc n (c+e) a.totalDegree]
  have h₁ := (hc n).trans (Nat.mul_le_mul_left B (H_mono _ (show n+c ≤ n+(c+e) by omega)))
  have h₂ := (he n).trans (Nat.mul_le_mul_left B (H_mono _ (show n+e ≤ n+(c+e) by omega)))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left B (H_step I a _ _ le_rfl)

private abbrev point (x : Fin m → K) := RingHom.ker (eval x)

private theorem point_prime (x : Fin m → K) : (point x).IsPrime := RingHom.ker_isPrime _

private def plug (x : Fin m → K) (n : ℕ) : Poly K m →ₐ[K] Poly K m :=
  bind₁ (fun i => if i.val < n then C (x i) else X i)

private theorem plug_lt (x : Fin m → K) {n : ℕ} (hn : n < m) :
    RingHom.ker (plug x n) < RingHom.ker (plug x (n+1)) := by
  have he : ∀ p, plug x (n+1) (plug x n p) = plug x (n+1) p := by
    intro p
    unfold plug
    rw [bind₁_bind₁]
    congr 2
    funext i
    by_cases hi : i.val < n
    · simp [hi, show i.val < n+1 by omega]
    · simp [hi]
  refine lt_of_le_not_ge (fun p hp => ?_) fun h => ?_
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← he p,hp,map_zero]
  · let i : Fin m := ⟨n,hn⟩
    have hp : X i - C (x i) ∈ RingHom.ker (plug x (n+1)) := by
      simp [RingHom.mem_ker, plug, i]
    have hh := h hp
    simp [RingHom.mem_ker, plug, i, sub_eq_zero] at hh
    have := congrArg totalDegree hh
    simp at this

private theorem point_chain (x : Fin m → K) : Tall ⊥ (point x) m := by
  have h (n : ℕ) (hn : n ≤ m) : Tall ⊥ (RingHom.ker (plug x n)) n := by
    induction n with
    | zero => exact (bot_le : (⊥ : Ideal (Poly K m)) ≤ _)
    | succ n ih => exact ⟨_,RingHom.ker_isPrime _,plug_lt x hn,ih (by omega)⟩
  have he (p : Poly K m) : plug x m p = C (eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [plug]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,hp,map_mul,eval_X,map_mul]
      simp [plug]
  have eq : RingHom.ker (plug x m) = point x := by
    ext p
    simp [point, RingHom.mem_ker, he]
  rw [← eq]
  exact h m le_rfl

private theorem point_le (x : Fin m → K) (I : Ideal (Poly K m))
    (h : ∀ i, X i - C (x i) ∈ I) : point x ≤ I := by
  let u := Ideal.Quotient.mk I
  have he (p : Poly K m) : u p = u (C (eval x p)) := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [eval_C]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,hp,map_mul,eval_X,map_mul,map_mul]
      exact congrArg (_ * ·) (Ideal.Quotient.eq.mpr (h i))
  intro p hp
  change eval x p = 0 at hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change u p = 0
  rw [he,hp,map_zero,map_zero]

private theorem proper_cut {I : Ideal (Poly K m)} {a : Poly K m} {x : Fin m → K}
    (hi : I ≤ point x) (ha : a ∈ point x) : I ⊔ Ideal.span {a} ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_isPrime (eval x)).ne_top (sup_le hi (singleton_le ha))

/-- If there are two different points on a prime, even a linear polynomial
can force growth by at least one in every degree. -/
private theorem base_bound (I : Ideal (Poly K m)) [hp : I.IsPrime]
    (S : Finset (Fin m → K)) (hs : ∀ x ∈ S, I ≤ point x) : S.card ≤ H I S.card := by
  by_cases ht : 1 < S.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp ht
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    let a : Poly K m := X i - C (x i)
    have ha : a ∉ I := by
      intro h
      have h' := hs y hy h
      exact hi (by simpa [point, RingHom.mem_ker, a, sub_eq_zero, eq_comm] using h')
    have hz : a ∈ point x := by simp [point, RingHom.mem_ker,a]
    have h (n : ℕ) : n ≤ H I n := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hstep := H_step I a n 1 ((totalDegree_sub_C_le _ _).trans (by simp))
        rw [residual_prime ha] at hstep
        have := H_pos (proper_cut (hs x hx) hz) n
        omega
    exact h _
  · exact (le_of_not_gt ht).trans (H_pos hp.ne_top _)

variable [Fintype K]

/-- Below the prescribed dimension, cut by all values of a nonconstant
coordinate at once. This polynomial vanishes at every rational point. -/
private theorem field_cut {I : Ideal (Poly K m)} [I.IsPrime]
    {x : Fin m → K} {s : ℕ} (h : Tall I (point x) (s+1)) :
    ∃ a : Poly K m, a ∉ I ∧ a.totalDegree ≤ Fintype.card K ∧ ∀ y, a ∈ point y := by
  have hex : ∃ i, X i - C (x i) ∉ I := by
    by_contra! hn
    obtain ⟨p,_,lt,hh⟩ := h
    exact lt.not_ge ((point_le x I hn).trans hh.le)
  obtain ⟨i,hi⟩ := hex
  let f (c : K) : Poly K m := X i - C c
  refine ⟨∏ c, f c, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨c,_,hc⟩ := Ideal.IsPrime.prod_mem_iff.mp hp
    have he : x i = c := by
      simpa [point,RingHom.mem_ker,f,sub_eq_zero] using h.le hc
    rw [he] at hi
    exact hi hc
  · apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _c : K, (1 : ℕ) := sum_le_sum fun c _ =>
        (totalDegree_sub_C_le _ c).trans (by simp)
      _ = _ := by simp
  · intro y
    have := point_prime y
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨y i,mem_univ _,by simp [point,RingHom.mem_ker,f]⟩

/-- A chain longer than k cannot lie entirely over the input ideal.
Use an input equation whenever this applies, then the field equations. -/
private theorem choose_cut {d k r s : ℕ} {f : Fin r → Poly K m}
    (hd : ∀ i, (f i).totalDegree ≤ d)
    (hdim : ringKrullDim (Poly K m ⧸ Ideal.span (Set.range f)) ≤ ((k : ℕ∞) : WithBot ℕ∞))
    {I : Ideal (Poly K m)} [I.IsPrime] {x : Fin m → K} (h : Tall I (point x) (s+1)) :
    ∃ a : Poly K m, a ∉ I ∧ a.totalDegree ≤ (if k ≤ s then d else Fintype.card K) ∧
      ∀ y, (∀ i, eval y (f i) = 0) → a ∈ point y := by
  by_cases hk : k ≤ s
  · rw [if_pos hk]
    have hex : ∃ i, f i ∉ I := by
      by_contra! hsub
      let J := Ideal.span (Set.range f)
      have hj : J ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hsub)
      have := point_prime x
      have ht := h.mono hj
      have hp := prime_push ht.le
      have hle := WithBot.coe_le_coe.mp ((Ideal.height_le_ringKrullDim_of_isPrime
        (I := (point x).map (Ideal.Quotient.mk J))).trans hdim)
      have bad : s+1 ≤ k := Nat.cast_le.mp (ht.height.trans hle)
      omega
    obtain ⟨i,hi⟩ := hex
    exact ⟨f i,hi,hd i,fun _ hy => hy i⟩
  · rw [if_neg hk]
    obtain ⟨a,ha,hd',hz⟩ := field_cut h
    exact ⟨a,ha,hd',fun y _ => hz y⟩

/-- Noetherian induction permits both kinds of step. For a nonprime ideal,
split the points according to which of the two larger ideals admits the
required chain. For a prime ideal take a proper cut and sum in degree. -/
private theorem growth_bound {d k r : ℕ} {f : Fin r → Poly K m}
    (hd : ∀ i, (f i).totalDegree ≤ d)
    (hdim : ringKrullDim (Poly K m ⧸ Ideal.span (Set.range f)) ≤ ((k : ℕ∞) : WithBot ℕ∞))
    (I : Ideal (Poly K m)) (s : ℕ) (S : Finset (Fin m → K))
    (hz : ∀ x ∈ S, ∀ i, eval x (f i) = 0) (ht : ∀ x ∈ S, Tall I (point x) s) :
    Growth I s S.card (cost d (Fintype.card K) k s) := by
  induction I using WellFoundedGT.induction generalizing s S with
  | ind I ih =>
    rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact ⟨0, fun n => by simp [he]⟩
    by_cases hp : I.IsPrime
    · cases s with
      | zero =>
        have hh := base_bound I S (fun y hy => (ht y hy).le)
        refine ⟨S.card,fun n => ?_⟩
        simpa [cost] using hh.trans (H_mono I (Nat.le_add_left S.card n))
      | succ s =>
        obtain ⟨a,ha,hdeg,hvan⟩ := choose_cut hd hdim (ht x hx)
        have hlt : I < I ⊔ Ideal.span {a} := by
          refine lt_of_le_not_ge le_sup_left fun h => ha ?_
          exact (le_trans le_sup_right h : Ideal.span {a} ≤ I) (Ideal.subset_span rfl)
        rw [cost_succ]
        refine Growth.cut ha hdeg (ih _ hlt s S hz ?_)
        intro y hy
        have := point_prime y
        exact (ht y hy).cut (hvan y (hz y hy))
    · have hne := ne_top_of_le_ne_top (point_prime x).ne_top (ht x hx).le
      rw [Ideal.isPrime_iff, and_iff_right hne] at hp
      push Not at hp
      obtain ⟨a,b,hab,ha,hb⟩ := hp
      let J := I ⊔ Ideal.span {a}
      let L := residual I a
      have hj : I < J := by
        refine lt_of_le_not_ge le_sup_left fun h => ha ?_
        exact (le_trans le_sup_right h : Ideal.span {a} ≤ I) (Ideal.subset_span rfl)
      have hl : I < L :=
        lt_of_le_not_ge (fun z hz' => I.mul_mem_left a hz') fun h => hb (h hab)
      let P (y : Fin m → K) := Tall J (point y) s
      have hs (y) (hy : y ∈ S) (hn : ¬ P y) : Tall L (point y) s := by
        have := point_prime y
        refine ((ht y hy).split (J := J) (L := L) ?_).resolve_left hn
        intro q hq hi
        by_cases h : a ∈ q
        · exact Or.inl (sup_le hi (singleton_le h))
        · exact Or.inr fun z hz' => (hq.mem_or_mem (hi (show a*z ∈ I from hz'))).resolve_left h
      have h₁ := ih J hj s (S.filter P) (fun y hy => hz y (mem_filter.mp hy).1)
        (fun _ hy => (mem_filter.mp hy).2)
      have h₂ := ih L hl s (S.filter fun y => ¬ P y) (fun y hy => hz y (mem_filter.mp hy).1)
        (fun y hy => hs y (mem_filter.mp hy).1 (mem_filter.mp hy).2)
      rw [← card_filter_add_card_filter_not (s := S) P]
      exact Growth.join h₁ h₂

end AffinePointBound

open AffinePointBound OMA.S_arxiv_2608_17771

theorem OMA.solution : OMA.R_arxiv_2608_17771_R1_H3_R1.H3 := by
  intro K _ _ d m k r _ hkm hr _ _ f hf
  let S := univ.filter fun x : Fin m → K => ∀ i, eval x (f i) = 0
  obtain ⟨c,hc⟩ := growth_bound hf.2.1 hf.2.2 ⊥ m S
    (fun _ hx => (mem_filter.mp hx).2) (fun x _ => point_chain x)
  have h := compare_growth S.card (cost d (Fintype.card K) k m) c m fun n =>
    (hc n).trans (Nat.mul_le_mul_left _ (ambient _ _))
  change S.card ≤ predictedMaximum d m k r (Fintype.card K)
  simpa [predictedMaximum, hr, cost, min_eq_right hkm.le] using h
