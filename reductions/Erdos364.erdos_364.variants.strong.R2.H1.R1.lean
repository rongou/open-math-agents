import OMAReductions.R_Erdos364_erdos_364_variants_strong_R2

-- Reduction Erdos364.erdos_364.variants.strong.R2.H1.R1 of step Erdos364.erdos_364.variants.strong.R2.H1
-- Credit: @Ethant35

/-!
Replace the endpoints by their coprime parts, then strip off all primes of
valuation one. Writing the resulting numbers as a*u and b*v leaves coprime
powerful cores a and b. The removed factors u and v occur in their radical.
A small nonzero gap forces an exceptional partial quotient of b/a after its
initial integer part. Conversely, reconstruct the two endpoints from the
continuants of any exceptional division. Thus the two finiteness conditions
together are equivalent to the original uniform estimate.

The scaling observation in the converse is due to @yy5652-hash (desk note
1653426). The product calculation for radicals also appears in the proof of
ABC.abc.variants.quality.R1.H1 by @ptc-prover-bot.
-/

namespace OMA.R_Erdos364_erdos_364_variants_strong_R2_H1_R1

/-- Only finitely many coprime powerful pairs have an exceptional last
Euclidean quotient. Begin with the remainder of b on division by a. -/
def H1 : Prop :=
  ∀ e : ℕ, 0 < e →
    {p : ℕ × ℕ | let a := p.1; let b := p.2
      1 < a ∧ a < b ∧ a.Powerful ∧ b.Powerful ∧ a.Coprime b ∧
      ∃ i < a, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
        t.2 = 1 ∧ a*b * (∏ q ∈ (a*b).primeFactors, q)^e < t.1^e}.Finite

/-- The corresponding finiteness problem for intermediate divisions.
The initial quotient b / a is excluded from both statements. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e →
    {p : ℕ × ℕ | let a := p.1; let b := p.2
      1 < a ∧ a < b ∧ a.Powerful ∧ b.Powerful ∧ a.Coprime b ∧
      ∃ i < a, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
        1 < t.2 ∧ a*b * (∏ q ∈ (a*b).primeFactors, q)^e < (t.1 / t.2)^e}.Finite

section
set_option maxHeartbeats 550000 in
/-- A bound on all quotients after the initial division controls every
rational approximation to b/a. Descent keeps the extra h on the left.
This pays for rounding at each step without a factor for the length. -/
private lemma approximation (K : ℕ) (hK : 4 ≤ K) (a b : ℕ) (ha : 0 < a)
    (hq : ∀ i < a, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
      t.1 / t.2 + 3 ≤ K)
    (u v : ℕ) (hv : 0 < v) (h : ℕ) (hh : 0 < h)
    (he : Nat.dist (b*v) (a*u) = h) : a + h ≤ K*v*h := by
  induction a using Nat.strong_induction_on generalizing b u v with
  | h a ih =>
    by_cases hs : a ≤ 2*h
    · have hkv : 4 ≤ K*v := by simpa using Nat.mul_le_mul hK hv
      exact le_trans (by omega : a+h ≤ 4*h) (Nat.mul_le_mul_right _ hkv)
    let r := b % a
    let q := b / a
    have hra : r < a := Nat.mod_lt _ ha
    have hb : b*v = a*(q*v) + r*v := by
      calc
        b*v = (a*q+r)*v := congrArg (· * v) (Nat.div_add_mod b a).symm
        _ = _ := by ring
    have hk : q*v ≤ u := by
      by_contra! hd
      have hm : a*u+a ≤ a*(q*v) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd
      have := Nat.dist_tri_left' (b*v) (a*u)
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hk
    have hdist : Nat.dist (r*v) (a*k) = h := by
      rwa [hb,hk,mul_add,Nat.dist_add_add_left] at he
    have hleft := Nat.dist_tri_left' (r*v) (a*k)
    have hright := Nat.dist_tri_left (r*v) (a*k)
    have hrv : r*v ≤ a*v := Nat.mul_le_mul_right _ hra.le
    have hkv : k ≤ v := by
      by_contra! hd
      have hm : a*v+a ≤ a*k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hd
      omega
    have hfirst : a/r + 3 ≤ K := hq 0 ha
    have hbound : K*h ≤ K*v*h := by
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv)
    by_cases hz : k = 0
    · have hrh : r*v = h := by simpa [hz,Nat.dist_zero_right] using hdist
      have hr : 0 < r := Nat.pos_of_mul_pos_right (hrh.symm ▸ hh)
      have hr' : r ≤ h := hrh ▸ Nat.le_mul_of_pos_right _ hv
      have hl := (Nat.lt_mul_div_succ a hr).trans_le
        (Nat.mul_le_mul hr' (show a/r+1 ≤ K-1 by omega))
      rw [mul_comm, Nat.sub_mul, one_mul] at hl
      omega
    have hr : 0 < r := by
      by_contra! hzero
      have hr0 : r*v = 0 := by simp [show r = 0 by omega]
      have ha' := Nat.le_mul_of_pos_right a (show 0 < k by omega)
      omega
    rcases hkv.eq_or_lt with hkv | hkv
    · subst k
      have hdiff : (a-r)*v=h := by
        rw [Nat.sub_mul]
        exact (Nat.dist_eq_sub_of_le hrv).symm.trans hdist
      have hsmall : a-r ≤ h := hdiff ▸ Nat.le_mul_of_pos_right _ hv
      have hmod : a%r = a-r := by
        rw [Nat.mod_eq_sub_mod hra.le, Nat.mod_eq_of_lt (by omega)]
      have hsnd : r / (a-r) + 3 ≤ K := by
        rw [← hmod]
        exact hq 1 (by omega)
      have hl := (Nat.lt_mul_div_succ r (show 0 < a-r by omega)).trans_le
        (Nat.mul_le_mul hsmall (show r/(a-r)+1 ≤ K-2 by omega))
      rw [mul_comm,Nat.sub_mul] at hl
      omega
    · have hc (i : ℕ) (hi : i < r) :
          let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (r, a % r)
          t.1 / t.2 + 3 ≤ K := by
        have hl := hq (i+1) (by omega)
        rw [Function.iterate_succ_apply] at hl
        exact hl
      have hrec := ih r hra a hr hc v k (by omega) (by rw [Nat.dist_comm]; exact hdist)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
      calc
        (a+h)*k = a*k+h*k := by ring
        _ ≤ (h+r*v)+h*k := Nat.add_le_add_right (hdist ▸ hright) _
        _ = r*v + h*(k+1) := by ring
        _ ≤ r*v + h*v := Nat.add_le_add_left (Nat.mul_le_mul_left _ hkv) _
        _ = (r+h)*v := by ring
        _ ≤ K*k*h*v := Nat.mul_le_mul_right _ hrec
        _ = K*v*h*k := by ring

end

/-- The radical is multiplicative on coprime positive inputs. -/
private lemma support_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    (∏ p ∈ (a*b).primeFactors, p) =
      (∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p := by
  rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]

/-- Remove exactly the primes of valuation one. -/
private lemma peel (n : ℕ) (hn : 0 < n) :
    ∃ a u : ℕ, 0 < a ∧ 0 < u ∧ a.Powerful ∧ n = a*u ∧
      (∏ p ∈ n.primeFactors, p) = u * ∏ p ∈ a.primeFactors, p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Powerful
    · exact ⟨n,1,hn,one_pos,hp,by simp,by simp⟩
    unfold Nat.Powerful Nat.Full at hp
    push Not at hp
    obtain ⟨p,hp,hsq⟩ := hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    let z := n/p
    have hmul : p*z=n := Nat.mul_div_cancel' hd
    have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hco : p.Coprime z := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact hsq (hmul ▸ (by rw [pow_two]; exact Nat.mul_dvd_mul_left _ h : p^2 ∣ p*z))
    obtain ⟨a,u,ha,hu,hpow,he,hs⟩ := ih z (Nat.div_lt_self hn hp.one_lt) hz
    refine ⟨a,p*u,ha,Nat.mul_pos hp.pos hu,hpow,?_,?_⟩
    · calc
        n = p*z := hmul.symm
        _ = a*(p*u) := by rw [he]; ring
    · rw [← hmul, support_mul hp.pos hz hco, hp.primeFactors, Finset.prod_singleton, hs,
        mul_assoc]

private lemma support_pos (n : ℕ) : 0 < ∏ p ∈ n.primeFactors, p :=
  Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h

private lemma euclid_le (a b i : ℕ) (ha : 0 < a) :
    let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
    t.1 ≤ a ∧ t.2 ≤ a := by
  intro t
  unfold t
  induction i with
  | zero => exact ⟨le_rfl,(Nat.mod_lt _ ha).le⟩
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨ih.2,(Nat.mod_le _ _).trans ih.1⟩


private lemma quotient_control (h₁ : H1) (h₂ : H2) (e : ℕ) (he : 0 < e) :
    ∃ C : ℕ, ∀ a b : ℕ, 0 < a → a ≤ b → a.Powerful → b.Powerful → a.Coprime b →
      ∃ K : ℕ, 4 ≤ K ∧
        (∀ i < a, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
          t.1 / t.2 + 3 ≤ K) ∧
        K^e ≤ C*(a*b)*(∏ p ∈ (a*b).primeFactors, p)^e := by
  obtain ⟨B,hB⟩ := (((h₁ e he).union (h₂ e he)).image Prod.fst).bddAbove
  refine ⟨(B+5)^e,?_⟩
  intro a b ha hab hpa hpb hc
  have hb : 0 < b := ha.trans_le hab
  let R := ∏ p ∈ (a*b).primeFactors, p
  have hr : 0 < R := support_pos _
  let stage := fun i : ℕ => (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
  let Q := fun i : ℕ => (stage i).1 / (stage i).2
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range a) Q
    ⟨0, Finset.mem_range.mpr ha⟩
  let q := Q j
  have hja := Finset.mem_range.mp hj
  refine ⟨q+4,by omega,?_,?_⟩
  · intro i hi
    change Q i + 3 ≤ q + 4
    have hi' : Q i ≤ q := hmax i (Finset.mem_range.mpr hi)
    omega
  have hqa : q ≤ a := (Nat.div_le_self _ _).trans (euclid_le a b j ha).1
  change (q+4)^e ≤ (B+5)^e * (a*b) * R^e
  rw [mul_assoc]
  by_cases hsmall : q ≤ B+1
  · exact (Nat.pow_le_pow_left (show q+4 ≤ B+5 by omega) e).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have ha' : 1 < a := by omega
  have hab' : a < b := by
    refine lt_of_le_of_ne hab ?_
    intro heq
    rw [← heq,Nat.Coprime,Nat.gcd_self] at hc
    omega
  have hpow : q^e ≤ a*b*R^e := by
    by_contra! hex
    have hit : a ≤ B := by
      apply hB
      refine ⟨(a,b),?_,rfl⟩
      have hpos : 0 < (stage j).2 := by
        by_contra! hbad
        have heq : q = 0 := by simp [q,Q,show (stage j).2 = 0 by omega]
        omega
      rcases (show 1 ≤ (stage j).2 from hpos).eq_or_lt with h | h
      · left
        refine ⟨ha',hab',hpa,hpb,hc,j,hja,h.symm,?_⟩
        change a*b*R^e < (stage j).1^e
        simpa [q,Q,← h] using hex
      · right
        exact ⟨ha',hab',hpa,hpb,hc,j,hja,h,hex⟩
    omega
  calc
    (q+4)^e ≤ ((B+5)*q)^e := Nat.pow_le_pow_left
      (by nlinarith [Nat.zero_le (B*q)]) e
    _ = (B+5)^e*q^e := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

private lemma use_power {n K C R P a b e : ℕ} (hn : 0 < n)
    (hab : a*b ≤ n^2) (hmain : n ≤ K*P)
    (hk : K^(2*(e+1)) ≤ C*(a*b)*R^(2*(e+1))) :
    n^e ≤ C*(P*R)^(e+1) := by
  have h :
      (n^e)^2 * n^2 ≤ C*((P*R)^(e+1))^2 * n^2 := by
    calc
      (n^e)^2 * n^2 = n^(2*(e+1)) := by rw [← pow_mul,← pow_add]; ring_nf
      _ ≤ (K*P)^(2*(e+1)) := Nat.pow_le_pow_left hmain _
      _ = K^(2*(e+1))*P^(2*(e+1)) := mul_pow _ _ _
      _ ≤ C*(a*b)*R^(2*(e+1))*P^(2*(e+1)) := Nat.mul_le_mul_right _ hk
      _ ≤ C*n^2*R^(2*(e+1))*P^(2*(e+1)) := by gcongr
      _ = C*((P*R)^(e+1))^2 * n^2 := by
        rw [← pow_mul, mul_comm 2 (e+1),mul_pow P R]
        ring
  have hx := Nat.le_of_mul_le_mul_right h (by positivity : 0 < n^2)
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (Nat.zero_le _)
  rw [mul_pow C]
  exact hx.trans (Nat.mul_le_mul_right _ (by nlinarith : C ≤ C^2))

private lemma ordered_pair (e C a b u v K : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hne : a*u ≠ b*v) (hK : 4 ≤ K)
    (hq : ∀ i < a, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
      t.1 / t.2 + 3 ≤ K)
    (hk : K^(2*(e+1)) ≤ C*(a*b)*(∏ p ∈ (a*b).primeFactors, p)^(2*(e+1))) :
    (max (a*u) (b*v))^e ≤ C*(Nat.dist (a*u) (b*v)*
      (u*v*(∏ p ∈ (a*b).primeFactors, p)))^(e+1) := by
  let h := Nat.dist (a*u) (b*v)
  have hh : 0 < h := Nat.dist_pos_of_ne hne
  have hd := approximation K hK a b ha hq u v hv h hh (Nat.dist_comm _ _)
  have hap : a ≤ max (a*u) (b*v) :=
    (Nat.le_mul_of_pos_right _ hu).trans (le_max_left _ _)
  have hbp : b ≤ max (a*u) (b*v) :=
    (Nat.le_mul_of_pos_right _ hv).trans (le_max_right _ _)
  rw [← mul_assoc h (u*v)]
  apply use_power (ha.trans_le hap) (by rw [pow_two]; exact Nat.mul_le_mul hap hbp) _ hk
  calc
    max (a*u) (b*v) ≤ a*u+h := max_le (Nat.le_add_right _ _) (Nat.dist_tri_right _ _)
    _ ≤ a*u+h*u := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
    _ = (a+h)*u := by ring
    _ ≤ K*v*h*u := Nat.mul_le_mul_right _ hd
    _ = K*(h*(u*v)) := by ring

private lemma primitive (h₁ : H1) (h₂ : H2) (e : ℕ) :
    ∃ C : ℕ, ∀ x y : ℕ, 0 < x → x < y → x.Coprime y →
      y^e ≤ C*((y-x)*(∏ p ∈ (x*y).primeFactors, p))^(e+1) := by
  obtain ⟨C,hC⟩ := quotient_control h₁ h₂ (2*(e+1)) (by omega)
  refine ⟨C,?_⟩
  intro x y hx hxy hc
  have hy := hx.trans hxy
  obtain ⟨a,u,ha,hu,hpa,he,hr⟩ := peel x hx
  obtain ⟨b,v,hb,hv,hpb,hf,hs⟩ := peel y hy
  have hco := (hc.of_dvd_left (show a ∣ x from ⟨u,he⟩)).of_dvd_right (show b ∣ y from ⟨v,hf⟩)
  have hrad : (∏ p ∈ (x*y).primeFactors, p) =
      u*v*(∏ p ∈ (a*b).primeFactors, p) := by
    rw [support_mul hx hy hc,hr,hs,support_mul ha hb hco]
    ring
  have hne : a*u ≠ b*v := by rw [← he,← hf]; exact hxy.ne
  rw [hrad, ← Nat.dist_eq_sub_of_le hxy.le]
  conv_lhs => rw [← max_eq_right hxy.le]
  rw [he,hf]
  rcases le_total a b with hab | hab
  · obtain ⟨K,hK,hq,hk⟩ := hC a b ha hab hpa hpb hco
    exact ordered_pair e C a b u v K ha hb hu hv hne hK hq hk
  · obtain ⟨K,hK,hq,hk⟩ := hC b a hb hab hpb hpa hco.symm
    rw [max_comm, Nat.dist_comm,mul_comm u v,mul_comm a b]
    exact ordered_pair e C b a v u K hb ha hv hu hne.symm hK hq hk

/-- The two columns of the continuant matrix at a positive remainder.
We use unsigned entries and the absolute value of the determinant. -/
private lemma columns (a b i : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
    0 < t.1 → 0 < t.2 → t.2 < t.1 ∧ ∃ u v c d : ℕ, 0 < u ∧ 0 < v ∧
      a=v*t.1+d*t.2 ∧ b=u*t.1+c*t.2 ∧ Nat.dist (c*v) (d*u) = 1 := by
  induction i with
  | zero =>
    intro t _ _
    refine ⟨Nat.mod_lt _ ha,b/a,1,1,0,Nat.div_pos hab ha,one_pos,?_,?_,?_⟩
    · simp [t]
    · simp only [t, Function.iterate_zero_apply, one_mul]
      rw [mul_comm,Nat.div_add_mod]
    · simp [Nat.dist]
  | succ i ih =>
    let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a,b%a)
    rw [Function.iterate_succ_apply']
    change 0 < t.2 → 0 < t.1 % t.2 → _
    intro hy hr
    have hx := hr.trans_le (Nat.mod_le _ _)
    obtain ⟨hxy,u,v,c,d,hu,hv,h₁,h₂,hdet⟩ := ih hx hy
    let k := t.1 / t.2
    have hk : 0 < k := Nat.div_pos hxy.le hy
    have he : k*t.2+t.1%t.2=t.1 := by rw [mul_comm]; exact Nat.div_add_mod _ _
    refine ⟨Nat.mod_lt _ hy,u*k+c,v*k+d,u,v,by positivity,by positivity,?_,?_,?_⟩
    · calc
        a = v*(k*t.2+t.1%t.2)+d*t.2 := by rw [he]; exact h₁
        _ = (v*k+d)*t.2+v*(t.1%t.2) := by ring
    · calc
        b = u*(k*t.2+t.1%t.2)+c*t.2 := by rw [he]; exact h₂
        _ = (u*k+c)*t.2+u*(t.1%t.2) := by ring
    · rw [show u*(v*k+d) = u*v*k+d*u by ring,
          show v*(u*k+c) = u*v*k+c*v by ring,
          Nat.dist_add_add_left,Nat.dist_comm,hdet]

/-- Reconstruct a pair from a nonzero Euclidean quotient. Its distance is
the current remainder and its height is at most the product of the cores. -/
private lemma reconstruct (a b i : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
    0 < t.1 / t.2 →
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ b ∧ v ≤ a ∧
      Nat.dist (a*u) (b*v) = t.2 ∧ 0 < t.2 ∧
      (t.1/t.2)*(t.2*(u*v)) ≤ max (a*u) (b*v) := by
  intro t hp
  have hx := hp.trans_le (Nat.div_le_self _ _)
  have hy : 0 < t.2 := by
    by_contra! hz
    simp [show t.2 = 0 by omega] at hp
  obtain ⟨_,u,v,c,d,hu,hv,h₁,h₂,hdet⟩ := columns a b i ha hab hx hy
  have hvx : v*t.1 ≤ a := h₁ ▸ Nat.le_add_right _ _
  have hux : u*t.1 ≤ b := h₂ ▸ Nat.le_add_right _ _
  have hub := (Nat.le_mul_of_pos_right _ hx).trans hux
  have hva := (Nat.le_mul_of_pos_right _ hx).trans hvx
  refine ⟨u,v,hu,hv,hub,hva,?_,hy,?_⟩
  · have hleft : a*u = u*v*t.1+d*u*t.2 := by
      calc
        a*u = (v*t.1+d*t.2)*u := congrArg (· * u) h₁
        _ = _ := by ring
    have hright : b*v = u*v*t.1+c*v*t.2 := by
      calc
        b*v = (u*t.1+c*t.2)*v := congrArg (· * v) h₂
        _ = _ := by ring
    rw [hleft,hright,Nat.dist_add_add_left,Nat.dist_mul_right,Nat.dist_comm,hdet,one_mul]
  · calc
      _ = (t.1/t.2*t.2)*(u*v) := by ring
      _ ≤ t.1*(u*v) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = v*t.1*u := by ring
      _ ≤ a*u := Nat.mul_le_mul_right _ hvx
      _ ≤ _ := le_max_left _ _

/-- Multiplying both numbers by the support bound enforces the square
divisibility condition. Its cost after cancellation is just one factor S. -/
private lemma scaled (k A : ℕ)
    (bound : ∀ m n R : ℕ, 0 < m → m < n → R^2 ∣ m*n →
      (∀ p : ℕ, p.Prime → p ∣ m*n → p ∣ R) → n^k ≤ A*((n-m)*R)^(k+1))
    (x y S : ℕ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (hs : 0 < S)
    (hc : ∀ p : ℕ, p.Prime → p ∣ x*y → p ∣ S) :
    (max x y)^k ≤ A*S*(Nat.dist x y*S)^(k+1) := by
  let m := min x y
  let n := max x y
  have hmn : m < n := by unfold m n; omega
  have hm : 0 < m := lt_min hx hy
  have he : (S*m)*(S*n)=S^2*(x*y) := by
    have h : m*n=x*y := by
      unfold m n
      rcases le_total x y with h | h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,mul_comm]
    rw [← h]; ring
  have hh : Nat.dist x y = n-m := Nat.dist_eq_max_sub_min
  have hb := bound (S*m) (S*n) S (Nat.mul_pos hs hm)
    (Nat.mul_lt_mul_of_pos_left hmn hs) ⟨x*y,he⟩ (by
      intro p hp hd
      rw [he] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact hp.dvd_of_dvd_pow h
      · exact hc p hp h)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hs k)
  change S^k*n^k ≤ _
  rw [← mul_pow,hh]
  refine hb.trans_eq ?_
  rw [← Nat.mul_sub_left_distrib,mul_assoc S,mul_pow S,pow_succ S k]
  ring

private lemma convert_bound (e A M q z R U : ℕ)
    (hz : 0 < z) (ha : A ≤ M) (hu : U ≤ M^2) (hr : z*R ≤ M^2)
    (hb : (q*z)^(5*e) ≤ A*U*(z*R)^(5*e+1)) :
    q^e ≤ M * R^e := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hz (5*e))
  calc
    (q^e)^5 * z^(5*e) = (q*z)^(5*e) := by rw [mul_pow,← pow_mul,mul_comm e 5]
    _ ≤ A*U*(z*R)^(5*e+1) := hb
    _ = A*U*(z*R)*R^(5*e)*z^(5*e) := by rw [pow_succ,mul_pow]; ring
    _ ≤ M*M^2*M^2*R^(5*e)*z^(5*e) := by gcongr
    _ = (M*R^e)^5*z^(5*e) := by rw [mul_pow M,← pow_mul,mul_comm e 5]; ring


private lemma bound_all (h : OMA.R_Erdos364_erdos_364_variants_strong_R2.H1)
    (e : ℕ) (he : 0 < e) :
    ∃ A : ℕ, ∀ a b : ℕ, 0 < a → a ≤ b → A ≤ a*b → ∀ i : ℕ,
      let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a, b % a)
      (t.1/t.2)^e ≤ a*b*(∏ p ∈ (a*b).primeFactors, p)^e := by
  obtain ⟨A,hA⟩ := h (5*e) (by omega)
  refine ⟨A,?_⟩
  intro a b ha hab hlarge i t
  by_cases hq : 0 < t.1/t.2
  swap
  · rw [Nat.eq_zero_of_not_pos hq,zero_pow he.ne']
    exact Nat.zero_le _
  have hb := ha.trans_le hab
  obtain ⟨u,v,hu,hv,hub,hva,hgap,hpos,hqle⟩ := reconstruct a b i ha hab hq
  let R := ∏ p ∈ (a*b).primeFactors, p
  let S := u*v*R
  have hr : 0 < R := support_pos _
  have hs : 0 < S := by unfold S; positivity
  have hne : a*u ≠ b*v := by
    intro heq
    have hzero := Nat.dist_eq_zero heq
    exact hpos.ne' (hgap.symm.trans hzero)
  have hsup (p : ℕ) (hp : p.Prime) (hd : p ∣ (a*u)*(b*v)) : p ∣ S := by
    rw [show (a*u)*(b*v)=u*v*(a*b) by ring] at hd
    rcases hp.dvd_mul.mp hd with hu | hr
    · exact hu.mul_right _
    · have hmem := hp.mem_primeFactors hr (Nat.mul_pos ha hb).ne'
      exact (Finset.dvd_prod_of_mem (fun j : ℕ => j) hmem).mul_left _
  have hsc := scaled (5*e) A hA (a*u) (b*v) S (Nat.mul_pos ha hu) (Nat.mul_pos hb hv)
    hne hs hsup
  rw [hgap, show t.2*S = t.2*(u*v)*R by unfold S; ring] at hsc
  have hrl : R ≤ a*b := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have huv : u*v ≤ a*b := (Nat.mul_le_mul hub hva).trans_eq (mul_comm _ _)
  have hz : t.2*(u*v) ≤ a*b := by
    calc
      _ ≤ t.1/t.2*(t.2*(u*v)) := Nat.le_mul_of_pos_left _ hq
      _ ≤ max (a*u) (b*v) := hqle
      _ ≤ a*b := max_le (Nat.mul_le_mul_left _ hub)
        ((Nat.mul_le_mul_left _ hva).trans_eq (mul_comm _ _))
  exact convert_bound e A (a*b) (t.1/t.2) (t.2*(u*v)) R S
    (Nat.mul_pos hpos (Nat.mul_pos hu hv)) hlarge
    (by rw [pow_two]; exact Nat.mul_le_mul huv hrl)
    (by rw [pow_two]; exact Nat.mul_le_mul hz hrl) ((Nat.pow_le_pow_left hqle _).trans hsc)

/-- The two finiteness hypotheses are necessary as well. This direction
even bounds the partial quotients when the inputs are not powerful. -/
theorem necessary (h : OMA.R_Erdos364_erdos_364_variants_strong_R2.H1) : H1 ∧ H2 := by
  have hf (e : ℕ) (he : 0 < e) :
      {p : ℕ × ℕ | let a := p.1; let b := p.2
        1 < a ∧ a < b ∧ ∃ i : ℕ, let t := (fun z : ℕ × ℕ => (z.2, z.1 % z.2))^[i] (a,b%a)
          a*b*(∏ q ∈ (a*b).primeFactors, q)^e < (t.1/t.2)^e}.Finite := by
    obtain ⟨A,hA⟩ := bound_all h e he
    apply (Set.finite_Iic (A,A)).subset
    rintro ⟨a,b⟩ ⟨ha,hab,i,hi⟩
    change 1 < a at ha
    change a < b at hab
    have hlt : a*b < A := by
      by_contra! hle
      exact hi.not_ge (hA a b (by omega) hab.le hle i)
    have hm : b ≤ a*b := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨show a ≤ A by omega,show b ≤ A by omega⟩
  constructor
  · intro e he
    apply (hf e he).subset
    rintro p ⟨ha,hb,_,_,_,i,_,ht,hi⟩
    refine ⟨ha,hb,i,?_⟩
    dsimp only at ht hi ⊢
    rw [ht,Nat.div_one]
    exact hi
  · intro e he
    apply (hf e he).subset
    rintro p ⟨ha,hb,_,_,_,i,_,_,hi⟩
    exact ⟨ha,hb,i,hi⟩


theorem main : H1 → H2 → OMA.R_Erdos364_erdos_364_variants_strong_R2.H1 := by
  intro h₁ h₂ e _
  obtain ⟨C,hC⟩ := primitive h₁ h₂ e
  refine ⟨C,?_⟩
  intro m n R hm hmn hsq hr
  have hn := hm.trans hmn
  have hR : R ≠ 0 := by
    intro hzero
    rw [hzero,zero_pow (by decide : 2 ≠ 0),zero_dvd_iff] at hsq
    exact (Nat.mul_pos hm hn).ne' hsq
  let g := m.gcd n
  let x := m/g
  let y := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hx : g*x=m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hy : g*y=n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hxp : 0 < x := Nat.div_pos (Nat.gcd_le_left n hm) hg
  have hxy : x < y := lt_of_mul_lt_mul_left (by rw [hx,hy]; exact hmn : g*x < g*y) (Nat.zero_le _)
  have hd : x*y ∣ m*n :=
    Nat.mul_dvd_mul (dvd_of_mul_left_dvd (show g*x ∣ m by rw [hx]))
      (dvd_of_mul_left_dvd (show g*y ∣ n by rw [hy]))
  have hle : (∏ p ∈ (x*y).primeFactors, p) ≤ R := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hR)
    apply (Nat.prod_primeFactors_dvd_iff hR).mpr
    intro p hp
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact hp.mem_primeFactors (hr p hp (hpd.trans hd)) hR
  have hp := hC x y hxp hxy (Nat.coprime_div_gcd_div_gcd hg)
  calc
    n^e = g^e*y^e := by rw [← hy,mul_pow]
    _ ≤ g^e*(C*((y-x)*(∏ p ∈ (x*y).primeFactors, p))^(e+1)) := Nat.mul_le_mul_left _ hp
    _ ≤ g^(e+1)*(C*((y-x)*R)^(e+1)) := by gcongr; omega
    _ = C*((n-m)*R)^(e+1) := by
      rw [← hx,← hy,← Nat.mul_sub_left_distrib,mul_assoc g,mul_pow g]; ring

end OMA.R_Erdos364_erdos_364_variants_strong_R2_H1_R1
