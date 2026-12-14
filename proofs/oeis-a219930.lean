import OMAStatements.S_oeis_a219930
-- Credit: @NOELOO6 with Codex.

/-!
Every positive integer divides arbitrarily large first-attainment totient
records. Thanks to mradon1337 for the statement. Prior work includes
anywheredoor's strict primorial records and analysis of ties (desk notes
843646, 843659, 843660) and jh005479-sudo's squarefree result (795585).
The proof below is independent Lean code.

Choose close primes q and q+G. Scale the primorial up to q by the largest
multiple K of the prescribed divisor with KG ≤ q−2. Substituting q+G
and reducing K by one gives a slightly smaller number with smaller totient.
In the remaining narrow window an equal totient would force a substitution
of large primes whose total displacement differs from an integer by strictly
between zero and one. This rules out ties even at the first endpoint.
-/

open OMA.S_oeis_a219930
namespace TailRecord
private def f (t r : ℚ) := (t-1)/(r-1)
private def w (t r : ℚ) := f t r * (r/t)

private theorem wp {t r : ℚ} (ht : 1 < t) (hr : t < r) :
    0 < w t r ∧ w t r < 1 ∧ (1-w t r)*(t*(r-1)) = r-t := by
  have h : 0 < r-1 := by linarith
  have h' : 0 < t-1 := by linarith
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have hm : (1-w t r)*(t*(r-1)) = r-t := by
    unfold w f
    field_simp
    ring
  refine ⟨by unfold w f; positivity, ?_, hm⟩
  by_contra! hh
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (mul_nonneg ht0.le h.le)
  linarith

private theorem local_bound {q t r : ℚ} (ht : 1 < t) (htq : t ≤ q)
    (hqr : q < r) (hn : (1-w t r)*(2*q) < 1) :
    r < 2*q ∧ r-t ≤ 2*q^2*(1-w t r) := by
  obtain ⟨hw,hw',he⟩ := wp ht (htq.trans_lt hqr)
  have hq : 0 < q := by linarith
  have hr : 0 < r-1 := by linarith
  have ht' : (1-w t r)*t ≤ (1-w t r)*q :=
    mul_le_mul_of_nonneg_left htq (sub_nonneg.mpr hw'.le)
  have h1 : (1-w t r)*t < 1/2 := by linarith
  have h2 := mul_lt_mul_of_pos_right h1 hr
  have h3 : r < 2*q := by linarith
  have h4 : t*(r-1) ≤ 2*q^2 := by
    calc
      _ ≤ q*(2*q) := mul_le_mul htq (by linarith) hr.le hq.le
      _ = _ := by ring
  refine ⟨h3, ?_⟩
  have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hw'.le)
  linarith

private abbrev Pairs := List (ℕ × ℕ)
private def fits (q d : ℚ) (l : Pairs) : Prop :=
  ∀ p ∈ l, 1 < (p.1 : ℚ) ∧ (p.1 : ℚ) ≤ q ∧ q+1 ≤ (p.2 : ℚ) ∧ d < (p.2 : ℚ)-1

private def W : Pairs → ℚ
  | [] => 1
  | p::l => w p.1 p.2 * W l
private def F : Pairs → ℚ
  | [] => 1
  | p::l => f p.1 p.2 * F l
private def gap : Pairs → ℕ
  | [] => 0
  | p::l => p.2 - p.1 + gap l

private theorem gap_cons (p : ℕ × ℕ) (l : Pairs) (h : (p.1:ℚ) ≤ p.2) :
    (gap (p::l) : ℚ) = p.2 - (p.1:ℚ) + gap l := by
  rw [gap, Nat.cast_add, Nat.cast_sub (Nat.cast_le.mp h)]

private theorem bounds {q d : ℚ} (l : Pairs) (h : fits q d l) :
    0 < W l ∧ W l ≤ 1 ∧ 0 < F l ∧ F l ≤ 1 := by
  induction l with
  | nil => simp [W,F]
  | cons p l ih =>
    obtain ⟨a,b,c,_⟩ := h p (by simp)
    obtain ⟨u,v,g,j⟩ := ih (fun a m => h a (List.mem_cons_of_mem p m))
    obtain ⟨e,i,_⟩ := wp a (show (p.1:ℚ) < p.2 by linarith)
    have fp : 0 < f p.1 p.2 := div_pos (by linarith) (by linarith)
    have fl : f p.1 p.2 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact ⟨mul_pos e u, mul_le_one₀ i.le u.le v, mul_pos fp g, mul_le_one₀ fl g.le j⟩

private theorem diameter {q d : ℚ} (l : Pairs) (h : fits q d l)
    (hn : (1-W l)*(2*q) < 1) :
    gap l * W l ≤ 2*q^2*(1-W l) := by
  induction l with
  | nil => simp [gap,W]
  | cons p l ih =>
    obtain ⟨a,b,c,_⟩ := h p (by simp)
    have ht : fits q d l := fun a m => h a (List.mem_cons_of_mem p m)
    obtain ⟨u,v,_,_⟩ := bounds l ht
    obtain ⟨e,i,_⟩ := wp a (show (p.1:ℚ) < p.2 by linarith)
    have w1 : W (p::l) ≤ W l := mul_le_of_le_one_left u.le i.le
    have w2 : W (p::l) ≤ w p.1 p.2 := mul_le_of_le_one_right e.le v
    have hs (z : ℚ) (hz : W (p::l) ≤ z) : (1-z)*(2*q) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hn
    have h1 := (local_bound a b (show q < (p.2:ℚ) by linarith) (hs _ w2)).2
    have h2 := ih ht (hs _ w1)
    rw [gap_cons p l (by linarith), W]
    have h3 := mul_le_mul_of_nonneg_left h2 e.le
    have h4 := mul_le_mul_of_nonneg_left (bounds _ h).2.1
      (show 0 ≤ (p.2:ℚ)-p.1 by linarith)
    rw [W] at h4
    linarith only [h1,h3,h4]

private theorem deviation {q d L z : ℚ} (l : Pairs) (h : fits q d l)
    (hd : q-z ≤ d) (hz : 0 ≤ z) (hl : (gap l : ℚ) ≤ L) (hq : z+2*L < q) :
    q*(1-F l) ≤ gap l ∧
    (q-z-2*L) * gap l ≤ q*d*(1-F l) ∧
    d*(1-F l) ≤ gap l ∧ (l ≠ [] → d*(1-F l) < gap l) := by
  induction l with
  | nil => simp [F,gap]
  | cons p l ih =>
    obtain ⟨a,b,c,e⟩ := h p (by simp)
    have ht : fits q d l := fun a m => h a (List.mem_cons_of_mem p m)
    obtain ⟨_,_,u,v⟩ := bounds l ht
    have hg := gap_cons p l (show (p.1:ℚ) ≤ p.2 by linarith)
    have gl : 0 ≤ (gap l:ℚ) := Nat.cast_nonneg _
    have hL : 0 ≤ L := by linarith
    have h1 : 0 < (p.2:ℚ)-1 := by linarith
    have h2 : 0 < 1 - f p.1 p.2 := sub_pos.mpr ((div_lt_one h1).mpr (by linarith))
    have he : (1-f p.1 p.2)*((p.2:ℚ)-1) = (p.2:ℚ)-p.1 := by
      unfold f
      field_simp
      ring
    obtain ⟨i,j,k,_⟩ := ih ht (by linarith)
    have hx : q*F l ≤ (p.2:ℚ)-1 := by
      have := mul_le_of_le_one_right (show 0 ≤ q by linarith) v
      linarith
    have hy : d*F l < (p.2:ℚ)-1 := by
      have := mul_le_of_le_one_right (show 0 ≤ d by linarith) v
      linarith
    have hh : (q-z-2*L)*((p.2:ℚ)-1) ≤ q*d*F l := by
      calc
        _ ≤ (q-z-2*L)*(q+L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ (q-z)*(q-L) := by nlinarith only [mul_nonneg hL hz, sq_nonneg L]
        _ ≤ d*(q*F l) := mul_le_mul hd (by linarith) (by linarith) (by linarith)
        _ = _ := by ring
    have ha := mul_le_mul_of_nonneg_left hx h2.le
    have hb := mul_lt_mul_of_pos_left hy h2
    have hc := mul_le_mul_of_nonneg_left hh h2.le
    have hh' := congrArg (fun v => (q-z-2*L)*v) he
    rw [hg,F]
    have hstrict : d*(1-f p.1 p.2*F l) < (p.2:ℚ)-p.1+gap l := by
      linarith only [hb,k,he]
    refine ⟨by linarith only [ha,i,he], by linarith only [hc,hh',j],
      hstrict.le,fun _ => hstrict⟩

/-- Equal totients force integral scaled ratios. A nonempty substitution
would put one of those integers strictly between consecutive integers. -/
private theorem rigid {q z L K : ℚ} {d j : ℕ} (l : Pairs)
    (h : fits q d l) (hd : q-z ≤ d) (hk : 2*z < K)
    (hz : 1 ≤ z) (hzL : z ≤ L) (hbig : 3*L^2 < q) (hsize : 4*q*z ≤ L*K)
    (hnear : q*K*(1-W l) < z) (he : (d:ℚ)*F l = j) : l = [] := by
  by_contra hn
  have hL : 1 ≤ L := hz.trans hzL
  have hq : z+2*L < q := by nlinarith only [hL, hzL, hbig]
  have q1 : 1 ≤ q := by linarith
  have k0 : 0 < K := by linarith
  have hn' : (1-W l)*(2*q) < 1 := by
    apply lt_of_mul_lt_mul_right _ k0.le
    linarith only [hnear,hk]
  have wh : 1/2 ≤ W l := by
    have := mul_le_mul_of_nonneg_left q1 (sub_nonneg.mpr (bounds l h).2.1)
    linarith
  have hgap : (gap l:ℚ) ≤ L := by
    have hm := mul_le_mul_of_nonneg_right (diameter l h hn') k0.le
    have ha := mul_le_mul_of_nonneg_right wh (show 0 ≤ (gap l:ℚ)*K by positivity)
    have hb := mul_le_mul_of_nonneg_left hnear.le (show 0 ≤ q by linarith)
    apply le_of_mul_le_mul_right _ k0
    linarith only [hm,ha,hb,hsize]
  obtain ⟨_,ha,_,hb⟩ := deviation l h hd (by linarith) hgap hq
  have hdj : d < gap l + j := by
    have h' : (d:ℚ) < (gap l:ℚ)+j := by linarith only [hb hn,he]
    exact_mod_cast h'
  have hu : (d:ℚ)+1 ≤ (gap l:ℚ)+j := by
    exact_mod_cast (show d+1 ≤ gap l+j by omega)
  have hl := mul_le_mul (show z+2*L ≤ 3*L by linarith) hgap
    (Nat.cast_nonneg (α := ℚ) _) (show 0 ≤ 3*L by linarith)
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ q by linarith)
  have hw := congrArg (q*·) he
  linarith only [ha,hl,hbig,hv,hw]

open Finset
private def rate (t : ℕ) : ℚ := ((t : ℚ)-1)/t
private def ep (S : Finset ℕ) : ℚ := ∏ t ∈ S, ((t : ℚ)-1)
private def den (S : Finset ℕ) : ℚ := ∏ t ∈ S, rate t
private theorem rp {t : ℕ} (h : 1 < t) : 0 < rate t ∧ rate t ≤ 1 := by
  have ht : 1 < (t:ℚ) := by exact_mod_cast h
  exact ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
private theorem eps {S : Finset ℕ} (h : ∀ t ∈ S, 1 < t) : 1 ≤ ep S := by
  apply Finset.one_le_prod
  intro t ht
  have : (2:ℚ) ≤ t := by exact_mod_cast (show 2 ≤ t from h t ht)
  linarith
private theorem dens {S : Finset ℕ} (h : ∀ t ∈ S, 1 < t) : 0 < den S :=
  prod_pos fun t ht => (rp (h t ht)).1
private theorem deins {t : ℕ} {S : Finset ℕ} (ht : t ∉ S) :
    den (insert t S) = rate t * den S := prod_insert ht
private theorem epins {t : ℕ} {S : Finset ℕ} (ht : t ∉ S) :
    ep (insert t S) = ((t:ℚ)-1) * ep S := prod_insert ht
private theorem deanti {S T : Finset ℕ} (ht : T ⊆ S) (h : ∀ t ∈ S, 1 < t) :
    den S ≤ den T := by
  unfold den
  rw [← Finset.prod_sdiff ht]
  apply mul_le_of_le_one_left (prod_nonneg fun t he => (rp (h t (ht he))).1.le)
  exact prod_le_one (fun t he => (rp (h t (mem_sdiff.mp he).1)).1.le)
    (fun t he => (rp (h t (mem_sdiff.mp he).1)).2)

private def comp (q d : ℚ) (S T : Finset ℕ) : Prop :=
  q * ep S ≤ ep T ∨ q * den S ≤ (q-1)*den T ∨
    ∃ l, fits q d l ∧ ep S = F l * ep T ∧ den S = W l * den T ∧ (l=[] → S=T)

private theorem pushPair {q d : ℚ} {S T : Finset ℕ} {t r : ℕ}
    (hn : t ∉ S) (hm : r ∉ T) (hT : ∀ p ∈ T, 1 < p)
    (a : 1 < t) (b : (t:ℚ) ≤ q)
    (hr : t=r ∨ q+1 ≤ (r:ℚ) ∧ d < (r:ℚ)-1)
    (ih : comp q d S T) : comp q d (insert t S) (insert r T) := by
  have a' : 1 < (t:ℚ) := by exact_mod_cast a
  have htr : (t:ℚ) ≤ r := by rcases hr with h|h <;> [simp [h]; linarith [h.1]]
  have rt : rate t ≤ rate r := by
    apply (div_le_div_iff₀ (show 0 < (t:ℚ) by linarith) (show 0 < (r:ℚ) by linarith)).mpr
    linarith
  unfold comp
  rw [epins hn, epins hm, deins hn, deins hm]
  rcases ih with ih|ih|⟨l,hf,he,hw,hz⟩
  · left
    have i := mul_le_mul_of_nonneg_left ih (show 0 ≤ (t:ℚ)-1 by linarith)
    have j := mul_le_mul_of_nonneg_right htr (show 0 ≤ ep T by linarith [eps hT])
    linarith only [i,j]
  · right; left
    have i := mul_le_mul_of_nonneg_left ih (rp a).1.le
    have j := mul_le_mul_of_nonneg_right rt
      (mul_nonneg (show 0 ≤ q-1 by linarith) (dens hT).le)
    linarith only [i,j]
  · right; right
    rcases hr with rfl|⟨hr,hd⟩
    · exact ⟨l,hf,by rw [he]; ring,by rw [hw]; ring,fun h => by rw [hz h]⟩
    refine ⟨(t,r)::l,?_,?_,?_,by simp⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨a',b,hr,hd⟩
      · exact hf p hp
    · have h : (r:ℚ)-1 ≠ 0 := by linarith
      rw [he,F]
      simp only [f]
      field_simp
    · have h : (r:ℚ)-1 ≠ 0 := by linarith
      have h1 : (r:ℚ) ≠ 0 := by linarith
      have h2 : (t:ℚ) ≠ 0 := by linarith
      rw [hw,W]
      simp only [w,f,rate]
      field_simp

private theorem compare {q d : ℚ} (S T : Finset ℕ)
    (hs : ∀ p ∈ S, 1 < p ∧ (p:ℚ) ≤ q) (ht : ∀ p ∈ T, 1 < p)
    (ho : ∀ p ∈ T, p ∉ S → q+1 ≤ (p:ℚ) ∧ d < (p:ℚ)-1) : comp q d S T := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    by_cases he : T = ∅
    · subst T
      exact Or.inr (Or.inr ⟨[], by simp [fits], by simp [F], by simp [W],by simp⟩)
    obtain ⟨r,hr⟩ := nonempty_iff_ne_empty.mpr he
    have l := (ho r hr (by simp)).1
    have h1 := eps (S := T.erase r) (fun p h => ht p (mem_of_mem_erase h))
    have h2 : (1:ℚ) < r := by exact_mod_cast ht r hr
    left
    rw [← insert_erase hr, epins (notMem_erase r T)]
    have : ep ∅ = 1 := prod_empty
    rw [this]
    nlinarith only [l,h1,h2]
  | @insert t S hn ih =>
    obtain ⟨ht0,htq⟩ := hs t (mem_insert_self ..)
    have hS : ∀ p ∈ S, 1 < p ∧ (p:ℚ) ≤ q := fun p h => hs p (mem_insert_of_mem h)
    by_cases ha : t ∈ T
    · have hT : ∀ p ∈ T.erase t, 1 < p := fun p h => ht p (mem_of_mem_erase h)
      rw [← insert_erase ha]
      apply pushPair hn (notMem_erase t T) hT ht0 htq (Or.inl rfl)
      apply ih _ hS hT
      intro p hp hps
      exact ho p (mem_of_mem_erase hp) (by simp [(mem_erase.mp hp).1,hps])
    by_cases hb : T ⊆ S
    · have hde := deanti hb fun p h => (hS p h).1
      have ht1 : 1 < (t:ℚ) := by exact_mod_cast ht0
      have hg : q*rate t ≤ q-1 := by
        unfold rate
        rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
        linarith
      right;left
      rw [deins hn,← mul_assoc]
      exact mul_le_mul hg hde (dens fun p h => (hS p h).1).le (by linarith)
    obtain ⟨r,hr,hrs⟩ := not_subset.mp hb
    have hT : ∀ p ∈ T.erase r, 1 < p := fun p h => ht p (mem_of_mem_erase h)
    have hO : ∀ p ∈ T, p ∉ S → q+1 ≤ (p:ℚ) ∧ d < (p:ℚ)-1 := by
      intro p hp hps
      have : p ≠ t := fun e => ha (e ▸ hp)
      exact ho p hp (by simp [this,hps])
    rw [← insert_erase hr]
    exact pushPair hn (notMem_erase r T) hT ht0 htq (Or.inr (hO r hr hrs))
      (ih _ hS hT (fun p h => hO p (mem_of_mem_erase h)))

private theorem exclude {q z L U y : ℚ} {K G J : ℕ} {S T : Finset ℕ}
    (hs : ∀ p ∈ S, 1 < p ∧ (p:ℚ) ≤ q) (ht : ∀ p ∈ T, 1 < p)
    (ho : ∀ p ∈ T, p ∉ S → q+1 ≤ (p:ℚ) ∧ (↑(K*G):ℚ) < (p:ℚ)-1)
    (hk0 : (K:ℚ) < q) (hd : q-z ≤ (↑(K*G):ℚ)) (hk : 2*z < K)
    (hz : 1 ≤ z) (hzL : z ≤ L) (hbig : 3*L^2 < q) (hsize : 4*q*z ≤ L*K)
    (hU : 0 < U) (hJ : 1 ≤ J) (mEq : q*K*U*den S = K*ep S)
    (yEq : y*den T = J*ep T) (hb : (q*K-z)*U < y)
    (hy : y*den T ≤ q*K*U*den S) (hm : q*K*U ≤ y ∨ y*den T = q*K*U*den S) :
    y = q*K*U := by
  have qt : 0 < q := by linarith
  have kt : 0 < (K:ℚ) := by linarith
  have je : (1:ℚ) ≤ J := by exact_mod_cast hJ
  have dt := dens ht
  have e1 := eps (fun p h => (hs p h).1)
  have e2 := eps ht
  have hnear : (q*K-z)*den T < q*K*den S := by
    apply lt_of_mul_lt_mul_right _ hU.le
    have := mul_lt_mul_of_pos_right hb dt
    linarith only [this,hy]
  rcases compare S T hs ht ho with h|h|⟨l,hf,he,hw,_⟩
  · have a := mul_lt_mul_of_pos_right hk0 (show 0 < ep S by linarith)
    have b := mul_le_mul_of_nonneg_right je (show 0 ≤ ep T by linarith)
    linarith only [a,b,h,hy,mEq,yEq]
  · have a := mul_le_mul_of_nonneg_left h kt.le
    have b := mul_lt_mul_of_pos_right (show z < (K:ℚ) by linarith) dt
    linarith only [hnear,a,b]
  have wle := (bounds l hf).2.1
  have hEq : y*den T = q*K*U*den S := by
    rcases hm with hm|hm
    · apply le_antisymm hy
      rw [hw]
      exact mul_le_mul hm (mul_le_of_le_one_left dt.le wle)
        (mul_nonneg (bounds l hf).1.le dt.le) (le_trans (by positivity) hm)
    · exact hm
  have hsmall : q*K*(1-W l) < z := by
    rw [hw] at hnear
    apply lt_of_mul_lt_mul_right _ dt.le
    linarith only [hnear]
  have hdF : (↑(K*G):ℚ)*F l = ↑(J*G) := by
    have a : (K:ℚ)*F l = J := by
      apply mul_right_cancel₀ (show ep T ≠ 0 by linarith)
      rw [he] at mEq
      linarith only [yEq,hEq,mEq]
    rw [Nat.cast_mul,Nat.cast_mul, mul_right_comm, a]
  have nil := rigid l hf hd hk hz hzL hbig hsize hsmall hdF
  rw [hw,nil,W,one_mul] at hEq
  exact mul_right_cancel₀ dt.ne' hEq

private def prodN (S : Finset ℕ) := ∏ p ∈ S, p
private theorem prod_spec (S : Finset ℕ) (h : ∀ p ∈ S, Nat.Prime p) :
    0 < prodN S ∧ (prodN S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [prodN]
  | @insert t S hn ih =>
    obtain ⟨hu,he⟩ := ih fun p hp => h p (mem_insert_of_mem hp)
    have ht := h t (mem_insert_self ..)
    rw [show prodN (insert t S) = t*prodN S from prod_insert hn,
        Nat.primeFactors_mul ht.ne_zero hu.ne',he,ht.primeFactors]
    exact ⟨mul_pos ht.pos hu, singleton_union _ _⟩

private theorem phiDen (y : ℕ) : (y.totient:ℚ) = y*den y.primeFactors := by
  rw [Nat.totient_eq_mul_prod_factors,den]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  unfold rate
  field_simp

private theorem phiEP (y : ℕ) :
    (y.totient:ℚ) = ↑(y / prodN y.primeFactors)*ep y.primeFactors := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.cast_mul,Nat.cast_prod]
  unfold prodN ep
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

private theorem scaled {q r k : ℕ} (hr : Nat.Prime r) (hqr : q ≤ r)
    (hk : 0 < k) (hkq : k < q) :
    let U := prodN q.primesBelow
    let S := insert r q.primesBelow
    let m := r*k*U
    0 < U ∧ m.primeFactors = S ∧ (m.totient:ℚ) = k*ep S := by
  dsimp only
  have hn : r ∉ q.primesBelow := fun h => not_lt_of_ge hqr (Nat.mem_primesBelow.mp h).1
  obtain ⟨hu,he⟩ := prod_spec q.primesBelow (fun p h => (Nat.mem_primesBelow.mp h).2)
  have small : k.primeFactors ⊆ q.primesBelow := fun p h =>
    Nat.mem_primesBelow.mpr ⟨(Nat.le_of_mem_primeFactors h).trans_lt hkq,
      Nat.prime_of_mem_primeFactors h⟩
  have sup : (r*k*prodN q.primesBelow).primeFactors = insert r q.primesBelow := by
    rw [Nat.primeFactors_mul (mul_pos hr.pos hk).ne' hu.ne',he,
        Nat.primeFactors_mul hr.ne_zero hk.ne',hr.primeFactors,union_assoc,
        union_eq_right.mpr small,singleton_union]
  refine ⟨hu,sup,?_⟩
  rw [phiEP,sup,show prodN (insert r q.primesBelow) = r*prodN q.primesBelow from prod_insert hn,
      mul_right_comm r k, Nat.mul_div_cancel_left _ (mul_pos hr.pos hu)]
private theorem record {q K G : ℕ} {z L : ℚ} (hp : Nat.Prime q)
    (hr : Nat.Prime (q+G)) (hdq : K*G < q) (hkq : K < q)
    (he : (q:ℚ) - ((K:ℚ)-1)*G = z) (hk : 2*z < K)
    (hz : 1 < z) (hzL : z ≤ L) (hbig : 3*L^2 < q) (hsize : 4*(q:ℚ)*z ≤ L*K) :
    IsTerm (q*K*prodN q.primesBelow) := by
  let U := prodN q.primesBelow
  let M := q*K*U
  let C := (q+G)*(K-1)*U
  let S := insert q q.primesBelow
  have h2 : 2 < K := by exact_mod_cast (show (2:ℚ) < K by linarith)
  have hsub : (↑(K-1):ℚ) = K-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  obtain ⟨u,mS,mp⟩ := scaled hp le_rfl (by omega) hkq
  change M.primeFactors = S at mS
  change (M.totient:ℚ) = K*ep S at mp
  change 0 < U at u
  have u' : (0:ℚ) < U := by exact_mod_cast u
  have mn : (M:ℚ) = (q:ℚ)*K*U := by simp [M]
  have cn : (C:ℚ) = ((q:ℚ)*K-z)*U := by
    simp only [C,Nat.cast_mul,Nat.cast_add,hsub]
    rw [← he]; ring
  have mc : C < M := by
    apply (Nat.cast_lt (α := ℚ)).mp
    rw [cn,mn]
    exact mul_lt_mul_of_pos_right (by linarith) u'
  have hs : ∀ p ∈ S, 1 < p ∧ (p:ℚ) ≤ q := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hp.one_lt,le_rfl⟩
    obtain ⟨h1,h2⟩ := Nat.mem_primesBelow.mp h
    exact ⟨h2.one_lt,Nat.cast_le.mpr h1.le⟩
  have ltphi : C.totient < M.totient := by
    have e := (scaled (q:=q) (k:=K-1) hr (by omega) (by omega) (by omega)).2.2
    change (C.totient:ℚ) = _ at e
    apply (Nat.cast_lt (α := ℚ)).mp
    have hn (v : ℕ) (hv : q ≤ v) : v ∉ q.primesBelow :=
      fun h => not_lt_of_ge hv (Nat.mem_primesBelow.mp h).1
    have epos := eps (S:=q.primesBelow) fun p h => (Nat.mem_primesBelow.mp h).2.one_lt
    rw [e,mp,show S = insert q q.primesBelow from rfl,
      epins (hn _ (by omega)),epins (hn _ le_rfl),hsub,Nat.cast_add,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith only [he,hz]) (by linarith)
  have key (y : ℕ) (cy : C < y) (lephi : y.totient ≤ M.totient)
      (hor : M ≤ y ∨ y.totient = M.totient) : y=M := by
    let T := y.primeFactors
    let J := y / prodN T
    have ht : ∀ p ∈ T, 1 < p := fun p h => (Nat.prime_of_mem_primeFactors h).one_lt
    have ho : ∀ p ∈ T, p ∉ S → (q:ℚ)+1 ≤ (p:ℚ) ∧ (↑(K*G):ℚ) < (p:ℚ)-1 := by
      intro p h h'
      have pn : p ≠ q := fun e => h' (by simp [S,e])
      have pl : ¬ p < q := fun e => h' (mem_insert_of_mem
        (Nat.mem_primesBelow.mpr ⟨e,Nat.prime_of_mem_primeFactors h⟩))
      have g : (q:ℚ)+1 ≤ p := by exact_mod_cast (show q+1 ≤ p by omega)
      exact ⟨g,lt_of_lt_of_le (Nat.cast_lt.mpr hdq) (by linarith)⟩
    have hj : 1 ≤ J := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd y))
      (prod_spec _ (fun p h => Nat.prime_of_mem_primeFactors h)).1
    have mden : (M.totient:ℚ) = (q:ℚ)*K*U*den S := by rw [phiDen,mS,mn]
    have hd : (q:ℚ)-z ≤ ↑(K*G) := by rw [Nat.cast_mul,← he]; linarith [Nat.cast_nonneg (α:=ℚ) G]
    apply (Nat.cast_inj (R:=ℚ)).mp
    rw [mn]
    apply exclude hs ht ho (Nat.cast_lt.mpr hkq) hd hk hz.le hzL hbig hsize u' hj
      (mden.symm.trans mp) ((phiDen y).symm.trans (phiEP y))
    · rw [← cn]; exact Nat.cast_lt.mpr cy
    · rw [← mden,← phiDen]; exact Nat.cast_le.mpr lephi
    · rcases hor with h|h
      · left; rw [← mn];exact Nat.cast_le.mpr h
      · right;rw [← mden,← phiDen,h]
  change IsTerm M
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro y hy
    by_contra! hh
    have := key y (mc.trans_le hy) hh.le (Or.inl hy)
    subst y
    exact lt_irrefl _ hh
  · intro y hy h hphi
    have cy : C < y := by
      by_contra! hc
      have := h.2 C hc
      omega
    exact hy.ne (key y cy hphi.le (Or.inr hphi))
private theorem many (m : ℕ) (hm : 1000 ≤ m) :
    3*(m^2)^11 < ((m^2)^12).primeCounting := by
  let B := m^2
  let X := B^12
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hB : (B:ℝ) = (m:ℝ)^2 := by simp [B]
  have b : (1:ℝ) < B := by rw [hB]; nlinarith
  have b' : (1:ℝ) ≤ (B:ℝ)^11 := one_le_pow₀ b.le
  have hx : (X:ℝ) = (B:ℝ)^11 * B := by simp [X, pow_succ]
  have x : (1:ℝ) < X := by nlinarith only [hx,b,b']
  have l : Real.log X ≤ 24*(m:ℝ) := by
    rw [show (X:ℝ) = ((m:ℝ)^2)^12 by simp [X,B],Real.log_pow,Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < m by linarith)
    norm_num
    linarith
  have l' : Real.log ((X:ℝ)+1) ≤ 1+24*(m:ℝ) := by
    have a := Real.log_le_log (show (0:ℝ)<X+1 by linarith) (show (X:ℝ)+1 ≤ 2*X by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at a
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have t := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at t
    linarith
  have low := (div_le_iff₀ (Real.log_pos x)).mp (Chebyshev.pi_ge X)
  change 3*B^11 < X.primeCounting
  by_contra! hn
  have hn' : (X.primeCounting:ℝ) ≤ 3*(B:ℝ)^11 := by exact_mod_cast hn
  have upper := mul_le_mul hn' l (Real.log_pos x).le (show 0 ≤ 3*(B:ℝ)^11 by positivity)
  have two := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ X by linarith)
  have extra := mul_le_mul_of_nonneg_right b' (show 0 ≤ 1+24*(m:ℝ) by linarith)
  have key : 1+96*(m:ℝ) < (B:ℝ)/2 := by rw [hB]; nlinarith
  have fin := mul_lt_mul_of_pos_left key (show 0 < (B:ℝ)^11 by linarith)
  linarith only [hx,low,upper,two,l',extra,fin]

private theorem nearby (m : ℕ) (hm : 1000 ≤ m) :
    ∃ q G : ℕ, (m^2)^10 < q ∧ 0 < G ∧ G ≤ m^2 ∧ q.Prime ∧ (q+G).Prime := by
  let B := m^2
  have b : 2 ≤ B := by dsimp [B]; nlinarith
  have bn : 0 < B := by omega
  have h1 : B^10 < B^11 := pow_lt_pow_right₀ (by omega) (by decide)
  have h2 : 1 < B^11 := one_lt_pow₀ (by omega) (by decide)
  let S := (B^12).primesLE
  let g (p : ℕ) := if p ≤ B^10 then p else B^10+1+p/B
  have maps : Set.MapsTo g ↑S ↑(range (3*B^11)) := by
    intro p hp
    have h := (Nat.mem_primesLE.mp hp).1
    have hi : p/B ≤ B^11 := by
      calc
        _ ≤ B^12/B := Nat.div_le_div_right h
        _ = _ := by rw [show B^12=B^11*B by ring,Nat.mul_div_cancel _ bn]
    apply mem_range.mpr
    dsimp [g]
    split <;> omega
  have hh : (range (3*B^11)).card < S.card := by
    rw [card_range,show S.card = (B^12).primeCounting from Nat.primesLE_card_eq_primeCounting _]
    exact many m hm
  obtain ⟨q,hq,r,hr,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh maps
  have solve (q r : ℕ) (hq : q ∈ S) (hr : r ∈ S) (lt : q < r) (eq : g q = g r) :
      ∃ q G : ℕ, B^10 < q ∧ 0 < G ∧ G ≤ B ∧ q.Prime ∧ (q+G).Prime := by
    have h : B^10 < q := by
      by_contra! bad
      dsimp [g] at eq
      rw [if_pos bad] at eq
      have : 0 ≤ r / B := Nat.zero_le _
      split at eq <;> omega
    dsimp [g] at eq
    rw [if_neg (by omega),if_neg (by omega)] at eq
    have he' : q/B=r/B := by omega
    have a := Nat.mod_add_div q B
    have c := Nat.mod_add_div r B
    rw [he'] at a
    have v := Nat.mod_lt r bn
    refine ⟨q,r-q,h,by omega,by omega,(Nat.mem_primesLE.mp hq).2,?_⟩
    rw [Nat.add_sub_of_le lt.le]
    exact (Nat.mem_primesLE.mp hr).2
  rcases lt_or_gt_of_ne ne with h|h
  · exact solve q r hq hr h he
  · exact solve r q hr hq h he.symm

private theorem parameters (B n q G : ℕ) (hb : 10 ≤ B) (hn : 0 < n) (hbn : n+2 ≤ B)
    (hq : B^10 < q) (hg : 0 < G) (hg' : G ≤ B) :
    ∃ K z L : ℕ, n ∣ K ∧ K*G < q ∧ K < q ∧ q+G = z+K*G ∧
      2*z < K ∧ 1 < z ∧ z ≤ L ∧ 3*L^2 < q ∧ 4*q*z ≤ L*K := by
  let K := n*((q-2)/(n*G))
  let z := 2+(q-2)%(n*G)+G
  have hp (i j : ℕ) (h : i < j) : B^i < B^j := pow_lt_pow_right₀ (by omega) h
  have q2 : 2 ≤ q := by have := hp 0 10 (by decide); omega
  have eq : q+G = z+K*G := by
    have h := Nat.mod_add_div (q-2) (n*G)
    have h' : n*G*((q-2)/(n*G))=K*G := by unfold K; ring
    rw [h'] at h
    unfold z
    omega
  have hz : 1+G < z := by unfold z; omega
  have hz' : z ≤ B^2 := by
    have := Nat.mod_lt (q-2) (mul_pos hn hg)
    have h := Nat.mul_le_mul hbn hg'
    unfold z
    nlinarith only [this,h,hg]
  have hq4 : 4*B^3 < q := by
    have h := Nat.mul_le_mul_right (B^3) (show 4 ≤ B by omega)
    rw [show B*B^3=B^4 by ring] at h
    exact h.trans_lt ((hp 4 10 (by decide)).trans hq)
  have hK : q ≤ 2*K*B := by
    have h := Nat.mul_le_mul_left K hg'
    have e := hp 2 3 (by decide)
    linarith only [hq4,eq,h,e,hz',hg]
  have h2 : 2*z < K := by
    by_contra! hh
    have h := Nat.mul_le_mul_right (2*B) (show K ≤ 2*B^2 by omega)
    linarith only [h,hK,hq4]
  have hs : 4*q*z ≤ B^4*K := by
    calc
      _ ≤ 4*(2*K*B)*B^2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hK) hz'
      _ = 8*(B^3*K) := by ring
      _ ≤ B*(B^3*K) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hbig : 3*(B^4)^2 < q := by
    calc
      _ ≤ B*(B^4)^2 := Nat.mul_le_mul_right _ (by omega)
      _ = B^9 := by ring
      _ < q := (hp 9 10 (by decide)).trans hq
  have hkq : K*G < q := by omega
  exact ⟨K,z,B^4,dvd_mul_right _ _,hkq,lt_of_le_of_lt (Nat.le_mul_of_pos_right K hg) hkq,
    eq,h2,by omega,hz'.trans (hp 2 4 (by decide)).le,hbig,hs⟩
private theorem unbounded (n : ℕ) (hn : 0 < n) :
    {s : ℕ | IsTerm s ∧ n ∣ s}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  let m := 1000+n+a
  have hm : 1000 ≤ m := by unfold m;omega
  have hb : m ≤ m^2 := by nlinarith
  obtain ⟨q,G,hq,hg,hg',hp,hr⟩ := nearby m hm
  obtain ⟨K,z,L,hdiv,hdq,hkq,he,hk,hz,hzL,hbig,hsize⟩ :=
    parameters (m^2) n q G (by omega) hn (by unfold m at hb ⊢;omega) hq hg hg'
  have eq : (q:ℚ)+(G:ℚ) = z + (K:ℚ)*G := by exact_mod_cast he
  have ht := record (z:=(z:ℚ)) (L:=(L:ℚ)) hp hr hdq hkq (by linarith only [eq])
    (by exact_mod_cast hk) (by exact_mod_cast hz) (by exact_mod_cast hzL)
    (by exact_mod_cast hbig) (by exact_mod_cast hsize)
  refine ⟨q*K*prodN q.primesBelow,⟨ht,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _⟩,?_⟩
  have hval : a ≤ m := by unfold m;omega
  have hpow : m^2 ≤ (m^2)^10 := by
    simpa only [pow_one] using
      (pow_lt_pow_right₀ (show 1 < m^2 by omega) (show 1 < 10 by decide)).le
  have hu := (prod_spec q.primesBelow (fun p h => (Nat.mem_primesBelow.mp h).2)).1
  exact (((hval.trans hb).trans hpow).trans_lt hq).trans_le
    ((Nat.le_mul_of_pos_right q (show 0 < K by omega)).trans (Nat.le_mul_of_pos_right _ hu))

end TailRecord

theorem OMA.solution : type_of% @OMA.S_oeis_a219930.main := by
  intro n hn
  exact TailRecord.unbounded n hn.1.1
