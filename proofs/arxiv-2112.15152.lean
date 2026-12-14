import OMAStatements.S_arxiv_2112_15152
import Mathlib

open OMA.S_arxiv_2112_15152

namespace MinkowskiDiagram

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {d : ℕ}

lemma q1 (p q : Event F d) : interval p q = interval q p := by
  unfold interval
  have h (a b : F) : (a-b)^2 = (b-a)^2 := by ring
  rw [h q.1 p.1]
  congr 1
  exact Finset.sum_congr rfl fun i _ => h _ _

def q2 (k : Fin d) (p q : Event F d) (x y : F) : Event F d :=
  let shift := interval p q * (y-x) / (2*((q.1-p.1)-(q.2 k-p.2 k)))
  (p.1 + x*(q.1-p.1) + shift,
   fun i => p.2 i + x*(q.2 i-p.2 i) + if i = k then shift else 0)

lemma q3 (k : Fin d) (p q : Event F d) (hpq : 0 < interval p q)
    (x y z w : F) :
    interval (q2 k p q x y) (q2 k p q z w) =
      interval p q * (z-x) * (w-y) := by
  let A := interval p q
  let T := q.1-p.1
  let D := fun i => q.2 i-p.2 i
  have hA : A = T^2 - ∑ i, D i ^ 2 := rfl
  have hk : D k ^ 2 ≤ ∑ i, D i ^ 2 :=
    Finset.single_le_sum (f := fun i => D i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have hn : T - D k ≠ 0 := by
    change 0 < A at hpq
    intro he
    rw [sub_eq_zero.mp he] at hA
    linarith
  let C := fun x y : F => A * (y-x) / (2*(T-D k))
  let s := C z w - C x y
  have ht : (q2 k p q z w).1 - (q2 k p q x y).1 = (z-x)*T+s := by
    change p.1+z*T+C z w-(p.1+x*T+C x y) = (z-x)*T+(C z w-C x y)
    ring
  have hs (i : Fin d) :
      ((q2 k p q z w).2 i - (q2 k p q x y).2 i)^2 =
      (z-x)^2*(D i)^2 + if i=k then 2*(z-x)*D k*s+s^2 else 0 := by
    change (p.2 i + z*D i + (if i=k then C z w else 0) -
      (p.2 i + x*D i + (if i=k then C x y else 0)))^2 = _
    by_cases hi : i = k
    · subst i
      simp only [if_pos, s]
      ring
    · simp only [if_neg hi]
      ring
  change ((q2 k p q z w).1 - (q2 k p q x y).1)^2 -
    (∑ i, ((q2 k p q z w).2 i - (q2 k p q x y).2 i)^2) = A*(z-x)*(w-y)
  simp only [ht, hs, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have he : 2*(T-D k)*s = A*((w-y)-(z-x)) := by
    dsimp [s,C]
    field_simp
    <;> ring
  linear_combination -(z-x)^2 * hA + (z-x) * he

lemma q4 (k : Fin d) (p q : Event F d) (h : 0 < interval p q) :
    ∃ a b u v, pattern space p q a b u v := by
  let f := q2 k p q
  have h0 : f 0 0 = p := by ext <;> simp [f, q2]
  have h1 : f 1 1 = q := by ext <;> simp [f, q2]
  refine ⟨f (1/3) (2/3), f (2/3) (1/3), f 2 0, f (-1) 1, ?_⟩
  rw [← h0, ← h1]
  unfold pattern space
  dsimp only [f]
  simp only [q3 k p q h]
  constructor <;> repeat' apply And.intro
  all_goals norm_num <;> nlinarith

def q5 (p q : Event F d) : Prop := p.1 ≤ q.1 ∧ 0 ≤ interval p q

lemma q6 {p q : Event F d} (h : 0 ≤ interval p q) (ht : p.1 = q.1) : p = q := by
  apply Prod.ext ht
  funext i
  have hi := Finset.single_le_sum (f := fun j => (q.2 j-p.2 j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold interval at h
  rw [ht, sub_self] at h
  nlinarith [sq_nonneg (q.2 i-p.2 i)]

def q7 (p a q : Event F d) (i : Fin d) : F :=
  (q.1-p.1)*(a.2 i-p.2 i) - (a.1-p.1)*(q.2 i-p.2 i)

lemma q8 (p a q : Event F d) :
    (a.1-p.1)*(q.1-a.1)*interval p q =
    (q.1-p.1)*(q.1-a.1)*interval p a +
    (q.1-p.1)*(a.1-p.1)*interval a q + ∑ i, (q7 p a q i)^2 := by
  unfold interval
  have H (i : Fin d) :
      -((a.1-p.1)*(q.1-a.1)*(q.2 i-p.2 i)^2) =
      -((q.1-p.1)*(q.1-a.1)*(a.2 i-p.2 i)^2) -
       (q.1-p.1)*(a.1-p.1)*(q.2 i-a.2 i)^2 + (q7 p a q i)^2 := by
    unfold q7
    ring
  have HH := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => H i)
  simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at HH
  linear_combination HH

lemma q9 {p a q : Event F d} (ha : q5 p a) (hb : q5 a q) : q5 p q := by
  obtain ⟨ta, ia⟩ := ha
  obtain ⟨tb, ib⟩ := hb
  rcases ta.eq_or_lt with h | h
  · obtain rfl := q6 ia h
    exact ⟨tb, ib⟩
  rcases tb.eq_or_lt with k | k
  · obtain rfl := q6 ib k
    exact ⟨ta, ia⟩
  refine ⟨le_trans ta tb, ?_⟩
  have hsum : 0 ≤ ∑ i, (q7 p a q i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htotal : 0 ≤ (a.1-p.1)*(q.1-a.1)*interval p q := by
    rw [q8]
    have t : p.1 < q.1 := lt_trans h k
    positivity
  exact nonneg_of_mul_nonneg_right htotal (mul_pos (sub_pos.mpr h) (sub_pos.mpr k))

lemma q10 {p q : Event F d} (h : ¬ space p q) : q5 p q ∨ q5 q p := by
  rw [space, not_lt] at h
  rcases le_total p.1 q.1 with ht|ht
  · exact Or.inl ⟨ht,h⟩
  · exact Or.inr ⟨ht, q1 p q ▸ h⟩

lemma q11 {p q : Event F d} (h : space p q) : ¬q5 p q ∧ ¬q5 q p := by
  change interval p q < 0 at h
  exact ⟨fun h' => h.not_ge h'.2, fun h' => h.not_ge (q1 q p ▸ h'.2)⟩

lemma q12 {p q a u v : Event F d} (hpq : q5 p q)
    (hpa : ¬space p a) (haq : ¬space a q) (hpu : ¬space p u)
    (huq : space u q) (hau : space a u) (hvq : ¬space v q)
    (hpv : space p v) (hav : space a v) : q5 p a ∧ q5 a q := by
  have h1 : q5 p u := (q10 hpu).resolve_right fun h => (q11 huq).1 (q9 h hpq)
  have h2 : q5 v q := (q10 hvq).resolve_right fun h => (q11 hpv).1 (q9 hpq h)
  exact ⟨(q10 hpa).resolve_right fun h => (q11 hau).1 (q9 h h1),
    (q10 haq).resolve_right fun h => (q11 hav).2 (q9 h2 h)⟩

lemma q13 {p a q : Event F d} (ha : q5 p a) (hb : q5 a q)
    (hzero : interval p q = 0) (i : Fin d) : q7 p a q i = 0 := by
  obtain ⟨ta, ia⟩ := ha
  obtain ⟨tb, ib⟩ := hb
  have h := q8 p a q
  rw [hzero, mul_zero] at h
  have t := ta.trans tb
  have h1 : 0 ≤ (q.1-p.1)*(q.1-a.1)*interval p a := by positivity
  have h2 : 0 ≤ (q.1-p.1)*(a.1-p.1)*interval a q := by positivity
  have hi := Finset.single_le_sum (f := fun j => (q7 p a q j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [sq_nonneg (q7 p a q i)]

lemma q14 {p q a b : Event F d} (hp : q5 p q)
    (ha : q5 p a ∧ q5 a q) (hb : q5 p b ∧ q5 b q)
    (h : interval p q = 0) : ¬space a b := by
  rcases hp.1.eq_or_lt with ht|ht
  · have hta : p.1 = a.1 := le_antisymm ha.1.1 (ht ▸ ha.2.1)
    have htb : p.1 = b.1 := le_antisymm hb.1.1 (ht ▸ hb.2.1)
    obtain rfl := q6 ha.1.2 hta
    obtain rfl := q6 hb.1.2 htb
    simp [space, interval]
  have hs (i : Fin d) : (q.1-p.1)*(b.2 i-a.2 i) = (b.1-a.1)*(q.2 i-p.2 i) := by
    have h1 := q13 ha.1 ha.2 h i
    have h2 := q13 hb.1 hb.2 h i
    unfold q7 at h1 h2
    linear_combination h2-h1
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg (fun z : F => z^2) (hs i))
  simp only [mul_pow, ← Finset.mul_sum] at hsum
  have hz : (q.1-p.1)^2 * interval a b = 0 := by
    unfold interval at h ⊢
    linear_combination (b.1-a.1)^2 * h - hsum
  have hne := pow_ne_zero 2 (sub_ne_zero.mpr ht.ne')
  simpa [space, (mul_eq_zero.mp hz).resolve_left hne]

lemma q15 (p q : Event F d) : space p q ↔ space q p := by
  unfold space
  rw [q1 p q]

lemma q16 {p q a b u v : Event F d} (h : pattern space p q a b u v) :
    0 < interval p q := by
  obtain ⟨hpq, hpa, haq, hpb, hbq, hab, hpu, huq, hau, hbu, hvq, hpv, hav, hbv⟩ := h
  apply lt_of_le_of_ne (le_of_not_gt hpq)
  intro hz
  rcases q10 hpq with f | f
  · exact q14 f (q12 f hpa haq hpu huq hau hvq hpv hav)
      (q12 f hpb hbq hpu huq hbu hvq hpv hbv) hz.symm hab
  · have rev {x y : Event F d} : ¬space x y → ¬space y x := (q15 _ _).not.mp
    have sp {x y : Event F d} : space x y → space y x := (q15 _ _).mp
    exact q14 f (q12 f (rev haq) (rev hpa) (rev hvq) (sp hpv) hav
        (rev hpu) (sp huq) hau)
      (q12 f (rev hbq) (rev hpb) (rev hvq) (sp hpv) hbv (rev hpu) (sp huq) hbu)
      ((q1 q p).trans hz.symm) hab

end MinkowskiDiagram

open MinkowskiDiagram

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_15152.main := by
  intro F _ _ _ d hd p q
  have ht : 0 < interval p q ↔ ∃ a b u v, pattern space p q a b u v :=
    ⟨q4 ⟨0, by omega⟩ p q, fun ⟨_,_,_,_,h⟩ => q16 h⟩
  refine ⟨ht, ?_⟩
  constructor
  · rintro ⟨hz,hne⟩
    exact ⟨hne, by simp [space,hz], fun _ _ _ _ h => (q16 h).ne' hz⟩
  · rintro ⟨hne,hs,hpat⟩
    refine ⟨le_antisymm ?_ (le_of_not_gt hs), hne⟩
    by_contra! h
    obtain ⟨a,b,u,v,h⟩ := ht.mp h
    exact hpat a b u v h
