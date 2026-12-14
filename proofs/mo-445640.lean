import OMAStatements.S_mo_445640
import Mathlib

-- Problem: mo-445640
-- Upstream: https://mathoverflow.net/questions/445640
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_445640
namespace OMA.Aux_mo_445640
variable {R : Type} [CommRing R] {h f g w : R} {fs : List R}

lemma reflD (f : R) : DistLe f f := ⟨1,1,by simp⟩
lemma leftD (f g : R) : DistLe (f*g) f := ⟨1,g,by simp [mul_comm]⟩
lemma rightD (f g : R) : DistLe (f*g) g := ⟨1,f,by simp⟩
lemma transD (a : DistLe h g) (b : DistLe g f) : DistLe h f := by
  obtain ⟨k,c,e⟩ := a
  obtain ⟨l,d,u⟩ := b
  exact ⟨k*l,c^l*d,by rw [pow_mul,e,mul_pow,u,mul_assoc]⟩
lemma both (a : DistLe h f) (b : DistLe h g) : DistLe h (f*g) := by
  obtain ⟨k,c,e⟩ := a
  obtain ⟨l,d,u⟩ := b
  exact ⟨k+l,c*d,by rw [pow_add,e,u]; ring⟩

lemma scaleSum (a : R) (cs fs : List R) (e : cs.length = fs.length) :
    listSum (List.zipWith (· * ·) (cs.map (a * ·)) fs) =
    a * listSum (List.zipWith (· * ·) cs fs) := by
  induction cs generalizing fs with
  | nil => simp [listSum]
  | cons c cs ih =>
    cases fs with
    | nil => simp at e
    | cons f fs =>
      simp only [List.length_cons, Nat.succ.injEq] at e
      simp [listSum,ih fs e,mul_add,mul_assoc]

lemma subcov (a : DistLe w h) (b : IsZariskiCover h fs) : IsZariskiCover w fs := by
  obtain ⟨k,c,e⟩ := a
  obtain ⟨l,cs,u,v⟩ := b
  exact ⟨k*l, cs.map (c^l * ·), by simp [u], by rw [scaleSum _ _ _ u,v,pow_mul,e,mul_pow]⟩

lemma splitCov (b : IsZariskiCover h (f::fs)) :
    ∃ v, IsZariskiCover h [f,v] ∧ IsZariskiCover v fs := by
  obtain ⟨k,cs,u,v⟩ := b
  cases cs with
  | nil => simp at u
  | cons c cs =>
    refine ⟨listSum (List.zipWith (· * ·) cs fs), ⟨k,[c,1],rfl,?_⟩,1,cs,by simpa using u,by simp⟩
    simpa [listSum] using v

variable {F : ZariskiPresheaf R}
def agree {a b : R} (x : F.sec a) (y : F.sec b) :=
  ∀ (t : R) (p : DistLe t a) (q : DistLe t b), F.res p x = F.res q y

lemma compat (xs : ∀ i : Fin fs.length, F.sec (h * fs[i])) (d : IsCechDatum F h fs xs)
    (i j : Fin fs.length) : agree (F := F) (xs i) (xs j) := by
  intro t p q
  have a := both (leftD h (fs[i]*fs[j])) (transD (rightD h _) (leftD fs[i] fs[j]))
  have b := both (leftD h (fs[i]*fs[j])) (transD (rightD h _) (rightD fs[i] fs[j]))
  have c := both (transD p (leftD _ _)) (both (transD p (rightD _ _)) (transD q (rightD _ _)))
  rw [← F.res_comp c a p, ← F.res_comp c b q, d i j a b]

lemma two (F : ZariskiPresheaf R) (h f g : R) :
    SatisfiesCechOn F h [f,g] ↔ IsBinaryPullbackSquare F h f g := by
  constructor
  · rintro ⟨s,d⟩
    constructor
    · intro x y _ _ a b
      apply s
      intro i
      fin_cases i
      · exact fun _ => a
      · exact fun _ => b
    · intro x y p q e
      let xs : ∀ i : Fin [f,g].length, F.sec (h * [f,g][i]) :=
        Fin.cons x (Fin.cons y (fun i => Fin.elim0 i))
      have a : agree (F := F) x y := by
        intro t u v
        have z := both (transD u (leftD _ _)) (both (transD u (rightD _ _)) (transD v (rightD _ _)))
        rw [← F.res_comp z p u, ← F.res_comp z q v,e]
      have b : IsCechDatum F h [f,g] xs := by
        intro i j
        fin_cases i <;> fin_cases j <;> intro u v
        · rfl
        · exact a _ u v
        · exact (a _ v u).symm
        · rfl
      obtain ⟨z,hz⟩ := d xs b
      exact ⟨z,hz 0,hz 1⟩
  · rintro ⟨s,d⟩
    constructor
    · exact fun x y e => s x y (leftD _ _) (leftD _ _) (e 0 _) (e 1 _)
    · intro xs e
      have p := both (leftD h (f*g)) (transD (rightD h _) (leftD f g))
      have q := both (leftD h (f*g)) (transD (rightD h _) (rightD f g))
      obtain ⟨z,a,b⟩ := d (xs 0) (xs 1) p q (e 0 1 p q)
      refine ⟨z,?_⟩
      intro i
      fin_cases i
      · exact a
      · exact b


lemma sep (B : SatisfiesBinaryZariskiDescent F) (c : IsZariskiCover h fs)
    (x y : F.sec h) (e : ∀ i : Fin fs.length, ∀ p : DistLe (h * fs[i]) h, F.res p x = F.res p y) :
    x = y := by
  induction fs generalizing h with
  | nil =>
    obtain ⟨k,cs,u,v⟩ := c
    exact (B.1 h ⟨k,by simpa [listSum] using v.symm⟩).2 x y
  | cons f fs ih =>
    obtain ⟨v,a,b⟩ := splitCov c
    refine (B.2 h f v a).1 x y (leftD _ _) (leftD _ _) (e 0 _) ?_
    apply ih (subcov (rightD h v) b)
    intro i p
    have q := transD p (leftD h v)
    have r := both q (rightD (h*v) fs[i])
    rw [F.res_comp _ _ q,F.res_comp _ _ q,← F.res_comp r (leftD h fs[i]) q,
      ← F.res_comp r (leftD h fs[i]) q y,e i.succ (leftD h fs[i])]

lemma glue (B : SatisfiesBinaryZariskiDescent F) (c : IsZariskiCover h fs)
    (xs : ∀ i : Fin fs.length, F.sec (h * fs[i])) (d : IsCechDatum F h fs xs) :
    ∃ x : F.sec h, ∀ i : Fin fs.length, ∀ p : DistLe (h * fs[i]) h, F.res p x = xs i := by
  induction fs generalizing h with
  | nil =>
    obtain ⟨k,cs,u,v⟩ := c
    obtain ⟨x,_⟩ := (B.1 h ⟨k,by simpa [listSum] using v.symm⟩).1
    exact ⟨x,fun i => Fin.elim0 i⟩
  | cons f fs ih =>
    obtain ⟨v,a,b⟩ := splitCov c
    have r (i : Fin fs.length) : DistLe (h*v*fs[i]) (h*fs[i]) :=
      both (transD (leftD _ _) (leftD _ _)) (rightD _ _)
    let ys : ∀ i : Fin fs.length, F.sec (h*v*fs[i]) := fun i => F.res (r i) (xs i.succ)
    have dy : IsCechDatum F (h*v) fs ys := by
      intro i j p q
      dsimp only [ys]
      rw [F.res_comp _ _ (transD p (r i)), F.res_comp _ _ (transD q (r j))]
      exact compat xs d i.succ j.succ _ _ _
    obtain ⟨y,ey⟩ := ih (subcov (rightD h v) b) ys dy
    have matchY (i : Fin fs.length) {t : R} (p : DistLe t (h*v)) (q : DistLe t (h*fs[i])) :
        F.res p y = F.res q (xs i.succ) := by
      have u := both p (transD q (rightD _ _))
      rw [← F.res_comp u (leftD _ _) p,ey i]
      exact F.res_comp u (r i) q _
    have p := both (leftD h (f*v)) (transD (rightD h _) (leftD f v))
    have q := both (leftD h (f*v)) (transD (rightD h _) (rightD f v))
    have eq : F.res p (xs 0) = F.res q y := by
      apply sep B (subcov (transD q (rightD _ _)) b)
      intro i u
      have l := transD u p
      have m := transD u q
      have n := both (transD m (leftD _ _)) (rightD _ fs[i])
      exact (F.res_comp u p l _).trans ((compat xs d 0 i.succ _ l n).trans
        ((matchY i m n).symm.trans (F.res_comp u q m y).symm))
    obtain ⟨z,ez,ez'⟩ := (B.2 h f v a).2 (xs 0) y p q eq
    refine ⟨z,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => exact ez
    | succ i =>
      intro u
      apply (B.2 (h*fs[i]) f v (subcov (leftD _ _) a)).1 _ _ (leftD _ _) (leftD _ _)
      · have l := transD (leftD (h*fs[i]) f) u
        have m := both l (rightD _ f)
        rw [F.res_comp _ _ l,← F.res_comp m (leftD _ _) l,ez]
        exact compat xs d 0 i.succ _ _ _
      · have l := transD (leftD (h*fs[i]) v) u
        have m := both l (rightD _ v)
        rw [F.res_comp _ _ l,← F.res_comp m (leftD _ _) l,ez']
        exact matchY i m _

lemma reduction (F : ZariskiPresheaf R) :
    SatisfiesCechDescent F ↔ SatisfiesBinaryZariskiDescent F := by
  constructor
  · intro d
    refine ⟨?_,fun h f g c => (two F h f g).mp (d h _ c)⟩
    rintro h ⟨k,e⟩
    obtain ⟨s,t⟩ := d h [] ⟨k,[],rfl,by simp [listSum,e]⟩
    obtain ⟨x,_⟩ := t (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    exact ⟨⟨x,trivial⟩,fun x y => s x y (fun i => Fin.elim0 i)⟩
  · exact fun b _ _ c => ⟨sep b c,glue b c⟩


def frac (f a : R) (n : ℕ) : RingLoc R f := Quot.mk (RingLocRel R f) (a,n)

lemma rel {a b : R} {m n : ℕ} : RingLocRel R f (a,m) (b,n) ↔
    ∃ t : ℕ, f^t * (f^n*a) = f^t * (f^m*b) := by
  simp [RingLocRel,mul_sub,sub_eq_zero]

def locSet (f : R) : Setoid (R × ℕ) where
  r := RingLocRel R f
  iseqv := by
    constructor
    · rintro ⟨a,m⟩
      exact rel.mpr ⟨0,rfl⟩
    · rintro ⟨a,m⟩ ⟨b,n⟩ e
      obtain ⟨t,u⟩ := rel.mp e
      exact rel.mpr ⟨t,u.symm⟩
    · rintro ⟨a,m⟩ ⟨b,n⟩ ⟨c,l⟩ e d
      obtain ⟨t,u⟩ := rel.mp e
      obtain ⟨s,v⟩ := rel.mp d
      apply rel.mpr
      refine ⟨t+s+n,?_⟩
      simp only [pow_add]
      linear_combination f^s*f^l*u + f^t*f^m*v

lemma feq {a b : R} {m n : ℕ} : frac f a m = frac f b n ↔
    ∃ t : ℕ, f^t * (f^n*a) = f^t * (f^m*b) := by
  rw [← rel]
  exact ⟨fun e => Quotient.exact (s := locSet f) e,Quot.sound⟩

lemma mapAux {k l : ℕ} {c d a b : R} {m n : ℕ}
    (e : g^k = c*f) (u : g^l = d*f) (v : RingLocRel R f (a,m) (b,n)) :
    frac g (c^m*a) (k*m) = frac g (d^n*b) (l*n) := by
  obtain ⟨t,z⟩ := rel.mp v
  apply feq.mpr
  refine ⟨k*t,?_⟩
  rw [pow_mul,pow_mul,pow_mul,e,u,mul_pow,mul_pow,mul_pow]
  linear_combination c^t*c^m*d^n*z

noncomputable def restriction (p : DistLe g f) : RingLoc R f → RingLoc R g :=
  Quot.lift (fun x : R × ℕ => frac g (p.choose_spec.choose^x.2*x.1) (p.choose*x.2))
    (by
      rintro ⟨a,m⟩ ⟨b,n⟩ v
      exact mapAux p.choose_spec.choose_spec p.choose_spec.choose_spec v)

lemma resEq (p : DistLe g f) (k : ℕ) (c : R) (e : g^k = c*f) (a : R) (m : ℕ) :
    restriction p (frac f a m) = frac g (c^m*a) (k*m) :=
  mapAux p.choose_spec.choose_spec e (rel.mpr ⟨0,rfl⟩)

lemma resId (f : R) (p : DistLe f f) (x : RingLoc R f) : restriction p x = x := by
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨a,m⟩ := x
    simpa [frac] using resEq p 1 1 (by simp) a m

lemma resComp (p : DistLe h g) (q : DistLe g f) (r : DistLe h f) (x : RingLoc R f) :
    restriction p (restriction q x) = restriction r x := by
  obtain ⟨k,c,e⟩ := id p
  obtain ⟨l,d,u⟩ := id q
  induction x using Quot.ind with
  | _ x =>
    obtain ⟨a,m⟩ := x
    change restriction _ (restriction _ (frac f a m)) = restriction _ (frac f a m)
    rw [resEq q l d u,resEq p k c e,resEq r (k*l) (c^l*d) (by rw [pow_mul,e,mul_pow,u,mul_assoc])]
    simp [mul_pow,pow_mul,mul_assoc]

lemma raiseFrac (f a : R) (m n : ℕ) : frac f a m = frac f (f^n*a) (m+n) := by
  exact feq.mpr ⟨0,by rw [pow_add,mul_assoc (f^m)]⟩

lemma common {u v : R} (x : RingLoc R u) (y : RingLoc R v) :
    ∃ (n : ℕ) (a b : R), x = frac u a n ∧ y = frac v b n := by
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨a,m⟩ := x
      obtain ⟨b,n⟩ := y
      exact ⟨m+n,_,_,raiseFrac u a m n,by rw [add_comm]; exact raiseFrac v b n m⟩


lemma powers (c : IsZariskiCover h [f,g]) (n : ℕ) :
    ∃ (l : ℕ) (u v : R), u*f^n + v*g^n = h^l := by
  obtain ⟨k,cs,e,z⟩ := c
  match cs with
  | [a,b] =>
    let I := Ideal.span ({f^n,g^n} : Set R)
    have x : f ∈ I.radical := ⟨n,Ideal.subset_span (by simp)⟩
    have y : g ∈ I.radical := ⟨n,Ideal.subset_span (by simp)⟩
    have t : h ∈ I.radical.radical := by
      refine ⟨k,?_⟩
      rw [← z]
      simpa [listSum] using I.radical.add_mem (I.radical.mul_mem_left a x) (I.radical.mul_mem_left b y)
    rw [Ideal.radical_idem] at t
    obtain ⟨l,hl⟩ := t
    exact ⟨l,Ideal.mem_span_pair.mp hl⟩
  | [] | [_] | _::_::_::_ => simp at e

lemma localEq {a b : R} {n : ℕ} (p : DistLe (h*f) h)
    (e : restriction p (frac h a n) = restriction p (frac h b n)) :
    ∃ t : ℕ, (h*f)^t*a = (h*f)^t*b := by
  rw [resEq p 1 f (by simp [mul_comm]),resEq p 1 f (by simp [mul_comm]),one_mul] at e
  obtain ⟨t,z⟩ := feq.mp e
  refine ⟨t+n+n,?_⟩
  simp only [pow_add,mul_pow] at z ⊢
  linear_combination h^n*z

lemma locSep (c : IsZariskiCover h [f,g]) (x y : RingLoc R h)
    (p : DistLe (h*f) h) (q : DistLe (h*g) h)
    (e : restriction p x = restriction p y) (d : restriction q x = restriction q y) : x = y := by
  obtain ⟨n,a,b,rfl,rfl⟩ := common x y
  obtain ⟨t,z⟩ := localEq p e
  obtain ⟨s,w⟩ := localEq q d
  obtain ⟨l,u,v,m⟩ := powers c (t+s)
  refine feq.mpr ⟨l+(t+s),?_⟩
  rw [pow_add,← m]
  simp only [pow_add,mul_pow] at z w ⊢
  linear_combination u*f^s*h^s*h^n*z + v*g^t*h^t*h^n*w

lemma locGlueAux {a b : R} {n : ℕ} (c : IsZariskiCover h [f,g])
    (e : g^n*a = f^n*b) :
    ∃ x : RingLoc R h,
      (∀ p : DistLe (h*f) h, restriction p x = frac (h*f) a n) ∧
      (∀ q : DistLe (h*g) h, restriction q x = frac (h*g) b n) := by
  obtain ⟨l,u,v,m⟩ := powers c n
  refine ⟨frac h (u*a+v*b) (l+n),?_,?_⟩
  · intro p
    rw [resEq p 1 f (by simp [mul_comm]),one_mul]
    refine feq.mpr ⟨0,?_⟩
    simp only [pow_zero,one_mul,pow_add,mul_pow]
    rw [← m]
    linear_combination -h^n*f^n*f^l*v*e
  · intro q
    rw [resEq q 1 g (by simp [mul_comm]),one_mul]
    refine feq.mpr ⟨0,?_⟩
    simp only [pow_zero,one_mul,pow_add,mul_pow]
    rw [← m]
    linear_combination h^n*g^n*g^l*u*e

lemma locGlue (c : IsZariskiCover h [f,g]) (x : RingLoc R (h*f)) (y : RingLoc R (h*g))
    (p : DistLe (h*(f*g)) (h*f)) (q : DistLe (h*(f*g)) (h*g))
    (e : restriction p x = restriction q y) :
    ∃ z : RingLoc R h,
      (∀ u : DistLe (h*f) h, restriction u z = x) ∧
      (∀ v : DistLe (h*g) h, restriction v z = y) := by
  obtain ⟨n,a,b,rfl,rfl⟩ := common x y
  rw [resEq p 1 g (by rw [pow_one]; ring),resEq q 1 f (by rw [pow_one]; ring),one_mul] at e
  obtain ⟨t,z⟩ := feq.mp e
  rw [raiseFrac (h*f) a n (t+n),raiseFrac (h*g) b n (t+n)]
  apply locGlueAux c
  simp only [pow_add,mul_pow] at z ⊢
  linear_combination z


noncomputable def loc (R : Type) [CommRing R] : ZariskiPresheaf R :=
  ⟨RingLoc R,restriction,resId,resComp⟩

lemma locBinary (R : Type) [CommRing R] : SatisfiesBinaryZariskiDescent (loc R) := by
  refine ⟨?_,fun _ _ _ c => ⟨locSep c,locGlue c⟩⟩
  rintro h ⟨k,e⟩
  refine ⟨⟨frac h 0 0,trivial⟩,?_⟩
  intro x y
  obtain ⟨n,a,b,u,v⟩ := common (u := h) (v := h) x y
  exact u.trans ((feq.mpr ⟨k,by rw [e,zero_mul,zero_mul]⟩).trans v.symm)

def emptyF (R : Type) [CommRing R] : ZariskiPresheaf R :=
  ⟨fun _ => Empty,fun _ x => x,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

lemma fails (R : Type) [CommRing R] : ¬ SatisfiesEmptyCover (emptyF R) := by
  intro e
  obtain ⟨x,_⟩ := (e 0 ⟨1,pow_one _⟩).1
  exact Empty.elim x

end OMA.Aux_mo_445640

open OMA.Aux_mo_445640

theorem OMA.solution : type_of% @OMA.S_mo_445640.main := by
  intro R inst
  refine ⟨?_,two,reduction,?_,?_⟩
  · intro h f fs c
    obtain ⟨v,a,b⟩ := splitCov c
    exact ⟨f,v,a,reflD _,subcov (rightD _ _) b⟩
  · refine ⟨emptyF R,?_,fails R,fun d => fails R ((reduction _).mp d).1⟩
    intro h f g _
    exact ⟨fun x => Empty.elim x,fun x => Empty.elim x⟩
  · exact ⟨restriction,resId,resComp,fun _ _ p => resEq p,locBinary R,
      (reduction _).mpr (locBinary R)⟩

