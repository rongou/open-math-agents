import OMAStatements.S_mo_182260

/-!
A take/skip pair for each subset item has a digit in a unique radix position
and shares a leading place that bounds the total number of coins by n.
The low digit represents the subset sum. The radix exceeds all possible
low-digit sums once the leading place is bounded. Digit uniqueness then
forces exactly one coin from every pair, giving a count-preserving equivalence.
The explicit vector algorithm is proved correct through a decomposition of
solutions according to whether their first multiplicity is zero.
-/

noncomputable section
open OMA.S_mo_182260
namespace OMA.S_mo_182260

section


theorem digits_succ {n : ℕ} (B : ℕ) (d : Fin (n+1) → ℕ) :
    digits B d = d 0 + B*digits B (Fin.tail d) := by
  rw [digits,Fin.sum_univ_succ,digits,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,Fin.tail]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change B^i.val * B * d i.succ = B * (B^i.val * d i.succ)
  ring

theorem digits_bound {n : ℕ} (B : ℕ) (hB : 0 < B) (d : Fin n → ℕ) (hd : ∀ i, d i < B) :
    digits B d < B^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits_succ,pow_succ]
    have hu := ih (Fin.tail d) (fun i => hd i.succ)
    have hm := Nat.mul_le_mul_left B (show digits B (Fin.tail d)+1 ≤ B^n by omega)
    nlinarith [hd 0]

theorem separate {B a b c d : ℕ} (ha : a < B) (hb : b < B) (h : a+B*c=b+B*d) : a=b ∧ c=d := by
  have hlow := congrArg (· % B) h
  simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hlow
  refine ⟨hlow,?_⟩
  subst b
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_left_cancel h)

theorem digits_unique {n : ℕ} (B : ℕ) (a b : Fin n → ℕ)
    (ha : ∀ i, a i < B) (hb : ∀ i, b i < B) (h : digits B a = digits B b) : a=b := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [digits_succ,digits_succ] at h
    obtain ⟨h₀,ht⟩ := separate (ha 0) (hb 0) h
    have hr := ih (Fin.tail a) (Fin.tail b) (fun i => ha i.succ) (fun i => hb i.succ) ht
    funext i
    exact Fin.cases h₀ (fun j => congrFun hr j) i

end

section


theorem encoding_sum {n : ℕ} (B : ℕ) (w x y : Fin n → ℕ) :
    (∑ i, (take B w i * x i + skip B i * y i)) =
      B^(n+1)*(∑ i, (x i+y i)) + B*digits B (fun i => x i+y i) + ∑ i, w i*x i := by
  simp only [digits, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [take, skip]
  ring

theorem decode {n h : ℕ} (w x y : Fin n → ℕ)
    (he : (∑ i, (take (base w h) w i*x i + skip (base w h) i*y i)) =
      target n (base w h) h) :
    (∀ i, x i + y i = 1) ∧ (∑ i, w i*x i) = h := by
  let B := base w h
  let S := ∑ i, w i
  have hb : B = (n+1)*(h+S+1)+2 := rfl
  have hnB : n < B := by nlinarith [hb]
  have hhB : h < B := by nlinarith [hb]
  have h1B : 1 < B := by nlinarith [hb]
  let one := fun _ : Fin n => (1 : ℕ)
  let z := fun i : Fin n => x i + y i
  let c := ∑ i, z i
  let s := ∑ i, w i*x i
  have hr : h + B*(digits B one + B^n*n) = s + B*(digits B z + B^n*c) := by
    rw [encoding_sum] at he
    change B^(n+1)*c + B*digits B z + s = B^(n+1)*n + B*digits B one + h at he
    rw [pow_succ] at he
    nlinarith only [he]
  have ho := digits_bound B (by omega) one (fun _ => h1B)
  have hc : c ≤ n := by
    by_contra! bad
    have hm := Nat.mul_le_mul_left (B * B^n) (show n+1 ≤ c by omega)
    have hl := Nat.mul_le_mul_left B (show digits B one + 1 ≤ B^n by omega)
    nlinarith only [hr,hm,hl,hhB,Nat.zero_le (B*digits B z),Nat.zero_le s]
  have hz (i : Fin n) : z i ≤ c := Finset.single_le_sum (fun j _ => Nat.zero_le (z j)) (Finset.mem_univ i)
  have hs : s ≤ S*c := by
    change (∑ i, w i*x i) ≤ S*(∑ i, z i)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hw : w i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
    exact Nat.mul_le_mul hw (show x i ≤ x i+y i by omega)
  have hsB : s < B := by
    have hm := Nat.mul_le_mul_left S hc
    nlinarith only [hs,hm,hb,Nat.zero_le (n*h),Nat.zero_le n,Nat.zero_le S,Nat.zero_le h]
  obtain ⟨hlow,hhigh⟩ := separate hhB hsB hr
  have hzd (i : Fin n) : z i < B := lt_of_le_of_lt (hz i) (lt_of_le_of_lt hc hnB)
  have hd := digits_bound B (by omega) z hzd
  obtain ⟨htags,_⟩ := separate ho hd hhigh
  have hv := digits_unique B one z (fun _ => h1B) hzd htags
  exact ⟨fun i => (congrFun hv i).symm, hlow.symm⟩

theorem encode {n h : ℕ} (w x y : Fin n → ℕ)
    (hp : ∀ i, x i + y i = 1) (hs : (∑ i, w i*x i) = h) :
    (∑ i, (take (base w h) w i*x i + skip (base w h) i*y i)) =
      target n (base w h) h := by
  rw [encoding_sum, target, hs]
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

def encodeEquiv {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    {x : Fin n → ℕ // (∀ i, x i ≤ 1) ∧ (∑ i, w i*x i) = h} ≃
    {v : (Fin n → ℕ) × (Fin n → ℕ) //
      (∑ i, (take (base w h) w i*v.1 i + skip (base w h) i*v.2 i)) = target n (base w h) h} where
  toFun x := ⟨(x.val, fun i => 1-x.val i), encode w _ _ (fun i => by change x.val i + (1 - x.val i) = 1; have := x.property.1 i; omega) x.property.2⟩
  invFun v := ⟨v.val.1, fun i => by have := (decode w _ _ v.property).1 i; omega, (decode w _ _ v.property).2⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    funext i
    change 1-v.val.1 i = v.val.2 i
    have := (decode w _ _ v.property).1 i
    omega

end

section


theorem weight_cons {n : ℕ} (a k : ℕ) (w x : Fin n → ℕ) :
    weight (Fin.cons a w) (Fin.cons k x) = a*k + weight w x := by
  simp [weight,Fin.sum_univ_succ]

theorem weight_split {n : ℕ} (a : ℕ) (w : Fin n → ℕ) (x : Fin (n+1) → ℕ) :
    weight (Fin.cons a w) x = a*x 0 + weight w (Fin.tail x) := by
  simp [weight,Fin.sum_univ_succ,Fin.tail]

theorem coord_bound {n h : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i)
    (x : Solutions w h) (i : Fin n) : x.val i ≤ h := by
  have he := x.property
  unfold weight at he
  have hterm : w i*x.val i ≤ ∑ j, w j*x.val j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (w j*x.val j)) (Finset.mem_univ i)
  have := Nat.mul_le_mul_right (x.val i) (show 1 ≤ w i from hw i)
  rw [he] at hterm
  simpa only [one_mul] using le_trans this hterm

theorem finiteSolutions {n h : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) : Finite (Solutions w h) := by
  let f (x : Solutions w h) (i : Fin n) : Fin (h+1) := ⟨x.val i,Nat.lt_succ_of_le (coord_bound hw x i)⟩
  apply Finite.of_injective f
  intro x y e
  exact Subtype.ext (funext (fun i => congrArg Fin.val (congrFun e i)))

theorem count_bound {n h : ℕ} {w : Fin n → ℕ} (hw : ∀ i, 0 < w i) :
    Nat.card (Solutions w h) ≤ (h+1)^n := by
  let f (x : Solutions w h) (i : Fin n) : Fin (h+1) := ⟨x.val i,Nat.lt_succ_of_le (coord_bound hw x i)⟩
  have hf : Function.Injective f := fun x y e => Subtype.ext (funext (fun i => congrArg Fin.val (congrFun e i)))
  simpa using Nat.card_le_card_of_injective f hf

def extend {n h : ℕ} {w : Fin n → ℕ} (a : ℕ) (x : Solutions w h) :
    Solutions (Fin.cons a w) h :=
  ⟨Fin.cons 0 x.val, by rw [weight_cons,x.property]; simp⟩

def lower {n h : ℕ} {a : ℕ} {w : Fin n → ℕ} (x : Solutions (Fin.cons a w) h)
    (hk : 0 < x.val 0) : Solutions (Fin.cons a w) (h-a) := by
  refine ⟨Fin.cons (x.val 0-1) (Fin.tail x.val), ?_⟩
  rw [weight_cons]
  have he := x.property
  rw [weight_split] at he
  have eq : a*(x.val 0-1)+a = a*x.val 0 := by
    rw [← Nat.mul_succ]
    exact congrArg (a * ·) (by omega)
  omega

def raiseHead {n h : ℕ} {a : ℕ} {w : Fin n → ℕ} (hle : a ≤ h)
    (y : Solutions (Fin.cons a w) (h-a)) : Solutions (Fin.cons a w) h := by
  refine ⟨Fin.cons (y.val 0+1) (Fin.tail y.val), ?_⟩
  rw [weight_cons,Nat.mul_succ]
  have he := y.property
  rw [weight_split] at he
  omega

def tailZero {n h a : ℕ} {w : Fin n → ℕ} (x : Solutions (Fin.cons a w) h)
    (hk : x.val 0=0) : Solutions w h := by
  refine ⟨Fin.tail x.val,?_⟩
  have he := x.property
  simpa [weight_split,hk] using he

def classify {n h a : ℕ} {w : Fin n → ℕ} (x : Solutions (Fin.cons a w) h) :
    Solutions w h ⊕ Solutions (Fin.cons a w) (h-a) :=
  if hk : x.val 0=0 then Sum.inl (tailZero x hk) else Sum.inr (lower x (by omega))

def splitEquiv {n h a : ℕ} (w : Fin n → ℕ) (hle : a ≤ h) :
    Solutions (Fin.cons a w) h ≃ Solutions w h ⊕ Solutions (Fin.cons a w) (h-a) where
  toFun := classify
  invFun := Sum.elim (extend a) (raiseHead hle)
  left_inv x := by
    by_cases hk : x.val 0 = 0
    · simp only [classify,dif_pos hk,Sum.elim_inl]
      apply Subtype.ext; funext i
      exact Fin.cases (by simpa [extend] using hk.symm) (fun _ => rfl) i
    · simp only [classify,dif_neg hk,Sum.elim_inr]
      apply Subtype.ext; funext i
      cases i using Fin.cases with
      | succ => rfl
      | zero =>
        change x.val 0 - 1 + 1 = x.val 0
        omega
  right_inv z := by
    cases z with
    | inl x =>
      change classify (extend a x) = _
      simp only [classify, dif_pos (show (extend a x).val 0 = 0 from rfl)]
      rfl
    | inr y =>
      change classify (raiseHead hle y) = _
      simp only [classify, dif_neg (show (raiseHead hle y).val 0 ≠ 0 from Nat.succ_ne_zero _)]
      apply congrArg Sum.inr
      apply Subtype.ext; funext i
      exact Fin.cases (by change y.val 0 + 1 - 1 = y.val 0; omega) (fun _ => rfl) i

def bigEquiv {n h a : ℕ} (w : Fin n → ℕ) (ha : h < a) :
    Solutions (Fin.cons a w) h ≃ Solutions w h where
  toFun x := tailZero x (by
    have he := x.property
    rw [weight_split] at he
    by_contra! hh
    have := Nat.mul_le_mul_left a (show 1 ≤ x.val 0 by omega)
    simp only [mul_one] at this
    omega)
  invFun := extend a
  left_inv x := by
    apply Subtype.ext; funext i
    cases i using Fin.cases with
    | succ => rfl
    | zero =>
      change 0=x.val 0
      have he := x.property
      rw [weight_split] at he
      by_contra! hh
      have := Nat.mul_le_mul_left a (show 1 ≤ x.val 0 by omega)
      simp only [mul_one] at this
      omega
  right_inv _ := rfl

theorem recurrence {n h a : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ha : 0 < a) :
    Nat.card (Solutions (Fin.cons a w) h) = Nat.card (Solutions w h) +
      (if a ≤ h then Nat.card (Solutions (Fin.cons a w) (h-a)) else 0) := by
  split
  next hle =>
    letI := finiteSolutions (h := h) hw
    have hw' : ∀ i, 0 < (Fin.cons a w : Fin (n+1) → ℕ) i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact hw j
    letI := finiteSolutions (h := h-a) hw'
    rw [Nat.card_congr (splitEquiv w hle),Nat.card_sum]
  next hgt =>
    simpa only [Nat.add_zero] using Nat.card_congr (bigEquiv w (by omega : h < a))

end

section


theorem base_binary {L n h : ℕ} (w : Fin n → ℕ)
    (hn : n ≤ 2^L) (hh : h ≤ 2^L) (hw : ∀ i, w i ≤ 2^L) :
    base w h ≤ (2^(L+1))^4 := by
  let t := 2^L
  have ht : 0 < t := pow_pos (by decide) _
  have hs : (∑ i, w i) ≤ n*t := by
    simpa [t] using (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hw i))
  have hz : n*t ≤ t*t := Nat.mul_le_mul_right t hn
  have hu : n+1 ≤ 2*t := by change n ≤ t at hn; omega
  have hv : h+(∑ i, w i)+1 ≤ t+t*t+1 := by change h ≤ t at hh; omega
  have hp := Nat.mul_le_mul hu hv
  unfold base
  rw [pow_succ 2 L]
  change (n+1)*(h+(∑ i, w i)+1)+2 ≤ (t*2)^4
  have ht2 := Nat.mul_le_mul_right (t*t*t) (show 1 ≤ t by omega)
  have ht3 := Nat.mul_le_mul_right (t*t) (show 1 ≤ t by omega)
  have ht4 := Nat.mul_le_mul_right t (show 1 ≤ t by omega)
  nlinarith only [hp,ht2,ht3,ht4,ht]

theorem encoded_bounds {n h : ℕ} (w : Fin n → ℕ) :
    let B := base w h
    target n B h ≤ B^(n+3) ∧ ∀ i, 0 < skip B i ∧ skip B i ≤ B^(n+3) ∧
        0 < take B w i ∧ take B w i ≤ B^(n+3) := by
  let B := base w h
  let S := ∑ i, w i
  have hb : B = (n+1)*(h+S+1)+2 := rfl
  have hB : 1 < B := by nlinarith [hb]
  have hn : n < B := by nlinarith [hb]
  have hh : h < B := by nlinarith [hb]
  have hs : S < B := by nlinarith [hb]
  have hd := digits_bound B (by omega) (fun _ : Fin n => 1) (fun _ => hB)
  have h1 : B^(n+1) ≤ B^(n+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : B^(n+2) ≤ B^(n+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod := Nat.mul_le_mul_left (B^(n+1)) (show n+1 ≤ B from hn)
  have hsmall := Nat.mul_le_mul_left B (show digits B (fun _ : Fin n => 1)+1 ≤ B^n from hd)
  change target n B h ≤ _ ∧ _
  constructor
  · apply le_trans _ h2
    unfold target
    rw [show n+2=n+1+1 by omega,pow_succ B (n+1)]
    rw [pow_succ B n] at *
    nlinarith only [hprod,hsmall,hh]
  · intro i
    have hi : B^i.val ≤ B^n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt i.isLt)
    have hi' := Nat.mul_le_mul_left B hi
    have hw : w i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_univ i)
    have hbi : B ≤ B^(n+1) := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < B) (show 1 ≤ n+1 by omega))
    have hle : take B w i ≤ B^(n+3) := by
      unfold take skip
      rw [show n+3=(n+1)+2 by omega,pow_add B (n+1) 2,pow_two]
      have hquare : 3 ≤ B*B := by nlinarith [hB]
      have hm := Nat.mul_le_mul_left (B^(n+1)) hquare
      rw [pow_succ B n] at *
      nlinarith only [hm,hi',hw,hs,hbi]
    have hpos : 0 < skip B i := by unfold skip; positivity
    exact ⟨hpos,le_trans (Nat.le_add_right _ _) hle,lt_of_lt_of_le hpos (Nat.le_add_right _ _),hle⟩

theorem binary_bound {n h L : ℕ} (w : Fin n → ℕ) (hn : n ≤ 2^L) (hh : h ≤ 2^L)
    (hw : ∀ i, w i ≤ 2^L) : (base w h)^(n+3) ≤ 2^((L+1)*4*(n+3)) := by
  calc
    _ ≤ ((2^(L+1))^4)^(n+3) := Nat.pow_le_pow_left (base_binary w hn hh hw) _
    _ = _ := by rw [← pow_mul,← pow_mul]; congr 1; ring

end

section


theorem row_correct {n a : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ha : 0 < a)
    (prev : ℕ → ℕ) (k : ℕ) :
    (∀ j < k, prev j = Nat.card (Solutions w j)) →
    ∀ (i : ℕ) (hi : i < k), (row a prev k)[i] = Nat.card (Solutions (Fin.cons a w) i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro hp i hi
    have ih' := ih (fun j hj => hp j (by omega))
    by_cases hik : i < k
    · simpa only [row,Vector.getElem_push_lt hik] using ih' i hik
    have eq : i = k := by omega
    subst i
    rw [row,Vector.getElem_push_eq,recurrence w hw ha,hp k hi]
    by_cases hle : a ≤ k
    · simp only [ha,hle,and_self,dif_pos,if_true]
      exact congrArg _ (ih' (k-a) (by omega))
    · simp [hle]

theorem empty_count (w : Fin 0 → ℕ) (h : ℕ) :
    Nat.card (Solutions w h) = if h=0 then 1 else 0 := by
  split
  next hz =>
    subst h
    exact Nat.card_of_subsingleton ⟨fun _ => 0, by simp [weight]⟩
  next hz =>
    letI : IsEmpty (Solutions w h) := ⟨fun x => hz (by simpa [weight] using x.property.symm)⟩
    simp

theorem table_correct {n : ℕ} (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (H i : ℕ) (hi : i ≤ H) : (table H w)[i] = Nat.card (Solutions w i) := by
  induction n generalizing H i with
  | zero => rw [empty_count]; simp [table]
  | succ n ih =>
    have hw' : ∀ j, 0 < Fin.tail w j := fun j => hw j.succ
    have hrest (j : ℕ) (hj : j < H+1) :
        lookup (table H (Fin.tail w)) j = Nat.card (Solutions (Fin.tail w) j) := by
      simpa [lookup,hj] using ih (Fin.tail w) hw' H j (by omega)
    have he := row_correct (Fin.tail w) hw' (hw 0) _ (H+1) hrest i (by omega)
    have wid : (Fin.cons (w 0) (Fin.tail w) : Fin (n+1) → ℕ) = w := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [wid] at he
    exact he

theorem infiniteWithZero {n h : ℕ} (w : Fin n → ℕ) (i : Fin n) (hz : w i = 0)
    (x : Solutions w h) : Infinite (Solutions w h) := by
  let f (k : ℕ) : Solutions w h := ⟨Function.update x.val i k, by
    change (∑ j, w j * Function.update x.val i k j) = h
    refine Eq.trans ?_ x.property
    unfold weight
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = i
    · subst j; simp [hz]
    · rw [Function.update_of_ne he]⟩
  apply Infinite.of_injective f
  intro k l he
  have hv := congrArg (fun z : Solutions w h => z.val i) he
  simpa [f] using hv

end

section


theorem all_pos {n : ℕ} (w : Fin n → ℕ) (h : ℕ) (i : Fin n) : 0 < positiveWeights w h i := by
  unfold positiveWeights
  split <;> omega

theorem feasible_iff {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    Nonempty (Solutions w h) ↔ Nonempty (Solutions (positiveWeights w h) h) := by
  constructor
  · rintro ⟨x⟩
    refine ⟨⟨fun i => if w i=0 then 0 else x.val i, Eq.trans ?_ x.property⟩⟩
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i=0 <;> simp [positiveWeights,hz]
  · rintro ⟨x⟩
    refine ⟨⟨x.val, Eq.trans ?_ x.property⟩⟩
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : w i=0
    · have he := x.property
      have hi : positiveWeights w h i * x.val i ≤ h :=
        le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le (positiveWeights w h j*x.val j))
          (Finset.mem_univ i)) he.le
      simp only [positiveWeights,hz,if_true] at hi
      have hx : x.val i=0 := by
        by_contra! H
        have hv := Nat.mul_le_mul_left (h+1) (show 1 ≤ x.val i by omega)
        simp only [mul_one] at hv
        omega
      simp [hx]
    · simp [positiveWeights,hz]

theorem classify_count {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    (countAll w h = none ↔ Infinite (Solutions w h)) ∧
    (∀ k, countAll w h = some k ↔ Finite (Solutions w h) ∧ Nat.card (Solutions w h)=k) := by
  have hp := all_pos w h
  letI : Finite (Solutions (positiveWeights w h) h) := finiteSolutions hp
  have he := table_correct (positiveWeights w h) hp h h (le_refl h)
  by_cases hz : ∃ i, w i=0
  · by_cases hx : Nonempty (Solutions w h)
    · have hx' := (feasible_iff w h).mp hx
      have hpos : 0 < Nat.card (Solutions (positiveWeights w h) h) := Nat.card_pos
      have hinf := infiniteWithZero w hz.choose hz.choose_spec hx.some
      have hc : countAll w h = none := by simp [countAll,he,hz,hpos]
      have nf : ¬ Finite (Solutions w h) := fun hf => @not_finite _ hinf hf
      simp [hc,hinf,nf]
    · have hx' : ¬ Nonempty (Solutions (positiveWeights w h) h) := fun H => hx ((feasible_iff w h).mpr H)
      letI : IsEmpty (Solutions w h) := not_nonempty_iff.mp hx
      letI : IsEmpty (Solutions (positiveWeights w h) h) := not_nonempty_iff.mp hx'
      have fin : Finite (Solutions w h) := inferInstance
      have ni : ¬ Infinite (Solutions w h) := fun hi => @not_finite _ hi fin
      simp [countAll,he,ni,fin]
  · have hw (i : Fin n) : 0 < w i := by
      by_contra! hh
      exact hz ⟨i,by omega⟩
    have wid : positiveWeights w h = w := by funext i; simp [positiveWeights,Nat.ne_of_gt (hw i)]
    have fin : Finite (Solutions w h) := finiteSolutions hw
    have ni : ¬ Infinite (Solutions w h) := fun hi => @not_finite _ hi fin
    simp [countAll,hz,wid,ni,fin,table_correct w hw h h (le_refl h)]

end

section


theorem face_sum {n : ℕ} (w : Fin n → ℕ) (h : ℕ) (z : Fin (n+n) → ℕ) :
    weight (coins w h) z =
      ∑ i, (take (base w h) w i * z (Fin.castAdd n i) + skip (base w h) i * z (Fin.natAdd n i)) := by
  simp only [weight, Fin.sum_univ_add, coins,Fin.append_left,Fin.append_right,Finset.sum_add_distrib]

def pairedEquiv {n : ℕ} (w : Fin n → ℕ) (h : ℕ) :
    {v : (Fin n → ℕ) × (Fin n → ℕ) //
      (∑ i, (take (base w h) w i*v.1 i + skip (base w h) i*v.2 i)) = target n (base w h) h} ≃
    Solutions (coins w h) (target n (base w h) h) where
  toFun v := ⟨Fin.append v.val.1 v.val.2, by simpa only [face_sum,Fin.append_left,Fin.append_right] using v.property⟩
  invFun z := ⟨(fun i => z.val (Fin.castAdd n i),fun i => z.val (Fin.natAdd n i)),
    (face_sum w h z.val).symm.trans z.property⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv z := by
    apply Subtype.ext; funext i
    cases i using Fin.addCases with
    | left j => exact Fin.append_left _ _ _
    | right j => exact Fin.append_right _ _ _

theorem shift_positive {n : ℕ} (w x : Fin n → ℕ) :
    weight w (fun i => x i+1) = weight w x + ∑ i, w i := by
  simp only [weight,mul_add,mul_one,Finset.sum_add_distrib]

end

end OMA.S_mo_182260

open OMA.S_mo_182260

theorem OMA.solution : type_of% @OMA.S_mo_182260.main := by
  refine ⟨fun w h => classify_count w h,fun w hw h => ⟨fun j hj => table_correct w hw h j hj,
    fun x i => coord_bound hw x i,count_bound hw⟩,?_,fun w x => shift_positive w x⟩
  intro n w h
  have hb := encoded_bounds w (h := h)
  refine ⟨⟨(encodeEquiv w h).trans (pairedEquiv w h)⟩,?_,?_⟩
  · intro j
    cases j using Fin.addCases with
    | left i => simpa only [coins,Fin.append_left] using (hb.2 i).2.2.1
    | right i => simpa only [coins,Fin.append_right] using (hb.2 i).1
  · intro L hn hh hw
    have hu := binary_bound w hn hh hw
    refine ⟨le_trans hb.1 hu,?_⟩
    intro j
    cases j using Fin.addCases with
    | left i => simpa only [coins,Fin.append_left] using le_trans (hb.2 i).2.2.2 hu
    | right i => simpa only [coins,Fin.append_right] using le_trans (hb.2 i).2.1 hu
