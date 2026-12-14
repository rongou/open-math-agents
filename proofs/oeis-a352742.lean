import OMAStatements.S_oeis_a352742
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Find
import Mathlib.Order.Lattice.Nat

/-!
A counterexample at exponent 19. OEIS A352742 already credits Charles R.
Greathouse IV for a different counterexample, at exponent 28.

We only need a valid upper bound ending in 5 (155^19), plus an exclusion
of smaller numbers not divisible by 5. For a fixed digit sum s we write m
as an arithmetic progression d+h*k. Split its 42 decimal places into blocks:
one block must have digit sum at most its assigned threshold. A lattice
congruence bounds k using that sparse block. Pack the resulting candidates
as independent 480-bit lanes of a natural number. This is just arithmetic
checked by the kernel, including reciprocal division and all digit tests. Each lane is split
into 16 sublanes containing at most three digits each. The certificate
objects use PLift so the independent kernel checks are run in bounded
batches rather than all scheduled simultaneously.
-/

namespace Dig19

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
 | 0, _ => 0
 | n+1, f => f 0 + 2^w * pack w n (fun i => f (i+1))

def rep (w n : ℕ) := ((1 <<< (w*n))-1) / ((1 <<< w)-1)
def lane (w i v : ℕ) := (v >>> (w*i)) % 2^w

variable {w n : ℕ} {f g : ℕ → ℕ}

theorem pack_congr (h : ∀ i, i < n → f i = g i) : pack w n f = pack w n g := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  rw [pack,pack,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) (fun i hi => h _ (by omega))]

theorem pack_add : pack w n f + pack w n g = pack w n (fun i => f i + g i) := by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
  rw [pack,pack,pack, ← ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))]
  ring

theorem pack_mul (c : ℕ) : pack w n f * c = pack w n (fun i => f i * c) := by
 induction n generalizing f with
 | zero => simp [pack]
 | succ n ih =>
  rw [pack,pack,← ih (f:=fun i => f (i+1))]
  ring

theorem pack_mul' (c : ℕ) : c * pack w n f = pack w n (fun i => c * f i) := by
 rw [Nat.mul_comm,pack_mul]
 exact pack_congr fun i _ => Nat.mul_comm _ _

theorem pack_sub (h : ∀ i, i < n → g i ≤ f i) :
    pack w n f - pack w n g = pack w n (fun i => f i - g i) := by
 have he : pack w n (fun i => f i - g i) + pack w n g = pack w n f := by
  rw [pack_add]
  exact pack_congr fun i hi => Nat.sub_add_cancel (h i hi)
 omega

theorem rep_eq (hw : 0 < w) : rep w n = pack w n (fun _ => 1) := by
 have hp : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
 have he : 2^(w*n) = 1 + (2^w-1)*pack w n (fun _ => 1) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
   rw [Nat.mul_succ,pow_add,ih,pack]
   have h : 2^w-1+1=2^w := by omega
   nlinarith
 simp only [rep,Nat.shiftLeft_eq,one_mul,he,Nat.add_sub_cancel_left]
 exact Nat.mul_div_cancel_left _ (by omega)

theorem const_eq (hw : 0 < w) (a : ℕ) : rep w n * a = pack w n (fun _ => a) := by
 rw [rep_eq hw,pack_mul]
 simp

theorem lane_succ (i v : ℕ) : lane w (i+1) v = lane w i (v / 2^w) := by
 simp only [lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]
 rw [Nat.mul_succ,Nat.add_comm (w*i)]

theorem pack_low {a : ℕ} (ha : a < 2^w) (u : ℕ) : (a+2^w*u)%2^w=a := by
 rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem pack_high {a : ℕ} (ha : a < 2^w) (u : ℕ) : (a+2^w*u)/2^w=u := by
 rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]

theorem lane_eq (hf : ∀ i, i < n → f i < 2^w) (i : ℕ) :
    lane w i (pack w n f) = if i < n then f i else 0 := by
 induction n generalizing i f with
 | zero => simp [pack,lane,Nat.shiftRight_eq_div_pow]
 | succ n ih =>
  cases i with
  | zero =>
   simp only [pack,lane,Nat.mul_zero,Nat.shiftRight_zero,if_pos (Nat.zero_lt_succ _)]
   exact pack_low (hf _ (by omega)) _
  | succ i =>
   rw [lane_succ,pack,pack_high (hf _ (by omega)),ih (fun j hj => hf _ (by omega))]
   simp

theorem lane_ext (hw : 0 < w) {x y : ℕ} (h : ∀ i, lane w i x = lane w i y) : x = y := by
 suffices ∀ j, x % 2^(w*j) = y % 2^(w*j) by
  have hz : max x y < 2^(w*(max x y + 1)) :=
   lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide)
    (by have := Nat.le_mul_of_pos_left (max x y+1) hw; omega))
  simpa only [Nat.mod_eq_of_lt (show x < 2^(w*(max x y + 1)) by omega),
    Nat.mod_eq_of_lt (show y < 2^(w*(max x y + 1)) by omega)] using this (max x y+1)
 intro j
 induction j with
 | zero => simp [Nat.mod_one]
 | succ j ih =>
  have hj := h j
  simp only [lane,Nat.shiftRight_eq_div_pow] at hj
  rw [Nat.mul_succ,pow_add]
  have hx := Nat.mod_add_div (x % (2^(w*j)*2^w)) (2^(w*j))
  have hy := Nat.mod_add_div (y % (2^(w*j)*2^w)) (2^(w*j))
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at hx hy
  rw [ih,hj] at hx
  exact hx.symm.trans hy
theorem lane_and (a b i : ℕ) : lane w i (a &&& b) = (lane w i a &&& lane w i b) := by
 rw [lane,lane,lane,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem pack_shiftMask {l r : ℕ} (hw : 0 < w) (hlr : l+r ≤ w)
    (hf : ∀ i, i < n → f i < 2^(l+r)) :
    ((pack w n f >>> l) &&& (rep w n*(2^r-1))) = pack w n (fun i => f i / 2^l) := by
 have hp : 2^(l+r) ≤ 2^w := Nat.pow_le_pow_right (by decide) hlr
 have hr : 2^r ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
 have ht : ∀ i, i<n → f i / 2^l < 2^r := by
  intro i hi
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,← pow_add]
  exact hf i hi
 apply lane_ext hw
 intro i
 rw [lane_and,const_eq hw,lane_eq (fun _ _ => show 2^r-1 < 2^w by
          have : 0<2^r := by positivity
          omega),
     lane_eq (fun j hj => lt_of_lt_of_le (ht j hj) hr)]
 split
 next hi =>
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have h := lane_eq (fun j hj => lt_of_lt_of_le (hf j hj) hp) i
  rw [if_pos hi] at h
  simp only [lane,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul] at h ⊢
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show r ≤ w by omega)), Nat.mul_comm (2^l),
    ← Nat.div_div_eq_div_mul,← Nat.mod_mul_right_div_self,← pow_add,
    ← Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hlr),h,Nat.mod_eq_of_lt (hf i hi)]
 next => simp

theorem pack_bit {a b : ℕ → ℕ} {r : ℕ} (hw : 0 < w) (hr : r < w)
   (ha : ∀ i, i<n → a i < 2^w) (hb : ∀ i, i<n → b i < 2^w)
   (he : (pack w n a &&& (rep w n*2^r)) = (pack w n b &&& (rep w n*2^r)))
   (i : ℕ) (hi : i<n) : a i &&& 2^r = b i &&& 2^r := by
 rw [const_eq hw] at he
 have d := congrArg (lane w i) he
 rw [lane_and,lane_and,lane_eq ha,lane_eq hb,lane_eq (fun _ _ => show 2^r < 2^w from Nat.pow_lt_pow_right (by decide) hr),if_pos hi,if_pos hi,if_pos hi] at d
 exact d

end Dig19
namespace Dig19
def reciprocal (r d : ℕ) := (2^(r+r)+(d-1))/d

theorem reciprocal_ok {r d x : ℕ} (hd : 0<d) (hd' : d ≤ 2^r) (hx : x < 2^r) :
    (x * reciprocal r d) / 2^(r+r) = x / d := by
 let R := 2^(r+r)
 have pos : 0<R := by unfold R; positivity
 let c := reciprocal r d
 have h := Nat.mod_add_div (R+(d-1)) d
 have h' := Nat.mod_lt (R+(d-1)) hd
 have h1 : R ≤ d*c := by change R ≤ d*((R+(d-1))/d); omega
 have h2 : d*c ≤ R+(d-1) := Nat.mul_div_le _ _
 have h3 : x*(d-1)<R := by
  have := Nat.mul_lt_mul_of_pos_right hx (show 0<2^r by positivity)
  unfold R
  rw [pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) this
 change x*c/R = x/d
 apply Nat.le_antisymm
 · apply Nat.le_of_lt_succ
   rw [Nat.div_lt_iff_lt_mul pos]
   apply Nat.lt_of_mul_lt_mul_left (a:=d)
   have hmod := Nat.mod_add_div x d
   have hlt := Nat.mod_lt x hd
   have hu : x+1 ≤ d*(x/d+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
   calc
    d*(x*c) = x*(d*c) := by ring
    _ ≤ x*(R+(d-1)) := Nat.mul_le_mul_left _ h2
    _ < (x+1)*R := by rw [Nat.mul_add,Nat.add_mul x 1,one_mul]; omega
    _ ≤ d*(x/d+1)*R := Nat.mul_le_mul_right _ hu
    _ = _ := by simp only [Nat.succ_eq_add_one]; ring
 · rw [Nat.le_div_iff_mul_le pos]
   calc
    x/d*R ≤ x/d*(d*c) := Nat.mul_le_mul_left _ h1
    _ = x/d*d*c := by ring
    _ ≤ x*c := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

def divP (w n r v d : ℕ) :=
  ((v*reciprocal r d) >>> (r+r)) &&& (rep w n*(2^r-1))
def modP (w n r v d : ℕ) := v - divP w n r v d*d

variable {w n r d : ℕ} {f : ℕ → ℕ}
theorem divP_ok (hw : 0 < w) (hr : r+r+r ≤ w) (hd : 0<d) (hd' : d ≤ 2^r)
    (hf : ∀ i, i<n → f i < 2^r) : divP w n r (pack w n f) d = pack w n (fun i => f i / d) := by
 unfold divP
 rw [pack_mul]
 have hcr : reciprocal r d ≤ 2^(r+r) := by
  rw [reciprocal,Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul hd]
  nlinarith [show 0 < 2^(r+r) by positivity, Nat.sub_add_cancel hd]
 have hlim : ∀ i, i<n → f i*reciprocal r d < 2^(r+r+r) := by
  intro i hi
  rw [pow_add (2:ℕ) (r+r),Nat.mul_comm (2^(r+r))]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hcr)
   (Nat.mul_lt_mul_of_pos_right (hf i hi) (by positivity))
 rw [pack_shiftMask hw hr hlim]
 exact pack_congr fun i hi => reciprocal_ok hd hd' (hf i hi)

theorem modP_ok (hw : 0 < w) (hr : r+r+r ≤ w) (hd : 0<d) (hd' : d ≤ 2^r)
    (hf : ∀ i, i<n → f i < 2^r) : modP w n r (pack w n f) d = pack w n (fun i => f i % d) := by
 unfold modP
 rw [divP_ok hw hr hd hd' hf,pack_mul,pack_sub (fun i _ => Nat.div_mul_le_self _ _)]
 apply pack_congr
 intro i _
 have := Nat.mod_add_div (f i) d
 rw [Nat.mul_comm d] at this
 omega
end Dig19
namespace Dig19
def ds (m : ℕ) := (Nat.digits 10 m).sum

theorem ds_co (x : ℕ) : ds x = x%10 + ds (x/10) := by
 by_cases h : x=0
 · simp [h]
 · unfold ds
   rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<x),List.sum_cons]

def qs : ℕ → ℕ → ℕ
 | 0,_ => 0
 | t+1,x => x/10^(t+1)+qs t x

theorem qs_rec (t x : ℕ) : qs (t+1) x = x/10 + qs t (x/10) := by
 induction t with
 | zero => simp [qs]
 | succ t ih =>
  rw [show qs (t+2) x = x/10^(t+2)+qs (t+1) x by rfl, ih, show qs (t+1) (x/10) = x/10/10^(t+1)+qs t (x/10) by rfl,Nat.div_div_eq_div_mul,← pow_succ']
  exact (add_left_comm _ _ _)

theorem ds_qs (t x : ℕ) (hx : x < 10^t) : ds x + 9*qs t x = x ∧ ds x ≤ 9*t := by
 induction t generalizing x with
 | zero =>
  have : x=0 := by simp at hx; omega
  simp [this,ds,qs]
 | succ t ih =>
  rw [pow_succ] at hx
  have h := ih (x/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
  rw [ds_co,qs_rec]
  omega

def qsP : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0,_,_,_ => 0
 | t+1,w,n,v => divP w n 140 v (10^(t+1)) + qsP t w n v
def eqTest (w n s v : ℕ) :=
 let d := v-9*qsP 42 w n v
 let a := d + rep w n * (512-s)
 ((a &&& (rep w n * 512)) == ((a- rep w n) &&& (rep w n * 512)))

variable {w n s : ℕ} {f : ℕ → ℕ}
theorem pack_zero : pack w n (fun _ => 0) = 0 := by
 induction n with
 | zero => rfl
 | succ n ih => rw [pack,ih]; simp

theorem qsP_ok (hw : 420 ≤ w) (t : ℕ) (ht : t≤42)
    (hf : ∀ i, i<n → f i < 10^42) :
    qsP t w n (pack w n f) = pack w n (fun i => qs t (f i)) := by
 have hu : 10^42 ≤ (2:ℕ)^140 := by decide
 induction t with
 | zero => simp only [qsP,qs,pack_zero]
 | succ t ih =>
  rw [qsP,divP_ok (by omega) (by omega) (by positivity)
    (le_trans (Nat.pow_le_pow_right (by decide) ht) hu)
    (fun i hi => lt_of_lt_of_le (hf i hi) hu),ih (by omega),pack_add]
  exact pack_congr fun _ _ => rfl

theorem eqTest_ok (hw : 420 ≤ w) (hs : s<155)
    (hf : ∀ i, i<n → f i < 10^42)
    (h : eqTest w n s (pack w n f) = true) (i : ℕ) (hi : i<n) : ds (f i) ≠ s := by
 have hd := fun j hj => ds_qs 42 (f j) (hf j hj)
 have ht : pack w n f - 9 * qsP 42 w n (pack w n f) = pack w n (fun j => ds (f j)) := by
  rw [qsP_ok hw _ le_rfl hf,pack_mul',pack_sub (fun j hj => by have := hd j hj; omega)]
  apply pack_congr
  intro j hj
  have := hd j hj
  omega
 have hw' : 0<w := by omega
 have hb : 1024≤ 2^w := le_trans (show 1024 ≤ (2:ℕ)^10 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
 simp only [eqTest,ht,beq_iff_eq] at h
 have ht' := const_eq (n:=n) hw' (512-s)
 rw [ht',pack_add] at h
 set a : ℕ → ℕ := fun j => ds (f j) + (512-s)
 have hx : ∀ j, j<n → 1 ≤ a j := by intros; unfold a; omega
 have hy : ∀ j, j<n → a j < 2^w := by intro j hj; unfold a; have := hd j hj; omega
 have hz : pack w n a - rep w n = pack w n (fun j => a j-1) := by
  rw [rep_eq hw',pack_sub hx]
 rw [hz] at h
 have bits := pack_bit (r:=9) hw' (by omega) hy (fun j hj => by have := hy j hj; exact show a j-1<2^w by omega) h i hi
 intro he
 have ha : a i = 512 := by unfold a; omega
 rw [ha] at bits
 exact (by decide : ¬ ((512:ℕ) &&& 2^9) = ((512-1) &&& 2^9)) bits

end Dig19
namespace Dig19
def freq (l t:Nat) := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1) (fun _ ih => fun r => Nat.rec 1 (fun i v => ih (i+1)+v) r) l t
def sparse (l t : Nat) := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a ih => fun r => Nat.rec 0 (fun i v => ih (i+1) + ((v + rep 480 (freq (a+1) i)*10^a) <<< (480 * (freq a (i+1))))) r) l t

theorem pack_append (n l : ℕ) (f g : ℕ → ℕ) (w : ℕ) :
    pack w n f + (pack w l g <<< (w*n)) =
    pack w (n+l) (fun i => if i<n then f i else g (i-n)) := by
 induction n generalizing f with
 | zero =>
  simp only [pack,zero_add,Nat.mul_zero,Nat.shiftLeft_zero,Nat.not_lt_zero,if_false,Nat.sub_zero]
 | succ n ih =>
  rw [pack,Nat.succ_add,pack]
  have ha := ih (fun i => f (i+1))
  simp only [Nat.succ_pos,if_true,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
  rw [←ha]
  simp only [Nat.shiftLeft_eq,Nat.mul_succ,pow_add]
  ring

def lim : ℕ → ℕ → ℕ
 | 0,_ => 0
 | l+1,t => t*10^l

def span (l t x : ℕ) := x < 10^l ∧ ds x ≤ t

theorem ds_add (l b x : ℕ) (hx : x < 10^l) :
   ds (x+10^l*b) = ds x + ds b := by
 induction l generalizing x with
 | zero =>
  have : x=0 := by simp at hx; omega
  simp [this,ds]
 | succ l ih =>
  rw [pow_succ] at hx
  rw [pow_succ',Nat.mul_assoc,ds_co,Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by decide),ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx),← add_assoc, ← ds_co]

theorem span_split (l t x : ℕ) (hx : span (l+1) (t+1) x) :
    span l (t+1) x ∨ ∃ y, span (l+1) t y ∧ x=y+10^l := by
 obtain ⟨h1,h2⟩:=hx
 by_cases h : x < 10^l
 · exact Or.inl ⟨h,h2⟩
 let k:=x/10^l
 let r:=x%10^l
 have hr : r<10^l := Nat.mod_lt _ (by positivity)
 have hk : k<10 := by rw [pow_succ'] at h1; exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1
 have hx' : x=r+10^l*k := (Nat.mod_add_div x _).symm
 have hp : 0<k := (Nat.div_pos (by omega) (by positivity))
 have hd : ∀ b, b<10 → ds b=b := by
  intro b hb
  rw [ds_co,Nat.mod_eq_of_lt hb,Nat.div_eq_of_lt hb]
  simp [ds]
 rw [hx',ds_add _ _ _ hr,hd _ hk] at h2
 have hx'' : x = r+10^l*(k-1) + 10^l := by
  calc
   x = r+10^l*((k-1)+1) := by rw [Nat.sub_add_cancel hp]; exact hx'
   _ = _ := by ring
 right
 refine ⟨_,⟨by omega,?_⟩,hx''⟩
 rw [ds_add _ _ _ hr,hd (k-1) (by omega)]
 omega

theorem ds_zero (x : ℕ) (h : ds x = 0) : 0=x := by
 induction x using Nat.strong_induction_on with
 | h x ih =>
  by_cases hz : x=0
  · exact hz.symm
  rw [ds_co] at h
  have hq := ih (x/10) (by omega) (by omega)
  omega

theorem sparse_ok (l t : ℕ) :
   ∃ f, sparse l t = pack 480 (freq l t) f ∧ (∀ i, i<freq l t → f i ≤ lim l t) ∧
   (∀ x, span l t x → ∃ i, i<freq l t ∧ f i=x) := by
 induction l generalizing t with
 | zero =>
  refine ⟨fun _ => 0,by rfl,fun _ _ => by rfl,fun x hx => ⟨0,by exact Nat.zero_lt_one,?_⟩⟩
  have := hx.1
  simp at this
  exact this.symm
 | succ l ih =>
  induction t with
  | zero =>
   refine ⟨fun _ => 0,by rfl,fun _ _ => by simp [lim],fun x hx => ⟨0,by exact Nat.zero_lt_one,?_⟩⟩
   exact ds_zero x (by have := hx.2; omega)

  | succ t jh =>
   obtain ⟨f,hf,bf,ef⟩:=ih (t+1)
   obtain ⟨g,hg,bg,eg⟩:=jh
   refine ⟨fun i => if i<freq l (t+1) then f i else g (i-freq l (t+1))+10^l, ?_,?_,?_⟩
   · change sparse l (t+1) + ((sparse (l+1) t + rep 480 (freq (l+1) t)*10^l) <<< (480 * freq l (t+1))) = _
     rw [hf,hg,const_eq (by decide),pack_add,pack_append]; rfl
   · intro i hi
     change i<freq l (t+1)+freq (l+1) t at hi
     rw [lim]
     dsimp only
     split
     next h =>
      refine (bf i h).trans ?_
      cases l with
      | zero => simp [lim]
      | succ l => rw [lim]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
     next h =>
      have h' := bg (i-freq l (t+1)) (by omega)
      rw [lim] at h'
      rw [Nat.succ_mul]
      omega
   · intro x hx
     change ∃ i, i<freq l (t+1)+freq (l+1) t ∧ _
     rcases span_split _ _ _ hx with h|⟨y,hy,rfl⟩
     · obtain ⟨i,hi,hi'⟩ := ef x h
       exact ⟨i,by omega,by simp [hi,hi']⟩
     · obtain ⟨i,hi,hi'⟩ := eg y hy
       refine ⟨freq l (t+1)+i,by omega,?_⟩
       simp [hi']
end Dig19
namespace Dig19

def inter (f g : ℕ → ℕ) (i : ℕ) := if i%2=0 then f (i/2) else g (i/2)

theorem pack_inter (w n : ℕ) (f g : ℕ → ℕ) :
    pack w (n*2) (inter f g) = pack (w+w) n f + pack (w+w) n g * 2^w := by
 induction n generalizing f g with
 | zero => simp [pack]
 | succ n ih =>
  have he : (fun i => inter f g (i+1+1)) = inter (fun i => f (i+1)) (fun i => g (i+1)) := by
    funext i
    simp only [inter,show (i+1+1)%2=i%2 by omega,show (i+1+1)/2=i/2+1 by omega]
  rw [Nat.succ_mul,pack,pack,he,ih,pack,pack]
  rw [show inter f g 0=f 0 by rfl, show inter f g (0+1)=g 0 by rfl, pow_add]
  ring

def halve (w r t : ℕ) (f : ℕ → ℕ → ℕ) (n v : ℕ) :=
 let q := divP (w+w) n r v (10^t)
 let y := f (n*2) (v-q*10^t+q*2^w)
 y - ((y >>> w) &&& (rep (w+w) n*(2^w-1)))*(2^w-1)

def PackedDS (w t : ℕ) (F : ℕ → ℕ → ℕ) :=
  ∀ {n} {f : ℕ → ℕ}, (∀ i, i<n → f i<10^t) →
  F n (pack w n f) = pack w n (fun i => ds (f i))

theorem halve_ok {w r t a : ℕ} {F : ℕ → ℕ → ℕ}
  (hw : 0<w) (hr : r+r+r ≤ w+w) (ht : 10^t≤2^r)
  (ha : 10^a≤2^r) (hb : a≤t+t) (hc : 9*t<2^w)
  (h : PackedDS w t F) : PackedDS (w+w) a (halve w r t F) := by
 intro n f hf
 let lo := fun i => f i%10^t
 let hi := fun i => f i/10^t
 have hlo : ∀ i,i<n → lo i<10^t := fun i _ => Nat.mod_lt _ (by positivity)
 have hhi : ∀ i,i<n → hi i<10^t := by
  intro i hi'
  rw [show hi i=f i/10^t by rfl,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
  exact lt_of_lt_of_le (hf i hi') (Nat.pow_le_pow_right (by decide) hb)
 have hh : ∀ i,i<n*2 → inter lo hi i<10^t := by
  intro i hi'
  unfold inter
  split
  · exact hlo _ (by omega)
  · exact hhi _ (by omega)
 have hp : ∀ i,i<n → ds (hi i)<2^w :=
  fun i hi' => lt_of_le_of_lt (ds_qs t _ (hhi i hi')).2 hc
 have hq : ∀ i,i<n → ds (lo i)<2^w :=
  fun i hi' => lt_of_le_of_lt (ds_qs t _ (hlo i hi')).2 hc
 let zz := fun i => ds (lo i) + 2^w*ds (hi i)
 have hzz : ∀ i,i<n → zz i<2^(w+w) := by
  intro i hi'
  unfold zz
  rw [pow_add]
  have := Nat.mul_le_mul_left (2^w) (hp i hi')
  rw [Nat.mul_succ] at this
  have := hq i hi'
  omega
 have hhalf : pack (w+w) n f - pack (w+w) n hi*10^t = pack (w+w) n lo := by
  rw [pack_mul,pack_sub (fun j _ => Nat.div_mul_le_self _ _)]
  apply pack_congr
  intro i _
  have := Nat.mod_add_div (f i) (10^t)
  rw [Nat.mul_comm (10^t)] at this
  unfold lo
  omega
 have hs : F (n*2) (pack w (n*2) (inter lo hi))=pack (w+w) n zz := by
   rw [h hh]
   have he : (fun i => ds (inter lo hi i))=inter (fun i => ds (lo i)) (fun i => ds (hi i)) := by
    funext i
    unfold inter;split <;> rfl
   rw [he,pack_inter,pack_mul,pack_add]
   exact pack_congr fun i _ => by unfold zz;rw [Nat.mul_comm]
 simp only [halve]
 rw [divP_ok (by omega) hr (by positivity) ht (fun i hi' => lt_of_lt_of_le (hf i hi') ha),
     hhalf,← pack_inter,hs,pack_shiftMask (by omega) le_rfl hzz,pack_mul]
 have he : ∀ i,i<n → zz i / 2^w * (2^w-1) + ds (f i)=zz i := by
  intro i hi'
  have hd:=ds_add t (hi i) (lo i) (hlo i hi')
  rw [show lo i+10^t*hi i = f i from Nat.mod_add_div _ _] at hd
  unfold zz
  rw [hd,pack_high (hq i hi')]
  have hu : 2^w-1+1=2^w := Nat.sub_add_cancel (show 0<2^w by positivity)
  nlinarith
 rw [pack_sub (fun i hi' => Nat.le.intro (he i hi'))]
 exact pack_congr fun i hi' => by have := he i hi'; omega
end Dig19
namespace Dig19

def threeDS (n v : ℕ) :=
  v-9*(divP 30 n 10 v 10+divP 30 n 10 v 100)
theorem threeDS_ok : PackedDS 30 3 threeDS := by
 intro n f hf
 have hq : ∀ i, i<n → f i < 2^10 := fun i hi => lt_of_lt_of_le (hf _ hi) (by decide)
 have hh : ∀ i,i<n → 9*(f i/10+f i/100) + ds (f i)=f i := by
  intro i hi
  have := (ds_qs 3 (f i) (hf i hi)).1
  change ds (f i) + 9*(f i/(10^3) + (f i/100+(f i/10+0))) = f i at this
  rw [Nat.div_eq_of_lt (hf i hi)] at this
  omega
 unfold threeDS
 rw [divP_ok (by decide) (by decide) (by decide) (by decide) hq,
    divP_ok (by decide) (by decide) (by decide) (by decide) hq, pack_add,pack_mul',
    pack_sub (fun i hi => Nat.le.intro (hh i hi))]
 exact pack_congr fun i hi => by have := hh i hi; omega

def fastDS := halve 240 140 21 (halve 120 70 11 (halve 60 37 6 (halve 30 20 3 threeDS)))
theorem fastDS_ok : PackedDS 480 42 fastDS := by
 exact halve_ok (w:=240) (r:=140) (t:=21) (a:=42) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  (halve_ok (w:=120) (r:=70) (t:=11) (a:=21) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
   (halve_ok (w:=60) (r:=37) (t:=6) (a:=11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (halve_ok (w:=30) (r:=20) (t:=3) (a:=6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
     threeDS_ok)))

def fastTest (n s v : ℕ) :=
 let d := fastDS n v
 let a := d + rep 480 n * (512-s)
 ((a &&& (rep 480 n * 512)) == ((a- rep 480 n) &&& (rep 480 n * 512)))

theorem fastTest_ok {n s : ℕ} {f : ℕ → ℕ} (hs : s<155)
    (hf : ∀ i, i<n → f i < 10^42)
    (h : fastTest n s (pack 480 n f) = true) (i : ℕ) (hi : i<n) : ds (f i) ≠ s := by
 have hd := fun j hj => ds_qs 42 (f j) (hf j hj)
 have ht : pack 480 n f - 9 * qsP 42 480 n (pack 480 n f) = pack 480 n (fun j => ds (f j)) := by
  rw [qsP_ok (by decide) _ le_rfl hf,pack_mul',pack_sub (fun j hj => by have := hd j hj; omega)]
  apply pack_congr
  intro j hj
  have := hd j hj
  omega
 apply eqTest_ok (by decide : 420≤480) hs hf _ i hi
 simpa only [fastTest,fastDS_ok hf, eqTest,ht] using h
end Dig19
namespace Dig19
structure Job where
 s : ℕ
 d : ℕ
 h : ℕ
 C : ℕ
 a : ℕ
 b : ℕ
 g : ℕ
 r : ℕ
 o : ℕ
 p : ℕ

def Job.idx (J : Job) (z l v : ℕ) :=
 ((((J.a*v+J.b)/J.g + z)*J.r + J.o)%J.p + J.p*l)

def Job.safe (J : Job) (z l x : ℕ) :=
 decide (0<J.g ∧ J.g ≤ 2^160 ∧ 0<J.p ∧ J.p ≤ 2^160 ∧ 0<J.C ∧ J.C ≤ 2^160 ∧
 J.a*x+J.b < 2^160 ∧ ((J.a*x+J.b)/J.g + z)*J.r + J.o < 2^160 ∧ J.p*(l+1) ≤ 2^160 ∧
 J.d+J.h*(J.C-1)<10^42 ∧ J.s<155)
def Job.test (J : Job) (z l n v : ℕ) :=
 let R := rep 480 n
 let q := divP 480 n 160 (J.a*v + R*J.b) J.g
 let y := modP 480 n 160 ((q+R*z)*J.r+R*J.o) J.p
 let k := modP 480 n 160 (y+R*(J.p*l)) J.C
 fastTest n J.s (R*J.d+J.h*k)

def Job.pass (J : Job) (z l v : ℕ) :=
 ds (J.d+J.h*(J.idx z l v % J.C)) ≠ J.s

theorem Job.test_ok (J : Job) {z l n v x : ℕ} {f : ℕ → ℕ}
    (hs : J.safe z l x = true)
    (hv : v = pack 480 n f) (hf : ∀ i,i<n → f i ≤ x)
    (ht : J.test z l n v = true) (i : ℕ) (hi : i<n) : J.pass z l (f i) := by
 unfold safe at hs
 simp only [decide_eq_true_eq] at hs
 obtain ⟨hg,hg',hp,hp',hC,hC',hx,hy,hz,hm,hs'⟩ := hs
 let q := fun i => (J.a*f i + J.b)/J.g
 have hx' : ∀ i,i<n → J.a*f i + J.b < 2^160 :=
  fun j hj => lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf _ hj)) _) hx
 have hy' : ∀ i,i<n → (q i+z)*J.r + J.o < 2^160 := by
  intro j hj
  refine lt_of_le_of_lt ?_ hy
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right
   (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hf _ hj)) _)) _)) _
 have hz' : ∀ i,i<n → ((q i+z)*J.r+J.o)%J.p+J.p*l < 2^160 := by
  intro j _
  refine lt_of_lt_of_le ?_ hz
  unfold q
  rw [Nat.mul_succ]
  have := Nat.mod_lt (((J.a*f j+J.b)/J.g + z)*J.r + J.o) hp
  omega
 have hm' : ∀ i,i<n → J.d+J.h*(J.idx z l (f i) % J.C) < 10^42 := by
  intro j _
  refine lt_of_le_of_lt ?_ hm
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ hC))) _
 have w : 0<480 := by decide
 have rw' : 160+160+160 ≤ 480 := by decide
 simp only [test,hv] at ht
 rw [pack_mul',const_eq w J.b, pack_add,divP_ok w rw' hg hg' hx',
     const_eq w z,pack_add,pack_mul,const_eq w J.o,pack_add,modP_ok w rw' hp hp' hy',
     const_eq w (J.p*l),pack_add,modP_ok w rw' hC hC' hz',
     const_eq w,pack_mul',pack_add] at ht
 exact fastTest_ok hs' hm' ht i hi

def Cover (J : Job) (z l D T b : ℕ) := ∀ x, span D T x → J.pass z l (x+b)
def chk (J : Job) (z l D T b : ℕ) :=
 J.safe z l (lim D T+b) && J.test z l (freq D T) (sparse D T + rep 480 (freq D T)*b)

theorem leaf {J : Job} {z l D T b : ℕ} (h : chk J z l D T b = true) :
    Cover J z l D T b := by
 obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
 obtain ⟨f,hf,hb,he⟩:=sparse_ok D T
 intro x hx
 obtain ⟨i,hi,hi'⟩:=he x hx
 rw [←hi']
 have hv : sparse D T + rep 480 (freq D T)*b = pack 480 (freq D T) (fun j => f j+b) := by
  rw [hf,const_eq (by decide),pack_add]
 exact J.test_ok hs hv (fun j hj => Nat.add_le_add_right (hb j hj) _) ht i hi

theorem sp {J : Job} {z l D T b : ℕ} (h1 : Cover J z l D (T+1) b)
    (h2 : Cover J z l (D+1) T (10^D+b)) : Cover J z l (D+1) (T+1) b := by
 intro x hx
 rcases span_split _ _ _ hx with h|⟨y,hy,rfl⟩
 · exact h1 x h
 · rw [Nat.add_assoc];exact h2 y hy

end Dig19

namespace Dig19

theorem lattice19 (C d h w U p jp jm A r B Y o Z H k v e ℓ : ℕ)
    (hC : 0<C) (hw : 0<w) (hU : 0<U) (hp : 0<p)
    (ha : p*h+jp=A*U+jm) (hr : (A*r)%p=1%p)
    (hy : Y+jm*(C-1)+p*d=B*U) (ho : (B*r+o)%p=0)
    (hz : (jp+jm)*(C-1)+p*(w-1)<Z*U) (hl : C≤p*H) (hk : k<C)
    (he : e<w) (hm : d+h*k=U*ℓ+v*w+e) :
    ∃ z l : ℕ, z<Z ∧ l<H ∧
      k = (((p*w*v + (Y+U-1))/U + z)*r + o)%p + p*l := by
  have hk' : k ≤ C-1 := by omega
  let T := jp*k+jm*(C-1-k)+p*e
  have hT : T < Z*U := by
    calc
      T ≤ jp*(C-1)+jm*(C-1)+p*(w-1) := by
        dsimp [T]
        exact Nat.add_le_add
          (Nat.add_le_add (Nat.mul_le_mul_left _ hk') (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
          (Nat.mul_le_mul_left _ (by omega))
      _ = (jp+jm)*(C-1)+p*(w-1) := by ring
      _ < Z*U := hz
  have hdis : jm*(C-1)=jm*k+jm*(C-1-k) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk']
  have hm' : p*d+p*h*k = U*(p*ℓ)+p*w*v+p*e := by
    calc
      p*d+p*h*k = p*(d+h*k) := by ring
      _ = p*(U*ℓ+v*w+e) := by rw [hm]
      _ = U*(p*ℓ)+p*w*v+p*e := by ring
  have hpEq : U*(A*k+B)+jm*k = (U*(p*ℓ)+(p*w*v+Y+T))+jm*k := by
    calc
      U*(A*k+B)+jm*k = (A*U+jm)*k+B*U := by ring
      _ = (p*h+jp)*k+(Y+jm*(C-1)+p*d) := by rw [ha,hy]
      _ = (p*d+p*h*k)+(Y+jp*k+jm*(C-1)) := by ring
      _ = (U*(p*ℓ)+(p*w*v+Y+T))+jm*k := by rw [hm',hdis]; dsimp [T]; ring
  have hpEq' : U*(A*k+B) = U*(p*ℓ)+(p*w*v+Y+T) := by omega
  have hpos : p*ℓ ≤ A*k+B := by
    have h1 : U*(p*ℓ) ≤ U*(A*k+B) := by omega
    exact Nat.le_of_mul_le_mul_left h1 hU
  let q := A*k+B-p*ℓ
  have HQ : q+p*ℓ=A*k+B := Nat.sub_add_cancel hpos
  have hQ : U*q = p*w*v+Y+T := by
    rw [Nat.mul_sub, hpEq']
    exact Nat.add_sub_cancel_left _ _
  let base := (p*w*v+(Y+U-1))/U
  have hbase : p*w*v+(Y+U-1)=p*w*v+Y+U-1 := by omega
  have hb₀ : base ≤ q := by
    have hh : base < q+1 := (Nat.div_lt_iff_lt_mul hU).2 (by
      rw [Nat.add_mul, Nat.one_mul, mul_comm q U,hQ,hbase]
      omega)
    omega
  have hbUpper : p*w*v+Y ≤ U*base := by
    have hh := Nat.lt_div_mul_add (a := p*w*v+(Y+U-1)) hU
    change p*w*v+(Y+U-1) < base*U+U at hh
    rw [hbase,mul_comm base U] at hh
    omega
  have hqtop : q < base+Z := by
    by_contra! hh
    have hv := Nat.mul_le_mul_left U hh
    rw [hQ, Nat.mul_add, mul_comm U Z] at hv
    omega
  have hres : (q*r+o)%p=k%p := by
    have hcalc : (q*r+o)+p*(ℓ*r) = (A*r)*k+(B*r+o) := by
      calc
        _ = (q+p*ℓ)*r+o := by ring
        _ = _ := by rw [HQ]; ring
    calc
      (q*r+o)%p = ((q*r+o)+p*(ℓ*r))%p := (Nat.add_mul_mod_self_left ..).symm
      _ = ((A*r)*k+(B*r+o))%p := congrArg (fun n => n%p) hcalc
      _ = k%p := by
        have hh : (A*r)*k+(B*r+o) ≡ 1*k+0 [MOD p] :=
          (Nat.ModEq.mul_right k hr).add (show (B*r+o) ≡ 0 [MOD p] by simpa [Nat.ModEq] using ho)
        simpa [Nat.ModEq] using hh
  refine ⟨q-base,k/p,by omega,(Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using hk.trans_le hl),?_⟩
  rw [Nat.add_sub_of_le hb₀,hres,Nat.mod_add_div]

end Dig19

namespace Dig19

private def lowTest (T i z : ℕ) : Bool :=
  decide (¬10 ∣ z ∧ 2^(min i 19) ∣ z ∧ (Nat.digits 10 z).sum ≤ T)

private def lowTrail (T : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | i+1 => (lowTrail T i).flatMap fun x =>
      ((List.range 10).map fun d => x+10^i*d).filter (lowTest T (i+1))

private theorem digits_sum_mod_le (i m : ℕ) :
    (Nat.digits 10 (m%10^i)).sum ≤ (Nat.digits 10 m).sum := by
  rw [Nat.self_mod_pow_eq_ofDigits_take i m (by decide : 2 ≤ 10)]
  rw [Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 10) (l := ((Nat.digits 10 m).take i).length)
    (L := (Nat.digits 10 m).take i) ⟨rfl,fun x hx => Nat.digits_lt_base (by decide)
      (List.mem_of_mem_take hx)⟩]
  calc
    _ ≤ ((Nat.digits 10 m).take i).sum+((Nat.digits 10 m).drop i).sum := Nat.le_add_right _ _
    _ = _ := by rw [← List.sum_append, List.take_append_drop]

private theorem lowTrail_complete (T i m : ℕ) (h2 : 2^19 ∣ m) (h10 : ¬10 ∣ m)
    (hT : (Nat.digits 10 (m%10^i)).sum ≤ T) :
    m%10^i ∈ lowTrail T i := by
  induction i with
  | zero => simp [lowTrail,Nat.mod_one]
  | succ i ih =>
    let x := m%10^i
    let d := m/10^i%10
    let z := m%10^(i+1)
    have hx : x = z%10^i := by
      dsimp [x,z]
      rw [pow_succ,Nat.mod_mul_right_mod]
    have hd : d = z/10^i := by
      dsimp [d,z]
      rw [pow_succ,Nat.mod_mul_right_div_self]
    have he : x+10^i*d=z := by rw [hx,hd,Nat.mod_add_div]
    have hxT : (Nat.digits 10 x).sum ≤ T := by
      rw [hx]
      exact (digits_sum_mod_le i z).trans hT
    have hz10 : ¬10 ∣ z := by
      intro h
      have hpow : 10 ∣ 10^(i+1) := dvd_pow_self _ (by omega)
      have hmod := Nat.mod_mod_of_dvd m hpow
      exact h10 (Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.mod_eq_zero_of_dvd h)))
    have hz2 : 2^(min (i+1) 19) ∣ z := by
      let k := min (i+1) 19
      have ha : 2^k ∣ m := (Nat.pow_dvd_pow _ (min_le_right ..)).trans h2
      have hb : 2^k ∣ 10^(i+1) :=
        (pow_dvd_pow_of_dvd (by decide : (2:ℕ) ∣ 10) k).trans
          (Nat.pow_dvd_pow _ (min_le_left ..))
      have hmod := Nat.mod_mod_of_dvd m hb
      exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd ha))
    change z ∈ _
    rw [lowTrail,List.mem_flatMap]
    refine ⟨x,ih hxT,List.mem_filter.2 ⟨?_,?_⟩⟩
    · apply List.mem_map.2
      exact ⟨d,List.mem_range.2 (Nat.mod_lt _ (by decide)),he⟩
    · simpa only [lowTest,decide_eq_true_eq] using And.intro hz10 (And.intro hz2 hT)

private theorem lowTrail_empty : ∀ dt ∈ ([(2,2),(3,3),(5,4),(6,4),(8,5),(10,6),(14,7),(17,7),(19,10)] : List (ℕ×ℕ)),
    lowTrail dt.2 dt.1 = [] := by
  decide +kernel

theorem evenLow (D T m : ℕ)
    (hcase : (D,T) ∈ ([(2,2),(3,3),(5,4),(6,4),(8,5),(10,6),(14,7),(17,7),(19,10)] : List (ℕ×ℕ)))
    (h2 : 2^19 ∣ m) (h10 : ¬10 ∣ m) :
    T < (Nat.digits 10 (m % 10^D)).sum := by
  by_contra! hh
  have ht := lowTrail_complete T D m h2 h10 hh
  rw [lowTrail_empty (D,T) hcase] at ht
  exact List.not_mem_nil ht

end Dig19
namespace Dig19

structure Case where
 s : ℕ
 d : ℕ
 h : ℕ
 C : ℕ

def Case.atK (P : Case) (k : ℕ) := P.d + P.h*k
def Case.hit (P : Case) (k : ℕ) := k<P.C ∧ ¬ 10 ∣ P.atK k ∧ ds (P.atK k) = P.s
def Case.job (P : Case) (a b g r o p : ℕ) : Job := ⟨P.s,P.d,P.h,P.C,a,b,g,r,o,p⟩
def Lower (P : Case) (D T : ℕ) := ∀ k, P.hit k → T≤ds (P.atK k % 10^D)
def Cut (P : Case) (L D T : ℕ) := ∀ k, P.hit k → T < ds ((P.atK k / 10^L)%10^D)
def All (n : ℕ) (p : ℕ → Prop) := ∀ i,i<n → p i

theorem one {p : ℕ → Prop} (h : p 0) : All 1 p := by
 intro i hi
 rw [show i=0 by omega];exact h

theorem more {p : ℕ → Prop} {n : ℕ} (a : All n p) (h : p n) : All (n+1) p := by
 intro i hi
 rcases lt_or_eq_of_le (show i≤n by omega) with hi|rfl
 · exact a i hi
 · exact h

theorem trivialLow (P : Case) : Lower P 0 0 := fun _ _ => Nat.zero_le _

theorem evenLow' {P : Case} {D T : ℕ}
    (h : (D,T) ∈ ([(2,2),(3,3),(5,4),(6,4),(8,5),(10,6),(14,7),(17,7),(19,10)] : List (ℕ×ℕ)))
    (h2 : 2^19 ∣ P.d ∧ 2^19 ∣ P.h) : Lower P D (T+1) := by
 intro i hi
 exact evenLow D T (P.atK i) h (dvd_add h2.1 (dvd_mul_of_dvd_left h2.2 i)) hi.2.1

theorem nextLow {P : Case} {D T L A : ℕ} (h : Lower P L A) (c : Cut P L D T) :
    Lower P (L+D) (A+(T+1)) := by
 intro i hi
 let m:= P.atK i
 have he : m%10^(L+D) = m%10^L + 10^L*(m/10^L%10^D) := by
  rw [pow_add]
  have ha:= Nat.mod_add_div (m%(10^L*10^D)) (10^L)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at ha
  exact ha.symm
 rw [he,ds_add _ _ _ (Nat.mod_lt _ (by positivity))]
 exact Nat.add_le_add (h i hi) (c i hi)

def Target (s : ℕ) := ∀ m, m < 155^19 → ¬10 ∣ m → ds m=s →
    (∃ k : ℕ, m = (if s%9=0 then 0 else s^19) + (if s%9=0 then s^19 else 9*s^19)*k) → False
theorem endLow {P : Case} (h : Lower P 42 (P.s+1))
    (hc : P.d=(if P.s%9=0 then 0 else P.s^19) ∧ P.h=(if P.s%9=0 then P.s^19 else 9*P.s^19) ∧
      155^19 ≤ P.atK P.C) : Target P.s := by
 intro m hm ht hs hk
 obtain ⟨k,hk⟩:=hk
 rw [←hc.1,←hc.2.1] at hk
 have hC : k<P.C := by
  by_contra! hge
  have := le_trans hc.2.2 (Nat.add_le_add_left (Nat.mul_le_mul_left P.h hge) P.d)
  omega
 have ha : P.hit k := by
  unfold Case.hit Case.atK
  rw [←hk]
  exact ⟨hC,ht,hs⟩
 have h' := h k ha
 unfold Case.atK at h'
 rw [←hk] at h'
 rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hm (by decide)),hs] at h'
 omega

theorem fromSparse {P : Case} {k L D T : ℕ}
    (hD : 0<D) (hT : (if L=0 then 1 else 0) ≤ T)
    (hk : P.hit k) (hs : ds ((P.atK k / 10^L)%10^D) ≤ T) :
    ∃ x, span D (T-(if L=0 then 1 else 0)) x ∧
     (P.atK k / 10^L)%10^D=x+(if L=0 then 1 else 0) := by
 split
 next h =>
  subst L
  simp only [pow_zero,Nat.div_one] at hs ⊢
  let v:=P.atK k%10^D
  have h1 : v%10≠0 := by
   unfold v
   rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ hD.ne')]
   exact fun h => hk.2.1 (Nat.dvd_of_mod_eq_zero h)
  have h2 : v<10^D := Nat.mod_lt _ (by positivity)
  refine ⟨v-1,⟨by omega,?_⟩,by change v=v-1+1; omega⟩
  change ds v ≤ T at hs
  rw [ds_co] at hs
  rw [ds_co, show (v-1)/10=v/10 by omega]
  omega
 next =>
  simp only [Nat.sub_zero,Nat.add_zero]
  exact ⟨_,⟨Nat.mod_lt _ (by positivity),hs⟩,rfl⟩
end Dig19
namespace Dig19

theorem lat {P : Case} {L D T : ℕ} (p jp jm A r B Y o Z H : ℕ)
   (h : 0<D ∧ (if L=0 then 1 else 0)≤T ∧ 0<P.C ∧ 0<p ∧
       p*P.h+jp=A*10^(L+D)+jm ∧ (A*r)%p=1%p ∧
       Y+jm*(P.C-1)+p*P.d=B*10^(L+D) ∧ (B*r+o)%p=0 ∧
       (jp+jm)*(P.C-1)+p*(10^L-1)<Z*10^(L+D) ∧ P.C≤p*H)
   (b : All Z (fun z => All H (fun l =>
     Cover (P.job (p*10^L) (Y+10^(L+D)-1) (10^(L+D)) r o p) z l
      D (T-(if L=0 then 1 else 0)) (if L=0 then 1 else 0)))) : Cut P L D T := by
 intro k hk
 by_contra! hs
 obtain ⟨hD,hT,hC,hp,ha,hr,hy,ho,hz,hl⟩:=h
 obtain ⟨x,hx,he⟩:=fromSparse hD hT hk hs
 let m:=P.atK k
 have hm : P.d+P.h*k = 10^(L+D)*(m/10^L/10^D)+(x+(if L=0 then 1 else 0))*10^L+m%10^L := by
  rw [←he,pow_add]
  change m = 10^L*10^D*(m/10^L/10^D)+(m/10^L%10^D)*10^L+m%10^L
  rw [Nat.mul_assoc, Nat.mul_comm (m/10^L%10^D),←Nat.left_distrib,Nat.add_comm (10^D*_),Nat.mod_add_div,
      Nat.add_comm,Nat.mod_add_div]
 obtain ⟨z,l,h1,h2,h3⟩:=lattice19 P.C P.d P.h _ _ p jp jm A r B Y o Z H k _ _ _ hC
    (by positivity) (by positivity) hp ha hr hy ho hz hl hk.1 (Nat.mod_lt _ (by positivity)) hm
 have hc := b z h1 l h2 x hx
 unfold Job.pass Job.idx Case.job at hc
 dsimp only at hc
 rw [←h3,Nat.mod_eq_of_lt hk.1] at hc
 exact hc hk.2.2

theorem topBound {d h k w v e : ℕ} (hd : d<h) (hw : e<w) (he : d+h*k=v*w+e) :
   ∃ z, z<(w+(h-1))/h ∧ k=(w*v+(h-d-1))/h + z := by
 have hp : 0<h := by omega
 have hu : v*w=w*v := Nat.mul_comm ..
 have h0 : (w*v+(h-d-1))/h ≤ k := by
  rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul hp,Nat.add_mul,one_mul,Nat.mul_comm k]
  omega
 refine ⟨k-(w*v+(h-d-1))/h,?_,by omega⟩
 have hg : w*v+(h-d-1) < ((w*v+(h-d-1))/h+1)*h :=
  (Nat.div_lt_iff_lt_mul hp).mp (by omega)
 rw [Nat.add_mul,one_mul] at hg
 have hh : w+(h-1) < ((w+(h-1))/h+1)*h := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
 rw [Nat.add_mul,one_mul] at hh
 have hr : k*h < ( (w*v+(h-d-1))/h + (w+(h-1))/h )*h := by
  rw [Nat.add_mul,Nat.mul_comm k];omega
 have := Nat.lt_of_mul_lt_mul_right hr
 omega

theorem top {P : Case} {L D T Z : ℕ}
   (h : 0<D ∧ L+D=42 ∧ 0<L ∧ P.d<P.h ∧ P.C≤2^155 ∧ Z=(10^L+(P.h-1))/P.h ∧
       P.d+P.h*(P.C-1)<10^42)
   (b : All Z (fun z => Cover (P.job (10^L) (P.h-P.d-1) P.h 1 0 (2^155)) z 0 D T 0)) :
    Cut P L D T := by
 intro k hk
 by_contra! hs
 obtain ⟨hD,he,hL,hd,hC,rfl,hm⟩:=h
 let m:=P.atK k
 have hlt : m < 10^(L+D) := by
  rw [he]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left P.h (Nat.le_sub_one_of_lt hk.1)) P.d) hm
 have hv : m/10^L<10^D := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,←pow_add]
  exact hlt
 rw [Nat.mod_eq_of_lt hv] at hs
 have eq : P.d+P.h*k=m/10^L*10^L+m%10^L := by rw [Nat.mul_comm (m/10^L),Nat.add_comm _ (m%10^L),Nat.mod_add_div];rfl
 obtain ⟨z,hz,hk'⟩:=topBound hd (Nat.mod_lt _ (by positivity)) eq
 have hc:= b z hz _ ⟨hv,hs⟩
 unfold Job.pass Job.idx Case.job at hc
 simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one,←hk',Nat.mod_eq_of_lt (lt_of_lt_of_le hk.1 hC),
    Nat.mod_eq_of_lt hk.1] at hc
 exact hc hk.2.2

end Dig19
namespace Dig19
def ramp (w n : ℕ) := (rep w n - n)/((1 <<< w)-1)
theorem ramp_ok {w : ℕ} (hw : 0<w) (n : ℕ) :
    ramp w n = pack w n (fun i => n-1-i) := by
 have hp : 1<2^w := Nat.one_lt_pow (by omega) (by decide)
 have he : pack w n (fun _ => 1) = n+(2^w-1)*pack w n (fun i => n-1-i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
   have hu : pack w n (fun i => n+1-1-(i+1)) = pack w n (fun i => n-1-i) :=
    pack_congr fun _ _ => by omega
   rw [pack,pack,hu,ih]
   simp only [Nat.add_sub_cancel,Nat.sub_zero]
   have hj : (2^w-1)*n+n=2^w*n := by
    rw [← Nat.succ_mul,show Nat.succ (2^w-1)=2^w by omega]
   nlinarith
 unfold ramp
 rw [Nat.shiftLeft_eq,one_mul,rep_eq hw,he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

def NoK (P : Case) (a n : ℕ) := ∀ k, a≤k → k<a+n → ¬P.hit k
def rampTest (P : Case) (a n : ℕ) :=
  decide (0<P.C ∧ P.C≤2^160 ∧ P.d+P.h*(P.C-1)<10^42 ∧ P.s<155 ∧ n+a ≤2^160) &&
  fastTest n P.s (rep 480 n*P.d+P.h*modP 480 n 160 (ramp 480 n+rep 480 n*a) P.C)

theorem ramp_leaf {P : Case} {a n : ℕ} (h : rampTest P a n=true) : NoK P a n := by
 obtain ⟨hc,ht⟩:=Bool.and_eq_true_iff.mp h
 simp only [decide_eq_true_eq] at hc
 obtain ⟨hC,hC',hm,hs,hb⟩:=hc
 have hu : ∀ i, i<n → n-1-i+a<2^160 := fun i hi => by omega
 have hv : ∀ i, i<n → P.d+P.h*((n-1-i+a)%P.C)<10^42 :=
  fun i _ => lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (Nat.mod_lt _ hC))) _) hm
 have hw : 0<480 := by decide
 rw [ramp_ok hw,const_eq hw a,pack_add,modP_ok hw (by decide : 160+160+160≤480) hC hC' hu,
    const_eq hw,pack_mul',pack_add] at ht
 intro k h1 h2 hh
 have he := fastTest_ok hs hv ht (n-1-(k-a)) (by omega)
 rw [show n-1-(n-1-(k-a))+a=k by omega,Nat.mod_eq_of_lt hh.1] at he
 exact he hh.2.2

theorem cat {P : Case} {a n : ℕ} (t : ℕ)
   (h1 : NoK P a t) (h2 : NoK P (a+t) (n-t)) : NoK P a n := by
 intro k hka hkn
 by_cases h : k<a+t
 · exact h1 k hka h
 · exact h2 k (by omega) (by omega)

theorem topZero {P : Case} {L D : ℕ} (N : ℕ)
   (h : L+D=42 ∧ P.d+P.h*(P.C-1)<10^42 ∧ 10^L≤P.d+P.h*N)
   (b : NoK P 0 N) : Cut P L D 0 := by
 intro k hk
 by_contra! hs
 have hx := (ds_zero _ (by omega : ds ((P.atK k / 10^L)%10^D)=0)).symm
 have hv : P.atK k / 10^L <10^D := by
  rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm,← pow_add,h.1]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left P.h (Nat.le_sub_one_of_lt hk.1)) P.d) h.2.1
 rw [Nat.mod_eq_of_lt hv] at hx
 have hlt : P.atK k < 10^L := by
  have : P.atK k/10^L<1 := by omega
  simpa using (Nat.div_lt_iff_lt_mul (by positivity)).mp this
 apply b k (by omega) _ hk
 by_contra! hge
 exact (not_le_of_gt hlt) (le_trans h.2.2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _))

theorem endAP {P : Case} (h : NoK P 0 P.C)
    (hc : P.d=(if P.s%9=0 then 0 else P.s^19) ∧ P.h=(if P.s%9=0 then P.s^19 else 9*P.s^19) ∧
      155^19 ≤ P.atK P.C) : Target P.s :=
 endLow (P:=P) (fun k hk => False.elim (h k (Nat.zero_le _) (by simpa using hk.1) hk)) hc
end Dig19

namespace A352742Envelope

def ds (m : ℕ) : ℕ := (Nat.digits 10 m).sum
def cand (m : ℕ) : Prop := 1 < m ∧ ¬ 10 ∣ m ∧ ds m ^ 19 ∣ m

theorem ds_step (m : ℕ) : ds m = m%10 + ds (m/10) := by
  by_cases hm : m = 0
  · simp [hm,ds]
  · unfold ds
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hm,List.sum_cons]

theorem ds_positive {m : ℕ} (hm : 0 < m) : 0 < ds m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [ds_step]
    by_cases hz : m/10=0
    · have hm' : m < 10 := by omega
      rw [Nat.mod_eq_of_lt hm']
      omega
    · apply Nat.add_pos_right
      exact ih (m/10) (Nat.div_lt_self hm (by decide)) (Nat.pos_of_ne_zero hz)

theorem ds_one_no_ten {m : ℕ} (hm : ¬ 10 ∣ m) (hs : ds m = 1) : m = 1 := by
  have hd : m%10 ≠ 0 := fun h => hm (Nat.dvd_of_mod_eq_zero h)
  have hr := ds_step m
  have hq : m/10 = 0 := by
    by_contra! h
    have hp := ds_positive (Nat.pos_of_ne_zero h)
    omega
  omega

private theorem digit_components (m : ℕ) :
    m%10+(m/10)%10+(m/100)%10+(m/1000)%10+(m/10000)%10 ≤ ds m := by
  have h := ds_step m
  have h1 := ds_step (m/10)
  have h2 := ds_step (m/100)
  have h3 := ds_step (m/1000)
  have h4 := ds_step (m/10000)
  simp only [Nat.div_div_eq_div_mul] at h1 h2 h3
  norm_num at h1 h2 h3
  omega

private theorem small_residues : ∀ a b c d e : Fin 5,
    0 < a.val → a.val+b.val+c.val+d.val+e.val ≤ 4 →
    (a.val+10*b.val+100*c.val+1000*d.val+10000*e.val)%32 ≠ 0 := by
  decide +kernel

theorem small_even_excluded {m : ℕ} (hm : ¬ 10 ∣ m) (hs : ds m ≤ 4) (h32 : 32 ∣ m) : False := by
  let a := m%10
  let b := (m/10)%10
  let c := (m/100)%10
  let d := (m/1000)%10
  let e := (m/10000)%10
  have hsmall : a+b+c+d+e≤4 := (digit_components m).trans hs
  have h0 : 0<a := by
    by_contra! h
    exact hm (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero h))
  have hz : (a+10*b+100*c+1000*d+10000*e)%32=0 := by
    have hr : m%32=0 := Nat.mod_eq_zero_of_dvd h32
    have p0 := Nat.mod_add_div m 10
    have p1 := Nat.mod_add_div (m/10) 10
    have p2 := Nat.mod_add_div (m/100) 10
    have p3 := Nat.mod_add_div (m/1000) 10
    have p4 := Nat.mod_add_div (m/10000) 10
    simp only [Nat.div_div_eq_div_mul] at p1 p2 p3 p4
    norm_num at p1 p2 p3 p4
    dsimp [a,b,c,d,e]
    omega
  exact small_residues ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ h0 hsmall hz

theorem case_exclusions {m : ℕ} (h : cand m) (hn : ¬5 ∣ m) :
    7 ≤ ds m ∧ ¬ 5 ∣ ds m ∧ (3 ∣ ds m → 9 ∣ ds m) := by
  obtain ⟨h1,h10,hd⟩ := h
  have hs := ds_positive (by omega : 0 < m)
  have h5 : ¬ 5 ∣ ds m := by
    intro hh
    exact hn ((hh.trans (dvd_pow_self (ds m) (by decide : 19 ≠ 0))).trans hd)
  have h9 : 3 ∣ ds m → 9 ∣ ds m := by
    intro hh
    have hd' : 9 ∣ (ds m)^19 := by
      have hf : 3^2 ∣ (ds m)^2 := pow_dvd_pow_of_dvd hh 2
      exact hf.trans (pow_dvd_pow (ds m) (by decide : 2 ≤ 19))
    have hr := Nat.modEq_digits_sum 9 10 (by decide) m
    change m%9 = ds m%9 at hr
    exact Nat.dvd_of_mod_eq_zero (hr.symm.trans (Nat.mod_eq_zero_of_dvd (hd'.trans hd)))
  refine ⟨?_, h5, h9⟩
  by_contra! hlt
  have hc : ds m = 1 ∨ ds m = 2 ∨ ds m = 3 ∨ ds m = 4 ∨ ds m = 5 ∨ ds m = 6 := by omega
  rcases hc with e|e|e|e|e|e
  · have he := ds_one_no_ten h10 e
    omega
  · rw [e] at hd
    exact small_even_excluded h10 (by omega) ((by decide : 32 ∣ (2:ℕ)^19).trans hd)
  · have hz := h9 (by rw [e])
    rw [e] at hz
    exact (by decide : ¬9 ∣ (3:ℕ)) hz
  · rw [e] at hd
    exact small_even_excluded h10 (by omega) ((by decide : 32 ∣ (4:ℕ)^19).trans hd)
  · exact h5 (by rw [e])
  · have hz := h9 (by rw [e]; decide)
    rw [e] at hz
    exact (by decide : ¬9 ∣ (6:ℕ)) hz


def cap : ℕ := 155^19

theorem cap_candidate : cand cap := by
  unfold cand cap ds
  decide +kernel

theorem cap_five : 5 ∣ cap := by
  unfold cap
  decide +kernel

private theorem putMod9 : ∀ a b : Fin 9, a.val≠0 → a.val≠3 → a.val≠6 →
    (a.val^19*b.val)%9=a.val → b.val=1 := by
  decide +kernel

theorem mod9_representation (m s : ℕ) (hd : ds m = s) (hv : s^19 ∣ m)
    (h39 : 3 ∣ s → 9 ∣ s) :
    ∃ k : ℕ, m = (if s%9=0 then 0 else s^19) + (if s%9=0 then s^19 else 9*s^19)*k := by
  obtain ⟨k,hk⟩ := hv
  by_cases h0 : s%9=0
  · exact ⟨k,by simpa [h0] using hk⟩
  · have hs3 : s%9 ≠ 3 := by
      intro z
      have h := h39 (by omega)
      exact h0 (Nat.mod_eq_zero_of_dvd h)
    have hs6 : s%9 ≠ 6 := by
      intro z
      have h := h39 (by omega)
      exact h0 (Nat.mod_eq_zero_of_dvd h)
    have he : s ≡ s%9 [MOD 9] := by simp [Nat.ModEq]
    have ht : k ≡ k%9 [MOD 9] := by simp [Nat.ModEq]
    have hx := (he.pow 19).mul ht
    have hm := Nat.modEq_digits_sum 9 10 (by decide) m
    change m ≡ ds m [MOD 9] at hm
    rw [hd, hk] at hm
    have hm' : ((s%9)^19*(k%9))%9 = s%9 := hx.symm.trans hm
    have check := putMod9 ⟨s%9,by omega⟩ ⟨k%9,by omega⟩ h0 hs3 hs6 hm'
    change k%9=1 at check
    have heq : k=1+9*(k/9) := by omega
    refine ⟨k/9,?_⟩
    simp only [h0, if_false]
    calc
      m = s^19*k := hk
      _ = s^19*(1+9*(k/9)) := congrArg (fun x => s^19*x) heq
      _ = _ := by ring

theorem counterexample_of_cert
    (noHit : ∀ (m s : ℕ), 7 ≤ s → s < 155 → ¬5 ∣ s →
      (s%9 ≠ 3 ∧ s%9 ≠ 6) → m < cap → ¬10 ∣ m → ds m = s →
      (∃ k : ℕ, m = (if s%9=0 then 0 else s^19) +
        (if s%9=0 then s^19 else 9*s^19)*k) → False) :
    5 ∣ sInf {m : ℕ | cand m} := by
  by_contra h5
  let m := sInf {m : ℕ | cand m}
  have hm : cand m := Nat.sInf_mem (s := {m : ℕ | cand m}) ⟨cap,cap_candidate⟩
  have hle : m ≤ cap := Nat.sInf_le (s := {m : ℕ | cand m}) cap_candidate
  have hlt : m < cap := by
    rcases lt_or_eq_of_le hle with h|h
    · exact h
    · have hmf : 5 ∣ m := h.symm ▸ cap_five
      exact False.elim (h5 hmf)
  let s := ds m
  have hsl : s < 155 := by
    by_contra! h
    have hpow : cap ≤ s^19 := Nat.pow_le_pow_left h 19
    exact (not_le_of_gt hlt) (hpow.trans (Nat.le_of_dvd (by unfold cand at hm; omega) hm.2.2))
  obtain ⟨hs,hn,h39⟩ := case_exclusions hm h5
  have hmod : s%9 ≠ 3 ∧ s%9 ≠ 6 := by
    constructor <;> intro z
    all_goals
      have h0 : 3 ∣ s := by omega
      have h1 := Nat.mod_eq_zero_of_dvd (h39 h0)
      omega
  exact noHit m s hs hsl hn hmod hlt hm.2.1 rfl (mod9_representation m s rfl hm.2.2 h39)

end A352742Envelope
namespace Dig19
def p7 : Case := ⟨7,11398895185373143,102590056668358287,4028997477895971325995285⟩
def j7_0 : Job := ⟨7,11398895185373143,102590056668358287,4028997477895971325995285,100000000000000000000000,99999999999999999999999,100000000000000000000000,76025624069995302746223,11111111111111111111111,100000000000000000000000⟩

def x7_0_0_0 : PLift (Cover j7_0 0 0 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_1 : PLift (Cover j7_0 0 1 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_2 : PLift (Cover j7_0 0 2 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_3 : PLift (Cover j7_0 0 3 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_4 : PLift (Cover j7_0 0 4 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_5 : PLift (Cover j7_0 0 5 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_6 : PLift (Cover j7_0 0 6 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_7 : PLift (Cover j7_0 0 7 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_8 : PLift (Cover j7_0 0 8 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_9 : PLift (Cover j7_0 0 9 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_10 : PLift (Cover j7_0 0 10 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_11 : PLift (Cover j7_0 0 11 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_12 : PLift (Cover j7_0 0 12 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_13 : PLift (Cover j7_0 0 13 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_14 : PLift (Cover j7_0 0 14 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_15 : PLift (Cover j7_0 0 15 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_16 : PLift (Cover j7_0 0 16 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_17 : PLift (Cover j7_0 0 17 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_18 : PLift (Cover j7_0 0 18 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_19 : PLift (Cover j7_0 0 19 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_20 : PLift (Cover j7_0 0 20 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_21 : PLift (Cover j7_0 0 21 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_22 : PLift (Cover j7_0 0 22 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_23 : PLift (Cover j7_0 0 23 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_24 : PLift (Cover j7_0 0 24 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_25 : PLift (Cover j7_0 0 25 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_26 : PLift (Cover j7_0 0 26 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_27 : PLift (Cover j7_0 0 27 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_28 : PLift (Cover j7_0 0 28 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_29 : PLift (Cover j7_0 0 29 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_30 : PLift (Cover j7_0 0 30 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_31 : PLift (Cover j7_0 0 31 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_32 : PLift (Cover j7_0 0 32 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_33 : PLift (Cover j7_0 0 33 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_34 : PLift (Cover j7_0 0 34 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_35 : PLift (Cover j7_0 0 35 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_36 : PLift (Cover j7_0 0 36 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_37 : PLift (Cover j7_0 0 37 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_38 : PLift (Cover j7_0 0 38 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_39 : PLift (Cover j7_0 0 39 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x7_0_0_40 : PLift (Cover j7_0 0 40 23 5 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩
theorem c7_0 : Cut p7 0 23 6 := lat 100000000000000000000000 0 0 102590056668358287 76025624069995302746223 11398895185373143 0 11111111111111111111111 1 41 (by decide +kernel) (one (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (one x7_0_0_0.down) x7_0_0_1.down) x7_0_0_2.down) x7_0_0_3.down) x7_0_0_4.down) x7_0_0_5.down) x7_0_0_6.down) x7_0_0_7.down) x7_0_0_8.down) x7_0_0_9.down) x7_0_0_10.down) x7_0_0_11.down) x7_0_0_12.down) x7_0_0_13.down) x7_0_0_14.down) x7_0_0_15.down) x7_0_0_16.down) x7_0_0_17.down) x7_0_0_18.down) x7_0_0_19.down) x7_0_0_20.down) x7_0_0_21.down) x7_0_0_22.down) x7_0_0_23.down) x7_0_0_24.down) x7_0_0_25.down) x7_0_0_26.down) x7_0_0_27.down) x7_0_0_28.down) x7_0_0_29.down) x7_0_0_30.down) x7_0_0_31.down) x7_0_0_32.down) x7_0_0_33.down) x7_0_0_34.down) x7_0_0_35.down) x7_0_0_36.down) x7_0_0_37.down) x7_0_0_38.down) x7_0_0_39.down) x7_0_0_40.down))
def u7_tx0 : PLift (NoK p7 0 243688) := ⟨(cat 121844 (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u7_tx1 : PLift (NoK p7 243688 243689) := ⟨(cat 121844 (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15231 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u7_tx2 : PLift (NoK p7 0 487377) := ⟨(cat 243688 u7_tx0.down u7_tx1.down)⟩
def u7_tx3 : PLift (NoK p7 487377 243688) := ⟨(cat 121844 (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u7_tx4 : PLift (NoK p7 731065 243689) := ⟨(cat 121844 (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 60922 (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 30461 (cat 15230 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 15231 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u7_tx5 : PLift (NoK p7 487377 487377) := ⟨(cat 243688 u7_tx3.down u7_tx4.down)⟩
def u7_tx6 : PLift (NoK p7 0 974754) := ⟨(cat 487377 u7_tx2.down u7_tx5.down)⟩
theorem c7_23 : Cut p7 23 19 0 := topZero 974754 (by decide +kernel) u7_tx6.down
theorem t7 : Target 7 := endLow (P:=p7) (nextLow (nextLow (trivialLow p7) c7_0) c7_23) (by decide +kernel)
def p8 : Case := ⟨8,144115188075855872,1297036692682702848,318676473769686522429514⟩
def j8_17 : Job := ⟨8,144115188075855872,1297036692682702848,318676473769686522429514,100000000000000000,1152921504606846975,1297036692682702848,1,0,45671926166590716193865151022383844364247891968⟩

def x8_17_0_0 : PLift (Cover j8_17 0 0 25 0 0) := ⟨(leaf (by decide +kernel))⟩

theorem c8_17 : Cut p8 17 25 0 := topZero 0 (by decide +kernel) (ramp_leaf (by decide +kernel))
theorem t8 : Target 8 := endLow (P:=p8) (nextLow (evenLow' (P:=p8) (D:=17) (T:=7) (by decide) (by decide +kernel)) c8_17) (by decide +kernel)
def p9 : Case := ⟨9,0,1350851717672992089,305981088942937961946508⟩
def j9_0 : Job := ⟨9,0,1350851717672992089,305981088942937961946508,1000000000000000000000000,999999999999999999999999,1000000000000000000000000,611866200216902464600809,0,1000000000000000000000000⟩
def x9_0_0_0x0 : PLift (Cover j9_0 0 0 15 7 1) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x1 : PLift (Cover j9_0 0 0 16 7 1) := ⟨(sp x9_0_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x9_0_0_0x2 : PLift (Cover j9_0 0 0 17 7 1) := ⟨(sp x9_0_0_0x1.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x9_0_0_0x3 : PLift (Cover j9_0 0 0 18 7 1) := ⟨(sp x9_0_0_0x2.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x9_0_0_0x4 : PLift (Cover j9_0 0 0 19 6 1000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x5 : PLift (Cover j9_0 0 0 19 7 1) := ⟨(sp x9_0_0_0x3.down x9_0_0_0x4.down)⟩
def x9_0_0_0x6 : PLift (Cover j9_0 0 0 19 6 10000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x7 : PLift (Cover j9_0 0 0 20 6 10000000000000000001) := ⟨(sp x9_0_0_0x6.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x8 : PLift (Cover j9_0 0 0 20 7 1) := ⟨(sp x9_0_0_0x5.down x9_0_0_0x7.down)⟩
def x9_0_0_0x9 : PLift (Cover j9_0 0 0 19 6 100000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x10 : PLift (Cover j9_0 0 0 20 6 100000000000000000001) := ⟨(sp x9_0_0_0x9.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x11 : PLift (Cover j9_0 0 0 21 6 100000000000000000001) := ⟨(sp x9_0_0_0x10.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x12 : PLift (Cover j9_0 0 0 21 7 1) := ⟨(sp x9_0_0_0x8.down x9_0_0_0x11.down)⟩
def x9_0_0_0x13 : PLift (Cover j9_0 0 0 19 6 1000000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x14 : PLift (Cover j9_0 0 0 20 6 1000000000000000000001) := ⟨(sp x9_0_0_0x13.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x15 : PLift (Cover j9_0 0 0 21 6 1000000000000000000001) := ⟨(sp x9_0_0_0x14.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x16 : PLift (Cover j9_0 0 0 22 6 1000000000000000000001) := ⟨(sp x9_0_0_0x15.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x17 : PLift (Cover j9_0 0 0 22 7 1) := ⟨(sp x9_0_0_0x12.down x9_0_0_0x16.down)⟩
def x9_0_0_0x18 : PLift (Cover j9_0 0 0 19 6 10000000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x19 : PLift (Cover j9_0 0 0 20 6 10000000000000000000001) := ⟨(sp x9_0_0_0x18.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x20 : PLift (Cover j9_0 0 0 21 6 10000000000000000000001) := ⟨(sp x9_0_0_0x19.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x21 : PLift (Cover j9_0 0 0 22 6 10000000000000000000001) := ⟨(sp x9_0_0_0x20.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x22 : PLift (Cover j9_0 0 0 23 6 10000000000000000000001) := ⟨(sp x9_0_0_0x21.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x23 : PLift (Cover j9_0 0 0 23 7 1) := ⟨(sp x9_0_0_0x17.down x9_0_0_0x22.down)⟩
def x9_0_0_0x24 : PLift (Cover j9_0 0 0 19 6 100000000000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x25 : PLift (Cover j9_0 0 0 20 6 100000000000000000000001) := ⟨(sp x9_0_0_0x24.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x26 : PLift (Cover j9_0 0 0 21 6 100000000000000000000001) := ⟨(sp x9_0_0_0x25.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x27 : PLift (Cover j9_0 0 0 22 6 100000000000000000000001) := ⟨(sp x9_0_0_0x26.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x28 : PLift (Cover j9_0 0 0 23 6 100000000000000000000001) := ⟨(sp x9_0_0_0x27.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x9_0_0_0x29 : PLift (Cover j9_0 0 0 24 6 100000000000000000000001) := ⟨(sp x9_0_0_0x28.down (sp (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x9_0_0_0 : PLift (Cover j9_0 0 0 24 7 1) := ⟨(sp x9_0_0_0x23.down x9_0_0_0x29.down)⟩
theorem c9_0 : Cut p9 0 24 8 := lat 1000000000000000000000000 0 0 1350851717672992089 611866200216902464600809 0 0 0 1 1 (by decide +kernel) (one (one x9_0_0_0.down))
def u9_tx0 : PLift (NoK p9 0 185068) := ⟨(cat 92534 (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u9_tx1 : PLift (NoK p9 185068 185069) := ⟨(cat 92534 (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23134 (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u9_tx2 : PLift (NoK p9 0 370137) := ⟨(cat 185068 u9_tx0.down u9_tx1.down)⟩
def u9_tx3 : PLift (NoK p9 370137 185068) := ⟨(cat 92534 (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u9_tx4 : PLift (NoK p9 555205 185069) := ⟨(cat 92534 (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 46267 (cat 23133 (cat 11566 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 23134 (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 11567 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
def u9_tx5 : PLift (NoK p9 370137 370137) := ⟨(cat 185068 u9_tx3.down u9_tx4.down)⟩
def u9_tx6 : PLift (NoK p9 0 740274) := ⟨(cat 370137 u9_tx2.down u9_tx5.down)⟩
theorem c9_24 : Cut p9 24 18 0 := topZero 740274 (by decide +kernel) u9_tx6.down
theorem t9 : Target 9 := endLow (P:=p9) (nextLow (nextLow (trivialLow p9) c9_0) c9_24) (by decide +kernel)
def p11 : Case := ⟨11,61159090448414546291,550431814035730916619,750928759992039523087⟩
def j11_0 : Job := ⟨11,61159090448414546291,550431814035730916619,750928759992039523087,1000000000000000000000,999999999999999999999,1000000000000000000000,795018826869644770979,111111111111111111111,1000000000000000000000⟩

def x11_0_0_0 : PLift (Cover j11_0 0 0 21 5 1) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩
def j11_21 : Job := ⟨11,61159090448414546291,550431814035730916619,750928759992039523087,1000000000000000000000,489272723587316370327,550431814035730916619,1,0,45671926166590716193865151022383844364247891968⟩

def x11_21_0_0 : PLift (Cover j11_21 0 0 21 4 0) := ⟨(leaf (by decide +kernel))⟩

def x11_21_1_0 : PLift (Cover j11_21 1 0 21 4 0) := ⟨(leaf (by decide +kernel))⟩
theorem c11_0 : Cut p11 0 21 6 := lat 1000000000000000000000 0 0 550431814035730916619 795018826869644770979 61159090448414546291 0 111111111111111111111 1 1 (by decide +kernel) (one (one x11_0_0_0.down))
theorem c11_21 : Cut p11 21 21 4 := top (Z:=2) (by decide +kernel) (more (one x11_21_0_0.down) x11_21_1_0.down)
theorem t11 : Target 11 := endLow (P:=p11) (nextLow (nextLow (trivialLow p11) c11_0) c11_21) (by decide +kernel)
def p13 : Case := ⟨13,1461920290375446110677,13157282613379014996093,31414927513506438394⟩
def j13_0 : Job := ⟨13,1461920290375446110677,13157282613379014996093,31414927513506438394,41737563123640223957,179696183597604672717,100000000000000000000,25212689370920671871,27635984863830663197,41737563123640223957⟩
def x13_0_0_0x0 : PLift (Cover j13_0 0 0 19 6 1) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x13_0_0_0 : PLift (Cover j13_0 0 0 20 6 1) := ⟨(sp x13_0_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def j13_20 : Job := ⟨13,1461920290375446110677,13157282613379014996093,31414927513506438394,100000000000000000000,11695362323003568885415,13157282613379014996093,1,0,45671926166590716193865151022383844364247891968⟩

def x13_20_0_0 : PLift (Cover j13_20 0 0 22 5 0) := ⟨(sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩
theorem c13_0 : Cut p13 0 20 7 := lat 41737563123640223957 0 1 5491529136114806502611 25212689370920671871 610169904012756278069 79696183597604672718 27635984863830663197 1 1 (by decide +kernel) (one (one x13_0_0_0.down))
theorem c13_20 : Cut p13 20 22 5 := top (Z:=1) (by decide +kernel) (one x13_20_0_0.down)
theorem t13 : Target 13 := endLow (P:=p13) (nextLow (nextLow (trivialLow p13) c13_0) c13_20) (by decide +kernel)
def p14 : Case := ⟨14,5976303958948914397184,53786735630540229574656,7684702831069891598⟩
def j14_19 : Job := ⟨14,5976303958948914397184,53786735630540229574656,7684702831069891598,10000000000000000000,47810431671591315177471,53786735630540229574656,1,0,45671926166590716193865151022383844364247891968⟩

def x14_19_0_0 : PLift (Cover j14_19 0 0 23 3 0) := ⟨(leaf (by decide +kernel))⟩
theorem c14_19 : Cut p14 19 23 3 := top (Z:=1) (by decide +kernel) (one x14_19_0_0.down)
theorem t14 : Target 14 := endLow (P:=p14) (nextLow (evenLow' (P:=p14) (D:=19) (T:=10) (by decide) (by decide +kernel)) c14_19) (by decide +kernel)
def p16 : Case := ⟨16,75557863725914323419136,680020773533228910772224,607827136554120107⟩
def j16_19 : Job := ⟨16,75557863725914323419136,680020773533228910772224,607827136554120107,10000000000000000000,604462909807314587353087,680020773533228910772224,1,0,45671926166590716193865151022383844364247891968⟩

def x16_19_0_0 : PLift (Cover j16_19 0 0 23 5 0) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩
theorem c16_19 : Cut p16 19 23 5 := top (Z:=1) (by decide +kernel) (one x16_19_0_0.down)
theorem t16 : Target 16 := endLow (P:=p16) (nextLow (evenLow' (P:=p16) (D:=19) (T:=10) (by decide) (by decide +kernel)) c16_19) (by decide +kernel)
def p17 : Case := ⟨17,239072435685151324847153,2151651921166361923624377,192101276004699078⟩
def j17_0 : Job := ⟨17,239072435685151324847153,2151651921166361923624377,192101276004699078,318613501856589687,1888888888888888888,1000000000000000000,44159494430230939,66951616680880172,318613501856589687⟩
def x17_0_0_0x0 : PLift (Cover j17_0 0 0 13 8 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x1 : PLift (Cover j17_0 0 0 14 8 1) := ⟨(sp x17_0_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x2 : PLift (Cover j17_0 0 0 15 7 100000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_0_0_0x3 : PLift (Cover j17_0 0 0 15 8 1) := ⟨(sp x17_0_0_0x1.down x17_0_0_0x2.down)⟩
def x17_0_0_0x4 : PLift (Cover j17_0 0 0 15 7 1000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_0_0_0x5 : PLift (Cover j17_0 0 0 16 7 1000000000000001) := ⟨(sp x17_0_0_0x4.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x6 : PLift (Cover j17_0 0 0 16 8 1) := ⟨(sp x17_0_0_0x3.down x17_0_0_0x5.down)⟩
def x17_0_0_0x7 : PLift (Cover j17_0 0 0 15 7 10000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_0_0_0x8 : PLift (Cover j17_0 0 0 16 7 10000000000000001) := ⟨(sp x17_0_0_0x7.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x9 : PLift (Cover j17_0 0 0 17 7 10000000000000001) := ⟨(sp x17_0_0_0x8.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x10 : PLift (Cover j17_0 0 0 17 8 1) := ⟨(sp x17_0_0_0x6.down x17_0_0_0x9.down)⟩
def x17_0_0_0x11 : PLift (Cover j17_0 0 0 15 7 100000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_0_0_0x12 : PLift (Cover j17_0 0 0 16 7 100000000000000001) := ⟨(sp x17_0_0_0x11.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x13 : PLift (Cover j17_0 0 0 17 7 100000000000000001) := ⟨(sp x17_0_0_0x12.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_0_0_0x14 : PLift (Cover j17_0 0 0 18 7 100000000000000001) := ⟨(sp x17_0_0_0x13.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_0_0_0 : PLift (Cover j17_0 0 0 18 8 1) := ⟨(sp x17_0_0_0x10.down x17_0_0_0x14.down)⟩
def j17_18 : Job := ⟨17,239072435685151324847153,2151651921166361923624377,192101276004699078,1000000000000000000,1912579485481210598777223,2151651921166361923624377,1,0,45671926166590716193865151022383844364247891968⟩
def x17_18_0_0x0 : PLift (Cover j17_18 0 0 15 7 0) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x1 : PLift (Cover j17_18 0 0 16 7 0) := ⟨(sp x17_18_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x17_18_0_0x2 : PLift (Cover j17_18 0 0 17 7 0) := ⟨(sp x17_18_0_0x1.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_18_0_0x3 : PLift (Cover j17_18 0 0 18 7 0) := ⟨(sp x17_18_0_0x2.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x17_18_0_0x4 : PLift (Cover j17_18 0 0 19 6 1000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x5 : PLift (Cover j17_18 0 0 19 7 0) := ⟨(sp x17_18_0_0x3.down x17_18_0_0x4.down)⟩
def x17_18_0_0x6 : PLift (Cover j17_18 0 0 19 6 10000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x7 : PLift (Cover j17_18 0 0 20 6 10000000000000000000) := ⟨(sp x17_18_0_0x6.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x8 : PLift (Cover j17_18 0 0 20 7 0) := ⟨(sp x17_18_0_0x5.down x17_18_0_0x7.down)⟩
def x17_18_0_0x9 : PLift (Cover j17_18 0 0 19 6 100000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x10 : PLift (Cover j17_18 0 0 20 6 100000000000000000000) := ⟨(sp x17_18_0_0x9.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x11 : PLift (Cover j17_18 0 0 21 6 100000000000000000000) := ⟨(sp x17_18_0_0x10.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x12 : PLift (Cover j17_18 0 0 21 7 0) := ⟨(sp x17_18_0_0x8.down x17_18_0_0x11.down)⟩
def x17_18_0_0x13 : PLift (Cover j17_18 0 0 19 6 1000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x14 : PLift (Cover j17_18 0 0 20 6 1000000000000000000000) := ⟨(sp x17_18_0_0x13.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x15 : PLift (Cover j17_18 0 0 21 6 1000000000000000000000) := ⟨(sp x17_18_0_0x14.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x16 : PLift (Cover j17_18 0 0 22 6 1000000000000000000000) := ⟨(sp x17_18_0_0x15.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x17 : PLift (Cover j17_18 0 0 22 7 0) := ⟨(sp x17_18_0_0x12.down x17_18_0_0x16.down)⟩
def x17_18_0_0x18 : PLift (Cover j17_18 0 0 19 6 10000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x19 : PLift (Cover j17_18 0 0 20 6 10000000000000000000000) := ⟨(sp x17_18_0_0x18.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x20 : PLift (Cover j17_18 0 0 21 6 10000000000000000000000) := ⟨(sp x17_18_0_0x19.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x21 : PLift (Cover j17_18 0 0 22 6 10000000000000000000000) := ⟨(sp x17_18_0_0x20.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x22 : PLift (Cover j17_18 0 0 23 6 10000000000000000000000) := ⟨(sp x17_18_0_0x21.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x23 : PLift (Cover j17_18 0 0 23 7 0) := ⟨(sp x17_18_0_0x17.down x17_18_0_0x22.down)⟩
def x17_18_0_0x24 : PLift (Cover j17_18 0 0 19 6 100000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x25 : PLift (Cover j17_18 0 0 20 6 100000000000000000000000) := ⟨(sp x17_18_0_0x24.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x26 : PLift (Cover j17_18 0 0 21 6 100000000000000000000000) := ⟨(sp x17_18_0_0x25.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x27 : PLift (Cover j17_18 0 0 22 6 100000000000000000000000) := ⟨(sp x17_18_0_0x26.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x28 : PLift (Cover j17_18 0 0 23 6 100000000000000000000000) := ⟨(sp x17_18_0_0x27.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x17_18_0_0x29 : PLift (Cover j17_18 0 0 24 6 100000000000000000000000) := ⟨(sp x17_18_0_0x28.down (sp (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x17_18_0_0 : PLift (Cover j17_18 0 0 24 7 0) := ⟨(sp x17_18_0_0x23.down x17_18_0_0x29.down)⟩
theorem c17_0 : Cut p17 0 18 9 := lat 318613501856589687 1 0 685545353379273421603900 44159494430230939 76171705931030380178212 888888888888888889 66951616680880172 1 1 (by decide +kernel) (one (one x17_0_0_0.down))
theorem c17_18 : Cut p17 18 24 7 := top (Z:=1) (by decide +kernel) (one x17_18_0_0.down)
theorem t17 : Target 17 := endLow (P:=p17) (nextLow (nextLow (trivialLow p17) c17_0) c17_18) (by decide +kernel)
def p18 : Case := ⟨18,0,708235345355337676357632,583612611661792683⟩
def j18_5 : Job := ⟨18,0,708235345355337676357632,583612611661792683,190734863281250000000000,999999999999999999999999,1000000000000000000000000,202902449339600809,0,1907348632812500000⟩

def x18_5_0_0 : PLift (Cover j18_5 0 0 19 6 0) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def j18_24 : Job := ⟨18,0,708235345355337676357632,583612611661792683,1000000000000000000000000,708235345355337676357631,708235345355337676357632,1,0,45671926166590716193865151022383844364247891968⟩

def x18_24_0_0 : PLift (Cover j18_24 0 0 18 6 0) := ⟨(sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x18_24_1_0 : PLift (Cover j18_24 1 0 18 6 0) := ⟨(sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
theorem c18_5 : Cut p18 5 19 6 := lat 1907348632812500000 0 0 1350851717672992089 202902449339600809 0 0 0 1 1 (by decide +kernel) (one (one x18_5_0_0.down))
theorem c18_24 : Cut p18 24 18 6 := top (Z:=2) (by decide +kernel) (more (one x18_24_0_0.down) x18_24_1_0.down)
theorem t18 : Target 18 := endLow (P:=p18) (nextLow (nextLow (evenLow' (P:=p18) (D:=5) (T:=4) (by decide) (by decide +kernel)) c18_5) c18_24) (by decide +kernel)
def p19 : Case := ⟨19,1978419655660313589123979,17805776900942822302115811,23213538048549518⟩
def j19_0 : Job := ⟨19,1978419655660313589123979,17805776900942822302115811,23213538048549518,44498771222009291,187897573062561593,100000000000000000,33496313666027873,22113568667092529,44498771222009291⟩
def x19_0_0_0x0 : PLift (Cover j19_0 0 0 10 10 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x1 : PLift (Cover j19_0 0 0 11 9 10000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x2 : PLift (Cover j19_0 0 0 11 10 1) := ⟨(sp x19_0_0_0x0.down x19_0_0_0x1.down)⟩
def x19_0_0_0x3 : PLift (Cover j19_0 0 0 11 9 100000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x4 : PLift (Cover j19_0 0 0 12 9 100000000001) := ⟨(sp x19_0_0_0x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x5 : PLift (Cover j19_0 0 0 12 10 1) := ⟨(sp x19_0_0_0x2.down x19_0_0_0x4.down)⟩
def x19_0_0_0x6 : PLift (Cover j19_0 0 0 11 9 1000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x7 : PLift (Cover j19_0 0 0 12 9 1000000000001) := ⟨(sp x19_0_0_0x6.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x8 : PLift (Cover j19_0 0 0 13 8 2000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x9 : PLift (Cover j19_0 0 0 13 9 1000000000001) := ⟨(sp x19_0_0_0x7.down x19_0_0_0x8.down)⟩
def x19_0_0_0x10 : PLift (Cover j19_0 0 0 13 10 1) := ⟨(sp x19_0_0_0x5.down x19_0_0_0x9.down)⟩
def x19_0_0_0x11 : PLift (Cover j19_0 0 0 11 9 10000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x12 : PLift (Cover j19_0 0 0 12 9 10000000000001) := ⟨(sp x19_0_0_0x11.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x13 : PLift (Cover j19_0 0 0 13 8 11000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x14 : PLift (Cover j19_0 0 0 13 9 10000000000001) := ⟨(sp x19_0_0_0x12.down x19_0_0_0x13.down)⟩
def x19_0_0_0x15 : PLift (Cover j19_0 0 0 13 8 20000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x16 : PLift (Cover j19_0 0 0 14 8 20000000000001) := ⟨(sp x19_0_0_0x15.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x17 : PLift (Cover j19_0 0 0 14 9 10000000000001) := ⟨(sp x19_0_0_0x14.down x19_0_0_0x16.down)⟩
def x19_0_0_0x18 : PLift (Cover j19_0 0 0 14 10 1) := ⟨(sp x19_0_0_0x10.down x19_0_0_0x17.down)⟩
def x19_0_0_0x19 : PLift (Cover j19_0 0 0 11 9 100000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x20 : PLift (Cover j19_0 0 0 12 9 100000000000001) := ⟨(sp x19_0_0_0x19.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x21 : PLift (Cover j19_0 0 0 13 8 101000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x22 : PLift (Cover j19_0 0 0 13 9 100000000000001) := ⟨(sp x19_0_0_0x20.down x19_0_0_0x21.down)⟩
def x19_0_0_0x23 : PLift (Cover j19_0 0 0 13 8 110000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x24 : PLift (Cover j19_0 0 0 14 8 110000000000001) := ⟨(sp x19_0_0_0x23.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x25 : PLift (Cover j19_0 0 0 14 9 100000000000001) := ⟨(sp x19_0_0_0x22.down x19_0_0_0x24.down)⟩
def x19_0_0_0x26 : PLift (Cover j19_0 0 0 13 8 200000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x27 : PLift (Cover j19_0 0 0 14 8 200000000000001) := ⟨(sp x19_0_0_0x26.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x28 : PLift (Cover j19_0 0 0 15 7 300000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x29 : PLift (Cover j19_0 0 0 15 8 200000000000001) := ⟨(sp x19_0_0_0x27.down x19_0_0_0x28.down)⟩
def x19_0_0_0x30 : PLift (Cover j19_0 0 0 15 9 100000000000001) := ⟨(sp x19_0_0_0x25.down x19_0_0_0x29.down)⟩
def x19_0_0_0x31 : PLift (Cover j19_0 0 0 15 10 1) := ⟨(sp x19_0_0_0x18.down x19_0_0_0x30.down)⟩
def x19_0_0_0x32 : PLift (Cover j19_0 0 0 11 9 1000000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x33 : PLift (Cover j19_0 0 0 12 9 1000000000000001) := ⟨(sp x19_0_0_0x32.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x34 : PLift (Cover j19_0 0 0 13 8 1001000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x35 : PLift (Cover j19_0 0 0 13 9 1000000000000001) := ⟨(sp x19_0_0_0x33.down x19_0_0_0x34.down)⟩
def x19_0_0_0x36 : PLift (Cover j19_0 0 0 13 8 1010000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x37 : PLift (Cover j19_0 0 0 14 8 1010000000000001) := ⟨(sp x19_0_0_0x36.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x38 : PLift (Cover j19_0 0 0 14 9 1000000000000001) := ⟨(sp x19_0_0_0x35.down x19_0_0_0x37.down)⟩
def x19_0_0_0x39 : PLift (Cover j19_0 0 0 13 8 1100000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x40 : PLift (Cover j19_0 0 0 14 8 1100000000000001) := ⟨(sp x19_0_0_0x39.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x41 : PLift (Cover j19_0 0 0 15 7 1200000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x42 : PLift (Cover j19_0 0 0 15 8 1100000000000001) := ⟨(sp x19_0_0_0x40.down x19_0_0_0x41.down)⟩
def x19_0_0_0x43 : PLift (Cover j19_0 0 0 15 9 1000000000000001) := ⟨(sp x19_0_0_0x38.down x19_0_0_0x42.down)⟩
def x19_0_0_0x44 : PLift (Cover j19_0 0 0 13 8 2000000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x45 : PLift (Cover j19_0 0 0 14 8 2000000000000001) := ⟨(sp x19_0_0_0x44.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x46 : PLift (Cover j19_0 0 0 15 7 2100000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x47 : PLift (Cover j19_0 0 0 15 8 2000000000000001) := ⟨(sp x19_0_0_0x45.down x19_0_0_0x46.down)⟩
def x19_0_0_0x48 : PLift (Cover j19_0 0 0 15 7 3000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x49 : PLift (Cover j19_0 0 0 16 7 3000000000000001) := ⟨(sp x19_0_0_0x48.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x50 : PLift (Cover j19_0 0 0 16 8 2000000000000001) := ⟨(sp x19_0_0_0x47.down x19_0_0_0x49.down)⟩
def x19_0_0_0x51 : PLift (Cover j19_0 0 0 16 9 1000000000000001) := ⟨(sp x19_0_0_0x43.down x19_0_0_0x50.down)⟩
def x19_0_0_0x52 : PLift (Cover j19_0 0 0 16 10 1) := ⟨(sp x19_0_0_0x31.down x19_0_0_0x51.down)⟩
def x19_0_0_0x53 : PLift (Cover j19_0 0 0 11 9 10000000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x54 : PLift (Cover j19_0 0 0 12 9 10000000000000001) := ⟨(sp x19_0_0_0x53.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x19_0_0_0x55 : PLift (Cover j19_0 0 0 13 8 10001000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x56 : PLift (Cover j19_0 0 0 13 9 10000000000000001) := ⟨(sp x19_0_0_0x54.down x19_0_0_0x55.down)⟩
def x19_0_0_0x57 : PLift (Cover j19_0 0 0 13 8 10010000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x58 : PLift (Cover j19_0 0 0 14 8 10010000000000001) := ⟨(sp x19_0_0_0x57.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x59 : PLift (Cover j19_0 0 0 14 9 10000000000000001) := ⟨(sp x19_0_0_0x56.down x19_0_0_0x58.down)⟩
def x19_0_0_0x60 : PLift (Cover j19_0 0 0 13 8 10100000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x61 : PLift (Cover j19_0 0 0 14 8 10100000000000001) := ⟨(sp x19_0_0_0x60.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x62 : PLift (Cover j19_0 0 0 15 7 10200000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x63 : PLift (Cover j19_0 0 0 15 8 10100000000000001) := ⟨(sp x19_0_0_0x61.down x19_0_0_0x62.down)⟩
def x19_0_0_0x64 : PLift (Cover j19_0 0 0 15 9 10000000000000001) := ⟨(sp x19_0_0_0x59.down x19_0_0_0x63.down)⟩
def x19_0_0_0x65 : PLift (Cover j19_0 0 0 13 8 11000000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x66 : PLift (Cover j19_0 0 0 14 8 11000000000000001) := ⟨(sp x19_0_0_0x65.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x67 : PLift (Cover j19_0 0 0 15 7 11100000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x68 : PLift (Cover j19_0 0 0 15 8 11000000000000001) := ⟨(sp x19_0_0_0x66.down x19_0_0_0x67.down)⟩
def x19_0_0_0x69 : PLift (Cover j19_0 0 0 15 7 12000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x70 : PLift (Cover j19_0 0 0 16 7 12000000000000001) := ⟨(sp x19_0_0_0x69.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x71 : PLift (Cover j19_0 0 0 16 8 11000000000000001) := ⟨(sp x19_0_0_0x68.down x19_0_0_0x70.down)⟩
def x19_0_0_0x72 : PLift (Cover j19_0 0 0 16 9 10000000000000001) := ⟨(sp x19_0_0_0x64.down x19_0_0_0x71.down)⟩
def x19_0_0_0x73 : PLift (Cover j19_0 0 0 13 8 20000000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x74 : PLift (Cover j19_0 0 0 14 8 20000000000000001) := ⟨(sp x19_0_0_0x73.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x75 : PLift (Cover j19_0 0 0 15 7 20100000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x76 : PLift (Cover j19_0 0 0 15 8 20000000000000001) := ⟨(sp x19_0_0_0x74.down x19_0_0_0x75.down)⟩
def x19_0_0_0x77 : PLift (Cover j19_0 0 0 15 7 21000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x78 : PLift (Cover j19_0 0 0 16 7 21000000000000001) := ⟨(sp x19_0_0_0x77.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x79 : PLift (Cover j19_0 0 0 16 8 20000000000000001) := ⟨(sp x19_0_0_0x76.down x19_0_0_0x78.down)⟩
def x19_0_0_0x80 : PLift (Cover j19_0 0 0 15 7 30000000000000001) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_0_0_0x81 : PLift (Cover j19_0 0 0 16 7 30000000000000001) := ⟨(sp x19_0_0_0x80.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x82 : PLift (Cover j19_0 0 0 17 7 30000000000000001) := ⟨(sp x19_0_0_0x81.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_0_0_0x83 : PLift (Cover j19_0 0 0 17 8 20000000000000001) := ⟨(sp x19_0_0_0x79.down x19_0_0_0x82.down)⟩
def x19_0_0_0x84 : PLift (Cover j19_0 0 0 17 9 10000000000000001) := ⟨(sp x19_0_0_0x72.down x19_0_0_0x83.down)⟩
def x19_0_0_0 : PLift (Cover j19_0 0 0 17 10 1) := ⟨(sp x19_0_0_0x52.down x19_0_0_0x84.down)⟩
def j19_17 : Job := ⟨19,1978419655660313589123979,17805776900942822302115811,23213538048549518,100000000000000000,15827357245282508712991831,17805776900942822302115811,1,0,45671926166590716193865151022383844364247891968⟩
def x19_17_0_0x0 : PLift (Cover j19_17 0 0 15 7 0) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x1 : PLift (Cover j19_17 0 0 16 7 0) := ⟨(sp x19_17_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_17_0_0x2 : PLift (Cover j19_17 0 0 17 7 0) := ⟨(sp x19_17_0_0x1.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_17_0_0x3 : PLift (Cover j19_17 0 0 18 7 0) := ⟨(sp x19_17_0_0x2.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x19_17_0_0x4 : PLift (Cover j19_17 0 0 19 6 1000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x5 : PLift (Cover j19_17 0 0 19 7 0) := ⟨(sp x19_17_0_0x3.down x19_17_0_0x4.down)⟩
def x19_17_0_0x6 : PLift (Cover j19_17 0 0 19 6 10000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x7 : PLift (Cover j19_17 0 0 20 6 10000000000000000000) := ⟨(sp x19_17_0_0x6.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x8 : PLift (Cover j19_17 0 0 20 7 0) := ⟨(sp x19_17_0_0x5.down x19_17_0_0x7.down)⟩
def x19_17_0_0x9 : PLift (Cover j19_17 0 0 19 6 100000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x10 : PLift (Cover j19_17 0 0 20 6 100000000000000000000) := ⟨(sp x19_17_0_0x9.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x11 : PLift (Cover j19_17 0 0 21 6 100000000000000000000) := ⟨(sp x19_17_0_0x10.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x12 : PLift (Cover j19_17 0 0 21 7 0) := ⟨(sp x19_17_0_0x8.down x19_17_0_0x11.down)⟩
def x19_17_0_0x13 : PLift (Cover j19_17 0 0 19 6 1000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x14 : PLift (Cover j19_17 0 0 20 6 1000000000000000000000) := ⟨(sp x19_17_0_0x13.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x15 : PLift (Cover j19_17 0 0 21 6 1000000000000000000000) := ⟨(sp x19_17_0_0x14.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x16 : PLift (Cover j19_17 0 0 22 6 1000000000000000000000) := ⟨(sp x19_17_0_0x15.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x17 : PLift (Cover j19_17 0 0 22 7 0) := ⟨(sp x19_17_0_0x12.down x19_17_0_0x16.down)⟩
def x19_17_0_0x18 : PLift (Cover j19_17 0 0 19 6 10000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x19 : PLift (Cover j19_17 0 0 20 6 10000000000000000000000) := ⟨(sp x19_17_0_0x18.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x20 : PLift (Cover j19_17 0 0 21 6 10000000000000000000000) := ⟨(sp x19_17_0_0x19.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x21 : PLift (Cover j19_17 0 0 22 6 10000000000000000000000) := ⟨(sp x19_17_0_0x20.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x22 : PLift (Cover j19_17 0 0 23 6 10000000000000000000000) := ⟨(sp x19_17_0_0x21.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x23 : PLift (Cover j19_17 0 0 23 7 0) := ⟨(sp x19_17_0_0x17.down x19_17_0_0x22.down)⟩
def x19_17_0_0x24 : PLift (Cover j19_17 0 0 19 6 100000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x25 : PLift (Cover j19_17 0 0 20 6 100000000000000000000000) := ⟨(sp x19_17_0_0x24.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x26 : PLift (Cover j19_17 0 0 21 6 100000000000000000000000) := ⟨(sp x19_17_0_0x25.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x27 : PLift (Cover j19_17 0 0 22 6 100000000000000000000000) := ⟨(sp x19_17_0_0x26.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x28 : PLift (Cover j19_17 0 0 23 6 100000000000000000000000) := ⟨(sp x19_17_0_0x27.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x29 : PLift (Cover j19_17 0 0 24 6 100000000000000000000000) := ⟨(sp x19_17_0_0x28.down (sp (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_17_0_0x30 : PLift (Cover j19_17 0 0 24 7 0) := ⟨(sp x19_17_0_0x23.down x19_17_0_0x29.down)⟩
def x19_17_0_0x31 : PLift (Cover j19_17 0 0 19 6 1000000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x32 : PLift (Cover j19_17 0 0 20 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x31.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x33 : PLift (Cover j19_17 0 0 21 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x32.down (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x34 : PLift (Cover j19_17 0 0 22 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x33.down (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x35 : PLift (Cover j19_17 0 0 23 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x34.down (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x36 : PLift (Cover j19_17 0 0 24 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x35.down (sp (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x19_17_0_0x37 : PLift (Cover j19_17 0 0 25 5 2000000000000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x19_17_0_0x38 : PLift (Cover j19_17 0 0 25 6 1000000000000000000000000) := ⟨(sp x19_17_0_0x36.down x19_17_0_0x37.down)⟩
def x19_17_0_0 : PLift (Cover j19_17 0 0 25 7 0) := ⟨(sp x19_17_0_0x30.down x19_17_0_0x38.down)⟩
theorem c19_0 : Cut p19 0 17 11 := lat 44498771222009291 0 1 7923351927451922391980375 33496313666027873 880372436383546932442265 87897573062561594 22113568667092529 1 1 (by decide +kernel) (one (one x19_0_0_0.down))
theorem c19_17 : Cut p19 17 25 7 := top (Z:=1) (by decide +kernel) (one x19_17_0_0.down)
theorem t19 : Target 19 := endLow (P:=p19) (nextLow (nextLow (trivialLow p19) c19_0) c19_17) (by decide +kernel)
def p22 : Case := ⟨22,32064977213018365645815808,288584794917165290812342272,1432282943710403⟩
def j22_10 : Job := ⟨22,32064977213018365645815808,288584794917165290812342272,1432282943710403,20794417979087930000000000,111111111111111115138400255,100000000000000000000000000,303257142267518,1352599293909471,2079441797908793⟩
def x22_10_0_0x0 : PLift (Cover j22_10 0 0 15 7 0) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x22_10_0_0 : PLift (Cover j22_10 0 0 16 7 0) := ⟨(sp x22_10_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j22_26 : Job := ⟨22,32064977213018365645815808,288584794917165290812342272,1432282943710403,100000000000000000000000000,256519817704146925166526463,288584794917165290812342272,1,0,45671926166590716193865151022383844364247891968⟩
def x22_26_0_0x0 : PLift (Cover j22_26 0 0 15 7 0) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x22_26_0_0 : PLift (Cover j22_26 0 0 16 7 0) := ⟨(sp x22_26_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c22_10 : Cut p22 10 16 7 := lat 2079441797908793 36245602304 0 6000952847916905 303257142267518 666772538657434 11111111111111115138400256 1352599293909471 1 1 (by decide +kernel) (one (one x22_10_0_0.down))
theorem c22_26 : Cut p22 26 16 7 := top (Z:=1) (by decide +kernel) (one x22_26_0_0.down)
theorem t22 : Target 22 := endLow (P:=p22) (nextLow (nextLow (evenLow' (P:=p22) (D:=10) (T:=6) (by decide) (by decide +kernel)) c22_10) c22_26) (by decide +kernel)
def p23 : Case := ⟨23,74615470927590710561908487,671539238348316395057176383,615503988405262⟩
def j23_0 : Job := ⟨23,74615470927590710561908487,671539238348316395057176383,615503988405262,100000000000000,99999999999999,100000000000000,94891397370047,11111111111111,100000000000000⟩

def x23_0_0_0 : PLift (Cover j23_0 0 0 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_1 : PLift (Cover j23_0 0 1 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_2 : PLift (Cover j23_0 0 2 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_3 : PLift (Cover j23_0 0 3 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_4 : PLift (Cover j23_0 0 4 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_5 : PLift (Cover j23_0 0 5 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_0_0_6 : PLift (Cover j23_0 0 6 14 7 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def j23_14 : Job := ⟨23,74615470927590710561908487,671539238348316395057176383,615503988405262,73025451181717900000000000000,10353030717636399838472708449,10000000000000000000000000000,167405867846325,268755604858860,730254511817179⟩

def x23_14_0_0 : PLift (Cover j23_14 0 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_1_0 : PLift (Cover j23_14 1 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_2_0 : PLift (Cover j23_14 2 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_3_0 : PLift (Cover j23_14 3 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_4_0 : PLift (Cover j23_14 4 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_5_0 : PLift (Cover j23_14 5 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_6_0 : PLift (Cover j23_14 6 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩

def x23_14_7_0 : PLift (Cover j23_14 7 0 14 7 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def j23_28 : Job := ⟨23,74615470927590710561908487,671539238348316395057176383,615503988405262,10000000000000000000000000000,596923767420725684495267895,671539238348316395057176383,1,0,45671926166590716193865151022383844364247891968⟩

def x23_28_0_0 : PLift (Cover j23_28 0 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_1_0 : PLift (Cover j23_28 1 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_2_0 : PLift (Cover j23_28 2 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_3_0 : PLift (Cover j23_28 3 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_4_0 : PLift (Cover j23_28 4 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_5_0 : PLift (Cover j23_28 5 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_6_0 : PLift (Cover j23_28 6 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_7_0 : PLift (Cover j23_28 7 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_8_0 : PLift (Cover j23_28 8 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_9_0 : PLift (Cover j23_28 9 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_10_0 : PLift (Cover j23_28 10 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_11_0 : PLift (Cover j23_28 11 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_12_0 : PLift (Cover j23_28 12 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_13_0 : PLift (Cover j23_28 13 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩

def x23_28_14_0 : PLift (Cover j23_28 14 0 14 6 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))⟩
theorem c23_0 : Cut p23 0 14 8 := lat 100000000000000 0 0 671539238348316395057176383 94891397370047 74615470927590710561908487 0 11111111111111 1 7 (by decide +kernel) (one (more (more (more (more (more (more (one x23_0_0_0.down) x23_0_0_1.down) x23_0_0_2.down) x23_0_0_3.down) x23_0_0_4.down) x23_0_0_5.down) x23_0_0_6.down))
theorem c23_14 : Cut p23 14 14 7 := lat 730254511817179 0 4842052483557 49039455866613 167405867846325 5448828429624 353030717636399838472708450 268755604858860 8 1 (by decide +kernel) (more (more (more (more (more (more (more (one (one x23_14_0_0.down)) (one x23_14_1_0.down)) (one x23_14_2_0.down)) (one x23_14_3_0.down)) (one x23_14_4_0.down)) (one x23_14_5_0.down)) (one x23_14_6_0.down)) (one x23_14_7_0.down))
theorem c23_28 : Cut p23 28 14 6 := top (Z:=15) (by decide +kernel) (more (more (more (more (more (more (more (more (more (more (more (more (more (more (one x23_28_0_0.down) x23_28_1_0.down) x23_28_2_0.down) x23_28_3_0.down) x23_28_4_0.down) x23_28_5_0.down) x23_28_6_0.down) x23_28_7_0.down) x23_28_8_0.down) x23_28_9_0.down) x23_28_10_0.down) x23_28_11_0.down) x23_28_12_0.down) x23_28_13_0.down) x23_28_14_0.down)
theorem t23 : Target 23 := endLow (P:=p23) (nextLow (nextLow (nextLow (trivialLow p23) c23_0) c23_14) c23_28) (by decide +kernel)
def p26 : Case := ⟨26,766467265200361890474622976,6898205386803257014271606784,59919219042791⟩
def j26_14 : Job := ⟨26,766467265200361890474622976,6898205386803257014271606784,59919219042791,6300488267617100000000000000,15555555555555558514875695103,10000000000000000000000000000,27983447130748,26456895600365,63004882676171⟩
def x26_14_0_0x0 : PLift (Cover j26_14 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_14_0_0x1 : PLift (Cover j26_14 0 0 12 9 0) := ⟨(sp x26_14_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x26_14_0_0x2 : PLift (Cover j26_14 0 0 13 8 1000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_14_0_0x3 : PLift (Cover j26_14 0 0 13 9 0) := ⟨(sp x26_14_0_0x1.down x26_14_0_0x2.down)⟩
def x26_14_0_0x4 : PLift (Cover j26_14 0 0 13 8 10000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_14_0_0x5 : PLift (Cover j26_14 0 0 14 8 10000000000000) := ⟨(sp x26_14_0_0x4.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_14_0_0 : PLift (Cover j26_14 0 0 14 9 0) := ⟨(sp x26_14_0_0x3.down x26_14_0_0x5.down)⟩
def j26_28 : Job := ⟨26,766467265200361890474622976,6898205386803257014271606784,59919219042791,10000000000000000000000000000,6131738121602895123796983807,6898205386803257014271606784,1,0,45671926166590716193865151022383844364247891968⟩
def x26_28_0_0x0 : PLift (Cover j26_28 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_28_0_0 : PLift (Cover j26_28 0 0 14 8 0) := ⟨(sp x26_28_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_28_1_0x0 : PLift (Cover j26_28 1 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x26_28_1_0 : PLift (Cover j26_28 1 0 14 8 0) := ⟨(sp x26_28_1_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
theorem c26_14 : Cut p26 14 14 9 := lat 63004882676171 26633881255936 0 43462062107167 27983447130748 4829118011908 5555555555555558514875695104 26456895600365 1 1 (by decide +kernel) (one (one x26_14_0_0.down))
theorem c26_28 : Cut p26 28 14 8 := top (Z:=2) (by decide +kernel) (more (one x26_28_0_0.down) x26_28_1_0.down)
theorem t26 : Target 26 := endLow (P:=p26) (nextLow (nextLow (evenLow' (P:=p26) (D:=14) (T:=7) (by decide) (by decide +kernel)) c26_14) c26_28) (by decide +kernel)
def p27 : Case := ⟨27,0,1570042899082081611640534563,263263557840156⟩
def j27_0 : Job := ⟨27,0,1570042899082081611640534563,263263557840156,100000000000000,99999999999999,100000000000000,39315394783627,0,100000000000000⟩
def x27_0_0_0x0 : PLift (Cover j27_0 0 0 13 8 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_0_0_0 : PLift (Cover j27_0 0 0 14 8 1) := ⟨(sp x27_0_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_0_0_1x0 : PLift (Cover j27_0 0 1 13 8 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_0_0_1 : PLift (Cover j27_0 0 1 14 8 1) := ⟨(sp x27_0_0_1x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_0_0_2x0 : PLift (Cover j27_0 0 2 13 8 1) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_0_0_2 : PLift (Cover j27_0 0 2 14 8 1) := ⟨(sp x27_0_0_2x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def j27_14 : Job := ⟨27,0,1570042899082081611640534563,263263557840156,31670283575260100000000000000,14770517510350014039248583734,10000000000000000000000000000,150891702083170,165811133669431,316702835752601⟩
def x27_14_0_0x0 : PLift (Cover j27_14 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_0_0 : PLift (Cover j27_14 0 0 14 8 0) := ⟨(sp x27_14_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_1_0x0 : PLift (Cover j27_14 1 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_1_0 : PLift (Cover j27_14 1 0 14 8 0) := ⟨(sp x27_14_1_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_2_0x0 : PLift (Cover j27_14 2 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_2_0 : PLift (Cover j27_14 2 0 14 8 0) := ⟨(sp x27_14_2_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_3_0x0 : PLift (Cover j27_14 3 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_14_3_0 : PLift (Cover j27_14 3 0 14 8 0) := ⟨(sp x27_14_3_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def j27_28 : Job := ⟨27,0,1570042899082081611640534563,263263557840156,10000000000000000000000000000,1570042899082081611640534562,1570042899082081611640534563,1,0,45671926166590716193865151022383844364247891968⟩
def x27_28_0_0x0 : PLift (Cover j27_28 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_0_0 : PLift (Cover j27_28 0 0 14 8 0) := ⟨(sp x27_28_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_1_0x0 : PLift (Cover j27_28 1 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_1_0 : PLift (Cover j27_28 1 0 14 8 0) := ⟨(sp x27_28_1_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_2_0x0 : PLift (Cover j27_28 2 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_2_0 : PLift (Cover j27_28 2 0 14 8 0) := ⟨(sp x27_28_2_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_3_0x0 : PLift (Cover j27_28 3 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_3_0 : PLift (Cover j27_28 3 0 14 8 0) := ⟨(sp x27_28_3_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_4_0x0 : PLift (Cover j27_28 4 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_4_0 : PLift (Cover j27_28 4 0 14 8 0) := ⟨(sp x27_28_4_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_5_0x0 : PLift (Cover j27_28 5 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_5_0 : PLift (Cover j27_28 5 0 14 8 0) := ⟨(sp x27_28_5_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_6_0x0 : PLift (Cover j27_28 6 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x27_28_6_0 : PLift (Cover j27_28 6 0 14 8 0) := ⟨(sp x27_28_6_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
theorem c27_0 : Cut p27 0 14 9 := lat 100000000000000 0 0 1570042899082081611640534563 39315394783627 0 0 0 1 3 (by decide +kernel) (one (more (more (one x27_0_0_0.down) x27_0_0_1.down) x27_0_0_2.down))
theorem c27_14 : Cut p27 14 14 8 := lat 316702835752601 0 19864057648363 49723703839253 150891702083170 1 4770517510350014039248583735 165811133669431 4 1 (by decide +kernel) (more (more (more (one (one x27_14_0_0.down)) (one x27_14_1_0.down)) (one x27_14_2_0.down)) (one x27_14_3_0.down))
theorem c27_28 : Cut p27 28 14 8 := top (Z:=7) (by decide +kernel) (more (more (more (more (more (more (one x27_28_0_0.down) x27_28_1_0.down) x27_28_2_0.down) x27_28_3_0.down) x27_28_4_0.down) x27_28_5_0.down) x27_28_6_0.down)
theorem t27 : Target 27 := endLow (P:=p27) (nextLow (nextLow (nextLow (trivialLow p27) c27_0) c27_14) c27_28) (by decide +kernel)
def p28 : Case := ⟨28,3133304450029408431470804992,28199740050264675883237244928,14657407438412⟩
def j28_5 : Job := ⟨28,3133304450029408431470804992,28199740050264675883237244928,14657407438412,76293945312500000,99999999999999999,100000000000000000,476613795124,423855251736,762939453125⟩

def x28_5_0_0 : PLift (Cover j28_5 0 0 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_1 : PLift (Cover j28_5 0 1 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_2 : PLift (Cover j28_5 0 2 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_3 : PLift (Cover j28_5 0 3 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_4 : PLift (Cover j28_5 0 4 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_5 : PLift (Cover j28_5 0 5 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_6 : PLift (Cover j28_5 0 6 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_7 : PLift (Cover j28_5 0 7 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_8 : PLift (Cover j28_5 0 8 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_9 : PLift (Cover j28_5 0 9 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_10 : PLift (Cover j28_5 0 10 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_11 : PLift (Cover j28_5 0 11 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_12 : PLift (Cover j28_5 0 12 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_13 : PLift (Cover j28_5 0 13 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_14 : PLift (Cover j28_5 0 14 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_15 : PLift (Cover j28_5 0 15 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_16 : PLift (Cover j28_5 0 16 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_17 : PLift (Cover j28_5 0 17 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_18 : PLift (Cover j28_5 0 18 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x28_5_0_19 : PLift (Cover j28_5 0 19 12 6 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j28_17 : Job := ⟨28,3133304450029408431470804992,28199740050264675883237244928,14657407438412,1472103857704900000000000000000,177777777777777850381754171391,100000000000000000000000000000,12206401187690,320158127607,14721038577049⟩

def x28_17_0_0 : PLift (Cover j28_17 0 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_1_0 : PLift (Cover j28_17 1 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_2_0 : PLift (Cover j28_17 2 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_3_0 : PLift (Cover j28_17 3 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_4_0 : PLift (Cover j28_17 4 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_5_0 : PLift (Cover j28_17 5 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_6_0 : PLift (Cover j28_17 6 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_7_0 : PLift (Cover j28_17 7 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_8_0 : PLift (Cover j28_17 8 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_9_0 : PLift (Cover j28_17 9 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_10_0 : PLift (Cover j28_17 10 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_11_0 : PLift (Cover j28_17 11 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_12_0 : PLift (Cover j28_17 12 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_13_0 : PLift (Cover j28_17 13 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x28_17_14_0 : PLift (Cover j28_17 14 0 12 7 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j28_29 : Job := ⟨28,3133304450029408431470804992,28199740050264675883237244928,14657407438412,100000000000000000000000000000,25066435600235267451766439935,28199740050264675883237244928,1,0,45671926166590716193865151022383844364247891968⟩

def x28_29_0_0 : PLift (Cover j28_29 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩

def x28_29_1_0 : PLift (Cover j28_29 1 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩

def x28_29_2_0 : PLift (Cover j28_29 2 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩

def x28_29_3_0 : PLift (Cover j28_29 3 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
theorem c28_5 : Cut p28 5 12 6 := lat 762939453125 0 0 215146942522160918298624 476613795124 23905215835795657588736 0 423855251736 1 20 (by decide +kernel) (one (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (one x28_5_0_0.down) x28_5_0_1.down) x28_5_0_2.down) x28_5_0_3.down) x28_5_0_4.down) x28_5_0_5.down) x28_5_0_6.down) x28_5_0_7.down) x28_5_0_8.down) x28_5_0_9.down) x28_5_0_10.down) x28_5_0_11.down) x28_5_0_12.down) x28_5_0_13.down) x28_5_0_14.down) x28_5_0_15.down) x28_5_0_16.down) x28_5_0_17.down) x28_5_0_18.down) x28_5_0_19.down))
theorem c28_17 : Cut p28 17 12 7 := lat 14721038577049 653435787542528 0 4151294611427 12206401187690 461254956826 77777777777777850381754171392 320158127607 15 1 (by decide +kernel) (more (more (more (more (more (more (more (more (more (more (more (more (more (more (one (one x28_17_0_0.down)) (one x28_17_1_0.down)) (one x28_17_2_0.down)) (one x28_17_3_0.down)) (one x28_17_4_0.down)) (one x28_17_5_0.down)) (one x28_17_6_0.down)) (one x28_17_7_0.down)) (one x28_17_8_0.down)) (one x28_17_9_0.down)) (one x28_17_10_0.down)) (one x28_17_11_0.down)) (one x28_17_12_0.down)) (one x28_17_13_0.down)) (one x28_17_14_0.down))
theorem c28_29 : Cut p28 29 13 8 := top (Z:=4) (by decide +kernel) (more (more (more (one x28_29_0_0.down) x28_29_1_0.down) x28_29_2_0.down) x28_29_3_0.down)
theorem t28 : Target 28 := endLow (P:=p28) (nextLow (nextLow (nextLow (evenLow' (P:=p28) (D:=5) (T:=4) (by decide) (by decide +kernel)) c28_5) c28_17) c28_29) (by decide +kernel)
def p29 : Case := ⟨29,6103261246589991489578849669,54929351219309923406209647021,7524849108881⟩
def j29_0 : Job := ⟨29,6103261246589991489578849669,54929351219309923406209647021,7524849108881,10000000000000,9999999999999,10000000000000,127153785381,1111111111111,10000000000000⟩
def x29_0_0_0x0 : PLift (Cover j29_0 0 0 11 9 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_0_0_0x1 : PLift (Cover j29_0 0 0 12 9 1) := ⟨(sp x29_0_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x29_0_0_0x2 : PLift (Cover j29_0 0 0 13 8 1000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_0_0_0 : PLift (Cover j29_0 0 0 13 9 1) := ⟨(sp x29_0_0_0x1.down x29_0_0_0x2.down)⟩
def j29_13 : Job := ⟨29,6103261246589991489578849669,54929351219309923406209647021,7524849108881,496833503400580000000000000,1333333333333334484389259197,1000000000000000000000000000,3190495457449,4456873774190,49683350340058⟩
def x29_13_0_0x0 : PLift (Cover j29_13 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_13_0_0x1 : PLift (Cover j29_13 0 0 12 9 0) := ⟨(sp x29_13_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x29_13_0_0x2 : PLift (Cover j29_13 0 0 13 8 1000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_13_0_0x3 : PLift (Cover j29_13 0 0 13 9 0) := ⟨(sp x29_13_0_0x1.down x29_13_0_0x2.down)⟩
def x29_13_0_0x4 : PLift (Cover j29_13 0 0 13 8 10000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_13_0_0x5 : PLift (Cover j29_13 0 0 14 8 10000000000000) := ⟨(sp x29_13_0_0x4.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_13_0_0 : PLift (Cover j29_13 0 0 14 9 0) := ⟨(sp x29_13_0_0x3.down x29_13_0_0x5.down)⟩
def j29_27 : Job := ⟨29,6103261246589991489578849669,54929351219309923406209647021,7524849108881,1000000000000000000000000000,48826089972719931916630797351,54929351219309923406209647021,1,0,45671926166590716193865151022383844364247891968⟩
def x29_27_0_0x0 : PLift (Cover j29_27 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_27_0_0x1 : PLift (Cover j29_27 0 0 14 8 0) := ⟨(sp x29_27_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x29_27_0_0x2 : PLift (Cover j29_27 0 0 15 7 100000000000000) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x29_27_0_0 : PLift (Cover j29_27 0 0 15 8 0) := ⟨(sp x29_27_0_0x1.down x29_27_0_0x2.down)⟩
theorem c29_0 : Cut p29 0 13 10 := lat 10000000000000 0 0 54929351219309923406209647021 127153785381 6103261246589991489578849669 0 1111111111111 1 1 (by decide +kernel) (one (one x29_0_0_0.down))
theorem c29_13 : Cut p29 13 14 9 := lat 49683350340058 10359503332782 0 2729074200581067 3190495457449 303230466731230 333333333333334484389259198 4456873774190 1 1 (by decide +kernel) (one (one x29_13_0_0.down))
theorem c29_27 : Cut p29 27 15 8 := top (Z:=1) (by decide +kernel) (one x29_27_0_0.down)
theorem t29 : Target 29 := endLow (P:=p29) (nextLow (nextLow (nextLow (trivialLow p29) c29_0) c29_13) c29_27) (by decide +kernel)
def p31 : Case := ⟨31,21670662219970396194714277471,195035959979733565752428497239,2119276258681⟩
def j31_0 : Job := ⟨31,21670662219970396194714277471,195035959979733565752428497239,2119276258681,2788399397682,17777777777777,10000000000000,817400903477,293710207634,2788399397682⟩
def x31_0_0_0x0 : PLift (Cover j31_0 0 0 10 10 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_0_0_0x1 : PLift (Cover j31_0 0 0 11 9 10000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_0_0_0x2 : PLift (Cover j31_0 0 0 11 10 1) := ⟨(sp x31_0_0_0x0.down x31_0_0_0x1.down)⟩
def x31_0_0_0x3 : PLift (Cover j31_0 0 0 11 9 100000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_0_0_0x4 : PLift (Cover j31_0 0 0 12 9 100000000001) := ⟨(sp x31_0_0_0x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_0_0_0x5 : PLift (Cover j31_0 0 0 12 10 1) := ⟨(sp x31_0_0_0x2.down x31_0_0_0x4.down)⟩
def x31_0_0_0x6 : PLift (Cover j31_0 0 0 11 9 1000000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_0_0_0x7 : PLift (Cover j31_0 0 0 12 9 1000000000001) := ⟨(sp x31_0_0_0x6.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_0_0_0x8 : PLift (Cover j31_0 0 0 13 8 2000000000001) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_0_0_0x9 : PLift (Cover j31_0 0 0 13 9 1000000000001) := ⟨(sp x31_0_0_0x7.down x31_0_0_0x8.down)⟩
def x31_0_0_0 : PLift (Cover j31_0 0 0 13 10 1) := ⟨(sp x31_0_0_0x5.down x31_0_0_0x9.down)⟩
def j31_13 : Job := ⟨31,21670662219970396194714277471,195035959979733565752428497239,2119276258681,258704383373620000000000000,155555555555555930499625828497,100000000000000000000000000000,2105467765999,24700734022918,25870438337362⟩
def x31_13_0_0x0 : PLift (Cover j31_13 0 0 13 8 0) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_13_0_0x1 : PLift (Cover j31_13 0 0 14 8 0) := ⟨(sp x31_13_0_0x0.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_13_0_0x2 : PLift (Cover j31_13 0 0 15 7 100000000000000) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x31_13_0_0x3 : PLift (Cover j31_13 0 0 15 8 0) := ⟨(sp x31_13_0_0x1.down x31_13_0_0x2.down)⟩
def x31_13_0_0x4 : PLift (Cover j31_13 0 0 15 7 1000000000000000) := ⟨(sp (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))))⟩
def x31_13_0_0x5 : PLift (Cover j31_13 0 0 16 7 1000000000000000) := ⟨(sp x31_13_0_0x4.down (sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def x31_13_0_0 : PLift (Cover j31_13 0 0 16 8 0) := ⟨(sp x31_13_0_0x3.down x31_13_0_0x5.down)⟩
def j31_29 : Job := ⟨31,21670662219970396194714277471,195035959979733565752428497239,2119276258681,100000000000000000000000000000,173365297759763169557714219767,195035959979733565752428497239,1,0,45671926166590716193865151022383844364247891968⟩
def x31_29_0_0x0 : PLift (Cover j31_29 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_29_0_0x1 : PLift (Cover j31_29 0 0 11 9 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_29_0_0x2 : PLift (Cover j31_29 0 0 11 10 0) := ⟨(sp x31_29_0_0x0.down x31_29_0_0x1.down)⟩
def x31_29_0_0x3 : PLift (Cover j31_29 0 0 11 9 100000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_29_0_0x4 : PLift (Cover j31_29 0 0 12 9 100000000000) := ⟨(sp x31_29_0_0x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_29_0_0x5 : PLift (Cover j31_29 0 0 12 10 0) := ⟨(sp x31_29_0_0x2.down x31_29_0_0x4.down)⟩
def x31_29_0_0x6 : PLift (Cover j31_29 0 0 11 9 1000000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_29_0_0x7 : PLift (Cover j31_29 0 0 12 9 1000000000000) := ⟨(sp x31_29_0_0x6.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x31_29_0_0x8 : PLift (Cover j31_29 0 0 13 8 2000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x31_29_0_0x9 : PLift (Cover j31_29 0 0 13 9 1000000000000) := ⟨(sp x31_29_0_0x7.down x31_29_0_0x8.down)⟩
def x31_29_0_0 : PLift (Cover j31_29 0 0 13 10 0) := ⟨(sp x31_29_0_0x5.down x31_29_0_0x9.down)⟩
theorem c31_0 : Cut p31 0 13 11 := lat 2788399397682 2 0 54383815333381973167090976483 817400903477 6042646148153552574121219610 7777777777778 293710207634 1 1 (by decide +kernel) (one (one x31_0_0_0.down))
theorem c31_13 : Cut p31 13 16 8 := lat 25870438337362 3374496632456482 0 50456657762239 2105467765999 5606295306916 55555555555555930499625828498 24700734022918 1 1 (by decide +kernel) (one (one x31_13_0_0.down))
theorem c31_29 : Cut p31 29 13 10 := top (Z:=1) (by decide +kernel) (one x31_29_0_0.down)
theorem t31 : Target 31 := endLow (P:=p31) (nextLow (nextLow (nextLow (trivialLow p31) c31_0) c31_13) c31_29) (by decide +kernel)
def p32 : Case := ⟨32,39614081257132168796771975168,356526731314189519170947776512,1159338257893⟩
def j32_5 : Job := ⟨32,39614081257132168796771975168,356526731314189519170947776512,1159338257893,76293945312500000,99999999999999999,100000000000000000,334739174756,423855251736,762939453125⟩

def x32_5_0_0 : PLift (Cover j32_5 0 0 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x32_5_0_1 : PLift (Cover j32_5 0 1 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j32_17 : Job := ⟨32,39614081257132168796771975168,356526731314189519170947776512,1159338257893,157000116892700000000000000000,1234717341243066092440996806655,1000000000000000000000000000000,1540848136346,881940549153,1570001168927⟩
def x32_17_0_0x0 : PLift (Cover j32_17 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x32_17_0_0x1 : PLift (Cover j32_17 0 0 12 9 0) := ⟨(sp x32_17_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x32_17_0_0x2 : PLift (Cover j32_17 0 0 13 8 1000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x32_17_0_0 : PLift (Cover j32_17 0 0 13 9 0) := ⟨(sp x32_17_0_0x1.down x32_17_0_0x2.down)⟩
def j32_30 : Job := ⟨32,39614081257132168796771975168,356526731314189519170947776512,1159338257893,1000000000000000000000000000000,316912650057057350374175801343,356526731314189519170947776512,1,0,45671926166590716193865151022383844364247891968⟩

def x32_30_0_0 : PLift (Cover j32_30 0 0 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x32_30_1_0 : PLift (Cover j32_30 1 0 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x32_30_2_0 : PLift (Cover j32_30 2 0 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c32_5 : Cut p32 5 12 8 := lat 762939453125 0 0 2720083094132915643088896 334739174756 302231454903657293676544 0 423855251736 1 2 (by decide +kernel) (one (more (one x32_5_0_0.down) x32_5_0_1.down))
theorem c32_17 : Cut p32 17 13 9 := lat 1570001168927 0 85062311554842624 559747384917 1540848136346 62194153880 234717341243066092440996806656 881940549153 1 1 (by decide +kernel) (one (one x32_17_0_0.down))
theorem c32_30 : Cut p32 30 12 8 := top (Z:=3) (by decide +kernel) (more (more (one x32_30_0_0.down) x32_30_1_0.down) x32_30_2_0.down)
theorem t32 : Target 32 := endLow (P:=p32) (nextLow (nextLow (nextLow (evenLow' (P:=p32) (D:=5) (T:=4) (by decide) (by decide +kernel)) c32_5) c32_17) c32_30) (by decide +kernel)
def p34 : Case := ⟨34,125342809160496617801464152064,1128085282444469560213177368576,366404106149⟩
def j34_6 : Job := ⟨34,125342809160496617801464152064,1128085282444469560213177368576,366404106149,728930103594000000,1015060473109020671,1000000000000000000,558883355939,423855251736,728930103594⟩
def x34_6_0_0x0 : PLift (Cover j34_6 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x34_6_0_0 : PLift (Cover j34_6 0 0 12 9 0) := ⟨(sp x34_6_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j34_18 : Job := ⟨34,125342809160496617801464152064,1128085282444469560213177368576,366404106149,296942197348000000000000000000,1080652003014159999198165991423,1000000000000000000000000000000,93573484785,22596523618,296942197348⟩
def x34_18_0_0x0 : PLift (Cover j34_18 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x34_18_0_0 : PLift (Cover j34_18 0 0 12 9 0) := ⟨(sp x34_18_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x34_18_0_1x0 : PLift (Cover j34_18 0 1 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x34_18_0_1 : PLift (Cover j34_18 0 1 12 9 0) := ⟨(sp x34_18_0_1x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j34_30 : Job := ⟨34,125342809160496617801464152064,1128085282444469560213177368576,366404106149,1000000000000000000000000000000,1002742473283972942411713216511,1128085282444469560213177368576,1,0,45671926166590716193865151022383844364247891968⟩
def x34_30_0_0x0 : PLift (Cover j34_30 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x34_30_0_0 : PLift (Cover j34_30 0 0 12 9 0) := ⟨(sp x34_30_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
theorem c34_6 : Cut p34 6 12 9 := lat 728930103594 0 262144 822295321795113946078571 558883355939 91366146866123771786508 15060473109020672 423855251736 1 1 (by decide +kernel) (one (one x34_6_0_0.down))
theorem c34_18 : Cut p34 18 12 9 := lat 296942197348 0 83129821925736448 334976122565 93573484785 37219569174 80652003014159999198165991424 22596523618 1 2 (by decide +kernel) (one (more (one x34_18_0_0.down) x34_18_0_1.down))
theorem c34_30 : Cut p34 30 12 9 := top (Z:=1) (by decide +kernel) (one x34_30_0_0.down)
theorem t34 : Target 34 := endLow (P:=p34) (nextLow (nextLow (nextLow (evenLow' (P:=p34) (D:=6) (T:=4) (by decide) (by decide +kernel)) c34_6) c34_18) c34_30) (by decide +kernel)
def p36 : Case := ⟨36,0,371319292745659279662190166016,1113152716946⟩
def j36_5 : Job := ⟨36,0,371319292745659279662190166016,1113152716946,76293945312500000,99999999999999999,100000000000000000,706620375567,0,762939453125⟩
def x36_5_0_0x0 : PLift (Cover j36_5 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_5_0_0x1 : PLift (Cover j36_5 0 0 11 9 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_5_0_0x2 : PLift (Cover j36_5 0 0 11 10 0) := ⟨(sp x36_5_0_0x0.down x36_5_0_0x1.down)⟩
def x36_5_0_0x3 : PLift (Cover j36_5 0 0 11 9 100000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_5_0_0x4 : PLift (Cover j36_5 0 0 12 9 100000000000) := ⟨(sp x36_5_0_0x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_5_0_0 : PLift (Cover j36_5 0 0 12 10 0) := ⟨(sp x36_5_0_0x2.down x36_5_0_0x4.down)⟩
def x36_5_0_1x0 : PLift (Cover j36_5 0 1 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_5_0_1x1 : PLift (Cover j36_5 0 1 11 9 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_5_0_1x2 : PLift (Cover j36_5 0 1 11 10 0) := ⟨(sp x36_5_0_1x0.down x36_5_0_1x1.down)⟩
def x36_5_0_1x3 : PLift (Cover j36_5 0 1 11 9 100000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_5_0_1x4 : PLift (Cover j36_5 0 1 12 9 100000000000) := ⟨(sp x36_5_0_1x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_5_0_1 : PLift (Cover j36_5 0 1 12 10 0) := ⟨(sp x36_5_0_1x2.down x36_5_0_1x4.down)⟩
def j36_17 : Job := ⟨36,0,371319292745659279662190166016,1113152716946,120394420702000000000000000000,99999999999999999999999999999,100000000000000000000000000000,654085848959,0,1203944207020⟩
def x36_17_0_0x0 : PLift (Cover j36_17 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_17_0_0 : PLift (Cover j36_17 0 0 12 9 0) := ⟨(sp x36_17_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_17_1_0x0 : PLift (Cover j36_17 1 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_17_1_0 : PLift (Cover j36_17 1 0 12 9 0) := ⟨(sp x36_17_1_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j36_29 : Job := ⟨36,0,371319292745659279662190166016,1113152716946,100000000000000000000000000000,371319292745659279662190166015,371319292745659279662190166016,1,0,45671926166590716193865151022383844364247891968⟩
def x36_29_0_0x0 : PLift (Cover j36_29 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_29_0_0x1 : PLift (Cover j36_29 0 0 11 9 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_29_0_0x2 : PLift (Cover j36_29 0 0 11 10 0) := ⟨(sp x36_29_0_0x0.down x36_29_0_0x1.down)⟩
def x36_29_0_0x3 : PLift (Cover j36_29 0 0 11 9 100000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_29_0_0x4 : PLift (Cover j36_29 0 0 12 9 100000000000) := ⟨(sp x36_29_0_0x3.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_29_0_0x5 : PLift (Cover j36_29 0 0 12 10 0) := ⟨(sp x36_29_0_0x2.down x36_29_0_0x4.down)⟩
def x36_29_0_0x6 : PLift (Cover j36_29 0 0 11 9 1000000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_29_0_0x7 : PLift (Cover j36_29 0 0 12 9 1000000000000) := ⟨(sp x36_29_0_0x6.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x36_29_0_0x8 : PLift (Cover j36_29 0 0 13 8 2000000000000) := ⟨(sp (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x36_29_0_0x9 : PLift (Cover j36_29 0 0 13 9 1000000000000) := ⟨(sp x36_29_0_0x7.down x36_29_0_0x8.down)⟩
def x36_29_0_0 : PLift (Cover j36_29 0 0 13 10 0) := ⟨(sp x36_29_0_0x5.down x36_29_0_0x9.down)⟩
theorem c36_5 : Cut p36 5 12 10 := lat 762939453125 0 0 2832941381421350705430528 706620375567 0 0 0 1 2 (by decide +kernel) (one (more (one x36_5_0_0.down) x36_5_0_1.down))
theorem c36_17 : Cut p36 17 12 9 := lat 1203944207020 47099424727367680 0 4470477114559 654085848959 0 0 0 2 1 (by decide +kernel) (more (one (one x36_17_0_0.down)) (one x36_17_1_0.down))
theorem c36_29 : Cut p36 29 13 10 := top (Z:=1) (by decide +kernel) (one x36_29_0_0.down)
theorem t36 : Target 36 := endLow (P:=p36) (nextLow (nextLow (nextLow (evenLow' (P:=p36) (D:=5) (T:=4) (by decide) (by decide +kernel)) c36_5) c36_17) c36_29) (by decide +kernel)
def p37 : Case := ⟨37,624931990990842127748277129373,5624387918917579149734494164357,73489788673⟩
def j37_0 : Job := ⟨37,624931990990842127748277129373,5624387918917579149734494164357,73489788673,100000000000,99999999999,100000000000,62359196493,11111111111,100000000000⟩
def x37_0_0_0x0 : PLift (Cover j37_0 0 0 10 10 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x37_0_0_0x1 : PLift (Cover j37_0 0 0 11 9 10000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x37_0_0_0 : PLift (Cover j37_0 0 0 11 10 1) := ⟨(sp x37_0_0_0x0.down x37_0_0_0x1.down)⟩
def j37_11 : Job := ⟨37,624931990990842127748277129373,5624387918917579149734494164357,73489788673,4255990653700000000000,1682173135974551348250,1000000000000000000000,7954773178,14805755656,42559906537⟩

def x37_11_0_0 : PLift (Cover j37_11 0 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_0_1 : PLift (Cover j37_11 0 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_1_0 : PLift (Cover j37_11 1 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_1_1 : PLift (Cover j37_11 1 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_2_0 : PLift (Cover j37_11 2 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_2_1 : PLift (Cover j37_11 2 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_3_0 : PLift (Cover j37_11 3 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_3_1 : PLift (Cover j37_11 3 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_4_0 : PLift (Cover j37_11 4 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_11_4_1 : PLift (Cover j37_11 4 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j37_21 : Job := ⟨37,624931990990842127748277129373,5624387918917579149734494164357,73489788673,55692953277000000000000000000000,16171665807106149705773618581270,10000000000000000000000000000000,44047139177,29197943317,55692953277⟩

def x37_21_0_0 : PLift (Cover j37_21 0 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_0_1 : PLift (Cover j37_21 0 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_1_0 : PLift (Cover j37_21 1 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_1_1 : PLift (Cover j37_21 1 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_2_0 : PLift (Cover j37_21 2 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_2_1 : PLift (Cover j37_21 2 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_3_0 : PLift (Cover j37_21 3 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_3_1 : PLift (Cover j37_21 3 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_4_0 : PLift (Cover j37_21 4 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_4_1 : PLift (Cover j37_21 4 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_5_0 : PLift (Cover j37_21 5 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_5_1 : PLift (Cover j37_21 5 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_6_0 : PLift (Cover j37_21 6 0 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x37_21_6_1 : PLift (Cover j37_21 6 1 10 7 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j37_31 : Job := ⟨37,624931990990842127748277129373,5624387918917579149734494164357,73489788673,10000000000000000000000000000000,4999455927926737021986217034983,5624387918917579149734494164357,1,0,45671926166590716193865151022383844364247891968⟩

def x37_31_0_0 : PLift (Cover j37_31 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩

def x37_31_1_0 : PLift (Cover j37_31 1 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
theorem c37_0 : Cut p37 0 11 11 := lat 100000000000 0 0 5624387918917579149734494164357 62359196493 624931990990842127748277129373 0 11111111111 1 1 (by decide +kernel) (one (one x37_0_0_0.down))
theorem c37_11 : Cut p37 11 10 7 := lat 42559906537 0 5836701709 239373424156964102819 7954773178 26597047128551566981 682173135974551348251 14805755656 5 2 (by decide +kernel) (more (more (more (more (one (more (one x37_11_0_0.down) x37_11_0_1.down)) (more (one x37_11_1_0.down) x37_11_1_1.down)) (more (one x37_11_2_0.down) x37_11_2_1.down)) (more (one x37_11_3_0.down) x37_11_3_1.down)) (more (one x37_11_4_0.down) x37_11_4_1.down))
theorem c37_21 : Cut p37 21 10 7 := lat 55692953277 0 112570450763559747889 31323877358 44047139177 3480430819 6171665807106149705773618581271 29197943317 7 2 (by decide +kernel) (more (more (more (more (more (more (one (more (one x37_21_0_0.down) x37_21_0_1.down)) (more (one x37_21_1_0.down) x37_21_1_1.down)) (more (one x37_21_2_0.down) x37_21_2_1.down)) (more (one x37_21_3_0.down) x37_21_3_1.down)) (more (one x37_21_4_0.down) x37_21_4_1.down)) (more (one x37_21_5_0.down) x37_21_5_1.down)) (more (one x37_21_6_0.down) x37_21_6_1.down))
theorem c37_31 : Cut p37 31 11 9 := top (Z:=2) (by decide +kernel) (more (one x37_31_0_0.down) x37_31_1_0.down)
theorem t37 : Target 37 := endLow (P:=p37) (nextLow (nextLow (nextLow (nextLow (trivialLow p37) c37_0) c37_11) c37_21) c37_31) (by decide +kernel)
def p38 : Case := ⟨38,1037261684426834491014632701952,9335355159841510419131694317568,44276310060⟩
def j38_8 : Job := ⟨38,1037261684426834491014632701952,9335355159841510419131694317568,44276310060,7161369549700000000,11111111111114489855,10000000000000000000,41163711678,51125795200,71613695497⟩
def x38_8_0_0x0 : PLift (Cover j38_8 0 0 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x38_8_0_0x1 : PLift (Cover j38_8 0 0 10 10 1000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x38_8_0_0x2 : PLift (Cover j38_8 0 0 10 11 0) := ⟨(sp x38_8_0_0x0.down x38_8_0_0x1.down)⟩
def x38_8_0_0x3 : PLift (Cover j38_8 0 0 10 10 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x38_8_0_0x4 : PLift (Cover j38_8 0 0 11 9 20000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x38_8_0_0x5 : PLift (Cover j38_8 0 0 11 10 10000000000) := ⟨(sp x38_8_0_0x3.down x38_8_0_0x4.down)⟩
def x38_8_0_0 : PLift (Cover j38_8 0 0 11 11 0) := ⟨(sp x38_8_0_0x2.down x38_8_0_0x5.down)⟩
def j38_19 : Job := ⟨38,1037261684426834491014632701952,9335355159841510419131694317568,44276310060,766276282230000000000000000000,1583907636733710025995507990527,1000000000000000000000000000000,73517562329,70532387449,76627628223⟩
def x38_19_0_0x0 : PLift (Cover j38_19 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x38_19_0_0x1 : PLift (Cover j38_19 0 0 11 9 10000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x38_19_0_0 : PLift (Cover j38_19 0 0 11 10 0) := ⟨(sp x38_19_0_0x0.down x38_19_0_0x1.down)⟩
def j38_30 : Job := ⟨38,1037261684426834491014632701952,9335355159841510419131694317568,44276310060,1000000000000000000000000000000,8298093475414675928117061615615,9335355159841510419131694317568,1,0,45671926166590716193865151022383844364247891968⟩
def x38_30_0_0x0 : PLift (Cover j38_30 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def x38_30_0_0 : PLift (Cover j38_30 0 0 12 9 0) := ⟨(sp x38_30_0_0x0.down (sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
theorem c38_8 : Cut p38 8 11 11 := lat 71613695497 30408704 0 66853928177323768993625 41163711678 7428214241924863221514 1111111111114489856 51125795200 1 1 (by decide +kernel) (one (one x38_8_0_0.down))
theorem c38_19 : Cut p38 19 11 10 := lat 76627628223 0 4378642682401521664 715346124518 73517562329 79482902725 583907636733710025995507990528 70532387449 1 1 (by decide +kernel) (one (one x38_19_0_0.down))
theorem c38_30 : Cut p38 30 12 9 := top (Z:=1) (by decide +kernel) (one x38_30_0_0.down)
theorem t38 : Target 38 := endLow (P:=p38) (nextLow (nextLow (nextLow (evenLow' (P:=p38) (D:=8) (T:=5) (by decide) (by decide +kernel)) c38_8) c38_19) c38_30) (by decide +kernel)
def p41 : Case := ⟨41,4394336169668803158610484050361,39549025527019228427494356453249,10451207687⟩
def j41_0 : Job := ⟨41,4394336169668803158610484050361,39549025527019228427494356453249,10451207687,10000000000,9999999999,10000000000,8911109249,1111111111,10000000000⟩

def x41_0_0_0 : PLift (Cover j41_0 0 0 10 10 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩

def x41_0_0_1 : PLift (Cover j41_0 0 1 10 10 1) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j41_10 : Job := ⟨41,4394336169668803158610484050361,39549025527019228427494356453249,10451207687,145794442100000000000,166666666666970140189,100000000000000000000,473815069,7783814515,14579444210⟩

def x41_10_0_0 : PLift (Cover j41_10 0 0 10 9 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x41_10_1_0 : PLift (Cover j41_10 1 0 10 9 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j41_20 : Job := ⟨41,4394336169668803158610484050361,39549025527019228427494356453249,10451207687,1600039191200000000000000000000,12222222222248757842198854919767,10000000000000000000000000000000,6853706241,12699524757,16000391912⟩

def x41_20_0_0 : PLift (Cover j41_20 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
def j41_31 : Job := ⟨41,4394336169668803158610484050361,39549025527019228427494356453249,10451207687,10000000000000000000000000000000,35154689357350425268883872402887,39549025527019228427494356453249,1,0,45671926166590716193865151022383844364247891968⟩

def x41_31_0_0 : PLift (Cover j41_31 0 0 11 9 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))))⟩
theorem c41_0 : Cut p41 0 10 11 := lat 10000000000 0 0 39549025527019228427494356453249 8911109249 4394336169668803158610484050361 0 1111111111 1 2 (by decide +kernel) (one (more (one x41_0_0_0.down) x41_0_0_1.down))
theorem c41_10 : Cut p41 10 10 9 := lat 14579444210 2731261710 0 5766028112310426884559 473815069 640669790256714098285 66666666666970140190 7783814515 2 1 (by decide +kernel) (more (one (one x41_10_0_0.down)) (one x41_10_1_0.down))
theorem c41_20 : Cut p41 20 11 9 := lat 16000391912 238820579789694277912 0 63279990817 6853706241 7031110091 2222222222248757842198854919768 12699524757 1 1 (by decide +kernel) (one (one x41_20_0_0.down))
theorem c41_31 : Cut p41 31 11 9 := top (Z:=1) (by decide +kernel) (one x41_31_0_0.down)
theorem t41 : Target 41 := endLow (P:=p41) (nextLow (nextLow (nextLow (nextLow (trivialLow p41) c41_0) c41_10) c41_20) c41_31) (by decide +kernel)
def p43 : Case := ⟨43,10861771343660416614908294685907,97755942092943749534174652173163,4228234834⟩
def j43_0 : Job := ⟨43,10861771343660416614908294685907,97755942092943749534174652173163,4228234834,4297084227,16882876277,10000000000,2891252681,2516942657,4297084227⟩
def x43_0_0_0x0 : PLift (Cover j43_0 0 0 9 11 1) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x43_0_0_0x1 : PLift (Cover j43_0 0 0 10 10 1000000001) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x43_0_0_0 : PLift (Cover j43_0 0 0 10 11 1) := ⟨(sp x43_0_0_0x0.down x43_0_0_0x1.down)⟩
def j43_10 : Job := ⟨43,10861771343660416614908294685907,97755942092943749534174652173163,4228234834,113295546810000000000,131500171996229456833,100000000000000000000,9861810379,9627289364,11329554681⟩

def x43_10_0_0 : PLift (Cover j43_10 0 0 10 9 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x43_10_1_0 : PLift (Cover j43_10 1 0 10 9 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j43_20 : Job := ⟨43,10861771343660416614908294685907,97755942092943749534174652173163,4228234834,512893521500000000000000000000,1222222222225753389854223484994,1000000000000000000000000000000,1468177136,3662910248,5128935215⟩
def x43_20_0_0x0 : PLift (Cover j43_20 0 0 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x43_20_0_0x1 : PLift (Cover j43_20 0 0 10 10 1000000000) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x43_20_0_0 : PLift (Cover j43_20 0 0 10 11 0) := ⟨(sp x43_20_0_0x0.down x43_20_0_0x1.down)⟩
def j43_30 : Job := ⟨43,10861771343660416614908294685907,97755942092943749534174652173163,4228234834,1000000000000000000000000000000,86894170749283332919266357487255,97755942092943749534174652173163,1,0,45671926166590716193865151022383844364247891968⟩

def x43_30_0_0 : PLift (Cover j43_30 0 0 12 8 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel)))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c43_0 : Cut p43 0 10 12 := lat 4297084227 0 1 42006551686311395412154049531651 2891252681 4667394631812377268017116614629 6882876278 2516942657 1 1 (by decide +kernel) (one (one x43_0_0_0.down))
theorem c43_10 : Cut p43 10 10 9 := lat 11329554681 0 5689226003 11075312913346757946046 9861810379 1230590323705195327339 31500171996229456834 9627289364 2 1 (by decide +kernel) (more (one (one x43_10_0_0.down)) (one x43_10_1_0.down))
theorem c43_20 : Cut p43 20 10 11 := lat 5128935215 31780508688011364955 0 501383893876 1468177136 55709321542 222222222225753389854223484995 3662910248 1 1 (by decide +kernel) (one (one x43_20_0_0.down))
theorem c43_30 : Cut p43 30 12 8 := top (Z:=1) (by decide +kernel) (one x43_30_0_0.down)
theorem t43 : Target 43 := endLow (P:=p43) (nextLow (nextLow (nextLow (nextLow (trivialLow p43) c43_0) c43_10) c43_20) c43_30) (by decide +kernel)
def p44 : Case := ⟨44,16811282773058972887713478344704,151301544957530755989421305102336,2731862915⟩
def j44_3 : Job := ⟨44,16811282773058972887713478344704,151301544957530755989421305102336,2731862915,244140625000,999999999999,1000000000000,65182536,27126736,244140625⟩

def x44_3_0_0 : PLift (Cover j44_3 0 0 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_1 : PLift (Cover j44_3 0 1 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_2 : PLift (Cover j44_3 0 2 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_3 : PLift (Cover j44_3 0 3 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_4 : PLift (Cover j44_3 0 4 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_5 : PLift (Cover j44_3 0 5 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_6 : PLift (Cover j44_3 0 6 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_7 : PLift (Cover j44_3 0 7 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_8 : PLift (Cover j44_3 0 8 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_9 : PLift (Cover j44_3 0 9 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_10 : PLift (Cover j44_3 0 10 9 7 0) := ⟨(leaf (by decide +kernel))⟩

def x44_3_0_11 : PLift (Cover j44_3 0 11 9 7 0) := ⟨(leaf (by decide +kernel))⟩
def j44_12 : Job := ⟨44,16811282773058972887713478344704,151301544957530755989421305102336,2731862915,6860045847000000000000,13916473871525818138623,10000000000000000000000,6829947238,6114539980,6860045847⟩

def x44_12_0_0 : PLift (Cover j44_12 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j44_22 : Job := ⟨44,16811282773058972887713478344704,151301544957530755989421305102336,2731862915,30522137380000000000000000000000,166666666667951389988528951656447,100000000000000000000000000000000,2560864633,1684105509,3052213738⟩

def x44_22_0_0 : PLift (Cover j44_22 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j44_32 : Job := ⟨44,16811282773058972887713478344704,151301544957530755989421305102336,2731862915,100000000000000000000000000000000,134490262184471783101707826757631,151301544957530755989421305102336,1,0,45671926166590716193865151022383844364247891968⟩

def x44_32_0_0 : PLift (Cover j44_32 0 0 10 10 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
theorem c44_3 : Cut p44 3 9 7 := lat 244140625 0 0 36938853749397157223979810816 65182536 4104317083266350802664423424 0 27126736 1 12 (by decide +kernel) (one (more (more (more (more (more (more (more (more (more (more (more (one x44_3_0_0.down) x44_3_0_1.down) x44_3_0_2.down) x44_3_0_3.down) x44_3_0_4.down) x44_3_0_5.down) x44_3_0_6.down) x44_3_0_7.down) x44_3_0_8.down) x44_3_0_9.down) x44_3_0_10.down) x44_3_0_11.down))
theorem c44_12 : Cut p44 12 10 10 := lat 6860045847 0 599986798592 103793553513059265400 6829947238 11532617057006585045 3916473871525818138624 6114539980 1 1 (by decide +kernel) (one (one x44_12_0_0.down))
theorem c44_22 : Cut p44 22 10 10 := lat 3052213738 11562509896760564908032 0 4618046541 2560864633 513116283 66666666667951389988528951656448 1684105509 1 1 (by decide +kernel) (one (one x44_22_0_0.down))
theorem c44_32 : Cut p44 32 10 10 := top (Z:=1) (by decide +kernel) (one x44_32_0_0.down)
theorem t44 : Target 44 := endLow (P:=p44) (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p44) (D:=3) (T:=3) (by decide) (by decide +kernel)) c44_3) c44_12) c44_22) c44_32) (by decide +kernel)
def p46 : Case := ⟨46,39119996021684678459081876832256,352079964195162106131736891490304,1173980691⟩
def j46_5 : Job := ⟨46,39119996021684678459081876832256,352079964195162106131736891490304,1173980691,152837566700000,150419889635327,100000000000000,769181355,1184297944,1528375667⟩

def x46_5_0_0 : PLift (Cover j46_5 0 0 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x46_5_1_0 : PLift (Cover j46_5 1 0 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j46_14 : Job := ⟨46,39119996021684678459081876832256,352079964195162106131736891490304,1173980691,62815726900000000000000,100000000001655699931135,100000000000000000000000,424267079,69795252,628157269⟩

def x46_14_0_0 : PLift (Cover j46_14 0 0 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩

def x46_14_0_1 : PLift (Cover j46_14 0 1 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j46_23 : Job := ⟨46,39119996021684678459081876832256,352079964195162106131736891490304,1173980691,235434776300000000000000000000000,177777777778486296246136560156671,100000000000000000000000000000000,676002502,2090162235,2354347763⟩

def x46_23_0_0 : PLift (Cover j46_23 0 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x46_23_1_0 : PLift (Cover j46_23 1 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x46_23_2_0 : PLift (Cover j46_23 2 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j46_32 : Job := ⟨46,39119996021684678459081876832256,352079964195162106131736891490304,1173980691,100000000000000000000000000000000,312959968173477427672655014658047,352079964195162106131736891490304,1,0,45671926166590716193865151022383844364247891968⟩

def x46_32_0_0 : PLift (Cover j46_32 0 0 10 9 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c46_5 : Cut p46 5 9 10 := lat 1528375667 0 32768 5381104501141170021322181614 769181355 597900500126796669035797958 50419889635328 1184297944 2 1 (by decide +kernel) (more (one (one x46_5_0_0.down)) (one x46_5_1_0.down))
theorem c46_14 : Cut p46 14 9 10 := lat 628157269 14901299380224 0 2211615887784508116 424267079 245735098642723124 1655699931136 69795252 1 2 (by decide +kernel) (one (more (one x46_14_0_0.down) x46_14_0_1.down))
theorem c46_23 : Cut p46 23 9 9 := lat 2354347763 6376666215229041410048 0 8289186761 676002502 921020752 77777777778486296246136560156672 2090162235 3 1 (by decide +kernel) (more (more (one (one x46_23_0_0.down)) (one x46_23_1_0.down)) (one x46_23_2_0.down))
theorem c46_32 : Cut p46 32 10 9 := top (Z:=1) (by decide +kernel) (one x46_32_0_0.down)
theorem t46 : Target 46 := endLow (P:=p46) (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p46) (D:=5) (T:=4) (by decide) (by decide +kernel)) c46_5) c46_14) c46_23) c46_32) (by decide +kernel)
def p47 : Case := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136⟩
def j47_0 : Job := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136,1000000000,999999999,1000000000,145958583,111111111,1000000000⟩

def x47_0_0_0 : PLift (Cover j47_0 0 0 9 10 1) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j47_9 : Job := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136,404878969000000000,167989444549014767,100000000000000000,175630633,241163381,404878969⟩

def x47_9_0_0 : PLift (Cover j47_9 0 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_0_1 : PLift (Cover j47_9 0 1 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_1_0 : PLift (Cover j47_9 1 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_1_1 : PLift (Cover j47_9 1 1 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_2_0 : PLift (Cover j47_9 2 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_2_1 : PLift (Cover j47_9 2 1 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_3_0 : PLift (Cover j47_9 3 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_3_1 : PLift (Cover j47_9 3 1 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_4_0 : PLift (Cover j47_9 4 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_9_4_1 : PLift (Cover j47_9 4 1 8 8 0) := ⟨(leaf (by decide +kernel))⟩
def j47_17 : Job := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136,93218201100000000000000000,14444444444964523187792586,10000000000000000000000000,15824999,821572899,932182011⟩

def x47_17_0_0 : PLift (Cover j47_17 0 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_1_0 : PLift (Cover j47_17 1 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_2_0 : PLift (Cover j47_17 2 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_3_0 : PLift (Cover j47_17 3 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_4_0 : PLift (Cover j47_17 4 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_5_0 : PLift (Cover j47_17 5 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_6_0 : PLift (Cover j47_17 6 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_7_0 : PLift (Cover j47_17 7 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_8_0 : PLift (Cover j47_17 8 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x47_17_9_0 : PLift (Cover j47_17 9 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩
def j47_25 : Job := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136,13262249870000000000000000000000000,1222222222268543558330152093217578,1000000000000000000000000000000000,101311079,1008994750,1326224987⟩

def x47_25_0_0 : PLift (Cover j47_25 0 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_1_0 : PLift (Cover j47_25 1 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_2_0 : PLift (Cover j47_25 2 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_3_0 : PLift (Cover j47_25 3 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_4_0 : PLift (Cover j47_25 4 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_5_0 : PLift (Cover j47_25 5 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_6_0 : PLift (Cover j47_25 6 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_7_0 : PLift (Cover j47_25 7 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_8_0 : PLift (Cover j47_25 8 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_9_0 : PLift (Cover j47_25 9 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_10_0 : PLift (Cover j47_25 10 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_11_0 : PLift (Cover j47_25 11 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_12_0 : PLift (Cover j47_25 12 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x47_25_13_0 : PLift (Cover j47_25 13 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩
def j47_33 : Job := ⟨47,58865291743879485307462723645583,529787625694915367767164512810247,780190136,1000000000000000000000000000000000,470922333951035882459701789164663,529787625694915367767164512810247,1,0,45671926166590716193865151022383844364247891968⟩

def x47_33_0_0 : PLift (Cover j47_33 0 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩

def x47_33_1_0 : PLift (Cover j47_33 1 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
theorem c47_0 : Cut p47 0 9 11 := lat 1000000000 0 0 529787625694915367767164512810247 145958583 58865291743879485307462723645583 0 111111111 1 1 (by decide +kernel) (one (one x47_0_0_0.down))
theorem c47_9 : Cut p47 9 8 8 := lat 404878969 0 97995343 2144998676803152426438254 175630633 238333186311461380715363 67989444549014768 241163381 5 2 (by decide +kernel) (more (more (more (more (one (more (one x47_9_0_0.down) x47_9_0_1.down)) (more (one x47_9_1_0.down) x47_9_1_1.down)) (more (one x47_9_2_0.down) x47_9_2_1.down)) (more (one x47_9_3_0.down) x47_9_3_1.down)) (more (one x47_9_4_0.down) x47_9_4_1.down))
theorem c47_17 : Cut p47 17 8 8 := lat 932182011 4680708690133283 0 49385849432320148 15824999 5487316603591128 4444444444964523187792587 821572899 10 1 (by decide +kernel) (more (more (more (more (more (more (more (more (more (one (one x47_17_0_0.down)) (one x47_17_1_0.down)) (one x47_17_2_0.down)) (one x47_17_3_0.down)) (one x47_17_4_0.down)) (one x47_17_5_0.down)) (one x47_17_6_0.down)) (one x47_17_7_0.down)) (one x47_17_8_0.down)) (one x47_17_9_0.down))
theorem c47_25 : Cut p47 25 8 7 := lat 1326224987 416892024971368838958211 0 702617587 101311079 78068621 222222222268543558330152093217579 1008994750 14 1 (by decide +kernel) (more (more (more (more (more (more (more (more (more (more (more (more (more (one (one x47_25_0_0.down)) (one x47_25_1_0.down)) (one x47_25_2_0.down)) (one x47_25_3_0.down)) (one x47_25_4_0.down)) (one x47_25_5_0.down)) (one x47_25_6_0.down)) (one x47_25_7_0.down)) (one x47_25_8_0.down)) (one x47_25_9_0.down)) (one x47_25_10_0.down)) (one x47_25_11_0.down)) (one x47_25_12_0.down)) (one x47_25_13_0.down))
theorem c47_33 : Cut p47 33 9 9 := top (Z:=2) (by decide +kernel) (more (one x47_33_0_0.down) x47_33_1_0.down)
theorem t47 : Target 47 := endLow (P:=p47) (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p47) c47_0) c47_9) c47_17) c47_25) c47_33) (by decide +kernel)
def p49 : Case := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086⟩
def j49_0 : Job := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086,100000000,99999999,100000000,66891561,11111111,100000000⟩

def x49_0_0_0 : PLift (Cover j49_0 0 0 8 9 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x49_0_0_1 : PLift (Cover j49_0 0 1 8 9 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x49_0_0_2 : PLift (Cover j49_0 0 2 8 9 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x49_0_0_3 : PLift (Cover j49_0 0 3 8 9 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j49_8 : Job := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086,55931355100000000,111111111114617600,100000000000000000,324503877,212527814,559313551⟩

def x49_8_0_0 : PLift (Cover j49_8 0 0 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j49_17 : Job := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086,35445562800000000000000000,11111111113512348761079027,10000000000000000000000000,43781021,231439194,354455628⟩

def x49_17_0_0 : PLift (Cover j49_17 0 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x49_17_1_0 : PLift (Cover j49_17 1 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x49_17_2_0 : PLift (Cover j49_17 2 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x49_17_3_0 : PLift (Cover j49_17 3 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩

def x49_17_4_0 : PLift (Cover j49_17 4 0 8 8 0) := ⟨(leaf (by decide +kernel))⟩
def j49_25 : Job := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086,2713796330000000000000000000000000,1555555555894750206102532381710782,1000000000000000000000000000000000,10925606,114543389,271379633⟩

def x49_25_0_0 : PLift (Cover j49_25 0 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_0_1 : PLift (Cover j49_25 0 1 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_1_0 : PLift (Cover j49_25 1 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_1_1 : PLift (Cover j49_25 1 1 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_2_0 : PLift (Cover j49_25 2 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_2_1 : PLift (Cover j49_25 2 1 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_3_0 : PLift (Cover j49_25 3 0 8 7 0) := ⟨(leaf (by decide +kernel))⟩

def x49_25_3_1 : PLift (Cover j49_25 3 1 8 7 0) := ⟨(leaf (by decide +kernel))⟩
def j49_33 : Job := ⟨49,129934811447123020117172145698449,1169413303024107181054549311286041,353455086,1000000000000000000000000000000000,1039478491576984160937377165587591,1169413303024107181054549311286041,1,0,45671926166590716193865151022383844364247891968⟩

def x49_33_0_0 : PLift (Cover j49_33 0 0 9 10 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c49_0 : Cut p49 0 8 10 := lat 100000000 0 0 1169413303024107181054549311286041 66891561 129934811447123020117172145698449 0 11111111 1 4 (by decide +kernel) (one (more (more (more (one x49_0_0_0.down) x49_0_0_1.down) x49_0_0_2.down) x49_0_0_3.down))
theorem c49_8 : Cut p49 8 9 10 := lat 559313551 31558409 0 6540687071010524260402199 324503877 726743007890058251155800 11111111114617601 212527814 1 1 (by decide +kernel) (one (one x49_8_0_0.down))
theorem c49_17 : Cut p49 17 8 8 := lat 354455628 21611138849711252 0 41450512671496421 43781021 4605612519055158 1111111113512348761079028 231439194 5 1 (by decide +kernel) (more (more (more (more (one (one x49_17_0_0.down)) (one x49_17_1_0.down)) (one x49_17_2_0.down)) (one x49_17_3_0.down)) (one x49_17_4_0.down))
theorem c49_25 : Cut p49 25 8 7 := lat 271379633 3052751854922791435397047 0 317354953 10925606 35261662 555555555894750206102532381710783 114543389 4 2 (by decide +kernel) (more (more (more (one (more (one x49_25_0_0.down) x49_25_0_1.down)) (more (one x49_25_1_0.down) x49_25_1_1.down)) (more (one x49_25_2_0.down) x49_25_2_1.down)) (more (one x49_25_3_0.down) x49_25_3_1.down))
theorem c49_33 : Cut p49 33 9 10 := top (Z:=1) (by decide +kernel) (one x49_33_0_0.down)
theorem t49 : Target 49 := endLow (P:=p49) (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p49) c49_0) c49_8) c49_17) c49_25) c49_33) (by decide +kernel)
def p52 : Case := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841⟩
def j52_3 : Job := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841,9765625000,9999999999,10000000000,3131197,7595486,9765625⟩

def x52_3_0_0 : PLift (Cover j52_3 0 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_1 : PLift (Cover j52_3 0 1 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_2 : PLift (Cover j52_3 0 2 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_3 : PLift (Cover j52_3 0 3 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_4 : PLift (Cover j52_3 0 4 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_5 : PLift (Cover j52_3 0 5 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_6 : PLift (Cover j52_3 0 6 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_7 : PLift (Cover j52_3 0 7 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_8 : PLift (Cover j52_3 0 8 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_9 : PLift (Cover j52_3 0 9 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_10 : PLift (Cover j52_3 0 10 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x52_3_0_11 : PLift (Cover j52_3 0 11 7 8 0) := ⟨(leaf (by decide +kernel))⟩
def j52_10 : Job := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841,2122858390000000000,1857371379785269247,1000000000000000000,125388562,30067393,212285839⟩

def x52_10_0_0 : PLift (Cover j52_10 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_10_1_0 : PLift (Cover j52_10 1 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_10_2_0 : PLift (Cover j52_10 2 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j52_18 : Job := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841,125942745000000000000000000,177777777822040059218493439,100000000000000000000000000,106513589,113067034,125942745⟩

def x52_18_0_0 : PLift (Cover j52_18 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_18_1_0 : PLift (Cover j52_18 1 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j52_26 : Job := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841,4027831800000000000000000000000000,14444444445604777539583379050070015,10000000000000000000000000000000000,29973401,31432175,40278318⟩

def x52_26_0_0 : PLift (Cover j52_26 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_26_0_1 : PLift (Cover j52_26 0 1 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_26_0_2 : PLift (Cover j52_26 0 2 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j52_34 : Job := ⟨52,401849589537367334833159130841088,3616646305836306013498432177569792,114286841,10000000000000000000000000000000000,3214796716298938678665273046728703,3616646305836306013498432177569792,1,0,45671926166590716193865151022383844364247891968⟩

def x52_34_0_0 : PLift (Cover j52_34 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_34_1_0 : PLift (Cover j52_34 1 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x52_34_2_0 : PLift (Cover j52_34 2 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
theorem c52_3 : Cut p52 3 7 8 := lat 9765625 0 0 3531881158043267591307062673408 3131197 392431239782585287923006963712 0 7595486 1 12 (by decide +kernel) (one (more (more (more (more (more (more (more (more (more (more (more (one x52_3_0_0.down) x52_3_0_1.down) x52_3_0_2.down) x52_3_0_3.down) x52_3_0_4.down) x52_3_0_5.down) x52_3_0_6.down) x52_3_0_7.down) x52_3_0_8.down) x52_3_0_9.down) x52_3_0_10.down) x52_3_0_11.down))
theorem c52_10 : Cut p52 10 8 9 := lat 212285839 0 275775488 767762795400710818736260 125388562 85306977266745646526252 857371379785269248 30067393 3 1 (by decide +kernel) (more (more (one (one x52_10_0_0.down)) (one x52_10_1_0.down)) (one x52_10_2_0.down))
theorem c52_18 : Cut p52 18 8 9 := lat 125942745 398360532966440960 0 4554903634511339 106513589 506100403834594 77777777822040059218493440 113067034 2 1 (by decide +kernel) (more (one (one x52_18_0_0.down)) (one x52_18_1_0.down))
theorem c52_26 : Cut p52 26 8 9 := lat 40278318 10442997856250411450630144 0 14567243 29973401 1618583 4444444445604777539583379050070016 31432175 1 3 (by decide +kernel) (one (more (more (one x52_26_0_0.down) x52_26_0_1.down) x52_26_0_2.down))
theorem c52_34 : Cut p52 34 8 9 := top (Z:=3) (by decide +kernel) (more (more (one x52_34_0_0.down) x52_34_1_0.down) x52_34_2_0.down)
theorem t52 : Target 52 := endLow (P:=p52) (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p52) (D:=3) (T:=3) (by decide) (by decide +kernel)) c52_3) c52_10) c52_18) c52_26) c52_34) (by decide +kernel)
def p53 : Case := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620⟩
def j53_0 : Job := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620,100000000,99999999,100000000,41692317,11111111,100000000⟩

def x53_0_0_0 : PLift (Cover j53_0 0 0 8 11 1) := ⟨(sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
def j53_8 : Job := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620,4749258600000000,17762041551395735,10000000000000000,42255913,43339056,47492586⟩

def x53_8_0_0 : PLift (Cover j53_8 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x53_8_0_1 : PLift (Cover j53_8 0 1 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j53_16 : Job := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620,1291964530000000000000000,11773784123516197801462027,10000000000000000000000000,125925020,59601601,129196453⟩

def x53_16_0_0 : PLift (Cover j53_16 0 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j53_25 : Job := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620,855227260000000000000000000000000,1287962563079619016929403945294375,1000000000000000000000000000000000,44637427,23130958,85522726⟩

def x53_25_0_0 : PLift (Cover j53_25 0 0 8 10 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j53_33 : Job := ⟨53,577087307374494432392299037533517,5193785766370449891530691337801653,79582620,1000000000000000000000000000000000,4616698458995955459138392300268135,5193785766370449891530691337801653,1,0,45671926166590716193865151022383844364247891968⟩

def x53_33_0_0 : PLift (Cover j53_33 0 0 9 9 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
theorem c53_0 : Cut p53 0 8 12 := lat 100000000 0 0 5193785766370449891530691337801653 41692317 577087307374494432392299037533517 0 11111111 1 1 (by decide +kernel) (one (one x53_0_0_0.down))
theorem c53_8 : Cut p53 8 8 9 := lat 47492586 0 56044658 24666631717492449933221203 42255913 2740736857499161103691246 7762041551395736 43339056 1 2 (by decide +kernel) (one (more (one x53_8_0_0.down) x53_8_0_1.down))
theorem c53_16 : Cut p53 16 9 9 := lat 129196453 0 61481798385136809 67101869865694881 125925020 7455763318410543 1773784123516197801462028 59601601 1 1 (by decide +kernel) (one (one x53_16_0_0.down))
theorem c53_25 : Cut p53 25 8 10 := lat 85522726 0 570109035873384211866078 444186717 44637427 49354080 287962563079619016929403945294376 23130958 1 1 (by decide +kernel) (one (one x53_25_0_0.down))
theorem c53_33 : Cut p53 33 9 9 := top (Z:=1) (by decide +kernel) (one x53_33_0_0.down)
theorem t53 : Target 53 := endLow (P:=p53) (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p53) c53_0) c53_8) c53_16) c53_25) c53_33) (by decide +kernel)
def p54 : Case := ⟨54,0,823154651473946404003792584966144,502135388⟩
def j54_6 : Job := ⟨54,0,823154651473946404003792584966144,502135388,326932425000000,1588650690969599,1000000000000000,178567654,148364771,326932425⟩

def x54_6_0_0 : PLift (Cover j54_6 0 0 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩

def x54_6_0_1 : PLift (Cover j54_6 0 1 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def j54_15 : Job := ⟨54,0,823154651473946404003792584966144,502135388,864439385000000000000000,999999999999999999999999,1000000000000000000000000,462569217,0,864439385⟩
def x54_15_0_0x0 : PLift (Cover j54_15 0 0 9 11 100000000) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x54_15_0_0 : PLift (Cover j54_15 0 0 9 12 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))) x54_15_0_0x0.down)⟩
def j54_24 : Job := ⟨54,0,823154651473946404003792584966144,502135388,702022711000000000000000000000000,1795408087577058872642403884859391,1000000000000000000000000000000000,236612268,465410443,702022711⟩
def x54_24_0_0x0 : PLift (Cover j54_24 0 0 9 11 100000000) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
def x54_24_0_0 : PLift (Cover j54_24 0 0 9 12 0) := ⟨(sp (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))) x54_24_0_0x0.down)⟩
def j54_33 : Job := ⟨54,0,823154651473946404003792584966144,502135388,1000000000000000000000000000000000,823154651473946404003792584966143,823154651473946404003792584966144,1,0,45671926166590716193865151022383844364247891968⟩

def x54_33_0_0 : PLift (Cover j54_33 0 0 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩

def x54_33_1_0 : PLift (Cover j54_33 1 0 9 11 0) := ⟨(sp (sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))) (sp (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))))⟩
theorem c54_6 : Cut p54 6 9 11 := lat 326932425 0 819200 269115946356407122180989619 178567654 1 588650690969600 148364771 1 2 (by decide +kernel) (one (more (one x54_6_0_0.down) x54_6_0_1.down))
theorem c54_15 : Cut p54 15 9 12 := lat 864439385 184306234818560 0 711567300680027573 462569217 0 0 0 1 1 (by decide +kernel) (one (one x54_15_0_0.down))
theorem c54_24 : Cut p54 24 9 12 := lat 702022711 0 407443724779630254096384 577873260 236612268 1 795408087577058872642403884859392 465410443 1 1 (by decide +kernel) (one (one x54_24_0_0.down))
theorem c54_33 : Cut p54 33 9 11 := top (Z:=2) (by decide +kernel) (more (one x54_33_0_0.down) x54_33_1_0.down)
theorem t54 : Target 54 := endLow (P:=p54) (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p54) (D:=6) (T:=4) (by decide) (by decide +kernel)) c54_6) c54_15) c54_24) c54_33) (by decide +kernel)
def p56 : Case := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786⟩
def j56_3 : Job := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786,9765625000,9999999999,10000000000,8162216,7595486,9765625⟩

def x56_3_0_0 : PLift (Cover j56_3 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x56_3_0_1 : PLift (Cover j56_3 0 1 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x56_3_0_2 : PLift (Cover j56_3 0 2 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j56_10 : Job := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786,449474980000000000,1303881824898383871,1000000000000000000,33706231,13737374,44947498⟩

def x56_10_0_0 : PLift (Cover j56_10 0 0 8 10 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j56_18 : Job := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786,35683532000000000000000000,139064989611928406403842047,100000000000000000000000000,18908991,14910703,35683532⟩

def x56_18_0_0 : PLift (Cover j56_18 0 0 8 10 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j56_26 : Job := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786,3229045400000000000000000000000000,10000000005385161182576825405014015,10000000000000000000000000000000000,11327317,17939141,32290454⟩

def x56_26_0_0 : PLift (Cover j56_26 0 0 8 10 0) := ⟨(sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j56_34 : Job := ⟨56,1642753923497018487718965407645696,14784785311473166389470688668811264,27956786,10000000000000000000000000000000000,13142031387976147901751723261165567,14784785311473166389470688668811264,1,0,45671926166590716193865151022383844364247891968⟩

def x56_34_0_0 : PLift (Cover j56_34 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
theorem c56_3 : Cut p56 3 7 9 := lat 9765625 0 0 14438266905735514052217469403136 8162216 1604251878415057116913052155904 0 7595486 1 3 (by decide +kernel) (one (more (more (one x56_3_0_0.down) x56_3_0_1.down) x56_3_0_2.down))
theorem c56_10 : Cut p56 10 8 10 := lat 44947498 0 16951017472 664539108217869523344401 33706231 73837678690874391482712 303881824898383872 13737374 1 1 (by decide +kernel) (one (one x56_10_0_0.down))
theorem c56_18 : Cut p56 18 8 10 := lat 35683532 0 1782175564140904448 5275733597750827 18908991 586192621972315 39064989611928406403842048 14910703 1 1 (by decide +kernel) (one (one x56_18_0_0.down))
theorem c56_26 : Cut p56 26 8 10 := lat 32290454 48466450643191428645126144 0 47740743 11327317 5304527 5385161182576825405014016 17939141 1 1 (by decide +kernel) (one (one x56_26_0_0.down))
theorem c56_34 : Cut p56 34 8 9 := top (Z:=1) (by decide +kernel) (one x56_34_0_0.down)
theorem t56 : Target 56 := endLow (P:=p56) (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p56) (D:=3) (T:=3) (by decide) (by decide +kernel)) c56_3) c56_10) c56_18) c56_26) c56_34) (by decide +kernel)
def p58 : Case := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511⟩
def j58_3 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,9765625000,9999999999,10000000000,6400063,7595486,9765625⟩

def x58_3_0_0 : PLift (Cover j58_3 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x58_3_0_1 : PLift (Cover j58_3 0 1 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j58_10 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,82522870000000000,10296626835685375,10000000000000000,2510112,7774701,8252287⟩

def x58_10_0_0 : PLift (Cover j58_10 0 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_0_1 : PLift (Cover j58_10 0 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_1_0 : PLift (Cover j58_10 1 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_1_1 : PLift (Cover j58_10 1 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_2_0 : PLift (Cover j58_10 2 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_2_1 : PLift (Cover j58_10 2 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_3_0 : PLift (Cover j58_10 3 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_3_1 : PLift (Cover j58_10 3 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_4_0 : PLift (Cover j58_10 4 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_4_1 : PLift (Cover j58_10 4 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_5_0 : PLift (Cover j58_10 5 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_5_1 : PLift (Cover j58_10 5 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_6_0 : PLift (Cover j58_10 6 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_6_1 : PLift (Cover j58_10 6 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_7_0 : PLift (Cover j58_10 7 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_7_1 : PLift (Cover j58_10 7 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_8_0 : PLift (Cover j58_10 8 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_10_8_1 : PLift (Cover j58_10 8 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩
def j58_16 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,97186410000000000000000,11111111130622287413247,10000000000000000000000,2778317,4010694,9718641⟩

def x58_16_0_0 : PLift (Cover j58_16 0 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_0_1 : PLift (Cover j58_16 0 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_1_0 : PLift (Cover j58_16 1 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_1_1 : PLift (Cover j58_16 1 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_2_0 : PLift (Cover j58_16 2 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_2_1 : PLift (Cover j58_16 2 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_3_0 : PLift (Cover j58_16 3 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_3_1 : PLift (Cover j58_16 3 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_4_0 : PLift (Cover j58_16 4 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_4_1 : PLift (Cover j58_16 4 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_5_0 : PLift (Cover j58_16 5 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_5_1 : PLift (Cover j58_16 5 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_6_0 : PLift (Cover j58_16 6 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_6_1 : PLift (Cover j58_16 6 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_7_0 : PLift (Cover j58_16 7 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_7_1 : PLift (Cover j58_16 7 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_8_0 : PLift (Cover j58_16 8 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_8_1 : PLift (Cover j58_16 8 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_9_0 : PLift (Cover j58_16 9 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_16_9_1 : PLift (Cover j58_16 9 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩
def j58_22 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,178647490000000000000000000000,166666666790215983867845148671,100000000000000000000000000000,975545,7289525,17864749⟩

def x58_22_0_0 : PLift (Cover j58_22 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x58_22_1_0 : PLift (Cover j58_22 1 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j58_29 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,420225500000000000000000000000000000,144444444691824881083919471164784639,100000000000000000000000000000000000,302589,2200102,4202255⟩

def x58_29_0_0 : PLift (Cover j58_29 0 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_0_1 : PLift (Cover j58_29 0 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_0_2 : PLift (Cover j58_29 0 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_0_3 : PLift (Cover j58_29 0 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_1_0 : PLift (Cover j58_29 1 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_1_1 : PLift (Cover j58_29 1 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_1_2 : PLift (Cover j58_29 1 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_1_3 : PLift (Cover j58_29 1 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_2_0 : PLift (Cover j58_29 2 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_2_1 : PLift (Cover j58_29 2 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_2_2 : PLift (Cover j58_29 2 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_2_3 : PLift (Cover j58_29 2 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_3_0 : PLift (Cover j58_29 3 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_3_1 : PLift (Cover j58_29 3 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_3_2 : PLift (Cover j58_29 3 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_3_3 : PLift (Cover j58_29 3 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_4_0 : PLift (Cover j58_29 4 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_4_1 : PLift (Cover j58_29 4 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_4_2 : PLift (Cover j58_29 4 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x58_29_4_3 : PLift (Cover j58_29 4 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩
def j58_35 : Job := ⟨58,3199866632452173458088315935260672,28798799692069561122794843417346048,14352511,100000000000000000000000000000000000,25598933059617387664706527482085375,28798799692069561122794843417346048,1,0,45671926166590716193865151022383844364247891968⟩

def x58_35_0_0 : PLift (Cover j58_35 0 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x58_35_1_0 : PLift (Cover j58_35 1 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x58_35_2_0 : PLift (Cover j58_35 2 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x58_35_3_0 : PLift (Cover j58_35 3 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩
theorem c58_3 : Cut p58 3 7 10 := lat 9765625 0 0 28123827824286680783979339274752 6400063 3124869758254075642664371030528 0 7595486 1 2 (by decide +kernel) (one (more (one x58_3_0_0.down) x58_3_0_1.down))
theorem c58_10 : Cut p58 10 6 7 := lat 8252287 0 366411776 23765596031446964234934529 2510112 2640621781271884914992726 296626835685376 7774701 9 2 (by decide +kernel) (more (more (more (more (more (more (more (more (one (more (one x58_10_0_0.down) x58_10_0_1.down)) (more (one x58_10_1_0.down) x58_10_1_1.down)) (more (one x58_10_2_0.down) x58_10_2_1.down)) (more (one x58_10_3_0.down) x58_10_3_1.down)) (more (one x58_10_4_0.down) x58_10_4_1.down)) (more (one x58_10_5_0.down) x58_10_5_1.down)) (more (one x58_10_6_0.down) x58_10_6_1.down)) (more (one x58_10_7_0.down) x58_10_7_1.down)) (more (one x58_10_8_0.down) x58_10_8_1.down))
theorem c58_16 : Cut p58 16 6 7 := lat 9718641 175600586719232 0 27988519543813461158 2778317 3109835504868162351 1111111130622287413248 4010694 10 2 (by decide +kernel) (more (more (more (more (more (more (more (more (more (one (more (one x58_16_0_0.down) x58_16_0_1.down)) (more (one x58_16_1_0.down) x58_16_1_1.down)) (more (one x58_16_2_0.down) x58_16_2_1.down)) (more (one x58_16_3_0.down) x58_16_3_1.down)) (more (one x58_16_4_0.down) x58_16_4_1.down)) (more (one x58_16_5_0.down) x58_16_5_1.down)) (more (one x58_16_6_0.down) x58_16_6_1.down)) (more (one x58_16_7_0.down) x58_16_7_1.down)) (more (one x58_16_8_0.down) x58_16_8_1.down)) (more (one x58_16_9_0.down) x58_16_9_1.down))
theorem c58_22 : Cut p58 22 7 10 := lat 17864749 1111943854810606338048 0 5144833280001 975545 571648142223 66666666790215983867845148672 7289525 2 1 (by decide +kernel) (more (one (one x58_22_0_0.down)) (one x58_22_1_0.down))
theorem c58_29 : Cut p58 29 6 7 := lat 4202255 2226423929755275240483061760 0 1210199 302589 134467 44444444691824881083919471164784640 2200102 5 4 (by decide +kernel) (more (more (more (more (one (more (more (more (one x58_29_0_0.down) x58_29_0_1.down) x58_29_0_2.down) x58_29_0_3.down)) (more (more (more (one x58_29_1_0.down) x58_29_1_1.down) x58_29_1_2.down) x58_29_1_3.down)) (more (more (more (one x58_29_2_0.down) x58_29_2_1.down) x58_29_2_2.down) x58_29_2_3.down)) (more (more (more (one x58_29_3_0.down) x58_29_3_1.down) x58_29_3_2.down) x58_29_3_3.down)) (more (more (more (one x58_29_4_0.down) x58_29_4_1.down) x58_29_4_2.down) x58_29_4_3.down))
theorem c58_35 : Cut p58 35 7 8 := top (Z:=4) (by decide +kernel) (more (more (more (one x58_35_0_0.down) x58_35_1_0.down) x58_35_2_0.down) x58_35_3_0.down)
theorem t58 : Target 58 := endLow (P:=p58) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p58) (D:=3) (T:=3) (by decide) (by decide +kernel)) c58_3) c58_10) c58_16) c58_22) c58_29) c58_35) (by decide +kernel)
def p59 : Case := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216⟩
def j59_0 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,10000000,9999999,10000000,4581651,1111111,10000000⟩

def x59_0_0_0 : PLift (Cover j59_0 0 0 7 9 1) := ⟨(leaf (by decide +kernel))⟩

def x59_0_0_1 : PLift (Cover j59_0 0 1 7 9 1) := ⟨(leaf (by decide +kernel))⟩
def j59_7 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,107647130000000,1111111116642692,1000000000000000,1921977,5766843,10764713⟩

def x59_7_0_0 : PLift (Cover j59_7 0 0 8 9 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j59_15 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,15225049000000000000000,16666666686977738777588,10000000000000000000000,6125164,7758262,15225049⟩

def x59_15_0_0 : PLift (Cover j59_15 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x59_15_1_0 : PLift (Cover j59_15 1 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j59_22 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,115112770000000000000000000000,146783807150345264440240073391,100000000000000000000000000000,9806421,4073489,11511277⟩

def x59_22_0_0 : PLift (Cover j59_22 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x59_22_1_0 : PLift (Cover j59_22 1 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j59_29 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,366859700000000000000000000000000000,151572670445071781378832781946904111,100000000000000000000000000000000000,477636,443749,3668597⟩

def x59_29_0_0 : PLift (Cover j59_29 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_0_1 : PLift (Cover j59_29 0 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_0_2 : PLift (Cover j59_29 0 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_1_0 : PLift (Cover j59_29 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_1_1 : PLift (Cover j59_29 1 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_1_2 : PLift (Cover j59_29 1 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_2_0 : PLift (Cover j59_29 2 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_2_1 : PLift (Cover j59_29 2 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_2_2 : PLift (Cover j59_29 2 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_3_0 : PLift (Cover j59_29 3 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_3_1 : PLift (Cover j59_29 3 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x59_29_3_2 : PLift (Cover j59_29 3 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j59_35 : Job := ⟨59,4427802296687944448870629796529539,39850220670191500039835668168765851,10372216,100000000000000000000000000000000000,35422418373503555590965038372236311,39850220670191500039835668168765851,1,0,45671926166590716193865151022383844364247891968⟩

def x59_35_0_0 : PLift (Cover j59_35 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x59_35_1_0 : PLift (Cover j59_35 1 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x59_35_2_0 : PLift (Cover j59_35 2 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
theorem c59_0 : Cut p59 0 7 10 := lat 10000000 0 0 39850220670191500039835668168765851 4581651 4427802296687944448870629796529539 0 1111111 1 2 (by decide +kernel) (one (more (one x59_0_0_0.down) x59_0_0_1.down))
theorem c59_7 : Cut p59 7 8 9 := lat 10764713 49784237 0 428976188501279152968319535 1921977 47664020944586572552035504 111111116642693 5766843 1 1 (by decide +kernel) (one (one x59_7_0_0.down))
theorem c59_15 : Cut p59 15 7 9 := lat 15225049 182799648998301 0 60672156236447842749 6125164 6741350692938649195 6666666686977738777589 7758262 2 1 (by decide +kernel) (more (one (one x59_15_0_0.down)) (one x59_15_1_0.down))
theorem c59_22 : Cut p59 22 7 9 := lat 11511277 0 4059410770746459001727 4587269286457 9806421 509696587385 46783807150345264440240073392 4073489 2 1 (by decide +kernel) (more (one (one x59_22_0_0.down)) (one x59_22_1_0.down))
theorem c59_29 : Cut p59 29 6 8 := lat 3668597 0 2526471641012736929894681047 1461944 477636 162439 51572670445071781378832781946904112 443749 4 3 (by decide +kernel) (more (more (more (one (more (more (one x59_29_0_0.down) x59_29_0_1.down) x59_29_0_2.down)) (more (more (one x59_29_1_0.down) x59_29_1_1.down) x59_29_1_2.down)) (more (more (one x59_29_2_0.down) x59_29_2_1.down) x59_29_2_2.down)) (more (more (one x59_29_3_0.down) x59_29_3_1.down) x59_29_3_2.down))
theorem c59_35 : Cut p59 35 7 9 := top (Z:=3) (by decide +kernel) (more (more (one x59_35_0_0.down) x59_35_1_0.down) x59_35_2_0.down)
theorem t59 : Target 59 := endLow (P:=p59) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p59) c59_0) c59_7) c59_15) c59_22) c59_29) c59_35) (by decide +kernel)
def p61 : Case := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451⟩
def j61_0 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,10000000,9999999,10000000,7711429,1111111,10000000⟩

def x61_0_0_0 : PLift (Cover j61_0 0 0 7 10 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j61_7 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,81185940000000,121212599748145,100000000000000,6747061,1206851,8118594⟩

def x61_7_0_0 : PLift (Cover j61_7 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j61_14 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,524468700000000000000,1518259442472717090582,1000000000000000000000,2752138,3963828,5244687⟩

def x61_14_0_0 : PLift (Cover j61_14 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x61_14_0_1 : PLift (Cover j61_14 0 1 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j61_21 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,5000605000000000000000000000,16934705721121348009191291444,10000000000000000000000000000,4048894,4629579,5000605⟩

def x61_21_0_0 : PLift (Cover j61_21 0 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x61_21_0_1 : PLift (Cover j61_21 0 1 7 8 0) := ⟨(leaf (by decide +kernel))⟩
def j61_28 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,60573960000000000000000000000000000,166059623682218190858419920286303763,100000000000000000000000000000000000,4540141,4040847,6057396⟩

def x61_28_0_0 : PLift (Cover j61_28 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j61_35 : Job := ⟨61,8341936223273428359616333847680741,75077426009460855236547004629126669,5505451,100000000000000000000000000000000000,66735489786187426876930670781445927,75077426009460855236547004629126669,1,0,45671926166590716193865151022383844364247891968⟩

def x61_35_0_0 : PLift (Cover j61_35 0 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩

def x61_35_1_0 : PLift (Cover j61_35 1 0 7 8 0) := ⟨(leaf (by decide +kernel))⟩
theorem c61_0 : Cut p61 0 7 11 := lat 10000000 0 0 75077426009460855236547004629126669 7711429 8341936223273428359616333847680741 0 1111111 1 1 (by decide +kernel) (one (one x61_0_0_0.down))
theorem c61_7 : Cut p61 7 7 10 := lat 8118594 0 183386 6095231403358528425582990925 6747061 677247933706503158398110103 21212599748146 1206851 1 1 (by decide +kernel) (one (one x61_7_0_0.down))
theorem c61_14 : Cut p61 14 7 9 := lat 5244687 0 67320462257603 393757600185281224468 2752138 43750844465031247164 518259442472717090583 3963828 1 2 (by decide +kernel) (one (more (one x61_14_0_0.down) x61_14_0_1.down))
theorem c61_21 : Cut p61 21 7 8 := lat 5000605 0 153134083433966634745 37543255189004 4048894 4171472798779 6934705721121348009191291445 4629579 1 2 (by decide +kernel) (one (more (one x61_21_0_0.down) x61_21_0_1.down))
theorem c61_28 : Cut p61 28 7 10 := lat 6057396 0 4146666438879652453368293924 4547737 4540141 505305 66059623682218190858419920286303764 4040847 1 1 (by decide +kernel) (one (one x61_28_0_0.down))
theorem c61_35 : Cut p61 35 7 8 := top (Z:=2) (by decide +kernel) (more (one x61_35_0_0.down) x61_35_1_0.down)
theorem t61 : Target 61 := endLow (P:=p61) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p61) c61_0) c61_7) c61_14) c61_21) c61_28) c61_35) (by decide +kernel)
def p62 : Case := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199⟩
def j62_3 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,1953125000,999999999,1000000000,852116,1736111,1953125⟩

def x62_3_0_0 : PLift (Cover j62_3 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_3_0_1 : PLift (Cover j62_3 0 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_3_0_2 : PLift (Cover j62_3 0 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_3_1_0 : PLift (Cover j62_3 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_3_1_1 : PLift (Cover j62_3 1 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_3_1_2 : PLift (Cover j62_3 1 2 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j62_9 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,2239481000000000,1333333333901311,1000000000000000,1637637,698277,2239481⟩

def x62_9_0_0 : PLift (Cover j62_9 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_9_0_1 : PLift (Cover j62_9 0 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_9_1_0 : PLift (Cover j62_9 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_9_1_1 : PLift (Cover j62_9 1 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_9_2_0 : PLift (Cover j62_9 2 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_9_2_1 : PLift (Cover j62_9 2 1 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j62_15 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,6876067000000000000000,17777777780163054403583,10000000000000000000000,1954498,2299872,6876067⟩

def x62_15_0_0 : PLift (Cover j62_15 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j62_22 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,71200430000000000000000000000,11478507631118192623957311487,10000000000000000000000000000,5269172,2404841,7120043⟩

def x62_22_0_0 : PLift (Cover j62_22 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_1_0 : PLift (Cover j62_22 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_2_0 : PLift (Cover j62_22 2 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_3_0 : PLift (Cover j62_22 3 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_4_0 : PLift (Cover j62_22 4 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_5_0 : PLift (Cover j62_22 5 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_6_0 : PLift (Cover j62_22 6 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x62_22_7_0 : PLift (Cover j62_22 7 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j62_28 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,100841530000000000000000000000000000,178433647938552781754747197939253247,100000000000000000000000000000000000,9292273,8635110,10084153⟩

def x62_28_0_0 : PLift (Cover j62_28 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x62_28_1_0 : PLift (Cover j62_28 1 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j62_35 : Job := ⟨62,11361668153983839080134359106715648,102255013385854551721209231960440832,4042199,100000000000000000000000000000000000,90893345231870712641074872853725183,102255013385854551721209231960440832,1,0,45671926166590716193865151022383844364247891968⟩

def x62_35_0_0 : PLift (Cover j62_35 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
theorem c62_3 : Cut p62 3 6 8 := lat 1953125 0 0 199716823019247171330486781172736 852116 22190758113249685703387420130304 0 1736111 2 3 (by decide +kernel) (more (one (more (more (one x62_3_0_0.down) x62_3_0_1.down) x62_3_0_2.down)) (more (more (one x62_3_1_0.down) x62_3_1_1.down) x62_3_1_2.down))
theorem c62_9 : Cut p62 9 6 8 := lat 2239481 5111808 0 228998159632366937343165372 1637637 25444239959151881927018375 333333333901312 698277 3 2 (by decide +kernel) (more (more (one (more (one x62_9_0_0.down) x62_9_0_1.down)) (more (one x62_9_1_0.down) x62_9_1_1.down)) (more (one x62_9_2_0.down) x62_9_2_1.down))
theorem c62_15 : Cut p62 15 7 10 := lat 6876067 21467489632256 0 70311232312703274989 1954498 7812359145855919444 7777777780163054403584 2299872 1 1 (by decide +kernel) (one (one x62_15_0_0.down))
theorem c62_22 : Cut p62 22 6 8 := lat 7120043 0 733743555313022795776 72806009227286 5269172 8089556580810 1478507631118192623957311488 2404841 8 1 (by decide +kernel) (more (more (more (more (more (more (more (one (one x62_22_0_0.down)) (one x62_22_1_0.down)) (one x62_22_2_0.down)) (one x62_22_3_0.down)) (one x62_22_4_0.down)) (one x62_22_5_0.down)) (one x62_22_6_0.down)) (one x62_22_7_0.down))
theorem c62_28 : Cut p62 28 7 9 := lat 10084153 0 5335303087240101575297335296 10311552 9292273 1145729 78433647938552781754747197939253248 8635110 2 1 (by decide +kernel) (more (one (one x62_28_0_0.down)) (one x62_28_1_0.down))
theorem c62_35 : Cut p62 35 7 10 := top (Z:=1) (by decide +kernel) (one x62_35_0_0.down)
theorem t62 : Target 62 := endLow (P:=p62) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p62) (D:=3) (T:=3) (by decide) (by decide +kernel)) c62_3) c62_9) c62_15) c62_22) c62_28) c62_35) (by decide +kernel)
def p63 : Case := ⟨63,0,15398217140735709790332844752065727,26843048⟩
def j63_0 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,10000000,9999999,10000000,7449663,0,10000000⟩

def x63_0_0_0 : PLift (Cover j63_0 0 0 7 10 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_0_0_1 : PLift (Cover j63_0 0 1 7 10 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_0_0_2 : PLift (Cover j63_0 0 2 7 10 1) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j63_7 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,277465270000000,99999999999999,100000000000000,4987229,0,27746527⟩

def x63_7_0_0 : PLift (Cover j63_7 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_7_1_0 : PLift (Cover j63_7 1 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_7_2_0 : PLift (Cover j63_7 2 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j63_14 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,4463879900000000000000,999999999999999999999,1000000000000000000000,19378524,0,44638799⟩

def x63_14_0_0 : PLift (Cover j63_14 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x63_14_1_0 : PLift (Cover j63_14 1 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x63_14_2_0 : PLift (Cover j63_14 2 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x63_14_3_0 : PLift (Cover j63_14 3 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩

def x63_14_4_0 : PLift (Cover j63_14 4 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j63_21 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,2448547000000000000000000000,999999999999999999999999999,1000000000000000000000000000,1947942,0,2448547⟩

def x63_21_0_0 : PLift (Cover j63_21 0 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_1 : PLift (Cover j63_21 0 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_2 : PLift (Cover j63_21 0 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_3 : PLift (Cover j63_21 0 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_4 : PLift (Cover j63_21 0 4 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_5 : PLift (Cover j63_21 0 5 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_6 : PLift (Cover j63_21 0 6 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_7 : PLift (Cover j63_21 0 7 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_8 : PLift (Cover j63_21 0 8 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_9 : PLift (Cover j63_21 0 9 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_0_10 : PLift (Cover j63_21 0 10 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_0 : PLift (Cover j63_21 1 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_1 : PLift (Cover j63_21 1 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_2 : PLift (Cover j63_21 1 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_3 : PLift (Cover j63_21 1 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_4 : PLift (Cover j63_21 1 4 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_5 : PLift (Cover j63_21 1 5 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_6 : PLift (Cover j63_21 1 6 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_7 : PLift (Cover j63_21 1 7 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_8 : PLift (Cover j63_21 1 8 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_9 : PLift (Cover j63_21 1 9 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_1_10 : PLift (Cover j63_21 1 10 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_0 : PLift (Cover j63_21 2 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_1 : PLift (Cover j63_21 2 1 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_2 : PLift (Cover j63_21 2 2 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_3 : PLift (Cover j63_21 2 3 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_4 : PLift (Cover j63_21 2 4 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_5 : PLift (Cover j63_21 2 5 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_6 : PLift (Cover j63_21 2 6 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_7 : PLift (Cover j63_21 2 7 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_8 : PLift (Cover j63_21 2 8 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_9 : PLift (Cover j63_21 2 9 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x63_21_2_10 : PLift (Cover j63_21 2 10 6 7 0) := ⟨(leaf (by decide +kernel))⟩
def j63_27 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,36245037000000000000000000000000000,19769904724275719433487905817438746,10000000000000000000000000000000000,24824057,11420980,36245037⟩

def x63_27_0_0 : PLift (Cover j63_27 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_27_1_0 : PLift (Cover j63_27 1 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_27_2_0 : PLift (Cover j63_27 2 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩

def x63_27_3_0 : PLift (Cover j63_27 3 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j63_34 : Job := ⟨63,0,15398217140735709790332844752065727,26843048,10000000000000000000000000000000000,15398217140735709790332844752065726,15398217140735709790332844752065727,1,0,45671926166590716193865151022383844364247891968⟩

def x63_34_0_0 : PLift (Cover j63_34 0 0 8 11 0) := ⟨(sp (sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))) (sp (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))))⟩
theorem c63_0 : Cut p63 0 7 11 := lat 10000000 0 0 15398217140735709790332844752065727 7449663 0 0 0 1 3 (by decide +kernel) (one (more (more (one x63_0_0_0.down) x63_0_0_1.down) x63_0_0_2.down))
theorem c63_7 : Cut p63 7 7 10 := lat 27746527 19871 0 4272470476472861715616346159 4987229 0 0 0 3 1 (by decide +kernel) (more (more (one (one x63_7_0_0.down)) (one x63_7_1_0.down)) (one x63_7_2_0.down))
theorem c63_14 : Cut p63 14 7 9 := lat 44638799 14333177658127 0 687357919903656061453 19378524 0 0 0 5 1 (by decide +kernel) (more (more (more (more (one (one x63_14_0_0.down)) (one x63_14_1_0.down)) (one x63_14_2_0.down)) (one x63_14_3_0.down)) (one x63_14_4_0.down))
theorem c63_21 : Cut p63 21 6 7 := lat 2448547 9883980863720351331 0 37703258385297 1947942 0 0 0 3 11 (by decide +kernel) (more (more (one (more (more (more (more (more (more (more (more (more (more (one x63_21_0_0.down) x63_21_0_1.down) x63_21_0_2.down) x63_21_0_3.down) x63_21_0_4.down) x63_21_0_5.down) x63_21_0_6.down) x63_21_0_7.down) x63_21_0_8.down) x63_21_0_9.down) x63_21_0_10.down)) (more (more (more (more (more (more (more (more (more (more (one x63_21_1_0.down) x63_21_1_1.down) x63_21_1_2.down) x63_21_1_3.down) x63_21_1_4.down) x63_21_1_5.down) x63_21_1_6.down) x63_21_1_7.down) x63_21_1_8.down) x63_21_1_9.down) x63_21_1_10.down)) (more (more (more (more (more (more (more (more (more (more (one x63_21_2_0.down) x63_21_2_1.down) x63_21_2_2.down) x63_21_2_3.down) x63_21_2_4.down) x63_21_2_5.down) x63_21_2_6.down) x63_21_2_7.down) x63_21_2_8.down) x63_21_2_9.down) x63_21_2_10.down))
theorem c63_27 : Cut p63 27 7 10 := lat 36245037 0 8571876200353878101546899 55810895 24824057 1 9769904724275719433487905817438747 11420980 4 1 (by decide +kernel) (more (more (more (one (one x63_27_0_0.down)) (one x63_27_1_0.down)) (one x63_27_2_0.down)) (one x63_27_3_0.down))
theorem c63_34 : Cut p63 34 8 11 := top (Z:=1) (by decide +kernel) (one x63_34_0_0.down)
theorem t63 : Target 63 := endLow (P:=p63) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p63) c63_0) c63_7) c63_14) c63_21) c63_27) c63_34) (by decide +kernel)
def p64 : Case := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263⟩
def j64_3 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,1953125000,999999999,1000000000,1821227,1736111,1953125⟩

def x64_3_0_0 : PLift (Cover j64_3 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_3_0_1 : PLift (Cover j64_3 0 1 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_3_1_0 : PLift (Cover j64_3 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_3_1_1 : PLift (Cover j64_3 1 1 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j64_9 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,2815705000000000,1035528335851519,1000000000000000,700608,79320,2815705⟩

def x64_9_0_0 : PLift (Cover j64_9 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_9_1_0 : PLift (Cover j64_9 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_9_2_0 : PLift (Cover j64_9 2 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_9_3_0 : PLift (Cover j64_9 3 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j64_15 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,2321762000000000000000,1111111126709165883391,1000000000000000000000,33427,1028180,2321762⟩

def x64_15_0_0 : PLift (Cover j64_15 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_15_1_0 : PLift (Cover j64_15 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x64_15_2_0 : PLift (Cover j64_15 2 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j64_21 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,4190069000000000000000000000,13333333403407105284326293503,10000000000000000000000000000,1434463,452972,4190069⟩

def x64_21_0_0 : PLift (Cover j64_21 0 0 7 10 0) := ⟨(sp (leaf (by decide +kernel)) (leaf (by decide +kernel)))⟩
def j64_28 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,43745760000000000000000000000000000,111111112591568374301960422677282815,100000000000000000000000000000000000,1126187,360932,4374576⟩

def x64_28_0_0 : PLift (Cover j64_28 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
def j64_35 : Job := ⟨64,20769187434139310514121985316880384,186922686907253794627097867851923456,2211263,100000000000000000000000000000000000,166153499473114484112975882535043071,186922686907253794627097867851923456,1,0,45671926166590716193865151022383844364247891968⟩

def x64_35_0_0 : PLift (Cover j64_35 0 0 7 9 0) := ⟨(leaf (by decide +kernel))⟩
theorem c64_3 : Cut p64 3 6 9 := lat 1953125 0 0 365083372865730067631050523148288 1821227 40564819207303340847894502572032 0 1736111 2 2 (by decide +kernel) (more (one (more (one x64_3_0_0.down) x64_3_0_1.down)) (more (one x64_3_1_0.down) x64_3_1_1.down))
theorem c64_9 : Cut p64 9 6 9 := lat 2815705 0 134676480 526319144138189045800492602 700608 58479904904243227311165845 35528335851520 79320 4 1 (by decide +kernel) (more (more (more (one (one x64_9_0_0.down)) (one x64_9_1_0.down)) (one x64_9_2_0.down)) (one x64_9_3_0.down))
theorem c64_15 : Cut p64 15 6 9 := lat 2321762 140382492950528 0 433989991399159384721 33427 48221110155462153858 111111126709165883392 1028180 3 1 (by decide +kernel) (more (more (one (one x64_15_0_0.down)) (one x64_15_1_0.down)) (one x64_15_2_0.down))
theorem c64_21 : Cut p64 21 7 10 := lat 4190069 630663947558936641536 0 78321895580679 1434463 8702432842298 3333333403407105284326293504 452972 1 1 (by decide +kernel) (one (one x64_21_0_0.down))
theorem c64_28 : Cut p64 28 7 9 := lat 4374576 13324115368717643804095545344 0 8177075 1126187 908564 11111112591568374301960422677282816 360932 1 1 (by decide +kernel) (one (one x64_28_0_0.down))
theorem c64_35 : Cut p64 35 7 9 := top (Z:=1) (by decide +kernel) (one x64_35_0_0.down)
theorem t64 : Target 64 := endLow (P:=p64) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p64) (D:=3) (T:=3) (by decide) (by decide +kernel)) c64_3) c64_9) c64_15) c64_21) c64_28) c64_35) (by decide +kernel)
def p67 : Case := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059⟩
def j67_0 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,1000000,999999,1000000,320763,111111,1000000⟩

def x67_0_0_0 : PLift (Cover j67_0 0 0 6 10 1) := ⟨(leaf (by decide +kernel))⟩
def j67_6 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,1758937000000,1100091945646,1000000000000,1310859,1222411,1758937⟩

def x67_6_0_0 : PLift (Cover j67_6 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x67_6_1_0 : PLift (Cover j67_6 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j67_12 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,2057999000000000000,1239594877055360168,1000000000000000000,1918563,1875811,2057999⟩

def x67_12_0_0 : PLift (Cover j67_12 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x67_12_1_0 : PLift (Cover j67_12 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x67_12_2_0 : PLift (Cover j67_12 2 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j67_18 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,1061779000000000000000000,1222222223582869278116862,1000000000000000000000000,896943,272581,1061779⟩

def x67_18_0_0 : PLift (Cover j67_18 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x67_18_1_0 : PLift (Cover j67_18 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j67_24 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,707979000000000000000000000000,1486468400537580984801966753548,1000000000000000000000000000000,359306,271190,707979⟩

def x67_24_0_0 : PLift (Cover j67_24 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x67_24_0_1 : PLift (Cover j67_24 0 1 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j67_30 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,3046936000000000000000000000000000000,1000000015626176220186154268813743991,1000000000000000000000000000000000000,11619,2369839,3046936⟩

def x67_30_0_0 : PLift (Cover j67_30 0 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x67_30_1_0 : PLift (Cover j67_30 1 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x67_30_2_0 : PLift (Cover j67_30 2 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩

def x67_30_3_0 : PLift (Cover j67_30 3 0 6 7 0) := ⟨(leaf (by decide +kernel))⟩
def j67_36 : Job := ⟨67,49593099428404263766544428188098203,446337894855638373898899853692883827,926059,1000000000000000000000000000000000000,396744795427234110132355425504785623,446337894855638373898899853692883827,1,0,45671926166590716193865151022383844364247891968⟩

def x67_36_0_0 : PLift (Cover j67_36 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x67_36_1_0 : PLift (Cover j67_36 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x67_36_2_0 : PLift (Cover j67_36 2 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
theorem c67_0 : Cut p67 0 6 11 := lat 1000000 0 0 446337894855638373898899853692883827 320763 49593099428404263766544428188098203 0 111111 1 1 (by decide +kernel) (one (one x67_0_0_0.down))
theorem c67_6 : Cut p67 6 6 9 := lat 1758937 0 11899 785080237763691994470609211955 1310859 87231137529299110496734356884 100091945647 1222411 2 1 (by decide +kernel) (more (one (one x67_6_0_0.down)) (one x67_6_1_0.down))
theorem c67_12 : Cut p67 12 6 8 := lat 2057999 0 101223082173 918562941275008917845562 1918563 102062549030556546427285 239594877055360169 1875811 3 1 (by decide +kernel) (more (more (one (one x67_12_0_0.down)) (one x67_12_1_0.down)) (one x67_12_2_0.down))
theorem c67_18 : Cut p67 18 6 9 := lat 1061779 12245823503051767 0 473912203661924857 896943 52656911517991651 222222223582869278116863 272581 2 1 (by decide +kernel) (more (one (one x67_18_0_0.down)) (one x67_18_1_0.down))
theorem c67_24 : Cut p67 24 6 9 := lat 707979 0 314569219517634198955633 315997856462 359306 35110872941 486468400537580984801966753549 271190 1 2 (by decide +kernel) (one (more (one x67_24_0_0.down) x67_24_0_1.down))
theorem c67_30 : Cut p67 30 6 7 := lat 3046936 140635585981675388419323695928 0 1359963 11619 151107 15626176220186154268813743992 2369839 4 1 (by decide +kernel) (more (more (more (one (one x67_30_0_0.down)) (one x67_30_1_0.down)) (one x67_30_2_0.down)) (one x67_30_3_0.down))
theorem c67_36 : Cut p67 36 6 8 := top (Z:=3) (by decide +kernel) (more (more (one x67_36_0_0.down) x67_36_1_0.down) x67_36_2_0.down)
theorem t67 : Target 67 := endLow (P:=p67) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p67) c67_0) c67_6) c67_12) c67_18) c67_24) c67_30) c67_36) (by decide +kernel)
def p68 : Case := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861⟩
def j68_2 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,7812500,9999999,10000000,42356,17361,78125⟩

def x68_2_0_0 : PLift (Cover j68_2 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_1 : PLift (Cover j68_2 0 1 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_2 : PLift (Cover j68_2 0 2 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_3 : PLift (Cover j68_2 0 3 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_4 : PLift (Cover j68_2 0 4 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_5 : PLift (Cover j68_2 0 5 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_6 : PLift (Cover j68_2 0 6 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_7 : PLift (Cover j68_2 0 7 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x68_2_0_8 : PLift (Cover j68_2 0 8 5 7 0) := ⟨(leaf (by decide +kernel))⟩
def j68_7 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,7227170000000,1933106589695,1000000000000,530879,635978,722717⟩

def x68_7_0_0 : PLift (Cover j68_7 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_1_0 : PLift (Cover j68_7 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_2_0 : PLift (Cover j68_7 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_3_0 : PLift (Cover j68_7 3 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_4_0 : PLift (Cover j68_7 4 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_5_0 : PLift (Cover j68_7 5 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_6_0 : PLift (Cover j68_7 6 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_7_7_0 : PLift (Cover j68_7 7 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j68_12 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,1332543000000000000,1608309346411741183,1000000000000000000,690065,943886,1332543⟩

def x68_12_0_0 : PLift (Cover j68_12 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x68_12_1_0 : PLift (Cover j68_12 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j68_18 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,1162947000000000000000000,1111111190937404646096895,1000000000000000000000000,317,129181,1162947⟩

def x68_18_0_0 : PLift (Cover j68_18 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x68_18_1_0 : PLift (Cover j68_18 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j68_24 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,781423000000000000000000000000,1143137013350463951943315226623,1000000000000000000000000000000,289183,305598,781423⟩

def x68_24_0_0 : PLift (Cover j68_24 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x68_24_1_0 : PLift (Cover j68_24 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j68_30 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,880092000000000000000000000000000000,1111111131082599103888874112345440255,1000000000000000000000000000000000000,496727,140384,880092⟩

def x68_30_0_0 : PLift (Cover j68_30 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩

def x68_30_1_0 : PLift (Cover j68_30 1 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j68_36 : Job := ⟨68,65715730729138450753894037357330432,591441576562246056785046336215973888,698861,1000000000000000000000000000000000000,525725845833107606031152298858643455,591441576562246056785046336215973888,1,0,45671926166590716193865151022383844364247891968⟩

def x68_36_0_0 : PLift (Cover j68_36 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩

def x68_36_1_0 : PLift (Cover j68_36 1 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
theorem c68_2 : Cut p68 2 5 7 := lat 78125 0 0 4620637316892547318633174501687296 42356 513404146321394146514797166854144 0 17361 1 9 (by decide +kernel) (one (more (more (more (more (more (more (more (more (one x68_2_0_0.down) x68_2_0_1.down) x68_2_0_2.down) x68_2_0_3.down) x68_2_0_4.down) x68_2_0_5.down) x68_2_0_6.down) x68_2_0_7.down) x68_2_0_8.down))
theorem c68_7 : Cut p68 7 5 8 := lat 722717 0 413696 427444881888336783421518332971 530879 47493875765370753713502036998 933106589696 635978 8 1 (by decide +kernel) (more (more (more (more (more (more (more (one (one x68_7_0_0.down)) (one x68_7_1_0.down)) (one x68_7_2_0.down)) (one x68_7_3_0.down)) (one x68_7_4_0.down)) (one x68_7_5_0.down)) (one x68_7_6_0.down)) (one x68_7_7_0.down))
theorem c68_12 : Cut p68 12 6 9 := lat 1332543 0 242492637184 788121332756985047246516 690065 87569036972998338582947 608309346411741184 943886 2 1 (by decide +kernel) (more (one (one x68_12_0_0.down)) (one x68_12_1_0.down))
theorem c68_18 : Cut p68 18 6 9 := lat 1162947 718436641814872064 0 687815207138334365 317 76423911904259374 111111190937404646096896 129181 2 1 (by decide +kernel) (more (one (one x68_18_0_0.down)) (one x68_18_1_0.down))
theorem c68_24 : Cut p68 24 6 9 := lat 781423 0 431141263184894963482624 462166051082 289183 51351783454 143137013350463951943315226624 305598 2 1 (by decide +kernel) (more (one (one x68_24_0_0.down)) (one x68_24_1_0.down))
theorem c68_30 : Cut p68 30 6 9 := lat 880092 179743391934999867011108962304 0 520523 496727 57836 111111131082599103888874112345440256 140384 2 1 (by decide +kernel) (more (one (one x68_30_0_0.down)) (one x68_30_1_0.down))
theorem c68_36 : Cut p68 36 6 8 := top (Z:=2) (by decide +kernel) (more (one x68_36_0_0.down) x68_36_1_0.down)
theorem t68 : Target 68 := endLow (P:=p68) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p68) (D:=2) (T:=2) (by decide) (by decide +kernel)) c68_2) c68_7) c68_12) c68_18) c68_24) c68_30) c68_36) (by decide +kernel)
def p71 : Case := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717⟩
def j71_0 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,100000,99999,100000,65519,11111,100000⟩

def x71_0_0_0 : PLift (Cover j71_0 0 0 5 8 1) := ⟨(leaf (by decide +kernel))⟩

def x71_0_0_1 : PLift (Cover j71_0 0 1 5 8 1) := ⟨(leaf (by decide +kernel))⟩

def x71_0_0_2 : PLift (Cover j71_0 0 2 5 8 1) := ⟨(leaf (by decide +kernel))⟩

def x71_0_0_3 : PLift (Cover j71_0 0 3 5 8 1) := ⟨(leaf (by decide +kernel))⟩
def j71_5 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,96029300000,133333334316,100000000000,102167,819538,960293⟩

def x71_5_0_0 : PLift (Cover j71_5 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j71_11 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,4341500000000000,1888888972081134,1000000000000000,38628,4255,43415⟩

def x71_11_0_0 : PLift (Cover j71_11 0 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_1 : PLift (Cover j71_11 0 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_2 : PLift (Cover j71_11 0 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_3 : PLift (Cover j71_11 0 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_4 : PLift (Cover j71_11 0 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_5 : PLift (Cover j71_11 0 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_6 : PLift (Cover j71_11 0 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_0_7 : PLift (Cover j71_11 0 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_0 : PLift (Cover j71_11 1 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_1 : PLift (Cover j71_11 1 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_2 : PLift (Cover j71_11 1 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_3 : PLift (Cover j71_11 1 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_4 : PLift (Cover j71_11 1 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_5 : PLift (Cover j71_11 1 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_6 : PLift (Cover j71_11 1 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_1_7 : PLift (Cover j71_11 1 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_0 : PLift (Cover j71_11 2 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_1 : PLift (Cover j71_11 2 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_2 : PLift (Cover j71_11 2 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_3 : PLift (Cover j71_11 2 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_4 : PLift (Cover j71_11 2 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_5 : PLift (Cover j71_11 2 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_6 : PLift (Cover j71_11 2 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_2_7 : PLift (Cover j71_11 2 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_0 : PLift (Cover j71_11 3 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_1 : PLift (Cover j71_11 3 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_2 : PLift (Cover j71_11 3 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_3 : PLift (Cover j71_11 3 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_4 : PLift (Cover j71_11 3 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_5 : PLift (Cover j71_11 3 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_6 : PLift (Cover j71_11 3 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_3_7 : PLift (Cover j71_11 3 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_0 : PLift (Cover j71_11 4 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_1 : PLift (Cover j71_11 4 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_2 : PLift (Cover j71_11 4 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_3 : PLift (Cover j71_11 4 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_4 : PLift (Cover j71_11 4 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_5 : PLift (Cover j71_11 4 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_6 : PLift (Cover j71_11 4 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x71_11_4_7 : PLift (Cover j71_11 4 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩
def j71_15 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,321385000000000000000,144783830507578263924,100000000000000000000,276408,96406,321385⟩

def x71_15_0_0 : PLift (Cover j71_15 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_15_1_0 : PLift (Cover j71_15 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_15_2_0 : PLift (Cover j71_15 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_15_3_0 : PLift (Cover j71_15 3 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j71_20 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,66568100000000000000000000,144444449999144915347781688,100000000000000000000000000,87800,404765,665681⟩

def x71_20_0_0 : PLift (Cover j71_20 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
def j71_26 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,11518600000000000000000000000000,12189219690413882011608649781129,10000000000000000000000000000000,3013,76121,115186⟩

def x71_26_0_0 : PLift (Cover j71_26 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x71_26_0_1 : PLift (Cover j71_26 0 1 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x71_26_0_2 : PLift (Cover j71_26 0 2 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x71_26_1_0 : PLift (Cover j71_26 1 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x71_26_1_1 : PLift (Cover j71_26 1 1 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x71_26_1_2 : PLift (Cover j71_26 1 2 5 7 0) := ⟨(leaf (by decide +kernel))⟩
def j71_31 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,3619560000000000000000000000000000000,1366050493299552579715220546077128979,1000000000000000000000000000000000000,61151,73090,361956⟩

def x71_31_0_0 : PLift (Cover j71_31 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_31_1_0 : PLift (Cover j71_31 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_31_2_0 : PLift (Cover j71_31 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_31_3_0 : PLift (Cover j71_31 3 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x71_31_4_0 : PLift (Cover j71_31 4 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j71_36 : Job := ⟨71,149248036287203113136096720283566231,1343232326584828018224870482552096079,307717,1000000000000000000000000000000000000,1193984290297624905088773762268529847,1343232326584828018224870482552096079,1,0,45671926166590716193865151022383844364247891968⟩

def x71_36_0_0 : PLift (Cover j71_36 0 0 6 9 0) := ⟨(leaf (by decide +kernel))⟩
theorem c71_0 : Cut p71 0 5 9 := lat 100000 0 0 1343232326584828018224870482552096079 65519 149248036287203113136096720283566231 0 11111 1 4 (by decide +kernel) (one (more (more (more (one x71_0_0_0.down) x71_0_0_1.down) x71_0_0_2.down) x71_0_0_3.down))
theorem c71_5 : Cut p71 5 6 9 := lat 960293 8853 0 12898966005931242521052155503014 102167 1433218445103471391228017278113 33333334317 819538 1 1 (by decide +kernel) (one (one x71_5_0_0.down))
theorem c71_11 : Cut p71 11 4 5 := lat 43415 748730215 0 58316431458680308411232752 38628 6479603495408923156803640 888888972081135 4255 5 8 (by decide +kernel) (more (more (more (more (one (more (more (more (more (more (more (more (one x71_11_0_0.down) x71_11_0_1.down) x71_11_0_2.down) x71_11_0_3.down) x71_11_0_4.down) x71_11_0_5.down) x71_11_0_6.down) x71_11_0_7.down)) (more (more (more (more (more (more (more (one x71_11_1_0.down) x71_11_1_1.down) x71_11_1_2.down) x71_11_1_3.down) x71_11_1_4.down) x71_11_1_5.down) x71_11_1_6.down) x71_11_1_7.down)) (more (more (more (more (more (more (more (one x71_11_2_0.down) x71_11_2_1.down) x71_11_2_2.down) x71_11_2_3.down) x71_11_2_4.down) x71_11_2_5.down) x71_11_2_6.down) x71_11_2_7.down)) (more (more (more (more (more (more (more (one x71_11_3_0.down) x71_11_3_1.down) x71_11_3_2.down) x71_11_3_3.down) x71_11_3_4.down) x71_11_3_5.down) x71_11_3_6.down) x71_11_3_7.down)) (more (more (more (more (more (more (more (one x71_11_4_0.down) x71_11_4_1.down) x71_11_4_2.down) x71_11_4_3.down) x71_11_4_4.down) x71_11_4_5.down) x71_11_4_6.down) x71_11_4_7.down))
theorem c71_15 : Cut p71 15 5 8 := lat 321385 0 35005398349415 4316947212794649526372 276408 479660801421627725153 44783830507578263925 96406 4 1 (by decide +kernel) (more (more (more (one (one x71_15_0_0.down)) (one x71_15_1_0.down)) (one x71_15_2_0.down)) (one x71_15_3_0.down))
theorem c71_20 : Cut p71 20 6 9 := lat 665681 49992304238130035201 0 8941642383933149 87800 993515820437017 44444449999144915347781689 404765 1 1 (by decide +kernel) (one (one x71_20_0_0.down))
theorem c71_26 : Cut p71 26 5 7 := lat 115186 0 107249931403245738955694 15472155877 3013 1719128431 2189219690413882011608649781130 76121 2 3 (by decide +kernel) (more (one (more (more (one x71_26_0_0.down) x71_26_0_1.down) x71_26_0_2.down)) (more (more (one x71_26_1_0.down) x71_26_1_1.down) x71_26_1_2.down))
theorem c71_31 : Cut p71 31 5 8 := lat 361956 0 1338010164601220382626488370524 486191 61151 54022 366050493299552579715220546077128980 73090 5 1 (by decide +kernel) (more (more (more (more (one (one x71_31_0_0.down)) (one x71_31_1_0.down)) (one x71_31_2_0.down)) (one x71_31_3_0.down)) (one x71_31_4_0.down))
theorem c71_36 : Cut p71 36 6 9 := top (Z:=1) (by decide +kernel) (one x71_36_0_0.down)
theorem t71 : Target 71 := endLow (P:=p71) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p71) c71_0) c71_5) c71_11) c71_15) c71_20) c71_26) c71_31) c71_36) (by decide +kernel)
def p72 : Case := ⟨72,0,194678249355036212415530357760196608,2123171⟩
def j72_3 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,1953125000,999999999,1000000000,174764,0,1953125⟩

def x72_3_0_0 : PLift (Cover j72_3 0 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_3_0_1 : PLift (Cover j72_3 0 1 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_3_1_0 : PLift (Cover j72_3 1 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_3_1_1 : PLift (Cover j72_3 1 1 6 10 0) := ⟨(leaf (by decide +kernel))⟩
def j72_9 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,702901000000000,999999999999999,1000000000000000,619018,0,702901⟩

def x72_9_0_0 : PLift (Cover j72_9 0 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_9_0_1 : PLift (Cover j72_9 0 1 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_9_0_2 : PLift (Cover j72_9 0 2 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_9_0_3 : PLift (Cover j72_9 0 3 6 10 0) := ⟨(leaf (by decide +kernel))⟩
def j72_15 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,3193307000000000000000,19685473278355811860479,10000000000000000000000,2197683,995624,3193307⟩

def x72_15_0_0 : PLift (Cover j72_15 0 0 7 11 0) := ⟨(sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j72_22 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,73122710000000000000000000000,99999999999999999999999999999,100000000000000000000000000000,1099209,0,7312271⟩

def x72_22_0_0 : PLift (Cover j72_22 0 0 7 11 0) := ⟨(sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
def j72_29 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,219005000000000000000000000000000000,99999999999999999999999999999999999,100000000000000000000000000000000000,1652351,0,2190050⟩

def x72_29_0_0 : PLift (Cover j72_29 0 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_29_1_0 : PLift (Cover j72_29 1 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩

def x72_29_2_0 : PLift (Cover j72_29 2 0 6 10 0) := ⟨(leaf (by decide +kernel))⟩
def j72_35 : Job := ⟨72,0,194678249355036212415530357760196608,2123171,100000000000000000000000000000000000,194678249355036212415530357760196607,194678249355036212415530357760196608,1,0,45671926166590716193865151022383844364247891968⟩

def x72_35_0_0 : PLift (Cover j72_35 0 0 7 11 0) := ⟨(sp (leaf (by decide +kernel)) (sp (leaf (by decide +kernel)) (leaf (by decide +kernel))))⟩
theorem c72_3 : Cut p72 3 6 10 := lat 1953125 0 0 380230955771555102374082730000384 174764 0 0 0 2 2 (by decide +kernel) (more (one (more (one x72_3_0_0.down) x72_3_0_1.down)) (more (one x72_3_1_0.down) x72_3_1_1.down))
theorem c72_9 : Cut p72 9 6 10 := lat 702901 44040192 0 136839536149904308743088704 619018 0 0 0 1 4 (by decide +kernel) (one (more (more (more (one x72_9_0_0.down) x72_9_0_1.down) x72_9_0_2.down) x72_9_0_3.down))
theorem c72_15 : Cut p72 15 7 11 := lat 3193307 0 148140149702656 62166741641318262236 2197683 1 9685473278355811860480 995624 1 1 (by decide +kernel) (one (one x72_15_0_0.down))
theorem c72_22 : Cut p72 22 7 11 := lat 7312271 4077415330489389023232 0 14235401170896 1099209 0 0 0 1 1 (by decide +kernel) (one (one x72_22_0_0.down))
theorem c72_29 : Cut p72 29 6 10 := lat 2190050 2942999367739987281418649600 0 4263551 1652351 0 0 0 3 1 (by decide +kernel) (more (more (one (one x72_29_0_0.down)) (one x72_29_1_0.down)) (one x72_29_2_0.down))
theorem c72_35 : Cut p72 35 7 11 := top (Z:=1) (by decide +kernel) (one x72_35_0_0.down)
theorem t72 : Target 72 := endLow (P:=p72) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p72) (D:=3) (T:=3) (by decide) (by decide +kernel)) c72_3) c72_9) c72_15) c72_22) c72_29) c72_35) (by decide +kernel)
def p73 : Case := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521⟩
def j73_0 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,100000,99999,100000,10497,11111,100000⟩

def x73_0_0_0 : PLift (Cover j73_0 0 0 5 9 1) := ⟨(leaf (by decide +kernel))⟩

def x73_0_0_1 : PLift (Cover j73_0 0 1 5 9 1) := ⟨(leaf (by decide +kernel))⟩
def j73_5 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,10517300000,13176008418,10000000000,87527,33175,105173⟩

def x73_5_0_0 : PLift (Cover j73_5 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_5_0_1 : PLift (Cover j73_5 0 1 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_5_1_0 : PLift (Cover j73_5 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_5_1_1 : PLift (Cover j73_5 1 1 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_10 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,2998270000000000,1555555746960900,1000000000000000,168562,106239,299827⟩

def x73_10_0_0 : PLift (Cover j73_10 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_10_1_0 : PLift (Cover j73_10 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_10_2_0 : PLift (Cover j73_10 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_10_3_0 : PLift (Cover j73_10 3 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_15 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,184171000000000000000,122222244952113964172,100000000000000000000,94880,142623,184171⟩

def x73_15_0_0 : PLift (Cover j73_15 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_15_1_0 : PLift (Cover j73_15 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_15_2_0 : PLift (Cover j73_15 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_20 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,22950800000000000000000000,17777780357292920545426203,10000000000000000000000000,63593,103544,229508⟩

def x73_20_0_0 : PLift (Cover j73_20 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_20_1_0 : PLift (Cover j73_20 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_20_2_0 : PLift (Cover j73_20 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_25 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,3501350000000000000000000000000,1444444484171032821325335817504,1000000000000000000000000000000,156587,163829,350135⟩

def x73_25_0_0 : PLift (Cover j73_25 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_25_1_0 : PLift (Cover j73_25 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_25_2_0 : PLift (Cover j73_25 2 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x73_25_3_0 : PLift (Cover j73_25 3 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_30 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,293093000000000000000000000000000000,1897814471893581299402268102075588178,1000000000000000000000000000000000000,228110,137335,293093⟩

def x73_30_0_0 : PLift (Cover j73_30 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j73_36 : Job := ⟨73,253008051673084825898093498732416537,2277072465057763433082841488591748833,181521,1000000000000000000000000000000000000,2024064413384678607184747989859332295,2277072465057763433082841488591748833,1,0,45671926166590716193865151022383844364247891968⟩

def x73_36_0_0 : PLift (Cover j73_36 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
theorem c73_0 : Cut p73 0 5 10 := lat 100000 0 0 2277072465057763433082841488591748833 10497 253008051673084825898093498732416537 0 11111 1 2 (by decide +kernel) (one (more (one x73_0_0_0.down) x73_0_0_1.down))
theorem c73_5 : Cut p73 5 5 8 := lat 105173 0 13109 23948654236752015354762168787966 87527 2660961581861335039418018754219 3176008419 33175 2 2 (by decide +kernel) (more (one (more (one x73_5_0_0.down) x73_5_0_1.down)) (more (one x73_5_1_0.down) x73_5_1_1.down))
theorem c73_10 : Cut p73 10 5 8 := lat 299827 1722648109 0 682727805980874036850929115 168562 75858645108986004094547680 555555746960901 106239 4 1 (by decide +kernel) (more (more (more (one (one x73_10_0_0.down)) (one x73_10_1_0.down)) (one x73_10_2_0.down)) (one x73_10_3_0.down))
theorem c73_15 : Cut p73 15 5 8 := lat 184171 204569025677557 0 4193707129621533492343 94880 465967458846837054705 22222244952113964173 142623 3 1 (by decide +kernel) (more (more (one (one x73_15_0_0.down)) (one x73_15_1_0.down)) (one x73_15_2_0.down))
theorem c73_20 : Cut p73 20 5 8 := lat 229508 23215636284908835836 0 52260634731047717 63593 5806737192338636 7777780357292920545426204 103544 3 1 (by decide +kernel) (more (more (one (one x73_20_0_0.down)) (one x73_20_1_0.down)) (one x73_20_2_0.down))
theorem c73_25 : Cut p73 25 5 8 := lat 350135 357539295391928022357545 0 797282767553 156587 88586974173 444444484171032821325335817505 163829 4 1 (by decide +kernel) (more (more (more (one (one x73_25_0_0.down)) (one x73_25_1_0.down)) (one x73_25_2_0.down)) (one x73_25_3_0.down))
theorem c73_30 : Cut p73 30 6 8 := lat 293093 0 1175057892549260415821440710469 667394 228110 74156 897814471893581299402268102075588179 137335 1 1 (by decide +kernel) (one (one x73_30_0_0.down))
theorem c73_36 : Cut p73 36 6 8 := top (Z:=1) (by decide +kernel) (one x73_36_0_0.down)
theorem t73 : Target 73 := endLow (P:=p73) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p73) c73_0) c73_5) c73_10) c73_15) c73_20) c73_25) c73_30) c73_36) (by decide +kernel)
def p74 : Case := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171⟩
def j74_3 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,162784000,155555583,100000000,65057,108554,162784⟩

def x74_3_0_0 : PLift (Cover j74_3 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x74_3_1_0 : PLift (Cover j74_3 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j74_8 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,37274600000000,122222235549695,100000000000000,58219,111311,372746⟩

def x74_8_0_0 : PLift (Cover j74_8 0 0 6 8 0) := ⟨(leaf (by decide +kernel))⟩
def j74_14 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,15754000000000000000,11111113473762263039,10000000000000000000,89231,95112,157540⟩

def x74_14_0_0 : PLift (Cover j74_14 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x74_14_1_0 : PLift (Cover j74_14 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j74_19 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,108090000000000000000000,143286204182098887573503,100000000000000000000000,1294,482,10809⟩

def x74_19_0_0 : PLift (Cover j74_19 0 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_1 : PLift (Cover j74_19 0 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_2 : PLift (Cover j74_19 0 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_3 : PLift (Cover j74_19 0 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_4 : PLift (Cover j74_19 0 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_5 : PLift (Cover j74_19 0 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_6 : PLift (Cover j74_19 0 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_7 : PLift (Cover j74_19 0 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_8 : PLift (Cover j74_19 0 8 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_9 : PLift (Cover j74_19 0 9 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_10 : PLift (Cover j74_19 0 10 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_11 : PLift (Cover j74_19 0 11 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_0_12 : PLift (Cover j74_19 0 12 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_0 : PLift (Cover j74_19 1 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_1 : PLift (Cover j74_19 1 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_2 : PLift (Cover j74_19 1 2 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_3 : PLift (Cover j74_19 1 3 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_4 : PLift (Cover j74_19 1 4 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_5 : PLift (Cover j74_19 1 5 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_6 : PLift (Cover j74_19 1 6 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_7 : PLift (Cover j74_19 1 7 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_8 : PLift (Cover j74_19 1 8 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_9 : PLift (Cover j74_19 1 9 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_10 : PLift (Cover j74_19 1 10 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_11 : PLift (Cover j74_19 1 11 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_19_1_12 : PLift (Cover j74_19 1 12 4 5 0) := ⟨(leaf (by decide +kernel))⟩
def j74_23 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,18406600000000000000000000000,16666666915264937239187030015,10000000000000000000000000000,112075,129801,184066⟩

def x74_23_0_0 : PLift (Cover j74_23 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x74_23_1_0 : PLift (Cover j74_23 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j74_28 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,1431460000000000000000000000000000,1777778130272305871343463978500095,1000000000000000000000000000000000,96607,52102,143146⟩

def x74_28_0_0 : PLift (Cover j74_28 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x74_28_1_0 : PLift (Cover j74_28 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j74_33 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,150095000000000000000000000000000000000,122222233458206748506767630930838814719,100000000000000000000000000000000000000,66366,68638,150095⟩

def x74_33_0_0 : PLift (Cover j74_33 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x74_33_1_0 : PLift (Cover j74_33 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j74_38 : Job := ⟨74,327644343692606637472888719604711424,2948799093233459737255998476442402816,140171,100000000000000000000000000000000000000,2621154749540853099783109756837691391,2948799093233459737255998476442402816,1,0,45671926166590716193865151022383844364247891968⟩

def x74_38_0_0 : PLift (Cover j74_38 0 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_1_0 : PLift (Cover j74_38 1 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_2_0 : PLift (Cover j74_38 2 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_3_0 : PLift (Cover j74_38 3 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_4_0 : PLift (Cover j74_38 4 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_5_0 : PLift (Cover j74_38 5 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_6_0 : PLift (Cover j74_38 6 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_7_0 : PLift (Cover j74_38 7 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_8_0 : PLift (Cover j74_38 8 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_9_0 : PLift (Cover j74_38 9 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_10_0 : PLift (Cover j74_38 10 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_11_0 : PLift (Cover j74_38 11 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_12_0 : PLift (Cover j74_38 12 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_13_0 : PLift (Cover j74_38 13 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_14_0 : PLift (Cover j74_38 14 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_15_0 : PLift (Cover j74_38 15 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_16_0 : PLift (Cover j74_38 16 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_17_0 : PLift (Cover j74_38 17 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_18_0 : PLift (Cover j74_38 18 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_19_0 : PLift (Cover j74_38 19 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_20_0 : PLift (Cover j74_38 20 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_21_0 : PLift (Cover j74_38 21 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_22_0 : PLift (Cover j74_38 22 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_23_0 : PLift (Cover j74_38 23 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_24_0 : PLift (Cover j74_38 24 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_25_0 : PLift (Cover j74_38 25 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_26_0 : PLift (Cover j74_38 26 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_27_0 : PLift (Cover j74_38 27 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_28_0 : PLift (Cover j74_38 28 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_29_0 : PLift (Cover j74_38 29 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_30_0 : PLift (Cover j74_38 30 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_31_0 : PLift (Cover j74_38 31 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_32_0 : PLift (Cover j74_38 32 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x74_38_33_0 : PLift (Cover j74_38 33 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩
theorem c74_3 : Cut p74 3 5 9 := lat 162784 256 0 4800173115929155098694804559892001 65057 533352568436572788743867173321334 55555584 108554 2 1 (by decide +kernel) (more (one (one x74_3_0_0.down)) (one x74_3_1_0.down))
theorem c74_8 : Cut p74 8 6 8 := lat 372746 119947264 0 10991530668063991832232244081 58219 1221281185340443536914693787 22222235549696 111311 1 1 (by decide +kernel) (one (one x74_8_0_0.down))
theorem c74_14 : Cut p74 14 5 9 := lat 157540 21263860367360 0 46455380914799924700731 89231 5161708990533324966748 1111113473762263040 95112 2 1 (by decide +kernel) (more (one (one x74_14_0_0.down)) (one x74_14_1_0.down))
theorem c74_19 : Cut p74 19 4 5 := lat 10809 0 87531865932038144 318735693987604663 1294 35415077109733852 43286204182098887573504 482 2 13 (by decide +kernel) (more (one (more (more (more (more (more (more (more (more (more (more (more (more (one x74_19_0_0.down) x74_19_0_1.down) x74_19_0_2.down) x74_19_0_3.down) x74_19_0_4.down) x74_19_0_5.down) x74_19_0_6.down) x74_19_0_7.down) x74_19_0_8.down) x74_19_0_9.down) x74_19_0_10.down) x74_19_0_11.down) x74_19_0_12.down)) (more (more (more (more (more (more (more (more (more (more (more (more (one x74_19_1_0.down) x74_19_1_1.down) x74_19_1_2.down) x74_19_1_3.down) x74_19_1_4.down) x74_19_1_5.down) x74_19_1_6.down) x74_19_1_7.down) x74_19_1_8.down) x74_19_1_9.down) x74_19_1_10.down) x74_19_1_11.down) x74_19_1_12.down))
theorem c74_23 : Cut p74 23 5 9 := lat 184066 2237384435152683270144 0 54277365389511 112075 6030818376613 6666666915264937239187030016 129801 2 1 (by decide +kernel) (more (one (one x74_23_0_0.down)) (one x74_23_1_0.down))
theorem c74_28 : Cut p74 28 5 9 := lat 143146 3172450752842091175806500864 0 422108795 96607 46900978 777778130272305871343463978500096 52102 2 1 (by decide +kernel) (more (one (one x74_28_0_0.down)) (one x74_28_1_0.down))
theorem c74_33 : Cut p74 33 5 9 := lat 150095 101123860736560908678377549332480 0 4426 66366 492 22222233458206748506767630930838814720 68638 2 1 (by decide +kernel) (more (one (one x74_33_0_0.down)) (one x74_33_1_0.down))
theorem c74_38 : Cut p74 38 4 5 := top (Z:=34) (by decide +kernel) (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (more (one x74_38_0_0.down) x74_38_1_0.down) x74_38_2_0.down) x74_38_3_0.down) x74_38_4_0.down) x74_38_5_0.down) x74_38_6_0.down) x74_38_7_0.down) x74_38_8_0.down) x74_38_9_0.down) x74_38_10_0.down) x74_38_11_0.down) x74_38_12_0.down) x74_38_13_0.down) x74_38_14_0.down) x74_38_15_0.down) x74_38_16_0.down) x74_38_17_0.down) x74_38_18_0.down) x74_38_19_0.down) x74_38_20_0.down) x74_38_21_0.down) x74_38_22_0.down) x74_38_23_0.down) x74_38_24_0.down) x74_38_25_0.down) x74_38_26_0.down) x74_38_27_0.down) x74_38_28_0.down) x74_38_29_0.down) x74_38_30_0.down) x74_38_31_0.down) x74_38_32_0.down) x74_38_33_0.down)
theorem t74 : Target 74 := endLow (P:=p74) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p74) (D:=3) (T:=3) (by decide) (by decide +kernel)) c74_3) c74_8) c74_14) c74_19) c74_23) c74_28) c74_33) c74_38) (by decide +kernel)
def p76 : Case := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451⟩
def j76_2 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,7812500,9999999,10000000,14817,17361,78125⟩

def x76_2_0_0 : PLift (Cover j76_2 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x76_2_0_1 : PLift (Cover j76_2 0 1 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j76_7 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,1280170000000,1000000299007,1000000000000,39963,14224,128017⟩

def x76_7_0_0 : PLift (Cover j76_7 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x76_7_1_0 : PLift (Cover j76_7 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j76_12 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,119575000000000000,156449392266444799,100000000000000000,89063,66980,119575⟩

def x76_12_0_0 : PLift (Cover j76_12 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x76_12_1_0 : PLift (Cover j76_12 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j76_17 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,15394800000000000000000,12222222640686565425151,10000000000000000000000,63655,71381,153948⟩

def x76_17_0_0 : PLift (Cover j76_17 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩

def x76_17_1_0 : PLift (Cover j76_17 1 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j76_22 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,1815250000000000000000000000,1000000007398373805627801599,1000000000000000000000000000,81492,141186,181525⟩

def x76_22_0_0 : PLift (Cover j76_22 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x76_22_1_0 : PLift (Cover j76_22 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j76_27 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,144988000000000000000000000000000,119470787050202598306372451827711,100000000000000000000000000000000,62413,110314,144988⟩

def x76_27_0_0 : PLift (Cover j76_27 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x76_27_1_0 : PLift (Cover j76_27 1 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j76_32 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,17791300000000000000000000000000000000,13460456107444315824032833625141542911,10000000000000000000000000000000000000,164843,147090,177913⟩

def x76_32_0_0 : PLift (Cover j76_32 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x76_32_1_0 : PLift (Cover j76_32 1 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x76_32_2_0 : PLift (Cover j76_32 2 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩
def j76_37 : Job := ⟨76,543823854004776201625079750041010176,4894414686042985814625717750369091584,84451,10000000000000000000000000000000000000,4350590832038209613000638000328081407,4894414686042985814625717750369091584,1,0,45671926166590716193865151022383844364247891968⟩

def x76_37_0_0 : PLift (Cover j76_37 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x76_37_1_0 : PLift (Cover j76_37 1 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x76_37_2_0 : PLift (Cover j76_37 2 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩
theorem c76_2 : Cut p76 2 5 9 := lat 78125 0 0 38237614734710826676763419924758528 14817 4248623859412314075195935547195392 0 17361 1 2 (by decide +kernel) (one (more (one x76_2_0_0.down) x76_2_0_1.down))
theorem c76_7 : Cut p76 7 5 9 := lat 128017 2691072 0 626568284863164915030940509249 39963 69618698318129435003437834361 299008 14224 2 1 (by decide +kernel) (more (one (one x76_7_0_0.down)) (one x76_7_1_0.down))
theorem c76_12 : Cut p76 12 5 9 := lat 119575 0 384126156800 5852496360835900287838702 89063 650277373426211143093190 56449392266444800 66980 2 1 (by decide +kernel) (more (one (one x76_12_0_0.down)) (one x76_12_1_0.down))
theorem c76_17 : Cut p76 17 5 9 := lat 153948 3766179088826368 0 75348535208694558019 63655 8372059467632728669 2222222640686565425152 71381 2 1 (by decide +kernel) (more (one (one x76_17_0_0.down)) (one x76_17_1_0.down))
theorem c76_22 : Cut p76 22 5 8 := lat 181525 66585364250650214400 0 888458625883953 81492 98717625098217 7398373805627801600 141186 2 1 (by decide +kernel) (more (one (one x76_22_0_0.down)) (one x76_22_1_0.down))
theorem c76_27 : Cut p76 27 5 8 := lat 144988 0 427290953565190513850580992 7096313965 62413 788479330 19470787050202598306372451827712 110314 2 1 (by decide +kernel) (more (one (one x76_27_0_0.down)) (one x76_27_1_0.down))
theorem c76_32 : Cut p76 32 5 7 := lat 177913 0 37965735237505322121416190984192 87078 164843 9676 3460456107444315824032833625141542912 147090 3 1 (by decide +kernel) (more (more (one (one x76_32_0_0.down)) (one x76_32_1_0.down)) (one x76_32_2_0.down))
theorem c76_37 : Cut p76 37 5 7 := top (Z:=3) (by decide +kernel) (more (more (one x76_37_0_0.down) x76_37_1_0.down) x76_37_2_0.down)
theorem t76 : Target 76 := endLow (P:=p76) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (evenLow' (P:=p76) (D:=2) (T:=2) (by decide) (by decide +kernel)) c76_2) c76_7) c76_12) c76_17) c76_22) c76_27) c76_32) c76_37) (by decide +kernel)
def p77 : Case := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878⟩
def j77_0 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,100000,99999,100000,60853,11111,100000⟩

def x77_0_0_0 : PLift (Cover j77_0 0 0 5 9 1) := ⟨(leaf (by decide +kernel))⟩
def j77_5 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,3316600000,1460118347,1000000000,7811,4980,33166⟩

def x77_5_0_0 : PLift (Cover j77_5 0 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_0_1 : PLift (Cover j77_5 0 1 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_1_0 : PLift (Cover j77_5 1 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_1_1 : PLift (Cover j77_5 1 1 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_2_0 : PLift (Cover j77_5 2 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_2_1 : PLift (Cover j77_5 2 1 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_3_0 : PLift (Cover j77_5 3 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_5_3_1 : PLift (Cover j77_5 3 1 4 7 0) := ⟨(leaf (by decide +kernel))⟩
def j77_9 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,59981000000000,16922670848417,10000000000000,49200,24110,59981⟩

def x77_9_0_0 : PLift (Cover j77_9 0 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_0_1 : PLift (Cover j77_9 0 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_1_0 : PLift (Cover j77_9 1 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_1_1 : PLift (Cover j77_9 1 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_2_0 : PLift (Cover j77_9 2 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_2_1 : PLift (Cover j77_9 2 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_3_0 : PLift (Cover j77_9 3 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_3_1 : PLift (Cover j77_9 3 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_4_0 : PLift (Cover j77_9 4 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_4_1 : PLift (Cover j77_9 4 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_5_0 : PLift (Cover j77_9 5 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_5_1 : PLift (Cover j77_9 5 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_6_0 : PLift (Cover j77_9 6 0 4 5 0) := ⟨(leaf (by decide +kernel))⟩

def x77_9_6_1 : PLift (Cover j77_9 6 1 4 5 0) := ⟨(leaf (by decide +kernel))⟩
def j77_13 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,766600000000000000,1921760318966793479,1000000000000000000,19081,46941,76660⟩

def x77_13_0_0 : PLift (Cover j77_13 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j77_18 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,34495000000000000000000,164736494601124481601109,100000000000000000000000,13207,18353,34495⟩

def x77_18_0_0 : PLift (Cover j77_18 0 0 5 8 0) := ⟨(leaf (by decide +kernel))⟩

def x77_18_0_1 : PLift (Cover j77_18 0 1 5 8 0) := ⟨(leaf (by decide +kernel))⟩
def j77_23 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,8208100000000000000000000000,18888889738056640815251062346,10000000000000000000000000000,59874,65340,82081⟩

def x77_23_0_0 : PLift (Cover j77_23 0 0 5 9 0) := ⟨(leaf (by decide +kernel))⟩
def j77_28 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,366200000000000000000000000000000,1079843583144126697558868778554359,1000000000000000000000000000000000,31419,25569,36620⟩

def x77_28_0_0 : PLift (Cover j77_28 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_28_0_1 : PLift (Cover j77_28 0 1 5 7 0) := ⟨(leaf (by decide +kernel))⟩
def j77_33 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,73310000000000000000000000000000000000,10980669943557626868601803404428067179,10000000000000000000000000000000000000,15063,61817,73310⟩

def x77_33_0_0 : PLift (Cover j77_33 0 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_1_0 : PLift (Cover j77_33 1 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_2_0 : PLift (Cover j77_33 2 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_3_0 : PLift (Cover j77_33 3 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_4_0 : PLift (Cover j77_33 4 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_5_0 : PLift (Cover j77_33 5 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_6_0 : PLift (Cover j77_33 6 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_33_7_0 : PLift (Cover j77_33 7 0 4 7 0) := ⟨(leaf (by decide +kernel))⟩
def j77_37 : Job := ⟨77,697146061654233149087632257881662613,6274314554888098341788690320934963517,65878,10000000000000000000000000000000000000,5577168493233865192701058063053300903,6274314554888098341788690320934963517,1,0,45671926166590716193865151022383844364247891968⟩

def x77_37_0_0 : PLift (Cover j77_37 0 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩

def x77_37_1_0 : PLift (Cover j77_37 1 0 5 7 0) := ⟨(leaf (by decide +kernel))⟩
theorem c77_0 : Cut p77 0 5 10 := lat 100000 0 0 6274314554888098341788690320934963517 60853 697146061654233149087632257881662613 0 11111 1 1 (by decide +kernel) (one (one x77_0_0_0.down))
theorem c77_5 : Cut p77 5 4 7 := lat 33166 0 4822 208093916527418669603763703184129 7811 23121546280824296622640411464904 460118348 4980 4 2 (by decide +kernel) (more (more (more (one (more (one x77_5_0_0.down) x77_5_0_1.down)) (more (one x77_5_1_0.down) x77_5_1_1.down)) (more (one x77_5_2_0.down) x77_5_2_1.down)) (more (one x77_5_3_0.down) x77_5_3_1.down))
theorem c77_9 : Cut p77 9 4 5 := lat 59981 0 46713177 37633966131674302663882743414 49200 4181551792408255851542527047 6922670848418 24110 7 2 (by decide +kernel) (more (more (more (more (more (more (one (more (one x77_9_0_0.down) x77_9_0_1.down)) (more (one x77_9_1_0.down) x77_9_1_1.down)) (more (one x77_9_2_0.down) x77_9_2_1.down)) (more (one x77_9_3_0.down) x77_9_3_1.down)) (more (one x77_9_4_0.down) x77_9_4_1.down)) (more (one x77_9_5_0.down) x77_9_5_1.down)) (more (one x77_9_6_0.down) x77_9_6_1.down))
theorem c77_13 : Cut p77 13 5 9 := lat 76660 0 2874303213220 480988953777721618881521 19081 53443217086413513209059 921760318966793480 46941 1 1 (by decide +kernel) (one (one x77_13_0_0.down))
theorem c77_18 : Cut p77 18 5 8 := lat 34495 0 872620651566518915 2164324805708649523 13207 240480533967627726 64736494601124481601110 18353 1 2 (by decide +kernel) (one (more (one x77_18_0_0.down) x77_18_0_1.down))
theorem c77_23 : Cut p77 23 5 9 := lat 82081 7642509767337259561123 0 51500201297977 59874 5722244588665 8888889738056640815251062347 65340 1 1 (by decide +kernel) (one (one x77_23_0_0.down))
theorem c77_28 : Cut p77 28 5 7 := lat 36620 0 2161276301839552638363992540 229765399 31419 25529489 79843583144126697558868778554360 25569 1 2 (by decide +kernel) (one (more (one x77_28_0_0.down) x77_28_0_1.down))
theorem c77_33 : Cut p77 33 4 7 := lat 73310 0 18846489436528887427742175431270 45997 15063 5111 980669943557626868601803404428067180 61817 8 1 (by decide +kernel) (more (more (more (more (more (more (more (one (one x77_33_0_0.down)) (one x77_33_1_0.down)) (one x77_33_2_0.down)) (one x77_33_3_0.down)) (one x77_33_4_0.down)) (one x77_33_5_0.down)) (one x77_33_6_0.down)) (one x77_33_7_0.down))
theorem c77_37 : Cut p77 37 5 7 := top (Z:=2) (by decide +kernel) (more (one x77_37_0_0.down) x77_37_1_0.down)
theorem t77 : Target 77 := endLow (P:=p77) (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (nextLow (trivialLow p77) c77_0) c77_5) c77_9) c77_13) c77_18) c77_23) c77_28) c77_33) c77_37) (by decide +kernel)
def p79 : Case := ⟨79,1134787999706880954999833295916475119,10213091997361928594998499663248276071,40471⟩

theorem t79 : Target 79 := endAP (P:=p79) (cat 20235 (cat 10117 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 10118 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (by decide +kernel)
def p81 : Case := ⟨81,0,1824800363140073127359051977856583921,226510⟩
def u81_dx0 : PLift (NoK p81 0 226510) := ⟨(cat 113255 (cat 56627 (cat 28313 (cat 14156 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 28314 (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))) (cat 56627 (cat 28313 (cat 14156 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel)))) (cat 28314 (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (cat 14157 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))))))⟩
theorem t81 : Target 81 := endAP (P:=p81) u81_dx0.down (by decide +kernel)
def p82 : Case := ⟨82,2303897721723317470421573461795667968,20735079495509857233794161156161011712,19934⟩

theorem t82 : Target 82 := endAP (P:=p82) (cat 9967 (ramp_leaf (by decide +kernel)) (ramp_leaf (by decide +kernel))) (by decide +kernel)
def p83 : Case := ⟨83,2900572700277932893438341970704399947,26105154302501396040945077736339599523,15834⟩

theorem t83 : Target 83 := endAP (P:=p83) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p86 : Case := ⟨86,5694696374225032506197040004284809216,51252267368025292555773360038563282944,8065⟩

theorem t86 : Target 86 := endAP (P:=p86) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p88 : Case := ⟨88,8813953822521542777353524134388170752,79325584402693884996181717209493536768,5211⟩

theorem t88 : Target 88 := endAP (P:=p88) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p89 : Case := ⟨89,10924715256076969639715537970885857609,98322437304692726757439841737972718481,4204⟩

theorem t89 : Target 89 := endAP (P:=p89) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p91 : Case := ⟨91,16664276159359979836134597478321347811,149978485434239818525211377304892130299,2756⟩

theorem t91 : Target 91 := endAP (P:=p91) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p92 : Case := ⟨92,20510144474217016699955119040629833728,184591300267953150299596071365668503552,2240⟩

theorem t92 : Target 92 := endAP (P:=p92) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p94 : Case := ⟨94,30862366077815087592879016454695419904,277761294700335788335911148092258779136,1488⟩

theorem t94 : Target 94 := endAP (P:=p94) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p97 : Case := ⟨97,56061272466674974994842655144706937633,504551452200074774953583896302362438697,820⟩

theorem t97 : Target 97 := endAP (P:=p97) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p98 : Case := ⟨98,68123262423989233971191949923948429312,613109361815903105740727549315535863808,675⟩

theorem t98 : Target 98 := endAP (P:=p98) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p99 : Case := ⟨99,0,82616862383558673827191783893367291899,5004⟩

theorem t99 : Target 99 := endAP (P:=p99) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p101 : Case := ⟨101,120810895044353150938886048668570711901,1087298055399178358449974438017136407109,381⟩

theorem t101 : Target 101 := endAP (P:=p101) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p103 : Case := ⟨103,175350605307710078811389641512788920567,1578155447769390709302506773615100285103,262⟩

theorem t103 : Target 103 := endAP (P:=p103) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p104 : Case := ⟨104,210684917599367245245007334390412345344,1896164258394305207205066009513711108096,218⟩

theorem t104 : Target 104 := endAP (P:=p104) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p106 : Case := ⟨106,302559950208758936970093677790372560896,2723039551878830432730843100113353048064,152⟩

theorem t106 : Target 106 := endAP (P:=p106) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p107 : Case := ⟨107,361652753503381222732386945219508196243,3254874781530431004591482506975573766187,127⟩

theorem t107 : Target 107 := endAP (P:=p107) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p108 : Case := ⟨108,0,431570105911972412262340406786729705472,958⟩

theorem t108 : Target 108 := endAP (P:=p108) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p109 : Case := ⟨109,514166125484246966737602341678133311989,4627495129358222700638421075103199807901,90⟩

theorem t109 : Target 109 := endAP (P:=p109) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p112 : Case := ⟨112,861276169042404828889200935643746664448,7751485521381643460002808420793719980032,54⟩

theorem t112 : Target 112 := endAP (P:=p112) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p113 : Case := ⟨113,1019742280064015448879700240781487485777,9177680520576139039917302167033387371993,45⟩

theorem t113 : Target 113 := endAP (P:=p113) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p116 : Case := ⟨116,1677651676995085117994206985065947201536,15098865092955766061947862865593524813824,28⟩

theorem t116 : Target 116 := endAP (P:=p116) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p117 : Case := ⟨117,0,1974837535354670743420255554740439434253,210⟩

theorem t117 : Target 117 := endAP (P:=p117) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p118 : Case := ⟨118,2321443610525929019209484754762878943232,20892992494733361172885362792865910489088,20⟩

theorem t118 : Target 118 := endAP (P:=p118) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p119 : Case := ⟨119,2725161636086901818665447613465746211879,24526454724782116367989028521191715906911,17⟩

theorem t119 : Target 119 := endAP (P:=p119) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p121 : Case := ⟨121,3740434344477351388916475705363381856681,33663909100296162500248281348270436710129,13⟩

theorem t121 : Target 121 := endAP (P:=p121) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p122 : Case := ⟨122,4373577058627579207806528440332840337408,39362193527648212870258755962995563036672,11⟩

theorem t122 : Target 122 := endAP (P:=p122) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p124 : Case := ⟨124,5956786273115879023645482867341733658624,53611076458042911212809345806075602927616,8⟩

theorem t124 : Target 124 := endAP (P:=p124) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p126 : Case := ⟨126,0,8073100468282043814554026509371035877376,52⟩

theorem t126 : Target 126 := endAP (P:=p126) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p127 : Case := ⟨127,9381465766970461872264625493558368225663,84433191902734156850381629442025314030967,5⟩

theorem t127 : Target 127 := endAP (P:=p127) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p128 : Case := ⟨128,10889035741470030830827987437816582766592,98001321673230277477451886940349244899328,5⟩

theorem t128 : Target 128 := endAP (P:=p128) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p131 : Case := ⟨131,16910428693272333051631086641652604545371,152193858239450997464679779774873440908339,3⟩

theorem t131 : Target 131 := endAP (P:=p131) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p133 : Case := ⟨133,22551798287553940012227448984727603895997,202966184587985460110047040862548435063973,2⟩

theorem t133 : Target 133 := endAP (P:=p133) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p134 : Case := ⟨134,26001066913119214641634045165881630654464,234009602218072931774706406492934675890176,2⟩

theorem t134 : Target 134 := endAP (P:=p134) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p136 : Case := ⟨136,34453969032518540068857597058000057532416,310085721292666860619718373522000517791744,2⟩

theorem t136 : Target 136 := endAP (P:=p136) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p137 : Case := ⟨137,39599597892005376185821143878297362464473,356396381028048385672390294904676262180257,2⟩

theorem t137 : Target 137 := endAP (P:=p137) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p139 : Case := ⟨139,52153229294136423362218678205732966627059,469379063647227810259968103851596699643531,1⟩

theorem t139 : Target 139 := endAP (P:=p139) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p142 : Case := ⟨142,78248954448945145779897877284030372118528,704240590040506312019080895556273349066752,1⟩

theorem t142 : Target 142 := endAP (P:=p142) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p143 : Case := ⟨143,89409715267444366195357245695947525849007,804687437406999295758215211263527732641063,1⟩

theorem t143 : Target 143 := endAP (P:=p143) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p144 : Case := ⟨144,0,102067469997853225734913580209377959215104,5⟩

theorem t144 : Target 144 := endAP (P:=p144) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p146 : Case := ⟨146,132649085395578297200459644263421201350656,1193841768560204674804136798370790812155904,1⟩

theorem t146 : Target 146 := endAP (P:=p146) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p148 : Case := ⟨148,171779997665909348747385881024114943066112,1546019978993184138726472929217034487595008,1⟩

theorem t148 : Target 148 := endAP (P:=p148) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p149 : Case := ⟨149,195226649003664518486056885936854791530349,1757039841032980666374511973431693123773141,1⟩

theorem t149 : Target 149 := endAP (P:=p149) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p151 : Case := ⟨151,251513904103088596180760512010404249225351,2263625136927797365626844608093638243028159,1⟩

theorem t151 : Target 151 := endAP (P:=p151) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p152 : Case := ⟨152,285120320768456105197609811989501143154688,2566082886916104946778488307905510288392192,1⟩

theorem t152 : Target 152 := endAP (P:=p152) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p153 : Case := ⟨153,0,322951410393552596488669529001704103172617,2⟩

theorem t153 : Target 153 := endAP (P:=p153) (ramp_leaf (by decide +kernel)) (by decide +kernel)
def p154 : Case := ⟨154,365505314372574589268856541220261128044544,3289547829353171303419708870982350152400896,1⟩

theorem t154 : Target 154 := endAP (P:=p154) (ramp_leaf (by decide +kernel)) (by decide +kernel)
end Dig19
namespace Dig19
def Entry19 (s : ℕ) := 7 ≤ s → ¬ 5 ∣ s → (s%9≠3 ∧ s%9≠6) → Target s
theorem skip19 {s : ℕ} (h : ¬(7 ≤ s ∧ ¬ 5 ∣ s ∧ s%9≠3 ∧ s%9≠6)) : Entry19 s := fun a b c => False.elim (h ⟨a,b,c⟩)
theorem upto9 : All 10 Entry19 := (more (more (more (more (more (more (more (more (more (one (skip19 (by decide))) (skip19 (by decide))) (skip19 (by decide))) (skip19 (by decide))) (skip19 (by decide))) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t7)) (fun _ _ _ => t8)) (fun _ _ _ => t9))
theorem upto19 : All 20 Entry19 := (more (more (more (more (more (more (more (more (more (more upto9 (skip19 (by decide))) (fun _ _ _ => t11)) (skip19 (by decide))) (fun _ _ _ => t13)) (fun _ _ _ => t14)) (skip19 (by decide))) (fun _ _ _ => t16)) (fun _ _ _ => t17)) (fun _ _ _ => t18)) (fun _ _ _ => t19))
theorem upto29 : All 30 Entry19 := (more (more (more (more (more (more (more (more (more (more upto19 (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t22)) (fun _ _ _ => t23)) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t26)) (fun _ _ _ => t27)) (fun _ _ _ => t28)) (fun _ _ _ => t29))
theorem upto39 : All 40 Entry19 := (more (more (more (more (more (more (more (more (more (more upto29 (skip19 (by decide))) (fun _ _ _ => t31)) (fun _ _ _ => t32)) (skip19 (by decide))) (fun _ _ _ => t34)) (skip19 (by decide))) (fun _ _ _ => t36)) (fun _ _ _ => t37)) (fun _ _ _ => t38)) (skip19 (by decide)))
theorem upto49 : All 50 Entry19 := (more (more (more (more (more (more (more (more (more (more upto39 (skip19 (by decide))) (fun _ _ _ => t41)) (skip19 (by decide))) (fun _ _ _ => t43)) (fun _ _ _ => t44)) (skip19 (by decide))) (fun _ _ _ => t46)) (fun _ _ _ => t47)) (skip19 (by decide))) (fun _ _ _ => t49))
theorem upto59 : All 60 Entry19 := (more (more (more (more (more (more (more (more (more (more upto49 (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t52)) (fun _ _ _ => t53)) (fun _ _ _ => t54)) (skip19 (by decide))) (fun _ _ _ => t56)) (skip19 (by decide))) (fun _ _ _ => t58)) (fun _ _ _ => t59))
theorem upto69 : All 70 Entry19 := (more (more (more (more (more (more (more (more (more (more upto59 (skip19 (by decide))) (fun _ _ _ => t61)) (fun _ _ _ => t62)) (fun _ _ _ => t63)) (fun _ _ _ => t64)) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t67)) (fun _ _ _ => t68)) (skip19 (by decide)))
theorem upto79 : All 80 Entry19 := (more (more (more (more (more (more (more (more (more (more upto69 (skip19 (by decide))) (fun _ _ _ => t71)) (fun _ _ _ => t72)) (fun _ _ _ => t73)) (fun _ _ _ => t74)) (skip19 (by decide))) (fun _ _ _ => t76)) (fun _ _ _ => t77)) (skip19 (by decide))) (fun _ _ _ => t79))
theorem upto89 : All 90 Entry19 := (more (more (more (more (more (more (more (more (more (more upto79 (skip19 (by decide))) (fun _ _ _ => t81)) (fun _ _ _ => t82)) (fun _ _ _ => t83)) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t86)) (skip19 (by decide))) (fun _ _ _ => t88)) (fun _ _ _ => t89))
theorem upto99 : All 100 Entry19 := (more (more (more (more (more (more (more (more (more (more upto89 (skip19 (by decide))) (fun _ _ _ => t91)) (fun _ _ _ => t92)) (skip19 (by decide))) (fun _ _ _ => t94)) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t97)) (fun _ _ _ => t98)) (fun _ _ _ => t99))
theorem upto109 : All 110 Entry19 := (more (more (more (more (more (more (more (more (more (more upto99 (skip19 (by decide))) (fun _ _ _ => t101)) (skip19 (by decide))) (fun _ _ _ => t103)) (fun _ _ _ => t104)) (skip19 (by decide))) (fun _ _ _ => t106)) (fun _ _ _ => t107)) (fun _ _ _ => t108)) (fun _ _ _ => t109))
theorem upto119 : All 120 Entry19 := (more (more (more (more (more (more (more (more (more (more upto109 (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t112)) (fun _ _ _ => t113)) (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t116)) (fun _ _ _ => t117)) (fun _ _ _ => t118)) (fun _ _ _ => t119))
theorem upto129 : All 130 Entry19 := (more (more (more (more (more (more (more (more (more (more upto119 (skip19 (by decide))) (fun _ _ _ => t121)) (fun _ _ _ => t122)) (skip19 (by decide))) (fun _ _ _ => t124)) (skip19 (by decide))) (fun _ _ _ => t126)) (fun _ _ _ => t127)) (fun _ _ _ => t128)) (skip19 (by decide)))
theorem upto139 : All 140 Entry19 := (more (more (more (more (more (more (more (more (more (more upto129 (skip19 (by decide))) (fun _ _ _ => t131)) (skip19 (by decide))) (fun _ _ _ => t133)) (fun _ _ _ => t134)) (skip19 (by decide))) (fun _ _ _ => t136)) (fun _ _ _ => t137)) (skip19 (by decide))) (fun _ _ _ => t139))
theorem upto149 : All 150 Entry19 := (more (more (more (more (more (more (more (more (more (more upto139 (skip19 (by decide))) (skip19 (by decide))) (fun _ _ _ => t142)) (fun _ _ _ => t143)) (fun _ _ _ => t144)) (skip19 (by decide))) (fun _ _ _ => t146)) (skip19 (by decide))) (fun _ _ _ => t148)) (fun _ _ _ => t149))
theorem upto154 : All 155 Entry19 := (more (more (more (more (more upto149 (skip19 (by decide))) (fun _ _ _ => t151)) (fun _ _ _ => t152)) (fun _ _ _ => t153)) (fun _ _ _ => t154))
theorem noHit (m s : ℕ) (hs : 7 ≤ s) (hs' : s<155) (h5 : ¬ 5 ∣ s)
    (h9 : s%9≠3 ∧ s%9≠6) (hm : m<155^19) (h10 : ¬ 10 ∣ m) (hd : ds m=s)
    (hk : ∃ k : ℕ, m=(if s%9=0 then 0 else s^19)+(if s%9=0 then s^19 else 9*s^19)*k) : False :=
  upto154 s hs' hs h5 h9 m hm h10 hd hk
end Dig19

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352742.main) := by
  intro h
  exact h 19 (by decide) (A352742Envelope.counterexample_of_cert Dig19.noHit)
