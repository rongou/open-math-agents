import OMAReductions.R_oeis_a131616_R1_H1_R1

/- Adapted from the merged proofs/oeis-a131616.R1.H1.lean (Apache-2.0),
   including its packed BCD checker, based on work by TerryFYL and woud420,
   and its interval composition. Each 7-bit field gives the number of digit triples for one parity lane. The widths were computed offline.
   Digit congruence and the shift are from reductions/oeis-a131616.R1.H1.R1.lean
   (IvanWest33, Apache-2.0). The bounded witness is retained at every stage. -/

namespace DecimalHigh
/-- High bit of each packed digit whose value plus the bias is seven. -/
def high (bias unit x : ℕ) : ℕ :=
  ((x + (bias + 1)*unit) ^^^ (x + bias*unit)) &&& (8*unit)

theorem high_cons (bias u A b : ℕ) (hq : bias ≤ 2) (hb : b < 10) :
    high bias (16*u+1) (16*A+b) =
      16*high bias u A + 8*(if b+bias=7 then 1 else 0) := by
  have e (k : ℕ) : 16*A+b+k*(16*u+1) = 16*(A+k*u)+(b+k) := by ring
  have eu : 8*(16*u+1)=16*(8*u)+8 := by ring
  have sh (v w : ℕ) (hw : w < 16) : (16*v+w) >>> 4 = v := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have low (v w : ℕ) (hw : w < 16) : (16*v+w)%16=w := by omega
  let val := high bias (16*u+1) (16*A+b)
  have hi : val >>> 4 = high bias u A := by
    dsimp [val,high]
    rw [e,e,eu,Nat.shiftRight_and_distrib,Nat.shiftRight_xor_distrib,
      sh _ _ (by omega),sh _ _ (by omega),sh _ _ (by decide)]
  have lo : val%16=8*(if b+bias=7 then 1 else 0) := by
    change (_ &&& _) % 2^4 = _
    rw [Nat.and_mod_two_pow,Nat.xor_mod_two_pow,e,e,eu]
    change (((16*(A+(bias+1)*u)+(b+(bias+1)))%16 ^^^
      (16*(A+bias*u)+(b+bias))%16) &&& (16*(8*u)+8)%16) = _
    rw [low _ _ (by omega),low _ _ (by omega),low _ _ (by decide)]
    interval_cases bias <;> interval_cases b <;> decide
  rw [Nat.shiftRight_eq_div_pow] at hi
  have eq := Nat.mod_add_div val 16
  change val = _
  omega

theorem mask_scaled (a b : ℕ) : (8*a) &&& (8*b) = 8*(a &&& b) := by
  have e (x : ℕ) : x <<< 3 = 8*x := by rw [Nat.shiftLeft_eq]; omega
  simpa only [e] using (Nat.shiftLeft_and_distrib (a:=a) (b:=b) (i:=3)).symm

/-- One final comparison certifies every member of a conjunction of lane masks. -/
theorem guard_all (a b g : ℕ) : (a &&& b) &&& g = g ↔
    a &&& g = g ∧ b &&& g = g := by
  constructor
  · intro h
    constructor
    · calc
        a &&& g = a &&& ((a &&& b) &&& g) := congrArg (a &&& ·) h.symm
        _ = (a &&& b) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := h
    · have swapped : (b &&& a) &&& g = g := by simpa only [Nat.and_comm b a] using h
      calc
        b &&& g = b &&& ((b &&& a) &&& g) := congrArg (b &&& ·) swapped.symm
        _ = (b &&& a) &&& g := by simp only [←Nat.and_assoc,Nat.and_self]
        _ = g := swapped
  · intro ⟨ha,hb⟩
    rw [Nat.and_assoc,hb,ha]

end DecimalHigh




namespace SixDigits

theorem split_and (v u : ℕ) :
    v &&& (16*u+1) = 16*((v>>>4) &&& u)+v%2 := by
  let t := v &&& (16*u+1)
  have hi : t / 16 = (v>>>4) &&& u := by
    have sh : t >>> 4 = t / 16 := Nat.shiftRight_eq_div_pow t 4
    rw [←sh]
    change (v &&& (16*u+1)) >>> 4 = _
    rw [Nat.shiftRight_and_distrib,Nat.shiftRight_eq_div_pow (16*u+1)]
    congr 1
    omega
  have low : t % 16 = v%2 := by
    change (v &&& (16*u+1)) % 2^4 = _
    rw [Nat.and_mod_two_pow]
    have e : (16*u+1)%2^4=1 := by omega
    rw [e,Nat.and_one_is_mod]
    omega
  have join := Nat.mod_add_div t 16
  change t = _
  omega


def ones : ℕ → ℕ
  | 0 => 0
  | d+1 => 16*ones d+1

def encode : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, a => 16*encode d (a/10)+a%10

theorem encode_lt (d a : ℕ) : encode d a < 16^d := by
  induction d generalizing a with
  | zero => simp [encode]
  | succ d ih =>
    have := ih (a/10)
    simp only [encode,pow_succ]
    omega

theorem ones_add (d j : ℕ) : ones (d+j) = 16^d * ones j + ones d := by
  induction d with
  | zero => simp [ones]
  | succ d ih =>
    rw [Nat.succ_add,ones,ih,ones,pow_succ]
    ring


def lane (d : ℕ) := 16^(d+1)

private theorem shift_s (n A a : ℕ) (ha : a<2^n) : (2^n*A+a)>>>n=A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by positivity : 0<2^n),
    Nat.div_eq_of_lt ha,Nat.add_zero]

theorem and_split (n A B a b : ℕ) (ha:a<2^n) (hb:b<2^n) :
    (2^n*A+a) &&& (2^n*B+b) = 2^n*(A &&& B)+(a &&& b) := by
  let t := (2^n*A+a) &&& (2^n*B+b)
  have hi : t / 2^n = A &&& B := by
    rw [←Nat.shiftRight_eq_div_pow]
    dsimp only [t]
    rw [Nat.shiftRight_and_distrib,shift_s _ _ _ ha,shift_s _ _ _ hb]
  have lo : t % 2^n = a &&& b := by
    dsimp only [t]
    rw [Nat.and_mod_two_pow]
    simp [Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have h := Nat.mod_add_div t (2^n)
  rw [hi,lo,add_comm] at h
  exact h.symm

theorem encode_mod (d a : ℕ) : encode d (a%(10^d)) = encode d a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    have h1 : (a%10^(d+1))/10 = (a/10)%(10^d) := by
      rw [pow_succ,Nat.mul_comm (10^d), Nat.mod_mul_right_div_self]
    have h2 : a%10^(d+1)%10=a%10 := Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left ..)
    simp only [encode,h1,h2,ih]

theorem encode_small (d a : ℕ) (ha : a < 10^d) : encode (d+1) a = encode d a := by
  induction d generalizing a with
  | zero =>
    have za : a=0 := by simpa using ha
    subst a
    rfl
  | succ d ih =>
    have lt : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*encode (d+1) (a/10) + a%10 = 16*encode d (a/10) + a%10
    rw [ih _ lt]

theorem encode_low (d a : ℕ) : encode (d+1) a % 16^d = encode d a := by
  induction d generalizing a with
  | zero => simp [encode]; omega
  | succ d ih =>
    change (16*encode (d+1) (a/10) + a%10) % 16^(d+1) = 16*encode d (a/10) + a%10
    have lt : a%10<16 := by omega
    have mod : (a%10)%16=a%10 := Nat.mod_eq_of_lt lt
    have div : (a%10)/16=0 := Nat.div_eq_of_lt lt
    let w := encode (d+1) (a/10)
    have lo : (16*w+a%10)%16=a%10 := by omega
    have hi : (16*w+a%10)/16=w := by omega
    rw [pow_succ,Nat.mul_comm (16^d),Nat.mod_mul,lo,hi]
    change a%10+16*(encode (d+1) (a/10)%16^d)=_
    rw [ih]
    omega


def hits (u x : ℕ) := (((x ^^^ u) &&& (x>>>1)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=6 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=6 then 1 else 0 := by
  let x := 16 * A + b
  let v := 16*u + 1
  have hx : x >>> 4 = A := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv : v >>> 4 = u := by rw [Nat.shiftRight_eq_div_pow]; dsimp [v]; omega
  have mid (n : ℕ) : (x >>> n) >>> 4 = A >>> n := by
    rw [←hx, ←Nat.shiftRight_add, ←Nat.shiftRight_add, Nat.add_comm]
  have h0 : x % 2 = b % 2 := by dsimp [x]; omega
  have h1 : (x >>> 1) % 2 = b / 2 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have h2 : (x >>> 2) % 2 = b / 4 % 2 := by rw [Nat.shiftRight_eq_div_pow]; dsimp [x]; omega
  have hv0 : v % 2 = 1 := by dsimp [v]; omega
  have lo : (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) % 2 = if b = 6 then 1 else 0 := by
    change (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) % 2^1 = _
    simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow]
    change (((x%2 ^^^ v%2) &&& ((x>>>1)%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2, hv0]
    interval_cases b <;> decide
  change (((x ^^^ v) &&& (x>>>1)) &&& (x>>>2)) &&& (16*u+1) = _
  rw [split_and, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib, mid, mid, hx, hv, lo]
  rfl

theorem hits_chunk (d u A a : ℕ) :
    hits (16^d*u+ones d) (16^d*A+encode d a) = 16^d*hits u A+marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode,marks]
    rw [aux,aux,hits_cons _ _ _ (Nat.mod_lt _ (by decide)),ih,pow_succ]
    ring

theorem mark_lt (d a : ℕ) : marks d a < 16^d := by
  induction d generalizing a with
  | zero => simp [marks]
  | succ d ih =>
    have h := ih (a/10)
    simp only [marks,pow_succ]
    split <;> omega

theorem mark_small (d a : ℕ) (ha:a<10^d) : marks (d+1) a=marks d a := by
  induction d generalizing a with
  | zero =>
    have z : a=0 := by simpa using ha
    subst a;rfl
  | succ d ih =>
    have h : a/10<10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    change 16*marks (d+1) (a/10)+_=16*marks d (a/10)+_
    rw [ih _ h]

theorem mark_witness (d a : ℕ) (h : marks d a ≠ 0) :
    ∃ j<d, a/10^j%10=6 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=6
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w


def forceN {α : Type} (v : ℕ) (f : ℕ → α) : α :=
  match v with | 0 => f 0 | k+1 => f (k+1)
theorem forceN_eq {α : Type} (v : ℕ) (f : ℕ → α) : forceN v f = f v := by cases v <;> rfl

def modular (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 1%m
  | f+1,b,e =>
    if e=0 then 1%m else
      forceN ((b*b)%m) fun t => forceN (modular m f t (e/2)) fun z =>
        if e%2=1 then (z*b)%m else z

def enc3 : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,r => forceN (r/1000) fun q =>
    (enc3 k q <<< 12) + (r%10 + 16*((r/10)%10)+256*((r/100)%10))


theorem modular_spec (m f b e : ℕ) (h : e<2^f) : modular m f b e = b^e%m := by
  induction f generalizing b e with
  | zero =>
    have : e=0 := by simpa using h
    subst e;simp [modular]
  | succ f ih =>
    have he : e/2 < 2^f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    simp only [modular,forceN_eq]
    by_cases z : e=0
    · simp [z]
    rw [if_neg z,ih _ _ he]
    have lift : ((b*b)%m)^(e/2) ≡ (b*b)^(e/2) [MOD m] :=
      (Nat.mod_modEq _ _).pow _
    by_cases parity : e%2=1
    · rw [if_pos parity]
      have ev : 2*(e/2)+1=e := by omega
      have useful : ((((b*b)%m)^(e/2))%m)*b ≡ (b*b)^(e/2)*b [MOD m] :=
        ((Nat.mod_modEq _ _).trans lift).mul_right b
      rw [show (b*b)^(e/2)*b=b^e by rw [←pow_two,←pow_mul,←pow_succ,ev]] at useful
      exact useful
    · rw [if_neg parity]
      have ev : 2*(e/2)=e := by omega
      rw [←pow_two,←pow_mul,ev] at lift
      simpa only [Nat.ModEq,pow_two] using lift

theorem encode_blocks (a j d : ℕ) :
    encode (j+d) a = 16^j*encode d (a/10^j)+encode j a := by
  induction j generalizing a with
  | zero => simp [encode]
  | succ j ih =>
    rw [Nat.succ_add,encode,ih,encode,Nat.div_div_eq_div_mul]
    rw [show 10*10^j=10^(j+1) by ring,pow_succ (16:ℕ)]
    ring

theorem enc3_spec (g r : ℕ) : enc3 g r = encode (3*g) r := by
  induction g generalizing r with
  | zero => rfl
  | succ k ih =>
    simp only [enc3,forceN_eq,ih,Nat.mul_succ]
    rw [Nat.add_comm (3*k) 3,encode_blocks,Nat.shiftLeft_eq]
    simp only [encode]
    norm_num [Nat.div_div_eq_div_mul]
    ring

def geom (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b*geom b n+1
theorem geom_id (b n : ℕ) (hb : 1 < b) : (b-1)*geom b n+1=b^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom,pow_succ,←ih]
    have h : b-1+1=b := by omega
    nlinarith
theorem geom_closed (b n : ℕ) (hb : 1 < b) : (b^n-1)/(b-1)=geom b n := by
  rw [←geom_id b n hb,Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem ones_geom (t : ℕ) : ones t=geom 16 t := by induction t with
  | zero => rfl
  | succ n ih => simp [ones,geom,ih]

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=6 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1; omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w


theorem tag_piece (d u m g A a : ℕ) :
  ((hits (lane d*u+ones (d+1)) (lane d*A+encode d a) + (lane d*m+(16^d-1))) &&& (lane d*g+16^d)) =
   lane d*((hits u A + m) &&& g)+ ((marks d (a%10^d)+(16^d-1)) &&& 16^d) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  have sh : lane d=2^(4*(d+1)) := by dsimp [lane];rw [pow_mul];rfl
  rw [ha]
  simp only [lane]
  change (hits (16^(d+1)*u+ones (d+1)) _ + _) &&& _ = _
  rw [hits_chunk,mark_small _ _ bound]
  have e (h k z t : ℕ) : 16^(d+1)*h+k+(16^(d+1)*z+t)=16^(d+1)*(h+z)+(k+t) := by ring
  change (16^(d+1)*_+_+(16^(d+1)*_+_)) &&& _=_
  rw [e]
  change (lane d*_+(marks d (a%10^d)+(16^d-1))) &&& (lane d*g+16^d)=lane d*((hits u A+m) &&& g)+((marks d (a%10^d)+(16^d-1)) &&& 16^d)
  rw [sh,and_split]
  · have h:=mark_lt d (a%10^d)
    rw [←sh,lane,pow_succ];omega
  · rw [←sh,lane,pow_succ]
    have h : 0<16^d := by positivity
    omega

abbrev Lanes := List (ℕ × ℕ)
def vunits : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vunits t+ones (d+1)
def vmask : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vmask t+(16^d-1)
def vguards : Lanes → ℕ
  | [] => 0
  | (d,_)::t => lane d*vguards t+16^d
def vpack : Lanes → ℕ
  | [] => 0
  | (d,a)::t => lane d*vpack t+encode d a
def vscale (k : ℕ) (t : Lanes) : Lanes := t.map (fun (d,a) => (d,k*a))


def vg (codes : ℕ) := min 67 (codes % 128)
def vd (codes : ℕ) := 3*vg codes + 1

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=6 := by
  induction t with
  | nil => simp
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    change ((hits (lane d*vunits t+ones (d+1)) (lane d*vpack t+encode d a) +
      (lane d*vmask t+(16^d-1))) &&& (lane d*vguards t+16^d))=lane d*vguards t+16^d at h
    rw [tag_piece] at h
    let l := (marks d (a%10^d)+(16^d-1)) &&& 16^d
    change lane d*vtag t+l=lane d*vguards t+16^d at h
    have hl : l≤16^d := Nat.and_le_right
    have hp : 0<16^d := by positivity
    have hp' : 0<lane d := by dsimp [lane];positivity
    have bound : 16^d<lane d := by rw [lane,pow_succ];omega
    have tail : vtag t=vguards t := by
      have z := congrArg (fun x => x/lane d) h
      change (lane d*_+l)/lane d=(_+_)/lane d at z
      rwa [Nat.mul_add_div hp',Nat.div_eq_of_lt (lt_of_le_of_lt hl bound),
        Nat.mul_add_div hp',Nat.div_eq_of_lt bound,Nat.add_zero,Nat.add_zero] at z
    rw [tail] at h
    have low : l=16^d := Nat.add_left_cancel h
    intro p mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact low_mark_witness (by change l≠0;omega)
    · exact ih tail p rest

theorem vshape (t : Lanes) (s : ℕ) :
    vunits (vscale s t)=vunits t ∧ vmask (vscale s t)=vmask t ∧ vguards (vscale s t)=vguards t := by
  induction t with
  | nil => simp [vscale]
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vscale,List.map_cons,vunits,vmask,vguards] at *
    simp only [ih.1,ih.2.1,ih.2.2,and_self]


def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun um => forceN (8*mask) fun m => forceN (8*guard) fun g =>
    forceN (2*u) fun upper => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next x => ((((((x+upper) ^^^ (x+u)) &&& um)+m) &&& g) == g) &&
        (let z := 15*x; next ((z-6*f9 u x z) &&& mask))) count

theorem sweep9_succ (u mask guard t x : ℕ) :
    sweep9 u mask guard (t+1) x =
      ((((DecimalHigh.high 1 u x + 8*mask) &&& (8*guard)) == 8*guard) &&
        (let z := 15*x; sweep9 u mask guard t ((z-6*f9 u x z) &&& mask))) := by
  simp only [sweep9,forceN_eq,DecimalHigh.high,show (1:ℕ)+1=2 by decide,
    Nat.one_mul]

private def encLane (g r : ℕ) := 16 * enc3 g (r / 10) + r % 10

private theorem encLane_spec (g r : ℕ) : encLane g r = encode (3*g+1) r := by
  simp only [encLane, enc3_spec, encode]

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^202) fun q =>
    (seed9 jump n (c/16384) q <<< (4*(vd c+1)+4*(vd (c/128)+1))) +
    (encLane (vg (c/128)) ((3*r)%10^202) <<< (4*(vd c+1))) + encLane (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (vd (c/128)) fun d' =>
    (word9 f n (c/16384) <<< (4*(d+1)+4*(d'+1))) + (f d' <<< (4*(d+1))) + f d

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^202) 32 3 (2*T)) fun jump =>
  forceN (modular (10^202) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

def stride9 (u m x : ℕ) : ℕ :=
  let z := 15*x
  (z-6*f9 u x z) &&& m

def witnessMask (u hu hm x : ℕ) : ℕ := (((x+2*u) ^^^ (x+u)) &&& hu) + hm

theorem witnessMask_eq (u m x : ℕ) :
    witnessMask u (8*u) (8*m) x = DecimalHigh.high 1 u x + 8*m := by
  simp only [witnessMask,DecimalHigh.high,show (1:ℕ)+1=2 by decide,
    Nat.one_mul]

def span (u m hu hm hg : ℕ) (next : ℕ → Bool) (x0 : ℕ) : Bool :=
  let x1 := stride9 u m x0
  let x2 := stride9 u m x1
  let x3 := stride9 u m x2
  let x4 := stride9 u m x3
  ((witnessMask u hu hm x0 &&& witnessMask u hu hm x1 &&& witnessMask u hu hm x2 &&& witnessMask u hu hm x3 &&& hg) == hg) && next x4

def grouped (u m g count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun hu => forceN (8*m) fun hm => forceN (8*g) fun hg =>
    Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next => span u m hu hm hg next) count

theorem span_sound (u m g t x : ℕ) (next : ℕ → Bool)
    (hn : ∀ y, next y = true → sweep9 u m g t y = true)
    (h : span u m (8*u) (8*m) (8*g) next x = true) :
    sweep9 u m g (t+4) x = true := by
  simp only [span,Bool.and_eq_true,beq_iff_eq,DecimalHigh.guard_all,witnessMask_eq] at h
  change sweep9 u m g (t+1+1+1+1) x = true
  simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq]
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,hn _ h.2⟩

theorem grouped_sound (u m g n x : ℕ) (h : grouped u m g n x = true) :
    sweep9 u m g (4*n) x = true := by
  induction n generalizing x with
  | zero => simp only [Nat.mul_zero,sweep9,forceN_eq]; rfl
  | succ n ih =>
    have h' : span u m (8*u) (8*m) (8*g) (grouped u m g n) x = true := by
      simpa only [grouped,forceN_eq] using h
    rw [Nat.mul_succ]
    exact span_sound u m g (4*n) x _ ih h'

def vtestGroup (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^202) 32 3 (2*T)) fun jump =>
  forceN (modular (10^202) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => grouped u mask guard (T/4) x


theorem vtest_group_sound (a w t c : ℕ) (ht : t%4=0) (h : vtestGroup a w t c = true) :
    vtest9 a w t c = true := by
  simp only [vtestGroup,forceN_eq] at h
  simp only [vtest9,forceN_eq]
  have result := grouped_sound _ _ _ _ _ h
  simpa only [show 4*(t/4)=t by omega] using result


theorem xor_bound (a b : ℕ) : a ^^^ b ≤ a+b := by
  induction a using Nat.div2Induction generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · simp
    have r := ih ha (b/2)
    have shift : (a ^^^ b)/2 = (a/2) ^^^ (b/2) := by
      change (a ^^^ b)/2^1=_
      rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_xor_distrib]
      simp [Nat.shiftRight_eq_div_pow]
    have lo : (a ^^^ b)%2≤a%2+b%2 := by
      change (a ^^^ b)%2^1≤_
      rw [Nat.xor_mod_two_pow]
      norm_num
      rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
        rcases Nat.mod_two_eq_zero_or_one b with k|k <;> simp [h,k]
    omega

theorem raw9_cons (u a d c : ℕ) (hd : d<10) (hc : c≤8) :
    raw9 (16*u+1) (16*a+d) c=16*raw9 u a ((9*d+c)/10)+(9*d+c)%10 := by
  let q := (9*d+c)/10
  let Z := 15*a+q
  let low := (15*d+c)%16
  have hq : q≤8 := by dsimp [q];omega
  have eqc : (15*d+c)/16=q := by dsimp [q];omega
  have decomp : 15*(16*a+d)+c=16*Z+low := by dsimp [Z,low];omega
  have sh (x t : ℕ) (ht:t<16) : (16*x+t)>>>4=x := by rw [Nat.shiftRight_eq_div_pow];omega
  have fs : f9 (16*u+1) (16*a+d) (16*Z+low) = 16*f9 u a Z+(d-q) := by
    have hi := sh a d (by omega)
    have zs := sh Z low (Nat.mod_lt _ (by decide))
    unfold f9
    rw [Nat.shiftRight_xor_distrib,hi,zs,split_and,Nat.shiftRight_xor_distrib,hi]
    congr 1
    change ((16*a+d) ^^^ (a ^^^ Z)) % 2^1 = _
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow]
    change ((16*a+d)%2 ^^^ (a%2 ^^^ (Z%2))) = _
    rw [show (16*a+d)%2=d%2 by omega,show Z%2=(a%2+q%2)%2 by dsimp [Z];omega]
    have close : q=d ∨ q+1=d := by dsimp [q];omega
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;>
      rcases Nat.mod_two_eq_zero_or_one d with k|k <;>
      rcases Nat.mod_two_eq_zero_or_one q with j|j <;>
      simp only [h,k,j] <;> norm_num <;> omega
  have lower : 6*f9 u a Z≤Z := by
    have f : f9 u a Z≤a ^^^ ((a ^^^ Z)>>>4) := Nat.and_le_left
    have h0 := xor_bound a ((a ^^^ Z)>>>4)
    have h1 := xor_bound a Z
    rw [Nat.shiftRight_eq_div_pow] at f h0
    dsimp [Z] at *
    omega
  have unit : low=6*(d-q)+(9*d+c)%10 := by dsimp [low,q];omega
  simp only [raw9,decomp,fs]
  change 16*Z+low-6*(16*f9 u a Z+(d-q))=16*(Z-6*f9 u a Z)+(9*d+c)%10
  omega

theorem raw9_chunk (d u A a c : ℕ) (ha : a<10^d) (hc : c≤8) :
    raw9 (16^d*u+ones d) (16^d*A+encode d a) c =
      16^d*raw9 u A ((9*a+c)/10^d)+encode d (9*a+c) := by
  induction d generalizing a c with
  | zero =>
    have za : a=0 := by simpa using ha
    simp [za,encode,ones]
  | succ d ih =>
    have ha' : a/10 < 10^d := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using ha)
    let k := (9*(a%10)+c)/10
    have hk : k≤8 := by dsimp [k];omega
    have carry : 9*(a/10)+k=(9*a+c)/10 := by dsimp [k];omega
    have unit : (9*(a%10)+c)%10=(9*a+c)%10 := by omega
    have aux (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ];ring
    simp only [ones,encode]
    rw [aux,aux,raw9_cons _ _ _ _ (Nat.mod_lt _ (by decide)) hc]
    change 16*raw9 (16^d*u+ones d) (16^d*A+encode d (a/10)) k+_ = _
    rw [ih _ _ ha' hk,carry,unit,Nat.div_div_eq_div_mul]
    rw [show 10*10^d=10^(d+1) by ring,pow_succ (16:ℕ)]
    ring

theorem nine_piece (d u m A a : ℕ) :
  (raw9 (lane d*u+ones (d+1)) (lane d*A+encode d a) 0 &&& (lane d*m+(16^d-1))) =
    lane d*(raw9 u A 0 &&& m)+encode d (9*a) := by
  have bound := Nat.mod_lt a (by positivity : 0<10^d)
  have big : 0<10^d := by positivity
  have ha : a%10^d<10^(d+1) := by rw [pow_succ];omega
  have hsmall : (9*(a%10^d)+0)/10^(d+1)=0 := Nat.div_eq_of_lt (by rw [pow_succ];omega)
  have enc : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
  rw [enc]
  simp only [lane]
  rw [raw9_chunk _ _ _ _ _ ha (by decide),hsmall,Nat.add_zero]
  have sh : 16^(d+1)=2^(4*(d+1)) := by rw [pow_mul];rfl
  rw [sh,and_split]
  · congr 1
    have h : 16^d=2^(4*d) := by rw [pow_mul];rfl
    rw [h,Nat.and_two_pow_sub_one_eq_mod,←h,encode_low,Nat.add_zero,←encode_mod d (9*(a%10^d))]
    have lift : (9*(a%10^d))%10^d=(9*a)%10^d := ((Nat.mod_modEq _ _).mul_left 9)
    rw [lift,encode_mod]
  · rw [←sh];exact encode_lt .. 
  · have pos : 0<16^d := by positivity
    rw [←sh,pow_succ];omega

theorem vnine (t : Lanes) :
    (raw9 (vunits t) (vpack t) 0 &&& vmask t)=vpack (vscale 9 t) := by
  induction t with
  | nil => rfl
  | cons hd t ih =>
    obtain ⟨d,a⟩:=hd
    simp only [vunits,vpack,vmask,vscale,List.map_cons] at *
    rw [nine_piece,ih]

theorem high_chunk (d u A a : ℕ) :
    DecimalHigh.high 1 (16^d*u+ones d) (16^d*A+encode d a) =
      16^d*DecimalHigh.high 1 u A+8*marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have pivot (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ]; ring
    have eqd (b : ℕ) : b+1=7 ↔ b=6 := by omega
    simp only [ones,encode,marks]
    rw [pivot,pivot,DecimalHigh.high_cons _ _ _ _ (by decide) (Nat.mod_lt _ (by decide)),ih,pow_succ]
    simp only [eqd]
    ring

theorem high_packed (xs : Lanes) : DecimalHigh.high 1 (vunits xs) (vpack xs) =
    8*hits (vunits xs) (vpack xs) := by
  induction xs with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨d,a⟩ := hd
    have bound := Nat.mod_lt a (by positivity : 0<10^d)
    have ha : encode d a=encode (d+1) (a%10^d) := by rw [encode_small _ _ bound,encode_mod]
    simp only [vunits,vpack,lane]
    rw [ha,high_chunk,hits_chunk,ih]
    ring

theorem vsweep9_sound (t : ℕ) (xs : Lanes)
    (pass : sweep9 (vunits xs) (vmask xs) (vguards xs) t (vpack xs)=true) :
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=6 := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih =>
    simp only [sweep9_succ,Bool.and_eq_true,beq_iff_eq] at pass
    rw [high_packed,←Nat.mul_add,DecimalHigh.mask_scaled] at pass
    have tagOk := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) pass.1
    have step : (15*vpack xs-6*f9 (vunits xs) (vpack xs) (15*vpack xs)) &&& vmask xs = vpack (vscale 9 xs) := by
      simpa only [raw9,Nat.add_zero] using vnine xs
    rw [step] at pass
    intro l hl p hp
    cases l with
    | zero => simpa using vtag_sound xs tagOk p hp
    | succ l =>
      have eqs := vshape xs 9
      have go : sweep9 (vunits (vscale 9 xs)) (vmask (vscale 9 xs)) (vguards (vscale 9 xs)) t (vpack (vscale 9 xs))=true := by
        rw [eqs.1,eqs.2.1,eqs.2.2];exact pass.2
      have mem : (p.1,9*p.2)∈vscale 9 xs := List.mem_map.mpr ⟨p,hp,rfl⟩
      obtain ⟨j,hj,dig⟩:=ih (vscale 9 xs) go l (by omega) _ mem
      exact ⟨j,hj,by simpa [pow_succ,Nat.mul_assoc] using dig⟩

def rows9 (T : ℕ) : ℕ → ℕ → ℕ → Lanes
  | 0,_,_ => []
  | n+1,c,a => (vd c,3^a)::(vd (c/128),3^(a+1))::rows9 T n (c/16384) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16384)
    have bits (b : ℕ) : 2^(4*(vd b+1))=lane (vd b) := by rw [pow_mul];rfl
    have dbl : 2^(4*(vd c+1)+4*(vd (c/128)+1))=lane (vd c)*lane (vd (c/128)) := by
      rw [pow_add,bits,bits]
    have e (b : ℕ) : (16^(vd b+1)-1)/15=ones (vd b+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^202) n c (3^a%10^202)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits (b : ℕ) : 2^(4*(vd b+1))=lane (vd b) := by rw [pow_mul];rfl
    have dbl : 2^(4*(vd c+1)+4*(vd (c/128)+1))=lane (vd c)*lane (vd (c/128)) := by
      rw [pow_add,bits,bits]
    have enc (c e : ℕ) : encLane (vg c) (3^e%10^202)=encode (vd c) (3^e) := by
      have bound : vd c≤202 := by dsimp [vd,vg];omega
      have dvd : 10^vd c ∣ 10^202 := pow_dvd_pow 10 bound
      rw [encLane_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^202),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^202))%10^202=3^(a+1)%10^202 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d ≤ 202, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl
      · exact ⟨vd c,by dsimp [vd,vg]; omega,by simp [rows9]⟩
      · exact ⟨vd (c/128),by dsimp [vd,vg]; omega,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,hd,mem⟩:=ih (a+2*T) (c/16384) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,hd,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j<202, (3^k)/10^j%10=6 := by
  simp only [vtest9,forceN_eq,modular_spec _ _ _ _ ht,modular_spec _ _ _ _ ha,seed9_spec] at pass
  have sh:=word9_spec a T W c
  rw [sh.1,sh.2.1,sh.2.2] at pass
  have tpos : 0<2*T := by
    by_contra! zero
    have z : T=0 := by omega
    simp [z] at hi
    omega
  let q := (k-a)/(2*T)
  let r := (k-a)%(2*T)
  have bound : q<W := (Nat.div_lt_iff_lt_mul tpos).2 (by omega)
  have rb : r<2*T := Nat.mod_lt _ tpos
  obtain ⟨d,hd,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,hj,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=6 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,lt_of_lt_of_le hj hd,dig⟩

def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → ∃ j<202, (3^k)/10^j%10=6

theorem covers_six (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  exact vtest9_sound a W T c ha ht pass l h

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi



def threeNibbles (x : ℕ) := x + 6*(x/10) + 96*(x/100)

theorem threeNibbles_eq (r : ℕ) :
    threeNibbles (r%1000) = r%10 + 16*((r/10)%10) + 256*((r/100)%10) := by
  simp only [threeNibbles]
  omega

theorem enc3_step (n r : ℕ) :
    enc3 (n+1) r = (enc3 n (r/1000) <<< 12) + threeNibbles (r%1000) := by
  simp only [enc3,forceN_eq,threeNibbles_eq]

def twelveNibbles (t : ℕ) :=
  threeNibbles (t%1000) + 4096*(threeNibbles ((t/1000)%1000) +
  4096*(threeNibbles ((t/1000000)%1000) + 4096*threeNibbles (t/1000000000)))

theorem enc3_four (n r : ℕ) :
    enc3 (n+4) r = (enc3 n (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000) := by
  change enc3 (n+1+1+1+1) r = _
  rw [enc3_step,enc3_step,enc3_step,enc3_step]
  simp only [Nat.div_div_eq_div_mul,Nat.shiftLeft_eq,twelveNibbles]
  norm_num1
  have e0 : (r%1000000000000)%1000 = r%1000 := by omega
  have e1 : (r%1000000000000/1000)%1000 = (r/1000)%1000 := by omega
  have e2 : (r%1000000000000/1000000)%1000 = (r/1000000)%1000 := by omega
  have e3 : r%1000000000000/1000000000 = (r/1000000000)%1000 := by omega
  rw [e0,e1,e2,e3]
  ring

def encodeGroups (tail n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (enc3 tail)
    (fun _ next r => (next (r/1000000000000) <<< 48) + twelveNibbles (r%1000000000000)) n

theorem encodeGroups_eq (tail n r : ℕ) : encodeGroups tail n r = enc3 (tail+4*n) r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (encodeGroups tail n (r/1000000000000) <<< 48)+_ = _
    rw [ih,show tail+4*(n+1)=tail+4*n+4 by omega,enc3_four]

def fastEncode (g r : ℕ) := encodeGroups (g%4) (g/4) r

theorem fastEncode_eq (g r : ℕ) : fastEncode g r = enc3 g r := by
  simp only [fastEncode,encodeGroups_eq,Nat.mod_add_div]

private def fastLane (g r : ℕ) := 16 * fastEncode g (r / 10) + r % 10

private theorem fastLane_eq (g r : ℕ) : fastLane g r = encLane g r := by
  rw [fastLane, encLane, fastEncode_eq]

def seedGroups (jump n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ next c r => (next (c/16384) ((r*jump)%10^202) <<< (4*(vd c+1)+4*(vd (c/128)+1))) +
      (fastLane (vg (c/128)) ((3*r)%10^202) <<< (4*(vd c+1))) + fastLane (vg c) r) n

theorem seedGroups_eq (jump n c r : ℕ) : seedGroups jump n c r = seed9 jump n c r := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    change (seedGroups jump n (c/16384) ((r*jump)%10^202) <<< (4*(vd c+1)+4*(vd (c/128)+1))) +
      (fastLane (vg (c/128)) ((3*r)%10^202) <<< (4*(vd c+1))) + fastLane (vg c) r = _
    rw [ih]
    simp only [seed9,forceN_eq,fastLane_eq]



def layoutNibbles : Lanes → ℕ
  | [] => 0
  | (d,_) :: xs => (d+1) + layoutNibbles xs

theorem layout_units (xs : Lanes) : vunits xs = ones (layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    simp only [vunits,layoutNibbles,lane,ih,ones_add]

theorem layout_bits (xs : Lanes) : vmask xs + 15*vguards xs + 1 = 16^(layoutNibbles xs) := by
  induction xs with
  | nil => rfl
  | cons hd xs ih =>
    obtain ⟨d,a⟩ := hd
    have pos : 0 < 16^d := by positivity
    have low : 16^d-1+15*16^d+1 = lane d := by
      simp only [lane,pow_succ]
      omega
    simp only [vmask,vguards,layoutNibbles,pow_add]
    change lane d*vmask xs+(16^d-1)+15*(lane d*vguards xs+16^d)+1 = lane d * _
    calc
      _ = lane d*(vmask xs+15*vguards xs)+(16^d-1+15*16^d+1) := by ring
      _ = lane d*(vmask xs+15*vguards xs+1) := by rw [low]; ring
      _ = _ := by rw [ih]

def precisionNibbles (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ next c => (vd c+1)+(vd (c/128)+1)+next (c/16384)) n

theorem precisionNibbles_eq (a t n c : ℕ) :
    precisionNibbles n c = layoutNibbles (rows9 t n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    change (vd c+1)+(vd (c/128)+1)+precisionNibbles n (c/16384) =
      vd c+1+(vd (c/128)+1+layoutNibbles (rows9 t n (c/16384) (a+2*t)))
    rw [ih (a+2*t) (c/16384)]
    omega

def allBits (n c : ℕ) := (1 <<< (4*precisionNibbles n c))-1

theorem allBits_eq (a t n c : ℕ) :
    allBits n c = 16^(layoutNibbles (rows9 t n c a))-1 := by
  simp only [allBits,Nat.shiftLeft_eq,Nat.one_mul,precisionNibbles_eq a t n c]
  rw [pow_mul]; rfl

theorem packed_masks (n c : ℕ) :
    (allBits n c)/15 = word9 (fun d => (16^(d+1)-1)/15) n c ∧
    allBits n c - 15*word9 (fun d => 16^d) n c = word9 (fun d => 16^d-1) n c := by
  obtain ⟨hu,hm,hg⟩ := word9_spec 0 0 n c
  rw [hu,hm,hg,allBits_eq 0 0,layout_units,ones_geom]
  constructor
  · exact geom_closed 16 _ (by decide)
  · have h := layout_bits (rows9 0 n c 0)
    omega

private def kernelStep (u mask x : ℕ) : ℕ :=
  let z := Nat.mul 15 x
  Nat.land (Nat.sub z (Nat.mul 6 (Nat.land (Nat.xor x (Nat.shiftRight (Nat.xor x z) 4)) u))) mask

private def kernelHit (u twoU hu hm x : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.xor (Nat.add x twoU) (Nat.add x u)) hu) hm

private def kernelSpan (u m hu hm hg twoU : ℕ) (next : ℕ → Bool) (x0 : ℕ) : Bool :=
  let x1 := kernelStep u m x0
  let x2 := kernelStep u m x1
  let x3 := kernelStep u m x2
  let x4 := kernelStep u m x3
  let h0 := kernelHit u twoU hu hm x0
  let h1 := kernelHit u twoU hu hm x1
  let h2 := kernelHit u twoU hu hm x2
  let h3 := kernelHit u twoU hu hm x3
  ((Nat.land (Nat.land (Nat.land (Nat.land h0 h1) h2) h3) hg) == hg) && next x4

private def kernelGrouped (u m g n : ℕ) : ℕ → Bool :=
  forceN (8*u) fun hu => forceN (8*m) fun hm => forceN (8*g) fun hg =>
    forceN (2*u) fun twoU =>
      Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
        (fun _ next => kernelSpan u m hu hm hg twoU next) n

private theorem kernelStep_eq (u m x : ℕ) : kernelStep u m x = stride9 u m x := by
  rfl

private theorem kernelSpan_eq (u m hu hm hg : ℕ) (next : ℕ → Bool) :
    kernelSpan u m hu hm hg (2*u) next = span u m hu hm hg next := by
  funext x
  simp only [kernelSpan, kernelStep_eq, span, kernelHit, witnessMask]
  rfl

private theorem kernelGrouped_eq (u m g n : ℕ) : kernelGrouped u m g n = grouped u m g n := by
  simp only [kernelGrouped, grouped, forceN_eq, kernelSpan_eq]

def testFastLayout (start W T codes : ℕ) : Bool :=
  forceN (allBits W codes) fun bits =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (bits/15) fun u =>
  forceN (bits-15*guard) fun mask =>
  forceN (modular (10^202) 32 3 (2*T)) fun jump =>
  forceN (modular (10^202) 32 3 start) fun r =>
  forceN (seedGroups jump W codes r) fun x => kernelGrouped u mask guard (T/4) x

theorem testFastLayout_eq (a w t c : ℕ) : testFastLayout a w t c = vtestGroup a w t c := by
  simp only [testFastLayout,kernelGrouped_eq,vtestGroup,forceN_eq,seedGroups_eq,(packed_masks w c).1,(packed_masks w c).2]


private theorem checkedLeaf (a w c : ℕ) (ha : a < 2^32) (pass : testFastLayout a w 4096 c = true) :
    Covers a (a+w*(2*4096)) :=
  covers_six a w 4096 c ha (by decide) (vtest_group_sound _ _ _ _ (by decide) (by simpa only [testFastLayout_eq] using pass))


set_option maxRecDepth 150000 in
set_option maxHeartbeats 600000000 in
private theorem block0 : Covers 40000 500005952 :=
  (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 40000 96 0x3674c973460d1d326cd182e60e9e386cd1c4070c993c78b1e3480e1e4874c193668d9f4878d9b3c78d9c3678c9a3a60d9f388ce1a307cc184268d1c2e7ce233a6d0a63060b184070f9f3c68f1c4c70d1f3490c983460d983064d9d328cd204084b9a38650a23268ea5448909a3c74e9c3070c1d447109f4a7509c326ce9a3478d163c5cf9d366ce202c5ce1c3264b95365cc203a6cd99367cd9a3494d984288d9a467109c4068d1e (by decide) (by decide +kernel))
    (checkedLeaf 826432 96 0x407149e3461018407d01c3c590244074f9f3268e1d307cda03a70ba24068d9f3860d9e2c64e1c3a5cd9f4070f9c3a6d01a3658e19426521e366d21f3a7cd9c3c6cb1d3280d963674c223258ea53e68b9d3c6cd9d3288e9b3668c1b3884b98386cda24464e9b3264c174060d9e305cc9b4870f19365ce9e3068c9c2c74d1a3c60c1e3860f1b2e74ba03260d9b2e60ba43270c9a3a8ce1b3e74d273278d9c345d0163e6d19a4074c9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 1612864 96 0x3e70da03080d973c68c9d3e6cf193284e994064a9a3e84d1e3090e1d3668d1f367cd9b3278d233678d233a69018386d0213064b182a5ce25327cf9c3e70e213664e153868b983a88d183864f233480d143464d9b3068f1a30751163a6cc16306cf1d3680b173454e9b3a5cd993e7951e3474e994884c9e3268f9e4264e193c8509a4079923326151c3458c9c3268e1a3664ea83480f1c3e78e213870d9b3098e1a3e8529a3260c23 (by decide) (by decide +kernel))
    (checkedLeaf 2399296 96 0x346cd994068b1c5660c1e3664da4326509a4690f1c3668b992e74ea9386cc993484d9b365ce1f386131a346509c4070e9c425cca22e6ca9d2e7d319387cd203854d973464e2736593224284d1b3484e9c3464e9f306cc183670d9c3484d9b3c74e183068c263458d9a369101f30653973478d9e366d019407cc1b389cda13e80ba846a8c1c3c88c9f2e88d9f366ce1b3480c9d3070e9e3c88b9a3660d9b4078e21385ce983e8d216 (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 3185728 96 0x3e8cf9c38654193c60d173a68c213a6ce1d2c6cf1c5068f9f3a80ba03e6cd9f4484c9d327ce1f3a594182e88d1b42a4d15405ce183288f9c3668f9b385cc9d4e5d01b4654c183e6cd9b2e6cd253c60da04058f223068e9f2e78b9c2c68d9e3a60d1a346501a4068e1c3a74d1c3264f9b2e68c99306cd1d3260d203e6cd9c2e64e9d3460e983268d163460f9d3070f9c3c9cd9a4a890a7405cc1e366cb9b3664e9f366cca33860c17 (by decide) (by decide +kernel))
    (checkedLeaf 3972160 96 0x3a790983260d9730711992e74c9b388cd984674d9d3a70b99366cc9d367d11b4660f1d3874f1b445cb9b4074ca43a68f183e6ce9f3680c1b3870e9a3268ca23274f204268b9d385ce98427d0983288d213064d193670d203864c9f3060c99366501a6068b1d487549c327cc9f3470f183a50f17426911b3a68c1d3268e19365cc1c4c84d9b307901d3870f193e84b9d3ea4e183864d9c3258f9d2e5951f307ce1b3484da04e7ce97 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 4758592 96 0x4e6109c3c74c9b4280e1d3864e1b428ce183468c9b3c60d1b3e6ce182898f9b2e6121c347d0293270b9f425cc9b3478b9d3268b993674f9b3a6cda03868e193c58c9a3a6141a3470e963878f963464ba240652983680b1a3668d20365cd9c3274f1d3874d9b348121d3c84c1d3a68e994488e973070d16527ce9b3874fa74464b184070d1d4478f23386131a327941838751983a88e983678c9b3e6101a3660ea53c6cca1346cd98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 5545024 96 0x3464caf4a68d983e64c9a3cb8d22387d19e3280e1f3c70d183264d994080d193a8101b547121f3c80d993464d183278e974c88f193874c1d4664e974070c233468b9f3e60c1b326cd1f3668d972e60c203480e1a3664c233a7cc1c348ce183290b9d34850993470b9e466d0193474d9d307111a3874b9b326cc1f3c80e1c3064f1d506ce174068c9f386511b346ce1d3088d1c3264b9e3478ea43a6941f4a78b212e710273670a9b (by decide) (by decide +kernel))
    (checkedLeaf 6331456 96 0x3674c193078d193c94d9f3274ba03470b982e60c983268d203474e1b347cda2347ce1d389d11b4268e9f3a6cda1345cd1f44692213c60e1a3a70c1d389cf1e4068fa5446ce9950c4d993478d1d38a8d17407cd993e693243c58b1e3678f96347cf99306cd964054c9e3a7cf1d4080ea13c6cd9a3658e1938712173c64d9d3c6cb9a3074c9c386ce9c3a64e1a3c710a42e70c9e2e68d9a3a64d233a7d49d405cc9a3a611193c74e9a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 7117888 96 0x2e5cb1b3e78c1a3a70c9c3268f1a3058c9d427101e3c90e9c2c68d1b3864e1c3e6cc9b3e78e193c60d192c5cf9a3664ca53478f192e7d198485ce1a50750203468c183679125369509d3a60f16446cf9a3870d9a3478ca04064d1b326cc18386d21e386cc9f3a7cf9c32650193670f1a32710203e6529b3e64b9c3e58c9e3271299387cc1d3a6d11d3c90c9a3a70fa64468e1d3870c983664d97307cd9a307101b3890f183c6ce19 (by decide) (by decide +kernel))
    (checkedLeaf 7904320 96 0x4688ea23064b23347cd213664da23a68c9e40690193684e9f386509b36692993874b193490c983264d283478c1d3e80d152e6d29c3078c203a60e9b366921b3668b9a3670f1b4460d993064f982c6cc9f3e58b1b446cc9d3860ca42a70c9d32791a740710993c78d993a5d09e4c61299386cc234488c163a74b193078e1a366cc9a365d0a732710194870f9948693a23ca0f9e3a752973670d9d3668d1f3cacd173464f993260a9f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 8690752 96 0x3c84f9b2e7cd974a68c27426cb993c78e17366cf993478d1c366cd983e6901b34690982e88c16406cd9a3280da33278e182e712a5386101b4098c984060d1a3870d993478e182e68bb14074c1e4a68d9c4064e20387ce984a74d983464c22385cfa54264c9b36690183074f222e9509f4668d9b326cb1b3c6101f307ce1b3a68c983678f9b367cb1d408501e3e58d984098d1f3474b9c3a60c982e64e254094e184860e973e6cd1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 9477184 96 0x3474f1a307cc9c3070c9b3e68e1b466909c4268e183464c184090c1e4860e9b3480f264854c9b3c74c9a347541c4c94d9c2e68d99367909b2c7d1963664da0408cc9e3c60d193c6531b3a7cd193a68d1b3488f993e68d9a3678b9b3469624366cf1b3c60ea34074b992e7111f3a68c1c3870ba03268d9b3464c1a2c88fa23c64c193c7cf9c2e80d1c3a7cf1736650173064f183660c9a3074f1a3a811174270f1d4084d983658e18 (by decide) (by decide +kernel))
    (checkedLeaf 10263616 96 0x4870e9c3e5d41b3e68c153265028506cf1f3660f182e6ce1c3e68e9a2ca4e953a5cf1a3a68c1e4078fa0308101a3064f1c2e70b993664b9d3668e21407111a3668f1e4a6899e345cb993694a9d4064e9b386901e3a70e9c3a60f1a3480d983468e983070b993c7111a328cd213c7cea5346cca03c6d2163660f18346cd203658f9c3084e1e3470da2345ce183a70f96366d298387ce182c70c9e3480e16387501c3070d9f4a70f9a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 11050048 96 0x4878e9c2e68d9c2e74e9e3660c9e3a6cd9b3064da02e910993860c21367cc192c64f99366cb183674d202e78b983875396366cc983664e9c2e58e9f4268d9b3064b993669097428501f3484ea04270c99326151f306901e3a90c283a74c1e38b54224464f1b3e84d173270f1c366ce1b385cc1b4080d223074e953078f9a3668d253e74d163c64e9a3060b1a4c90c9b3e84e1c365509b3878c9b3680d2a3c7cd223688f1d3e60b9d (by decide) (by decide +kernel))
    (checkedLeaf 11836480 96 0x3478b9a3668c9c3278f1e3678ba030750993c9ce20346cf183464f9d3064e97366911c3470e983868f9d3664d9b3c64e243860d9a3c74c1a4274c1b4064c1a3674ea04474d1f3c5cd1c2e70b1f54811973260f1b3864e192a64c1d4468e1f3a7ce993870c1d386cf22385cd1d3e70e1c3670f983874c9c3c80f1f3468d194478e163278f194c8cf1e2c7cc1f3074ea03271017386cda3307cb173674c97366cd1c3660f973e7cea2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 12622912 96 0x366571d3a6ce183854e163064e2242613153860c9e326129f468ce1a3a6111b446ce213070d1c3478c23366cf18385cd1a3478d9930990993a6cea03a70a9c2e80b1b3e7ce1e3864e9e4858d9c4068f9b2c68c233668f1d346cd19308cc1d3a78d993a6921d4a64b9a3670da33668e194088f223270d1f405ce9b3264d1e42a0d1f4070f19386ce183a60e9e3278b9a34812203a74c1d4068d9936c8c993260da13860e9d3a74e9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 13409344 96 0x4478e993674d1c5664d193284e9c327cea04470da0386cc182e651983490e1b3e551a032710984e64f192e6cc964068e1b3a7d0284a6d01a429cea83464c982e60c993888c9b2a80e1a3670b1e48714263460d1d2c6cc9b485d4233c7cd9f386cd1e44590a83868e964078d1a3a6cea03278b9d308cc1c2e70f973874e1b3c80c192c98f1b3a6cba33e68e193860d193874e1e2e68e253e5ce9c3a612174460e9c4280c203a8ce19 (by decide) (by decide +kernel))
    (checkedLeaf 14195776 96 0x3070c1a3c6ce9f5678c9c2c6cb9a366521e386901f3274da23458d21367109e3278e9a305cd20367cc9e367509a3284c1d3474d1d367101d3868e15305cf99328101b5860e9f2e74da03468bb02e64d1832652183c6cf993e68d23407501b366d1183a5cd984464e9b346cf9a3864d973680da03a70f193a5cc9c3278fa13260d19365cf212e98f1f4060ca02e951183268f193c70c1b3070e984060c983668f1b3e64e9c3668d1a (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 14982208 96 0x386cd203064f1c3a70e9c2ea4e1a306cd9a3c88d204068f193074f1b3aa0e183a70d1b486ce1c3e78d9e346cd1a4660d1c3474d9b3a68f284088ea23a78ba3366929b466ce9d3474c18327d1183268b9c2e74c1a3270c993674b9a4e64d9f3288d9d3468f983484f223a88e1c3468d1a3a80d9b3494c1c367cc1a347ce1d3484da03280b173660c973e6cb9f386cf9a2e68fa03498c9d3288d9d38652173260e23348501c3c71198 (by decide) (by decide +kernel))
    (checkedLeaf 15768640 96 0x3c68da0367909d3468ea33464e223e68c9c346cc1c3464b1a3060e1e4274f9c4c78c1f3288d953660d1c306cc9e3e6cc162e7cc193260e9b2e84d9e3e68c1a3c58c203c9d0193a70f1a3c68ea3426cd1d4284f9e426cd9c346cda5346ce213a60f18308941732690173260c1f3a70e9a3a8d39f3868b973679020366cc992e84f9d345cd1d447529b386d11f4060d1b3a70c9b2e71099326cd9b5a60da12e94c195670f9e3664e1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 16555072 96 0x3a60f19427139b3468c9f3e6cd17305cd1a3c68d173a5cc984074d1b3870d1b3874e1d306501b3074b963c5cd1b3484a9c3e60d1b4e74e1d407121a3090b993a88b1a3068fa13854d173e7509c3a5ce1d305ce18346ce193a88d973664d993664f1f3684f97307911e3880d993474e984488e1b3c65495306cc9c326501b32650a1307cc223494c9c4a74e193668b9b3e60c1f3c7cf9c3e60c9d3474b94389921a3088d9b387cd17 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 17341504 96 0x2e651183474ca4365531e4a74c9d3074c273260c9e3c6ce9e386cd99426cd993468e99368109b386cd1c345ce20485cc9c4e78d9f32610183060d21429501838590a13e68d9b3a64d1b3880f9b327cc9b2e6cba2425909a32750213a84d173c68c973474f1d48853153868d27385cf983c8cca034b4e9b3470e9c3c64d183854b973484f9c3478f9930b0f1c346532f3274d1a2c70d1c3270e1b3a7cd9f4278d1d3e64e1e3c712a1 (by decide) (by decide +kernel))
    (checkedLeaf 18127936 96 0x2e6cc1d3c74f1a3e6ce193a7101b3664d1e3a5d1283474e9f406129e408931b4078c18345cd9a388511c4474c1b347cea1346cc9e2e8101a4078ea23a6119d385cc9a3480c1b3678c1f3e610192e6cd1b4e74d212e6ce183460f1a3a5ce1b366cf1a3e5cb1e3a8131b3a88f1c28a4e1f3668f1d3c6cb1d2c7cd9a3c70a993880c9d3080d193070eab4a74f15326cf9b3488c1c3260c9c4084e1b3e6d61c306cb19366cb9e3478e98 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 18914368 96 0x3a7101d365911b2e74e203258e1c3068e9f346cb9b3458ba43a84d1b42790203860e9a4270d203e64e9a3680b9f3468b173e64b993864d1b3a74e9e366d01f4478d213684c25369cc1a3c712173e60d994088d983668d1f3888d99326cd1c326cf214098f142c5cd9b3a80e193680f984270f1a4260e19346101c3e5ce983a7ce1e3a6111f3074d9b3068c1d3a74b9a3c64d984a78b1c346cd1a3860e9f3674d204068f9c346ce1a (by decide) (by decide +kernel))
    (checkedLeaf 19700800 96 0x3a60e163468c22305ce9d3268c1c3470d9e486cb993678fa03460c983e6ce1c3c78d1d326cd9e3070c9e3c68c17325ce1f4080c19307501e4e64e963c80c1b2c70f994670e22325cc9b4884c9a3660f183670a9e3c68d193e88c9e487929d4860ea13c94d9c326519b389509c3274e9538711a2327531c4480e264a6cf1c367939b3a6912a4c6cf173868da03264f9b448cda33260c974684f9f3478b982e5cc1e406cea42c58c97 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 20487232 96 0x2e6cc9c3c54c1c3a5cc9a3480e293e64e185068b9e3480c9f346cba13684b1b2e90c1b368129b3c68c1b3a68f213860b9a4464d1a2c6cc9a3a850193a74e1f4674ca0306cb9b3284f9d3c70e18386ca9c4c80e9d327549e386911a3c7cb193074b9a3c8ce9f3874e16366ce23325cda3345ce982a5cc9a3278f1a3268f9b3a6cd1a305cea62e75199327d11a2c94d9a3864e193c68e1e348ce21346cd183474c19368cd9a3860da3 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 21273664 96 0x3460c9a3058c9c4e78c9e3684b1b3e7d01e3a5cea334b0d153a70e9d3864f263074d993e6cb9d2c64f18346cc1a3a64d96426539b3a6cf1c3a5d09d3c70c9c2c5cd9d3454b983e70c183464c9b4080eaa3878d1c3c60d983064e193668d972e5cc9f3468c9d3664f1a2e64f9e3680d203475018386cb9f2e80e9b3470e9a467ce1b32752983a64da34068d223874f1a38890203e58c283a70c97386149d366501e3468d193874f1c (by decide) (by decide +kernel))
    (checkedLeaf 22060096 96 0x3878e9a3464e1a3074f9b3464c974a70b9e427cc1d2c78d9e3c690983868d193a74c193e5cd1e2e64d993a78e1c367cc1e2e6cd973a6931e307d11c3c64c163c7501b3080f9c3660d993868d9e3864d9f346541a4468d1e3470f1e2868c983468f1b327cda24068d1a3464c1a2e6d09a3e78b213270c183460f9e3a74e9b385ce1b3874d1a349102732711173a58e154668b19386cf9b4870b9a347159a447529a346d022366cd1c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 22846528 96 0x4261316347d3174094f253870e1e3c610983280ca13478e203278c993080ea1305cca5347111b306cf213c78b963c90e1b3274c9a34610193860c983a6cb993e78e973a78da632a8b9a2e98d1836ccf24367ce22385ce2034a8d1c2e5cd9c2c7cc9b4868da22a78f973664c1c3a60d1a347cc963464d1a3664f293684e9a3670d1d3e70e1d4458f97305cc9a2a6cb193458e225288f1a4288d1a3a8d01b3674c18386cd1b3058d1c (by decide) (by decide +kernel))
    (checkedLeaf 23632960 96 0x3264f9e2e64e9d367511d3c58b194064ca04465099306ce1a2e64ca93664d213884ea43678d223c9101a3a74c9d3a5ce9a3a60d1a3068d9c48611a33468c973a58e9b3c8cca53a70c184264f9c2c5cc1630651a83468f1f2e6d09a306cf1e2c70b9f32711193468d213068e9b326cd9a4284b9a3c58e1b3e7cfa23e64d9c4668f1a326ce9b366cf1b3e98e9e345cc173c64c1c3cc8b993a70f1d3660e1a38a8b983c5cf1b4080b9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 24419392 96 0x2e6d19a4664c183260da13860ba03a5d099367101d3e6cc1b3668f1c3a74e9b3c6cca0326ce994464da4405cd18386d09b3480d1c42710973070d1c3870c1f3270f9a306109d3a68e1c3068f993e60b97306cd99366d09e3278ba13c5cd1b306529e3664e1c3c8101b427cfa0327909a3860f98407d1223868c973e8cc194070e1e3870ca03680b9f408cc963a6cd9a4064d993c90d994280c154a6522a326d29f4074e993859298 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 25205824 96 0x3468b1b3468e1b4458c21345cd1b3a64e1b3a88d1d308529d3684f9b3660b9d347cc1a3278ea3307519b3480d98365cda840610a034750983c74c9c326cc983e7d29c2e68c193a6ce1f366cc254468e9a3e64d1b387901d388919b3860c1f3858c1e4c6ce9a447cea23e70b993a64f193c68c18327901a3a58e224470e1f3c90e9d3268f223c6d11a385d0203e60f983668c9e3070d1c4874da43474b983e70c99446cc1834bcc9a (by decide) (by decide +kernel))
    (checkedLeaf 25992256 96 0x3e70da34064d223a7ce9d2c78e23306cd233c60d1c3e70b9a406901b2e54d1a3c98c97386d51b3e70c9a306d0962e6cd993260b1a365d61f5098d153275099326cb963c68c9e3470d9e406cd99387101f3268d1a3464c204669217466511d2c68f1a3064e2232690184070c953260c193c74e1a2e78e9c3258b1f3e68e9738650193274f9d3078d1f2c6cf183668e9e2c70e1c4268c19365ce1a2e790213a7919f2c6d0213674ea6 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 26778688 96 0x3270b192e64ba33c74e19327ce993888c1c3c8ca983890c173ca4d1c3e80d9b3070c9f3e70d9e2e78c9a5870c993274c193254d263e7501a3a6cd173c74e20307919b3274ea1387519b3664e19386cd9830acda34468d9b3274c9a367d01f3264f9f3664d1b2a64c9e3074f19326cf1e3e64d1c3e70e1a3464ea43464ea12c84b9b3a58c174291126367cd1b3e6cb963e98b994464e163460d203670c1c3a98f1b3654d9d3a70e9b (by decide) (by decide +kernel))
    (checkedLeaf 27565120 96 0x2e74b20467129c3468e203280ea33a60d1a2a60e1b3a68e94387539a3668c16487131e3068f26366ce9c306cf1f3270c9a3664d1b2e50e98367cd9e4078d164060d993c70fa23474e9a3264e9a3c64d193470b9f2e94c25328cc9b4064c1c4a70d26347ce1b3e6d1a5466ce1b32890992e90b97367cd173870ba7426119d3664c1c3e6901f3274c9d346509b406cda23258e963a7cc223a5ceb3466d0172c68d1f3860d9a4470e9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 28351552 96 0x527ce1c407501d3668e973278e18327ce9c3478d233e70b9a4690b1c345cd173660e9a3264e1c3868d9b345cda0466509d4c70c1a3260e193464d1e306d31c3298ca0426cc183c69617465ce9d3470d193468d1d3470d1e3468c1d405cd175470d9d3e6cf9d3c5ce993474f9d2e68f193874c9c3864f99386931a4088f1a507cd1a385cda63658b933c60d254260f133680b153864d1f2a74c9b3478f993e70e99366cd1a425cc9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 29137984 96 0x3094c163a6d09c3868c203664c1e3868e1c3274e9c3a70e264290c9e386d01c306cd9c3a70e1e467cb1c3480d9b4470d973c6cb9f2e68d1f369cf1a34850a12c5cd9b2e80c9f3870f9d4664ca03460c1b3e54c9b3474a9a386cb1c4484c253678f163470e9c5a78c9f3290ea8367911d3458c953464f9b3a78e1d3c74f1d3870d973870b9a3c64c213668c9c4060b192e84ea03a70e9a3884e183874b193268ea4367501b3c70d98 (by decide) (by decide +kernel))
    (checkedLeaf 29924416 96 0x4674f993a6901a2e7d0193e64d1c3088f9a3478d9d4864f1b3674f213e64d173c68e9a2c58e9b3278d183c60d1b367521e347cf9e386cd1d4270ba23480c173a84da22e78e1b3e78f1d3868b983278b9f3864d1a2c60f193270aa2305111a308ce993068c1e347cd1d367501a4a6ce9e3684c1c3a74e183e74c263460f9a3488b9b3868e1e3a68d202e70d9b366cf1c3664e1d4078da02e70d9e3268e993c68c273a64d204480e9b (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 30710848 96 0x367cf9c4084c9f3c74e9a3280d9c345501b2e64f1e34692a44064c1d4265422406cca03a5ce1a3a6549a3298e1f4268e9a3674f9b3068f183a5cd1b3a90c9a3464d9e34750993c5ce9a30657983450c98386cca238891253070d1d3880f1f2c74ca32c7cd983860c9a3a7ce1f3480e1c3060c983a70c983c615a14064d1c30711953a64d9f2a90c193870d9a3a78c9b2a80f9c4674d9c2c64ca12e90c19305cb9d346cd9a3c68d9e (by decide) (by decide +kernel))
    (checkedLeaf 31497280 96 0x38792982c6519b386cd9b2e5d09e3670e253878e203470f9f2c70ba23878d193070e972a80c1d3678e9c386519d387cd994864d1a3660c1f3864d9a407cc972e6cf182a74d193684c243664b9d3e74d9e3480b994270d243668f9d2e78e28407109a3e7d09c3270d992a60c1b305cd183470da13c60b1a3260d193464d193254c973c6caa3365911a4268d1e307cda63260b163888f993864c1b347cb993658c193288c1c3c70e9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 32283712 96 0x3668d9b2e5cc19445ce9b386cf9b4460d1c3078d1a386cd28366cd9e3e68b1e3274e1a4068f1b365501c385519e3068e9d307ca163460d9a485d09b326cca33a64d973674c1d3664d9b4058ca13860e963a6cc9d406901e3a6cfa23464e174070e1d3674f24366cc983c88b23386129e3668ca04288f9b305d19d345cf25389cc993ca0d983c88e1a3e70e1838893a43c70b1a3858c1e4a60d9c3e68f9b2e70e1a326ce16448cf15 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 33070144 96 0x307121e2c60d9d3a7d11a3880f17326cf9f4280c993068c173070d1d4e6509c2c70e9d3e60c972c6901a406cd1c3c5ce99386d11b38651183a70e9b38a93983468c202e5cc193290e283290d19346ca29366cc184280e1a447ce1f3674f213c70f1a3c70f173a7cc9d3078da03e5919f4674e1d3a8cb1b4070c163060d993c68e9c2e6d11d3468b9a326931e3480c9c3460b9f407d01c3468d183280d183060e993258c1f2e64e9a (by decide) (by decide +kernel))
    (checkedLeaf 33856576 96 0x3e6d09c34850a04868c98305991f38691983c6cfa03a6cd9b4064b9b3c7cd183684d1c3e78c99368cd1a3c68d1b5a74d1b3470ca8307501d3468c203664e1b3254f1a34750983c50b9c387ce1b2c64b983e8109a4668ba03274e984c60d1c3874b1e3a6931b3274c983480da0466901b3a80e1b346101a3460ca04288d993280e1932611a12c70ba3405d0983e6cf1a3a6141b3c60d1a326cb205068e9e4c5d0993280b953a6cf9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 34643008 96 0x2e78d182854c96405ca193a80f9b3888f153270b193890f1c2c70d163474c283670b20345d39a4085017405d024387cf1d3468e16346cc1e2c60c1f3460e1b3c80f99467cc973a74b9a328521c3270d223c68f9f3660ba33478ca83270b993668c1d2a5cb9c3654e974070c99306ce1a34acf243c80d194c64f182e78c1d3478c1c3480d9c326cc1f4878e9a3c60b22406cc9d327ce1d3a65120406cf9d2a6101b367cb9f3c5cba0 (by decide) (by decide +kernel))
    (checkedLeaf 35429440 96 0x2a5cc95466121f3270d9a3078e9a4278ca0367529a346d11c3654d983068e19388d31b38a8d9a3668c1b3470d1a3278e1d326cc193488f9b306911a3664d94307ce1a3668d993068e993270d193a6cba1468cd1a407901b4a84d9b3a90c1b2e74e1a3470d9b3c751a4466cc9b3c7109a3e74c9e3a5cc1e3068e963a68d1c306cf193478c9b345cb9c3460e9b5664d974678f9f367ce1d3c8cc1f3e74c98325cd18326cd9f2e78e1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 36215872 96 0x306cf9d2c68d1c406cb9f3870f1d2c68d9a3a68f9a3878d21425d11a406ce1b2e6cd1a4074e1a3e68e9d3878b243478b9b3e64e20346951e3664e983478d9b4670d953464e993860d993088c9f3878c993c78c9f2e9501f34691993e70e19307119b2e80c1d2e74c183a70f1a3870b1a3a7d01a3c84f183a64d1a38711173484d183a591a13468f9b388d2a43268ea12e74ba23864c9a2e6cea5486d01c3064b1e2e7cda33a8cd99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 37002304 96 0x3c64d1f3468f1b2ab0f9c3480e1a389cb9b3e7d01d2e5cc252c70d193e6d01a2e70f17305ce1a3688d193a78d1f3e68d9a3878c9b3868c9a3a70e9a3484e183278e173c7cb1a3264d983e7cea63274c1c3a6d09a4458e223468e213880faa347101b2e8d02038750a33478d19306101a32651a6325cd204884d1d3474f1c3878d9d2c68f1c2e70c99405cb173c70d174664e213e64d9e3468c23426509a366cda1386cb1d2e70e99 (by decide) (by decide +kernel))
    (checkedLeaf 37788736 96 0x3068c1f3668d1c3c64c1d3478d183280d1c3668b1d3288c162c7cf1f3a70f1a3a7cc1a366cc9c36ace1e3468b9b3278c1a3858c15307ce1d4a60c193c74d9e3464c1a3a68f9d4c6109c4a7ce973a70d9738692193a60d18325cd1f3e68d183060f993e6cd983868f184678b9c4264d9b3274d9b305d01d327cc9d3e70d193280ba03660e9c3270f173890dae367521d3470c993e64baa3868ba03260e1a3088ea43480e17327ce9b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 38575168 96 0x3a7119c2e74c1b4270e1a3070c1d3478d993e5d120347521f3a70d9d3a74ea14c70d9c3c6cd963670c1b46a8e243470e1c4078b9a5678ca02e88d1c38691163e6cd993894f983454d983660e23366cf1b3284f1c3a74d1a3a78e9e3c6111a3680f9d3060f1d365cd183e8ce203674e18387cc173a7cc97425ca9e2c88e144070f183c70c974460e973474d1c48750a23cacf963470f973e68c1b328131c426cc9c467111c3064d9f (by decide) (by decide +kernel))
    (checkedLeaf 39361600 96 0x3888d183678d1d367501c365ce195074c1b3c6519a4460e1b305cda04484b183870e1d2c7919c3664b9a3280e9d3e78d1d3460d1f3268e99348909a3e6cd203470ca43670e273c78c9b389101d3a68d1d3878c9e3474c19367d2973664d1e3260c193c6cc97385cb1a3a68e9c34710a23e68f2f3058f1e3468da13a6909d2e64d973058f9a3060c9d3c80c1c48753974470d1b3464e973a710194060c1e2a5ce9b366d0a33864b9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 40148032 96 0x2e68d21327529a3898e193264f1c3884f983084c173080d1a3a6ce1a3284e184e78e9a3064e1c3468a9c3290f9b386909c3c60e213c90e24348559a3874d9a347cd9e307d19b3c70d9b3478c9e4a60c173880c1e4264e214e74e9b325cd1636952203688c193264c194e790993654f173a6111b2e60b19306cc243c5cf993480e1e368101d3c68f1b4274e9e4074c2134650173a690214264d1a3e64b983c7cc983c64da94080d1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 40934464 96 0x2e6cc9d3a64c173670f1e3278ea23e78f1b3a70e9a3060e973288b1f2c78e1c346141e3c60d9e306ce993e6cf273c6d5a43678f18327119b3460f1e406cd1d366102134753183664f1e3c64d9b3260a9b4074f993a5cf1e3484d2234850a1327179a3284d193668d9842a109c347521a345cd983284c18385cfa036751974074b9c3498d9c3e68d9834a4a9e3488c9c2e74f9c345cf1b3a790994a7cd1a3e6519f4470a9b388921b (by decide) (by decide +kernel))
    (checkedLeaf 41720896 96 0x3274e213078f9940690962c64f9d3270c9a4c6cd213878c1a4278d172e7941d307d09a386cd193870d9d385cb1c365cc994658c9f3264d1c2a7cb9b5294b9a3864d1d4474b9b3084c1a3084c193480d9e3274f1d446cd9a3064d1c3064e992e60f1f3068b1c3eacc9c4474c1d4498e1f3060a9b3c64e983680f1c3664f1d3654c1c349501b4270c1c3270e1d306509b368519a366cc183264d993854c1a2e6cb1f3668fa42e68e1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 42507328 96 0x3264e97366cc143070ca04c68c17406ce9a4474d1e3278f9f3a98f9a366d19a325cc9b327cd9a3680e1e3078e1b3664d9a4658e203c5cf9a3674a1b2a70fae3468c9c4270ca54c64f9b3870d9b3a84b96385cb992e64c9f406d1253668c224878f203a74e25305d21a4c60b9e3664e9d385cd1e4468d9a3c64c1e385d49a3464d174688e17368cc993258da6387909e2860c223260c193894d184468f1c2e60c1e388ce9b328501d (by decide) (by decide +kernel))
    (checkedLeaf 43293760 96 0x2e78d1e3e84d182a6d02338590993a5cda12e74da22e6d419386ce9f2e5d799327509f426cd973864e17406109a3a8119e3070e20405cf9a3a80b983474b983268e223e68b9b366cc97407cf9f2a791172e74d19307ce9a3c98e98465cd98366cca74070c1a2e74d1e4064d184478e9d3674f1c347cb973c70c9e2e74e193a7131a405cc9b3478c213c7511c3660d1a5098f193664d1a4054e9e327901f3070e9e4270e9d2c6cd1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 44080192 96 0x3a80d253464b1532710a134750213860e983070eaa346d02b3a64b9c3464d9d326ce9f3470d1e4a6d29c3264c1a3878c1c348519b3c64d993868c1b3675218326d0243664d96385ce1b3668d984a70f9d4254e1c306cc9d3a70d993660ca03678e1d3274c18527519c3e60c1e3288e9c3870e9e3c84c1e4278d9f3c68e1d3660da23e70d1a3870d9d3c74ba1307cea22e7cea43274d23346d51b346cc9a3c60c21406ce1a447cc1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 44866624 96 0x326d1163a60c994264c1f4264f1b4c74c1f3060c19306d41d3464e183a70c9f3878e1d3868e1d3cb4c9c3678b1c387501a369539930710173c70e193e64d9b3664e1d3a60b1c367511b3280d1a2e60c293884c983c8cd9a3e64cab4068e184280da23a8109a367cd9e3264fa04870d9d3a60ca43468d973468d1d2e5ce9c386d1a03664da03278f1f345509a3484d1d3c7d39f3680c1d307cc193e74f1734650193860c1b367ce1b (by decide) (by decide +kernel))
    (checkedLeaf 45653056 96 0x3898e183e70e9d3a68d18487cea4368ce1c4460f9b366d19a3874d1c2e610183a6511c2a615193264fa03080d983870f1c4474c193268d1d3a755a1385ce993268e1f3a54c233c68d2c3e78c1b2e5ce9b34692983a710153278b193a70b9b325cc99305cfa73678c99386cf1a385519a365ce1b367111b327919a348cd1f3478e1a3674e954674d9b3e80d2134715192e7109c3074d1a3490d9f38a0d19346d1213064d1a3268b98 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 46439488 96 0x3474d1c368cba32e60f212aa0f19346cd9d3680c1838810193e60e1e4a64e1c4474d182c90e17306cd9c3878d9a3e78e963a70b9f3668ca0386ce99366ce1c3a850183a9101c3674da03260ca1429cb9e3a84e9d3080d193a70c9c428ce22389cca23274e9f3484d9b3060f1f426909b4264d1d385cc1a4c68c184468e193c70d1e2e6cca03c60ca03461c184464e9a3070f983c7cb9d3260a993664d1d3280d9a42691974070b9c (by decide) (by decide +kernel))
    (checkedLeaf 47225920 96 0x3e8921b2e5cf9c4068d9b3a610163880c1b3080f9d406cd9a3670c193260c1d425ce1b325d099385cc9c4c64ca0305ce1b466d21f3e80d9f3a68e973268c973a78b9b345501b38b4e9e3464c183260e1f2e6ce1f385cf1d367d09f3468d99345cc1b3058e992e64b963474c1c3c8cd1b2e60d163a78d9e365cd9b3068ba63068c184a74d1f306cd1c406909e327ce17366cf95346519d3c790993668ca030550a0366cd983670c99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 48012352 96 0x3260c1c3c80c1a366d19d3464f9b365cf183c7109b2e54d9b3070f1f3ca0c1f3260f9730790993270d1a2e78c9d3c74e983270d243c68c9b3a612993680d1e386cd233a74f194064c173868e9c3860b1e3088e984468e163c74c9f346101c345519d3680f1b3e64c9a367cf2c3c8111f3a60f1b3c6cf984480f1c3a7ce1c3880f163278d1b3264c1e306101c368cf9a5265098306909c3098c173680e205678d1f3464c232c5d0a0 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 48798784 96 0x3274d1f3664f1c3680e9b3298b9c4c8111d4068d20326cd9634710a52e70c203070e17386909d367d19e4060d9b44a0e1c3c78e173670f97306501d3064ea02e70c1a3c68e1b3a94e993278e1b38851183868f9f3464d1b3888caf2a64d1c366cd1d2c6919d3074c973ca0e992c6cb9a3884f993264d9c387cd9c327511c4269515346d0193068c9f3280e9c405cc1f3870c1b325d1993494c9b4264e9f32692164464e9f385cc1d (by decide) (by decide +kernel))
    (checkedLeaf 49585216 96 0x3284c1b3460d1b3c78e9f3474e983a74c1f367921e4274f223870e9c3878d203468e213470d9d4264e9d2c6ce97368901e42690a02e84c173868c1c366149d306cd1a3e80f9a3e64c9c2c7551f466cc9d3468f1c42710214068d963a74c193a68d1c3268e9d3260e9d2a610193a7cc1b3070e9d3880e982e70e1c3a5cd1d306cf9d3684e1d3a68b173670e1b3668d243468c21385cc174c74d1f3a7cc9a2e6cc1d347101c3e68d1f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 50371648 96 0x3874e173864c9b3078e983278c1f32690193468c96367939f3880ba0367101b2c6d0973260d1a3078e1c3688c9c3c70c9c3664b9a2c68a984088c223879021306cc203a6cd212c94f9b3870f253270d163478b1e366cb193868b283a7ce9d2c84c1c3260d1b3a74e9c3278f1a3270d1b3e7cc1a3670d1b3264d993c890202e78f9a3664c98386cb98385cd98386111e446d0163a6d0a83a58f163078e99386d0203c64d164074d19 (by decide) (by decide +kernel))
    (checkedLeaf 51158080 96 0x3e60c1f3064e9d485cf1a308cb9d3e58c19326109b3274d22346cc9d3670d99346cc213c90e214470c1c586d21e346ce193480b1a3868e974074c9e3a64e1a3664e233664c993264e222e70d19325d021346cd1e3268c173c6cca53a68b9e3264d1c3088b1a4074ea23a68b1b3a5cfa03a78c9a3690e183680d98326cda03079022386d19e4474d213268e1a3260e9f406521d3484c99305cba13470f9d3a7cc223c68f973674f9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 51944512 96 0x306cd1f2c64da0305d098385cf9b365cb9d466909b3074d9d3e58d9e3e84d2a345cd172e7cf973a690973880c1b3290d233468c992e6511c2c68f1b2c8d39a4264d22326ce9b3e692193a60d9c368cd1d2c6549a3279016308ce964270d21326cd203884e213264b1a3284f9a406cc1b3470e1b2e8919a3070d9d408cc1c3268f99306d0193e68d1e3c5ce1b3c5ce1d3e84d1e449109e3680c962c64e974470e203664f1c429929a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 52730944 96 0x3e70f9d345cc1f307909c3c8cd1a3680c9a446cf9c3c5cf9d4e88d212880b21389cd96308cc9b34750182e70c272a74ca13078ea23868f223274c172c70fa12e7ca9d3070d9b3a74d1632811a0326cd9d3260e1c3c74c1c3670d9d4078d214070cb23668d193a80c1d3e7109b4660b983a6101a306cd9a346ce143e5cf192c60d1c347cc9a42710a03468c243c74b982e74d1a3668d1a3a64c96327ce223264e1d3e790a53884da6 (by decide) (by decide +kernel))
    (checkedLeaf 53517376 96 0x3470d9f5478d9e4260ea0327cd1e4484c1d3460f9a38653263c60b213060e1e3e7101c3468c1b388cf993a84e993278d15385cf1c46754163a60e1938791a03a64d19366ce9e4078d196464e1d2e60d183860e193a80d1c30751983260e173c88c1a3868f1b4860ba03c70e212e68d18386cd9a326cf1d3670fb03684d9a346cb9b487951a4460e9b3a716222e94f9e3a64d1742794182c78c203674c1c2e950154878c962e8cd1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 54303808 96 0x3480c9e567cc983870c183678c1d3060e9c3e74d1c5a68d963e60fa0306d0983270e1f3460d1c3a792a03e694983680a1b3264d1c506cf1e3a74e162e7511f3664d9d3a74d193468c173e64d1c467101e3870e993060d1a3664e9f3c90d9a366cf163468b203a60f1e3e64d1b305cd973e78c9d3268f1b386119f3464d9c3668c1f3a98d9f3c753174468d993a84c1d3a64b1b2e6d21e4864c1832691193080f273a6cc99366ce19 (by decide) (by decide +kernel))
    (checkedLeaf 55090240 96 0x4270f17325ce973a5cc203660c1a3064e1c307ce1c3c610192c84c1e3a64e184488e9d345cd973078d234660d97326cd9a4869199327ce1b3470c9b3474e9e2c6921d3274e18345d01f3490d1c3074ca03260f1848810993674d164468e20467cc974a80d9c3264c1c346901c3a5cf993a5cd16385cb99306cd1d3e60e1c3080a18346919b3664b9f3678b9a2c70f983888e192e60e19326ce2f326cc9d2c710963688ca04c84c19 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 55876672 96 0x2e68ea3366cb9c3ca0c9c3868c1e4264d204060e99466911a3c74d1a3c78d1b306d198326ce153c74da02c6cc963264c1e3e78c223e78d163e6cc9f445cc1f48710963670d1b3a68f193a68b9f3460c9d3a64c1f3a64f9c387cc194c60d1b4464c18405cc173860c20387141a3074da33674b9d4078f9a3264c1a2e88d1a3a88f1c487131d4050f1c2c80c9d3e6101b30750193888d1c2a5d11f3470f9c325cfa9365ce9b4874e99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 56663104 96 0x3a6cb993a64d993e90c9c325d49b367cf1c389cc193470d1734612a2447cea44098c233270e9a4a88f1b4474b195480f993674e193280d9a36a4c1c347511b307cd19426ce1e3a80f174c80f9a426cf19346561d3864e173868c9c2e615163a90f19426cc1d3688f1c3e7cd97347d018346519d3488ca13a70f203268d99447901c3474d97446501b3c7d2245254ca34a7911c3478e9d3680d9b3e70e1b347919c3e6cd153e80c97 (by decide) (by decide +kernel))
    (checkedLeaf 57449536 96 0x327921c3a59197366d0993868f99306cfaa326d09e4470b1a4288f1d3a84d983268d263c791173878da13868e194880e1e4470e152e6cda43270d1d3264d243c6d11b3c60e1c567121e4c6cd992e553193a60f1b4070b9830914992e70e1f4078c224478c1f30710963e88e9f386519c366ce203a6d11d365179a3074c9e2e64ba43480e9e3074e963668d18326ce9a3a64e1b3674d18327501a3471098307cc964474d9e4868d1d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 58235968 96 0x3660c1a366d01e3260f1a3a68d184260d183a74f992e68d9a445cd9e3070f1a305d19a306111e32790a0386ce9b3e6539a3670d1d3a54e9a3460da03c8ce9c3e6911f3478e1b3464f1a3478f99347ce985070d9a3a6109d3070e1b5c88e1d4070d1c3860e203650c9c485919a3660f974080c993e812293860d203c88ca63270f993e74d993abcc9a2e6ce1a4668d1f3a78f20425cf9b3a8d1a1305509e2c70fa33a6cd9c3468b9f (by decide) (by decide +kernel))
    (checkedLeaf 59022400 96 0x366cb20387cd193474f1c3c60f1d3674d1d346cd9f3474d983a80c1a4060b9a3084e1d3880b16427ce193a6ce1c3664d1c3268d994e852324870c982e790993468e9a3674f9b2a74ca43884b183c8529b4660f1a3c78c1d3460c9e3a7cf9e34890192e64c9a4068c9e446d0173864ca736650a3406d09f3a74ea33a74d9d3670b1a2e75398406909b3654b1b3280c1a2c68fa13e7cc1c306cb9a3074ea02c7cd9a3e60d953674d1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 59808832 96 0x4e611213270f1a3874e193264e1d3475125325901d3c64c19386939e328cc1b3a68c1c427109a2a90c9a3468c9c388cf9b2e74e9d3870f1c3a84c1e3658f1d346cc1a2e691a3386ce9e3e7cc9b467909a3868e2c3854d1e347cc1c348ce993664b993660c1a4264a9e3c5cc9f3c7cd162c712203a64c1b3258e9c3480e97368901c3668f182e80f173a64d1a3280c1a3674d953a58e9b36b8e1a326cd9f4074e1d40811994264d98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 60595264 96 0x3684c233a6cf1f2c68c1c3075019346cc17346ce1c3c7cc9b325cf1d3694f193478c973274d1c367cfa1426cd9b367cc993a6cc9d3074d223874d223e70b192e88e1c3878d9b4a64d1c2a68c1b36810994e78c1d448cd9c3a90e18488111d3a78f1a4868b213e78c9b3878c183268f1d3c84d194a6131f3858d98306941b3480c973864e1c4258c962e6cd1a3a90e194a5d1963860e203668d1e2e68da4326ce202c74ba03874e9d (by decide) (by decide +kernel))
    (checkedLeaf 61381696 96 0x3280c9e2e60d1a386d2183058d995060c1b3e64c983864da44270e9c3e78c1f3c68d9d3a6ce204270e223290d223270e963c6cd9a406cd9a406132034810203868ba5347d01e3274e1b5474e1f427d01a2e891155278aa0347cc983280f1940591183890f9e3a80ba43670a983268c9b2c70b1d325d11b3874e993a5d0a2386cd9d3870f963e64f233a68b95346111a3464d27326ce9e348519a34890214464e213488f9b3068b9e (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 62168128 96 0x2c6501b3668c9f2c6d09738651343468c1b2a5d11a3c68d9f3c90d9d3a84d9b366cd9b3c60d1a2e6cca02ea8e223a7d01c366cc9a3c6ce9d32590203a7121c4488d9d3e6531c3874fa23264c20325cda13c84ea33078e9c3a64d9d4274f175071098406cc9836951a2406cf9c3674d9d2e6cc243880e9d386d01d408ce1f4894e1a2e68b1a2e88d1b3c64b193c80e1c408cd254270d973870e993268dab3288d182e94a9b3aa101e (by decide) (by decide +kernel))
    (checkedLeaf 62954560 96 0x4459098345cc973860e973060e9c3a78ca13454c1b3064ba43868d1c3488f223a6901e346ce203e60c9a3288b9934a0c192e68f9d3c74c98306cd9e365cc1b2e68d1c486101a3280e1c546cf9e3870f1b3664d983a5cc173094d99366cc1b3284f9d3470e982e7121848690182e6901d366d11b3c60e9b2c78e203a6cd1830b0b9c3c58d1a3a64e1638652253460c9e2e70c9d4070d9d3468f1c4478e184e80e1b3874c193c71119 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 63740992 96 0x3860d1a3080e1c3878f16426cf9c3a6cd1a3690ba63470f97307cd1c3e68fa43a74e1e366cc99446cd1a6660d1b327cd972a7ce1f3c6cf183270d9f3678ba83a84fa83660e97367ce2a2e5cd9a3a7509d38790223a7cc9e3e751a24060e9d3650f22486ce9d2e74e274480bae3874e1d327101d3c6ce9b2a5cf1c4468c1e3078e1a2e58e9e3071199327ca9946710183068d1c3064f17305ce972e7ce933a7cd9e467501c3275199 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 64527424 96 0x306cf1a4064d213868d1a427509d2c6cd99348121e3c6d01742811992e8cc9b387ce22387ce184078e9f3058d173068f9e3878d98485d29b327d1a1385ce1e367cf1a4070b99367ce163c78f1d3678d9a3264c1b3060d9a4068d183284e9d389cc993478d163069f9b3c8ce1b365cc1b5074c1c3494b1d4a655153064c9b4068e963668b9c3e5cd983660d9d3a5901c3078d993460e983e68d994258c1a2e68c983c74d173288d19 (by decide) (by decide +kernel))
    (checkedLeaf 65313856 96 0x3c68d203064c1a3c70d17445cc1c2e70d972c6ce263464c1e3c692994e70f1c4c6d1973870d9d3a70e9b3a6cd1e3690e973058e993468c9d2c6521b4874e1f3c70b9b305d1983058e1c48551aa386ce17386ce1e3064d202e68d1b365cd243a60e1d4a6cc9d38790a14c64e9938a8e1b3668e9f3c60fa3306ce253078c17366cd993e6cc9b426909e3864e1b2e64e253c68d1c3884d274278ca6367cca5346149a367ce17346521b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 66100288 96 0x3064fa23a6cc9c3660f193a70c9d327d01b4474c1a3474b173a60c9f3854c9a3870f1b3a6cd19367ce994068e993a64c963c5ca9e3e80d9a3484b9c36690213258da43264d99346cca03258f9c34692a6326cc9c386cd9e326101b365cc9b3880d9e3a64c19346919d446109e5678d9b3668e1a4480d982e54d1c3664e1a3468d19306cd9c3c64d1f326cd183274f19306d09a3074f192e68f1d3a9501f325cb193c78e184a5cd17 (by decide) (by decide +kernel))
    (checkedLeaf 66886720 96 0x4260c9f3c70c1834b8c9e2e68e97386cd1e346d09e2e64c98387cf223c70c9d4e5cc9c3880e184068f1c4264f1d30650294080f992e5cb9d42750202e78f1a346cc1a306cd1c367531e4264ea4626cd1e3270d173c68e20385cd9f3e70b9a3070c99366cc9f3470d1b469909c446cf1a385ce173264c1d385cd1f3464d143e80b9e3868f9a3660eaf44710183c8d11a387cb1d366cc1d327911e349cf973864d293864c993a64f9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 67673152 96 0x4060e1b3084c9b3e68da232a4da03270d963464d9a547cb223c8ce18306919a346d0994a690193474b9a3490f9d36acc9a4870e983a78ea03670c9a3a78d9a2c60c172c7929d36710953274d9c2e64f184670d1a3e78c992e6d1212e5cf1a3a64d973c6cea33a80c1c3268d9a365cd1c3260f183c611183e810202e74e99306ce993484e9c428d2153664c963484d9a3c80f994064d1e3ea0c1f306ce1c407cd1d3650f253465097 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 68459584 96 0x3070da33a68eaa3c74f1c3260c1f5480e223c7511d3860fa02e8d71b3478d993670b1c466d11f3654e9a326cf174e88d9b3464f1b3268ba04060e19347501e3e6cc993c68d202e60d993254b953a6ce994674e1f386cc1a466cb194068e9c30750983474f18407ce243468c193864ea53274d22329109a2e60e9738713174a5cca34e80d1b3460ea0367cf1d38690983a8cd9a3a60c9b368cf22409109b4474d98307109a3864b9e (by decide) (by decide +kernel))
    (checkedLeaf 69246016 96 0x3464d9e3c6909d40750a1385cd1b5064c9a3670f263c64ea23a6111c4e78ca43664c203c6ce1c36813183c78d1b3e5cd973874f9b3468d1c32790a02e6cc9d2c74e99446cd9f4078d193c68c99425d31a3c70c1e307939a44c4c1a2e64d994264f1c3264d213c98d1d2e60b1f4670e9a3058d994e88e9c3265019405cf1c3e74e20366d2183460e1b4078e9c346cd18368d3173a74d994e60c1a2e6909a3270f183e6cf214680d96 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 70032448 96 0x346501f3668ca33a80e1d4058e993e6cf1d4874d213668e9a42750a64e5ca9d3e64f9b3c80f1d405cf1d4878d183e54d9f3478e9744651172e80c193869619367cd1842a50193468e97425cc99346ce9b3a5ce224674e993e70d1e3ab8c9f2e60dae4260e22307119c3478c232c5509c3860f9a388cf1b467ce1738713213284ea02e6549a4064d1e3258e1f3c50f264468e1a4a84d1c3074c9a4864ca33470e9a2e5cf1a4478e98 (by decide) (by decide +kernel))
    (checkedLeaf 70818880 96 0x307971d3e50d1e327101d405d09c2c70d1b3458b9a386ce1f3a71196367d31d3664d1c2c64d983064b993e6cf1d306cd143074e9b347911f3460c253268d9a3e5cc99349511f3a70d1d366101c4e98da02e94d1a30b8f9f405cfa23470da13e70da23878da13e64d1c3a5ce1c3460da13c6919c3e7ce1d46a0ea42e6cb9a3268d9b4460d194c68f18448cd1e2e74d98366911a3e64ca4345cc153270b9c4084f9d3684d1b345ce1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 71605312 96 0x325ce1c3298f993a64d183a84d1d3090e193264a9e3274c9b3478d2c3068d1d366d11a3a6d51f4888f9c446cd1e3068e1b4678f173274c9f3c6cc183660d994278f1d3458e1c4070d1b3c64ba23a84ca04084d9736712a5387cd273a64da63a84c9a32813214070c9b3a80f1c307511a2c64e9d387901e2e60c983a84d1b4e58e1f3e84c9b2c6ce9b347901d326cd9b2e5d0193274e1c327d219406cb1f347cd993474e1b3664ca8 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 72391744 96 0x3860d9b3870d9d3660c9a3a78d9c3278e9a3674ca25668e9c3080d183668c9e347ce173c7531b4068e1b3258e9b426cd9b3884d9b2c5cd19427cf963668ea03460d1e2e84e1b3a58f983264c2e3668c9a406101f4e6cda23a64d9f3a88f9b3260d1a3a5cd21347d7994464e9c3668c184a68e174284f9b3458f1b3890d983e5cda53468d1e3468d1f3088f1a5058e1d3c612193664f193868d1f3a651a1366cb99427cf973c78ca2 (by decide) (by decide +kernel))
    (checkedLeaf 73178176 96 0x4478e1a3e5ce193888d963471298326d09d2c88e983a6cd1a3668f9d3868d9f3268c9c386cf9b3c6cd984258d175c60e192c70d9a3a5cd9b3e6cb1b2ea519a407d11d3464c26449cc1e3264e183268d1c307d49c366ce183268e993c8101b4880c203e68d204280f984668d192e6131d3678e1b2e6519a446cd9d3485017386cd1b3a85024367ce99427cca04478c9f3269020446cb993480fa14470d1a3c5cb28346cd1b3860d18 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 73964608 96 0x3e84f173a60f1d387141c346cb1c327cc1c367cd9a385d3253694d9d4664e992e88d1b2e68e983474c254a58e1c3c80e1c325cc993474b9b3478d19365d1193e68c9b3474f19306cc9c2870d143280d9a3854c194a54f1d3c70f1c3070d213e68d1a3860a9a406ce20347511a3268f992e5cc183870c1d3c78c984a64c993e64c995470b993860f9a3288e2b3a7109d3c78c173458cb43c68c163680d1b3e80e193260c9c2e74f1d (by decide) (by decide +kernel))
    (checkedLeaf 74751040 96 0x2e74e9b4060c99365d11e4470c1d3a54e983a790193468a9b4268e1b2a70f193860ba33a68f19408ce1938850a53a64f9f328931d2e6939c3258c193a7111d3664e973274c9b3084ba03480b9e4e88e193074b9d3870c225e80e9a4460f28427cd1b2e68f1f2c610983860f1e3a68c993c84f1f3278f9b3080f193c98b9e4268f1b38a4d9d2e6111c3678b1b3674b9a3664f263658da53468d9c3a6ce9d3a74ca3347931a30a4e1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 75537472 96 0x466101d3874e253c60c1a3290c1e3268c1c3e64f99366ce96366d31e3494c183484b1a367cd1c3284b9a3074f193284e1b327cc9a386509f327ce16526cd9a3878e1f346101b327cf1d3c78f963678c203264d1c3064b973494d994c68d9f3460d9b326909a368cf173e6cd1f3868e1c3868e1e3684c213c6901a3470d974a6ce194674d964088c1e4a64e974e68d1e32750213a84e18406cf243460b21385ce193c70a9c3a6901c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 76323904 96 0x3280d183260b984464d983e90e9b3670f194870d9f387ce194658c27366ce1f366cc982e693173270c1e305d7163c8509b3e60d193464c9a2e60e9b3c74d9a3e68b9d4664ca33a68b9f3680d9a3268d1c365d0982e54b9a426cc993678d983070e1e3478e1a3670caa3c70e9a3869197387541a3a80d9e3460f1d3a650223660c284078d1a3468d263060c993e60f183074d9a3468f9b3274da82a70ea13068e993e64b152e78a96 (by decide) (by decide +kernel))
    (checkedLeaf 77110336 96 0x4070e98487cd9a2e9cb193a590213c70e24328cd9b426cc213668e173a6cf223e5cd193660d9c4258c1e387101d386911b306512a4e68ba23c7cc1b344cba2367ce9a3c50b9b3a70d9a4270e973088c983e64e993071318407cda0386ce1e3094e193468e1a5c7101b3460b9f3a6901c4c64ea23888f9b4c68e1c3868c99325d1172e78d173e7cf9a3470b9930793a03a9121a3e98c9d388539f3e64f9b3874d9a367cf204c68d9d (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 77896768 96 0x3464f1c2e64e994070e1f2e94e172c78c1a3060c9c366ce983c64f1e4870d9a3078c1c4870f1f2c7d01b347cc983470e193298f9a307d0293868e9b386911c3874b9b306cc9b3a751a33080c193280d1c4078e9b3e68b9b345cf1d3670f244c90d9c386909c30890183674e183468e973868c993880e1b30792973460e9a2a60c9c3884b1c3460fa03074e183260e194490e9c3064fa03070d984278e1d3c88da53c9cd993270c9a (by decide) (by decide +kernel))
    (checkedLeaf 78683200 96 0x326ce17406cf963a68c183a64e1a3070f1f3e6cc973a80c9d3254d9d386cc183a60c984480f1b3e84f1f406ce9a3688d9c3c5cd1c4a64e9e3e58f173868e9a3068e1d3e64c1f3a7119c386cd1f4078e2040753a3426911d4088d1c2e80c3236a0f993e68c9e3474f9a3068c9a3e68d1e3e78d9d3274e9e367cf1e2e9901f3258e9936a4e9a4068e173c78c1f3a70d9a3668c9d2c70e1c3090e9a34652994868f183a6cc233870ca1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 79469632 96 0x3458c9c3668d985080c1e3490d9e4068d9d347cd1c526cd19326cc223a7109e2e78c26386509b2e74f224070d173258e1b306cfa13e5cb1f646d3193470f1e4070e283478f193c54e973a74c283274e1d3478c173a5cf9a3a70e983c68b9a3658c194460c9d3c6cd9a3468f1c3668e983664c1a4064e1d3878c984270c1c306cf193058f19386511f3068f193464d1f3654d183a64ca7466cca43888c1d3464c9d3c94e993a74c9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 80256064 96 0x3064e173868d9d3268d1a3c70e193260f1c386ce1a3e70e182a78ea1346ce9d3464e184464d193474c18406d2193c64e9f3064f963c88c194684c1a4278d1b3c6cf193a5cf1e3c6cf9f3e80c193c7d39d34810993c90c9b3e74c1f387ce993e68d9b3e68e194258c23385cd99306911a367ce212c60f1a308929a2e68d1f3280f1b4264e232a651973870e1e307cb162e74d19487cb993270b9e327129c3470c17406921d3a7ce18 (by decide) (by decide +kernel))
    (checkedLeaf 81042496 96 0x3470d18407101d446cc1b3478d99306ce993c64e193c68d1e3a550184e7cd1d387ce9936a4d9d3a78d17348cb1b2c78e9a4274c1c3274f9c3864c993a5d02f3480d1f3890d233864d962e64d9b386d19e4488c1a3e6ce1a3470f9b3078d183e60f1c3a6cd18367cf9d3260e9b3264da23070c9b4470d973a6cd974274c1f4484c9f3460d9f2e74e1d2e64f193c6cc173668e9d3868b173870e1e2e74f9d348501b3284d1f3e88d9a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 81828928 96 0x3288d215060c1d487cd9c3254b173c5cc9b326cca74084c993268da23868d1b34690193080d9830b8b963e84b9b3a64ba54a74d1a2e58c19386caa3348101a446cd19347cf223a8cd1a4474c9d30751a44664f1e346cba54064d2038653193e7cc1c4070d1c387511b3c70d1a3a60d9e3a714192e54e9b3668b1b3c70d183480c9e3874c183a5cc99346cd9c426cf9e3e7cd9d3090d9a3070d1d2e70d9b4090d9b3468d1b3c60c23 (by decide) (by decide +kernel))
    (checkedLeaf 82615360 96 0x3c7cc1e2e6101a4c60f183058e1830692983a7cd184478d97365901a346ce9e4e710993a64d9e3278da03258e9b4674e19429cd9b427531c5270e17466cd983468c1b4260c984470b213870d993684e973c68e1b326cba03a78c19326101c32990232c80f9a407cd1b3658ba53c58c1e3a78c9c2e90d9b2e94c993464c9c4068c9d4274d2c3054f1b4c6cd992c8101c306ca9c3664d183874d992c68c993a810a23e7ce9b3c6cc99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 83401792 96 0x4474e1a3e7cfa33070e1a3660c9a326d09d347cd98367cb9f366cca2308cd214470b9b4460d9c3060d994664a9a3468d98386cc9f4070e22366d21f3858e982e6cca13071526326ce1a4670ea2326cc9a3a58e1e3864e9d3e8501e3060f96386d09c3068f1b3490c9a4c68c1a3a54f9e3888e1c3460c9b3a790193a80d1c3268f1c3668c993864e9c3660c9c3870e203a79020346cc983660b193064c9f3084f1b3868b1d3668d9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 84188224 96 0x2c7cf9e3070e9c3280d98406d01b3470f993088f1f3250c183c6cc203064f193868c9c3060e233a7cb9d3684b9d3474c9e4074c9c3c68e1d3e74c1d327ce163498b183c78e9838790223890e1b405cb9a3880e9e466d29c3088e1c286d01d3664d1c2a78f993260b9a3084e9e427501d446ce9f447901d4660c1c2c74f983c74c1d2c60c9a3668e193464c9b389cdad3868d9c3e6cc9d3670c9d3494b9c4494e96368529e3c54e22 (by decide) (by decide +kernel))
    (checkedLeaf 84974656 96 0x308d0213490f1b327cf9a467cc9834651174460d992c60c983c6959c446ce9f328cc974474e1d2a614243474d993860c9f306cf9c2e68d9f4070c983c68ba53868e18306cea25258ca23e74e983078e19306ce993670f233870b9a40591172e6cf963c6509e38651193074c1e2e68d9a3a6911c3264f1f2e5d0a3306cd983490d1e329509d4264e1c327cea03e70c9b3a80e193e7532d3a54e1d3264e993e6cc9936710173678f99 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 85761088 96 0x3a8511b3e8ce9c4060d203658c9a3890c1a425d0a838651963664f213470b963a70d1c3468c1c3470e183a98e95465cd163474da32870e985270c9d388cc19305d2224260d222e6139e3078c1f3664c994c5cd1b3668d18426ce973a6cba4306cd9f3264d9a3670b9e348d1a0307111b3c70e1e366d1a53c7ce183468e1c3c58c99386cc9a3294d1a3a64e983a60d1d4098d183084d18426cc9c3288e1d387ce21325981a4060fa0 (by decide) (by decide +kernel))
    (checkedLeaf 86547520 96 0x465cd98367101f3a7d0173878c98325cf194268d993868c9d3c64d152c5ce183c64e9c3080c153870d1b3c70e99306d11838711994064e1d4664e9a3474d1a34652963e88d972c74d203a68b993e6cd1b4864b1b308121e4268c1b3a60d9a387cd173c6d11b3470d1c3470c9b327109d3671223307119c3874ea1306501c3864e212e7d09d3065018366501d326ce1932a8c98328d09c3c68f18367d09c3a7cd9d385cc9b3090d1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 87333952 96 0x3c70f9a3464d9b3650b1e4264c993264c1a4c84d1b309cc993074e1a3c70e993264c18466901a2e60d213e70c9e326cca03084f9a3a6cf1e346d19d366cc2b3274f173e5cd1b3a7cf9b309129d3e5cba0406d11e4484d1c3a64ca03474fa53a68f1b4674d964074d1f366ce1c3084f1b40852173468e9a468949a4270f1a2e6d01d32610983688c173270ca13c78e9e3284f994278d1b3674e204060d9a3c6cf983a68f9d3c68d98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 88120384 96 0x2c5cf1b3270f9c3e64f283264c97308cf9b3068d213a6d1993684da03668d1a2c74e99309cd1b3c78e1a3674a9c4a5cf9a4270ea83a5cf9a2e68c193e68e9e48751972e78d193468b1c3c68c9d2e6cf9e4278e993654f99346cba13460f9a3860e192e60f9c3864c19366cd9c3674c996658d193e712163a74d1e2e6129b3470d1e367cf174464ca03688d223870c9e306509b3498ca0367909e3494da23470d1c3c88d19346cd1c (by decide) (by decide +kernel))
    (checkedLeaf 88906816 96 0x3874c234e70d17326901d3860b183a78c9e2c612184258f1f3c6109e3268c98366d11c426919a4064d153c60d9e2e78d9a46a4f243070d213868c973070d183468e1e345cd9832690183690e97385cb9c386cd1c3274c992e64e1f3068c98345cd1a4a78c1d3e78d1c3658e9c4c58e9b4664f1d5284b9d30610193a68e9c345cf9a345cc183870f193460c1c3480c9b3094e9a3a8cb1f2e5cd9f448d11c3a80ba2366ce1a3870a1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 89693248 96 0x3864b9f305d1154084e183c7cc9a5260d9a468511d3a5cc994a94c992c74e1f3078e213c68d1d3e6cfa33070d99348d1192e78d9c325cb993268d194068f153268b9f3868e9a3868c1c3c64d98368cc9f387d0a13a60b9c346cc1f3a78d9c3a58c1b3a60c183a950254460e9c3084c9c3c6929d3a790194264f1b366cf9f3c88e1a34755a536693992e7cfa0347519940753a034790a23878f9e3e68e183274e9b4064da0386cd98 (by decide) (by decide +kernel))
    (checkedLeaf 90479680 96 0x4068e1d2c68e264270d1e405cd1b3e98d1b3474b9a367ce18306101f2e64f203a64c993cb8c9e38690193264d213a60e9b329cb1a3c74d1a3860e974068e9b327cd1b328101e3898c183464e99306cc1b2e68d1e3a4ce993a84d9836691993c6cc1c3268c1d3c70d1b3260f173260b18325cf1b4470c9a386d318465cd972e70d17367cd9c3c68b173060c185868b9c4474d983460e1c3268c22448101d3c64d21346d51c2e7901d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 91266112 96 0x3e74d9d305d1193668f1f3e64c9b3a6cd9e3a6d01c365cf9e325cc9d3c74c1b3e6d199405d09f3264d223474c9c3c68c9c3874e1e3470f1b3a710a33470f1b3a64e1b2e9d0174268c9c3670b1b4664b983a64b983060d9c3ca4d9c3a6ce985868d20447ce1d2c58b1e388511a366ce9d3484d1d3464c1d3070d9a3c74f203860d99446cb1b4070d9d3474b18346cf963858c973278f9e3474c183870f142e74f1c4280c97347cd1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 92052544 96 0x3468e1b3a8909a307ce9d2c74d1b306d0193270c9b3e64f283078aa22ea4d183a7cf1b3464b9a3078d1a3064d1b3c68d183680c9a366921a4a6519a365cd9d346cc1d3664ba43a78d9b3264da03e64e192c6ce183268da13c80d994468e9e3e64e213660c9a42610973c78d973c6d19b3858c1a3464c982e60e1a3270d9b327d09b3e8d39b3c74b1e3a7d09e367d0994e70c193264f22606ce9d3a80e222c7cd1b3464d983074c19 (by decide) (by decide +kernel))
    (checkedLeaf 92838976 96 0x3290d963474e9f3a70d9e326cb993678ca04680d1f366cd1c3a78d1a3470da02c60f9a4c9111b3464d9a385cca03680ba03674f9932691a03e58d984060d19327111a3070b983674c9c46a4e99326cd1c34acd9a3a611193858fa03e6cd9e3070d21366cc1b2e6cf9a2e60f1c388cc1936610964e6101a4260c1f3a74fa23678d9e2e6ce212c5cc993860b964494e1c367cc9a306cf9d3c6109e2e713973c60d1b445cc9b3880c9b (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 93625408 96 0x4478ea13464f213674f9a3a851a3307159b3064e192c78b99385ce1b3c60d99327d0973474e1a426ce99385d022348109e3a8d1a02e8ce973070c1a346cb972e68e173c70c983478f172e68d9d3654d9c4064d9f2e60d1c3470c1f467cf993868dab3c78d172e64f9d3c851993870d1e3668ea43680e183e5ce9e3464d9d3064fa13e74e17307d19b388d69d3898d9e3a78e1a3890d973880e183674ca33e70b1a3264a97306cd9c (by decide) (by decide +kernel))
    (checkedLeaf 94411840 96 0x3858f1a3658c173854e9a3a64c1e465cd173c90e253268d9b4074d993c78ca03068f1b3c60fa0349cf984e64d182e68da14668e173264e9c3060f1e366cf193e7ce203880ba04464c993088c1c3070d213260ba13464d9d4c80e9b346ce9e347ce19346d3193280b9b366109a3668f9a2e78c1c326949a3264da02e78f17367121a30614223a6d1973660e983460e9a3a6141d347911b4c70c204264e22326cd1d32d541a345ce1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 95198272 96 0x3674f963060d1b2e793983668e1d348cb993a6cd1a3884da3367109b3a7cd1e3274c193260e9a38710234658c19486d1a33468c9c3678da236a50182c78e9c3c78e1d306d1323a6512636a4e1f2e6501d3c74e9b4654d1b3460b173860d993474d9a486d31a3c64b973a6cda0387111d3064f9a6a68c1f3e64f9e4474e9b365d21d385cf1b3e7cda13e78c9c2e70e9b347ce974c58d1c4a6cba0348501b4070c1638652983a7579d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 95984704 96 0x3470b2b2e74e963268d9c34891193470d183a6cd193674f983288b9a3c7941d3a54b193864d9c3678e183464f1c2a6ce98366cc1b4260c1a2e68d9b365ce212e68e9d3870c193260c9a306ce183074e9f365cd964e74ca13464fa130753193a8d1193670d9b3a74e194e6ce1c387cd9d4268e973870e1a3e90b1b3c6cc1c3c811182c68fa2406521e3864d9b36711213264e173890f193a70e962e68e223c68da4366cd1a3c64e9c (by decide) (by decide +kernel))
    (checkedLeaf 96771136 96 0x326cd1f4480f9d3c6cb9c3270d1c3c6cd9d3488ca3326cd193e78d9e3890a9a4260e9a3674e9c2e68e983a6d2193474f1b406cd983c7d2a0405cd1a3cc8b9b406cc973a64b1a3678d1c4e84f17346cd9d3670f193a68c994060f992e9101e5268c1c3c74d1c2e6501a3678d196674c1632710a03680c97326ce9a306d19d3858f1c3a70d973a6ce1e367cd9c3468aa03480c9b3c6cc9d4470e18405cc9c2e74d254258f1f386121d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 97557568 96 0x30596214264d224470c9c3e60e1c3e5d021326129d3288e1c3490da2348d09c3870f1a326cb983470f1d3064c993688ca13a68a9730a0ca03860da4366cc9f3a54e9d3670d264078c992e71096307501c4461121327cd1c46790203c6cd1e42810203478c193470da23674b973870e1b349139a3888b99308ce9d3c5901d3878ea23e70d982e54c9c5278e9d3888da14268f9b3a68d9f366cd173874d213a80ba13e6cc1e3488c9a (by decide) (by decide +kernel))
    (checkedLeaf 98344000 96 0x4488e9b346939b3674f1d3470b9d32711223270f98366cf1f3e70b973c84d207070f9c3a6ce9b345cd20367911f386d31d3874c973e9d09e3474c203e651243c70c1c325cf193c5ce9b3c74c9f38650213a80c9b2a64c1a3074c9f2a60c17385cc203a68c1e3e8909d3454e993868f983674e9d406921f385d09b3c80e972c5d11b3c5cd293664d9a4e78da14460c1a3074c20306cc9b38a4d1e327ce1a3070e99345cfa83670d1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 99130432 96 0x3a7ce1d2e68c9938713193478d222c64f973e6d11d4090e1c3e70c973a71319325ce273c68e1f3664e995468e9f2e68e1b4c6ce9d4a80f1d4878d214850d986678f23325cc183864c9e2c74e9f346d09d3860d973858c973864ca23a5d1173658d994698f18388941a3e5cc1f34752173c8caa33e64e1b307101c3870f1b3e60f993488e973068f974464c9b329119c3878c1a4074e9f3c90d1c3a78f182e7cd9b3c60e1d3a74d18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 99916864 96 0x3680d9c326cea33c70d193660bb23868c9d2e78f9b4274f993469021345cf993e5cd9c508101a3c88d173068e992c74f1f30610993884c1a3c6d01b3468e193c74f1a3688c1a3868e9a4480f1c3c84d1d3a58e9a2e7109c3e9cba53264c1b3674b1e3874e9b4270b9f4888c9e3475022386901e3474d9f4068c1b4c60f983a7931b3478f1d3e90e173270f98386ce1f3e80d1a2e7cf25345d1214270d19487d11d3c70f973a70e98 (by decide) (by decide +kernel))
    (checkedLeaf 100703296 96 0x3e6cf9a348cd982e8d0963c70c983484c20325cf1a346cd982c5cc9e3668e9a4260e18487cba43a6d3213880c173074f1a3094ba13a7d09b3458c993a60c9c385ce243a6ce193078b9b3668da02c6ce1a3078a202874d9e3284e9b366511a328101d4868f943478d223e64b1b3c5d09e3a69020387549a388109a3460e193670d983a6ce9d4aa8e1a405cca03658c21466d01b4688d18307cf18366cd213a84f983e5cd1f347511b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 101489728 96 0x346cd9a346cf9b3684d17365cc994c7cd1e3270b17328cd1a3268c1b3c60e983881119328cd1d3a6cf1c346cf9e3e68d993a6cf1d3674b1f3670f9a346cf1c3674c1a467909f329561c3a6cf1e346cf1a3680c193a74c203a68c1d3c6509c406931a3280e213874ea13458d1b366109b3e7ccac3464d983e710383868d223c6ce1d2e90d973870d1a3a74d173e64da54474d18328cd9a387511b3258e16386cd98285ce20426cd9a (by decide) (by decide +kernel))
    (checkedLeaf 102276160 96 0x32791973c5cd99366ce1b306cc9d327ce1c405509b3484c1c2e69119446929a346cd184260f19407cd9e2e78b993a7ce9c368149b4088ea14074d9f34651183868fa03a7cb9a386cd99326501b2e7cd1d3a750a3406cf1e348102a4078f993a692a13260b9e3668d993c74e994058d192c64f9b3674d15306cc1b428cd1a2c64d9e3064d9f3668f1a2c88d994c7519b3a6cf1b3878d1c3c70e1b3678e9c305cf183864e993c54d98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 103062592 96 0x4474e283a64f9a4058f9c3469099407cd1f4460c184870f203678e203888b9c4a60e1d3498ba33a64d9c468951b3264d202c78d273e68d202e88c1b3884e1e2c74c9e3e80da43690f1f306ce9a387cca52e7529b468cf9f3878f194a68b9d3474b1a4684d1d4864c1c3280f9f388cc1a4284d983654b173278e994e80e9d4a5d01a2c6ca993080d193874c1a4460d18325ce18387cf1a3c68e1a3a68e9b4464d9c3058b9a306941f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 103849024 96 0x3a65098346ce163864da3326cb23367cc962e6cc9a3c84e203a78ba03068d9f4664d213084d252e6119e4068d183878c9a3868e963c711152e6cd182e5cf985868c253478c973468e1b4470f9b4264f173868d163c6d01c385cf163a5cf9d3470c9d346ce9e3874ea2307901e3674c18326cb9b4868ea54274e9c366909b3060c963c70b9f3e78da02e78ba9385d41d3460b97406cf9c3260d173a84ca24684d9a3668c184070e9c (by decide) (by decide +kernel))
    (checkedLeaf 104635456 96 0x3e64d9f3288e1f3068e19326cc9c3874f1e366cc183468d9e3868e9a467cd1d3068d213068e234c655243c74d1b328ce193a7ce184a74b9e3a64f9c3460c9a366519930691193e60da34658e9b4470c983668f1c3e7ce222c6cd192c5d0983079024306cd983465097365cd21386cb2b449579c306cd9f446ce992c7cc1a3c90ea03a6cf973064e203c5ce1a3268c98367cc9e4660f9a466cb184268d1a4c5cd9f3470d193c64e1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 105421888 96 0x3a690224e7cf992c70c1e406cc973e58e214a74c993074d1f4274d1b3c84da23c68c9f4484e9e3688c1b3e68e9a3474c9c4a8d0204064b993264e993870e1d3290f97407911c3270c9b2c9ce1c3068c9c2c74e9f3274c1532551992a74d1e306cf1c5c70ca02c8911a4270d9d4864f1e3274ea33a58d1a4468f963270c1e3274e1f3258d9b409cd1f3078e232e6d39e3a80d153c6cd9f3a70e1d4068d963864b973860e1a3468d1a (by decide) (by decide +kernel))
    (checkedLeaf 106208320 96 0x2e710a134790972e7d0a42a90c9b3278c993678e9c4488f183c54e982c58e9d305549a3064b9e446909e3880c9f3474e9d366ce1b2a7cd1f3e6ce9c305ce9b2c68c1b4268c9d4260e223a60d193464e9c365cd993064d9c308901a3c64c1d2c711a044791984468c243c68e953a84b954464fa33880c9f307ce173274c18346111c2e74d9d3c68d173a5d11b3088da43068c26426cba23068f193c74f9c3a7541b3264e973888d99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 106994752 96 0x306cd9d3c7cb9e3c74ca03c78d1c3870f9d3668eab446cc9a3664b9c3a70d9f367909d387101b3478d193478ca63278e194a7cd1f3e84c9a326d0183464d983888d1d3068d1a3684c973c68e944868e9b4274e993889398347ce1e366519f3c6cc23347cf1f406cb9b369cd9732751a23e6cd993264d9c3074e163c58d184664c1d3678f9c306cf1e3e70c1c4878f983074e1c3c810a03e651a53260f9e3260f953870e1a3664d99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 107781184 96 0x3c8cc1b3a90f1b3c74e1b3070e1a3a70e19327ce173870f9b3a58c992e6911c3868d993668e19366ce9a3c98d1a2e6d0984258c98326d09f4294ca03860f173078c1a2e70e163270e9d3a6ce9b3c68e9c3a60d973875129408cb1d3268d193678d173868e203464d1a38a4c1e446921e3e68c9a2e74f9f3e74e9a348119e4460b9b306cf9f327cd994260d163880da03c70d9a406cf1c3084c174e68d9b3878f9f4064eac3488c1a (by decide) (by decide +kernel))
    (checkedLeaf 108567616 96 0x3478f1d4464f984c70f994070b9d4674b9c3670d9f3a70e983e78d9b2c68d173ca0b9c34692203870e9a3264d1f3864e1f4474c9a3c5cc993860b98348109d347cf1730791173a70c994860ea6307cd1b2e75317407cb9a3294d19487909f3260d983074e1a3c78e1b3278e18365cfa73268d9d3668c19326511636614224074e9b2c88a1d2e74ba5366509a3e9ce9a3a71398307909d346cc9b405ce9e3268d9d3474e9a3480c18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 109354048 96 0x2e68d1f3e6cc993664d9f407cf993268c98348d11f3a590993870ba03c6901d3c70f1b3680e9d3a74e1a3678d1c34751995068d9c3c70e194274c1e3870a213a8111a3a60d9f386cd1b346509c348d1184664b1c389901d3470f9e3060fa2306d21c3668d99347cd1c3674da03a68f983064d1a3268c1b425cd9b2c6cb213690f1b367cf9d3890b1a3a7cf284860d1b405cd1d5474d9f3e74c9c3278c9c3e78d1d407519d3460d9c (by decide) (by decide +kernel))
    (checkedLeaf 110140480 96 0x447cd9932610183864a213c68da23a6cfa4306cd1c3c6d09c3e64b9b4490d273890f9e3c60f1b3664e21388cc9f3860c9e2e80b1d4c70c95388cc20408539b3488c98367cd193ea0b21387529d3c68c9c3270d202c70c204270e1d3674ca3348cc9d3a6cf192e64c9c4280b9d3464e992c70e1c3680f183870d234270f18329cd9d3864d1a3661098385cd9c36710194a5cc1e387cc9e3e7cd9a3880e1f3280c1e3a6119c2e88ba1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 110926912 96 0x3268f9b3468c993cace1d3464c9b36693973068f183260f9b46811a03a6cd954868c183a68b1a3e61317405cf9c307cd1b3e5d09f3a6cd1f3e60d18328cea25464d233868ea442691983864f9a347101a3a70c9c3a54fa83e5d1993a54c192660d1e3880c22328101c3a68c992c60d223884e1e3660b994064d1e4068c1f3470e193684d18305cf983a60e963a6111a2e70d9d2c70b9d3e74d9a3270b9e2e5cc9c3a88ea14874e1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 111713344 96 0x3474e9838a0d1b3a7501a387101952d0d263a68f9b306cd1f3078e23466cd18426511d546cc1c3a80e1d2e5d0193a70f9d3c5cd183278f9d3670ea53e74d1b3c74d204674ba0305cf1f366cf184a90e1d3c6ce9c309cc9a3a7111a365901d6a80e973c68f1d3a6cc1b306cb9d3668c9e386ce9a3460c9b405cd9c3c6cf9d346cd9e3460d97327ca193668f1e347921d4258f9b3c6121b305ce9f3a6cc1a4664c9e3c6cd944071019 (by decide) (by decide +kernel))
    (checkedLeaf 112499776 96 0x4868e1a3c6119d4074b1d3e5ce1d3685116307521e3e6ce193260c1d4494b1a3a5cf1d4a5cf1e4a54e22346cd213070b9d3e58b1f34750183a74d193084c963680b993a60e9b2c74c1a3e70c18389511736692983a7cd9c2ed0e9b3c5cc983870d1b3264c9a325cf204098e9f34a8d98345cb1f387d01a2e68e9c3660b9a426909b4058c9c2e7cfb7607d0183684c9b346cd243a74e193694c233074c9b3060e164274ca53274b1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 113286208 96 0x346cc1f3284d9b3a78da23a6d198327cc9c3e88c9a3c68c9c3064d97406cc9c3a80c183a64e18365cd9c3674e9d366cd163e5d31f36790183270e983088e9b3a88d9e3464f173860c163274d1a2c6cea23a68c98346cf1c326cb9d4660d99406d4173274c1d447501c385d31b445d0173ac8f1f4c60b9d36650a14870f1a3074ca13460d1e3870d1b3a84f9e305d0204e60f1f34651992a80c19426ce9838752283478f1c3c78e95 (by decide) (by decide +kernel))
    (checkedLeaf 114072640 96 0x347cf1f3a70b18367cda0347cf213274b194068d17387129a3a7911e386d01c3a78d1d3c6d01c3878c9a3a60f9e3a60b97386cd1d4874d153e711a74480d184e68d183c80e97386cf9a327d01a367cd19347521a3e64f974070e994860e223874e1b3674e1b3674ca3426cd9d3068e9c38690192e70d1f4274e9c3674f173e6ce1c329cf9c3664c1e3884e203a64d9e3460f1c3a58b164064d973088d19309511b3284ea04c74e1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 114859072 96 0x3690e18346cb9a3274c164e74ea34260e9b3a6509b425ce1d38a8b963460d183458d153674b174a5d5a15878c2236711162c64c9c367551d327511e3268c9c3258ea03a58f223264e1f3880d9a3a70e9a4888d1c4668e9b3c88e9a2e74c9e3074b1f3a78d19306919c305caa34060d202e74d9e36a91182c78d1b2e78f1d3260ea24268f183468e9a38a0d1d3068e9a3e5cd1e3270f1b34b0d9a389ce16305cc1f346129c4060e9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 115645504 96 0x4084c253c78e203460c9c387cca03870b253c78e173c70d97347911a4464e212e80e9f3668d9f3888c1e3464f983a690a1388ce1b4a74d9e3474a9c4278d9c405ce17347511a2e68d9b3680b9c3a74c183678e1a3884e983e6101f2e7901f2c74d172c58a9a3278d963078e1d3864e1b3e68d1c2c60d294074e1d2e9cf1a4474d1e34710223270d173670b1e40751204c68c21387d0254e6501d3c5cf1b38750193480e9a425d19b (by decide) (by decide +kernel))
    (checkedLeaf 116431936 96 0x386cb313264d9e3c78d99308909934752203070d1e326cb993e68f2c2c6d2163a70d1a2ea501b3864d17445d0a03c78e26327cea0327909d3a7d11a3a60d9c2e70e9f3860e1d3a6ce1c3664ca33864b9d3474e2d4474da52c6131a4475018366ce24345cb263480e9e2e712993274c9a4080d1a3a693993e58d1d3260c1d347919c3860d9b2a790193a74e193c6cd18325cea04278c233668b9b3870ea23a6929a36a50155684b1b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 117218368 96 0x388119a2e7cd9f3c6909b2c6cc99388cca2328509d3e5119c4070f973458d1e3c790194084b1a3284c1b4680f963668f1934693982e74c265080c9b3658e973264daf3260d1a3e70eae2e5cc183e8cc9c4670e9c3290e193e5cf1b2e88b253078c9f3a78e1a305ce9f4270f9b3e60e1b466db993868c1d3a78e20445d09d4284d173e6cd9d3668b98309139b4c64d9b347111938816202e6ce1d3280d9a3a611213a5d51c347cf9e (by decide) (by decide +kernel))
    (checkedLeaf 118004800 96 0x4068d98347d01c4060b203688fa1526109c3698c204070e9b38652973058e1b346cf1b386532130a4d962e64c1b3c5cc24527cb9e3090d9c36894983e5cd9c4060f1a3864c223068e1b3e60c1b3c64c214464c973464d9b425cb203aa4e1a3a78f1f387cf1c3468c994860ba03a74e1b327d49e367511c2c7ce9d3e8ce22325cc1c3268f19365cb9a3264e1b3264e992e88c9d3868d1f34856233480e9e3068e1a3868c9e305cd21 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 118791232 96 0x3264b9d4480e172e88c97447cc9a327509a365d0213c70d183884a973e8cc1f3470d9d4270e1a367cd9f348cd1a345931a3268e9b3664a1f4258d19387cd1d4078c183a651193a74c1c3e84c273674f9b3284b983a6cd99366ce1b3468daa326531a426d19b365ce163e6921e3a78c953c68e983664c973278b994e90c9f3268d973660d9b368519a3068e984098c2230a4d223058d9a3268d9e3064d9b346ce993c60e1d3abcd26 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 119577664 96 0x4268e9a3868f9f4870d9c3a6cc993070d9c3258d1b3c7ca9b3060d99366cc98387cc985c98e223a6519d3268e1d3a68f1f3a6cf1a3470e1e327d5a15490c1a3e88fa032790162e58c993c8ce22309cd1d4870c1a3078e9c367ce97406d31f3474d253a88fa3446ce19387101e3a68c992e64e9c3e60e1c3a78d993870ea23a70c174474e1f3a58f183268e1d347501d3658da42e78c192e811193c7cf1d3264c9c4070c9c3870d1a (by decide) (by decide +kernel))
    (checkedLeaf 120364096 96 0x4e60d9c388cc1d3480c973a74d1c3c74c9f3e61128406d09c3a5cf1c385cb193e58c18346cf9e2e64e213074b9a326ce17385ce9c347d41b3670e1c387cb9e3c64ca33464e9b3c68e9e4c7cf1b3a590193478f1b3660b993464c20326cf9a3074ea64270e1b327cc1b3474c16386539e3c7901c3668c973860f19385ce1e2a64e983a74e9d34651994058e263468c183664c183c70d983264f1f44650994668d1c3680e9c305cd28 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 121150528 96 0x4678da12e7501d4c64d1b447cd9c3c5cc195470e9c446921e3274f1b326cc9a3a70f1744a8f993e8d31934a0d1d3c6101f4470d994068c9f3684d1c32790192e6cf1d3874b9c2e88e9b34710953a5cfa0365d51d365ce183a74ea03c7109a386d01e3c5cd1b3474b1a3c80e1b327cd9b3670f1a3c5d19d3a5cf1638811973468e1a3278f183874c213a6529d3a6cd9c4c70d1c3268d9b50a10963878c9a4c7d01c2c68e9b4070e1a (by decide) (by decide +kernel))
    (checkedLeaf 121936960 96 0x4a6d01b3a78d193688d983690e2a3c88c18345ce9d346cca7346cf203c78e9b445cf9f2e7109a4664c9b3880ca14068f9f3874c9b3480e973c651193c74f1b4074f9b3a8cea540a0d18366ce213070d99367d01b3a80d963060c9736713a13888e173c68c983a68ea43e7cf9f3270e1a3490d1f2e68d985068d98407909e2c64e1c3a68f183264b9c346d09b3464d9a3e88b9c326d0213e6cca7349cda12e5ce1a467cb9e3a60e1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 122723392 96 0x3a64c9b3858f9a467d1a23868da43a7cb9a3e60d1a466d1203878fa0385ce1d3c651213e60b983a64d1a3260d95306ce983c64e974288b9c305d11e407511d3a810193078f20366cc973274d9f466cf20345cd9a326ce993a59198486109a3a68c1e3664c9e3058e1f3488da03674d1d387cc993870d1a4660f1f4068ca23464ea03a78f9930b4e1f3468c994074d1c3864c1a408cd983e550a73868f9e3664d9e2e68d9b2e6cc16 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 123509824 96 0x3e70c1d3a7d01d3a68c164a64e1e387ce993058e1b3a78c9b306931d3870fa5368111e38652183684c283a64d1f3078d9d427cf1b3864e9d4668e9a3660d9e3078d99346541d3861095466cd9b3c68c1e30891993874c9f4064da33284d1e306cd174280ea53070fa62e5ce173c68f1f367d0a14278e164060f994074e193c6cfae3a8901c308ce223880d19387111f3270b1c3664d9f3880c9a408501d3c60d974060e183470e9a (by decide) (by decide +kernel))
    (checkedLeaf 124296256 96 0x3474f175268d163a64e1c3678e9c3a8901f3a74e173680b1d36590193ca4f214070e9a4e70c994884d1d3258ba14671218325ce994e70e983458c173270d9c4074b9c366ce18367d21e5078c203864f9e487101c3864e993068d9b347cc1930910993868e9a306ce993c6cd9b3670c9a36711963e6d29a3274f1b3a64d9a3c7101e3070c9b3c8cc1d2e80d193670e223a6ce1c3e650994090e1e3c68d1a305cc9a3474d1a365cfa0 (by decide) (by decide +kernel))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 125082688 96 0x42595204c5cd9c42653193460d9a4078d9d4268c9c2e7cf1b4074ea73664c192e78b203a78ea23660d993880d9c2e78d1c4078e1c3084e983a64e1a346ce1b385d09b3664da83264e1e3864e993c68e963c71019427cd9d427cca5506cf1a3278c1a5058e9b3c88c1e3480f1d4464d1b3864ca34e58e25306cba23670c9e5470f1d406cd9c3868d9d4a7111f4a68d9c3690d1c4260f183074f1a327ce193a98d15407cd1a3c64e18 (by decide) (by decide +kernel))
    (checkedLeaf 125869120 96 0x3864ea32e61218347ce99307cc1f3e68e173c78e983258b1b2c68c15625cd173480c213c9119c3460d18406909c3468d983474e984c64e9e406cd1a3a6cb9d3260e1a3660c993c80d183a80c1a3078e194c6cc9b4478c9b3a6cd164070e9a4668f263a78c994080f233878e9c3490d994670d9d3668e163e7519e3c84c234064d97427cf1d3a60ea03278d9b329cba730752253460c1a4064b9e325d219385cd1d3074d9632810a5 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 126655552 96 0x2e7131d3c78faa38650162a5cb9a3460c1d2e80f973c70d994668cab3268c9f3880e1b365cd9a3880e1a3860b193a7cc213878c173890e1c3a64d9b5674e1a326cd193a60c203268d184078b9d306cc983860c993a68d19346cf9c347121f3684f1c3470b9b3e8169a2e80c183260e9b3878c1c3e68d1c3060b9f466d09d326cd1a3864c1b3878c99385cc9c3e7d4a1386cc223c694193268e9a3668b993864d9c3260ea03861199 (by decide) (by decide +kernel))
    (checkedLeaf 127441984 96 0x3468f9e3874c1d366101e3278e1c345ce1c346cc97307541e3078e963260da0325cd2744792974090f222c78d983668e193870c9a386511f3880d9b3e6521b5c78c9e3275516367509e3870d1b385cea63c68d1f3898d1b3490f243c64f992e74e9c505cf1e4a64c9f326d01b2c70d9f446901a385cca63468d1634851a03e58f183884d18326d22038710183a6ce9a306cea13684e18426911d3a95098346cd9b4870c1b3e6501e (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 128228416 96 0x4078b973681325387181d3660f1f4870d193a70d19325cd97427cc1e3a78e1d2e88d1b3c6cf9b3874d1a4e64f1c3678c9b3a7501f3078b18427539d3c6cea73a60f194870f1a3c910a53470f193e58c9d306cc9b5060d183c7cb17326cf973870ea2326cd983a58f9a3284e1f3ea0b19346d3973274d1d4078f98487929a385cc98526ce1f3868c1b2e80d193468c1c3474d1b3060c9a306113c2e70f19326cc963670c9b4080c1b (by decide) (by decide +kernel))
    (checkedLeaf 129014848 96 0x386929e3e8ce9a326d01f3858c9b3484c1e346ce9c3278d172c7909b326cd9d3680d983260d9d3670ba0388509b2e74d1a4258c9f306cda04064d183a64b1b3c68e9a3454d9a3e8509e366cd1b3460e1c4e5cc9e2e6ce224064c1d3480fa03274b9a3670e1f3a690a828690963c7901a3060e1f4078e984e74da0587cf1a4264ea14064d983880d1f2e8919a3464d1e3c70d1f3460e1e3a60f1b3860d992e78c203a71225345ce17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 129801280 96 0x366ce9b3464d9b3268aa63268c213c78b9b3478d985064f1a2e88f174474d9e366941b2e78d1c326d11c368cc1a4268e9e3a58e1a4268e1e3070f9c4870d9b3874c1e4460f9f3a5cf1b326d09b3c5cd96486959a3270f9b3460c9d3654c17386509e366ce1a3860f9d4468d1b3c6511b3274d172e64ca2366501c4270e253e60c1c327d41a3a60d97386cd9f386ce993878e1a3c64c9e3c6ce172c64d9b3e9111f3c70fa34488f27 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 130587712 96 0x2c90c1b3a68f23386cc9f487cc1b486931d4888d99387cd9a328cd223668d1a2c64e9a3898e182e6cc1c4678b9e4c64ca83a64f973e6cf1c38690a04474c9f406119b3664d9c3470c993270f9b3078e1e5074d17325cd172c68b9e3c7d19a3e8d19c3c68e9b346d2a1348509a3088da3325901e2a68e99367cd9b4470f9e326cca43670d1c3080c982e8cd19366cf1d3e6511b2e68e144a711a13074aa13c752994a58c9a3684aa4 (by decide) (by decide +kernel))
    (checkedLeaf 131374144 96 0x3660da2466cea0385ce223c68e9b32710184268c1d3878da03678d17346cc9e3e84ea03878c9b3c6cf1e3478da13458c1c40650194e6d09a3e6d1213a68c193294e993c70c9c307cc9c326cc9b3e70c982e88c1e3c70c9f3c70f202e68e1b4288d234060f1a3a68e1e3070c1b3e70d9a3290e1b4a68f983a8911c3074e1b3460f2f2c6911f3e74e1d3c70c9a3e68da24671297386d49b3a5911b3a64d9e3664c1f3684e9a3280d22 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 132160576 96 0x3468e993880e983658d1f4280e9a3460d9b3a64d183a6ce9b347cf19308ce9a346cea03a78c9c3270c9c3660b994664da23260ea93a74f1a387119c3470e183668c1930650173684e1e3a64d9c3850e974064d9c4670d983c70c1d3264d193e80b9a3878e9b3480f1c306ce233284d993274d994260d99309cea05068f21366cc1b3064c1c4c5cd9d3068da3309509e4470f1a3298d9d4084d194260d1b3054d1c345cd17327921b (by decide) (by decide +kernel))
    (checkedLeaf 132947008 96 0x3674ca03474e9d3468f992c64f17406ce223488f1c387cb984a8102e3280c243058e983268d203860d982e64e9a3670d1f3464cab3260d98466d3193278e9a3468c1f4264d162e60d1c5870d984674e1d3874e9d3c6ce1d4064f9e406ce192e80f1a3c78e993870b992e6521e3c74ca03278e98387501f3e70f193464d1c3878d1d3c64d173474f2044b0c96346cf1f34a0c9c3a70c9d305cb1d347d11f425cf984268e1d3268e1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 133733440 96 0x386cb9b3c791974084e17386cd98366cc173294fa53868d1b38a0e193074b9c4c98e19426cd9f3a78d9a2e6d11b3264d9c3490f984058c9f2c78c9a3c60c18385cc193c6cc1b3284c984068c9b5080f192e64f9a4070ca02e6cd1e366d01b4a78e153c78c24346cda03e7111b3a6cc973078d9f3c78d212e610a13a8101a3e74d183660c99326cd18327cda04874c9d386cc17346909a327929d387cea134611163064e993658f9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 134519872 96 0x3068e9b3070e98369cca63260ca23274d98347cc9e3254d1d3474da23a8d01b329cf1c3270d193a80d9c3a6511d405d09b3a84c1d3c791173458d993484e9f3e5cf1f3658d9a3c6cea132a0ca93480c9b347d1a23c5d0173270c1f3e6cf9b446ce214074f9a3664b9c446d1253e8901b3c64b183e7511f3a68b9a407cf1d4074d21368cc9b3464d173078d18346cc9f428cd9c3470d9d3e64c993c84e1a3078f223ad0d222c60e1d (by decide) (by decide +kernel))
    (checkedLeaf 135306304 96 0x326501f3868d9f2e78b9d3868e9c386cf2a429131f368901a327ce9f366ce9d3064c9a3c70c1e3870c9e6284e9740690163874e183870e1c3268f1c3860c1c366cd1a3078d203664d172c70d1a4e5cc9b386ce993a5cd2066610993c68e993674d973480d9b3e78d27366cd9a347519d305cd9b3468e9c3274d983a80ea1427cd9a346cc1a506cda13864d203e6cf9e4074e9e4080e1f2e74e1e3e68e9b328969e3e64d97426d121 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 136092736 96 0x3c65017445131c3668c1a448ce293674b9a387d19f3660d9d4280d1b3670c20427cf193484f9d4058c97345cf1f3c6101b3450ea430751273a6ce203264c9b368cd1c366ce1f2e64e192c6cb983e7d019329901a3e6cd9b3090d184264f9d3668e173860c993c7cc9b3e5ce994694e993a60c9a3064c9c2e5cd9e387d09c385cc1d3268f1d2e5cea054ace9c3278d973458d9b46a0d1a389d31f387cf9d3868b9f3c7cf97467d117 (by decide) (by decide +kernel))
    (checkedLeaf 136879168 96 0x3064e21326ce1b2e70ca32e7ce9c3e54d184664a9d4464da5426cd9a306cc193668e1a3a60d9c3c68b9a385cd1a3260f1f3464e213e6cd9b366cea54e6cc9c3460d1a3e6921c32691a03668d1b426cf9f4268d18345cea4386cd9e3660e983c8911a3e6cf212a78c9d3880e9a3868e254070d9838851233270f9f3468d1d3a5ccaa3c591984064c973a6cf9d34690203694c9f3a78a9f3260b1c346cd962e650993c7521d2e84b1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 137665600 96 0x2e84e1b3060d204280c1e2e7131f2c60e9f3884e1f3674d18366ce973e5cd1f3664c1e3870c9c4474d98507149a3c70c962c68d18406caa032751193070e183270c24367cf1c3074d17307cea03874c203868e9d2a68d9a3894c1a42750973668f98366cc184e5ce1b345cf974074c213a5ce1b3e80d24325cda63480d1c3a74d263c6cf9f3868b9c3a84fa73460f9c3464c1c3870f9a4a64d9e3265099326551d366cd9f3858e9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 138452032 96 0x4270f193c6ce1d326ce963668d99325cf1d4070d19306cd9f3c71019386ce1c3a5cea0386cf1c2e88f9c4a64d973258ba04e74da43468d9b3464e983a70e1d3c7d11c407941d3864f9d3274e2a30752983a7d0193a690233864e194a60e173c650213280c993aa0e1b387ccaa486cf9a4458e9b3e70c994a74e1a307d09c3a64d973c7129e368d4203c7ce1c40610a13e68d9e3a84fa02e64e193470d9a306199d3684e1a3064da4 (by decide) (by decide +kernel))
    (checkedLeaf 139238464 96 0x4070e1d3070f1e3864f1d44710973470b9b5070fa23478ba43660f9c306cba63a8d3193464d9a3865019526d19a426d09c3a7cd173074d1a387cd1e3c6d0244278c183c78f1e3874d194284b963e7501c3480c9a3270e1c306cd193268e212e60e243c7cd1a3a54c9b346cd1d3e68f963e80e19327111d3c70d9b326cc1a3a88e9a427ce9c3e68c183e60f1a326cd194868d9d4e64d1b4070b174498b9e3a7ce1f4260aa33874c18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 140024896 96 0x2e68c1942912172e60c1742610993668b9c3458d1c3258f233e6cfa03069019305cd1b3c7111e306cd1c4074d1b3670e983058d1d3268e1d3088c1e4874c9a326cc9c32711ab426cb963668f187c6ca9e5464c19408cc9d3c6131c3860d9e4668e1e3c78d983874f1d3c6cb1f3060c973664b192e58fa93674f983460c183e78d192e74c1e325cd9f3878d2e3a70c9a2e6ce182c84d9b4868d983470f1a4468c99307cf9d3474d22 (by decide) (by decide +kernel))
    (checkedLeaf 140811328 96 0x3e94c9c3a68fa13668c1f2e5cb9d3668d193684d1e3270e9b3274e213680c1d3c9d21b3a74f1a446cb983674d9a3e74f1b3a78d1f329ce1f326cd1c3678f1c307511d3668e9f3870e173258f283e6cd213870f1b326cc1c2e64c9b307cd1d306d019387cb1e4284d1d3c6cd203c5cc183e78f18386cda22a6901b3a5cf983a8ce1e3660d9a3460e213258c1d467ceaa3074d1a346d4a1345cd9c2e70e1d306cc9c366cb1b3470c9f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 141597760 96 0x3688e983680f193260d99326cd194e70e192e70e963274d173a74e1e326cf1a385cc1b3e64e183a64e9e3a64f9c3c64e9e326ce1e3a68d2d3c64d984e6d11a3e68d183e691213680b993688c1d36750993670e1a3470f98406cd1d3678d174884fa13658a9d3864e23489cb9a3070f993858e9d387cb1d2e70e19326cd9e3c74d963c70fa54260b9a3678e1f325cc1d3868e9a3470c183070c1c4890e993060b992c6cd173278c1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 142384192 96 0x3a54d993c6cf9a365cb1e468509c3a70d163c64b982c5cd20347111a3a7d21a4264e1b346cd983268d9a507cd9e366cb1c3678c183254e9b2a74e193e68c9b32711993668c193260c1e3270e9b3e810983064c1c3a6cf9a407ce183a98b9b3069022387cd184094d1e328cd9b3278c214264c9a326d0953068d254088b9d3c70e20347121d366cc193a78b983868e1b3658f23486d11b5c74b9c4a78c9d2c70b18305ce1b3c64d18 (by decide) (by decide +kernel))
    (checkedLeaf 143170624 96 0x4888d9e2a7cc1a4470e9c587cd1b2c7539834793973e60e9d3864b9b3864b162e80d1e3264e9b4280d172e7cd1a3874b1a3879c223e64e9b3a68b9e3c5cb9b3068da12a7101a3c60f183c8cc194468d983064f9e3e68f1c3c68e1b328529d2e60d9c3a7cd9e386ce1a3674f9a30611993684fa342750253274f9c3060c9b3688f983e7111b3864c9e2e64e183a7501b3278e96347911c4278da7447d1a43060d9938650193c58c98 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 143957056 96 0x3c68b963ab121b4c80f24546ce1d3e5cc1e3c6ce9d3868fa24074d1d3aa0b973c64f203a652213a74c9c3a5d01b3060c24349d29b307cd993460e9f3c64c173a88f1c2e68c173c6cf9e3868d9a3078ca04674b1b4678da3364cd1b2e70c22487cc1d3c58f23307901c2e68d183c80e183070d963e74e9f3678f9c5670d253e58c9d3874f9b3478e18366901c3e68d9b2e64f9c3e58b984c70f173490e1a3888d1c3e70f1a3458d9b (by decide) (by decide +kernel))
    (checkedLeaf 144743488 96 0x3c70da1387cc262e7909e3874d9f325d11c3869319305ce9c3468d1e345149d3668da13c68e1c326cb99327ce1b3064e1a3860c1d3a74d213884d1a2c64e1e3e6cea3308101f3258e9b3460f1c2e58f9742750a43a68d9e3870f993a64e983264e9f369119a4a84e193874ba12e650152c70d9e3274e9d4260e993480c203284d1c348cd9b2e60f9b366cc9b3468f1c368d09e3a68d182c70d19386cba63064d213484f203c70aa2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 145529920 96 0x3a68d1a3a7109b3860d983e60d2a3468e21327521f3284ea1486ce9c5280f213c70c183694c1c3c90f1c3a70c9c307d0a15464d1e3270b9f4270fa13c60d9d306cc9c406969f4c7131c3660b99346101d3c790983a60ca23a70c1b3c78e1f3a64e183c6ce1a3e68d9e389ce29386ce9c3c6919b2ca0f9c3458ca04860c9d308cc1e3860f9a4e8901c3480b9f386cd1d3e68d1b32552a43268fa03c7d11c3a791973070d1930b8d19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 146316352 96 0x3490d993284d1b346cb99386d0a93c74d993a6ce993e951972c68e18505cb99467559d34a0b993068d1e346cd9f3c70c983454c9d387cd17346d1a43c7159b3e78c1a3a810193a74c1c3474d262e74fa04070c983e5ce9932710163688e9d3084f1f4060c183c58d9b348cda23670d1d3670e9932850a0366d01b3884d9a2a70c1b3098e9c30610a03298f993c60c194268f153264e9c3490b203260d9d3268e1d3874f1a4078c95 (by decide) (by decide +kernel))
    (checkedLeaf 147102784 96 0x3a90b9e3e5cfa13454f98347d29e3a74e9d3e68b953480c22346d39a406cc9e3c74b1a3474d9a3478e1b366ce183258b97446911c4080c193064fa2365cda4307d09a3a78c964270d25366ce9b408cb1d3670e1b327521e3870c9a32790a23260d192c60ba034611213278ca23e64d21388511b2c64e1732611984064ca430690183858d1a347109b2e7529f3a68c21306cd1b3c74e1d306519b3a5cc9a3e791183e7d0193888c1b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 147889216 96 0x366cf973064c1f3264e183270d1834acb173c60f1d347cd9b3e90d1b3468c983890c1a3c70da23058c9d3268fa02c74c1e2e80c993c616173684d1b365cd183c6ce1d2e60c9d3270d193c7921d30652993068e1a3880b9f3470d9d2e5cd163068d202e78c993260e18386cd193c5cd17386d02234954a03c70c993c68f1d3070c993c58b213464c9c306cd163a84c21326d01a3488e1c4264d1a3664c1c3060c24406d01c42811a1 (by decide) (by decide +kernel))
    (checkedLeaf 148675648 96 0x406501c2e70d183064c1a365cf193a8ce99406101e4c5cd9a2e5cda1307cc1f3660ea52e9cc1840610183e64e972a6cf1b3e74b183a6d1192e58e9a3064c18309cc9a3a84b9d446cda94298c9c3470d9a347911a405cc9b3074e1d3c74c1c3670f1c345d21c3470e1d425cc1c347909b3264d1b3478c1b3470f9d3674f203e6101b4298e9d4478d1e3474d9c4268ea13c68f99386511648952233070c1932691993684e98406189c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 149462080 96 0x3a7509b3a74c9e2e68d1d3468e983660ca22e6cf9a3e64e1d3a6cc1a3e60b193a60d9c307d195387ce174494d963454d9a445cd1e386cda22c74e1b449d01b4468f1934652182c6cc9e3c6cd9b3c6cd9c347cda23a74d9c3a98da43280e2a4274f963874f1a4670d9b2c64c9f3664b1e3468c9836813183880e9c3265024326cfa33868d9d3070c993c5cd9c3e78b983a80f972e8951d3660d1a5054c9b3858c9b326d09f3464ba5 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 150248512 96 0x326ce1c3474d1a2e54c9b2e78f194e80e1b3498c1a3a64d98326ce254864c993c78c98365cb9e2e6cc9b3a7d09a3e88f1a3474f9b3874c99327511a3a6d0983880d1a3c80d99347cc9e546cd273860d19426cf9d3668b953468d20348cc9c3c612974c60da434850243670c9d3a84c9936590a7346d29f3e61197366ce172e68d17405cc1a3474c9c3464f963468c1a3a64b1a3454f193084d9e4298d1b385cd1f2a70b9f3e7cd1e (by decide) (by decide +kernel))
    (checkedLeaf 151034944 96 0x3458e1c3ca4c98425d5183474fa3305ce204470b9e4a74e253e71098326cd983670ba04e70e973470c174268ca42e5ce173464c1b2c8901c346cf263470c9b3e6cc1830711223064e9e4484d1d4064c9a307109a44711973e60c9e366ce9b367cd9b3284b9744711193c7cd213668e193c60e9c3c54d1a3c753223870f9e3464f223a64c193668d9d4274b9b3674c9c3878f213674d9a366cd9c2e80e1c4054ea0307101c367501b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 151821376 96 0x407cf1d3e58d1e466cd9e426921e3c95118306952c3674d1e2e5cd273264e194070e1d3260d9a3478c1e3a60c25387111b2c68f9d368d0203880e1c4668c1b3460d1c3868ca62e6939f4274d933278e1a3e60d9930651993868e1b3a84fa23a74b9b3674c1c367109e346d0a23e6cd1a28613a12c78d1b3670d1d3e84e18366529a367cd9d448cc993470f1e3c7cf183458e1b3260d98465ce183c7d0182c6539a426d4213c9171a (by decide) (by decide +kernel))
    (checkedLeaf 152607808 96 0x5464e1a325d19a306cd9d3064e1c3671019387cb17348d29c4058e9d347cd9e387501c3470d9a3e7cd1a326cc9a3858c1a2e84c9938713a03088d1b2e70e1b4474da0386909d327d01d6080c1d3c7ce9a3e64f1a3078d972c9d01c2e710a23260ca83870f98346901b2858e1a3a64da12e78f1b3674c973660c9d3274e1b3474f1c348cd1f3a88e99447cf254878e183468f964254d183a711213c5d11e2e88e1a487ce9f348cd96 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 153394240 96 0x3c6cc993068d983c60f183070fb13270f193864e9830a109d3c68f204660c9e3670b97405ce1c2e7111a4080d1b3470c972e70f9a426d1173a851203680e9c4264e1b3c58d1d306cfa32e64f9b3668d9d348ce973e64c993450c9b306cd1a3a6cc9a3a6cc1d3c74f9a3064a1a3268c184468d9c367cf9c4074c1c3874d24308511a2e5911c3e6cd1a407cca13470f973c64ca03070f9d326909f3a60e192a78ea23670e9e305cd9f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 154180672 96 0x3880b1a3a811243c68e19365cf173a7cc9d4278e1b3884e174a7cc1b4078e984a7102334a8e1c4a60e983654d183874e1c3e5ce173c78e184464e9a3e74d183880f9b3c64d213678e1a366cf173e74e19327119f3860c9d2e64c9d406ce9b3c5ce1d3074d993c711983884c192c78d163860ca43e90ea43e690993270fa6325ce2e4e70c1a32a4f1b306ce1e2e78e9e326d29c3668f1d3c64f993864e9b368cb1c4068b993478d1b (by decide) (by decide +kernel))
    (checkedLeaf 154967104 96 0x3c78e182c74e1a4269198346d09c3674d9e2e90c9d3a78e1f3868ba13268d183ca0d1f4670ca02e591173c80d993064c99466901a366cd1b46550193260b9e3264a9d3a54f983aa8d1a3a8509c347909a3264c9b3274d9e4260da33674c9a3274d9a3c70fa32e64b993a64d984278ea32c9d19a306d0973060d9b3e74e9f3a7911d3e6ca9c3e9509a306cf195674d1b3c64e1f3c74d1a3274e9b3660f1b3668c9e3060e194090f1b (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 155753536 96 0x3a710a13e60f19427cc2e386cf21447561a367cf964278b1a3268c964264c9a4c64e1e3c68d9d3a8cd1a3478aa83c70b9b326cf163270c233264d1c3e7ce1c3488b983a80f1d305cb182e6cc973868ea6607cc9e3e64c193870e993878d952a64e97307cd9b3884d1e3c80d21385d1994c7cd9b3280c193264e9a3470c1b3c78b9d2a88c9a3878d1a2a60f9f385ce9a4478fa830850213074c1c3e7101a4474d1b4280e983e6d09c (by decide) (by decide +kernel))
    (checkedLeaf 156539968 96 0x348cf9b3c74c9f3c98e192c74d1f3664b223e58f9f2e60d99445d0194e74d183664e193674e1b3874cb13c68c9b3c78c1d2e74b9a3a80d1c3c64d993a6ca9b347d0194674b9b3070f984674b9a3e74f9d4c74e9d346d0992e78e9e4a68d9a326cd963680f9e4274c1d3478d173a74c993e8cc9c2e5cb99326ce153874d1e3464c25366cf983080b1e366cd99348921a3a5cb9d3a68e183070f9d3a6541c4474e1a3c70d9b3e64d1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 157326400 96 0x4060e202e64c992e78f15326cc9c405ca983464d9b3a6909a305939c4080d1c446cf1d3880b9d3084d9a325cfa8345cd233270d9d4078e1a3870e153c54b993c78f9d3e6ce9b326cc9e3a88d203674f224c68f9e3080fa53678d223665096327501e525cc1b2e74f19345cb983668e22306cd9b447cc9c3a60d9b3464fa4345cd1e3470f194684a1f3678d213c70c9b2e64d9a4068d203860fa63870d1a3874c9a406cf193478f96 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 158112832 96 0x2e70f9a3468c233660d173a58f98426cd1e3a78d9932750243264e1b386d0a3346d01a4664d1b3060d1e3a64c17347d19a4060ca64c60e2734654a9426cd99306ce1c4264d973a6cb9e406d014328ce193058d97428cd9e38ad01c2c70d213664f99347131d4474ea03c6cd9938851193878e9a487cfa13a74d9c2e70d9d3aa0c1d40655a13660e9a3a5d01a2c78d9b2c70e1b3280ba23278c23306cf163c6cc9e3470d1f3478d9a (by decide) (by decide +kernel))
    (checkedLeaf 158899264 96 0x306ce183464d9a2c8cc9e3e7ce9e406cb9c385cf173e68b1b3268f9c3a6cb1c34691173a70f1e3e78e9d3464d1f3060ea33c6119e3870d1a3658b9f308921b3488d973a6cda1386919f3a74e2c4a74e993a74d203888d193864c9b465cd213288b1d3870d9a3864e993464f1f3864d19366cd9b325ce9836a0c153c74d1e4064d983854d1b3e78c1936790204268e15326ce1a365cd9c3cf5025366cd9a2c78c1d3660e193a78b19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 159685696 96 0x3658c1c4488e1b3674d183ec8e1b3888d9e3e90c1e446d41a2e7cc994078e9e3e7ce174e6901f346501a2e70e243274d1d3688d2332b8d21306cc1d2e98ca63868d1d385d01b3488d9f4874d944864e9c4490b9b3e94e21385909e446cf213e90d97327111a3a6cca1407cd993c6cc9f3464d19347501e3084b1b305ce9d4468da04270ea4305cf1e3458e1f385ce984260b9730711183284f993478d183a610a13c6cd9a3c7d09d (by decide) (by decide +kernel))
    (checkedLeaf 160472128 96 0x32713233080d2132752983874f1a3478e9d428129c3454c183674e9a3cb50193688d183c64d1b326d0183670c9b3c78e1e306cf1f3650d1a3664c9a4468d1b36712a14278f9b406ce9b326cd253c6cf194464e9d3680d9a385d4183658ca1347501b347501b4474e163468f1b366ce1c445cd193878fa0366ce222c64d9e3c64f21347cd193468f9a325901f3060ea13e60d9f3e78e1a4268d1a327501c3a5ce1c2e64c1c2c68d21 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 161258560 96 0x4e90d9a3c78d993660a96386cda13878b1d3468e1a2c6cb9b4a70e1f386929b2e60f963058d1e3e896983e64d1836852263c6529b3660a9d3864ca03868e24426cd183e8919a345cda0345cc993a70d1c3864b1c3868b9c3280d1a3c68d9d2e60b9c3c6901e3270c9d3874b9a3654c1a42691223470d1a3664f9d2a88d214690f173664e9e4078d97366cc9c3464c1a3868d224060d1f2a7529d406cc173060f1d3e80d9e3c74c19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 162044992 96 0x3278d213060c9d34711993678b983060ea12c6ce9c3c78c9d2e6cd9c36651202a7509a3268d9d3c64d1e3064ca04668b993070f1c3a690203264d9d4068e174068ea4306cd99367109c4470e9f2c68b973c78b1a3080d20325d61f3a70f9d3a68c9c346d09d386cca330792a52e78f1b34950223a6d2994080e1d3680d1d2e611943874e173870b9a3870fa14060c9e2e70da03878e1e3c68e242e8921b3488f1c3268e153c68ba1 (by decide) (by decide +kernel))
    (checkedLeaf 162831424 96 0x36855163079016369101d348d497386d197326cda3308111c4088c18367501a3064d994480d9d3668e1a366d09c48750993460c9f2c751283068d1e3084e9c3c58da03a7509e4664e97367cf9c328cd9b4670c9a3074c9e3674c9f4078b9c307101d3e70f1a3264d173e74e973660d1d3494d1a3264d9c3280c98326cd9c3678dab3a70c9e3880c9c3690c1f3e797a3406d1964098d193c611224860a192e6121e3468e9b3c64c1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 163617856 96 0x3c5cf993464d1a32754983c991a1366cd223e78e1f4e88d963a74f1c32950a03874c9e3e8121e3874e273864d9a3478c9c3464e1e4478da23268da23664c1a406cc9b2e70e1a3e7919a2e80e963a68f9a387531e3e7109a4e711163264d9d3274e183a84ea0465d41b3e64c9f3a64c9a3a68e9b3e6ce9b366cea0325cd9c327cb9d2a64f1d2e6d01d3c70f9a3864b9c4280d1c3c68b9a3a64f213c64c15346501a32650983870d1e (by decide) (by decide +kernel))
    (checkedLeaf 164404288 96 0x2a74b9a30714193274e193c64b963c5cd9e3664d203c88f173680e9e3674e98368cb9b3684e9a345ce1c3a68d9c3061023366ce983890b9a4c70e9b2e5cea838651192e6ce1a306cc1d3680d1c2a60e9b3270e9b4a60c18348ce1f3268f973a60d9830a0e1a3e7d0283670f1a3868b974068f9f5885223307119a3c80c9a367529e3464c9c3c9109a3e70c193674c183a6101e365d19c3a59122367cd99446501f366ce233c5d01a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 165190720 96 0x3a8519f3c6cd984a68e1f3664e9c366d19e4668d9a4274c953c90e9c36850953858c1b3a60e193c74c1a2e80f994298c1e365cd23365cc9c327909a2a68da14884e9f3e70d21306cb9d3a74fa04074e9b346ce1c406539840b4d1b4660e993470e292c64e1a3078ca03e80c9f4068e1d3660d203e98e19366cd1e386901a386cb9c3a70c9c3664e1d4084d1d4660b9a366911a3068c943a74f204464ea53864d1c3e70d273e80e20 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 165977152 96 0x386d21a3c70e98385cc9d3490d174880d9a3670e9d3c70f994a70b963864d3c3284c1c2e6cc193669098386cd1e3464e9f6268f21386d01c3278e1b3864f19326911f386111a3870f993054cab3e68f156278c19345d11d366cf203e74b9a52692243478c9e3a69119326cc9d3078f9a3e6ce2430710183a80d9a3064d9b3690f1b2e7121740712a03690ca03a64ba22e64d193670f213084d9c3a6cd9d325cda64658f993878c9c (by decide) (by decide +kernel))
    (checkedLeaf 166763584 96 0x3464e1c466501d388ce243a6cd1a4e70d9d306cf1f3e6d2142e64d1c346cc983864d203660c994e691173a6ce1c367cea13c6cf19367cba22e60b1a4260d253458ea13068e1c2eb4d1f3e84d992a8d09b4274c99366cc9b3678d20346d1162a90e9d3260ea13a78c983aa0d1a3c74b9f4c74d9a3c70d9d3654e1c3a78d9d3078d19366cc173068ca03a617184474c173664d272e68c1f3e6101a3480d1b3464c1c3474e983068f99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 167550016 96 0x4e64f9c3084d9b306511d3884da12e8d098306cc232c84d1f3460da32e6cd9f3a60e1b4070d262e7cf9d4878c16506cc9a3474e1c3270d9a3a6cf1b3a64c973864f9f30691193874c9e3078d1b3478d18407ce193c60e1f3868e183e68c173870c17367cc9a2c78d24365d19c3a80d1f426cb9b2e58c193868e1a3674c1d3e60e244068d9c406cf9a3c58c1d4258f993c68a9d4460d1b3c60ca5366919d4278f183868f2a2e64f1a (by decide) (by decide +kernel))
    (checkedLeaf 168336448 96 0x3a60d1b34a4c9c3c70d9d30719182e60b1a2c80b9c3074b9a3a6cb9b3a60da7466111e445cc1c3e6cf193c68e9a30690202e5ce99408529c3e951993e70c1c3058f9d3e6d09c327cd964e70d984470e1d3474f1c3c74e9d3a68d9c3064f9e3e78c9c346d01b38650a33674e1e4088c993884f1a3a60d252a74d173270c983078c9c387d11d34a4c1c5cb0d193674d9b306d19e38691204874da4327ce9d3464ea2406551b3258c99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 169122880 96 0x4464d203479023346cb1d4a68c183a5cb9f349cd9b366cd1d3270e1a4268f173a6cd9a3c68c1a367ce193e68d9c4670d1f3a85097386cb982e6cf973254b963a64c1a3894e9e5a7509f427519e3a60c1b3a68e253a7ce9d3678e173260f1b4670da03464e163aa4d9c3484c9a3a74c1c306cd973e88c1d3a5cd9d3088ba43898f1d3c94f99306cd1c3e68d1f3474d1b326cba14e6d3284a70d9d3288e1c3e5919c3874d173868b1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 169909312 96 0x3669119346ca253870e993668b983e70b9f2e64ca63870d9a346cc993674d1b3078d9f3488aa43680e9a3264b993c6cf993458a9f386d19c3e80d1936852973858e21366ce9e2e68d1a4268d9b3260e2330610173a68d1b2e81020327d0992c70c9f408509d3270d213c74c97387cc99365cc9b3860e9a3870f223c90c9a3e5cd193288c1d3270d9b3a64d9e3480d9c2c6921c4278e1c2a70a9a3474c1f4a80c1d3674e1e3688e1b (by decide) (by decide +kernel))
    (checkedLeaf 170695744 96 0x4a6d11e3068d1e3480d9b3a8101e385cf1e3a78d9a3264e1b3870e1e488519b2e70d1e3868c9c5a5cf1c3078d9a3274c1e3280c9d3c78c9a3470e9b3868c193474d9a4684d1d5260da13c74c163c8511838592962e80f1c3661116446d1963a58e1a386cd203c6cd1b36a0d9c3670d9b326cb993274f98367501c4470c183e7999d4270c163e88e1a488cd9f3c64d9f3484c1a3c68cab3868f1b2a7519a3e790244468f1a4670d15 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 171482176 96 0x3a64d193260f1e3a7cd9c367ce9c3054b9b4280e28328511d3a6cc1a36891a33e6501d3c70d9b326cd9e3e7d01c3c80d983264d2a346149c3a78e183278e214078d1a3e70d993274d19366cd1b3270b194264e213280da43a78d24445cb993c84ba03278c1c327d51c3680d1c446ce183474b183e6ce9a3470b1f366cd9e2c90c1d3468f173680e193480b973a6cc1c487cc9f3270d9f3688e9e3a64d983060ca73e78b983870fa9 (by decide) (by decide +kernel))
    (checkedLeaf 172268608 96 0x3268d9f4890d98367cb993278aa03668e1d3860c993a7cd9f3464d1d3250f9b3a68d9c2a7159b366cd973868c1f3e78c203c68f18385cc9b566ca9d3e70d9f3080e223078e18446d01b2e68d953490c963864c9e3668da0388cea13674d1c3674d1f347cf17389ce974668ea43e68f22346cc182e94f9a3080e9c346cf18486cd1a3690f994298e9c3464aa23c7ce204088d1c3460d9b3680c9a369501b4e6cd1d3a64f1d3a6cd9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 173055040 96 0x4ca14993a5cb243c6911d2c6101a3c78d98307cd183068b1b3468d9a4068d20366ce2c4274aa3345cf9f348cd1b345cf9a3c58b1c2c84c173294f974484c1c3a7cf213079098326cda42e60f193278d183a68d17386cfa138791963c5ce203264ea042593254278d9d309121b3658e203e7139c4054ca83480e162e7cc99406cd9e4658e243668c1a3864c243684c992e74c9a3a78d9b326cc223a64ea33870d28325cd1b327121f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 173841472 96 0x4679098387ce2c3a78d98327521d388d01c3268c1b3060b1e3c78d1b326941c347ce1b367d1993a6ce1c4280c1c3468e1e3678c1a386ce1d3c68b1a3478f20385cd993258fa13860e1e3c64c283870e253a70c993068e244e78e1b36ccd203c7cd1b367cd193664b1b4480c9e347111e3268e983c7cd1b3060ba23870d19326cd973c6121a3478c9d3468c9b3e70d19367d1183a6d01d3c58e9f4a74c9f3060d183060d173470d99 (by decide) (by decide +kernel))
    (checkedLeaf 174627904 96 0x3870fa14458f1e3670da0366cf1b365cb974654c9a3678da13474b9f3a6d09a3470f9a3e5d01d4478e203868d973068c1a306ce9a3874f243870d193a7cf9a3278d9c346cea32a71395306ce1d3e6cd9a4054c9a306cc1d3c7ce1a3678da03870e994a74f163674d1f3c6509d387ce1b445cc9b4c60c9d387cf1a3a80e973484ca23680d223060e9a2c64f9d2c7cc194479218466cc9c305cb183e90f97406cc1b3458e173a78f1f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 175414336 96 0x46853203a64d1c406cc9a3878d1e3668d183890c193268b9c3664ba03c94f1f38a0c9f3e69322386cc243484d98327511f3468dac326cf1a3868c982e80e9e3278d183264f9c4864d203c74f1d3c60d9a4464f1c3460f9a3c6519a3e78f9e3e70c9f2e710af4668f17645cd1d3a7911b36790163c7519b3c54c9a346cd253070e1c3a58d9c325ce983864d1d3ac4e1d4c68da64c750a03668c993c70ca43c68d9a3e70c9c2e7cc1c (by decide) (by decide +kernel))
    (checkedLeaf 176200768 96 0x4670ba03874ca64860e17348549a4c80db23068c222e8cb1c4070fa42e80d9b3a64c983c7cc9c2c5cd1c3068e193a7d017306cf2b3858b1b3264d9e426ce1a305d0ac3c60b213a6cf963264fa03c70b9b3474f9d3e693193c7cc182864c1b3060e1a38911193e68d193860e1b4c5cd233670f1f4a712214260f16407159c3660d93386d0194068e9d325cf1e345909c3e84ca13a60e1f3c54d1e3c7cd1f406529f426ce1b4268f18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 176987200 96 0x5888f1934791973a74f1d3c74f982c8901d3468b9e4058d9d2e61016388119a345cf1c30710183e80f9b347549f4e6cc983e68f9d4258d1c2c60e183c711163a70f9b3e68ea12e74f9e34ace1b345cf9a3664b9b3c80c173464b9c3e68f9a3484c9b32690183c70d1e3468e163c68d1a4064c9c3864da13284c1f386cc983880e9a3a7ce1c3264f9d366901e306cc1e3c80c273e60d183264f223680f1e3a711174878d202e6cc9f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 177773632 96 0x4274c193280d175a78e1f3c64d1c347109b3c7d0184090d9f4060d9d38753183278c1d3078b20365cd9f3a68e1e3e68e9f3a5d4172e8cda03464da02ca0f99385511c3c70c1d3068ca2366d1963860d9f3aa0d1b3274c204278c1b3070f1b3660e9b3a79119306cc9b3860d1a3a6ce9c3e6cf1b327929f3060f9a3a68c9c3068b9f305ce1b386cc9c4078d1c3e7cc193a70e9a3470e1b3c64d9b3480c1f2c7ce9a4e6d19a3668da8 (by decide) (by decide +kernel))
    (checkedLeaf 178560064 96 0x2e68e1a3668c1c3a50e1b4270ea03a64d9b3a5cf1b4064d9c347cf9b3a6cd9a427ce1c3288c9f3a84d1c3484f1e2a68c1d386cd182e7539c3688ca638610ad385ce9e4488e9b347ce9a3265019308119e3e7101d3680d1730654193278d1a3874c183264b263478b9a3864d18465cd162e88d184060d9a3a70e17428cc1f3480c9b3c6cc1e3260c9d3a70c1b406cd993868ba03e60d9c3878c9b326d0984664b993260c223a70d1d (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 179346496 96 0x40a4ea04654d1e3a80b9d3e70d973084c9c326d1a0366ce1e4274f9d4068e1c3070c1d4264c9a466129a2e74e1b3e5d1164074d203a70c1d326cca13084d214460c9b305cd9c5070b9b36711233260c993a54e1a2c84d9a3280e97407cf9f3490c1a3060d17347cd984884e1b387d09b3484c214678f993680b9a2e5ce213260da02e6ce983470d9c326cda24254f9f38a8bb03c78f983060c1a4460d1d3c5cb9c486cc18346cf9f (by decide) (by decide +kernel))
    (checkedLeaf 180132928 96 0x4270da0366ce1c3294e1a3e8101d3a64e193664c973460d9e326cc9e3a78d20326cf9b367cd9e3c7d41f3888c223870c9c2e70ca63e9501e3a64d993a60e9f4278e9a32610193894f983660f1f4268d183878c9d3088d1e3690f1d3680f9b4664d9c3e850983464b172a74e1b2e78f1c3270c9d3470c994870e993658d193468f9a385cf193474d9c3274f273290c1d4080d1c3874d9a346d0973c88f9e366119c327d09a3268f9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 180919360 96 0x3a78e223674e9b3c8ce9b3c6cc97325ce19348cc18385cc982ca4e9a366cb99306529f3664e983678d19346d2a13874c99366d11a3274d1c3884d18325ce17326131d3264e193a70d183e88e1a3a6ce1a386119b30697193668d9b3070e164064c1b3068aa23a70f992a68c1f3e7121a3a78e1a326cd163474d9c30b8d1c2e6921d3270d1f4670c9c406101c465cd1c427ce194270d1c5074d9b2c58c9f3a70e1738a8e2c4060e19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 181705792 96 0x3068e9d3278e243454e253464d1c5088b1a3c84c1b3e70d193268f9d3c7101e2868d1d3a84c183a6d1173660d1b2c78c1b2e7ce983864d993268f993684e234268b9a449121e4070f993878d1f3a68e1c3064c1a2c58e9a367cf1b4078c1c3474d182a653993460d98405cf943264e163664f9c407101b2e5cd9c367cf1b3680d9e2c78d1f3e98f1e306cf1d3878e9b2c5cc1b3870ea0346cd193c8cca0386d2173c690aa3060e1e (by decide) (by decide +kernel))
    (checkedLeaf 182492224 96 0x389129b3864f1c2e78f183670e1b2e6cc9b386cc9e5664a9e3a70e1e3468c1a406ce194478d1c3470c9c3674f9f3e64f1d32a0c9c3c7ce233e690203a64c193a6cd9f3660d163c60e9c4268c9c3e7cf1b3874d193c68f1b307d3203a64e1b326ce983284c1a3260e9f326cc973880ca34060e1e3654c9f2a84ba13664f9a347cd9b366cf97448d39d3e70e973e85199328cd1e3264c1b3664ea3307cc9c4068e193474d9d4468ca2 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 183278656 96 0x3c6cd1b3060c1d2a74b1f2c6cc1f3468f1b367d11e467cea04078f1a5065219406cf9f2c6ce16406cf982e8cd9d4a5cc193664d9c327909f3864e9b3068c21306cc9b3c8cc97366cd9d3670c9b3264d1b3670c193e78c1b3a54d9a3869099346cf1b486cf9b3a5d59a3a74d9d3874d1b3664f20448119e30590183e58e992e810983e80d183e78e993264c9c3480da53858e983a8cd985874e1e346cb9a3684f9f385cf1d3260d25 (by decide) (by decide +kernel))
    (checkedLeaf 184065088 96 0x4890e9a32a4b1b427cc943270e173260f1a3e54b1a3474c9c3678d1f30a0a9b5064f183e7d21d3a64ca04278c1b3668e193c68f192e88c20486911c386901e3a68f9c346cb9d3660f1b3460e1b385cca13064f9d3c70c182c6501c347d19d3670c9d3460e1d367cd963c7cf1b3058b953068e993c753183c6cc193860c1e2e74c9c3454e1b2e78b1f4a7cd20426cd1e3254c9b3870f993c5cba03c84f993468e173c70f17306901e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 184851520 96 0x2e5d01c4274e9e3a90e9c3474b192e6cd9e427cc184068d1c34650202c94f9b3a90d1836755982e70c22327cd203668da6366ca952e80f1c3a64d983674d193a70b9a4c7121b3490e20368cca1387101834651983660b9f3868d9b386cd1a3864d1b2e70a9c3a64d983a5cf9d387cd1b2e68e193454c9c4080c2a326ce9e347cc183858c193868f9c347cf1d387509c307919a447909d3270f982e6501e3060e993e68c9c386939a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 185637952 96 0x40611993a790203074ea23680d973658c993c5cc9d2e6cd193060d1c3264d223e74d983c74d193474c953288c2a3c70e9f506cd9f3480c1c3284d182e68d9b4664f963460da4345ce1b3884e163a64ca24070c9c3268d212e74e252c7cf18366d41d34690973a78d9e366cd9a466d0983e5ce1e3661019345d1213460f1d3e7cf1c4668d1c426cd9a3e7109a3064e1f3a74d192c7101a347931d3870e1e3a8d01a3268e1b3280f18 (by decide) (by decide +kernel))
    (checkedLeaf 186424384 96 0x3e6cc993e78d98328161f3c5cd983274d1d345d39c3884c98346901b3e6cd1c3878c193a78b9a3270f1f32a111f486cc18328cd1c3c64d9c3c78a1c3470c993284c98386ce1b3068b183a71098326cc99305d61b4264c9a3270c184060d1c3ca0f193470e223a80e18327ce183468d983c7cd184068e20446d19d32ad6223a80e1c3668d1a3a68f9b4664da2425cc9a4069218466cc1d3460c9a3a6cea33e68da13684b1c3c58e1d (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 187210816 96 0x4e5cc9d3478d9d2e70f9a3680d9b4874f9b4a80e9f345cb9d3864e9e389ce1a3268f983258d1a425cf9e32610a34a94da0306cd1c2e6101f347cfa04060d19406ce9b3c60d152c68c993474c973494f9e34b8f1e3e6ce984884ca0386902c3878d1e3a7ce223465016306cb1b4070ca13a5cc1e3874e9c3268d9e4090c1a3264d9b326cc243e6cd97346909c2e7d01f4868c203e60c1a2e64da02e78da13470fa13070c9b3464f1c (by decide) (by decide +kernel))
    (checkedLeaf 187997248 96 0x30814962c64f173668b995694e9b3a60f9b3a6cd185464c193484c193a84c1c3468c9b3278f192e6ce9e3a80e973c60e9b3a80d9b3a74ea04464f1b3c6ce9d3a64d183a60b9c406d09c2e7521f3268c9a36b0f9c3c60e994064e214e78d154458ca44860b973c98e1c346cb9d3878d1c308ce1a3a6509d2e68d1a3a6ce1a3474c9d3c7ce1c4a5d0243480e994468b973264c1b366cb1b3470a9e3470d9f325cc1d3868b9a3658f1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 188783680 96 0x3c88d1b3868c213070f233e68ca43a64c163a95099346cfab3874d9b3460e9b3078e262c70d9b3668d97368ce1d3c80e9c3460b993860b9e3465116387501b3884e9f32614993e68c153a6cd26466cda23268f9a3ea0d9938595163680c1e389ce9f2c54f193060f18326511f3a5cf9b3a80c1b3c88ba63264da33060b1b2e78e21386ce1a347ce24326cc993098c9c346ce183670d9930710203058ea33e58b9c3c6cc194270d17 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 189570112 96 0x3284f9d307cb9a36a4d214a5ce184664b9d2e64c193e7ce994e78d184090e1a3868b1d3474f973458b1b3464d99365d29a4c80b993c8101d3260c983a78c9a3c6cd184070e1d3078fa2366cc1f3660a9a327cd993668f973880f972a64f183e68b9c3c64c1c3a8511b3484a9e4278da03a711183074d1e325cf19326ce983068b1c3e98d243664e163258b9e3864b9e3870e9e3a68d9934590233464e9a3664e9b2868f193a64d1c (by decide) (by decide +kernel))
    (checkedLeaf 190356544 96 0x3658d1a4870e1c405cc993864e192a753193264ca13464f17327cd9b3264d993a6cb992c58f973a94e1c386511f3a80c17346cba52c691994470d9b3c74d1b387501c4670b9b3c80f1a429501a3068c9d3e5d01d3260c993698ca3327cc993a70f9a4878d222e70e952c6cd97365921b406ce183e84f20386cb18325cd98405cfa04274b1a3e60ea0386cb973c6501c407501c3080c972e64e184268ea32e8cc993c712994a68e1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 191142976 96 0x387cb1b3280e1a3a7921a3684f224c6cead2c60ea0327cc9c366931f4088eab40691992a88b9d3870d17345cea4346511e386d19e38810a62e7909c3aa0f172e68d9d407cb993a9cd1a3670f223274d9d3c753a1368cc183064f1f4268d1f2c80c99365cc193e64c1e4670da13a70e183664d9f3c98e1b387cf173674f233680e183284e9e466cd9c46b4e9c347cbaa3260b9c3078d1b367141b2c70f1e4088e184274f205068ca4 (by decide) (by decide +kernel))
    (checkedLeaf 191929408 96 0x4460f9c447cd9a3260f193664f1b3e68b9e4260c1b2c8919d38710182e58c1f307cd99346121b3674e203264e1b3870c9b3e60c1e326139b2e78d1a2e6ce9938690223064e1f3c6901d346ce973078fa52e68c9f2e6d29c3670d9b2a70fa43884d9f4490c99369cc1d3280d1d3868f1c2c68da94258b983658c1a3e6cd9a3064e1f3a850984e78d1b3670d213878f9b308101e388131b34b0d973c64d9b2e6cf1b3a88d1a326909d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 192715840 96 0x32714983468c173664f1c2c7d01b3e5ce9e3e64e963670c1f3864d994088ba42e60d2a2e64c213664c17346ce1d3070f1a3278c99466d1193e8ce174a64e234674d9d2e7ce1b4474d9e2e7519e426ce1c3a7121b3060d9f3270f9f3660e1f3664e9b3854b1b426cb993c74e1b3864d953664e213664d19366cd9c3e70d1a3470da64c60c1b345cd9f326d09b3868e9c3a60e1c2e850a8387cd98365cda03278d1b38613183068d9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 193502272 96 0x367cc9a3070e9e2c80d1f3870f183665019385cc9e4274ca4406cb9c3a6101b3670e192c7509b3a7539c2e68c183a70d1f4090ea04288ca34260e1e3c80d963a74d9c3684f9a30791193290f9b4c7d19b386cd18446cd983a6d4182c70e9c2a70c174070e9b3e68c9c3484d1a3e70b993680e1e5490da63080e1a3868e1f445cba13c68c193068c223a7cd1d3c8cba13c6ca983c88f1b3478d9e388511c3274e1c3070c213074c18 (by decide) (by decide +kernel))
    (checkedLeaf 194288704 96 0x345ce163664e1a306ce1a3aa0e1e345cf9b3c80d183674e9f3c64e9e3a60d993270d973e78e1e3c8111e3870c953484d9b2e64d213a5cba13484c2134810993a6ce9936a531a366ce1b3270d993468e97366cd1e386cc9c4a80c973868da034811184280c163e70c9a3468f1b3278d9e2e5cc9c3068d9f34652182e84f153870b194a58f20326cd984a5ce153a90c993069018426ce1a3a78d9b3e5ce193670c19346cd954668caf (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 195075136 96 0x2e712a73c7cc1c3688c993880c973458e1a3264e1d3270c1c3a8cd193668c203478e1a3c70e223a60da7366cb1c468cd98406ce9c4c690a23a80fa93258b1d3488d98307cc9b3a74d994860d9d3680c983878c953869097388cd993064f1c3058f1f365cd983864ba03c5ce185a6cb9a36810193260b19386d31744610203c612ac3e68f1d4470d9e307cc213e78b1f3c64ea23680d1b366d0ac36690a0326111c3460b9c346ce1f (by decide) (by decide +kernel))
    (checkedLeaf 195861568 96 0x3484f18327ce172c84d983e74da03c890175a68d173074e9d3a6cd23366ce993660b98387d11d4269025387d01c388cb1c346cd1f3464da22a7ce1a3878e223c80d973c6cea53e7121b3880f9b3e68d9e3868ca03a88d983268d183258e9b48b4d1f3074e1e2e6d09c407d1183a6ce9d3e78c1f3a6cf213674d18326121c3e7ce9842650184080d98286cd993e6cba04460c983e64f184474d213678f213c68f1d325cf153488c9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 196648000 96 0x42811193c8119b3e7909e3078c9b307ce973a7d01c4080c983e7cda34668c193260c1b346cca33068d1a3684e19326cd983668f1c4068e183460c193680f203478c183c7cf1b5268d1d3460e1e3464f223664d273678c9b368901a366cc233288d173288d18405cc253a7911d3264f183854b1a2a64f1c3c70c1a3874c9f3c80e243864b9d346cd9c3a78f193260c98346d496427501b306cc213869118445d19b3470b97326509d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 197434432 96 0x3478d1d3470d1d4274e944070f9a3c6cda24084e182a7cc1c2e74d9a386ce1c327cea134851173084d9a4474e1d3884c284064d96386cd23365ce1b366109e3464b9a3a7d0a23488d165e64fa13668c9d3074f153e64d9d3874f173670c2530750213878d1a2e70f9d3a68e1e386501c3868d9f4264d9b346cca13e691994460e1a3080f183668fa53a74d99329911d3478b9b4874d973e84c2f3474d993470d9c3c5d2a13664e18 (by decide) (by decide +kernel))
    (checkedLeaf 198220864 96 0x365cb9d38a50153a6cf1c426941d3a60c154080c963464d19305cd97307ce993460c9f3468c9734850983c70e9a348cd97326d198327109e366541c3478c1e2c60f98326cc9a3e6cf1f3288f183e6cf1b4464f173664e994869117305cc9e3878d9e3868d16347111a366cd1e3c7d0203474d1b3e60d1c3270c993a70b9c3a68c983478e1b32890193268e982e84d1c2e5ce9d3468c9c3a84e9c3e70c9d40691163c60d9a3e74d9e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 199007296 96 0x3678c9e3488ba0445cb1b3268e1f387ce1e3a7d0182e6d01832a8d9b2e650183474e293064d1b366ce9c5680e993470d9f3870c9b3a8101b326cd9c3084e183860d9b3e70c193464f98286d11e4068d1b3470e23346cc1c3278f1d325cd9c38690a4668129d4464d9c4870c9e4268e173c6969e3c78f9c3068f1d3e64e17326cc994698c9c3c5ce1c2c78f1c3a5cf99387cc9b388ca9f3468f96326d21a386ce9e3694c163a88e9d (by decide) (by decide +kernel))
    (checkedLeaf 199793728 96 0x3878e1a4264c1b309cd1d4268c243460d9c3864d963878e9960acca04068f99326501c3468c173260d192e80d1f3a990194470c963068f1c3260ca62e74c183a78c9e3e5cd1a3e74c203460d99367cd9f3074e9c4460d223688d9f426d21a405cb9a3694f9d3a75615405d017466ce9e4664b9934650a254652243880f27388909a345ce173090d1a306101e3074c9b2e78e985270c18387d09932652192a710163668d98307d01c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 200580160 96 0x386cca43a68f9c3658c173868b213270c213270d1f3870e19405cd9a3a74c173874a982e5cf983060d174078e9b347cf1c3260e9e46690183268ba13e5d19a3674c9d38b501b4468c9b3680f1c30751954474e9f3878fa03068daa3858d9b3464c9b346ce1d5070d9c3468b983c64f192c64f1b3490e172c7cd1b3a7cca1526909b369cb99387cb9e3088d9d328511a486cf1b4274d1c3068c193074d1d34a0e9c3258f1a3a70da1 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 201366592 96 0x38791193878f1c387cd1d3e70e19347cc9a3868fa32a68e153064c983264f1a3278c973450da0345921e368902638651213898e9f306d09c42892213c850983680f203a68ea03258e9d3268d98386cea84078c993c5ce194674e193068d1b346cd9e3678e1d3664c9b4670d193270e9a3868b993e60f9d3e64f1b3670c1e3a64f1e4070d9f3868e9a3674f993280d9c4a74d9f2e84c2144792973a64c1b3868ca13250d173670e18 (by decide) (by decide +kernel))
    (checkedLeaf 202153024 96 0x3a7cc1d4060f183e74d1d3a80e99426cc2a3e58d983c64e1f366cb98366cf24325cd214888d9d3678e1d3278e233668c1d4a58e9c3a6521e367961d3a6901b4a5ca983064e97347cf204070d163c611233a60c9b366cd18325ce1a3c70b993a80e1d347539a4e70da234750183a68e172e88b9b308cc192e790164888f174a69099307cc193c6cf1a3460e1f4858f1c3090d973e70d9a3074d1f3880e983880e173a6529c3464c18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 202939456 96 0x3078e9e347cda33470f9b3e68f1f387ce1e36b0e1c325cd193e78b9b3690e963c78f993678e183a5cd1d305cb9d306519c3a810193e78f1b3874c25305ce1e467501d3274d9b3269198408cc9a3c6cb97346911a3070d203664c9a2e7519b3c68ba03a74e1d307ce1c3488d1e3274e17306931b3e7189e3854f973278d98305cc99406cf1c3468c9a3a78f97307cb9f3c80b9f2c58d213064d97406cd9a388d3973664a1d3a5cc9f (by decide) (by decide +kernel))
    (checkedLeaf 203725888 96 0x3670d99327cd1c4068f983064c973480e1c3a70f9e4468d1b365cd9a3658c9c326d0203c68c9f4084ea13464c99366cc27466d09f3080e973670c9e5074c9a4c70c9a3068d1b3c74e1f4058d973268d1f4084d9b465d11b4464f1d4258d9a3e70d973a8cb9c4c5ce1c408d29a3a68d9b366901a4478d9b3664e1c4260c9b4268c9a3a70d9c3e64f9b326969c3e58ea0347901f366cd9a3668da2308921b3070e1934693a03c6521b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 204512320 96 0x446d0a23868f17427509d345cd1d3c58f1d326902332690193e6cc223068d9b30752173068e9c3678d1d3a64d1c3658e9e40654273a64c993460c163474d19365cb973080d1a4278da33c6cc203460d99425cb1a3868e1b3a5d09f4298e1b2e6ce1f3a64b9e3e60fa03860c983a6cc973664c1d3488da3306cc982e6d21e3668c9c4090c9b3a6cc1f3874d9932611173a58f984280f1e3670b1c386131a3a68d9b3e74ea15268b1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 205298752 96 0x3284d983268f1f325ce993278e9f38a14962e54e9b387cd193a6ce984074d1f345d496346519b40690a53c64c9b3e80c23426cd203878d993864c1b3658f983278c9c3868ea23a752973e70f1d2e6cd9e3874e1e4458f17448cc9c4074c193278b9e3678f192a84c1b32713b33668fa5348cba33670e193e714224058e9d2e64f9d428cf1d2e64f173468b9d426cd9b3494c9c3660b9b3a70e97407cd9b406d11a3668f9f3888e9a (by decide) (by decide +kernel))
    (checkedLeaf 206085184 96 0x3478d223494e9b4268c982ea0c235864e1b4090c993e7cd9a4064f9a327cb9a3480b973258e993a7cb9d2e78c1a3674f9d5474d1b3c9cd1b347911d367511c3e68d9b3074f993268e994264ca44a78d9a407cf1d368cc1e3290d9d427129a3484d9e345cc9f326cc97386cc17308cd1a6e5ce182c74c9b36751993260e9b347101f3468e99325cd1e3e6cd1c3488d9b4668dac3c6559b3454da03878c9c3264c9c3e7519e3868d1f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 206871616 96 0x327cf9a326d01e3a74f96446cc983678c1f3870c253674b9a3874d183694d213a7929f306cc993a70b1d3670c2044650193668e9b3a5d09c3268d993a60d184268da53c64d1c4270f9b3074e994670d9f3c88ea23098b9a3460c18367521b3a78ba33470e1d3088c19366cda44270b1e3c5cd1e3e64e182e64d17347cf193a6ce203864d26347501b3084da23264f1d305cb9f3470d993a78c1b3e8cca1426cf24406531e4064d24 (by decide) (by decide +kernel))
    (checkedLeaf 207658048 96 0x2c8cd1f3e60e1f4264c9a426cf21305cba13874f224684c983c64b9c366cf983884d1a3c8cd9736b4c9b3664e25367cc1d2e90f97367cd9c4a5cd1a4264d1b3c68e1a3664c27366cea44478e173e80fa13aa8e1f368cd1a387ce96426cc1f4070e1b406cd174664e983254d183654e1b3260f203470c9d4274c9e305cc1c3a64e9d3064c9d3470d1c3c74c163a74c1c32650a03e64e1a3864d953a60d99405ce9d446cc1a388911e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 208444480 96 0x3a74ba44a60f1b305cd1d3888e9e305cf1d3870c1a345cd1e5070c9a326d41c3a98c163280f1c3e68d9a4080d1d3c68c204264f9d2e70ca13074e1d3874c992e68f1b426509a426cfa3367909c327101b387101b367cc273264d18427511b388ce1e2e64c193aa4e9f3a6d217326d1183660d9844693173064d9b3274c9b345cd193868d193860ea13071319305cf18306ce1d2a88d1a4074d9a3e7cd23387ce1b3060f1c3c59198 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 209230912 96 0x4685128327d69b3074ba034a4f1b4664d983460e1f3874f963664e1d3e590a34a58c9a3670c9f3c6cb1b4264d1a428cda2327901b309d09a3670f193280f993480e1b3a80e1534611234088d1d3870b99325cc194464e173c98f9a366cd183660f19305cc9d3c68e1d3c70d1b2c74b9732751a4465cc193870d973450c9836a4d9734790193c68e9c3e5ce9a3870d9d3878d1e3674d973090d9a445d09c3670e193894e183068b9f (by decide) (by decide +kernel))
    (checkedLeaf 210017344 96 0x3664e99387cf9c4064f983c68d1d5870baa4a68e18326d31a306d0183668da24080f9c4c7cd183a80c1a2e610a03c64f2536652983c5cd1f306cd18346cf993a74c1c3670f9b385d1183298c9d36a8ca1386ce9d3464f1c3c68c9d367919d3864c1e54bcd183264f1f2e70e993870d1c4284f9738814244c7569f4474f205280c993c60c1e3654b983270f1e3a80e9a306cb9a2e7919d3454e9b3470f974a711165260c9f467509a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 210803776 96 0x3250d1a3e6cd9b486cc9c42711203870e1e3864c9b3e60ca542650183670e9e3688d1c3a9509b3a68d9c3074d1a4270c993c78e9b3a84c1e365cd2142a0e16386cd9e3264c24466cc9a365cd9d2c68da2385cc98365cd993274d9c3658e983478d1d3c78ba2308cd22326cea13470c1b3284c9c4270d173660f173a60f1e2c610973a58d1d2e68c963288d973060fa03c74f9e3a64e1e3c7cf9c327501b3074c9a3260c9b3288e1d (by decide) (by decide +kernel))
    (checkedLeaf 211590208 96 0x3670d9b2c94d1a3468b1c3864d173680ca03e81320367cba330750173a54f1b405cb1a2e60c9a3c6d0974060c154068b9a42610983a68f1b3c68d983a70d993278c9c3660c9e365571c3468c963479019326cc1b2e74ba13e7161c3e68ca73a80f1a5070e183268a9c4094f9934890173c74c9a345cd983aa119b2e5cc1c3e84c253468f9f3464c9c3284d1b3468e172c94c1a4678f9a3a710182c68d963c9cf1d38514163874d1e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 212376640 96 0x3e65121385d021387cf193674f273080e183480e1c3c84e983871198466d099385cc9a3e7cc27367909e2e70e9b4070c993470e1e3870c1a4274c9c4660f213478e1a3c74f9e385d29f3674e1a3668e9b3e68c9732b8b2d3c7509b3c7d39e3a74f1f3c6cf1e3274c1a3470e99306ce9d3454b203074d1a30753183868c982e64b95365cf1c386d01f3470c98366921e3a7ce9b4858d98445901b34754224864e183474e9c3690e1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 213163072 96 0x3874c9d307ce1b3a5cd9b2e78da83864d993688a9d5a6901b2a88c183470d9c3c74d1f3e70c9e366cd9c4084f1e3464b9d4474d9d405d09e3a6909b48751993474e182c94c9b32a8e9e2c78e1c3c70f1d4c70c1f3264da13c691a22e68c163a6d01c4078d1a3a6cc1a3c6531a30711992e90e9846acd9f327ce1b3a74e9b2c80c243670da130591a4467cca73664e1b3464b9e3c812153888f9c3064d22488cf9b367cd1c486cd1e (by decide) (by decide +kernel))
    (checkedLeaf 213949504 96 0x3274f203c6cda5366511d3e654973694b9c3c74fa33484f1a42790993e6949c3270c193a710214260d1c5464ea12e74fa03a6cd223878f1e407ce973668f193060b1c367101d446cc9a3670e183470d1b30d1896345999c3664f1c3464c233278d193464d1d4464d9934ad19b3c610a3467511b2c70d9b3068e9a426cf1a3a70c203880b9f347929d3e60da0365cd9e3a60e9e387529c4c78e1a308ce9a3078e1a32812183688e1e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 214735936 96 0x307901d3460f99327111d305cea33268fa5367909b426cc183e68e993270e21326d0993e7cc9f3a5cc1a3890f1836793a53674b9c36850bd366cd973670f1d325d0183674d183c80f1e3474d9d3858c253a64e1b366cd1b4074ca53898d1a3868fa3307cea62a88da43260e1a4474ea0366cd1e3c64d1b286d19b4668d98305cc9d3a58c9c2e80c974674d173660f26327cc1b3880f192a70f1b485ce9a3e690193c6d11c305d319 (by decide) (by decide +kernel))
    (checkedLeaf 215522368 96 0x4298da02e5ce993e84d992c78b9f3470ca13474d1e3c7969a30552173a78c9d326ce173670f993460b98326cc9a4a6cc9c368121836a51223878e9e3c7931b3a98d193e6ce143488c183470aa2366cf9d4c80f2b307cc9c3294d983a64e203668e193c84d25306ce183270d9a3c70ca03680e263288e1a3474d9f3464d194870d1c4a8cb9e4e78e9d3868b183460d182e7cc993870f9e3c84d9838652193860f17385929c3470d9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 216308800 96 0x366cd9b3e78d963078c19346cba53a6ce97366cc183a70d9b307109c3a68e1a408101a3660b173474d1c3e60c9d4664b9a2e78f98325cd1d3290c1f3c88da03a78d9730610203080b9c2c8d2284064b1f346cd9e4860d164298d1f3c78c9f426101a3c8cc9e3c8521c3c6529c3e6919d3060e20365d0993488b9a347511a406911c3e64f1c3a80b993c78d1944750243668d273a70d99326529b3a74d9e3660c9f4068b9a3074d1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 217095232 96 0x2e78d1c3c78e1a3268b9c2e5cd9e345d19b44752243a84e1f3460c983a78c9d406cd23367cc1c3264d18385d2a13688d16387539d2c68d1b306cc9e5c88c182e68da1386ce1b2c6cea62e6cb182c80d9d4868c9a365cc1948690223268d9942612a13a80e1b3c6901a2c84f263460e193264f173064e954088e174288e1f4c7d419326d01a425cf213064d97306901f4068d9b346cf1a3664ca33080f193880d9e3a94c9a2e68c16 (by decide) (by decide +kernel))
    (checkedLeaf 217881664 96 0x3a64c9f3460e193e68e1a526d0984064d973a70c993e6cf193a80e9b4878d984468d9b3680e983e74d9e4a8109a3088e9b326cd224664f9e36b0d183478d9b3c85117506cc18445ce1e4080c9d3c7ce1a2c6cd183698d1a3c80e98326101b347d0205078d2b286cc1b3a78c9b3c68b9d4264d9a3060c202e5cf96346cd214068c193468e1a3e64f1a2e5cda3407501d3064c9f3280c1b34750193064f18367cc2a4458d1f2e79019 (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 218668096 96 0x3c6cd9d3264d9e326cb2030794183a6d1993080e984870d98306cd1b4a88fa5367109a4a80e183468c9c3668e19367109a3a80d1f346d09b3c58d9f4e74a9c3668e1b3278e993878da4386551d388cd9a3674f1630690994464ea13c64d1e4658b283084c1c406cea5348cd953a60f1c367cea03c70d1e3868d9f3864fa25264d1e288d01e3874dab406121c3064d993664f193674c1e3894d1f306cd1b3c6cf22327551d3a70ca1 (by decide) (by decide +kernel))
    (checkedLeaf 219454528 96 0x3a8119f3068d1c3078b9b3664ca1347cf263658d1b4064cac3a6cb993258c9f3268f98309539a3078e9b3c6511c2e74d1b3a68fa04e751192e6901a3068e9530753983a5d21c368cc1b367d01d4a68d9e408d1193660f1c3660f9d3a68ba13c68c193664d1a4464c1d2c94ca2306cf9e3870d973068d193c60e98366cca53c68d963270e9d3064d9c3a70d263478e273c88f9e4871299386d31e3668b193678c993274f164278da2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 220240960 96 0x4070c99347cc9b366cc243e6cd9a3488c1b3660e29325cd1e3c5d1993884d1b2a64da03870da63678da33690c223c6cda43288d193a68f183064d2b3c8cf9a3260c9a2e80a9a3260e9e3060c1c5a64e1b3e74e9e3c85119387ce1d3c70d9d348cd204260c183a58da03c69017386511c3a64f163a80b1e4070f9e306ce9c34710a13460c9a388909b3e54ea0367122a3270d1e3270b973e7131b3688d973680b1f4064d173264b1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 221027392 96 0x4678c9d3880c1d2a750213460f1c2e74f9c2e70b9c3468b994468f1b3468b983868d9b3674e993880c1b487909f3258f973c78d163470d9c3a58f1a427cb163478f1d4060c973068c9c3a70e183488d1a3664ba03a70d9b406959d4c58f1b4c6d09d2c850982e6ce1a326cf1f3658f17466cf1c4c6cf9e346d51f327ce1b4868c18406151d446d49b3464c18407901f3a68d9b38a4e9b3874d1f4088f9d3a811a84050e962e80d9b (by decide) (by decide +kernel))
    (checkedLeaf 221813824 96 0x365cf182c7101e326cf9f3658b9d3668e1f3c64c203464e992c74b9b2e60f9c3a6ce19386ce175680d1c3664d1f4284f9b326d11a365921a3668f1c3c6ce1f4280ca1406931b326d09d3868d9e4274e1c3078d1f3868b1a3268e9b3864da0406cc19366cd163e98d182e7cd183e68c9d3864f1d3c74b9e3c60b234e74e1e345d01938750962e64c183070c9b3a90d9b4668ea12e7cc9d3688d974a98e1a3c88b2d3c64d1a366101d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 222600256 96 0x3c6521b4064e943280d9f3a6901f3268ba7306901a4660c9c3c60d9e388cd1b4c70d9b2e5511c466cc1a3678ca33874e9c3688d9b2e64e243268ea63a7d11a347129e2e75198406109d3460da13c7d01a4274da43278c9c365ce1b507909f2e6901a406501d3e7cd9c2e5cf1c4468c9f466cd9f366cb1d3260d983a74f9a3c80c983068f1a4064f1d349131c487901e2e64e18366cb1c3a78c9b3e6cd1b3a70e1c3478b203660d1e (by decide) (by decide +kernel))
    (checkedLeaf 223386688 96 0x309cf9a3868e9d3854d1a4268d9a3c6511b3664e23406119e385cf1e3674b9b3c68f9b365cc18307ca9c3e60e1e4674d182c84d1a2c5ce99405ce974074b9b3e8cd1d3a71a1a2e90e9e3680c2c3674e9c385ce9b3c691174064e9b3660d1b3260f1a3488c1a3464e9b366cd984868d9b3864f9a2e60e223a88d213468d972c78e212e652ab3268da33060c15325cd1a3668d9e3460ca04070c163068e994274c9d3681098426cba4 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 224173120 96 0x3688c9e3c7ce9e40711a43660da33e750993268e21425cd1e38610152a70d992e78d1e3860d99386ce1a366909f3274d164280f1c3680d1b3058e1a366d0173e5d19e3664f1a3679028327cd1a3874d1d2c58d193464c1e3c54f9d3c64ea23470c9d3670d20447d0173480b185270e1b3c80d9a366ce9e3e84f1e347cd9c4880f1d4084c2b446909e3a60d9f3460f9d3e78c1b2e74e9b2e7509d3c7511f4a78b9d3464b222e68e1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 224959552 96 0x3860c1b2e6cea3385d19c4070b993268b9f2e94c9a3470d9e3c70d22346ce1a347cc98426cc1a3084d203e70b1e366929a4274e97368cb9c3664c9a3884c193468e1b488111c3668c243a64da43870ca5365ca9a365cc9e3a88d1d34851a12e7502032bcc1b3a68f17486cd19328cb9a3c78f1a307cd9b2c70da43c68d1e4674d993a70c9b4a6cf973c80e99386ce963e8101c3488f1d3270b9c4084c1c3060d264474c153468d9e (by decide) (by decide +kernel))
    (checkedLeaf 225745984 96 0x447101f4278ca53068d9c3864e1e3e70f1b405cd9e2e88e1e42710992c60f1b3a60d993264d1d3c70c9f3c58e1b3878fb83870f983668c16386cf973868e1f38692992e60c1f3068c9b3678c183c7509b3870b9c3e6521d3460f1a4074f223c78fa23264ca32c98e1b4a74d98347cd1e3860d9b367ce172e791243470d1836791a33660ca1305cc9c466cd1c406929d367ce212e78d9f3878d1e3068d1d4064c1f546cea22e5ce98 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 226532416 96 0x3278d9c406cd9b346d0993678e1d3290ba53a70d163270c1f2c70c183880b97306cd184478da06c7cf1b3264e273660e1834696a1386d0183a7cb254658c9e345ce18346d3203468c9d4e64d203c68d153460d9c346cc193e7ce1d3664e204c80f1b389909f3a6cd1c3898e223a6129f3468e1e326ce9e3c6cf212e7cc1b327cd9c3c6919b32892183c68c9b4060d9a3268c1d46690993674f193458d21426cf193664e99327cf21 (by decide) (by decide +kernel))
    (checkedLeaf 227318848 96 0x3458c273c690a53470c9b4a6d0a34a6cca03660c27367909a3690e1c3860d993494f203684d983664e9a347cd993650c1b3c5cda3306ce9f3468e1a3e60c172a90d9c3860b9b307d01a32890973e8cd9d34713994268c96325cc9f408ce1d3470f1f3c70c9e3480d9a368111c327109f4ca0f993270e9a3460c97327cb993078d1c36612184c6ce1a3264d1c3c812994284c1d4084d9b3e810993c7cb1f3668f213260c993e6109d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 228105280 96 0x3a84f1f3268d273668d9d2a70c9940750a0367cd993680e9a4668b993670e1c3270f1d306511b3c7cd19366101d3e64b9e426cca1387cf9e3088e27308d11a3480d9b367cb9a3860e16346cd9e3868c1b3470f9d3460b1d38712183a78c9e3060e1e4c7cc9b3e58b9b2e70e964a6d098366cc2f3e7cc1a3674c9932a4e1b346cd1b3280a993264f1c4078d9e3464c1b3a74b9a2c74d964480e1e36691193a60f96406109e2e5d016 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 228891712 96 0x5c990983888f9d4064c993a70d973e64f173468e9b3a590974468e233284d9a3c6119f3a74c183868d1c3864a98326509a3864e9b4070b98445cd9b3664e1d3c80e193888e98367cd1b3264c1f5458e1c3c7cc1a326162830b921a3c60c1e4068c954474e9a3264d203e752183c64d9c4264f9b2a6cd193a8119836890223e78b9e346d119466ca983c64d9b3a78c9a386909d3e64d994074f182c7911b3a8141c5280c19406ce22 (by decide) (by decide +kernel))
    (checkedLeaf 229678144 96 0x2e60f193464d1a3c78c9a4458e1e3a70c9d3268d1e3058c9a3470d1a4064f1b3064c1a50653193c7561a4064c1b3878f243c78c9a3c7cb9c4070f96386901c3e7931a3a750222c74b993c98e9b4068d9a3264e242e60e9f2a68c963070e213e750183a88e1d3658f184268f9f3460b9a2a74d9e325cb9f4068b193458a99388ce1a3468ca2327cf233c70daf4684d973478d1e3a68d9f3068e1b4270f183668e9e4688d1a326509b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 230464576 96 0x3288e193674c1c3470e93325cd183478c97346cf1f3860d173a90c9d3e64ea342612a62c6d01f3850f172e58e9d3c70c163c64e9b385d0183264d994074e1f409cf18368d0213a64e293654c9a326cc9c3e990163670d993464ca94a64b9e368cd9c3c68d983e68d1e34613993a64c252e7cc253a750962e68c193e810992c68d9c3e696993680c1a3a78c18426cb9e32c56163674f963674e9d3664c19386d19e4470f9e346cf9d (by decide) (by decide +kernel))
    (checkedLeaf 231251008 96 0x3674b1c3274c183060f99407109a44654993268d273c84f183874f96347d3173a8919a3a5ce294060c1d4070d194460e974268e203a60e1f3874d1f4068f193274da33478da13660e9c325cc974468b1d3858f262e68d1c3068c9e3478ea2325cd9c386d19b387ce9b3470e213a88c99349519b3678ca03484ba03c60b18365931c3a68c1f4a9cb1c367cf1a3078e9d4c74d9b3258da2327501b3474d1d386cf9a387d19e386501f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 232037440 96 0x3264f9a3868d233670e9a387cf1a4060d16486ce993860f983058e9f365cc1b2c6cc9a345cf1b4e58d9a3270f174a78c9e3260c1f346cc174678c223684ea2546921946650a43864e1c3c64c263674f9e3a7d09c3684e1d3460e233074e214e64b992c60c9c386ce98345ce9e4868e9d3a70d9d447cf963c7cd194278d99408501c3a6cc992e64d9b446ce193664c1a427ce21366cc9b2a7cda13860f9b4a64e1a387cd1e2c74f1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 232823872 96 0x5868d964870f9732892a14274f9d4478f1c327cba52c5cb1c3a70c1b3074ca44268f984670d9a426cfa63678e1a2e50d9c367cf9b2878e193484e21305cd9b3e68b9d3874c183874d1b2c60d9e3e6cb9b305cf1b3c74f1e4664b183278b18348cd9d3884e24445cb9a2e68e98527cd1e3088f9b2c78e9d3c78c98346ce223270b97348cf1a3464e1c3854e9c3c6cf17326cf173870c9d3688e983694c993874d9c326d398366ca20 (by decide) (by decide +kernel))
    (checkedLeaf 233610304 96 0x3660c9c3a6961a387cb1e2e78c9a3e6cfa33a64f1c3464fa53a70d1b3868b193068d9d3874d183a80c9c3c64c9a3661020308919c4678d9e3a6cf9a3e80f1f408cd233460d193a68e1a3874b184c64e21466cf1e2a74f993480d9d3678d1a3e6ce9c3a54d1a305cd9e3478d1b2c74c18388cc9f3270d193c6cd1b4c6cf1b3484d9c3c60b9b3a60d1c3a70d9a3868f9a3a78f9a3068b993e7cd9c3a60d9f366959e2e90d1b346cd9b (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 234396736 96 0x3a90d9848713a03470b972c80c1d3a6d09d4470e213874e193478c992e6cd174260d183a94d1b3664da43a88b9c3260b9c3a6cd233e5cc1a3e6cd983c653994084f174070f1f2c58d203a78f9e5680b992e58d993a6532048552193a8cea13870c99387d199326cd963678c9d385cc973e64f1a34611a03a68d993684f1a346cf173078e1a3678d9a38a4c183a6ce193678f1d3470c9a3e6ce9a3864b9a4070d1d326cd9f4070b9b (by decide) (by decide +kernel))
    (checkedLeaf 235183168 96 0x3a6d0213c68f1d387111a3a60da0305921f3268c203880e9f3e64d1d445cc1e3688f1b366501a3a60e9e387501a3468a9b3684e173884d183c64d9f2e7ce99385cd9c3c6cd1a326911d2e74b1e3270ea2366ce9f4474c9f3c68d9c327509e326ce173660f1f3e60da3386521a2e60d9f4474c1a3a74e9d3c64e203474c184a8ce253474da04264f1b32610173c60f1c3870f9e466cd964464c1a3a68e983860e1e3c6d01e4070c18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 235969600 96 0x4278e1a32712253a70b1f4268c183484c9b4068c98325d01a3678b983468d19345cf983a71021486cf193270c193074e19447cd1b3474e9f3678d1b3064e1d3a68e98346cd1e2e6519f429cc1b3874ea23e80ca14270d223a60b244674f9a3e79224346101e5264c1e3e651953460e1d3290d1d3678da13074f21369cd193474b193074f1f3074f203670f18366ce203668fa23a60d9d3460f9f2e60c193c710244474d1f467d2a0 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 236756032 96 0x3e64c1b3e74d223268a963070e1e3064e223e74b9f3280e1f3664f174a68e1e30792a646b0f9c3458b983864f173a80d1c4664b9a3264c9c3c64c96446cea73c8cf193270e992abcd1f4078e1f3e64d15387911b5078f9a3678c9a3270e183a78d9c32812153c70c9938712a04460ca43260da53a6d0173268d1f3a592214a80c18306cd173a88d183474d1f3674f1c3a70e18327131c3460b973884d9a3670f9a3a6909b5668f2b (by decide) (by decide +kernel))
    (checkedLeaf 237542464 96 0x3c68d974494d1e3678ca13858d194c70d1d2e650193670f233858b1a3660d173480b983470f97325cc9d4264d9e3478e98347cf99445cf9c347cd983864e21366cda13c74d974070d9e3a68c9b3a7119d4070c9b4268d1c3c5cf1d3e64ca54874f9c308cc1a366511a5a7909d3a60e9c385cd1b3a64e9c3c74b9d4a6d09b3070ca3447ce1d3668aa5328531f306cf992e64d1a3e68da82c60d153a60d1a4060fa14a60f982c7d21c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 238328896 96 0x3080c233690d233a68da636794974e64d184670f99346ce9d2e78d9f4c58d9c4274d182c60d1d3a5d0193860d242c7ce173878c1c347131b307cea73870d192c84f24327cd983c70e9b3468d1b3464c213660f163660d293460e1b365cc9e306cd213884d994e68d193a60e1b2e71118385901a3c6cea62c68f1b3a68d1b3464c9c3254e1c2e60e17367cc9c3a6cc193864c1a408909e365d11d366cb1c5070c99347139f3c61099 (by decide) (by decide +kernel))
    (checkedLeaf 239115328 96 0x466ce993470da24480d234c6911c3280e18306901b3078d9b3a70e9a326ce22346511f3260d193464c22366ce1b3268c194a70d1b3660d9f385cc984278e973a6ce9b3e68c1d346cd1e346d1163060e184270c194274f953a5cf184270e1a3460e98446cb9a3680c98385d01c3464b1b3890d9a4e8cd1e3c6cf1a4274e1f2ca8d18406cf9a3698c973654da3447522034751994a78c1c4a60b993e60fa03478f1f3274d9d3c7ce19 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 239901760 96 0x4084c1e3298c9a3a74d1c4ab0d963070c1d4664b983688e194264c985260e1b5274e1d3a70e9d3a60f9a3460f1d32b0d1f3c6cf9c3a74ea02e90da93468d1c3e68f99365d116486cca04a60e223870da04284e953858e9c3c70f9e6474e173c74c1d2e70c173a7109c446509b3a60f234678d21486caa43278e1c387cd1c4268c963070da13c84e9d366cd9b305cf9d326ce23306cba2405cc183a98e1b3a9cc1b4c7949a3858d1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 240688192 96 0x2e68f19366cd173e78c963a64d99366111e3c68e9c3684d1b3660f1c405d31a3870d163460c9b346531a32791a03864e233280d9a3674c183664da13474e9b4a74c973674e1d3698d193c88b9e3470b9f3a753183868d963864d1a2e68ca52e6cf993880c963260f203a7cba33678e2150650a038750184264ca43e68c9f3264c9b387109a345cc9d366cc183068d9e3e74f1d2e74ca43c60d99348519c3258e9c388cb1a3e59099 (by decide) (by decide +kernel))
    (checkedLeaf 241474624 96 0x2e652a43288d1d3878e23345cf223068b9c3c8d0184280f253275099327521a2e64d99408ce9a367511a3670d183c9d01d4470c193058b9c3280d19407509d3890c994064d9c306cf1e3860f24367149b346531732752173660d193468f9d4074d1a3490d9a3670b1d3c6cd21486cd973a70e9b2c78b273c70e173474a9f2e68d9f3068c16367501c307cd2b365cca03068d1b366ce1a468cd19369121b4660e263a6ce223a64d18 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 242261056 96 0x3a7cb22346d1a43a60c9b387cc193c6901b386ce975470c19327cf1d3c84e9b3a74e1c3a6ce9f3e610193464e1c3264ca3366119e3c58fa33e5cc172c78ca43474e9a385d19a3488e1d3468c9848692983874c98426cc9b3e7501d3668d193e61118447cf983868c1c345cc195a64e1b3880d9a345cb993268f1f32a0b9a3c78b1e40650223a78e264470e193684fa23e7911d386cc18307cc9b3064e974674e1a3474d193078d1e (by decide) (by decide +kernel))
    (checkedLeaf 243047488 96 0x347109d385d01d327cc213878d972e6121b3e50d163064c1c3c6cb9e2c5cd1b366941b4064c293284d173c74c1c2c7119f40a0d21327101c3c74d993660ea23a7111e3e5ce1b429901732711a538851213a78f9838911184288f963670ea43a90c1b3e68f993280b26386901a307d098388d1183478d1b3e755173e5d2173a74e193e60f203880fa23698b993674f983a74f9b306ce9d36610183684ca03a68e9f307cf9a3690f28 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 243833920 96 0x386cd9f3a64c1c3e68d1d3a64d173060d1e4474c983e74f1d3268f1a445cc243280d182c78e1f3270ca0348521f308cd2046a4f9d3c61d1c326cca13674e9d4c8cc99345cd9d325901d2e5cd1c3274d984274d173874d973684e9b3070d1b2c78c193864f9f285cf9a3a88d16387101c3860ea13878c9a505ce1d3a64c973874d9c3c60d9a367cb9b3a70d18345cc193264d9b3094fa43868f1a387d21c3a80c9a345cd9c366ce9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 244620352 96 0x3070c9c4e74da034751204868c1c3a8511f3668c193c68c9c3a70c992e78e9a387d81a3e68e993e70b9a3c70d983878d203660e1d4060c203e74f98386521d4278a982c64f9d4460e223e6cc1f3e790213474d213e64da34060e9c386ce1b3468e173a5d1164264d223480d9c366cd1e4674d193474d992c850213aa4c9e3268da1346cfab4c65329329cb9a406ce9b3e7ce1c3c60b1b346919c3264e9b3078e1f3674e184874c9c (by decide) (by decide +kernel))
    (checkedLeaf 245406784 96 0x2e74d1b2884da03e74e9b4a70e1a3264e1e426cf973860ca03874d9e3c80c1e385cc993a60f9c485cfac3884c984458d1b326cc9b4a60c9a388ce9d3c6179a346921d3a64c1c3c690183a70e16306ce2536651993a74c1b3268a9c3264ca03a78f193270e1f306d21e3484c9a38b501a3074b993e64a1a3a60d1f3a89420366cc18385ce9d4494d1d3e7921c3084f164074e184470f1e4274d173c78c1a346d224325ce9f346901a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 246193216 96 0x369101a3a74d27406cea03a5cc193070c9b3680ea63864c9d3054e173464c1a3c70d152e5cc1d3060c9e3e58f1c4268e183060f1b366cc9e3860da43678f9b3274f253474d1a388d1173074c993458e183860c193e64e993e60fa2308919e3280d9c3478e1f3254f9d365cc9e3a70f9a3458da23a6cc193474ea13290f233a74ca13880c9e3e6cf1b3884c983268e9b3268f183468b1a3a74e19345d01f366ce1f3c64c1e2c70d97 (by decide) (by decide +kernel))
    (checkedLeaf 246979648 96 0x3a60c9b3a68e1838950a34070b1a3e74f193e84d9c406cf9c369cda73c74ca23a9521b326cc1a3478e9e346cf9b426d01d305ce9f3268b9f3470ea02e6d01a4a7cd9e4e68c9c3a68c9d3c98c9e2e68c233264ca02e78c1d3870d9e2e70c9b3270c1f36a0e983c88d173468c973e68e194a60d963470e1d34754183861317306d29f3264f223070b993e68ea43a64f1b3470c1d3060d982e651195a68c283064d9e3e6cd993278e1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 247766080 96 0x466cc183e54e9a346501f4c5cb9c3274e1b3e78c98326cd9c3e6ce1f3e78d173260d17306cca93c70d1a4a60d213068d9b3e68e9f307511f3a60e173268e1e3478f1936791192c70d1c3864f1d386ce9b385cd9b3c68e243468d144a64e1b3488d1f3858b9f38a4c1a3c74f98387911c2e6cf9a32950193a98d1a3478ea73e8ce1d388cd1f3864d953864f983265199406cb9a346cd9a406511a2a7901b3a6cc9b3468d9a3871017 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 248552512 96 0x3494e193c70d9a2e6d0993494c193060d9a3e74e1f3e70d203068f1b36a0f263e84da23c6d29c4660d1f3c5cd183878e97366cf173264b993a68d9b386cb9c3a70f193c64d1b3a64c163879496466d09d4870e1c2e6cd213c70e974268aa13468d9e3e78ca02c78d9b346cea1306cd9d3870b983460ba04470d9a3470f1d326cc992e912993698d9c528cc9d386cd193268d1e3278c223468c1d3268f1d407901a3270c9c3458c9f (by decide) (by decide +kernel))
    (checkedLeaf 249338944 96 0x3880c1d3678e1c3660f17386cda32e98a973880c9a466d121348cf983260c9634b0c9d3ea4d9c4478d9b3868c163a60c1d4460ea13460e1b3064c1e3a58f183874d1d369cc1f3868d9a40790a03470ca23464d1c2e690192e8119c3478d214070ba432c0e1e3260d173074d18406cd183868b1b3c5cb193a6cc993e58d213080e982e6cd203068d1b3c6ce994068f1a3664e1b3274c98367d0194274f1c3888c983c60e1a36553a0 (by decide) (by decide +kernel)))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 250125376 96 0x2a68c1c3860e974470f9c2e70f1c2a68f1e4460f9f3c58da3386ce193464e19348511b3c98da14074c983ca14a82e7ce223474b1e3c7ce1d3c6cf983a80e1e3e64e9d4664c1f32650992c58c993680c1e3e70d9a3690d1d3c64b1b3e54d1e3878d183664d183a68b1b3678e9b3288e1a3464b994478e983c64d993268c25468cf1a4268f1a3270ca33c64f1d3464c993650e223e9501c4060e1b3e6ce9a3c8d01e386cc1d3e6ce9c (by decide) (by decide +kernel))
    (checkedLeaf 250911808 96 0x3a78b19348509b36595a64278c9d36b12a92a68c9e386cb983870c9a3284b213c6cd9b3c78d9a3e8901f4270d97486cb1d327929b2c60a9b3670c983678e22308cb243c78d243870d184058d9b348cd16308109b3e74d993474b983c791a04068c983a6cd9e3268fa3325501b5864e97326cc983a78b973280ca05464f9f3870f993e64c143668f1b3c6cd1a3474ea04870c97307cd283264c953e6ce29325cb1a4674e16366921c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 251698240 96 0x3270f9d3060da13668e1e3080f9d3070b1a3c6cf194468c163c60f973a60e9f4e5cd9c407911c368cd993254c973254c9a3e68ba13c6cea02e70c973864b173860d1c3478ca24c70e19347cc973870e9d2c84d194274c9b365941a3078d20326cc9c3670a9b3070b1d345cf213670c16366ce153068da14274d193e88f1e3068d972e6cf9c3264c183c81020427929a44710a3346119a3670c9c3464ca42e84b993864ca43e7521a (by decide) (by decide +kernel))
    (checkedLeaf 252484672 96 0x3a5ce9d3868c9b4470e993a6cf993c6cc1c3074e9e2e60d293a7d0192a7d09b3e88d993a60e233a70b163264f1b487521b2aa0d1a487cea03a78d9b3078b962c78fa532b4fa54c70f9b4284d9c4468da53074d9e3654d20366d0974068d1e3268d992c551993c7d0993474e99325cf1b3068da04864ea03070ca53a7501e3c68d1a408511e365ce1c387ce993668e9c4468d1d3c68c1a2e6509f3474c173c54c9d346cb193e78b98 (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 253271104 96 0x3680c9a3e80d1c3870eab3078f1e3e5cc20446cd964268f17385cc173468e9c4268c9a346cf1a2e58b223c64c1c3488e212c88d983e60b19426d01e3470e1b4688e99307d1243670e1d48910243a74f9a445921e366cb983460e1f4468da33a64f193c64c1c345d0202e68e9a408519b3674c1d4668c9b3a6181b3c58c1b368501b2e98a9c3470e2b3664e202e80c193a74c174058d983674d9c3280b263868c1e3264c203a7909b (by decide) (by decide +kernel))
    (checkedLeaf 254057536 96 0x3070e1a3268f1a2e68e173864dac30a8c993a68d9d3474fa44084d193480c172a70ea44084e193064d963288c98365901a4684f1f3868e184471024306cc9c3694f1a4e5cf1e386cd973870d1a326cf96386cd1b3668e1d306cd243464d154278e1b3289099405cb9c4490e955264ca43468f1b3e64e982c58c973278d992c74c1a3470c20485ce1d4078ca03678e9a466cc1b348101f4460da12e5cd184a68e974c8111a406d019 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 254843968 96 0x305cc993864b213664b992c68e212e74c1b2e64d243678b1a326cb9e4260e1d3a64e9b4670da23470e973278f1c346cc9c386d099367909c367cb1d3458d163264c983678b9d466d0173a70c184288d254480c224274e194460e9d3264d98366ce183684b99328cb1c3258d2136618192e68c9f366501a3064e9f3260c962c6cf1d3489220326d01a4668d1b346d11e3a60f1b3270d1a3aacfa24274f962e5cc9a3680c973270c9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 255630400 96 0x4068f1d2c64e173a8169d3684b96328cd223464b1736610993078e173a68b1f3c7119b4e74c1e307ce9b4278c1e3a6cc172a7529e4a74e21326cb9c4270fa13e70da0306cf1f3e7cc9d3288d213284d9d30653a04064e1b466cd17425cf9e2e70f9a3a64b9b3268d1c3468d192e68b1d3268e9e327cd1c3480d963a71015365cc963e78d1f2e64c1944b0e193470e1a3274e9d3864c203c5ce9b346d09d425ce1d2c64f153674ea0 (by decide) (by decide +kernel))
    (checkedLeaf 256416832 96 0x4270c9a327101c348cf1e3668b19348ca9d3a64d193a74e17447d0aa4a64c983864d9a3670f982e591193878c193078e9e4084d9d3284c9e3a5d02038791a63854da64c70c193a6cd1d406ce1a3a84d164a7d0982c68c9d32a4b983a7551a4080d9b3c60da3466cc193470d313a811985068f1a307cf1e3074b973e70c203a7cf1e487cd9a3a70d213651219385cc9c3a88d154a6cd1d3864d993670d1c306129c3670d9c3a94ca8 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 257203264 96 0x326cf9b3c64f1c3468f1a347ce153a6cf214860da03c70d9b3c60f1932651253264c964674e9d3468fa2388ce1a3254e963a74e1d386cf213e6109a3a60d174288e183c6cc194074c1f3a68e1834811983a68e203464d1d407501d327cb1c3878e1a3c70d204060c9d4e6d01a3690d9732650953c6cc983e80d223068da43a64c9c3878b1a3e98c9b3474d973c74f984468e264060d9a3c64c193c70e9b30810963e68ea03668d1e (by decide) (by decide +kernel))
    (checkedLeaf 257989696 96 0x2e68d193c6cd9f3674d9f3064d9e2e7cd1e4668c173284c994a78f994a6cc193a7111a3688d1d3a64d9c3c6cca93e68b9c4c70f2634a0e1830718962e68e1b327ce143c78da13c64d9f4470f1f3668c9f3268d1c486ce1c3a5911a3e6cd9a3268e17307501c3658d254e78da036acd993864d9d3474c213468e23367109b3e60e972e750253464e1d3468f23346529f42a0f982e68e193a78d1f32709a53668b9c3c68d1c3870ca3 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 258776128 96 0x367cd9c4464d9d3c70e1a3474c95348d01c447d0233c6ca9d4a7921c4480c1a3660e983464d9d3474d1a406cc1e3464d9c347501d3664e9a36a8c993470d163e78e1c3270ba53284c272e7929d386ce9d3a68a9b3c60e9d3078c983670e9b2e80f983070d9c3c6cf1a386cf154a68c993280c9f3c751993a58d193280f1e3064c98306cf98446cc9a3484ca042750993274c9c4690c175084d203274d9d326909b406cd1b3a7cf18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 259562560 96 0x368d59b3a74f9b3c593a44658e9c32651a03684f1c3060ca43a610203a70f984068ea134610193060e1a368cd9d2c7cd1d3064e9c3688c973264d19366cc1b326ce9b3498a9a3480e1a4464f9c3070da53a64d9e3c70c9b426cd9f36791233a98d1b3a64d183474e1a3268d183c74f9a365ce9a3880e1b306d09930795202c84d9a367539c3a74e98447cb9a3274e9c2c6cea2386cc9f3c6cd214684d973684c9a367109b3860e22 (by decide) (by decide +kernel))
    (checkedLeaf 260348992 96 0x345ce1c3c64c9b3658d98305ce993e58b9c2e6cd1b3664d21426cc994288c193a70f1b4268b193e6cc983aa8f9d2a68c1b3478f993280f9e3460da34078d993e68e183c6511a36811974c74e18406569c469cb9a366cba032711213660c1a3c6cb9f306cb9b346cd982e64f983498c9b3070f1c3488da0366ce1e3c6cd184068d173280d9b306cc19327ce99345cc1e367119c2e78c9b3c7cea0446909c2c64c9c2a6521c3660c1e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 261135424 96 0x3658f9f386cd1a3670c173260e1d4460c1f3474e963460b9c3a6cf183c6d0993668c1e506131c346d29d3a7121d385ce1938c901d2c6ce9b4064c9934750213264e9f4864d163468e19326d1163474d1a425cc1a327ce1f3a7cc9e386cc1c3888c1b3870b953270b183a6cd153a78f1f3674e974094c193688d1d4c60ba6366cc9b3460c162e90d9b325cd98329121e3680b984a74d1e3870da23858c9a4064c99406cd9b4a70ca9 (by decide) (by decide +kernel))
    (checkedLeaf 261921856 96 0x2e68d193e68d203270e9a326119e3458e983c60e9e3464d1f4064b9e3674b993e64d1d306ce173e60d183c68d173264d1a4060c9842c4e983871122387cda13a70f993670f1b367cea03c6cc223668e1d386cc1c3a70f1e327ce223e8ce1732a8d262c5cc9d3c853174074e1a2e8ce1b3070d973c6cca2306ce974a6d01b3268e9d306cd9b3c9cb243a7cd1a4670da7366d21a2a9509f2e651162c5cb9d3074b9c4065226346ce18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 262708288 96 0x34652284070b993268a9b3258d1b3068e993a64f1a3c7929e346919d3870c9c4058e9d40712a24860f1a3c84f1b32a0c183878d152e85097526ce993678d1e3464b9c3c60d1b3e6d11a4268d9b3068d9b3860e9a368cd1c2c60e1c3a74c173670c9a2c7109a3454d253498d1a347509d3874e98366cc9d3078b9b3464f994680c1c3a70e9a3860e9b4264e1734651193c78c9f2e74e9b4e78d9c365ce273c5cba13278c1c3880e18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 263494720 96 0x3088c20429501a42792a73464e1e3a68c192a78f182c710a0308cb1b3e6cf1e3670e185260c973e74c1f306cfa03e90c19587d219347cd173684d9a3e6cda0346109d466ce9d2c70e2836794174268d262e70c9a3068b183068f19367909c5c74e9a4670fa23670d9d3074d9f4468c163a68d1a3664d1b368cd1c30690223278ea33064e993280e9a3658da74060c9e306ce20406ce9f38790203488e99327cc9b4e692993474f23 (by decide) (by decide +kernel))
    (checkedLeaf 264281152 96 0x3074ba4346cda23c80b9e42650993c6cd29488cca23e70e9732713253a74c1a406ce1b3080d9c3c70f1b2e74c1b38710193878a9d365cd1d3868d19388cd193a70d20348ce18306cd163a64da04a70f173070e9b306cb9f2c70c1a3ea101a385cd1b2e8cc1f3c6cf9d3e58d1f3478c193e80e1d3c78e243068d243a6ce993a792223658f1c447cd9d3460c1a427501c3a74d1e4068aa24e68e153464f24367d21d3ca1099365db18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 265067584 96 0x3060c1c3a74e9f4268ba13a5cc9b3a913983270f1a528cd9b3264d1a3278c992c60c1b2c6cb9b4e68ea03878ea63264ea13278c9f5278e1c3074ca1325cb97346cb9c4258e9c3c7ce1c4674d1a4260ca13264f9a3674f1b3a70d1d3e68e183484d9a3a7cd163a88f1a386ce1d4c5cd1e3658d9a3c80f9a3e60e1d3c68b1f466cda83260f9d3860e9f326119d46790983a60da73878d9a508cd9e3c6ce1f366cd9f3a8101c3270b9d (by decide) (by decide +kernel))
    (checkedLeaf 265854016 96 0x3a6511b3a64e173078da23a60c9c346cc1b446cd1b405cd993c70e153c74c1e3668f96366929f326549a3c78f1c3880e99326109b3a6cd1d3a64e1e367d1a94c6cd1f4284c1f3c64f1e3678fa03064f9d3874d9d3668e213070f254260d9e366d19e347101c3458c223a88d192e94d9a2e70d9a4270e9b3474f9b2c8d0a42e68c172c60f1c3e7cd1c3468e192e64b1e2a88f193c6ce184280d9b3460d283a615973490e185e68f9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 266640448 96 0x3c68e173078c9b2e9119b307d1223e68f9d3e70e9c368cc1b4674b9c3c68b9d347d11e3470e1a3c8131c346c998327cc173a58d9e3264e9a3c68d1a3a6901c3658f993468b993670b9b3c84d983074d99346d4965080e1c2a650163c6511d3874ca53264c9a3080d183688da04068f243e74f1d3c90d9e4074da0326521a345d499328cc983478b9b386d098305ce193664e1d406cd173460e9a406d31b385cc28347cc1e3a68c94 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 267426880 96 0x3078ca0285cd983a7511d2e6519e2e6cf9a3278c183870c9d4260f18367cd9a3e8cc972e60b9f3e6cb20408911c3674c983294b174c6102038712183670c9a386d1193c80b993664d9e2e5cd163464e213a78e9c2c690223e54c1c345cd983274e9d3a70ea13870ea03060c983264c1c386d019447cf9d3058d994068c1e386cd9c4470e992c6cd1f307cf9a306901b3a78c983c7cd1b3c6511f2c6cf223a7111b406cc1c3c6ce98 (by decide) (by decide +kernel))
    (checkedLeaf 268213312 96 0x3c64ba5348cfa0409d29b3c64f1c325141b3070e183670f213e70e1b347ce1e3870f1f3068da23e74c233460c983870c9d427cf202c70b96389109d445cf1b387149d3668c993e68c993860e993c90d9f3c7d2293c70c1c3a64b9c3a6cd983e60b9c386cd99447501836711983670d1d3e68e9a366d19a2c84ea23c64e993464c203c68c99326cc9e367ce183e64d993664f193458d9a348cd964c70d993478ca04268d1b36ace98 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 268999744 96 0x3e68d9b30651993e78d1d3670c1c4668c993e7101f2e6d11e2e6d019386961e3480f17325cb963474c1b425cc97427cca5366d0183e70e9a3468c9b328931d3664f9a3c6511c5478d9d3a64d1a468921c3880d9b4a88d9b3260d1d3660c3330710134270c193864f173c9cd9e3064c1a3a60d9a3480d302e6cd193068e9a2e84c1a3070f22328131c306901b2eace1c4260b973a5d11b3c5cc9c4869217346ce1c42850993a60f17 (by decide) (by decide +kernel))
    (checkedLeaf 269786176 96 0x3674d983860d1c3e6cc9730655213274ca13868e9a3c6901d385ce1e3480e9f4480d993494f174a5ce1a3478e983e70d9e346cf1a3e6cd993874fa1389cf1e366cca12e60c1c2e6cd263668c193494ea234750993268d96386cf9a346ce193c58d9e3458ba02c68f9b4a7d2234250e1b306cc963c70e9f4484b183464e9d386d1973c64f9b3e70d99326cd1f346cf96346cc173474f203284c9f3c80b173654e1d3274c184a78d98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 270572608 96 0x3060f9d545ce1e2c68e1b3870ca934653a03274d97387cc96386cd993a74e974678e9e3464d98364cc9a4460d1c4c68e193a9509c4c7d01b3a88f1c3860d1938690223274d19305d0972e60d9a3058f9e5868e20346901a3a70d174c60ba23864c1a3688e243668b9a3e58e193058e9a4468f173288aa02e68c992e78c193474c9c326111f4070d1c3a68c1a446cc9a3c950a54c5cd99507109d368911f3678f183868f953259125 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 271359040 96 0x365cb1f387cf1a367cca7386cd99469cc1940654193660f1a3464e973664e9b348ce1b3c64d973280c994c68e193480d193268c1c3e6ce9b3a691192c68b1b446cd1b3868e9a3494b993884ca43460c1e4264f9f4c50e9f36c0baa34791a03a7cf16447ce9b2e70d1e3e74b973660b973c6101b326d09a388cf1f447cf1b3468ba03c74f973e7ce183494c243a78f9f3668e1d5c70ea33868b9a3e70e9f3870c1c505d49c3478f1a (by decide) (by decide +kernel))
    (checkedLeaf 272145472 96 0x3880c99346cc9b3058f953a6ce1d38792183a78e9f346511e3a6521e4064c233e65120346ceab4064c1a3e80c232c68e9e326511b40810172e70ca03a6cc1d345cd1c3060e1e4858d1d326ce153678d213254d9e327cf1b4a7911a3474c9a3878e204460d1d3884d193c7519a3a74f9d327501a3a68c173668e213e6cc9b4868dad3e70ca64074e1a4274e99427cf9d3878d9b3a58c163070e1c3e6ce97347919f3898d19365cf9c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 272931904 96 0x365ce1a2e7d0184488b9a347911e3e70e9c3894b9c3884a983874e1c3870b9f2c60c9e3c6d11a4668e9b329cd1b4264ca1346ce1e3c88d1b428d09c3260d1f3a651993680c2330690173664e1a2e8cb9936791204458c1a3478d183880e193460f9d3674c1a3474d99426cd1e386cd9d3e64d9c3684e1f445cf9b3678c9c4060c1e3a7ce1b386901c2e60e9b3a6cc1a3064d193294e9c3074e173eb4c9b4864d9a366cc21387cd99 (by decide) (by decide +kernel))
    (checkedLeaf 273718336 96 0x3294f9f3678ba22ca0f1d2c9d0a93c61297387151b3260f9c3064b99326cf193664f193068c1f3464e243464e9f326cc9b3e7109d3484e1d3c7119c346cc1a386cd9d3c6ce224260c1b326cf973a74d9a345d21f446ce99386d09f3c74b193864c194c60d9d405cf1c3468c993870c1b3278e1a3864d9a3a64f1d467ce9e388129b3494e9a4080f1a3860e1d3464e20346521d2e88c983a80ca13a7101832652172e64d194880f9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 274504768 96 0x347d89a427511f3670f9d3878b9b3864e9e3468e1b4860b19306901f3e60d9c3470f9e345909c3858d15387d01a3e64f1c3278c1b30650973e60f1c3670f273674c1e3670da04274e973654d173c68d9d4c6cd9e345cc1b3e6129b3460d223e68d9b2c60e15346d11c3688e9f366cd9938a0f243278da13868e173478c983064c9c2e70d96366cc9a407119c3864ea23050e203870ca25660e9f306101d305d0a14064e9e3e78f21 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 275291200 96 0x36710183884f174264d1e3078e174268c9c3874f99326d39a3478c1c3c58c9a3274d1c406cda14464b9b2e78d193c750243270da23080f163468e963270c9d4064b9b327cb1e4480f9b386cc173868c1e3ca0d9d4678e1e3c7cc9b466cc1c3c60aa43c78d233c70d973678fa33c85018386cc9a2c7cc9d3a7d2192e691223070f1c3268da2387941e3670c1c3068f9d3264d19366129e3a80e9d3278d9c3468e1d3278e983074c9c (by decide) (by decide +kernel))
    (checkedLeaf 276077632 96 0x36590194074da44c64d194c80f213e68d9a3874f1b4a853214478d183868c993e70c983470d1b3070c1a3065219366509b4270f1a3e5ce1936b911c3680eaa60790243c6cc1e2e60d983e6ce1b30850203a68d1c4c7ce9b3864ca23a74e1c32a0e9a3c6ce1b3865321406931d2e60e16328909b3084eaa2e6cd1d3c80c983864d203878d9c3850e1b34710233098e193a78b203e68e214a64ba43870c993684e1d3674d9a5268e9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 276864064 96 0x3a6cf173088d9e2a8cd9a3864d1c3064da03264e203c6cd9e3c68c193264e1b3474f9d4c58e183c60baa3e94fa138a8e1f387529c3c78b172e68d1c3484c1b3274c203865499325949d326501c40a4e1e3c61a1d3268e9a3e7141e3a6901d2c78d1a4888f1b345d0182e6941b3874f9e306929e3870d203864fa84a6ce973c94e983c7d1983458c1d4464d1b4070e993e74d984478b9f3e7cd994878d9d3670c1c3874e193264d1e (by decide) (by decide +kernel))
    (checkedLeaf 277650496 96 0x3678f1b3694a1b368cd184088d9a3468e973a7d11c3a5cc964c6cd9c3280c9c36794983698d97349cc9d3664f15426931f3874c193e810a22e70d1b3268d17386cb97388cd183460e1e3c80d1a427cb9a3278d1a347ce964088d9f3488d1a446cf1b3070e9f2e8101c387ce1c507cc1f2e70c964060d1d4c94d983c81018426d1283878f1a3c68c9c4878c983e60c973268e1b3260d9d3660ba04878d1d3884e1a4284d9d3a84c9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 278436928 96 0x3664d993a6ce9d3e80d9e385cd963c64f9b3a68e273478e9d2880e9a345cf1f3a68ca03a64e9c3868b993064c973a64e183864c9c3460c9a306cd2030a0ba03c78d1b3258f97487111b4870d9d3090c992e8929a3c8cc982e6cc193078b1b347cf1d2a64c983668f1d3a6ce1c3270c1f3c6cc962c74c183c6909938b0e1c3c64e1f2e78c193c68c9a3674c9b4068fa22c60d983278e26365cd183c6d0183078d16345d09c3870d9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 279223360 96 0x4c70d183a70d9c3e5ce9f388d21e345cd143a74c182e70c9a3c70d1d2e6cb1d3a68c9e3a84d953264e9a3274f9f345cf243494fa73a7509d3c5cb1c3e70c1c3a64b9c3270b182e5cb993c6911f3068d24306cb34307109f3a64e9e385ce9f2c80c1f3468e9d3a70e1e467109a386cd193468ba83054f1a36a4d1f3270d993284f1e327cd9d3074ba23a6cd1b3c7cd9c3868f1b3688e9c3684ea02c60e9a346cf9b3060b9c3e68ba0 (by decide) (by decide +kernel))
    (checkedLeaf 280009792 96 0x2e70c1a3270d243254da03a6d19938a0ca33e7ce973868f9938591233e8ce1b2c5cc9b446931b3c58f203888f183c69199366cd9c566cd9a3470d1e3664c1d365ce17346d1273a84d9c347cb1a3c60e1e4064f1b3868d9a3e80da03874e1a4274e29368cd9e3470e9b3a78da03c5cd9c305cf163084f9d3c64f2040790193278f1f2e74f223660c1a3480c1e3868c9c3870f172e64f963680ea33270d9f5060e19389cd254098daf (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 280796224 96 0x30690a53864d963e80d18385cf1d4270f9d3474e164a60ea73468e9f3474ea03474f9f3a68f213280d9b5a80e19306911c3064d9e3874e9d3260e193c74e1a306939b3c6ce9e3a7cb9a3e8cf9f3264f1e2e64e993484e1a3664d9f3a74d9b3660e193c64ca13474d1d3880d973670ea13c7cd182c70d99325d09e3868c9c3670d9a3260f18366d02a346cc992e60d1d3264f183678e184260e9a4a60c99386109b3468f192e84e9c (by decide) (by decide +kernel))
    (checkedLeaf 281582656 96 0x3a7911c3aa109f3288d1d2e88c9d3868d1a2e88e9a3a7101a4468d153278fa1327cd183e58c9b3c6cc9b345d12030710983090c9d3a7111d3068c9a2e60d97366cea23060e174070ca5327cd17346d19b3680c9938710194a74e9b3c70e1b3458e1e446cc9d3078d1f3e7cd9c3288c9f2a6cd994074b982c64faf3460d1a3a990993498b973c5cd98365ce9e3264f1a2e7ce1d5260d1d386ce1e3274e1d3294f9f3e6cfa23678b25 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 282369088 96 0x2e80d184070c9b366cb974460f203274e9f3a7911e3474e1a4080ca82e8d19e3c54d953278d963674f203260c1f4670f174464e1e3a793183460d1c347cc1d48a4c19366cea63c713993a5cf1c4668c224c58e184c78c1c3274ea14875099366521c348521c406cc1b2c64da13858d993c6cc1b3660d183868f1b346911e3460d1c2e68b9f3c60c9d30751992874d153264d1c3e70c9e3280e9d406ce9b3478f9f4070c193068e9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 283155520 96 0x3264e2032711175474d193a711194478c193678c9b327501c3270da93068c97346ce1d3874e9a3270e1c2e78f1a3070e992e80da23480d1e3864e96366d1214a64c9f3880d1b3a70d993860b993878b183858d97327cc9e2e94b9c2c80d1a3a68e1c3e64e1f367cea13874b1f3674d1a3e60f9b3060f9c3894d9a3074c9d3e70b9a366139c3c68e193864d9e3064c9f3cad1184468f1a3694d993468c9d3070c9e485cd9c406cf97 (by decide) (by decide +kernel))
    (checkedLeaf 283941952 96 0x3c84f223c58d993a88d183870d963c68d193a80c983868e993a74c9f326d2993e90d233c6cd994e6cf19346ce283878c9b407d01c4260d9c56850233a78d9a3a5cea43884f1c4664d98387109b2e60d9e4068e1e4a9cf983c64e202e7101c426901c2c60c9838910a33070c983070ea13260f193674c9e3468d9b3664d9d329cd983c70f963688e253294b9a3874d1a348cd9b3c7cf9a366d0984480e1b3c68ba03e7ce9b306ce95 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 284728384 96 0x2c74c1c32655993e6cd9b3e6901c4674b9a326d01b368cd1b3c78da0367ce223078c9a3060c183274c9d3c64f9e3668e173a9929c3c5cd1a327ce9b40a4b1c3a78c1c3680d99366d11d307cc9c306ce9e3464e962e6911d3868e9e3680d9f3c60c17446cc1e3a5cc1b366d31c3470f9e3e6caab3e70b9e3278ba05070c1c3674e9c305ce9c3e98e1a527139f3068c9a3874f1c366ce193874c9a365d0164c5ce9a3688f173c65316 (by decide) (by decide +kernel))
    (checkedLeaf 285514816 96 0x3868c9d3484c183470e9d4254b983e60d19366cf974468c192c78e193668d1c3e6d01b36711293c74c993460c98346dd1e3854d1d3664da03250c194a74f223a80c1c2a78c1c3468f182c88f9b407d01c3460f9c367509d3494d1e3a74f9b3460ba3407cd214a6ce9f5274f982e60e193080ca53a68c9a427cb983e88f193670d283470f1d3868c183a68d16446d0203c68d9a305901a4294d1d3080c983068c162e60d1a3a6cf98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 286301248 96 0x2e7ce1e3a80c163864e244064d9b3a611983684f2b3070e9c4878f183470d1a386cda1366cd1b366901a306cc9a3a68d963084e9c546cd1c3a70c993668d9b4a80c1a4268ba2386cc1e3c68f19385cc20346cf9a3470c243c7cd982c64ea03e90da24054c993a5cf213c64e193264f173a6cc963a7d11f3460d1e469ce983664e97447cf203270d212e68c153468e9d3e7cc992664c972c78e203464e983468e1b3488d1e2e78c9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 287087680 96 0x2a5cf25507cd9a3874e1b3878e19366cd1a2e6119a307cd1c4874c94347ce9f3264b9a4260f9a3e6cc183664fa23864c203494d9e366ce1e3464fa22e74c163064f1f3468c97408cca33068c9b3a6cb16307cc1e347521f4268e19485cc203e74ca63880ea2366d09a3054e243c5521e3e7d19b3e5ce9c407cd1a3a8101b3070a9c386d2a33c68d1e3864e9b30691983468da23a78d1c326cc9d366d21b3a64d183260c993260f9e (by decide) (by decide +kernel))
    (checkedLeaf 287874112 96 0x48a8e17346ce1d3e7509a326cc9c2e74f1b3668d993060da13a6509b3a7ce9a3690c983868d9d366d29c3c80d213458e9e3868ba5445cf9a4c64c9d3ca8fa6406cf1c3264e1b2e74f18367ce19306901c34651194264e163e6ca9a3e9111a3e78e1b3e6ce233678d1d3878da0307ce973ca0e1b2c64e9a34b0e98406cc974471119325ce9f2e78f9b3070b9a3264b983264d1b327ce9a345cd1d3878c9a3458ea03858d973274d19 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 288660544 96 0x2e74b993e78c1a3c5cca834ad01c346cc20405d11a306cf1a345ce984060e98386149a3a74e994078d1e306519b3664a9c486cb1b3454c9d3668f1e3860e17427d1233888aa1327cd9f3668ca038850192a955182c68f1a4058e1a365cf9c3674c1d4464b193e78da03484d2132611164270d214278d20386d31c3061019387cf1b2e84c9f346cb983498dab566901e3668ea13c74ea33a68c183470e1a3a70b1a486ce1e3680fa1 (by decide) (by decide +kernel))
    (checkedLeaf 289446976 96 0x2a60f213264e1b3054c98365ce174688f993c88da43060f9e3468ea03478c9d346501c3678f9b3a74ea4346ce203260b9a4658ca0326cf1b3a7cf9c3874e1636692ab2874c982e74ca13278d274064e203e7cca12e84ea3325ce9a3e68c1b3868c9d3c5cf1f3078e993a94ca12e68c213874e1e326cd9e4680c9b385cd1a345cc9b3484a9d3060e1b3a68e173464f1f3670c9b3a64c9a4268c1f365ce1c3670c9c3864e1d3481117 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 290233408 96 0x3e70f1f4074d1b3880f1e2e692173c60e9b3874b9c3c60c173874e1b3a64f2140650963494c973a6cc1a3c68da32e8cd9e36651973c60f983468ba12e80d1f3464c9a2e58ca83664c1c4274d183470e163468d1a3264e2334691183678c183468c994468b194274d19346921a2c6cd9b3680ca13470da33c74c1e3464ea13e64d213664e1e4870e9b3a64e1b3a7cf9d405909c38711983284f9d4880f203474b9c3874e173260e1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 291019840 96 0x3064e1e4665129407cfa24c58b973c58c9e3080d223468c9a346cf204268ba32c78d973454d985454e19349119a3a60d9d4490e2f4664fa03680e1a326ce963460f19307cd2142710173864baf38711a73858b9b3480c172e78d96367119f3870f263460f9a2864da2387d09b4694c232e650993c88d9d3e70d9e3a64b9e3a6921c367129a3888e1e3650d1c328cba23278d9d3e84ca03a7cd184078f1a4274d233a7ce183a78c9a (by decide) (by decide +kernel))
    (checkedLeaf 291806272 96 0x3e68c163a74d242e6d19a3e68c984668c1d3c6ce1e3068c9e3288f1f3470c99406cc9f4065196386d0a03260e1b3058d1b4c6509e3e68c9c387cc1b2c74c1c3c70c1a3078f9a2e5d0953278d963488e1a3a6cd1b346cb214e88ba02e74d20386d21c4468c1c3664e9b3668d984c74d1b3a650212e6ce99306899d3468c9a467cd1f2c74c9a3a6cb1a3674e1f406cd233684e183680b17346cb963864d9b3874f163288c1f3260e9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 292592704 96 0x4274d9c3458f163e5ce1a4a68e22448cca03a80f9b3468d1e3688f982c6ce1b3074f9c4474f1c40712a23864f993c60b9f3268c1c34651a03460b17365ce9c2e78d1d2c6cc1d3e7ce1a2c5cc1d386ce1c386ce983264b9a347131c366d0993a5941b2e68c182a68d98368ca973468c19367901e3c5cf183c5ce9a3c58f973270f9c3a7cd9d4684c243a90c9c2c68e9c328909c3e68e1d3270e1c3c6131f406d0183658e202e78d99 (by decide) (by decide +kernel))
    (checkedLeaf 293379136 96 0x366cd9a3264f18367cb9a3a64d9c3264b994270f9a3084d9e3464e1a4074e1b3a70d9a2e8d39f4474e9d3c6ce1f5064f1e3070e1c3c68d972e78f1f388101c3a6ca9d3864c974064d24368919f3478d253278e96328ce9e346cea9367cc97367ce1a4270d213884f1b3e68c1b3474d183664e173a613203c6cb98346cea338850a234750193a58d1c34a4e1c2e6119f3864c193064d953884ea4345ce94366d11b3268c983668e9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 294165568 96 0x305ce224268e243c58c1c3874c1c3888f233064d19406111c326d19b3c74c1c3254da02e74ca13668d97326cf97425ce9d3260e9d3074d9a3660d1d3a60d9d346ce983898da22c7119f3070e9d2c70e1e3474c20326cd9e425d01c3268c9c3688e9f328cc9b3670d9c385cd9a3674f1d3070ea22e6d1163464d1a4068b9f36a4c193284d1d3c74c992c6119f366cc1a467cd9c347ce1a3488c98425cd9b3680e9f2a78ca6385cd9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 294952000 96 0x34693213268f9a3874c9a4a90c9b2e750a2408cb9f3264c9e387d099306cc9c3670c9c3e84d9e3664d9f3e68d1c2e610173c94ba03270d232c68e1c4058d9d3480e214274e1c325cf194080f983268e9e4684ca63884fa33670f1f3a6cc1b3c6cf1d3868d964264d973268c9a3468b9c4a64e9d3e70e9d367cbab3660f9c306cf98307cfaa3674e1830693192c60da74480d1d4280d1e3878c9d3e74d19367cd953660c9e3868d9a (by decide) (by decide +kernel))
    (checkedLeaf 295738432 96 0x307d0993a652213c5ce9c2e60f173e70c9c3668b9f5880d9c3a68d19387cf9832690192e74e1c3a84b19346cb983068b983278e993468d983a68b203464d1a3464e1f3678c283480e1e3258d98366cb9a3e88e192e80c18305ce9d2e84e9f3088da23e70c9d3a6ce9a4270d973a88c993e70e992a7919c326d0204868e9d3480d9e408d09c3860f163470c9d386cb9b3c750193a6cd223a751233a70f9d4c74c1a466d39c3280f20 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 296524864 96 0x3a70f9e346cb184080d983a74f1b3670f99306d31d4060f203c70c27328cc9c3268e9d3270c182a6ce1a3474e9f3a74d1e3c70f1c3a64e32406ce223464d98306cd1a3670f1b3474d973e60b9c366cf1d3c7109b38751993a70f1e3a7511b3084c9a3268f193058c1c3e68e254680f254680f993674c1b4060b983880e9b4e70d1b3870f1e366cd23326d099306ce1b3e6cca33464d1c325d01a3088e9d347cb22425ce1f3278b9d (by decide) (by decide +kernel))
    (checkedLeaf 297311296 96 0x4064d1d406911e3e64ba1307cd964468da0366cd9630913983e64ca43c78e173c60b1a4c610163a78e172e70caa4264e163a64d1a387ce9d32a0e9d3868f9a3a70d9b326cd9c3a9531830751182e64e9b366d1a13860c9b426cd994069097367d11e3454f983864c1c2c6921c2e70f1b4268e19365cb9f3c6561c3470d1b2e7101a4c70da0425cd183c7d29e4080e20386d39d467d01f3458d9c2e7901d4064d1c3279698388cc9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 298097728 96 0x3c60d9e4664d213478ca13460e9d425cd173274d9d3a64ca1345d11b507901d366d11a4478f173474f963c74c9a3664a99405d1182e7cd9b4e6cd1d3258c992c78c9b3868f9e3268e9c44711172a70c1d3268c263c693973288c9a4c6d19e347909a3c70e993c84e9a3664e9934753983264e9c3a68d173684f97365cf9b3a58f1f3870c9f3a80fa23e78e1e2e60d2e326cd9c30650963474f1e3478e9e306cf973e80e9a3c6cc17 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 298884160 96 0x3860d1f466cc973878da63a8cc242c58f223a5ce1a4664ca03270c9d307d1203678f1a3478e183878d9a3a78b9c3c70ea23e68f1850a0c1d2c6141b486d09b326d01b3e68c183e68c973470d202e8cd9c4684f1b3c6d01d3c98e9a3080d1b326951b3c6cc213478c174070c973270f9a388cea130552963c64d1e4670c1c3870d993680e1b4260ba53c70e1a3a7cb1e2c8101e2c6ce9b3664d9e3a68e97346cd9a3c6d11e3a6cc99 (by decide) (by decide +kernel))
    (checkedLeaf 299670592 96 0x3290b9d38810a03458d193264d1b3270d1b3c6cb9d3680e9a2ca8b203270c1b3a78b9f3874f9d3664e9a3a68c973074f1d2a78d1c3880c2b326cc1b2c74e1b3a651a03280e182e8909c387cf1c3670e9a3270b9e3654e193c6119d3a90e244a80e244068c1d3c7cc9b3260c182c54c1b4854f1d3a64d9b4689018346101c386cf1d3278c1f2e5cc18405ce9a3a74d1d2e6cd1d3a791993080b9a3280e993678e9c425ce1c3678ca3 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 300457024 96 0x3074fa43c68d97287cd183670b9d345cc9b2e7901b3c7919e3064c19507cd193c690173e9521f346ce193854e1f385ce1a306121e2e5d324327cd9a2e6919d3664c193670c9b3c74e97306901c2c60d1540850173a78f213c74d982e68e9b3661018326d01a3668e183870d1a3680b9f4460fa32e58b9f3878d9738a4e1a3088e1c36811993274e9d327d09a367cc183c64e9f306511e3864e163e70c28327109d3470b973858ca2 (by decide) (by decide +kernel))
    (checkedLeaf 301243456 96 0x4058e1c2c64d20308501d3868e9a3468f1c4868b993a6cd9f346cca43864f17348cf1b3484e9b4e84da030610993874c173460d1c3870e9b3a70d24388cd193a74d993a68d193a6919a3668e9d3064b9b2e60b164070d1a3e94c9d386cd19346cf1e2e68b193a711993668e9f447519c3a80e193668f174e6cf983e64ea43a60e1a4c84d9d3270f1a306d11f3478d26409cc9e3074c224c78d9b3464e1f3a68d1d4c5cd223a64e98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 302029888 96 0x4694b9b3878f1b325cca1369d1183e80d1f2c7ce183678f9b3068d1a3e64b9d36a159c3660e1a3e60e9c385cd232a7901c4064b9b3a64c9a346cf973464ea83a5ce9c40655ab386511b3280d1c386d09b386cd9c3660e1a2e70d1d3a88d1d3e78c9f2e70e173e6cf1f2e80f9842acd9b3c78ea53e68d1b3470c1b406109f3870e972e68e9c3860e9d3a64b1b4070e193c6cc233e60d18327cca04a75322366cd963c84d97447cc99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 302816320 96 0x3460e9d3a64d192e68b174070d24387931c365cd9a429cd273068d9c3278e243680b9b3280d1a328cc9f3654e9b3488b9c3a80e9a345cba73070da14670e1d346cf1a3464e9e3464c1f2e74b944268d994280d193a74f9f3668c9a4274f193468d1a3a8101a3cb0d9f34711183a64e9d3870ba13064d1b366ce993c78d1e3668f233a88b9d4278c1a3868e1b3e6d3203e74e1b3474d973c60e1c3264d193c5cc213880c194278e96 (by decide) (by decide +kernel))
    (checkedLeaf 303602752 96 0x4080c9f525cd1e3488f1e327101f366ce9d3a84b1f3a5ce193664d1d3464d98367111d3474d193a6d01c4660f1b3478f233868f9d3a7cf1c326ce1a3a5ce9b446cd273e64f96305cb1d3064c983c5cc1b3c6cc1e347ce97326cda63074e213668f1d3860b1d527cf9a3c78d1e389cd173c68d1a3074e183664f1a446ce9d4074c1b3e64e992e74f1d306cd232c58d19367ce1d366cf983478e1c40a4f1e367cc193a691193474c1c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 304389184 96 0x448cea3326509c3268c163680d9e3c64ea9346d21d367cc9f326521a3c7109d445cc9b4e60d1a3660d1c3a790973278b98305cd983a74d9c3268c9d4a6ce9c3a8d0193074e973a68e193a88b9a3c8cf193e8cc9e3068c1a3a70f1b3c5cc1b3a691192e78d1d3270e1a327cf9e2c64e9d4460b9b3868e1e426d19c4678c9b367111c3268d973a5cc9c346d29b3e60c1b5064f9830654983a78c9b3270e19506cc9c3e8ce97385cd1b (by decide) (by decide +kernel))
    (checkedLeaf 305175616 96 0x2e68e1e3e7101a305cc9a2e6d3173458c1c326cd98387cc233c74b193464c9e3284ea3427511c3e60fa3386cf1b3664b9a32653293870c183868e9e4288d97368101f3e84b1e328cc9d305ce1e346cc1d3e80e9a3860b184274d9e2e7511a327cc973468f1a3458d1a3264ca04470c9b3264c9a3458e9f3658d192e650193694d983e610a02c74e22386cd1c4a64b20485cba14454f19326d21a3064e9b40912214274d1e3470c9f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 305962048 96 0x4268d173064d1a4460c1c326cd193a6cd1c4068f183874e1d58793223474d1a326cf183c6cf19327121c3474f193274fa03460f9b3e78c962e70d1a3668e145258c9c3269498406cf1b3068d223860e16386ce1b326111e4661198446cd193468e1b3874c1b485cb183270c98369909a3674d243a70e9c3c84b983668c9c305cda3346cc993e68f183c74b9932710a73a70d9d3a58d9c3460ba03464c9f3284f1d4a9511d3c9951e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 306748480 96 0x3064d233a64f1e32651973e64d1e4c54fa04264fa0367d01d345cb9a3c6cf993e68f194a60a9a366ce183264d1e2e74d172e6911f3888e993a64e983c80e1a3074b9a3a88f1a3078da02c70f9a3c5ce19387ce962e74d963e90ba42c74d9e3a750993868e9d2c64d973470c99346cb9c3860c1f3060e223c6cb1a2a6cc182878e953c68e1b5a6cf1d3658f1d4078e213688e9f3678e234284c97388cd9f4a7cc1c3068d183c84e17 (by decide) (by decide +kernel))
    (checkedLeaf 307534912 96 0x407cc9a3c6cc1a4270f983c5ce99307ce9b426d19a4060c1c3458f973888c993070da13680ea04688d184260b1b325ce9e3c5cd993c6ce97366cd9b326cf162e64d203668f183674e1e3068e193a78d9a3e6929b2e60dad3084d983460f9f306d09d3c6cea03c64f993e70d183060dab3078e9a406ce24425cea04670e2b326d09f3068e9f4268e163658c9a347cc24505cc193488f9b345d01c3864e1d309909e4670f1c407cb9c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 308321344 96 0x366cc9930851a33660d9c3c68ca03654c1b466cd9b4468e1d3a60d1a2e64d17305d1a53064d212c70c9e3e68c1e3e5ce1c3070c9e3668c9b327ca9d4c9119e3860c983474e1b4484f1d46592973464f9a345cf1d3278ba4326511d3c652a63464f9e367511c3471099347cb993078d98386cd1a3c6cf9a3070f9b2e6cd19386cb993670f17325cd9a427911c446cc1d489ce1f3084b1e367501c2e6502a407cb973a7cc99466501d (by decide) (by decide +kernel))
    (checkedLeaf 309107776 96 0x4064d973274d9b405cd963c70f1c3e78e9c3068ca13260d1a3ea521a4460d1a387d01a2e6cf9c3080c9d3c5ce1f365cf28365cca13460d19349531e3078d9b387cf1e2e6cc153668f9f3084e9c366cf1c3c90b9b3878e9a3e74f1d4860d9c3084d19346ce213654d194264e1a2e78f973e613163688da23a74c20386111b3664e99308901e3458e1e38752993e6cf21366919f4260e9b4869018306cd9a3285097346cf9b3864e1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 309894208 96 0x3084b97326cf9a3874c983a78c9b308d0193c64f9b4284f9a387cd183c6509a3870e1a3c6511b2e54f1a3060c27305cf9b307d099406cd18386cd18328ce9e2c69015306ce254488d98327ce1f2e950984074c983864b183e70c9d2e7cc203668c1e385ce1e3ea521c3278c983480e9a3a80b994668b9f2c7cea44078d1b2e70d99447131f2e64fa1426d09c486cb203e60e984674e2c3664f193668c1e3064e193854c9e3880c9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 310680640 96 0x367541b4874f9e4070c983a5cf1d386509a347cd173a7cc9e3a7cd21367cb1d386d09c406919930750983468c1c3888e9d3464c9f307d0a32e60d263674e183e64b9b4478ba1366cea84a60e18448cd183e74e9a3a68c9c447cd193868c9b3a64d9a3690e21368cf1b3060c212c6d0993878f263a9109d346cd193c6ce1d38850173274c9b3870f1d366cd1c366cc9b3870c233c64d983a74c9d3670e193480d1c305cd973a6cd1e (by decide) (by decide +kernel))
    (checkedLeaf 311467072 96 0x3c68c984474fa33c60c98365cb992c7ce1a3870c983a6cd1d3a7cd19387519d307941c386ce9e3c64b1b3670c9a3c7901d2e8509b38651193e6901a34651973268c9c406cd1a4264ba1388519b34714193c68d1b3270ca3346cd9e2a68d1e4078f1d34710993268f9b3870c99307cda3326cf263a68e97346539b3a6501b3864d1e4060f9b3464c1e3e74d1736713183494d215064c9c385cb993280e9a3c60c9b346cb9b3a6cd18 (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 312253504 96 0x3084c963c78c9a3470d1a3270da83081419367d19f3a70d1f3a8cc1a487cd9b3860da42c68e9b3a8ca963868f994084c1a3260da13874d1f386509c426cd9c3670d1d3870c9f3868d9a3458c9d3c6d3953c74e1a3478d96325cc163e58e20326ce9d386cc9d365cc1b325519c3e60f1c406cc1c3070c1e3458e224e60c993664e19367911c388cf9e3050b992e6cd1d3c5ce9e4658f1b3c6cf193480d1b3a68d9f3658d9c2c70e9d (by decide) (by decide +kernel))
    (checkedLeaf 313039936 96 0x467cf9d406cd992e64c9a305cf9b3470d9b3c60ba23068e993468d1e3e88b9b4274ba23a70c1e3480e1f3e88e182e6d09c326cc1e389909b3478e9a3e60c993078f99387532b3674d1e388cd1c3a84e9b3660f973064d983c554214078c9d3e6cd1d3668d973290d194468d16366ce173c6ce184074d99306cd1b3e5d29e407ce97426cf9e3074d183278f193a58f99409531b3e6ce173688e173a753163c68d163e6cc9c3c70c9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 313826368 96 0x2c78e18346d01840810994270c993264c9f4074f9e2ca8ea4425ce97387cd154a74b1c406cf1e3698d9c3278e1f2e78ba03070f9e32691194078c983658fa13a70e193aacc9a3474d9f326d1a430990973284f184458d973a58d1e3084e173674f1e3670c984a70d9c3664a9f2c6cb9b3468d193464c9f3e78c223a78f1e347cf9c425d09834a97183658b9b3274f1c3a5ce973c7101b3474d1b3264f2b387101e3868da13a90c99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 314612800 96 0x4468c994878c9e3088d9b3470ea64068e193884d9d4a78e9c387119c3874da53a7529c3864d184668e1c3864c223860aa7306109b3264f175e64c193c70c9b3a68c193c64d9c346cda03470ca13a74e183270e9e3468ca63068f9f3674f193a70f9c3e5d0a2366d0a932591183280c9a429cf962e78b9f3674d1c2e64c1b485ce97366121c3074e1b3a60e1a3660d9c326cea0406cf272c70f9b3264d963a84d983064c193464e99 (by decide) (by decide +kernel))
    (checkedLeaf 315399232 96 0x4a6cb9c4468f18328ce25307519b2c74f9b3660d1732792a53858f1e4478c9b2c8139a3478f193a90e964884b9f4080d97307109e486901e306d01e3460d9a3e8111b4254d9e3264fa9346cd9d3068e9b30711993460d9e346cd1b3a98d1d3684e9e3260e1e3264e9a3a5cc992c71019367d29c3c70d1b2a74e213a60b2b3680f163868e1c4278e173074e983064f1a3c70fa14a70e17366d0a23e70c233458d223468c9c4274d1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 316185664 96 0x4860d1e3a5cc1a2c68ea43a60f1a3080d1c3280c9d3a80f983480f9b3490c9e4058f9c3068b1b3c78c9e4468ca03a7cd184478d9a3470e193884b1b4468c973074eaf366cda1346951f3470e203a70e9e3270e1c3e68c163674d983664b1a3478c9a3278d1b389cd9b326cea13e60d9e3078e1b3658c1c3a6cb9f3c7d29a4068d9d386d0263c74f203474d9b307911b366909f4068d1d3488f203670c212c74d992e6501f367cc99 (by decide) (by decide +kernel))
    (checkedLeaf 316972096 96 0x3a78d9d3a7cb194884c9e3264d9c3264e9a3e74e964260d1c2c7131d3870d1b3a90e1a2e80e1f3e6ce994064b9d38a0ca03e74c183464d1f467cd9d346cba33874f1a3e8929a3a71096326ce9d3c7cf9f30692a04668c9a388cea62c5931c3a7cf993c5cd193a70c9d3270d9b427519a3e78f1c4464d993a68aa04654e1d3a7cb9d4064d9a2e60c9a426cd9a2c60e193864c99346ce1d3a60da0407cb9a3a6ca992c5cc1d2e68a17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 317758528 96 0x3268b9a3e70e183c64f1d347cd9c3670d18325cc1d4284e21387cc1a3c74b2434a8e1b3c68e9a386cf223468e1a4060d1a3468ca63280c173678e1a385cb184264ca04098d1c3068f9b3484f9938711992c7509b3a64e19366119d4a84d1a486cf1d3a791233468ca42e80e1a3c68d244e94ca23c70c9c3260d1b3264ca4447d09f2e60f973c750193274e9d3870e1d325d01b306509c3454d973664c9a3c70d9d3858ca03278c99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 318544960 96 0x3058c1b3278e1a3670f9d385cf9b3278f173261018326cca13a80e1c3cb8e1a3e6cc224270c973a70f173464d9b2e68d9f4064d9c3a5cc96426cca43290ea53480b993865619585cb98346cc1936a0e15348ce183c7909e307509a387cc9a3e7cd183470c993278d18466ce974258b204070b9a40b10993858b183e652283254d244080e9d3470f9c3e74d982e60f194878c1a3068d1d3e60c1a3458c1b2e8901d4078d9c2c78d20 (by decide) (by decide +kernel))
    (checkedLeaf 319331392 96 0x4074e154260d994060b203468e1a326cc16327cba33070ea44a7cf9c3c65319466d11d386cca03060c973a74c243465017326cc1a4080f22307141c3a74d17306cd9e3070e9d3868c9a3280e193060e1a3e6531e4470e1e307901a406d21a3a64e194a70c183654b9a346909b365d19c3e84d9d3264e183a70e20345d09a30650992e810a73468e1b2e78e9c387909c3c68d9e4878da4326cd1a3a6cd1f4268f9c3268e9d346cc19 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 320117824 96 0x3e8cd99427ce9c327ce9b3880e1c3284e1e3868f19307ca9b3c7cb98367531d3674ba03c80d933454f9d3a892994270f1a3a78d192e7ccab3260ca03a6cba3367cd173694d963eb0c9a3a710a3447901d3870f1b3c64ca62e78da14260ea3327cc992c690164080d9c3458e22326cf173864f9c2c74e983864ca03e6ce973678d18306cc9d3670e9b4264d1d3078f983e80e1d3a80e9a3454f193664b994480e22386cb9f3c74d1e (by decide) (by decide +kernel))
    (checkedLeaf 320904256 96 0x2e64c9836551192c6d296466509c3678f993064e9b387d29d3264d9e2e64d9a4060ba54a74e1c2a64c1d3a74d1b3c98e183468d993870c1a3a6ce19386cc9f3260c9d3294d213474f193e58f1a3c64f163270ba72e54c9a3460f202c8901e2e6cd9c387919b3e70d1e366cd9b366cc1b3068b9c4c60c9b347d0974468f9e386ce17346d01830a50273e6cc1d3688ea24064f163275020345ce9e3e6cc1d306909e3c88d973c6cf17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 321690688 96 0x345cd99347cd183084e9c3474c2a3474e17466cd19347d2234668f253c6d1184268d9b3068f983468e9d3274ca03c6ce183a60c17325d2193e90c9b3a750984264ea53270b99366cd172e88b983e5501f3c5d01a3670c203678f9e4a78e1a3870f202aace983c74c9c4270d1b3470c9e3078f233278c193e68d9d3088e9b2e6101f386cb962e70f963e6ce222e68b953670d213670f1a3274c9e467cb1a3464e9b3c8529f3680d99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 322477120 96 0x3270da3385d0a03668d9d3a68c253078c1d3c60ca14094e1d405ce9f2e5cda03460d1b386cc984470c983c58b983874b9a2e70f982a80d213c74d1a3878e233670d9c2e6ce1b4480d9b2e78e9e3e64b1e3270f9b3c6cd1e3a68c9634710983ea4f1b349101e2c78e9b3a70c9b3468d1b5a68c20365ce9a3a78c9c346d19c3674f213e68f19366cb9b2c84d99305ce1a3e610193074c1d3680d9a3470c20486d0993471299347909e (by decide) (by decide +kernel))
    (checkedLeaf 323263552 96 0x3668c983a74d9d3078e193654d995270e273064a174468f1f3c80d1c3074e1a4874c9f3c78d1b3064ca13a74c9a3e64f9b326901c546cd993a7101b367cc9f3e68da23268f1e3c70c9c386d5963660c9c3660da332890a04080d953474e1c3678f1d38711973a68c1e3290e9a3c7cc1b486cc9c3070d173064c184868c9a3a58d9f4284e1a2a84d9d4278ca33074c9a3868f1f4e64c1d3e8129632a4d97326cf1e4464d1e305931b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 324049984 96 0x3674c1a3c88d963078d193c94f1a4a85219366519b3058d993c84f1c428519e3260e183660e983a7cf1c3a68c9b3470f193470e18468cfa4305cc1c488111a3c94eb03e80b9e3064f174074d9e3274f97305cf993654ba03c6ce213684f1d4098f993c64e9c3870d1f3a88d27306cd153a78d1b2e64d9f3088e9b3c6509f3494e213e6ce992c68e1b3e5cc99387cd983664e183c6911e3274e1e366981b2c64e1b327d21e3485019 (by decide) (by decide +kernel))
    (checkedLeaf 324836416 96 0x326909b3a5cd222e6cd9d367cc993664c9a4080f9f5878f994c7cc993070c9d3674c253878ea03498c1d32a8f1c3278f1a3a6ce193494c993894f9d3474c9c3860e1d3870e19346cc9c307cd9a34710993474d213468d9d2e64d19406909c4494e1b3c70f1e366cd1a3aa4f1742b0e9d2e750a02e78d9d3664c983264ea95870e1a366d0992e8ce22325cb9c3e80e1c3a64d213064e1a4264f9b425d09d34a8d2244613223464c98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 325622848 96 0x3a64d213e60ca63a7d11c388d01d388131f3284d9c2c64ba42e60b1a4074c192a7d01d2c6d098346cd973070c9d3a68e203260e9a4270c17327cb9e3a90c1e2c68e1a2e58b1e3064ea23468d983470e203474c1b406cb9a3e70c203458b9a446cd9b2e70d23405cd983a64d193874d9d3c6cc983270c1b347559d348cb973270ca73458c9c368cf9f3264ba04870e9a3060e202c6ce1c3668b9c446ce1d3464c164074ca03c7ce23 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 326409280 96 0x38850233280c9d368cf9c4474e9f306cf992e68da23468e973288c9e447109c325cc9a3c612253c78c984068d23447ce1a3078c97406cb9e3e6152d3e6cca03e7cf1f3e90e1b3a6ce1b3858e9f3060d19326cea0386981d366919b326cea83468d1d308cd9e327cda13678f963470e9c3864c1e365cf1d2e6539b3a7cc164a6cf983a7d29b506cc162e6139c3e80d9e3474d1c3684b9e3670b9c3c5101e3870e223470f1e347cf15 (by decide) (by decide +kernel))
    (checkedLeaf 327195712 96 0x305d19c3a78e973284d9d3874d243e6ca9a3460c1c4074d18387d01f2e68c253464ca03078ea6346cc194468c97346d31c3268d9b2c64d9b349cd193a64d9e3e68c1c327d21f3e64d16429d29c32711a430a0c9a326161b38651193e6cd1f2a64b9d326901d3474d1b4678d9a4464c183c68b993450d9b366cc1a326cb183464f183460fa138710202e64b9e3064fa43664e254870d993868ca03a58d994074c262e711232e68c18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 327982144 96 0x425cd1f3454c23346cd203c68c22326d4193660f9d3484c1d427ce1a4060d1b406cf1b3270e9f30a8b1c3c70c973a60c1f385cf9f3084d99366ce1c4088f183278c193468c193260c1e3874d9f369cd9e3268f1e3688d222e70e1c3868d983a74e9b3894e21426ce20326cd203e74b193c60f9d3284e9c3668c23305cca24468d1d3c88d1c2e70ca33474c9a3668f1a3280ba5347cd193a68d183c60f98307cd984270c994064e96 (by decide) (by decide +kernel))
    (checkedLeaf 328768576 96 0x2e5cd9b3454ca0367d3993c64d1c3a60e1a4464fa3327519d3c68c9b3264e973a7cd1b3064f1c345ce973c70e9b385cd1a3c68c192e5ce17349101a3060e9c3e94d9a3670c9e3a64b1c3860e973c64e1b3668e213868e993658c1f3480e973070f98427121f3658e19348511e3068e152e8d01a4290c183e78f1c3c7cd973c74e9a2a650a03470d1b3288e984060f9d345ce1f3e654a13c78f1d3074c9d3464b1b3e88b992a80f9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 329555008 96 0x2e7ce1f3a78e183668f173a68c1b3684db02858e163a84f9b3284e96366cc9b3a6cd233884f1d3670b9c3c84f983ab0d9c3474e18345cca23268c97447cca83a58ba436dcc993a64b1c427512b2e60fa04264c9f30790284460c1f3078f9d4e68f1a2e64d184070c193a78c183cace1d3e7921f4c6121d3c68a9d347d0994c94e9d366d199307cf1a3c78f1a3858e203670b9e3874f1d3664a9d448d09c485cc963c6cf1a307cfa4 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 330341440 96 0x3860c963469121426ce9c36751183c5d19c4e5ce9f4078d183c78f9e3e68e1d346cd1a3880d18406cb9836a0c9c3a5cd9a3c78f9c367d3213c7901c3864e993484e1e387cd9b3a7ce1d3c70f193a6cb9b307901b386579d3e88e173468d9a3094da0327919f3064f203868c9d3260f1f3070f964078d993668e1a3a60b193468d99346cb993078d183674e97306521b486ce97366cc9d2e80fa43a78e1c2e5cb984074c9838998a0 (by decide) (by decide +kernel))
    (checkedLeaf 331127872 96 0x3a68c983678c9b325cd21446cc1d3870d9d305d0264870f193e68e9a3474e9c2a74f9b3280c1f326d29c3e690234884fa03664e1b4c68e1a3a78b9d3488d2b3e68e1f4290f1c3a58f993c70d9a3068e1a3468d1b3c80c9b3a5cd9a427501d446ce974868da1405ce1d3a5ce1b2e78e1e3660e994470e9c3c68f203278f183478e1c2e88b96368ce97327121f3a6cfa13064c983864c19446cf193464d1b3c7cb963054d1b4671119 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 331914304 96 0x3a6521a3080f1f3a60b243460b9b367549c3660e1e4474c9e4278d19326cda04c60b9f3c60d1e3060b9b3a8cd9f326cf1f4864c9e3874b183458c9c3680c9b3688f9d326cf1e5064ea74070c96326d51c4084e1a4088e1a4c7cf9c3268f23347cd23308cb1c3480e1d4c60f283e60b18406901c4278b98306cc1a38791233e94f204a60e174280d992e5cd1b3288e1a3e60d97346cba33868d1f3868e25409ce9d3a70e21366cc99 (by decide) (by decide +kernel))
    (checkedLeaf 332700736 96 0x4c9cf162e98e1b3e64f1a3a7112d406cd1842710184660c9e3a74d97407d0a7347cc222e70e9c4264f1746854212a70f1c4068f1c4c78e9a3e64d1e326cd1a3e6cd1c3c60e193664b9b3884e9e4480d97529ce9e4a84e20366d19b2e68f9e385d124306cc1f3690d1c3278c953c68d1a387d0993470f252c8d0173068e1936610a44480ea63a64c223c64d243874ba8427ce1e385cd20326ce973a7d11c366cd9a3c6cca23884e9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 333487168 96 0x326cc9f3c64c9a3269017345d0223070e9a3c8519c3468f1a3c58ca0328cb9e4a64f9a3264ca13468c18405d21d389921d3c70d19346cc183098f9b3474f9b3c68e9e3c68f183868d9e2c70ea02a68f173270d183a68c9b3270b1a3c60b99389119d3064da23074c184460b9b3c74ea33e88b9d5a70d9d546921c36550a23860f213e70b1d3280e974070c1e3668d9e3674f1838610a6325ce9838790213468e1f3e80e1c307101b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 334273600 96 0x3a60b1f5478e9d3270d1c36b8b1d566cf1a3a7511e34852193888e9a326501c4468d984670d9e30a4f182e84e183868c193e78d21386d09d306ce194878f9c3a68e9b3e84d9c4858c1e30a8e9c3494c173654d9b3c60b1c307cc1f3e78c993080f9b4478ea23270c1e327ce984a78c9d3479124345901c4060e194468d163660a962e7cb204464f973260e9f3664e983c6ce9a4064c17345cba63680f963484c9b386cba74670f9c (by decide) (by decide +kernel))
    (checkedLeaf 335060032 96 0x3268d18386cd194474d9c3c60f9d34690993488c223070f1e4a88d973468f1b3260c193c80b184068e9a3068c9e3670e973a5d31d306ceac4070c1f3c70d1a3a712193e6101f3068d984070b1b466cba32e6531c4a70d1b3278f1f4270f9e3a6cc9b3860e273680e1c4468dab3274c9e347d29e3878c192e8cd9b34650183c6cb1a366d19b34750252a68e97366501a3860e1b348cf204290b984478d99326cca1347cd99428cd1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 335846464 96 0x3c70fac2e7509c3c70f20445caa33674b983a7d29f3074c9d3460ea1366cd194674f1d4e90d1b3070d1c4074c9b4298c18387101d507cb174274c984a7ce1a408ce993250e1d347cf1a3e5d1962eace192e60d9e3880e1a366cc1c325cd983a852183878d9a3c74d9f3680b9c3a60c1c486cc1b346909a365cb224464d9e3884e9f3468e9b3a690a32e5cda2386ce25325cc1c3e80c983660d973c7cb9f3a710983864f172c7129e (by decide) (by decide +kernel))
    (checkedLeaf 336632896 96 0x3c7cf9e4469098366cd21329911e4064e98326cc17307909a3e80ba03668e1e405cea02c94f9e42692973a98d193468e193454e1f3e64d9d2c7d41b38690a03488e983a70e1f2e7cea05e650992c74c1e3a74d1c3e6cd1a4e5d29c366cc9a3874d175678d9b3a80f99306929c3c5901b3c68b993674d9c3a5cd19327cc9f3668d1d347d016306511f3c70c163460f97305cc232e78b9c3a6ce213e70b993460e194078f184078f98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 337419328 96 0x2c70d973e74b972e68b9a3468d9c385ce1c2e7cb19345ce2034751983e6cf1a3a7cb9b3a88c9f3664d183288d992c8cd1a3470d1b40650223288f1d446cd974460da14078d9c3068c95386511c3075019306509d5468c9a40ad0194468e9a3a7cc1b38752164674f1a4a64b9a3860b9d366101a3c84e183a64e1b3658ba03e6cf9e3460c96405cc1b3e792164470e9d2e70f20427cd182e74c983674e9a4a58d183c64f9c445cc1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 338205760 96 0x386d1a6386551c2e5ce983868f183064fa04a54b9e3464e1c3e64c223a84c9b447cf1c445cd223464e1d3c68c1f3a70d9a3c7cd9e367101f3e6119b3884e963a710983e6909b42652983478ea23a84f223294d1b3050f1d3078e253670e9c3070c9b3458ca53a6901a365cd1c4c60c253a9cf973c68e1a327cc213668d2c445d41f3860f184258d9e3874d194e60c1d3e58c1a3470d1d4a7101c3874e203470e9f4070e263860d20 (by decide) (by decide +kernel))
    (checkedLeaf 338992192 96 0x467ce9e3854f994074e98367cba6407d1163c791204894f1b3e84e993850d204478a97387101b2c6cda0327cd1e3a60d972e64e9e3e54c1a3878d1c448cb9e3874d1a3264d1b3890d1c38552a43270c1a4474f1d44751283c78d183c78f26486ce1d367ce153c80d1a386cc213668e983c710163264f9c3898d9b2c50e193084c983e58da1347cc9b366ce983864f9a3864e9c3268c183a5cca2426cc983870e193e692a03864c17 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 339778624 96 0x3060da43c70e9e3c7cf1b3e7539a2a74d973260f19386931f2e70b1c346d19c3e89119327ce1a3874e1b3e6cd1b3c94c163670fa34064b974064f1930a8d1f3690c1b4058d1a3870d203470da83268d1b3c6cb213268d1c3458d1838a4f9c3e712214a6cd1d3660e994c74c9a306cb254a70e18305cb9e3268d183868c183a70c9d3a68f1b3a64c1a3068d9d367cca13a6129b3a90f9c3c74c1b366579c3a84d1f407d09f4294d1f (by decide) (by decide +kernel))
    (checkedLeaf 340565056 96 0x3858d9a4480e993674c1a3a6cd1a3a74c9a4690da240653983c64d1f3260e1a448d11f3468e9f3a70f1a3680e953c68e1a3470da13e653973074c213460e1f3a60d992e94f9b2e64d174064c283464c9e34810a1307919d367109c3a752173470e213070c9c306cf1a2e70d20446cd983264d19366ca983a6cd953a68d983264e173a60e983894d9c3090d9d2e64d1b3470d984c70ba73658f993264d204268fa3467911a387921f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 341351488 96 0x306cb9b306ce963a84d203694d1b3470c9c4668b1c3e58e193474f1b3458e183088c9e4278dad447921a386cf1d3484d1d409cb9b32850973880ba73678b9b4084e1e4460e1c3478e1d3868f1a2e7531b3e6cc1e4a691983284e183474c1a326d11d408911c3664d992e60d9b306909b365ce1a3668c973280f983260f1f386d81d36751243464b984274c9b3268c1a366cc993c64f213c5cc193880e99426109b3274b16425d099 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 342137920 96 0x3a593262a6501b3c6cf9a4280c95325cf193674f183878d173a64e9b3c88b9b2e68f983278d983690c1b3878f233880f213270c1e3258d9f38a4d21366d09c3c64ba03870d9e3c7101c3664d2c3270e1b4e90a9a4a64ea05474ea23468c183668d183c5cc984c84d1d346ce203674d9b3e58f9e3868e9d3c68ea74c7111b3a74c1c3474e1b3268c9b3670b993288f9c346d11a408101b325d19a3864ea33e68f2432590182c7cf1f (by decide) (by decide +kernel))
    (checkedLeaf 342924352 96 0x3868c1a347cd173e6cd983084e9e3a8cd9a3864c993e60b1a3068c183470d1c3064e973898c1f3678e223464e1c327cc1a4460b9a3880f1e3874fa03250f984290da03264e983099699385cd1c326cc993e650983c60d9d3280d972888d18446cc9a44690173a68c193c65b153264d1c366ce1c38812173874d9e3080c9c2c64f1c3860c1d3474e9a3658f973478d19366d09f3c60e973e7cc9e3c6cf984270cab405cc993a7cb1a (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 343710784 96 0x447cc193268da23e70e1d3470d9d346cf1c3268c183e7cf994064d243260e1d4470c9b3460c1d4064c1b3a80b1c3a64f9f3660e9a425cc193e94f2030650264074c99465d01b3e68e193068e1c4260d143678c9734610993278e9b386ce2046a109b3670e9a3e691a13a74ca13a84c1b3c70d223e78f183a78e23386cf1b3064e9a4e84c1d3a78c9d4260f9d326ce204460ca04468c1c3a6ce193460c223c7119b306539c3a68e9b (by decide) (by decide +kernel))
    (checkedLeaf 344497216 96 0x3268b9e3868d1a3c6d09a4068e992a7ce9f4864d9b3878d9e3670c1f3680fa03698c9a3c94d21366cf9b306ce9a3270d963858fa02e84c9a3a64b1b586ce174868f1d3660ba44070c9a306cfa1366109a307cb1a3870d9a2c78b9c3e74d1b3078fa03278d1c3494c1a3474f16327d31a3a70c9d3464e1b3484e182c6d31d3a74d1c3088ca13c6cf1a3078d9d347129b3474f9b3678d183664c953a7cda33c691983280f972e5d51c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 345283648 96 0x386101b3470d9a3480d1a3c74c9e3278c9e2e64e9e3660c1f4064ca33474d183c64c213678f17386cda32e6cc9b366cda53298c9f366d31c3468e18307129e408d0983668c9f3464d9a405cd1a32610973c64e1d3471019386cd1b3260e184880f1b3484c9e386ce1b2c6141a3670b992c5ce9f3270c9d4474c9d305cd1a386509e3090e9f6088b1e3468d995474d9f2e54b1f3c80c1a329cd184070d9c3470f9d3e84d9d3065020 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 346070080 96 0x386d21a3e70ca03278ca0447cc9f4678b9c2e68e9d3a74ea04a7111e3a64d1d3255314306cb1a309ce213078c9e3aa0e983680ca12e68d9a3e691163270ea13a8cf1e3a64c9d2e7d21e3484c9e3464c9b366501d3a60e1e2e8509d346d19f3c58b99326d0a33874d9f3464e1f3660d243e84c9b3678d223c68d993c60e9a3a6cc1a3690f1b3670d263a74d1c3e84c984270f194685095368cf173064b9c3464e243260f1a287cc1c (by decide) (by decide +kernel))
    (checkedLeaf 346856512 96 0x368ce9e3270e1d3e74c9d3e652975474d97427521e3664f1b36613a13668f1a3684d9e3460ea84a64d214674f1d3a9cc9d30710953464c9d3470e9b4874e1d3854d233664d184280c974264e9b4278c1a4278d1b4478d213278ea24460e9f3e58d9b3c60c9c2a64e9d4074e194064d993470c1d3674e173870e1e3868c1c3068c203054e1b307d0a33a60ea13c64b1e3688d9a3a64e193a58e1f3e60e213464e9f3874e1c4060d1d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 347642944 96 0x3880f20368cf213264e943878c1b32ace1b386909c3e7d218387ce1c3874d223470e9d3e70d9b2e7cb17328ce9f3878d174a90f1d3860e253a85022308cd1f3a8cd1e3e6d0194668b9b3270f1f446d01c3a88c9b2e78c974470fa13e64ca03e5cd213e6ce9c386ce173a6109e3458fa33274c9d3e690184e60d963060d1e3e60a9b2c5cd963664c993460c993864e9a4290c9a387caa14464d1a3a60c9d325cb9c3e64b9b366cf23 (by decide) (by decide +kernel))
    (checkedLeaf 348429376 96 0x30610253890d9f2e7d11d3a64d193474e224c6109d326cb9f3884d193064b994470c9b3264e234088ea04060c99386ce154058f9a4468c1b3068ea23a6cb1f4064fa0386519b2c68ea13e7d2203484f963a68e992c74d304664f9e3864e1b3068f9a3278e99485d09c3ea0b183a6cc1c3864c984264da3407d41a3c6cc9f4a60b9e3a80b9c3064d1f3a60d9e425cd1f3a6121e3a78e9d3a78ca33064d1c32691182c70c1f4a7cd26 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 349215808 96 0x467cb1d366ce1a3068f993880f1f3660b9e4e6d0994270e1b3a5ce27326521a3a60c9f3478b9a3e64d1b3870ca3367519a408931b3654e1d3a65199326ca9b2c78d9e3660f1b38a8f1e306ce962e80c994c6cc9d326cb9a3a790223480da03868f9b32592193478c973e7909a3858d172e70f9a3a7ce993e70ba04280c9a307cf1c4c64e9b3874e1a3090d9d4264e143474ba54a70ea3366cc9d2a6cc173078e9d3878c9a3e60d9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 350002240 96 0x3a9119e3660e9a4070e1a36650a12c60ea04074b174070ea1366cf9a326cb9f3060e1b3490b9e3684d1c3874e993a60d253460e9a306ce194490d9f4078d983a7cb183e70c1c3064c1b4a74e1d3874e9c3c7cc9b2e6cd1c426cca1327101c3270b183878e993e70f9a3080b9a3468f213664e1c30792174060d1a3a58e9536a0a9c2c68d1b3e68ea0367ce203678ba73870c1c3e58d1b405d09a4664c993ea0d993e88f9c2c7ce18 (by decide) (by decide +kernel))
    (checkedLeaf 350788672 96 0x326cd203858e9b34890184488c9d306cb9d3464c9a3e8cd20308509e306d31d2a6951a3a64d9b385cb9d3864fa16068d9d3868ba13a74b9f3470f183864d983670e1c3680f9a3460e1f3898ba03e70e9a3268e184278cab3c990163870d1a3674e164464c1f3064e1d3a7d11b3464f193670d9c2e74c163068d1e306111d4068c163690f982e5cf9836610973c74d9a308cf9a3c64d203c58d983470b9c3678f9d3284c9c3870d98 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 351575104 96 0x407cf9e3678f1d405cd1e3090e9b2e68ba1365d21b3864c983c84d9d3684c9b366529c36711983864d9a3680c183688d1b3078f1d3c7cc963875199388531d326cc9d2860b162e7ce1e3a74f99346cd1d3860e993c68e1f305cd16385cc1c5870d9e3674b9a3690d9d309cc173454c1b4c90c9b3e78b9d3660c17347cc9b4c64e9d36753963078f1a3a80f9a3670f1a3060e9c4470f963674ca23668e253068d9d4478b9c4264c9b (by decide) (by decide +kernel))
    (checkedLeaf 352361536 96 0x345d31a427cd993ca4d1f3c8cfa12e78e1d5260c9d3c80e983280c1d3470d1b3080d1c285ce9c3a750173c6cca04678ca33068a1d3e54e19465cf1b3278f1a466cf99425d419366cea23460ba9327109b38790204c80d9d4488f9940712a24a80d1a386cd9e388cd9742619193260c9b4470fa23864b9b325cb983668e1b2c6cfa33658d9a3480c1f3e64c9c4c78e993868c1a3c80e993268a9b385cf9f3070b9b4268d1b2e65220 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 353147968 96 0x3a79017306ce9e3674f1c4280c1c3890e1c328111c3279017346949f3274f1f3268e183e790212e74b972a6cf993a58b9b4488f19466cf223494e17366ce193860d213674c992c58e1b3c5d217448511d30713993a5d1993078c983078e1c3c64c1a4068d1a467cf1b4e5cf1f426cca63a8131e387cb9a3a5d1234684d992e68c973e712962864e1b3870f1c4068d9a3868d183c7d01d3c64d9c326901b2e610984260d1a3260c9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 353934400 96 0x3c6cd9e38795183470c1d3064d9b3870c213074aa23e78f1e387901a2a64c9b448509a4678c1e3068d1d4064b9c3a60c1d3a68f9d3670d9a4264d9d387cf9a306ce1e3c70d9f3294e1e428ce98347d098366ce1f368901e386921b346ce9b325d018447909f4268c183268e213260d9b34711194258d97386cd9e3274c193e74c203e70c9a3064d223860f1d3a78e9c4250c96306cd9e2c84ba22e78c9a3264e173680e183e64d9a (by decide) (by decide +kernel))
    (checkedLeaf 354720832 96 0x4070f1e3c60c9b3668f943658f9d3e950994474ba24060c1a3868d1c3868d9c466ce9e2aa50213260f9d345ce1b307cd9a3e68e1c3e6d21b346ce9a4480d1e4070ba1406cea12c98d1c3670e173068d173074f9b3870f1e32ace24368cd194478e173464d1e307cb1e3084d9d3064d1d3665117385ce194698f973284e9b4a6cd1c2e7111b4a68f1f2c68f19307501e3e78e19348101f38790992c6d0172e8cd983e812194470d22 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 355507264 96 0x2c6ce18445cf963e58b1d326cc983064d193c84d1b367119a3c5d0992c70e1c3a64c213e58f1c3880b173c88d98346919a3470e9a2e54d18425cc1b3274f1a4a68e1b3084d1d3854ca04460f1d327cf193260a173870e9b367519a4264f983c6cf1b328cc1c3464e9a3e64e19366121f3071219387522434690193054d1d3c5d098467ce9c387d0a43c74d19326d0174078d983a810183870d962e74c9d387519a36852a13470d17 (by decide) (by decide +kernel))
    (checkedLeaf 356293696 96 0x32710973c60f983068b1c3261020427909e4474c1b345cc9a30650984268b993064e1f4e84c963a6d09a4474d1c32b0d9c3c74d9b3c70c17346cd1a386cd185868f9e368d29c3064c263680c1b3858d1a3264e983c80f9d3854e1b3a713253260c1a5278b95367109e3a5ce20385ce9b3a60d9e38751983868c223058f993874e1d425989d3074c9a3c6ce203074b183690f1e3450d983284f23385cc9a3e60f1f3670caa3090c98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 357080128 96 0x3a68e1a3c9521a3c68b9d3a68d1a366ce193c70d9c4070e173274d993c74e973c650973270a9d3460f983068ca23a64e213868e9d365cb1a3e68c1a3a74c173a88d9e3278b21387ce9b4074c9c3668ea332690173860f9c3a5d41d3e74c1d3678d9a3c68c953c8cf993274ca44c7cd9a3a78e9b3864f9c306d1983860d1a3e80e9a406ce9b3284da23a7121d386911d307cb993e84e1c3a74f973c5ce193664f9c3670d1b3a6529c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 357866560 96 0x3268c1b4088c973a6ce22328ce1d328109a3658fa0305cba03284d1c3e6ce9b3064e2036691983264d9c3e64f1d4268c1b2e7cf2436890193864ca73e88b9a4a710183278b993674e1d3a7cf1d3e6cc9b3688ba2305cc9c3e68d1c40812253e78f9a3888d1d3a80b9a3060c1e3884b19408ce9a3268c9d4e69015426531c4474e9a3868f9c3064d983070f973088e17568511b2e60f183298d9c3c613172e74c1b3270d993474e19 (by decide) (by decide +kernel))
    (checkedLeaf 358652992 96 0x306cea23e8911b34a0f9b3a7929b3464c9a309519e2a60b9b2e70d1d2a74e953468c1c3a64fa03a6cda0386501a3c68d993e70d203a6cc9b3e68f9e3064d1a3474da13668f1a387cd993a5d19a36758163870da04a6cf164a60c9f3664d183680e193880e214274e9d4268e1f307ce243474f1c307111d326cda04060d993878d993e990193270c9d3c64ea33e6cf234460e9f3668e1a3a58d992e6cf214a7cc984864b9d4464c1d (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 359439424 96 0x44712203e6519b3c78d1e3064d1a3064f9a386cb1c4060c9e3260c993470c194468e193a68c204270f183c6131a34a4ea5329ce9a426cd1c3278f163470f1c4284e9b3e7ce9e3678ba03670e1c32692244a68f9a3c74d273868e993668d1a32610173668b9c2e78b163c7cda5345cf18425d61c36acdaf325cd1c446ce1a4a7909b3c90d9a3a6cc9c3660d9a36bcc9e3c7cd9d3074c9d365cc9c4278d9e3a78d2142650193280b99 (by decide) (by decide +kernel))
    (checkedLeaf 360225856 96 0x3e80c1a366ce993c88e204060e9b3a64d1c3670d183074d1a4068d183c7ce974278e1b30a4e9932a0e974260c9b4274d9b3c60e9c3274f9e3a60f994871296405caa02e7501e3868ba13e70f1d3a78f1e347ce1c3458f1c346949f4459018345cba23874d9f3680f9c3a68f963260c213658e98306cf213678b9a2e68d9a3664d9d465cf9c3a8ce982e80d203674d204064c183e70c9a3478ea1427cd193a64da03668c9e3c88c20 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 361012288 96 0x3a64f1c3868f214e79020345cd9e3a68d9b3484d9b3a74f173880d252e60e1d326cd97467ce194c70f1a3274c20387cc1a3060c212e74e1a4a5ce203c84f1b4468fa12e7ce173460d163474e9d4074e203a7cb9c34610163a58f9b3680d1d3264ca4387d1243e78c1b3084f9b3c7511f3668b9b4270f173274f1a346101e5678b9f3a711195a5ce98386cd9d3490f972e68e1f307519f4a64e2636813213e70d9c3268da3368ce9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 361798720 96 0x486559d3658e9d3670c9a2e70b9c3468c9b327cf9d4074ba03080e192e74f1c3670b9b4070da74064e9a3674c23326cb9c5a6909d3274e203a6921d3a70e17445cc99328cf9f3460d203c68d253880d193a6cd973660c9e3668ba4365cd9f2e74d1d327109d34893993660d21385cf173480d9e326caa03e70e9f366ca1a3058d9b3c68b1b4064c9c3e74f99426cc1b2e60b1e3a5d0243e78e9a3e68c992c94f253480d1b4684b26 (by decide) (by decide +kernel))
    (checkedLeaf 362585152 96 0x3c6109c4278e9d3278e9d32a8b9a3070f173078e1a32712973e68c1c305cf9a347ce9b2e60e1f4a80c1b3094a9b3070e99325cc994078f232870d9c3678ba03860e9f2c64f1e3a60d1b2c68c1b3c6cb9a3070f9c3470d19347109b3c7cfa1307cd994a5cc1f386d1984c80e182c70e9c3870b9d3a68e18446ce1d4c58e1b36711273464d174a54ca6389cf9b2c7501a3868c9c3064c19366d09f327901b3a78c203288c973298b99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 363371584 96 0x4468e99447cd9e3064d9d3674d1d3888e1e2e6ce224c60c9b3060e9d3e6cc984870f9c3e74f163664d9d368cb9a2a64f194474b973858d1d326ce1c32650173a7ce9d3a6cd1b3268d1e2e84f9c3668f993c78b9d327cc9b3e60e983290c1a4268e184078d194064d213260a9d2c84d1d3258c1b366911a3660e233e98f9c38594994668b9f366cf1b3a80c983870e1d3e74b973088d1c3268ca2426cf9d386ce9e46950183264ca5 (by decide) (by decide +kernel))
    (checkedLeaf 364158016 96 0x3e8cc1f2c6d19c3264f9b3868d9e406cd183464c995278c9f3a74a9c3664b9a3664f9b3e80c9e2cacc97345ccae3e692a52e64b213478d173670f193a70e1a306ce9d307501a368cb993068d97326cc9c3274d1c2c80f1c3a60c9c327cd9c4274d1e3074c1f48692992c6d12044750193a88f9b366cd99405cf1f3670c983670c994080c153270c1b3878c18365cf1e4274e184668e1f2c70c9a3a6cd993884e1d3e5cd233460f18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 364944448 96 0x2e6cf193880e9a3460c9e466cf994860e1e3660e1d3468e9a3c7d01a3a74b983864d983a84e1b3674b1b365cc9b3064b1a3488d30385961f306d01a3070c9e3068f1b3069096388cc1c385cc173668c1b426cf9a4270f1e3e74d1b3664d983c60f1a307cd1d3664a9f3060f992e94ea03a5929a3678f1c2c58d973654c9d3a6111c325d29b3a70d1b365cb993660f995061017467cf1b4270d983e64ea13680b9f32750243260e1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 365730880 96 0x3680d9c4260d1a427cf1e486cc192e64d983c5d39b3868e1b306d2983460b9b366d29c407cd1c368cc9b547929c388939e385d01734695a63470ca23c60c18326d318325cd173c88e9e3e6cc1f3674c97307501d387cd23328cc173c6cc263068c974288b1a3264c183478ea4466cc1b386501b3860c193464da33468c234864c9d38751183878aa1348cea4328ce1b3674da2366101d3a6cf1a3680e1c3a88e223060e173a64c19 (by decide) (by decide +kernel))
    (checkedLeaf 366517312 96 0x3460c1f307d11a3870e973268e203060d9d3270f1d6280b1d3898d983a54b1f307501d3074e984a64d9a4c74ca0387531e3274c1a3474f982a94fa44080e1e3080e9a3c7cd213068d9a3478d1e385cc193298e172e64d983a74c27326cc1f3a6cc9b3c64c1d4068d99306cfa13c5cc9b3a60e1b2e610233e6909832791173478c9f4e68b983658d1a3c58c1a3868d983c8111a4068d943064d18327509d3c6d0203a7ce274280e1e (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 367303744 96 0x3274e193a8901a3c88e993268f1c4464e192c70e1a3c78e9b347101a3a68d183074ba12e80f984c58d173478d1a3464e224a64f1c325cda33478e173060e1a3874c193678ea23c6ce1d4a80f18308cf203064c9b3888c1d306101f326919834610243258e19365cc19389ce974664d1c4280d1d3870f193874f1d327129e347109f3684e193260e1e325cb9a3270d183c78c984068f182e64f1b3470c16346ce1b4884d992e68d1a (by decide) (by decide +kernel))
    (checkedLeaf 368090176 96 0x3675199347cda13060e1b326101c3e78d9a388131c3e68c1a36acf9c386cc9a3470b9c346922238650193280c183e64d263670da24a6cca64264d1a466501b3e80e22386cb9a3e64c1a3268c20525ce983668d214074e9a2e6561e4c60da03660e1c4264c9c3a68c9e2e74e183a6cd9e545911f446d2193874c1a386ce19446cf1f3c80d984688e193488f1c3674f9d447ce983a6cf193c84d1a4c74d9a4058e1d4074ea03860e16 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 368876608 96 0x3664e9d3268e973680f9e2e64d1d365ce1e3060e142e80b9c307929b2e90e1d3c68ea23c68e954470f983a64c264088ca43c68d9a2e74d183890f193068b98467501d3e5cc9c4480e96586cb973064f1c4664f18387cd202e78f9a3278d1d3c68b9c3c6d11c4e80e98406509a40750a6366cd1d3478d183e70e203664e1a36a8fa43a68c9b2e6ce1b3274e9d306cc98326ce173674f20346cd1a385ce193074f1f4260e193e64e99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 369663040 96 0x3a60e983e7cd9f325cf193c692213e7cf24347cd263870d974278e9a2e5ce9c3e60d173874e204a68d1d3c84f9c3e68ca33460c1b3c6d0983498ba23c64e203a7ce1f3c70e9f2c74e1a325cd1c325ce9e3c691983878c192e6ce203874fa33290d983068c97366cc9b3268d9b387cc9a34711192e68d9c3680e983658e1c2a6cc9d4270e18406cf9a3874e1e3668c183874d193e60d1f32810194058f1a3c80b9d287cda22e5cf9c (by decide) (by decide +kernel))
    (checkedLeaf 370449472 96 0x325cea14278c17368cd193874f1f3670e1b3a64c96386d01a2a68c98404cc1f3e5d1173878e233668c9f3278ba8428909b3291021368ce9d2e88d244864c9b3a68f1c406cd20345cda03e6d11b3674c98365d0983a94d203878c9c445cd1d2e60c1c3668e16326cd9a3678e21305d31d3c54f96426cd1c3a80e1a306ce98466cc21368ce184c78f9d3258f9a3884f18306cc18328911b3858d9b325901a3270c983e68ca038b921d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 371235904 96 0x326ce1b3274e1c3880e1a3478e274494e1d3860e193660e9e3c6cf992c8111a2a74e9536650193e64d9d386cd1f3464c243064c9a2e8cc1e3458d1a4064d1f2e61219405d020327cc963a78f1f2c70d183878e97446ce9c30810a33a5901c3068c1a2e74e222c5ce983860d1d3e68d1e3868d9b465cb173864e9a347101a345d01930650162c68e993474e19406521c3070d1c4a9d39b3074d184a6cf9b3c78f193695123466d097 (by decide) (by decide +kernel))
    (checkedLeaf 372022336 96 0x3ab1196327cd982e5cc993678c1a3874b99366149f3468e173a94d994a7ce1a2e6ce973460f993688f994080c243690f9c2e6d1243c74c2136690173484f1d3474d9a3460fa12e6109c345d2173464e193464d9c3c810a7326d6222e5942130691172e60f1d389529d3e5ce1e2a7cc9e346cc9a345969d2e64d9b3664d9c346ce192c68e1c367cd9b447501a2c68e1b3284d193674fa03864e9c3665018347cd195091018386d41b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 372808768 96 0x3078d1e3868d1b3a64e224471122306cf194c74e214064e983868e9d3468e182c60d9a32b10993464c1c3674d973e7cc9e32790a43a8cd1e3e7cba53074f99348141a545cd98368519a2c84d1c38a0c19366cd213a7cb9b346501a3480f283460f993a60c9f3480ead3480f1f3660e1f347d09d3484c203e74c9b348ce1c3a88e97328cf9a3670d983468d203870da43c74e993470b1d3a6cc9b406cea73268c9c3670c203288c1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 373595200 96 0x2c7cf1c3270e99368119c34592192e94f99386cb1b4264e9a32acf204464d993c88d1e42710963a64d24406551a3280e2434acd9d3088d984c78d1b3c6cda12e74e9b346cea13e74c1f3e60e9f2e5cb9d2e6cd983eb0d1b4868d9b4c8d1973454c993860c1e3e78f9c3e6cd9d3c6cb9a2a70d173264d9a326cc96346cc213a68d983270e183468d1c3688e9d386cf223684ca03660e1b3e6cc243e6929c3a78f1a387cc9a386cd98 (by decide) (by decide +kernel))
    (checkedLeaf 374381632 96 0x3c84da040751172c90b174878f9a3670d233a7901f506cd1d3464c983680ba0366ce993458d1b3e68e173a60d1e3e7cc1d3e8d09c4254d182e70f164080c973474f1b3078d9a3288d1c2e7cf1b4670b983c70b9f326d09c2e70f1c3684ca34680e9e3268f9e368cd9b4c84c1a466cc983e6ce983668d213268d993068ba0326d29a4690b9a36691984a64d9b3870f1a387ce21365cf9c367121b386519f3a78f153a793993868ba1 (by decide) (by decide +kernel))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 375168064 96 0x4274ca53e74d243478b99366cd9d3668c9c307cb9b3260c9c3264f1f3670e2342916993a60ca3447d11a345ce1c2c68e19365cd1c385cf983e78d9b347101f4470e1a3a60f193880d173664e193080f9a4065119326cda23c70fa0326cb9c3870e18386cf9f386519c3a60da2446111c46792223a68d1b2a80c9f426ce192c752183a70d97407169e387cd9f3074ea13c50d993c88d9c366ce1b2e64eaa326cc99346cb99328cb99 (by decide) (by decide +kernel))
    (checkedLeaf 375954496 96 0x3a5cc1b486d19b3e70d1b3868d9c3898f9c346cb9b427d31c425cf9a3260d973660e9d4a6cd1e3670c9b388911a3064d204464c1b3e69098446cd232e7cd1c3e68c9b4474e1d3a68c9b306149d345cd163c8ca9c3c690a1386ce1b3e74c9f2ca0e9d3e60e983064e1e3668f9b3878d9b2e80b1d3a6111d4c5ce194068d9a3264ea43264e1e3a80c1b3c58f9e3c6ce963664ba13660e9a4054d1a2e64f203a78c1e3460e323884e9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 376740928 96 0x325cc1d345531a366ce263c68d204268fa53484e9f366929d3864f21446cd9c3074b973468e9b345ca9e2e60e99425cfa73e6911f32955993478e18426cea43868e982e70e192e74ca03858d173670c9d2e74e983a70e963a74d233068e1d3a6d1293468c98349ce9a366cc1a307cd9c2a652962e74c1b4074e1f3470f1c4078e1e346109a3670f9d3684f183894e9a3664d9a346cf9b2e58f983c64fa03650e1d2c84d9b465cd1c (by decide) (by decide +kernel))
    (checkedLeaf 377527360 96 0x409909d3671121346cb9d3278b223674d99385cd9e3060e19326ca9f3468d9a3878d9c4860c995468b9d2e78d1c3064f1b366111b3e74d1a3070fa13c791983470c9a346909e4074fa14498e183264d183468fa63a6911b3c68d1b3270f1d3880e9e3870d973660e9c3870b9e3858c1b3678e193e70c1c305cf155074ca23e68f223c7cf9b347d09a306cf1b2a60c9c3274b972e78e9f3c70c1c4080c203a70c96306ce974078e9b (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 378313792 96 0x366d09948951a1327511a3a68dae4270f9b4c74f1b4094f1d3484c1a42b121c345cca03654c974878b97345d2223a60e9e3c70e9b3880e9a3c88e964470d9d2c74f1a347cc9e346901d368d2163c80f1b3e78f9d36a4c9e3e64f263a692193468c983274c183670c195474e1c3064d9c3074e9a4a74ea33668c9b3c6cc993850d9b3274c1c386ce9a3c7501d4c6cf223070d223e68c9d3668b1d3a7501f34a13a3406cf9a3274d99 (by decide) (by decide +kernel))
    (checkedLeaf 379100224 96 0x3a70f162e68c983a7cc9d366511b4060c1d2c9d1983280f9d3ca4f173a74da43878e27366161b2e7cc1c387cb9d3664d1a3a5cd1c3460d194058e26345cc9d3e8cc97305ce9a3474d1b3468e9b4a64d9b386ce1e3670d9d3a84f99307cda03854e1c327cc193e78f213668e983a78c9d3e64ca14468d1b3474c174a90d205a68c1b406cd1c3e6cca13860e1a366cd1e4260e9c325ce1f3274ba63860e1d3668e9f3a74d983660d9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 379886656 96 0x3694e183484b9e32791983e64b9b3064c9a2a8cc98406cc987c64c1b347109b3890ca23e80c994478d18405cb975e74e1c405cda33c7cba03264b993468d20346d01e3c5cd1f3268e16327cb994290f98386d198406901b3875119386911c386921b3884c983068c192e70b973474e204278b1b3070d9a386cc173474d16326cca0346cf213064d1d4a70d173a58b9c3e64d173480da3326cf263a80c9f3864c193e8cd9a2e74e9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 380673088 96 0x407141e3880da2349cea13478d164068e9a3a60e993874d9a3870e9a3668b9d3c6cd1d3468ba53a60da14460d1c306531a3a70ea0305d02a2c74f1a307101b3674d1a447cd1c3e74c1a3c58d1e4274d215a84d9b4c58e1e3474c1c487cea13a78f24448ce993e64e9e3268d22365cc1b3c64e9a2e80d993464e1a5864d993068c183660b1836713192c64e1b3878d193064e1d3e7ce1d427119c427ce1c2ea0c9a3680b1d346d11b (by decide) (by decide +kernel))
    (checkedLeaf 381459520 96 0x3664e163270c1c3060e1d386cd1a306911a3464e9f3660c1a3a5cd9d346cc1c5294c1f3660d9b3474c9c3270b983a6cc99306cea13468d1f4e78d203a68e9b3860ca1328d01e3074c1b3668f1c408cf9e3c64f203678f9a3678d173e6511928693243864ba04880d9f3c70f174878c9b3274f1e3c6cd173c710224074e9b3a60e9e3474e963c84d972c68e9e46610993488e184a6cc172c64f1b4078d23386919e3264da2307d125 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 382245952 96 0x3888b9b326909c3a8931b4250b9b427119f387cf1d3464c9d4068c19348cc1b4274f1b3680ca13a652263268d1c4270c223a70d1c3a8cc9e2c80f1e3664ca34278d9b32710272e68e152e6cd1b3664b9a3664e1a325cc1c3c751993a5cb993a74c9a3658b194264d974270f1c406cf1a2e6901b305ce1c4060c9a387159c3e6d0193660f2434650973a6ce1b3a8901e3464f9c4064e1a3468d9b3080c233460c25305d19d4068d9f (by decide) (by decide +kernel))
    (checkedLeaf 383032384 96 0x3464e97348121d3a74a9b3a5cb173680e183678d1a3a54e1d32b102342a4d9a3880c9f4284b9f42751984260da1346911b3484c1e3464ca0328cd173864f9e3290f193c60d1b3a6109a4080a9a307d0184260d99326cf1d367ce983678d9f307cd282e8cc1b366509c4494d1d347159c3884d1b347109d3a64d183285117427cc1a345cf182e60c9d2e78d9a2e7cba53064d9c326cea034851193a68e9c3260f163a64c9b3470f9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 383818816 96 0x426d2973078d9b546cd233a78f1a2e58e983668da63090fa13868f9d3070e1a2e7cd983684f203270c243274f1f3088b1d4078e1f2e6ce1c3c74d9b3264d9b3484ea02a88e9b3078d9d3a6cfa542710184468c9b4474f1a3470ba02c58e1d3870fa03470e9b2c7cc9f3c6511b4470e983a60e9a345ce1c3e7d11e5678c9c3a78ca83c60e97386ce983a64c9b366cd9e3a7cc992e5cf223c5ce1d3870e1f5668e1f3460b9d326cd1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 384605248 96 0x365cc1c3884d974088dac3870fa13670f183e78f1a3a6d01b389cd183a64fa03a88e232e8901d3688ca22a5cd1c3a84e9d4694e263c80c9d3a58b19386cc1d4058c1d2c68d9d58690a14664c993c6529e3868e1f2e91196308cc97386cd1b3664e992e6511c34690963879199426cb1c2c5cf163a60e1d34690993668e233460f9e4c94e1c426cf9d4084f982e64b243870b98387ce184878e1a3294c9c3060f193a5cca03660da1 (by decide) (by decide +kernel))
    (checkedLeaf 385391680 96 0x3460d9b425d0183c94f1e3678e9f4a70d1c2e70e173474f1c3664ca2447121d3c64b1e3268f99365cc993a78f983064c1b3c78c9a3e78e185074d1b2e7cf1a326919c3a54da34474c9e3c74a974c70a9d3e80c9c4a68f263a64d9a329cda03c74c1e347501738a0d223494c99388cb9c3ca4da23e7149c508cc1f4084da53274c24386501a3480b993a80da23c74d1e4870f173660d203480f1b3aa0e9f346cd213c84f1a3268d1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 386178112 96 0x3690f9f4064d1f3668d204680c9c3264e173068e1b3e64d1c4270c223274e994470c163078c9f30810243e70b9a4074c963884e983074c16388cd9b4870b1a3e70e1d2c7101a2e8141a3674e1d4858d193a6cca03070f9f3e5cd1b4064b1c4678e203c5cc1b3a74ea03e60c234264f1c3268d993e84da23e790263464f1a465cc1d365911a487501830b4e1a3264d195084b9930acb1c3a68d16345d09b4068ea2326cc1e4c6cd97 (by decide) (by decide +kernel))
    (checkedLeaf 386964544 96 0x3a74f19406cc9b3068f1e2e70c19366cb9d4478c993470d993864e203c60d9a3474d233a60c993a74e993a64c9b4474f224c68e982e68d9f3c64ca12e5cd9d3468e193a78d9c3098e9b486909f407509a2e74c9b3a9d0164274c1b3e64d9c327cc963670b1e2c74d173068f9b3a60e223a7931b3668d9b385cc963268f163898c1d3474e9b3674d973864f1f3884d9a2e68e9e2e74e9b3858d973270da54478f97406d11b3078d9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 387750976 96 0x3c5d19b5264d993a68c9d486cf1c38815a44868d9a3264e9c3c752973a6cb96326109d466ce1d3870e213668d1a3c74e1a3084c9b3a6501f405cc9a3280f1940a109f46750963a68c1b3260d9e307cc1d3468c9b428cc9a3858b1f3e64f9b4078c1b346d0203674f9b3260b9d3e8ce9d3078c1b3a88d953a70d9e367cc9b4264f203468d1b3678c1c3e6101a3668e173a5cea2367111b327501b3484da0325d0183a74e194064e1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 388537408 96 0x3870e1b3e80f17367501a4268f1d3a70c1e306cc173890c98388cd9b445911a326cd9c3864c1d4268d9c3880e1c3070ca1406cc9e3a6cf18327ce9a326119c3a64f183478ca53c68f9f4678f9b42790983064e993c6ce2536750173460d27326cc9f3691217445cf994258d9c3668e9e4884e1d3674d9d3e78f1b3274f993664da23c64e223a7cb9d3668f183860d9f3e690973258c1f3878d993264d1a3870e9d566ce18406cca0 (by decide) (by decide +kernel))
    (checkedLeaf 389323840 96 0x347d09d3a88d1b2c6cb182c6cf1f325939f2e64c9b3c64f173c6519c3468d984464e193658b9e306ce214a6cd15405d0234a68d224274d173e60f1d326d09b3488c9e5060c9c3284f18386501b36593163eace1c3c64d184a68c214664e9c3870f1d4464d1a3a6d1973874d9a3470f9e3260fa030856173064d984670e9c3e64d233080f213284d213e70ba14084c993674e1b3264c983468c9f3888d213e68f1c308cf9e2a64d98 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 390110272 96 0x3858c9d3e74c983064f223684c9c3480c98386911f3c68e1e3468d9b5868e1c3074c1f365ce9f3688ba33c68d974870c9a3268b994064e993264d9a3a64d993484e234474c9d3a60c1b2c5cd21348cda13a8cf1e367cd193094cac3070e16386ce9b346cd9b346cea1286cca63468f224a78e9a327ce1a4270fa7347111b3294c1a465cd9c2e88d213268d1f326ce1d3264e1e4080f1f3470e193e78e993c78b993464b97446911a (by decide) (by decide +kernel))
    (checkedLeaf 390896704 96 0x3c6cd9a3ca8e9936a8d205a68d983468d9c446ce9a4078ea13e60d983690f193a68f9836a4f1d3a78e99346cc9d3860b1d3e70c9e3e70da5366cd9b3674e1a3070c973e58c193c9cb9d3a6cc9b3674c9c405ce1b409121d4888e203494d1b30bd41a3e58d1c3694fa03e5cd194660e1a4060d1e346919b3860e1d3860c1c385ce1d386ce1f326511f3460d963080d22407d2183868ea22e6cfa232bce9b366cc1a4470c9b4065018 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 391683136 96 0x4664b9934a8d993478d9c3e7cb9b4464c16366101b3674c9e406cb963658d2c3270c193468b1e3468f9d366ce1c346111d3474ea3346519c4c64e9f2a6d41a3e70d982e64d992c90da84060d2d3c60b98447901a4274ba1328cda13478d1a3c8cd9a4c8cd1f446cd9b306cf1f386cd1d4460c19326cf203a7d01d3464ba44670c1c3694e194a6ce1f3e94f1a326921c2c80d983860b9d3468c9c386911a345ce1f4460ca04474f9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 392469568 96 0x346cc1f40690233a7cd1d3668d1b347511d3070d973270c983a6d2a14068c1f3470d18346ccac42811963674b1e3064f1d326ce1632650173074c9c3c70d1a385d1994e80d993278ea1328cc162e58c18367cf223874ca94468f9d3860f1940750183278e193a78ba03074e984070c9a3268e9f3a5cf1e3a64c9b426ce163a70d9a4468e172e70d993264d9d347cc9e3868d973078ea1447cb9c366cd1c306511c2e70fa16084a99 (by decide) (by decide +kernel))
    (checkedLeaf 393256000 96 0x40711983c78b993468d1e34690184a74c994488c993a78d973478d1a366901a4068c9b4670f1f3664c1b3084c9f3074e994e74d1d3874e9e3470d19306cd184288e193e5d0a23860d9b406d21e3270f193460d963a6cd1b309109d3464f9c38553973078e9b326cd1f3670d223474d96347cd293668b973074da1388509b3864d993858f9d346cf1d4660d9d369d0993664ba0326ce1d34694183c8cc193a74d1a4298d983c74d1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 394042432 96 0x2c7cd1a3a6ce9d406cf1a3a94d17386cc9b4268e9d3c60a9b467cc9d367ce1b4a6cc9b367ce1a3678da03668c993874da04270f993878b9c4278da33878e1b2e70b993460c234288c9e307cd203268c9c3c6cd9a307d09b3468c9e306d59b3e70f1c3268d1a3474d1c3a70e1c3a8cf1a3e70b993e6cca23668d1b2a80d963e58e203888c993c74c1a2ea0f1a2e68c9c466cd19305cd1e3260e1d3ca8e993464e9a3a7cd993a70d1e (by decide) (by decide +kernel))
    (checkedLeaf 394828864 96 0x2c8cf1830ace1f3479317307cf9d38612172a78c9c4484e1b3684d17446cd9a2e8d01b2e60f184270f1e38750994a64c973464f1f407911834714203488d9d3668f9a3a78d9c327d01b345d09d3c78d1d3a5d1ab3884ea2365501a3460e213e5d01a306d19a3264f234288d1a3e64f234078e203c64c182a612973674f9c4664ba12e60c9a386ce1b4c6d0a73298f1a3464ba34860e252e7cc19306d41d327cc213c68f1a3069023 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 395615296 96 0x3a6511a3694e192e70c1a3878f1b3268ba02e6cc9a4270f203860d1c4274e1c3668c1b3064d1d386cd202e88f223270d1930710203c6ce212e7531a3474f213684b1e3668f1a3264c9b306cd963a78b17386ce203e84d1e3668e1b3e8ce234a84b9e3a84c1d3480e223464e1b4a9cf1b407129e349cf9c486ce1d3c68d1a3260d9d3870c9a3e90d9e36693204264b233c60c9b3eb521b366d1192e54e9b3854e9e2e64f99485cd2d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 396401728 96 0x3e650203a68f1b3e6cda53864f1d406cea43068d1c686cf9a347cc223664fa0426cf1a3c64ba33064ba63e88a1e3270e1e387cc1f3478e1e2e64b984c5cf9b3678e1c3870e9a4078e9c389cf1d406d31d4065618468d51a3890d9d2e7509e3c70d1a3870b9b3e7ce1d2c7cd1f3858d1a2e5cc98425cd9b4069519466cfa33874e17307cc1632bcd9f3c9cb9a3664d9b385ce9a3468b1a3860ea05088c9a38610a82c71025306d321 (by decide) (by decide +kernel))
    (checkedLeaf 397188160 96 0x307111b2e74b973e70a9b2c68d953660e974680d223c68c9b3a68f1a3660f9c367ce9c4470d1d3c78d993268e973668f2036713995e78c9b3280f1c366cd1f405ce212870e2330650255660b9d4c84f194880e1b5064c9a2a91198307cb9e3a60f183c70d1b2e60d1d3878ba03668d9e2e70e19305cba3386909e3c78e1b3278c9a3c74d223460d1b4a6cc183a70c1c2a64c1d307cd193284c98325901a3274b2038652213068d1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 397974592 96 0x3060e163c593a12e74da1305cc9a3a6cd99388d01c345cf193870e9e2e78a9f3060d1a3264b98347cf1b3c60c1f32790a03888e9b3e7cb1a32710982e64b9b3668d1c2a6d021386cf233668f9d38611993a78f183278f1e3668c9852553983a6d399306cc185684e1a3a70e9a4268e233468e183a60f192e6941e32852992e791143a64d173068c1c4070c953c9cd253c7119d3678c9f3484d993274e993a70d193c90c9f326cf1d (by decide) (by decide +kernel))
    (checkedLeaf 398761024 96 0x3651422347ce1b367901c3a74e174a80d9a3078d153e88d98386119b3460d9b2e70d9b3c60f173280d1b346ce254280d973878d1938b4c9a3e64f9e3460da43468da03a6d21a466929d4268d1e3c68b994a94b9c42a4e1c3c6501c3a80e1f3870ea13670f982e84c1c4478d183260d9a4868d9e387101f3c64d1d326cda12c60d1e3270c254070c9e3c70b9c3a78e9b386ce1a386cd9b4c80e983858b203494d9734751193884e1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 399547456 96 0x3880c18346901e427ce203e88d99326cd993a7cc9e30a8d16345cb9f406ce1d4a64e1d3a84b953470f1c3088c183a6d0192c78d9c3e610193270d1c3c58d1a3a68e1c367d59b467cd9c6268d9b486cd1a3094c1e485cba2366d018327cc9e2c84d1c4664d203068c984078e1a407cf1e425cd9a4080b983068d1f3880e984064c1e385cf9c4e68d182e88ca52e6d2303084e9b3e70e9d3284b9c365cd1c3e74d9b3488d9a3e68d1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 400333888 96 0x3e6d59d5074e984874c99366cdb63e74d9f2e70d973070e1f3470e993864b9c3470e983e5cd173674c9d3a64c9d3670f1c3a5cb9d327d0994068d193c68c97307501f3c6cd193a74d9b367cf1d3870d183678f2a3a6cd173668c18365d0224294b953c68e1b3668b9c309d21d4060c9d3258b9c3660e1a3874d1c3478c9b2e70c1b4288d9d365d19b426d01b4678d1d2e74d203a70d1d3658c9f3c68c9e3878e1b3a60d183680b18 (by decide) (by decide +kernel))
    (checkedLeaf 401120320 96 0x3e750a94e68d1c2e78da02c50d1b3078f1e3294d9a3060f9a348109b3270b9b3478c243688e993a80d1c3a94d9d345cd1a429d41a3678c222e70b1c3a64d9c3858f993474d1d2e7109b34713992c6501b306511b3c78c183c59099345cf1c348cb9930811193c5cd2c386cd9d3a64f9e3280f1e3668ea0348cd9c3e69116365d0993c74c24406929b347509d4088f2132912283e60f9d3474d163268b9c3278d9e3474f983e6cf1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 401906752 96 0x3a84b983c6cc9e3e5d099346cd1c3a6cc1a346909d3a8cca630552973064e983464b9a365cd18346979a4a60d21306131f346cc9e2e651193c79124325ce1a3474c1930690293e80c9e3854e983470c9a386ce173458da03471119386cc223268f1e366ce1b325cc9d3278d1d40650193c595203a64e993460fa13a88cad3660b9b3058d9b4084ea03860f952c6909e3c64f9f306cf1d4c80d9b3084b9a30792a34060e1a3694d1b (by decide) (by decide +kernel))
    (checkedLeaf 402693184 96 0x3874c1b3e6cea4426cf1c3a68d263084f993668f993670ea22e74c20327519b406cea24084d9e2c7ce173678ea332b0f1c388cc1b367cea03864c993070f193064d97505949a366cd1a3a7121d40a4f22365ce9c345901b3470d963264c9d3c7cc9a3c6ce193294ba03c60e953a70e9b387101e3478b9e3668e1e3290f1c327ce9a3474f9f426909d2e74ba53078b973e88d18366cc1a3854c9d2e6cd984280c1a3e6cd1a2c74a97 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 403479616 96 0x446529b3074c195080c1a3e68c97486cc9f2e80e983268d1c3878e1c3a6119e4664e193a64d993c64e9a3c88d983c68d9d2e60f1c3668f192c60e994c9cba23660c983a6cc9c3c60c19386cf9b346cdaa3068f1b3c54d1c3c70d993658d1e446cc193668e9f3060e18366cb99327cb9a4668e9a3870f1e386ce9c467cf1d328cb1d2e74d19386919e3880e1d42651182c6cf1b3a70c1b366cd182c7cf9a405d21b3c68c21327cc9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 404266048 96 0x3c60c223474f1e3474e223064c1e3668c9d3269097366cd173e58c1e3278f9e3084c963070e9b3668f203688d1b3a64f19366ce9a426ce983c64c983884ca33658ba1327501c3070c973a70c17346cf9a2e6101c3a68e17345cd1d4864e1b4070e233e84d1a347509c3888e9a4264f193658d1b306cc1d3c710263688d9d3884d1a3a78b213058e9d4270c183c6cc203a6519b366cf1c329ce1a5264b193c6cf9a4068d1a365cf9c (by decide) (by decide +kernel))
    (checkedLeaf 405052480 96 0x347cc983694e1b3e78ba23478f1f3c78e1b3eb0ca54a60d973264e9a406cc193c68e974084d9d3468f993088f194064ea23674d243688b9a3860d183450c994a6931d388121a3468e97367cf194c88f1c3e7111c2c79096366cc9f3874c1e3e5cc993a6cc1c3a74e183c5cf1d3a70e153670f9e3a60d983268c9c3c68b98346ce233884ca13e8511a2c64ea3446509b3884da33484d203864da54060b173c70e97387509b3c60b98 (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 405838912 96 0x4260e9a2e60d9c3e84f9e3670f1f4684e9c3a64f9c367ce1b348ce983688e1a3a78d1c3264f172c78e1d3a70f9d3868e9b4c64d203688e1c445cfa0307cd18347911f447cd9c3888e1c4470e9a4488d9a3654c9a3c7ce9d2e64f204058d173868c18366cd9e3068b9e385cd1a3260c993868ca23070e184678e983c84d1b346cc9c3668e9d3a651193888ca33298ba52c7519b2e70d9f3670f1d2c74d9e4678b9f3060f9b3a6ce1c (by decide) (by decide +kernel))
    (checkedLeaf 406625344 96 0x4070f993258f1d386509b366511d3250c9a3864ea33664a973a5cc1d40690993c6cd9b3074ca0325cf9c3868e9938651a0326cf163674e9f3278c2b3a80d9d3280c193a7ce994084d1d386cd1c2c78e97427cd993a70d9e3470c1c3268d9c4478d1a3c74c1e3474c233884ca23464a992e6cc1a3e6ce1d3880c9d3484d983c64d9e2c64d183064d9b3658c9f3868b9f3464e9b386cd1b3e6cc1d365cd1c4a88d9f3860c1f3860d16 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 407411776 96 0x3688f193c6cf1a3484e1d406129734651213874c183c64f9d4270c9d5274e9c3c70e9f307ce1b3c6ce9e387501e4e64c193a60f19388cc98405d09b3080b1f3a60f1c3a70c993c68d1e3e5cc963268f983e80da64670c173864d223470c20367521f5060f9a3a6cf1f4e58d9b3674c183268f19366cd9c3c7cf9f326541c3668d9a3074d283854e984474e1d3674c99346d1983285121325cf1b366901b4890da13468c1a3279099 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 408198208 96 0x3698e203664d1c387cf9e366ce1e2e88d1c2e7cc9a3488e9f3e68e1f407149b3c68f9c305cea13470c1b3a6511d3068f9b32a0da02c8529b3074e9b386ce21345cc9d3c88d1d446cd9b3860b1b3e74d19386ce9648612193e68c9b447ce993458ea9506cc963668e1f3c911194064e9b5660f95466cd1d346531a3a70e1f3068d162e94e1e3474d9d2e68c9e4a6509a3884f1c3c80c1a308ce993e64c9a3474c1a3474c1c367161f (by decide) (by decide +kernel))
    (checkedLeaf 408984640 96 0x3e6cca63674f99408d19a4060f213458aa03478d203668f213464d193264d983a98d1e407cc9a427cc1a328cf9c3480b992c60f9c2c60c9e2c60b9a486ce9c5270f9f2e7cc9e386cd9f2e7109c3c6cd9b3e70f19306cdb1408909b347d4a8365ce1f369cf983474d1d445d21a3068c994278c964284e173688c9e3e98e1c4278d9d3270f193858d173484c25366cc993e70e9a3660f1a3664c1c4268c9e4a90c172c70b9b326cba2 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 409771072 96 0x2e60e1e387cd1b3474c9c305d0193a70d16388cc9a3c74c1c4070c9b3674c1d3860e1b3a6ce18365cf1d3870e193264d9c3c70c253a90e183678d1d32a109c3c78d96466ccac3e651ab3670b9d3464e1c4a60ca1326921e367cb1b3a6ce9c44611192e7cd1a3874e2d426cd1c3090d183c64c973478da3449d19b489919f345cc9c387511e34b511b2c68c9b3e94f203870b9a2c6cf9b3e64c9b425cd9c3464e1c3e7d0205078d9a (by decide) (by decide +kernel))
    (checkedLeaf 410557504 96 0x2a6ce9a3a650223c6cca42c690983278e993688c993a64d19305cd22426cc1e3a6cc1c405d21e366cc1b3a74c985e64c234090d1a3e6cd193270b1a3870e1f2c90c1a3660c9d2e7901b366cb182e70ba93068e193658d1b386cb9a426ca9c2c6cd983a60d222c6cf1e4270ea83060f1c3084c223c78d192e64b1b427101c3864f983a6cc9d3268e1d347ce203e64c99387cf1b3c64f9a3c74d9c4068f9e3878b9f366541e3268da3 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 411343936 96 0x3468d9b3468e9b2e64e23347cd9a4658c983a6902b4474e9d3c7501b3a7d1253260e233678e9c3a5cd9a4898e9a325cf9d4c6cc993c58c1d386cc213464d1a3464e193a7cda53c64b1f2e7cc9f4888d9a3c88e1844591193460b9e2c54d17426521b426111b4e64d1d2c5ce193858d963468da13264f183a84f253a78e1e3474e1c2e690183a64f183680ea83a74f1a4674d173070e1d3874c1d4e6d31a40911a23268da43674e18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 412130368 96 0x4068d9736652993c60c983068e993060e172e653183290fa33c5cf243278f9b2a6d79b4068f9f305d11a4674e9a3468c1d30751a03e68d274a5cd9d4e68d9d3858b9d367cf9b3c7d09c3878d9a366cc9b4070d9a3e8cca2305d31d386cf1b3a58c994290d983888ca43a7131b2e750213870d173a6cf173c84b9b4a70ca03a78b9f326d29a3270ca13888fac3074e1c3a6901a3264d9b3678c1c3078c183a68c1f3c9cc1a365cc9c (by decide) (by decide +kernel))
    (checkedLeaf 412916800 96 0x3868d1a3474f9f3674da1327cc9b3265016348111e3e60d1d3a60d1d3c68e1d4260f184878d1e3c6911c3668e9b445cf9b306cf9b2c6909b4c60d993670d9f2e5cf1d3e8ce97388909e3e68b9a3c64c143268d1936613963694d9a308919c3e6d09b4ca0e9a369109f409d09b2c68b983268d253a64d1d3068e9c3464f1a3664e1b3670c1b3a64f1d2e70f9b3878f9c3860d9c387ce1b3a6ce1d3868c983268c9a3c88d1c4070d99 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 413703232 96 0x3874f1f3664c1a427cf223e6cb9f4670d1a3e5ce9a3264d1b3c70d98385cd9936851983090c9c2c6d0183c6cf222c74c1a325cf173a78f1c3474ca0345ce9b4064f1c3880e1d466ce173870d163464f974290f1c3c68e993c6cc9c4468c9b2e78c9b326cca12e70d984264e963a6cd1e3c7cc194670c193c8cd9c3c70c1f3868e183a78f403a7cd983c68fa0406d09934852994068c98486cfa33a5cd22366ce1e36a8c9b3a88c9c (by decide) (by decide +kernel))
    (checkedLeaf 414489664 96 0x3478d9c3c58e9b3274e98385cda03c64e1f445d3a43c68e253a58b214070d1c366cd993268ca73698f9b48652972c78da13864d9e3894f163474e983e85024306cc1b566cd1b36890a13a690993074da0405ce9e426cf972e64f9e34691185080d9f3270e1b446d09b3264c983a7109c3668c983c78b1a3078c1d306ce1a3460b173084f213e7d41d307cd9d2e7531d3c60e9e3078fa02e70d195470e1b3e5cd9e346cb1a3c5cd99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 415276096 96 0x3280c9d4084c1f3260e963664c1d387cba2326ce19326501c3478c192c64e9d4a74e1d3468f1b3884b9a3c70d9d3884d1e407139a345d01d3c64d9936693a0346d619368519e3868d953074d1a3a6cc9b3a70d233670c1f3470d9a3c64d993470f993668ba43a6ce9e38792a22c64e9f3274c9a3668c16386cc9d3478d9834550202c78d1f3858e163a70e173474f9d3c8cc9b2e5cb9a48712253698e1a348509b407cc9e3898d19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 416062528 96 0x3a78c173860e9a365909a3268b9a566cc1a325cf203a5ce1c3270f9b48750213c80c1c327cc18365cb1a3498c1b36710223a64c1b366cb9b3460e1c3678c9a3474c993a64d1e3080d1b3298d193e68e9c2e60e243a64e195064f1930654993468f1d2c68c9c4260c223c8cda0345d0973078e1b3a74f184458d9f40812a13058e1f367cf9e4088d213894c1e3870c983e60e9c3664c9a3274d1a285cd1b3278d9b3860ea4387ce9b (by decide) (by decide +kernel))
    (checkedLeaf 416848960 96 0x326cca03470b9b3460e9b4a60d203c74da03870d1d4084d9c3e64f18386911b4664d9b346cf1a3c88d1d3a6ce173474f9d425d4992e60e1d3a70d193270d98386909e307111e365cc194080e1e4a68e173474ea03270c174c60e1a345d01b38851983868d172c68e1b3470b9c2c6511634693993660e153660da02c70f193a64d1f3268f973298e983a7501d3068c25366121a366cc992e78d9b4670e18386129a42910a13670e1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 417635392 96 0x3a6909e3878f9b3274f96367cd9b2c60d993678b1846752a12c60c97366ce9f3a84fa23a8cf1a4078e162c78fa5328cea42e88d1f386d21a2e70b994080c9f4464e16386501b3491219527129a3c74d1c387121b3c80d993c88e9d327cb9b2e5cd1a36613974470d9b3a60b9b3868ea3366cf1d3a751203680d9c3660c9c347519f2e6d1993878f1a327ce1e3864f9d306ce1c3474d23326cd1e3c68d19325cf183078d99308cc1d (by decide) (by decide +kernel))
    (checkedLeaf 418421824 96 0x3268da0426cea03a60f1a3488c9f3668f983464f9b3c70d1d3660c253a6cc18306919b3a84c993c70c96306cda0325cf193a6d12030791973a6cf213090c1b3264e18367cd9c3698d193058d9f3e64c1b346ce9a386ce194e7ce984c7519c2e68f1d427cf9a46bd01b346ce194464c98346ce1b3864d1c3a7cc98365d31b2e68ca236692213070d1f4668c9c3e712193a78e9c3a58e1b326519b2c68e1c36b8d184464d9c3468e1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 419208256 96 0x3860e1b38713a23c5901c3c74e9b307cd1f3c64d9c348941e4670d9b46a5097325ce1d3a84d9b3e84d173c5cc1d4a84f1d409cc1e3264e1a3664e9a2e6d1aa366d11b326521a3684d9e325cc993268e9a3480e19387cd173484b163c60b9a3478e9a3c5cd9d4268f1e3478c9f3c64b1d32811993c6cb9d3a60ba6367149d345cc1b3e6ce99306cd9b3294c9e345ce1a305cf29326d297406d0182e80c9c3a78f21327cba13a6cda3 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 419994688 96 0x3690e1d347cc1c2e64c1d3264c993464d983878e1734a111b3c70ea43670f9d3474c203064c1a306cc1b2c7169a3a78e18389cc983a68d263a68d9f4064f15366d3984884e9f386509c3271018366cc1f3074d25426cf9b2e7539b3480e964c80d9932a4c1a3c88ea33a7cd163a5d01c3074f983260e1e3884e27346cc98305ce29365ce2e3a68d9a3854e224e615983464b193a7cea73260d283081026366901d406d0193e64d23 (by decide) (by decide +kernel))
    (checkedLeaf 420781120 96 0x3480c1b3670e1c3258f173a74e99326cf963270e1b366d0992c64da0387501b3888f974270c992c70d18365cc9d3c80d984268d19406cc234064e9b326cf1e3468b9f4068e9f3e6cfa03470d193a64e96486cea13c84e9c2e6cc1c307d11a3a88d243e98c9d4c58ca934612a1387929d426501a3c88c9c345cc1e4064e983878e1b3488e9c465d41c5080f233e6cd1f30a0c9a3268da22a7cd1a3a50f1f4c5cb9b3464d1c3668f1c (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 421567552 96 0x347cc9f4484d242c5ce193470e203260e1c3660d9d3c94e163664c994068c9d3868e163864d1d467cf9d4460e1634691a03a8cd20326cf234068f21305cd1e3670d9b3c790193470a9c4464e9a3854b1b30592183878f183670c9c4068e18367cf255498ca63460c963678fa538690172e70b1a3878b9b425cea0387d4a23c68e9d3274c9b3674e1744690183264c1c3caca1c32690163468c1b3688d194870d1b3e5ce1d426cc1e (by decide) (by decide +kernel))
    (checkedLeaf 422353984 96 0x4e610194e6cc9e4e64e1e386ce9a3a68c203674f1c42650993660f1d406101d32790a03e58ca13a70e174474b9c346901b5070d9b3658f1c365cd1d34793193c84d9e3c74d9d34990973864d9d3e60e19427cf9a4e68d213858f9c346cc1a2e60c223870d992a74d1c387ce1e3665399487cc9e4074b194068f9c3070d1b4060e1c3a54fa03458d1a3678c17385cc9c4068c9a2e64e9e3a8cd1f4268d20308119d32711173670e19 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 423140416 96 0x4c64b953868ba0345cd9d34a4e174a54e1b3288e9c4078d983860d983260e96446ce9c3864e192e5cc9c4464f243894b1b3a58d1f2e7501f3c84c183a60e9a365cd99387ce193280e1c4284f1d467d09e4680c9c3e6139c327d0a5489cd99306d0193c78f1d3c6cf1c407531b327cf1d3870d9f369cc263264d9e2c6cda23e64d9e407d19d385ceae3064e1d3274c993860d1a3c64d9c3270e1d3860c9c425d2213878d96385ce9f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 423926848 96 0x4264f9a3c70b98326cb98447ce9a4264da5385d09e4680c9f4e78d163870c173a7cc193868d173670d9c4484b9c3478d19327901a3e74e99345d01b3068e973c70e985060f173260c1b3068a993e64d1f3a64f18387cf163674d1c365ce1b3888d1c346501b3680e1c3484c9a2e68c1d385ce9e3a68e974e9cc99385cf175068c1938990253674c1b3868f983298f9a3878f1c3a64d9c4c68e25366cfa03658b973278da13468e1c (by decide) (by decide +kernel))
    (checkedLeaf 424713280 96 0x40753173654ea03e6cf19326ce9b3894e97328cda03870c1d3a68d993e54c1c3468c9a4a74e1c3c74d1e42890ab3488ca63864f1a38913164878c243470f1a385cb193074c213464d1a3050e1a3a80d9b465cf9e3474c23428cd963e75f17325cd19345ce9a3864c193c7ce1d3880e1f345cda33e6cc9c2c6ce1b3468e1b2c64f1c386cda4465ce1c38750203a8159b3274e9b2e810193874d9b2e89016367d09b346d1193868e9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 425499712 96 0x3480b9d3888e172e7d0a73654e193868d1a3478e164084d9e3888f1a44a0c1a366949c3488d1c3460f183a74d9a3468c19486ce1c3064d9a367111e4058f1b2e98c18527d0163678f1c58711982c80f9a405cc972e650233874e193878e9b3670f9c3684d203860d9e2e78d162e6cb9e466919e3e6cc97586cf1b3274c182e9149a3e68c994a68c1b4064d1f3068d1f38691973264c9b3274c9e3060e9a4870e9d3480d163464c20 (by decide) (by decide +kernel))
    (checkedLeaf 426286144 96 0x3668c994064f1f3258d1a3c690a044893a03a68aa03870e9b4068c1d3268c9d4064e2e3074c19307ce9c3068e9d2e64e183e90c1b3468f232e70d992e5d19c3860d9d3858f1b2e64d1d3c74d1b2c5cb984c60c254480d9d3078d9b3274e963c7509736590223c68d1844610192e68d1a3464f9c2e84d173468f1f2c94c1d2e60d993884d184274b9b3658c1b3888d9d3c68b98345d09a3478d1b3474c9a346cc982e64f1d4264e1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 427072576 96 0x3874da03478d9d347539f3c54ba1327cc1f327cb9b3c7cc19348ce1f3678d1c4270f1c3e58e99425cd983084a99366d31b3858e1b3a8cc9a2c68d1844751213274e973868f9b346cd9b3c80ca13c6d11c3a68e9b3c9521f3658c993c5cd97366521c2e7511c3698c9834751203268e1b3868f9b328d09a3c64c1d347cd1732652a93660c993e850993064d1d3874c162a84d1c4874e9e3060ea12e60a974280e1b326931c3674ca0 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 427859008 96 0x3a68d203a70b1c4670e1f366d11a3068d993a6cc192e790232c74e1b3880f9f3e74c98365cc9d3e6101b325ca9f3a6d0a13674d1b3478d1e3c6901c3088d9d3c8509c3498c984264c9d3a7d09b3284e1e367ce1a4670d1e3264c96385cba33070da03a6d0184c68d983668caa4270f963898f9b3a84d964860b9d4270c973c60d184460f964490d183a6cda13080d9e346d0a2385d128386ce9a2e6521e32710a0386ce994280e9d (by decide) (by decide +kernel))
    (checkedLeaf 428645440 96 0x3060d1a2e8cf9c308899b346cf9b4c70d9c3a9d19b3c5cd1f4060fa4346cd1c4078c1a3c70d273260daf426521b2e74c9f3474d9e327cda13060d1f425ce183a60e19327d118386cd223a7cc984a6cf20445cc9a4474e29407d59d2c64c9d3ca0e97366d01c2e80c203284da0365cc1a425cc17367cd1f3468d203264e9c345d2992e90e1b3668f1a3c6d09d4070c983268c9f3a58d20328119b3c8919e368ca973a5cd18347119b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 429431872 96 0x3870ca0327511d3864d9e325ce1a3a60c1c3c64c162e6cf18328901d425cd963c60c162a5d0173e74e1d309509a3081119426cb993ab4e1c3e74c9936a0c1a307529a406cc1a4064da0387501e3864e963a6cfa03264e163868c1c3674f20326909e3e60d1b3064d99386cc193064f9c2e5cd9d366cd23346ce9f466119f3670e1c286d19f306d01c3c60d973a6d3973274e9a386cd974060f263678d1c3474d173e70f9b3868f28 (by decide) (by decide +kernel))
    (checkedLeaf 430218304 96 0x2c80d1a5460c9b4494e193864c1a2c68d1a4070e1c305cf9d4264d1632951a43468d9a3c6cf1f2e84c993a60c1b3e74f9b426cc9b3688e1f3470e9e3474c20427901b2c64c9d4a70d194864d963c70b993860e193c58ea23c64c9d2e64c9a466d1183888d953c5ce1b3680f224e70e173461126407cc1c3c612a13864f1a3270c993478fa3386d2a13268d213a60d983a70d1a325cb9d3e6cd9b2e5cca33070e99347519f3684fa2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 431004736 96 0x3c84ca042690223674fac3078b212e74c9d3874e1d3a7cd9e326cc1e306ce9e3a8cd1c3680d1c2e68e20309cd9b3aa0d973088b192c60e1a3a6cb9a326cd184260e1d3278c9a3474d183868f1d3e8ce97367511e4864f983068c994a68f183070b16366ce192c8101c3860c1d3c6529a3e90da33a88e9734851a3327cc1f3a80ba6388501f30613993270c183a84f193274d993e68e9b3e6919b3c64e1d3868b9d306ce9b4a68ca0 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 431791168 96 0x467cc193274e9e3660d97365ce193484f983670d984a8cc1d3468e9d3874d9d4460d203670d9f3258d183e70f19327901a3a68f98346cd1b3264d9b3260c9c4475119327cc183464e99306ce9a3aacc9a367901d3274d9d346cd9a4694e203268a9650710183474f1b3470c992a58d213268d1d3860c9f3e68f19326901f3284d9b2e6ce99365cda3346d01d3860d983274e9d3868d9a3e70e9d3e60f182c6cd1b3278c973464d9c (by decide) (by decide +kernel))
    (checkedLeaf 432577600 96 0x4260f9b3c70d9b3280f1b307d1a14c70c983c6cd19306cd1b3288ea03474c9f3a70e1a3e6d0992e7501d3e64e19327ce9a2c5cc9a3868e173a78c9932bd3213674c9b2e74b992e60c1a369cd9838812982c7cd15306ce95366cb183864c173278b9d3460e983864c1f3658d983480e1b3a78b993060c1a406cf1c3880d153264c9a42652993888c9e366ca9c406cd9d4874b182e68b173c74f213268c993a78c993084d982a80c9e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 433364032 96 0x38752993e70c203c7cd9e3e70c1d3e78d9a386d2aa3270d1b4064b9d3e80d9b405cd26305cd973070c1a3c74c9a307cd1b3668d973264f24386cd1e5070da23a60d9c3eb4f1b3e70c1d3070e1b3a80ba0385cf164c58c174080f9a3460c9a3278fa3325cd9b3488c193464d9c346509a346d61e467d01a34650202e78c1e4ad8e1e3078b9d305cc9b2c60f1e36a139f427141a5084d9a3264c9d3478e1a2e8159b3e5cda03688e17 (by decide) (by decide +kernel))
    (checkedLeaf 434150464 96 0x3088e2238653243c74ba23670e183478b1c3ab4e9b325ceaa367cf1c4058d1f4060a983c7121d4c80f1a3054c9a3c70f214060ea1346d01b2e74d983c80b9a30756193474c9b3260e9c3064c993668d1a2e70c15366cb9d4480d263478fb23464e213084d1b2a64d9c3a60c9f3468d9f3e7ce9d405ce17367ce1b3a690a23284c9a386cb97327cd993a94f1a3e64da33460e9b4650c21326cc9f3c5cc9a3280e17366919e3084e99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 434936896 96 0x4088e9c3264c1e3070d242a68c9f2e70d9b4274e183460d9b3078e9f3284f983864ea23470e9a2e70f9a3464e253a74e993868c9d407cc993e7cb9e2e60e9f2c690183e6ce1b3261319388cc1c3064f1b3868e183274d22326ce1836690a03c74c193a6cd9b2c60e17307cf97406cc9c3e60e982e6ce193468e1e3c84c9a3478ba52e5ce9e3c64f974a6cd9a3078b9e3684c16345cc1e3c68e19466cc9d3278f9936890a13a90c1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 435723328 96 0x2e60d1b3460e1c3084f193c5cd9a5668d9a386cb9f3a750993a70c9c3290b9c32850193874f9c367d09d3a74d1a3268e1e345569d387d0993678d973470e1e3668f1e3a74d1f346cea13860a9c2e64c9b3c70c163a64f174064d1c3470c2e3694c9a3c80e9b3274c1e3270d954060e19366d11a3e60c9d3860d9838911995078d1f426ce17366501e3c64c9b3c60c1e3e58e182ea1098306d49d3a70c1a2c5cc154870d9c3858da0 (by decide) (by decide +kernel))
    (checkedLeaf 436509760 96 0x2c7d0a0388cb15326cc9c3264d192e7cda03a70e193474ba1306cda63670c21346cd9e3470c1f306ca233e710a24078c1e4e80c9a3c64fa4367ce1f3c64d9d3464e9d4c64e1a446d01e3e80d202e7151d3268b1b32792a43c6101f3c78e223c6cc9b3674d1f3c80c1f3098b9d3664c1f447131a345d01c385cd1b3864d2a3a70e9c307cd2130710172c711243264d9a3480e9f3668b9a3478e203e78e173c70b1c3a74e9d3054e22 (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 437296192 96 0x367ce9e365ce1e4a690173c6cd99326cc9a3478e153084e253a70c183270d9738751173488e163a7d2a44074e184270ba0386cd183290d223a68c983068da63064d16385cd1f389ce20427d1973a650243e64ea13660b9e3860c983a6cd263260d99387cb193c74bad3460f9c3288da0386cd1c407ceb03898f993488d17306d1972c64f9d3268f1b406d69e3864d9d347ce1b3268d9e3e5cf1b3278e1c3260c994288f213a6d21a (by decide) (by decide +kernel))
    (checkedLeaf 438082624 96 0x386901c3878f1a346cc183880e1b3460d203c70c983a74d1e4078ea04068e9c4a5cb1d3274f984464d1c5488da34264d223484e9b3e70f9b3a64f9b3698d1a3c70c993668b9c3874d1c3c6cd9a3874e1f346d0263274c193270e99326ce1f347cd1a3688d993468d243c9901e3468f9846791202a68c9a3c60e192c80c9b3268b942e80f1c3e7501f3a890193a98f9a3a60d1a3474d1f3c70f1e367cd993a6cc19388cc983864d22 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 438869056 96 0x325cc9a3264f1e3678c9b3284c9d40650252e74c943e694193260e9e3264da236a0b21387ce173078da03c7d01c3e691214a68c1c3c7919c307ce9d408509d3280c9a34691ab3c6911c2e80e1d3668d183880e27346cf1d306501e386cf973470e1b3678b203c74b973864f97327921a346911c346d3173074e1a367509e3c90d9f38610262e7101d3864d1c3868e203c690a03a74e184a7cc1a3c78d9e3c64b993e84f973c7501b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 439655488 96 0x3a64c993e5cf9d365d41e4070e192c68f182e6909a3e94f973c64d1d3c60e1a3c88f1b3c60ca02e8131d327511a3674ea2467cf9a346cba0486109b3664c1d3860e213464c9a405cc1b2ca0e983a7101a3c850173070c20347cc9a367cc9f3678ca232b0d2138691194064e1c3270da13468cab34c0e1c3870d1b347119b3098c18306cf1b3660c1e3668d993c750963c64d153064b9d3070f9b4868da23878fa03664c9b345d19f (by decide) (by decide +kernel))
    (checkedLeaf 440441920 96 0x2e5cf193474c193a6d19d4284d1b3c7501b4274f9a4068c1e385cc9f3274e1b40911234070c1a4870fa2348cd973c64f984874d973854ba2467cc962e750bb3280c99407911e3c68d97365ce1f3070f9c3490f1a389159a3668c9934710a43060d1d326ce1e3268e1c2c80e19367cd993c68e9c3688d974a74ca0426901a4c7cc97366d01a3278d1e346939834714a0346cc9b3260e9a3868d9c3464e9b4a60b99428119a3a790a1 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 441228352 96 0x2e610232e74d1e3a50d213c78e223654f9e386cc1b3e9911f387531a3880e9f3c70d9f38750224464d983a6501c2e8529730710183a6ce953668e193a64d1a3074d18406cc98326d21d308cf174080f974260e9f3064f99346cf1c4284d1b3078d973478f9a4abd01d3c70f982e70e9c386ce9b4478e1b3264d1e405cc98306cca03050c183a90d9d4074e273e70f9c3068e1d346ce194068ea02e64d203a64d184c7cb974274f99 (by decide) (by decide +kernel))
    (checkedLeaf 442014784 96 0x3a78ba12e610243278e173458c224a94d1938690182e58f2a3280c2b3868d1b3e7cd9d4684c993868e9d3e80d1c3e94f9b407cb96366ce184080d1c2e7cd9c2e64ca036790993464e9a385cb9b3a7171b3e58ca44068d1e3864b9d366501a2e80e1d4a78c253084c983a7939d3a5cd9a34551993668f1c367cb964284f9a3268ea03080d1a387ce1d3c7931b3a74e172c6cd9b307cba6325d39a3e68c963874b1a3c74c9c3274d21 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 442801216 96 0x328129a345cb173480d974a74e1c506139a3a84d16387921b467511c3878e983860f1a3660e243e8cf172e68c1d3468b994474d9b4060ba03298f993e75199486d21b3680d23386509b3660da33664e193e80da03268d204e68c2136a0f1c3a80b9c3068b9c2a70d9b306d1972e7519d3674ca74258d1b3270c1d4264c9e4068c9d3a64d1b566cc9d3684c1a4a88d1e3a68b1b2c6cd154078d1e5068b984680f1d36711193c6911e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 443587648 96 0x366ce1c3ca911b386501a3684e9d3a750974468b9e507111a306921c4280d9b325cf1c3664c193474f994868ca03480c9b365ce2d368109e387531a3468e20306ce983674c9c3c690993e58e1b3674e9c3a78fa13870d163e5cda0506cd9f4098d973c70c1c3c795983c68ca0306cd9f326d01d3670d9c36710213c60e203a6cc193060ea03a6d3223c60c9c4874c1e367cd9f46a8c98389911f3e68b963c68d9d3064e992e71197 (by decide) (by decide +kernel))
    (checkedLeaf 444374080 96 0x346ce173e80d193070e19367cf1d5058d1d2c64d203478c9d3478d9a4874d9a367cc9d3688d1f386cc9d4868fa12e90f213279097306cda03c852164274e1a3278d183464d973064b1a3e7cf9f3060e9a3464f193e64c1b4270e174e88d1a4270c1c386cc203670d1e3264d1b3064d9e3888d28367cc9f3664e973884d234478c173264c1c3268f183260d193c6cc233280f1c3664ca93c5cc9a3264c1b3a68e1c3c64d1a3a5cc9a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 445160512 96 0x3e7521e3c6111a3674da53470d9e3868c1b3474c983868d1b3868e184660f9c3468e9d3288d9a3c70f1f3c78c9e3c54c213c70ea0528cc263688da4327cc983454d9d3268c9b565d4233274b983078f18368cd9d34712203864d1b3660c9c3274f1e366cc193068da03670e1e3e64b9c3c68e962c8521a4078b9f3070d194474d28327921c3468e1f3880c194464d982c7509a327cf1d569141f3c68a9b3c94d1c428511b386cc9b (by decide) (by decide +kernel))
    (checkedLeaf 445946944 96 0x3068b983e5cc983a74c9e3860c9b3660f9a3864e993470f1a3670c9c3c8ce202c78d993268e1e347901a3a5d5205278c97347111a2e7ce993870b1d4464d183468b973a6d01b3268b193870c1c386cb983070f16349d0173868a9a385cea05278c203660d9c3874c9a3a60d98306ce1a446ce98366911b389d0983a6ce993064ba3346539a3870c99346cf1a3670c22425ce983468d99406cf164a610a43098d9d3274f1e325cf17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 446733376 96 0x4264d9c2e70d9e3079218347cc993a70d9a366cf973e58d1a3c84e9a3a790a03684d9b3880ca43464d9a38710163690f9a3a60c9a5060e984050c1c327509f4aa8ea9425cc9c366ce9c2e70b1c2e8cd1d3a68c19345cb163c6159b3660e1a3c6cb9e3c70c182e7ce9a3a68f9f326cb203c98d963868e9b3e74d1e3670fa02e74b9a3478e1b3658e964268c9d347cda136710994e7cc9b3874c9f445cea22e5cd1d386109a4c70b19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 447519808 96 0x4078e9d306539b366cca33c68c1d3e68d98368919d3c70c9c349129a3874e964e68ea03a74ea33c9ce1e3261317365cd9b3e60e9b4678e1e3068d1b3260d24327909a3e68a973268e193e64e9a3e68eaa389cf1d368cc993268f193684e9a4c650232c68d203468c973c80e9d3668c233e74d9a466141c2e70d9c3c78d194a7cd2334610a1446509c3060d223e90c1c465cd9c38710993868f1c3278d99326cc1b3068d233878c98 (by decide) (by decide +kernel))
    (checkedLeaf 448306240 96 0x3e6121b3a6cba0345959b3464f9d4064e203c6501b3a80e1a347cd1a3878d9e4460d1d3e60d9c3664fa0326cb9b3a58da03684d224464c993864d1d4274f1a349d11c3480f9d3e74d1b2c54c9f2c7cea13074c9d4268f16345d11a3678e323ea8b9f3464d1b2a5cb2236610964660d98467511e406509d3e88f193a74b243060d254064d1b346501c3478d963278e983868f9b3678fa0367109c3a78c213660d9d427521f2c64d21 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 449092672 96 0x2e60e1c3874f9e2c80f9f4460d9f3084c1a306129a3884d1a305ce9d3688c1c3668c9c3c70e9c3c70d18306cd1e3a5cd153278b9d3a68e992c74e9936911213470d1b3a6cf183a54d1b3a74ba13a84d18388cd9d345ce19367cf202e84ea03460e183a78d9f408d21c3e94d9a3474c192e7cc9d345cd213868c1d3a6d39a3460e974a70ba53868c1c2c7cc9c425cd1c385cc224290c9d327129c5078fa04278f9b3268d162e68e1d (by decide) (by decide +kernel))
    (checkedLeaf 449879104 96 0x3274e1e3474c993270f1c327cc1a3a5cb182e64d1936591194264d9c3a6ce9b3664c1f305d19a346d1223e60e183674c97365d21c3474d98366511c3a5cc192c70e1a3c78d183a68b9e3274ba23e68d1a4c6cc973284e1b346ce23366d01c3c70c173868e973660f1b4068ba13470f1d3a88d17386cd9a3880c993a7cc9f3a78ca33264c9a3668d1c4090e9c3a68f99306cda53064c9d3e74e99365cf9a3a793183278d1a3e89028 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 450665536 96 0x2e68c1d305cc1c3a78f963060d993270e1f3080d1c3a7ce9c3c64e1e2e68da34074f1c3680d1942812983870c183680c1f2c64c983a70d16408cc1e3c68c1a2a7101b3868c1e3668d2130ace973868e9e3494c173e70d25307cca23480f183680d19348159c4070e1f3e68b20325cf1c3260d9b3a70d1e3680f1b3a64d174c6cd9c3c68b1c3e511953078d1b3e68d183264c223264f1b3664fab385d018328cba1449ca983a75421 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 451451968 96 0x4078e22347129c3c68da8286cda03488d1b3c6519d3c6cf25489ce1a4270c1d4058e203e5ce1d348101a3664e9e4094d1b2e70c1e3a64e993668e983665121308109a4080f1d2e74d9d3280e183278d1632651254060e9a466cb9d3274c9d3878fa13860f1630712232c68d224070a9d3864d1a446cd9e4260e97346109e3078fa03464f1c3a64d9f3680f162e70b18406cd9f36890173868b9a4a70d9c3460d9d306cb982a7119f (by decide) (by decide +kernel))
    (checkedLeaf 452238400 96 0x3670d9d3e6ce9b3c8cd1a3e80f9a426ce183858c99526ce193078d1e2e7cc1f3a58e214078f1b446ce19347d01c30a0f193e6ce163c64ba03688f1d3c60f98385cd163278c1c3e64c1a3e6cf9a3664c983a50f1d3678d1f4a74f1a3a70b9f3680b19407cc1b3c54d1532653993668e18507cd983088f253460d193674f9d2e74b174268f1a3e7d41e4464e1a3474e19345cb9e486d01b307509d347cf1b34a4e1a2c88d1e3260e98 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 453024832 96 0x3870e9e3a58d983a58c993c74c1a3860c9f3a7909b3e74c993c78e992e74ea4326ce9d346cd984070e9f3e88d9a406ce17366901b345d0183670e9c3c6d01a3858ea23268f1a3068b1c3a70d97327cb9e3658d223a74e243c74ea64078f9c3884f1b3a7ce20366911e3894c194260e214278b974c68b994278c9f4270e1732790993670e9a3e5cd9f3064e2c3c7cf9b3c650193674da54278e9c407cd1a408d21b3a68c2d3870c9a (by decide) (by decide +kernel))
    (checkedLeaf 453811264 96 0x3664ca24468c243260f9d346cf1f4864f1d3068c9f4468c263868c9b3a74e2236850a32a611224074b1532691a53480d9b2eacf982c58d184270f9b3458c992e75217325d11e3670ea23464d233874d983c60e17327ce9a427cd223e70e1d327d09d3a70e9b2e80c1d4098f1a3a68e1d3a68ea330850163088e204061896346cb19466cc223464c1a3060d98366cb1e3668e9e4074f9632690242e78d222c8ce1d2e84f99386511b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 454597696 96 0x426131c3694d9c325ce993a84d1a3a60c1c4464d9c3070c9e386909e4464f1b4261598387109d306121b345929f3a8909b387cc1e4c70da83464e1d2c64db43c64b9a3460c9846811a4366cf1f3668d1a367111b4c7d0194670d9d2c78f9834611213268f9b3c98c9d3878e99345cd9d3064c1e3c94e9b3a70a973a64d1c3068d983a60d234064d9c3270d173c78f9b3888c213c74da03e80b9c3870f9b3260f19385cc223660d98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 455384128 96 0x3464d1d3660c213888e223864e9e2e74f9b3a60c183880e193464c9b3a70d1e3868f213c5ce1d2e64e9f3268d254078c99485cf1f3264c9b3460f9a387921d3460c9c2a64fa23c5caa6309511d4674e983c6ce1a387cc9b3c78d973468c1c365cdab3454f9c346cf9c326cd173280f163c64e9a3080c9c4a60c193664b1d40657233e650993e6d31e3a68f22386501e36a8c1e38711993464d972e7ce993060f1a3e6501a3258c9f (by decide) (by decide +kernel))
    (checkedLeaf 456170560 96 0x3684e9a3498c9b2e64f983a94ca43894d2244c0d18365cc274060e173070f1b3264e284260c944284e1b3270e9b3260f193a8ce1c345901a3660c9b3a8d02a3670d1e3460ea24080c993a68d1e3474e983c84c25305cc9f2c70d1a4068e1c4254e983874d9f3c7cc9f36710284a70aa2326cb993670d993864f98386d119347d0983860d963e74f1b32750283064da53470c9a3874c98406111846712183068f9a3061196427d096 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 456956992 96 0x3e6d11e4470e203270d993684da0327101a34711225680f1c3a6d216347cd233858f19386919c3274c20366cca2406cd18326cc9c386d61b3060e983a58d973c6d09e2e60e9e3a78e9f408109a3c6ce173a64c9a3c68fa23460da13874d1f3870d99326d19d2e8101f4065019387cf223668d1c3c70f2c325cd163884e1e306cd9b3254f183a60c96347cc9d3a64c98345ce9a4075322305d0182e70e1f327cd9e3254d9e366cda1 (by decide) (by decide +kernel))
    (checkedLeaf 457743424 96 0x3a68c993681219326ce9b3070c9d3a8509734694183668d192e70d9d3278f1a3668e9a3868d1b3284b1b305cc1e366cd992c64c1d3060d1b4268e2636a4c9f3288ea43478f9934612a14878c1f366101e4460c213a5d51638610983880f194280d193670ea63090c9b3c80d9e3a58f1b3c68f993468e19345cc984c68d98325cd1d30715193870da5506cea03470f21366cc9a3c70d983678ba1345cd9b3464f9e4884e974658d9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 458529856 96 0x3a752183868f18448d11a3070f233488d9c3080f1e2c64f9b3878e9b46a0e9d3060c9c3468f1c3464d983664d1c3670f9c3474f1c3e6ce9a4264e993a6d09d3c64d97407cba13470d192e80f963a64e292e78d9b3264f1e4464f18365ce19587d19c368ce9a346cb993294e9a3474f1f3a6101a3670d973e68e223254f173268d163a74d9e4498ea43678e1e4264b1e2e64da23c70e1a346cf1a3280e183288f284070fa23689116 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 459316288 96 0x366cda13e60e993874f1f3688b193a6519e3458d193e68e203e68f1a3e68f1a386109b3270b983288d1f3e64f1f3274d1c447cb983060e1e3c60d98426cd993064f9c2e74d1c2e84d1e346ce993a7cd974074d9e3468d1a4690d1b3664e1f30710173268e253690e9c3658c99327d11e3260d9e3c88d974670e9b466ce9d366ce173c6cd1e705d01936650a03a74e1b36a0d1a2aa8b193674e99447cea05468f994274c184068e14 (by decide) (by decide +kernel))
    (checkedLeaf 460102720 96 0x3c6d0a2486501a3270e1d446d0193c78c9a34a0c993e6121b3664e1f3074c9c446cca64a8139b3068c16347cf1d28a4d243474f9b3874d983a64c9d308101b3864d1a526ce9e346cc9a308509d3464d1d2e6501b345ce1b3664d9c3064d9b3678f9c3060e1d3474e214090e223070f98427cf20306ce203e790a63c68d994880d193864c9b3088da330750204070e9b406d024406ce18347cd1f2e60e9a387cd1a3664d9d327501b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 460889152 96 0x3e70e242e64e21346ce163658c1f3e64c9d425cc984c68b1a3a74d1b4060c9a4a811164070d983e9cf1a4464d9a2e68c1c4278f9d3c8cb9e3090ca13c68d17366cf98346d0993c64c9b2e84c193094b1a3a60f163694d9b2888e993274e9d3a64e9a345cf173a60fa2308cca134611183864c983294f1c3274b1f2c8cd9b3c60b972e88f1a3a78c203870f17427521d32710974a6509a3854da43a6901d30a0ea24268e983a64d1d (by decide) (by decide +kernel))
    (checkedLeaf 461675584 96 0x3480d9a3668e193070e254a84e9d3a7cb9b287109e5480c2636711213e6cc97365101b3a70f1a326cb9d367d024406d0193c78c98326519b3a68e9d3a68d1e3a60e1a2e84ea03664d1f3c98e163878d9c348cd1a427931d4080ba02e64f1832a8da12e70da23e80d1a4874d9e3064d993074f1d4a64c973c6cd9b3080d97305cd9d3c8139c406d6973e50b99405d09e3460f1f3c74f973868e9d3a5d2213a78da03870c9a4a6cd1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 462462016 96 0x3c74b9a48a4ea33874d9a3660f20467901b325cb21426ce193c68e9c2e810193678d223a5cd9d3488e1d3278c18366d19834652a4308901b387921b3680c1e3a88d993470d99429cc972c84d99347121d3c70da23288b173660e973664f9e3e6511c3660e1f2e70fa1366ce18366919a3e58c203270b9c4068d9a40910993e80d98387901a3698c192e60e9b3470f9e3c7cca03c8cb18386509d3870f1a4264d964068c9f3c6919d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 463248448 96 0x326cc1b3478e9d2e5ce283e616983a64c163c74d9b3e7d01b307cd99408cd9b50812184e98fa23668e185c790193464d1a347d0193874c954464e233c64d222c68e9a38752964864d17406cd183460f1b3274ea8368111c3aa4c1d3860c984060e9a3c60d1a4678b98347cb9d386cb1d3e78d1f386ce9b3c68c9c367cf9b3070c9c3c7509b36693192e78d993e74f1d3c64e97366cf1b346cea8405d09b3270f1a3868c9b3680e9d (by decide) (by decide +kernel))
    (checkedLeaf 464034880 96 0x3860e193470e193ca8ba13078e2438650a43660c993064e1b2c78e18386cd993a70ba54464ea13e5cf213270b98305ce9e46693194060e203a74d1d466529a388cc992c58e9f305cd97346cfa13868e1a3290d1c5084d1f389cda43270d9f38691a42c6cd1e3670c1f3884e1c2e58f1a4e68ea33460c1e3070f1832713994cb8da0348cd1c3264c9f3870e983e7911d4070c182e64c963074e9a3c6cf9f3668ca7345cc1c3858c18 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 464821312 96 0x3264e993870ba52a84e15326ca9a3660f9a3e68d9d2c74e1d3260d973e5911b366d11a326cc1d3070e9d507d09d3478c9c42a10aa3870e1f3664e9f3470b9b365cf20405ce1c386521a3a60c1a3a80d1c3ea0e9e427cc163e68e223090e1b3860c193a6d11e3260ea03270e1d4454d9f2e7d19d3e78e1a34910984894c1d3270f21327521a327cd9e346cf282e68f19327cd9a4e813995268c1f3e6cb994464f1d3278c1b3458c99 (by decide) (by decide +kernel))
    (checkedLeaf 465607744 96 0x4674d9b3c58e1c2c7d6153e7501d5060f1b3080ca03085117346919c3ea4d9a3a68d1c3864e9a3c68f994070e1f4060c9c328ce9b3460c1c3c74e1e3678ca13e70f1a3c60f1d3488d1b445ce1e306d39a3660f162a98e9d4270d1b3260e9a2e68c182e70d183270d1d4658f1b4071018347cb97326cb18345cd9b4254c982e68b193270c973a78e1f3278da33264fa2327509a3c70f19408cd1d3271117347cd1836813184a70c9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 466394176 96 0x328cc9f3878b183e78d26367cd983c60e1f3e78c233a64c253e64d93526d11d4068d173660d1d3c64ca33a68e9d3064e9c3090e1a3e64e99306cf26307ce9a2c6d09e4265119386ce993a81019327cb183c5cea13674fa53054d1b367101a3870d9d366cc17406cb98305cd9f3274b9b3674b9f326d29a447ce9f406cf1d428cd1d3e68f193a74ea93664f243a650a02e58c9d3270ca23678d9a4464c9c3084f983868c9c3068c19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 467180608 96 0x4464c993870b203e6511e2e5cba036790a23a64c9b407cf1b308cb244660d19346cf1d365cb9d3664e9a3c70c984060b9c306d0222c74caf4474f993a7d0a33a6cf1b387ce1b2e88d1b4078e1c366cc9f36857984cb121930ad09a386501c345d01b3874e18406cd9930751972e68e1c467cf193c6931a3888d963058f9a2860d1c326919b306d01a347cd9b2e84c9a327cf9d3470da43268f1b3478d212e64f1d366cc1b2c74d9f (by decide) (by decide +kernel))
    (checkedLeaf 467967040 96 0x3c84d953a5d01d3c6cca54460d9e306cf192c60c17387cc1b3474e992cb8d183664f1e3678e1c3e64c193270c223664b983a8521f3a64e1c3060e183868b9a3288e9e3a78c1b3880e1d2a691993e5509b3e88d19326909e3884d1f5e68e223c60d9d2c68c1c3860d983474b163c78d163660ca02e6cd1c4274f1e3a70c1b3a7111e3a70e1c4870e993668d993078c963474d9d3068e9a3680e9848752983a54e2446892993878d9c (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 468753472 96 0x385911b3a78d963e5ce19367ce9e487121f346501c3c64b213c68d9e3678d9a528d21c3878c1d3258e994668f1d3c8531f2a6cd1b406cc1a3678c1b32710a03c68c193874c9c3668e1a4474f9a2e68d9e3494d233e68f22406cc172e88f9b2e74b9a3c7901e366c99c3274d9d347cc1c36651983478c18387901b3478e192e60d193c78d1d3078fa03878e992c70e1d3264d183464d303264e973c8179b4070d17327cf9b3c6501f (by decide) (by decide +kernel))
    (checkedLeaf 469539904 96 0x3478e9d307ce193080d273ead11c38691203a6ce1b3074d974674e98366cf97366cd193a68f975860f9956550163654e9f2c74f253664c193c5cf963290d9e3064e1c4074c9b386949a3480d1c307111a387cf182e58d292a88d99386cc9a3c710203860d9c3868c223664c993260b9d3688d1e4064d1d3468d9830713183e78a1d3878f193864b9e3274b173870c234060c9c3e90d182c550983670d164080d9d3864fa0386509a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 470326336 96 0x2c7ce98466cd1b34690993854b99346caa32c68f9c489cd9d3c60d1b3264e973c78f184464d9b3670d163274d1d4478b9e3070f1e3270e1a367cf1a4870e25387149d3464d1e5468d9c346ce1d4464e1e4a60c983c910985a6531f426d01b2e60c953064e1d5084d9b4260f253c68d9e3e5cf964070b983c90e1e3474e9a4e6511f3860ba03e68b964070f9f3670f9e448139c3674d233068c964864d953cacb993664b1b4484cab (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 471112768 96 0x4c950244070d9c3c64d983268d26306cd1c3270da63a60d193474e9d4e851193878d1c3470ea23264c1a368ca1f3478ca53474e1a386cc983670d1c3874b9c3e68d9f38a0f18347ce1c3060d9e3874d9a3c74c203064e163488d9f4488ca64070b9a3878e1b3c74d223264d1d2c711183684b1a3478e1c2c64c1c3c6ce1f3474c193a70ba03e70c993a7cc1e38ace233a60f173a6109748611203880ba43060ca43c792183e64f99 (by decide) (by decide +kernel))
    (checkedLeaf 471899200 96 0x3e80f1d3a60fa42e74c9b3474fa33874f1d3458e9d347cc1f3264c984674c1b3e94e174e8511d366cc9d4460c1c3c5ce1a365cca23a6cd9c3264e9a3660e152e60b9e386d09c326cb17366d09e446cd9c3660f244868e9c4c64e1d326cd163468ca93890d182e74e1d3a74b9d2e78b9c327901b3e890a73280e963668c1b3c50f1b36655a42e84f183064c993674e1d60ace9e3068b9e3878e1d487ce1a3264c1b3a6ce20387cf18 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 472685632 96 0x4070c1a347d0203470e1e3858e1c4674d9c3c64c9a3868f99368cf993a64b99326cd993664d202a84f9b367ce17306cca12a5ce184258e9c3860f9d3468e233880ea03678c9d3e8519f3e64c964e7539a3684da434653215668d993e5ce1932752a03270b9a3a64c1b3880d9b4264c172e74f9c3c94c1a3878d1b3c68b202e851193a64b9b4a6cc1b2c78f9d3670d1c4680b993064e9d3064c993278f203a68b993058d2e3c65024 (by decide) (by decide +kernel))
    (checkedLeaf 473472064 96 0x5061197367901f3674eac407ce1b3284e203c5941b3470c9e407109d2e6909c3a70f1b3c68e9c3860c9836691203068d983e78d1c5078f993464f9d3290f9b3078d993a78f19307119d3c6cd1a4a74f1a3874d973868b9b347509c3e74f1a36653203264c183e6cf193c74d1a2a5d09a3a6cc99305d21b387cc1c3c68f98347ce1f466cc23306d41a3868fa13270d162e74d1b3c7cc17386511d3e70ca63060e184068d183060b20 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 474258496 96 0x3494e1c3a5cc1b3c5cd183a64f9f3cc0d1b3060f963264e193278e1b3284c9a40752233e74e9d3c58d983c6ce17387919a486d81c2e68ea33a68ba13880da0446cd193a64fa63470d1c3470b223058f95387909c32852973a60c164264c9f3268c1c4aa0d993264c9e3688c1f326cc193468d9b2c58d1a306501d3871099365ce243858a19308cd963478b9836712193260c19386d11e3878f203660f984070f193c64f152c9cf9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 475044928 96 0x3270d233a78c98406cd9e3670d1b4268d1d3c70b9d3674d224e70da93084c1734a8da036694a2307ce183264f98306901d3278e173478e1b2e70d1e3a78e183674d9b3a70d9a3a68f9c3468c962e611a34a6109c3074e1c3c60d1d346ce193464d973a650223468b9c3e78c9c3670c1f2e74ea13e80f183674c9a3464d983e68f973264e1a3660c1b3060c1c3698c9a4c60e1c2c6cc213870f193278b1c3678d183264b9c3c70c16 (by decide) (by decide +kernel))
    (checkedLeaf 475831360 96 0x3458c983268e9f3a58c9b2c68f974e68c983c7531a3270d17448cf193a6cf1e366cc9d4070d172e6509932b4d1c3258c1c3278d973058f173264d1e406cd9d3464d993264f233664e1a366509b3e5d09e369d1224a6cb1d4254d9a3a74d183e78c1a2860e1d3670f9e3c68ba03460c1c3660ca0386111b426911a2e58f9d3884f983e70f193270f1d3678c963660ea63864d163868c973268e2e3260e243e78e9e367d020386cd9a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 476617792 96 0x3080e983a98e183264d9d4e6ce1d3284e24406d0163c68c9b3468c9b3a790193878d1c406cb992c9cd9a486ce18466cb1c2e64d21347ce953678b9a3664f182e7119d327921b489109b34811a03870e9a3088d183a98e993264f19326cca43260ea73260f9d3258da03654f9d3c64c9d3080f1d366cc1f3c6ca9c465cc183e89017306cd99328cc183e60f1c3e990234080f163478c9a4854d202c7cf1c3674ea0327939f326cf9b (by decide) (by decide +kernel))
    (checkedLeaf 477404224 96 0x3e64d964070fa03864c9d4068d1d347111b3a64d1d326cc1a347ce18306ce182e6d51b445919d3864f944068e9b3260e193a74f1f3080e1b2a79399326519d366cf9f3658fa5346d0a23a6cf993860c9d3288e9f366cf1f3274c184460c153260da04068b953a6cc972c70ca73e70c194678d1b3468f1e36711274674f1e3a68d9a367d196306cf953270fa03e54c1934591234460f983a68f1d4868c9b3c74d9a485cba23668d1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 478190656 96 0x3278f9b2e60f1a3e7cf24407929b326919a2a64e9e3a80ea03860f1f346cca73464e20325cd1e34850193474e9a3080aa13660e9c327cd984070c1d4078d9a3868ca04464d993054e9a3cacf99428cd222c70ba5305cc193268c982e64b9e3c60e9a3468f1a3664c1b3860d972c54e9a4274d9b3278b9d3c6ce9a4470e1a3a64fa43c6cb1b5274f9b3a78e9a2e78c9a407cb9934790983068f9c3eacd9d3a7cd1f3868e9f3874e9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 478977088 96 0x3468d205870c202a74c993c70d9a4670d183078b9a365cc982c6cc1b3268e183678b9534790192e74e1b325d11a326cd1d588ce9c3870b98386151e3878d9a3c6cd9b3670c21367939c347101832a11983e68c193670e9e3688c183a68d993c60e9e427cc95327121e3478e9e3858e1b3860ca1325cd994270d1c3278e9c3478c9b36a921c3e6d01e4264d1f366ce213a6cb1c3c74d1f3270b9a3c5cd22426ce1c328cba23480d16 (by decide) (by decide +kernel))
    (checkedLeaf 479763520 96 0x2e60f183c78e9d306509a3a6cd1b3278d9c425cd9c3860e182e74e1e326cd983a64d1e3e68ba13888f174460e9b406919a388ce1a3a9cd1e4078d183e88e9b2e70c184c7cf193a61425446901d386cd983c60e1d387cd1b3a7ce9b305d1993478e1c306cd193458d9c3c58f9d407cd973474e1a368cda03274ca03874c1f3270f98326511d3a610173668e9c3a70e1e3c88f194268e9e3480e9c3478e183074d1c4a68f993674c1e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 480549952 96 0x305cd9a4684e1d4868e214088f1f2a78d97306cf1e3874d9a4a70e1a3a7cc983278b9b389931d3e70c1a405511e345cf173650e163a70c1f4664da13254fa0326919b2c58f9a3a78d9a3284ba33e6d0184268c1f3c8111c3a68ea33658f1b426ce9f3660c9b3860d1e368cd184680d1d4868e1c3a6cf952e811213a70f173c70d9f3884fa03470f19346ce9d2e70e9c3ea10253460e193460c993a74fa4386cd9b3868ba03471218 (by decide) (by decide +kernel))
    (checkedLeaf 481336384 96 0x3870d174268e993674c183478e1f3c64e983080e1b4c6cfa43c64c9b3e60bad3e68f9b2e7511b3c84c972c6cd9a3a88b9b3c58d193260c213864f183c6cd99546cea14a5cf1c388cb1f3890d183890f9a3e94d1c3a60e1d3864d1f2c6cf194a70ca42e64d1e3678d9c4664d9a3e60e9e3a80f1b3488da04a6ce1d4670ea33c80c9e3078c20447109c3698f192e790204a60c9a3270c98408cd9a46710203c7d11d467101a3485019 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 482122816 96 0x306cd1f4068e233860d963260d173280d983060c9d4278b173698c1b3460c194278d1f3278e203464d9c366cc9f305cea12a6cf9b40653203668c974870d193a7ce213e6521d406cc9d3270d223064e983a78b99327ce1d4284f1d3084e1c349ce1d3260d9d3878e19328129e3268e183474f193c5ccae3e7ce983e84b1c3878d233684d9c3470c1e3c5cc9c3a90da63274e9d4270f1b3e70f1852b8f9a3c752214460d1a3465199 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 482909248 96 0x345cd99386cea53a64e9c387ce18387cd983c6151d3e64e9e3088e9c2c80ea7486cc183a64c9a326cb1b3460e9c4a6ce1b3264e9a4874d1e4284c9d3a70f192a90fa12e78f9d3488e19368cea140a919e3270b9e306d1992e6ca992e70e1a3c6cd1b345ce993c70d9830791223ea0b9b3a792a1345cf1e4680e9d3a68baa2e94e1a305cc1d2e790243070c9b3270da44260d9a3460ea22e64ca0347d1233e58f193068d25426921b (by decide) (by decide +kernel))
    (checkedLeaf 483695680 96 0x3898e9c3474c1e3664c9f3a60c1e307cc23366cd1f3260c1c3460b1a3250c98386101c3c74d993e717204474f183a6cf1f3c78b1d3e6111b325cb9b3868d1f3074e203084e1c3068f9d347931f346cc963c68e993a7cc27347109a447cc993e64b9a2e60e97447501a366cd223870e1c447d1a4365cf184064d9a2e7121e3058c1a425d09f3854f953c64d1a326d39d3a6cea7305cf9c387941b3268ca73460e192e8ce183c74d98 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 484482112 96 0x3674da3366d2213094b9f3878d962c80e9e2e70f1d3858e9e3468d9e387551b3868f263868d9c34b4f1a445cda3366d19a5a74ca3407d01a32691992a6cea22e5909c346ce173a78d9b2c6911c3e5ce194678e9e3268b1a3660e183270e193874f1f348d2173c78d9a347cfa23678e1e3274e9d3668c1b366cfa52e74fa03664ba34460d1b3c70d994258e1f2e611204668e1a427511e3474ca13a68ca4427111e4068c173468f17 (by decide) (by decide +kernel))
    (checkedLeaf 485268544 96 0x3c7cd9c3688d9b3a84f9e386d1163c64f98305cc1e3068d1a34794193678d1c2c6cd1838a0f1c327d01e385cc973a6cf1a3c7ce985898c183c8ce1d3a5cd9a326cb213074c1b3668f172e690964874c1a327d0963e74d973a5cc1b3c8501a3264d9d2e68b1b3c7909b3878d9f3a74b193088e9a407cf993070f983c7ce1e3c68b9b3a7ce1b34751132c6da983c80f1b2a74d9c386cc213680f203c68e993a58da1405cba03a68d9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 486054976 96 0x449cd9b3e6cb983469198326cc96465cc98467d1223874b9a3a90b9d3e70d9534911203a6901c3470b193668da23874f203458d9b2a70c9b365d4a23c94c9c3478a9f3e5d0223658f1b2e5ce1c347cb98368531b4260d16408111a349529a3470d9e3c5cc213268d9b3070c9a2c6cc1a4460d193874e185a6949e4868c994058d1a347d22b3864c18386cc9e3c6ce984cacd983668f99405941f3854d173478e1b2a8cd9b3c6cb9f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 486841408 96 0x3c5931d326501b3c5cf99366cd9d4464e9c3070e244e64e223460e204c750a0386cf1d3a60f202e78d983e5d01f3068f9c3060b993a78e17366cf153464e9b3070e154064d99327cb9b2e64b1a2c74c1b3464b983474e1f2c90d994058e1b3e68c203a6ce984864e1c3e710193470d9c3468d253a68d1c2e68d9834710213a68c193a8ce9d3674d1d34611163684e98327cd234464e9b327cf18369cba43460e1b325cc193870f1a (by decide) (by decide +kernel))
    (checkedLeaf 487627840 96 0x3074e9c3c98d973c78c9f3894e96449d1a3328109a348901e2e64ea62e5cf214280c99347cb1e4264f1d3c80c1b3e5cc9f387911c3664c1e368cf1d3e74b9b3870d9d366919d3484d18426cd984464c1e365cd984474c9c326ce1b3668c9c306d09d4e8909f3470c973058b963474c9c365cb983e84d9b3464d1a3a68f973c7cd9a3264d983c64e1b3474c1a3680f9e3e7cd1a3e6cf203888d9a3490e9d3878c1e4288e9f4060c99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 488414272 96 0x347909c3468d1d4084e9a3864e993864d1e3460d1a2e5cd1d328cc1d3460e9b347509b3670b9d4270e1e3c6101d3670c1b3094d99386529a3668e1d306ce992e98d1f585ce1d3674d98385cd9c3c70d202e58d183084e1a346cf9a3c6509f346cb1b3c70ea12e6d2203470e974070c9d3a7ce1a345cd983a68f183670e293268f9b3c80d163c60d1b30711994060d983c6cc1b426cf9d3a64e1a3664f1a386d3203668c163c70b1a (by decide) (by decide +kernel))
    (checkedLeaf 489200704 96 0x3a60ca13e7101a3460d9b34755964054c19406509936a4d1e4878f9b4280b973e64c97387d1973854d193664c233074d194874e1a4694d193e64c9b3058e183e5d09b388cf1c446cc9a3c88ca33684c1c349cd9f3a80c9b3070e193870e1f386cd273e68b1f365d0183060c1d4661115325cb9e3068c1c2e70f9b366d1253064d952e6cb9f2e70c1a388cc1d3478f1d3878c9c325cd193468c273a6cd193274d1f3464d9e3480da0 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 489987136 96 0x3860e973e7cd203a78d233080c253678d9b4868f1a446ce163870e1d3474d9a6068e1e386cd9a3e70c9d3a70d993e60e213470c9f366cd1d3060c163270e9d3a6cd1f4660e9b3284c993270ca03c5ce1a4070b9b3e78c9b3e7921b3e6d01a3e70c98387cd1a4a5ce1f3c6ce973660e173c7cc9b3268c193274ca23e6531f3288a972e6cd962e5cc1f3a78eab3c58c9a3c64ea32e713a83270e1d3880d1c305cd193c88c983a5d31c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 490773568 96 0x3468b9b3070e9e3c6ce9f4268da13488d9f3684c9b3460e9c307109c326cf9b2e8901d4870ba1408cc9a3c78b1d3478d953274d21329cd9d366cb9b4664ea03674b18466cf1b446cc9d4080ca13668e193a6902330653984484f193e70b203064c173c60da0406901c5280c9d3e68d9c3674e9a3080f993a60f1a367101a3a70c1b2e78e1c38d0da04088d9b3070d1b2c64d9f526ce9b2e78d993a94c993078e194294f173084c97 (by decide) (by decide +kernel))
    (checkedLeaf 491560000 96 0x3474d1d486501a4a78d9c5080f1e4064d1f3688c9a4674c99405cb993e68d9f3c74d9b3a54f1b3060e1c3270d1d407109a3064d963c68d993470c21389cc1a4a6539a346cc982e74d183078d97387911c3884f1c2e60d203460d9b4674d9b2e84e994468d9d365501a4064d9b3678d1f385d5183a74e993a6d0a53e68ea92e68e193e5ce193458e2140691a24274e1930651953878e9d3e68c993e60c1a3e7d09d2eacc1c2e6cba2 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 492346432 96 0x3070d1c325cc9c547ce9a348cd9c3470f1d3864ba04074d9e367cd9b3258b9b3e60d1a3c6cc9b3c74a993664ba73a68b9b3070d993068b1c34a4d9a44a90194e74d9940a0b9f3860c203a74c963268f23327cc97465cea23690f9b3460e1a44610183270c9d3e68d153878e9b32753992a6ce9b3874c9b3668e993678b97307141e4264e9f3274d9c386cb9a3278d19307119c3868f1c327cd9b4060e9f3860c9d385cd273a6cd9a (by decide) (by decide +kernel))
    (checkedLeaf 493132864 96 0x3868e1f2e8541d3c69119385cd96368501c3264fa0366cd1c4270f9c3294d1f3a8d01e466d01d3878d18346cd193068d1c345cd184260c17386cb9a306cf193864d17306cb993a64d183668f9b346ce9d3074c9832794a23e70f27507d2a73c84d9a3c9cea93e6cd9a3464e9d3270e993870d1e447cc1b3e78c1b38a4c216274d1c3864d9c3674d185258f983268d213e64d1c3a78e193e6cc233464e974478d9f3e7cc973668d9f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 493919296 96 0x3e60c183680fa8346cd192a84e1d3c5cf9f3269021427cf9c387d2183284e9a3e60c1e3464f982e64e1d3084d1e3e6cc9d3268f1d3864e193c74f9b3e78d973674e173274b9c2860c1c305cda23694d9b4864d9a3684e9d3690d9d346d21d365d01d3868b9a4278c9b3a98c9a386cf193668d9f4460d1a3e68f243258e9d3c74ba13668b9e4868e9e4468d1a3a7cf183c68e9b3674d19366cc994074c1b3678f1d3a60e9b2e7cd98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 494705728 96 0x407ce1b3e7cca04068d18365cb193468fa23084c98307d09b4a5d198345cda23880fa03670d1a3864e18426ce9c3074d982e78e1a3a64e993c74d1a386101736ace193a7cc2e4e64d984a7119c3c74f9e3084da0386ce9f4264e182e68b9c407cd9f306cc19326cd163678c1c3470d1938751173070d9e3674f1d3474b9b3084e19326cd183298d1b327501e3c7119c3a98f183888d1c2e6ce9c4668d1e3a64e193460e9e3468f9e (by decide) (by decide +kernel))
    (checkedLeaf 495492160 96 0x4284d17366901c3480e1a3a7cd193670c964268d1a2e611952e60f25409cb9e3a94d9a2c68d1a3264e97368cba53660d202e84c213a60e9b326cf1c2e90da4386cdaa3668f203c68f2332a0d9d366cc2436690a0367ce1c3694d19367921a3088f1c2e60f9c3884d9c2a70f193060b1834acd9d3678c1b386cc1a3a8cf1b3e6d3183860e9e3a6cf1f3ebd01a3870c193a6cb9544a8d1b3084c1b3260d1c486cd16368501a485cf1f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 496278592 96 0x3c70c99507d19a3a74ca14068e163e74b1d2c6cc9f2e74f193060d274c68d1e2a54a992c94f9c3e88f1d3494d1b4490e183060e233268d19386911c4a5cd173490d1a3a68f97348ce164068c1f3c90c1f3878da33e6909a3870d1f2c6cca04268e183a78f20466cd1a3870e213274d1b3868ba14064e183e74c224668c193e64d9d2ea4c954c6901d3660c9b2c64c994c6cd17386ce1a3c60e20327cca53c80c9c4a60c183a5d017 (by decide) (by decide +kernel))
    (checkedLeaf 497065024 96 0x3070da53a80f9b3660f24327101c366ce953690d9e3274c1b2c6cd9a3678c1c4258f1f4e6cd1b3664d23385cc1f3678c1c3668c963e54e1c3888d9f34650a03464c973a5cfa04c6cc17327cd963464ea2385cb21347cd993280ca0525cd9c306cf203268c9d365919e346ce1e3664c994c60c9a3c60e194070e95326ce1e345d122346cc15406d19c3a80c173a590173080ba63264c17349cc1d2e84f9a3898c9b3c68f9c3270e19 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 497851456 96 0x3c5ce193870d97305cf9a36a8d1b3268e995888c98326ce183a58c9b3a8119a3c68c193270d19347101c3060b182e7cd1e3474c1d467109b328cf214060ca03280c9b3c7cd1b3864d9b305ce9940b501738710173ca8e9b3e60e1a4e88e223c7501d38713a7366cda3426cb213268c1c4468e1a365d41a4e70b193294c1b3860c1d327cf1a34791973a74e233270f992c88e963688c974090ba13470f984074e193a70c1a3e94e20 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 498637888 96 0x346d69a305d09a3478e1e4074c1742a4c9b3a88d1e2e70c1b2e68b982e88faa3870d9b3858d194c68e184464ca53074ba134a0fa5367cc9c366ce182e6119a3678e1a4e6cf9e2c88ca73a6cb182e68e17307d19c405ce1a365d19d3a70b1d38a119c3460c9d3a90f9a3a80ca43a68c17327d01a305d1223a68d253c64d183e70b1c3a58ea33a74e214080f994074c1d3874eab2e60d1d3c84c993878f1b3c6119b426509c3874e16 (by decide) (by decide +kernel))
    (checkedLeaf 499424320 71 0x10a23ea0f1a345ce214684c9a3e68f953c78c193c70d1a346ce1a4470b953874e9b3e68d9b4278b9a5e74aa3347119f3480e1c3c64b9a3a84d9e44752984274f1c30694213690d9b30651a1466ce1d3665021326cd263860c9b3a98f993264c993a6ce1e3874d9e3e6cf974274d9b446ce9b3480d1b3274e9a3088d9e (by decide) (by decide +kernel))))))))))))

private theorem region : Covers 40000 500005952 :=
  block0

end SixDigits

private theorem digit_congr {x y i d : ℕ} (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x/10^i % 10 = y/10^i % 10 := by
  have h : 10^i*10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (fun v => v/10^i) (e.of_dvd h)

theorem OMA.solution : OMA.R_oeis_a131616_R1_H1_R1.H1 := by
  intro r lo hi low
  obtain ⟨j, hj, hit⟩ := SixDigits.region r lo (by omega)
  refine ⟨j, ?_, hj, (digit_congr (Nat.mod_modEq _ _) hj).trans hit⟩
  by_contra! h
  exact low j h ((digit_congr (Nat.mod_modEq _ _) h).trans hit)
