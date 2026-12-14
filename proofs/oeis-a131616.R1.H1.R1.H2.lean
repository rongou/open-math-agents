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
private theorem block0 : Covers 499997760 1000004672 :=
  (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 499997760 96 0x2e68d1c3268e193658b993c691183260a9c2e692a64074d21326d0203474b993a88fa33678d1c3860b183659020366521b3478d18386911f3a60d9f3070e1a3080c1d3c7cb9c3c84f1f3c5cca04280e193474d1e3a54da13a5cc9f327cc9f3260c1b3e68b1c367caa33088c203a94b184070b25306cc1d3c80f1e4a6911d3874f203e64d9a40a4e2234811173a74c9a4270da1327cf9d3a80c9b3884d1d3468e9836952a12c8d0a2 (by decide) (by decide +kernel))
    (checkedLeaf 500784192 96 0x3e84d97386cc9c3a7cd1c2e58e99366cfa03e74d9d386101d3878c204860ca6326cca22c64da03e58c1c325cb9b3258d194074ca13c64d993864fa24e84e16306509f405d01d3684b183c64c9e3a7101f3868f1b365cca83864d9d3264f992e80c993664f214c94d183e5ce19406cc193a7109c4658fab36710193678ba42e6ce983260d983268f9d3e6d51c3478f9e3c94d1c3654ba33e64e9a346ce964068ea34c60e993a68e9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 501570624 96 0x3858e194474d9f2e84d993070da1368559842611a24268e203480d9e3c64d9d3274d1b3088e1e3878f9a307cf9d3864e1d3868f213c5ce1c3658c9a326cd1b366cd1a3e80f1a3480f992c68c183074e1c3c84e9d286cc99446911d307cd9c2c6921a2e70d1b3a752a5365ce163688c18307cc9b3a78f1c366cf242c74e9e4460c20366cc9c3080f1e3278b173c7101c3e64da04284c1b3874c9b3460c194478f9b385cd1e4064f18 (by decide) (by decide +kernel))
    (checkedLeaf 502357056 96 0x368909e3664b993274d21387521b4058d983460e213a68d1d3275298366d09e326ce222e68e9a2e64e9a3e70d992e84d99387d39f3060da13c68c173a64d1e5a78c9d2e65015445cf9a3860c9b3658e9d3c710983460f1e3694c9c3a68c9b3474d1b3064e1e4e84f1a346921b3284ca14260da23290ea132b8d1e3078e1b3280c9e3a7cc18386d0243270e223c5cf15347d29c3264e1a3070c183878ea13484d1a3c5cf1b4a6509a (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 503143488 96 0x3860f9a428119e2e7cc1d3864c1a3488b993c64c992e60e1c3678d173080d994068d1632610993a68e993068e9f3464f224268f9a4060da0368509e3c78c9d3264e9a3278e9c4a74c1b3a6cd192e712993c690193068e194a74c993270d1a348109a4a64b9b4274e9d38696184084d9a3074d9e387cc213468e183a70d974468f9e3e8931b3458da53464e992ead0a03a98f1e3270d993664fa43c7ce983670d9d386ce9b307d017 (by decide) (by decide +kernel))
    (checkedLeaf 503929920 96 0x306ce9a3488d9b3c84e97307cb9b3c70d9c6680d973674d9f52a0e9b367cb953864c193078c9a2e64b963870f993484b19346cd9b3484c1f3664e1d4a5cc963c6cf1c3c70f1d3864d183880d9a3260d1b3c98e1a3670e1b3c852193274d2534693243470e1c3464b9d4a6cf1f3688f9b2e58f992e60d1a3864da03460f9f385ce19387cba0325ce1d4088da1306cc15307d41c3464a9b3270d1c3c6cf993260d19346ce163e9ce1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 504716352 96 0x3675519308ce9b2e78fa23670d1a2e590163c6d022369ce1a3868d9c466109c3ca4c1a3464c9b306911c2c70c9a3e68e1b2e790982e74c1a3268f1a3468d1d406909b385cd1d3474e1c3670d973274f183864c18326cc1b3678d9a2e5911c3694c9c3cb0f9c3064c1c3e5cdaa3470e1732a0ba53270f203670b9d3a54c1d2e70d1b306cc1c4078c1e366cc9b3668fa1389cd1f3888b2032712983e70ca63074e283c74d9e5068f9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 505502784 96 0x365cb973478c9e3e650963a68d16585cca03660f1e366501c5668e99346cd9736651962e9ce223a64da03078c9d4468f1d2c8921e427cc1e3e68f983489019347501e3468e1b326cd9a3874e1f3684d19365ce9c3668e2138698173c88f1d406cc1b2c6cda23080d1d345d01a3e74c9f345ce9f367cc983c78c9b3860e192e6cf9c4e6cc982c792173a891182a78d994c74c174c6521a3460d9b385cb25366d09d3070c1b3264ea2 (by decide) (by decide +kernel))
    (checkedLeaf 506289216 96 0x3e70d1b3a7ce1a306cc1c3a6cf1b426101a4074f994a64d20405d29e4058c1b3e74d9c3674f224280d222e6d01c3a8521a346ce263468c2332850203a5d0a14270d195468d9d4074ca34264f1b365cf1b4e78c9d445ce9a3e60d183070c1e4864c9b427541f3a74da03688e213e7d2972e64c173671119366d01836a8e1e3a691963870c9b308511a425cd1744710993068a9f3660c984678c983060c1b4668c1e4c68e1a3a68d9f (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 507075648 96 0x486cf19486cf9b4474f1b3064f1b4a78e233278d1a3878f164c64d193c70e96367ce1c3aa0e9a3274d263a8cf9f327cd263aa0f1a348cea33c70d1d2e6111d3e70ca13c6cd9e3a750234060e234090f1c5070d1c328d11b345d5193258d9e3c78c162e6ce183064d99326cd1d347509c3880e9a4078c9e386cb9c367109b327509a4498e9a4674d183878f9a386cd213a70d17368cea12e5921a3e950193a80e1a4450d993454f9e (by decide) (by decide +kernel))
    (checkedLeaf 507862080 96 0x4074e20466cf9a3664e9d388cb1d3874c204658e9d4668e9d4870d1f2e60c1a3280e9e328929a3694f1c3c6501d3e80f9a3e8cc163470e173a60c9b3a64e16346cca22c80d9b3470d9f3a68a1c3c6cd9f3a5cc9e307139d3878d194264c1b2c6cd1f306cea4308501c4064c9a2e64d9a346d0234070e1b3664ea1347909c3e80e20405cd17327ce9b345cd9e3c88c1d326912040891213264c1c346cc18365d11c3e68eaf369119e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 508648512 96 0x2e84c973664e1d385cf983c68c98387cf1e3c5d0153888f1d36651232c68e183268c1e3070f213a6cf1a3a68c9f3250d1d3468b9d4670e1e2c911264270c973074a9c3884b9f365d0a23e70e224468d1c3268f9d3c5d1192c6cf1e44890aa3a7d12534653a0345cf983e68c1b306119f365d11f4458d99346d1253674b1e3080c9f4674d993e6d1192e5cd18366cd973a88d19328cf9c3e6cd983c64e2a3464ba03670d1a347cd1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 509434944 96 0x3070c213478ea33a78d9834651993064d9a36b0f9c36b149c3480c174a6cb1b3475018326cd9d3c78c1b34b4f1e326cd9b3464b224480e1e406519c4890ea83e6929c3e6d01638a4c9d3278e953a6cf243a68d1b3484d213668d1e3260c9a3e5cf9d387ce1e3468d2b3658d303e65017387131b3260f9d387cf183074e19347911d3c74b183880b9a3a60c993c84c2034b10183468c9b3898d9b468cc9d3a74d1c326d0a7425ce19 (by decide) (by decide +kernel))
    (checkedLeaf 510221376 96 0x3a94da4386909e2e90d9c346cd993e80d9b3470f9a326901e307cf193e60c992e8901b405cca1385cd183c78ea23870d1a2e60c9a3861119386cc193084e993278d1d3c60fb15060c9738750173084e1f4060d183c68f983858e203664d173660d1e3070f183c70f18447cf992aa4e24326cf1d4e7101b3e68fab388529a4e60fa62e60f1b3470d9c3480b9f4464c973e64e1e4064ea13070c1b3678f18366909c3a78e993064d17 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 511007808 96 0x3669318386cf1a3868d19426511b4a9cd993075121347501b3260ca03e94c213060c993074da03858da23260f233684b1b3c70e204860d222e5d01f3a58c9b3068e1f426d11f3260e184884d1a3864e1d3678c983e74e1a3664e213090d9e3a60d195068f213478b973860d973274e1b3a58d9b387cf1e345cca23c64f983270c992e7cd193c98d233a74d22387cda13070f1b3e80e993274d993868d9e3c8cf9c3c74d1b3268f24 (by decide) (by decide +kernel))
    (checkedLeaf 511794240 96 0x3270d9a3498c98347cd1b3a60d1d4860b212c78e243868e1e326cca14864c983c84f193668d183c78d943c6101a3664f1a4280c184680f9c3469222366931c326911b3a70c9d3868c982c68b9f3470f1a4264d1b446cc9e346cf1a3068c9a3468f194a60c9f3e7521a3474e1d466cc983a74c9a2c70f1b3e78d974678c973a70d9b42a0e9b3260e223c80b9c2c7cf1b3668b9a366911b347d0263464e9a2c6d01d427cc223474e1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 512580672 96 0x2e64ba44078d973a691963e64d1a3084b9f3668e1f3accc1c4484e9e2e5cd1a306cc1e4078f983e84e1e3e74e9b3c80f1a2a78d9934653973c7cc174065020386ce9b3a70d253070f993860d9c46750183464b1e3a8cd1e32690993e64d9c2e64c99366cd1e3064b9c3874ca24660f9c425cb9d346cc9a3860c9e3278f9b347911c2e64f9c4668d9c3474e9d3460f1b32752273280fa03068f1c4468d224278fa03474f1b326cc19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 513367104 96 0x3a8cc993264e993470d9a386cd1e2e74f993c58b9a386cd983a5d01d3a74f1a387939a4074e1a2c6d41f3e78c1f425ce9b2e64f1e386909d426d09d3a6cea2386ce20387109c348caa23498d204464e9a4260c1b3c6cb1a3a7ce98367cc953068c9c3e68c9e3870b985470b9a3660f1a3e60aa53464f9c3c74f9c3ea50203874f1d347cc203869221408d21c3674e9d3270c193c64c1b3670d9d34651183478c1a3a6d1234664f1d (by decide) (by decide +kernel))
    (checkedLeaf 514153536 96 0x3a5cc172e78b163c78c192c88da33858f9e4060e1c3460c183a94f964054c1c3278f1e3e64c1c3c7cf9f32690974288e9d3c68d9a3284c1a2c78c9b3060b992c6cf9e3870f9e3070b9b4460c183270d9c526d09c3460b96407ce972c74e1d3860e203078c9b309cb183e58a9d4a5cb194470f9f408cd9a3884b9e3e84d1c3c78c243a68d18367149a3a64d1a3c68e9c2c64f193464e993e7ce98328cd1f3c68f1e506101d3a64fa3 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 514939968 96 0x307d01a366149b385d11e3278d1e368cd9d2e6ce9b4054e1c347cf9b325cc9c3a74d9c3674f193c70d1c366d19a48652a03478f1c3460c184e88c99447509f4078e9e486541c3670b9f3864e223268d9a30613a34068d98526cd98365cf973058d9d3878b993c98c9e3870d993a74c223c60d1a3664fa03078e9e3ca8c174c71221366d0a22e5cc22327ce1a3a78ca03c68e205268d9b3678e213264f9d3c5cda03c7cf9e3475017 (by decide) (by decide +kernel))
    (checkedLeaf 515726400 96 0x3270d194a68d1f3478f9e4464e1e3a68e9844890974454a183c8149b307119c4474c1a36610172c80e9b326ce183270b18467cd9a386501a4064e1a3694e1f4060d214a60ea130711183878c9c407cf982c64d23346cc9a3c8cd983670e17385509a4678d99368111d3668f1a465ce99326d0993064c1c4e64b9e387541a4070fa23a68f99327909b346ce193478f9a3a7129a386cd98485cc183470f99445cd174478c1a3868c1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 516512832 96 0x3e64c9d2e7cd1b3864c973684d1e3c70c9a2e68e19405cea3325ce992e6cca03460b1e3a64e1934890a03c65017307ce1e467cd974a64b9f3864c963c6cfa03474fa0407ce17587511c3c78ca93c60b97387cfa04680d993470f9c3ab941b34814983470d223874c1c3e74b1b365cc233880d234660e1c346529d3268d973060e183870f9d3665123367529d3670d9a3c70c1e3870d9b3665217427d01f328cc9b38690173e70d20 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 517299264 96 0x3a6cc1c3860e183a690a0407d1982e78d1d3460c962e70c993064c98446cc17386cba53a60c9a4074e9d429129c3a6cc202c84d193480d9c3e68b983884f213050d1b2e68e1b3e6cf9f367d01d305d01c3c60d9b365cd9b3274a183884d183478e1c4464e9e3860f1a3a90b1a307cd184a84f243264fa42e78c973c74c1d3488c233868e1e3270ca73690d954080c99325cf183870d9b3c6cd98386549a3e58b9a3680d175268f1d (by decide) (by decide +kernel))
    (checkedLeaf 518085696 96 0x307cb9a2e7ce193c6cc19347101d4460f9b4278e193c81418406cc9c4278d9e2c68c9b3c64d9c3278e1e3474e9b4078e183464d9b3a60e193460e233a80c9d3c6901a3c74e1a3254e973460e983e70ca53884c1e4064f19307cd174a68fa24060c9c2e74d1856590973060c9a5084b9a3e88e183c7cb193468d9d4474c17365d199365d09f3460d1b4468c9f3880f9f387d21a2e6d09b4468f1734850243264d9b2e54e203880b98 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 518872128 96 0x366cd1b3458c9d3c64f9e3670e953684d183068c163058e1c3484ca5366cf9e3a7cd9e2c5cd1a3664c1b4858d9e38652993864d9c2e750184c5cf96347101630851173678f1d5e5cf963498b9a2c60d9d2e78e1934652973674f9d3868b9b346cb204a6cf993a70e9b347cf1e407d49a3880ba33a64f9a3270c214874e9d3864c23326931c305cc9a545cd9d3e78e9d4058d1a3e7cd1a3098e163c64d9c3478d9f3a6cc1a3470e19 (by decide) (by decide +kernel))
    (checkedLeaf 519658560 96 0x4070d184c5cc9b3860f9b3a7109a3670b9a3684da73674f1f487d0a0346cca12e84e9a3660e153aa4c193674c303c60d99307111d3a6909b3a7ce17327ce1b366cf182a6149e4e6cb9b4a74c99386cc18468101c3858c9b368cd9a4268c9a3660d1a3874c1c3c78b1a4484d98385cf9b4290c1a3268f9d4a8131d406cd9b3e60c193860da63268f1b3694d1b3e94e1848611193084ba43870f9b3870b9d3e74e18366919c3478ea2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 520444992 96 0x34a0d9f3a6101b34710a0526d09c3e6ce1c34a10994880c9936810163478f1d3074f1c4074c194e6cf242a64c9b307cd9c30650963678e1b2c64c173c6cd9a4260ca5366cd18405d0174270e1e409cf1a3284e21346919a3e60c984658f1a4070d972a8901d3a70e1a468509d426cd9c2e9cd213aa8d973478d1c406cd9e3268e9c3a5cc973274e9c3a84d184060e1e3458d1d3868f993660e193c78c9d3a70c1b4474e9d3878d17 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 521231424 96 0x346cd204268c993a64d9c4064d174260c1f328cb9f3a6cc164a70d1b367ce1b2e70ea13268b983a7539d3690c1f3a6cf1f44590a24274ca3388109b467cfa42c78a1b3e691193c74c1e4474e9a3470c1c28811163a98ba03070e9e385d017305cc983868d1b3a78c1b3a5909b3688e9a3468d993678b983264d1e326ce1e3468b973278c9b3668c183c78ea04064ca03668c233274d183ea0d1f2e5cd9d2e74b1d2c5cf1e3c8109d (by decide) (by decide +kernel))
    (checkedLeaf 522017856 96 0x3868d9e426cb9c3060b9b2e64f97447cda13871019308511c3e64d213268cab3864c9a407cb9d3a90e972e80c1c3060f1a3a84ea23c692a24870c9a3268ea03658e9844a0d9d386cd1b4274d24367d09d36810a03664b9c3668d1a3a84fa6566cf203484c9a3294e1b3274e1e2c84c97569921e2860c9c4060d2c4070b22306d11b3c84d17446cd1b3a68d9f4068c183260f1d4268d1b3078f96306921f4080c193690e173070f1d (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 522804288 96 0x365cf9c3c7d3a13ca4d174c70ba32e68d19306cf193278c993c6cda03074c99326ce243668fad3870da03868ba23470e9e3070d1d2e64d1a3e68e173a84d9c366cd193e70d193e6cd1e2c5cc1d4258e1e345cc9e3a5cd9e3a64f9b3468c1f3674b983a7ce15327d39b389901d3070e1b3a60d173c7cb993a6cd1a3e5cc1a30ace1c3e5cc1c346ce1a3a6ce193474b9a36790163e6d19e3e6cd963074f9a3478e9f3a80c9a4064f9b (by decide) (by decide +kernel))
    (checkedLeaf 523590720 96 0x3290e1f3c60b1c3478da03874e19346cd9f3264c9a3870e213c6cb9b3a74c984458f1c3c7d2183854f9a34650293068b1c3a550183a60d1732a0c1a2e90e96366cd982e6501c3e6cb99385cca03865019306ce9e3094c994264e16385cd9a486ce9b3864c1c3e64d9d2c690983c58d9c3060c1d3c6cca03468d9a3460c9c366901e3c7ce1b3674e212e6129c3ea8c1c3468f983460d183060d192c64b9b4674e1b3a78e183880e9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 524377152 96 0x3878d1936794a43474c9a3c70f1f4460e1f3e60c9d426111d3674e19366cd9d2e70ca8347d11e3c7cd973a64d972ea4c993068c194068f193c88ba03868d1c3678e9b3c78e9f3480e213c650213060e183680d1b426902a3a64c1d3660c193860f1a3468b9e526cc9e3284e9e367cf1c5878f1e446d099326cf25346109d3880e9c3a6d0a64268f184264e9c3a7d01a2e78d183a84e17427909f4468f1b486cea23a74e993460d1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 525163584 96 0x3c60c1c3678ea23278ea24e70e1a3a7109b3668c17345cd184884f1b4470e1b3254c9a3a70c9b46710a12e74b994868d1c4c68d213c6cca33ca53203454d193860f1d34851193464b9e2c80e9e346111a3698d174864d9c3664f17427d199467cc942a74d9b3e70e25365ce9e3c70d9f3060f214460c9a3678f1b3074c1c3668d96446111e388131b38651a53468a9e326cf9d4068e963478c1c3e9cf1b327d1973868e953070c9b (by decide) (by decide +kernel))
    (checkedLeaf 525950016 96 0x4e94e9a3260d9f3c98da33664f1c3a64ea03884c213658c9a3460f203678e9b3664e973868fa03070e9c3c8ce18306509b30614993c60b994464d983660aa03e7ce9d48890183864f253e74c9d3c78da64858c194054f1d3060d9a2e68f183895420347cd15386cc9b3e68e223c64c1e3a6119c3c74c1c3a7521f3a58b1e306cf9a2c80e1d366cd1f3270b193284c982e6cc1c36650163068c9b3280d1938690973488d1a32a8d1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 526736448 96 0x367cca1308cb1b369919b347d618426cb1b385cc14346109e4464d1b3268c1d366cf172e78e9f4464e993680b9c2e74b975680e9f486909b3674c1a449151e3c68ca33284d173e6cc9f4070d9c3468c213c6cd9a3c6ce154074a9f467d29b3e68f1c346cf9a2a70b9a3a5901936851194678b19325919a327531b4078d9c2c6cb223064e9c326ce993e90d153670d163e74e9b2c751194674d1a3674d1d385cc9e3078b1d30755a0 (by decide) (by decide +kernel))
    (checkedLeaf 527522880 96 0x426cd214084f1b4464da0386cb204a6cb1b3868e18465cc9f3c5ce9b3260c273a891a3326cc1d3658d9e3868c1d3460d9a3080b983678c1d465cfa03c84f982a64e9a2a5cc9a3274e1c347cca0466cc1d3a68d9d365cc99346ce1f2e6cc975eace183a81099306919d3068c9a3860e2036710973c68d9b3280c9b3060f1b346d2994a7cd1c387121d4468e9d3a70d1a3c68e183661020305ce1f3e78e9e3a8cfa33c78da24074ca3 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 528309312 96 0x4674b9a3488e9d3684c9d2c70f9b3264f1b3668c193284f202e58b1e3c64f9d4078c9e3270e193264e1d3e5ce19367519b466d01b4274c21365cd17306cd993a60f9b3470d1b3074d9a365ccab3a70f183a611974474e163464d2032791185064e9a3c7561e3e78d1d3064f154258d1f386cd1a4284e1f3684ea73a60d284478f22347cb233a64c9a3078f9f3280e1e307ce9d366cd183680e1a5270ea03268bab3078c9c4a58c1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 529095744 96 0x3c70c1f3e70d173a9cc99346cd1b3674f1734594183864ea02e5cc1f3670e9c3650f9c4a60e9b387519b3489024405cc994664b963078f9a388cb172e84e953e74c9c3a68f1e3684b1d3a65118306cf9734a8f204888d953254e20327909e2e7cb973468f9d30a4da73670d182668f9a3e64e9c3274c9d2e6d69e3268d214068ba0407d4203ea0d9b3e70d98325d1173e68bac3680f193264e9b3e80c174a70c153278c9b3c90d1b (by decide) (by decide +kernel))
    (checkedLeaf 529882176 96 0x326d0983a654a3426cd1e2c64d1d4668d1e327d09e3c6d1193890e19365cc9c3678c9b3878ba33660d1f346cfa03e68c233278f233274d20506d31c3664f183064c203664c9d3478ca54878d1a3664d99307cd9e486511a3c58da43868e1f385cf994074b9a3478e1c3a64c9a4290d1a3878d1a36710992c8ce9a2c5ca974280d9a3264b963070fa13a70f9c3278e174260c1f3e6cf1e3e6cb26347d01b2c58e1b486cc1d3e74c18 (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 530668608 96 0x3870e154464f19465cd9838611203e68d9e3c6cd1d3c64c1a3868b9b3270d9f346cc9e3c74c1f306cf1e3464f1d44752193864e1a3e8901b2e74d9e3c90d203c60c9d3874c9a2a6cba12e74d194278f99368cd1d4a68ea04470d9a3e74d162e7cf1d306cfa53a65099345cda12e68e1e2a78e1c4c60e1d4470d982e610163264c17387911b3468d1c4e78d15389cd9a465ce253874d98345cd18307109d446d09c3a98d1d326ce9d (by decide) (by decide +kernel))
    (checkedLeaf 531455040 96 0x326cda03250d9a386cc1d366531a3a68c9d367ce1e326cc9b366cb9b326cc233064c9d327911c2c5cc213e7d29c3474c9b306501c426cca03870b983c8109a3e6cd9e4064c173070e172e58f193a64c1b3a6cd194c78f1a366cb1c3088d1d3670d17345d1a03e70d1f368cd9b3c5cc983c74d9d3068c99386cd9a3e84d1a4285321305d39a467d01b347cd1e386ccaf4264d193674c17386d31d3a84c1b3674f1c365cb973678d18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 532241472 96 0x3a74e19386d09a3a7cb9b528901b3cacf1a3260e1b3860b1e2c78b173c70a993278e1e3684b9b3864e963e610983284c18325cd214c70d9930654242e6cc9b3868e1d4674f9c3854d9c2e6ce203874f1f2e64a20327d4962c7cb173668c993c7cb9d4270e183664c9b5068da0366101b3a74d1a3080f984a80c9a366109a3c5901f3468e1d385ce1b3a592a53a6cc9c325cc983a6cda13880e9a4470e293658e193870d9c2a74b9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 533027904 96 0x3c5cd9c2c74f193e5cc1e3068e204278f9c50692193274ca1346901e30b511e3e88b9e3064c9a3488d163664c98346cc19366cd9a3860f1e467901b3678d1c3e7d01c3484d973069399309501b3e8cd163660f223268c1b36592213470d1a3060e183674d1d327ce193e60d1f3a64c173a7cea4307109f385cf9d2a7d21a2a6d11a3258e983674c1a346549c327cda23878e1a4298f153870d1f4460d9d527cd9b3274f1d3458d1a (by decide) (by decide +kernel))
    (checkedLeaf 533814336 96 0x3c70c193e68e9c3678c184264d16427cc1e3a58d9b3c694183668ca346792183c58c2b4074e1a3a70d9e406ce9b3e58f9a2c88f974684a1a3c6cd9b3670d182e80e293680c202c80f994058b9a3264d293a5ce9e4468d213e78d193e6d09a3068d9b5064d9e309119c306101a4084c9a307cc9c2a5cc9f3a68e9a365ce17345d21c2c84d953274d974260c983c88b262e78b9936750183a74b9e3a64e172e6ce173660f9b4070ca3 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 534600768 96 0x2e8539c54690193c6ce1a3888f174068b223280d9e3664e1e2e5cd1e3470d9a3a6cb1b3878c1d3480e963660d1b3a70b994264f9b3a88e1e366cc9b4274d994280c1b388cc9a3e74e16328ce9e3e88d9d426ce193658e183070da1367cf1b386cea0467cc1c3660e193274ca34488c1c2e74e1c2e64fab386d21b3470e9b445d099385969d4c64d1a3480e9c4a68c9d3270f9a307941b3478e973a7d09c3468e1d2e89196387139b (by decide) (by decide +kernel))
    (checkedLeaf 535387200 96 0x306cf17347cd97388969a3470d9c3064e1a3664e1d3668f9c34592a93a74c9c406ce1c2e74f1f366509a2e7109a3084d9a3460c1e3474d1c3278a183874d1932615184c7ce9f4068b24347121f32652223070ca13670d9f38711233480c1e3268e973894e98347901d3a6d01b3478e193468e203878c213e60c292e751184464e1f386101b3464d983e754182e90f29328cc183468f1b3e80f1f3268e9d3e6d0183e711a4345ce19 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 536173632 96 0x3c651194080e1e3674d192e78f9d32653a0347cf1a4874d983e88da0408cd9e3494e144474e9e4068d9f3460ea44070f243a80f9a446cf1a2e7cf255068c266070e1a3468e9b3e58d1e306d29c3c6cd1a3264d992a60f9d307cc9b2e6cb9834792263460da03280d193a7cca64064c203268f1f546ce1e3c6cc1c3860ca13a7939a2c591a13270b9d366cfac386cc98345979c3660e9a3280d1c386cd964280d24307111a3069417 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 536960064 96 0x3a6cf9a528cc1a466ce9a3c9cd1d3a74f9b3478f1d327d019367ce1f3278f963c75016325ce98307511b4070b173468f1c4290e193e68c9e4258c1a3880c1e3c70d9f2c68c9b3270f9c3a60e9c3488c1c3094d233e94e2b306cba13274d172e70d193c70e173668e1a44613173868ba24260f9d4270d1d3474f963a8cc1e3264f20366cb193a8cc1a3a8921c3864e20386912a3664d993870c9e4c75022329cf203e60f962c64e9e (by decide) (by decide +kernel))
    (checkedLeaf 537746496 96 0x3a64b9c3a68f9a366cd184078c99289cca34298d9f3c90d973468e9a3478d1e2e68d1b3260f1c3e68d9a3668c173268d19328cda1386cba63c74e1a386951a3868c983660f1d2c74da03a511223a70f1d3e5d11b3a74ca04a5cd993660ca03480c98347cd1d3a68e99365cfa64064e1d367ce1d308109d3c5cc1d466cc9c3260e194084e9b3a64ca0326d023327d424406501e3070f9a366cb9c3274e173e68d9f3864c1e3864b9c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 538532928 96 0x3a68ca33c6501c3878f9c3a7cfa34074d1e32653a03088d1d3080c99345cc963874e1e3a8cd9b2e6ce1a4c78f194658f974058c9e3488d9b3274d18368909a505d01a3c64d273664e1c4464d9a3094e174464d1e4274d193680c9b38810983464d9e2a64f1a5a58c1e3270f203c7cd1b30850173474c193a70da33870d294478c163a80e9d3468d993c6cb993c68f9e467cd9c367549a4674d1b4260b143684d9d3c6ce164064c9d (by decide) (by decide +kernel))
    (checkedLeaf 539319360 96 0x4264d203c6501a3460da4325d09c3c74e193a80c963690d9d3a610a13670e963670e972a60e1f4268e1c2e6cd1b3268ca03470d152e750193460d193e74d1a3664c9a3c7cca63684f9b3a54c163870e97326ce9d4678e1d387cf9f3e70f24386cd973e60e1c3880f99488cc9a4a78e1a3e65097387cd273664d233e7cc1b3c70d9e3a7cc1a4684c9c2c60ca03c70e1a32850a63e64da43474c98348cd1b365d0a54268e9a325cfa0 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 540105792 96 0x406cf1e306cc9b3a80ca0306cda4386cc1f3058e213a84d9a3c78e9e4a80e193860b1c4270c9d3660f193468d1a4678d2c3084d1d3670e9e2c80c1a2c7cd1d2e7cf98386cd1b306919f3e7ce173e5d01d3e78c97348cc204684e9a3864c19326cd9c4a74d1c4064b973c6ce9b3c70a1a427ce9b4260e1a367ce9f345d2a044858195068c95386101b326cc193c6ce9736a8da13a68ea33a74c173284d993464b1c3065018326d51c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 540892224 96 0x3074e1e3868e163864e9a4064b193864d953278c9e386cc223a80d9b3a80e1e4c6cc9c3278ea03074ca03454e9a306cc20305cd9b3a70e18366cd1a4480a9b2e74c18387111d3078d9634710973464b213a70d9b3870d173a68e17308d21e3474e9e2c70d1a32750223c68c9c4060d152c98fa54074a9e365cc9b3e68c9e3a80e9a4054c9a3e80d9a2a7cd1a3694da23a74e99367521c3268e173a98a983e74e953270da04094c18 (by decide) (by decide +kernel))
    (checkedLeaf 541678656 96 0x2c68c9b306cc1e3460e1e3460d993468e974074e1f3880fa0307509f3c6cca13c6cd9c3cacb993a5cf184068d1f3a7cc1c3a7cea53890e1f3878e1a3884e9c3670b9d4c68d183680f1a4a6cf9648792173c7cc9f3461018467921c3260d992c74f203880c1e326cd9b3a78ca3327529a305119e3278d973e70c983880d17326101f3264f1b347ce983260f193c64c1f3660d9a3ab0e19307cca03074d9d3e611a3367cc954460f1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 542465088 96 0x325cf193a6cd1b3e710983058f1a3c74e1a4468b9f3e810192c6cd97347cd9f4660d1d2e690983e68e1d488d1163c64e1d3478c20347cc9e3a74d183680c1b3284b983870d9c3270c9e3058f193a6501e2a78e202e5cda1387cf18447509f4271128365cd9c2e70d1c3864ca04a810194670d9c3870d9e3e7ce1c2e78d193264d1e3270c1a3864b1836611173478c953864d1e3a74e994278e1b3e710a2407cc984e98e1c3a6d222 (by decide) (by decide +kernel))
    (checkedLeaf 543251520 96 0x387d19c366d29b467cc1e386cd9a4a70b9b346d0193e6ce1b3474c9d4864e99345911a3060d1c4478d9e4069121306cf973070c994068e9c3e6cd9c5870b953270b9b4270ea03460f1a3864d992e6cf993660c21367cb223480b19308901a3a7ce9e386cc973874b1a4c78d1a3668fa03264e1a4069498349d39d3eace9d347cf1c406cc24466d1983464f9b3a711183878e9b486cc1d3670fa43070e9b3678d9c3a80d1e3268a17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 544037952 96 0x3270c992658e1d30851214074f9d2c68e163078ea23ea4e9e3a7cc1e3c80c9b4078e1a306cc1b367ce1b3298e9b4660e9a3874c9d4a64d9d3c74d9b3c7931c38690ac2e78c9e32853a13064ea53a64f1e3870d1b3e80ba2366511a3874d9a3868f9c4460ea03864f9e3864f193670c1b3470d9b306cd1c4458c9d348cd9e3478d173c70a974288f1c3870c1d3460d213884c183674ca0347cd1a406d0253e8d11c3888aa4367111a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 544824384 96 0x486921d38790183c78e1a3864d1c2c84e983674f9946794a134750193674e24746ceab3861217326cd1c4470e972e60e1e306cb973458b1d36753183875419467d21d366d3984468d183290d983a64f9c406919c3c6ce1a3674d9f3a98ca56484e993070c183480d1a3264c9e4478e994080b983a60d1b3860e153a80e163a7cf9c3660d1c385cf963c64b9d34a4d993268d973470f193084c183658ba13465521365ce1d3668e18 (by decide) (by decide +kernel))
    (checkedLeaf 545610816 96 0x466ce9a426529b3c70d9f3e64d1d2e68b9f3668d97388cd9e2c6cd9b3c8121a325ca9b3464d9a3a5ce9c6e74f9b3474da23078d1d386cd213a78da4327cba23868fa13a8d419365cc9834610183468e9b3268e1e3268c993864d9d367d09b3274d9c4274f1f3e8ce1d3a68d19347cc273284b9a3c7cf973a6521f5064c9a2e6ce183868d1e3c70f2b3a6931a3a5cea1308cb17346901b3674e1c3a70f993678d19307ce21426cd1b (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 546397248 96 0x2e74e1a4068d17369cc1a326cd18386cc9d3484b1c3074c99407522a386ce9c3074c183068ca52c60c1c3860d1734a0c9c347901f347cd9c3070e1c3094da23a6ce1c3e78da13c74c1a486101d3a74d96386d61a4078c9d3c6ce993464d9d3064c993070d1e4a7cc9b3c6cc1f6874e9c3c60d1e3a78f1a3c68d1a3280e173078f21345cc9b3874e1a4094e97347cf9b3474d213668f9c326101e3464f1c3a64f1a3c6d09d3674e23 (by decide) (by decide +kernel))
    (checkedLeaf 547183680 96 0x3278b9c308d11c3a60e1e306901d3078f9f3278d9c347911f4060e1e3e68d9a3461317347cd9c306cc1b3874da43c8109c3464d1b346ce1a3664f1c4674e212e68e193a74b983c68e18467cf20347cb99388501c4c78c1b3c60f173e68e193470d214e88e972e88da13684d193468e1b3c68e173288d983090d9c3260d193678e993468d1d3c70ca22c7501b487141c3a64f9a3e74e9a406ce9a387cc9e34811184a70e1c3494d20 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 547970112 96 0x3674e1d3a9d398325cd9b326ce9b3658d9c30790264060f1b3878ca0487cd96366cf21366111e4064d17328d21c4464d1a408cd9a2e64e973460e1954a0e23306919c427129c3681218346ce17309ce1d3a68b953870b9a2c74f2032591a24060d1c2c6cf9b3284f973668e192a6109a346cb9b3a88da73484d983670c9a3878c1b3064e9c3a6ce1f3074da13064f1a4670c9b2c70d9d3660e994074e9b2e80f1e4274e9d3288c1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 548756544 96 0x306ce9e4060ca0386cda6347ca9b307cb1a325cf9b38610283260e183e68f9c2e74c1b38753a24478f1e3474d9a3284ca03470d1d365cd9b4674b9a327cd972e68e19366cc1a3880c9e4068c953660f9a386d01c2c58d1c486d59a465cda0366139f3e70ea02e78e1b3c7511b307cf1a287ce1c3a58e9d3684f9f50654233870d9d4478f193a60c97367121b3460e1a407ce1f3680e9848a131d3c98e1e3e70c9b4278e9a347cc99 (by decide) (by decide +kernel))
    (checkedLeaf 549542976 96 0x366529d4065022308cb1d3670f953a74e1b346ce9b3870e1e4464f1d3a60f9e466ce1e3c61099346cd1b3e60e18327cc173868e1f2e5cf213278ea1387cb1e38610173670d992c84ba13c6d0993070e232c60d1c3e58e9c2c78e1a3a84ca03668d19386cf9b3c84e9f3260d193c60c9d3288d21346d1a32e64e1a44650193c6cd994264c9b3874d183464c274664d9a3270b993668a9c365cf993870e9b365cd1a3678e9d3860ea2 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 550329408 96 0x385cd19447cc213a68f184468c1b4070e173e84ca83264e9e30790ab2e7d020346cc223a610162e810182e7cc1b3c7cd1e368cc9e3664c1a465cf9a3064d163a64ca33865126546cf1a3068eab3878fa23868f1e345ce9b3674f1e367501d3a68d1e365909f2e7ca9a3860e963480c9c3668f193a74c193664e9a4458c1e3268f9e3860e173860b9c4e653173474e1a329cf1b3a5cea13468baa3680b1a366d69938a8d183470e18 (by decide) (by decide +kernel))
    (checkedLeaf 551115840 96 0x3e64d9b3e70da0346ce9b3290c1c3280d9d366d0162e64f1d3464e1a405cea94e7cc9b3a7ce1b4468c1c3c58e194858f1e3670e17427511b2e80d9d4070e1e4a6cd1d306101c387cc9b288d01f34592164a68f9c3274e1f34b0da52e74e19345cc1c325cc1e3464e1c3e60c9a387cc19366cf1a3274e213c80f213e60e9c4074f9e3e68b9a4888c1e3e60f1e3a60d1a3478ca03480d163a88ea33680d9f3470e9a3864e9b3274d18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 551902272 96 0x3a64d964074e18365cc203870f184294e1a34a4c193a6501a3c70b9c328ce1a3470d9a3080f1a367931e3088b9d3e60c1f3658b9d3e78d1f3460c9b326cf1f4e70f1a32a8c9d3658e9b3c70d1a2c80da33278c9d4268b993a6cc974060d9d3680b20486cf9c4060b9a3874c983268f9a3478d193260c9a3254f9e4288b9834712a13a6cf1b2e650a2307d0173880d993a698a12e70d1a3874b1e2e68d1c2e68d19347121e305cd19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 552688704 96 0x36691a23494c153078c213c80f195270e1d3064b9e5064fa0306cb224668c1a3c68d9b44a0e193e5cc1d3e64d1e3874ba53aa8c9a3074c1f3878e193058d223258e972c7901f3270d9d386109b3068b1b3e94d98385cca33a64b9c3064c9b3084c993e60e952eacf9d4e70c9d4e6d0172e70c1c3a74c9f3864b173874e983a790283878e213c70d193458c223864ca84c6901b3c70f9e3a7cd193868e993e58c1c4864c192e6ce1b (by decide) (by decide +kernel))
    (checkedLeaf 553475136 96 0x3a58d183c80d9c3098d1f386109c3260d9e407cd983a60e164058d193464d21326d01b3a58c9c3654a9d3450d9b348cc9d3c90d9c3e6ce18366109a2e70c1a3a6cd193c88d1d3854e9b3688c263c54c9c4c78f9e386909c3088b273680b983a61098386cb9d326cd18446541f3264b9b4a6cd983278d1d3070d1a32750973e88d183e7129d366caa42e70d963464d1a3478e9d3270f19346cb9a3454e9a4ea4e1c3860d174290c1c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 554261568 96 0x40792192e7991a34a4c973468f1e366d11d3868c1d3688c9c3260e982e7509b3268d17346ce1b38652154660b9a3674d1c3a7cd1e3478d222c64e9a3468c1b3270e193660e9d365ce174060ca43e70fa13488e222ca519c4868d1b4480e9f3064d1e3a58f1e3a7541e3a78d1d4e70ea03079b1a4268d993664c1b3684e18366cd9e426d199308cb9b346cf9e2a950193c68d973064d1a3a74d19426cb1f3c68e18346ce18365cb9b (by decide) (by decide +kernel))
    (checkedLeaf 555048000 96 0x3a6cc19426cca0447cf9b3874e993458d203068a9834711a32e8cb9a3c64d1f3860c9b4468d1a3c78f224268e193664e1e3670ba03690c9a3e74f1c367109e325ce9c3660c9e3470b984260e1d3e5ce19387ce1b3e74d1c3078e183670f193ea0b183278f1d3a68c213c7101e426cc1b38592183478e1b3680e183068d9d3854d99306ce9e3668c1b307cb1d3674f1f4068c1b3e90b993270f173078d223664c19325cf9a4070d1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 555834432 96 0x3670d9c346111a3c6d09b3260b9d3670d1f3a7cd1d3464c9c2e64d9b3a64f1d385d69d426cd9c3884d224660e1c3664e1a326cd172e74c1f3e68e9c3464db43274c193474f9e3c64e1d327d19b388909c2e6119d3874b1a34752193860e9a2e88c1b4a7ce9d3a98c25328cd1f3664d99388cb1c4074d9b3668e1a3070c153460d18407cc1a4e693983a54b993c60e97326cd9c3670da1306509a3280d214490e1f2e6cf192c6cf1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 556620864 96 0x3c710203668d9b3c5cfa33690e172e7ce1b489cf9a427901d36610153c64d1d3060f9c347cf193e64c1a3280b9d405ce9f3270ea13e7d51a36750194470fa03a70e9830614a43a78d193060e9d4a80f1a426d0993a6cf983e70c1c325ce96385ce1a306ce9e4664e2434713b03260e1c4c68c9b3474d1a446cda13258ea03a74d193e78e993c64b1a3070e194060e99387911e3474f17388cf963268e1a4870c9f3480f1b3e74e97 (by decide) (by decide +kernel))
    (checkedLeaf 557407296 96 0x3670c1f345cea03074d9b4e58b9b3260e1d306d31b2c54e183c78d9a366d1a63c58ba14870fa44280fa14c7cd183478d21386909c3464d1f3690fa232711973860f14327501c3470e1e3494d9b4064d1b305cc9d3078e993c68c993280c1b305cf99306cc1b306cfa13a5ce1a3e74e163284d1a3280c22306901a38750962a5d29e387cea6427119a3e6909a3860d9d30a0c992a84d9a2e74d9a5480f99486cf163868c183495623 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 558193728 96 0x345cb173e74c243660d193a611a0409521c3464d203060f98349cf9c3474f173870c9b3264c283260d994070d9d407cd1736653183e60e1c4688d1d3064d993c74c9b3860fa3425cc1d30a0e9a368cf192e64a9f347cd193a68d9e2a7551b2e6119d3670e9a3664f1a3278d993a6ce183e88d183a690233264e18306919e4a74d253664f203464e1e3274a9b3484d205090e1d3e64d21346ce2a326111a2e6931a3660b9f5270b26 (by decide) (by decide +kernel))
    (checkedLeaf 558980160 96 0x386ce9f4a74e993e5cd1a3480c1a3660e1d3870c9b3274c9e3870da03a80c983468d98307919e3c90c973480ca23a68f9e368121a3868c1b4c7cf18306d21c3268d1c38590992a7cf1a3260e1b3e651a2427cf9d4684f1e309cca24078d9a487cc9c4474e1b4664e9a3e7101f2e78c1f385d0284080f96346cc9c3458f9e346cd9d3260d9b406cea1386d59f3c5d01e3e78d982c78c9d3c751233e7cd1b3e7d39f486121d3070ca3 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 559766592 96 0x3a88fa33870b193e5cc1e3668d9d3c596174c5cd1d3478f1f3a64b1c3268d98386901a2c88c9d3a5cea0466509b3670d1b386ce154078e983264f22366cc1a4074c983a70f1c3670fa13c68d9f4874f1c2e7cf1b4460c1e4e7cb1d466d11c3260e983068c1b4c654a03464c9d309cc9a3870e1c3a64e9a325cd943e6cb1e30a8c9f3c68b1e4c7ce163e9ce1c4664e22366919f3478d1b347d0272e60d9b2e691173a6cc193270d1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 560553024 96 0x3460d9c466ce1e3a910183c75019409901b3c6ce1f3678e9c3088d9f3274e95405cea03e90d183a68e17446ce1d426101e386cd9b4074c9c388d51a3a7cf293868f9b3c70e9a386ce153c60c963868d97506cf1f3258f1d3e60e9a3a68ea3387cc9b3a74ba33c80d17487101c2ca8b9d3c68ea93884d1b365cc9d305cd9940790a43c6d1183c71499305cc983068b213488d98326501e3c80d183a78c9930690224e60e203470f9c (by decide) (by decide +kernel))
    (checkedLeaf 561339456 96 0x2e84b1a427ce9a4078e25388169b3e64d9e3068d1c4068a973264d9f3c6ce1b3a6d1183a74b99366cd20346cd97326cd193468f9c346cd163a94e99386501b366cca8407cd993a58f263c7ce9d3864b9b3878d1934613a03464d1f3270d9c3274c1c3660d1f3a84d1c3884d9b4478e9a3c58d21348d41d3678f203c5ce1c388cc9f2c5d0a13c691983c68d9f447111e3460c20386d19b3e74d9c3e6cf9b3060e1d3c60f9e385541c (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 562125888 96 0x3868b9b3864c983264b9c4470d9c3a70f193e68f9e3878e99387101a447d39d3664c9a3670d973c70e1c4270b9a2e553183a70c1c3470e9a3070c983c78d9d4280e243668f1c4878e1d3264e202e9509a2e6cfa62e74d974e5d09a3a90b1b327ce98327cd983e68d9a3674d1b3c510a03a7109d426ce1a346cd963c68d1e348101c3070d194890d9d4474f213660d9d3660e1d5270e1a367cc1d3468d1b3668d9b3e78ba13860d9a (by decide) (by decide +kernel))
    (checkedLeaf 562912320 96 0x4264d193c7911e3260b9f3468e183a60d994284b983a64d9c4c80f9a3e68e19367ce9e3e6cfaf3a80e1a446cc9c2c60d9c3270e1d3e65098366d11b3678e1a3e68d222e5cb9b3074f21366cd9a3070d1c3a592263a6cca23480d1b3278d9c2e78c1a345931c3a752203e60c9d309101d3c68b9a3a68c9a345d01c4268b2136b8d202c94e203074f1f3868e993068f9a4068e153868f944468b9c3870e97386cd1d2e6cf994c60e9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 563698752 96 0x3c5cd213068d204464d19445d022326cf9b3864e9a4464e1c3679617346531f2e90f1f4668d193488d1a3c58f1c3068f9a3868e1a3464d1d42751952e7901a4e78e1c365cf1a387ce1b4070d183e64d1a3270c9c3064c254c60d1c3a84ba13674e1b36652993264c9e2e7ce1e3688d203664c953a78e983064a9f3c6cd1c3260d1c3478f1c5070e9b2e60c992e78f162e6901a3264e193e5cc1b307111f345ce1c306511d2c7cd98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 564485184 96 0x3660d9f3078e99587cd9b3868c993890ba13680f192e694983468c9d3278b20345cd963e60e1e3258e993a6d2203868d9c4a60e1e3465399406cf1e3a6cf154c7ce9c446cb975a9949f3468e964664d9a3078e1e3874d9e4268ca13278c9c3a7cf21386cf9a3a74e1c3c68ca23c60b9a326cd97325cc1d326521d3c64e993468c1b3684f19346cb9b3c70f9b3a6d19d2870ba04080e982e68e1a2c58f1c327d09b3a68dae366cc97 (by decide) (by decide +kernel))
    (checkedLeaf 565271616 96 0x4660e222e60c9e3a8ce1d3464d9a34713193c6ce1b3658e293e68e195270d1d347d1193c7901a2c5cf974e60c193a712993e5cc993678d1e5c84c1c427cc9f4068c973e60c17345cf1b3070f1c485d31a3670f993c80c1d3274c9c3864da0306d11c368cc182c78c983474c953864e9a3c60d9d4280da53260f9a3a74b9c3068e9f3c60e9f2e8901a4680ca04664b973270e1f3a6141c345cd1e2e5ce1b36692a53c58c20566141b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 566058048 96 0x366ce1c3468d9b347d1a15270e9a3c8cd16386519a2e7ce983874d1b34810193e68e18367cd18347cc1e4078b9a3a7cb9c3865017367121b3a78d153a64d993c60ca13668d9c2c68d9b349901e6880d9f3880b9a3470d9c3a78a1c366ce99406911e3e6cf1c3880e194260b9b3c64f993a60b993660e183c6cea03a68c1b3860f98346cb1a3878ba02e80f98327ce9f3e590a13c78e9c347cc9a3a88d203668fa03a8d1a03c68c1a (by decide) (by decide +kernel))
    (checkedLeaf 566844480 96 0x3078e1e3a6ca9c4068d983874b1c4468d264088d193a74c993671017345cf993464d9c387911c3a80d993064e9e366ce9b3660d1b3090c233270d22327ce9a3478d1a3664c1b3e6cda6368cd9f4270e9b3478ca23864f183a74d9a3c68e1d3c6d31d3888e17347cf9d38750193a8cd1d3a6509e3268c99488cb942c68c163c68e982e693a43868c973474e9a3478c1e3680b9b4884d194074e1a4c64ca23670c1c3a5cc1c306ce20 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 567630912 96 0x2e84c1f3264e9f3e78d992e5cd9b3a9511f3064ea23270f203a58d97388101e3468e1b3a68d1f328cc9c3a5cba53a7101e4874d1b325cf983088e9a3a60e1b2e6121a3074c1b4674d9b3e74c9b3674e9a3a60c182a6509c4068b98387cc193260e1b3264d9b4880e1a306cc163870ba12a651233e80ca4326cd1c3064d1d36591153864b9d4480c9a3c84ca24460d184078d1a466121b3a711172ca0f1b4a74e993878d1c3068d99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 568417344 96 0x3478f183c64d1a3458d164870d202e94f973e74d99305911a4c60f9c3874e194068e1a3c68d1f306cca03878dab4a68c99366cc993674f1d3e6cd1b3a78d25386cf1b387901d3078b9d3488c9e4680d98367919c3274f993e8509f328101f3858e9b3c6119c386509d4074d9c4e70f99367cc183860d193a652973268c984670f954670b9c3480f9b327ce9e387919d3c64c1a3a70e963c90b9b3a5d2983658f233074c953484f9a (by decide) (by decide +kernel))
    (checkedLeaf 569203776 96 0x3294d22369cd964090d1b306cd9a3668e18366d01c3064d1d3e78c233678e984280f1a3064e1a368101c3c6109f2e90d9e3478c173068ea33a70b1f3a58da4327cd203674c98386cd1b3878ea03a58e975268e9a3e74b9c367919c365501b4864f984258b173664b9f3674e993664d17305cf9a3a8509a3c88a9b3064b9e2e6d2973688e9a306cba13068c9d3468f1a4290b193c80e983478ca1466d5a56270e183c60f183e60b9c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 569990208 96 0x3265023346ce963270e9d4068d1e3490e1e465d11b3870d964464c183a712a0446d31e4264e9b427172a3078d974c70e993e64e1b4680e1e3868e1a3478b993a7cc1e3264b9e3670f9e3c64c1c345d01c486121f3264f9d3270d19385cf1b3460f203a74e9b367ce153a74b9f2a74e1a3464f9c466929a3a64f9a34594a22e60d1d4664d9b3a60c1d346ce1c3274d183264f9c3a80e9a446cf1a3a68e1e3460f193068ea63690c9e (by decide) (by decide +kernel))
    (checkedLeaf 570776640 96 0x326d01642850982e7cf192c79018346cf9c30710193c74f1f3460e193668d1b345cb183068d9f3c68e9c3e6cc983454d1b3a5ce9d4474c9f3c68f994478c193670f9e3454e9b366cd9b3a651a14670e1c2e7cf9a2c8cc162e74c183288f9f3264d1b365cc99365cd182e7cd183668ca15a70b253450ba33864c1b407ce1c4264c1c307111b386d21b4668d193c60ca03860e172e6d61f4e64b993660e993684c9e3ea0da2386cf9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 571563072 96 0x4260e9e3a84f9632791193c78f162874d212ea4d223068ea03468d9f44bcd1a347d09a3878d183a6d0a04068e9b407ce1f3a5cb1c3678d213468d1f3868f9a3458d9a3c7d1183670d1c3c70e1c3490f992c7929c4088d1d3674e193c650162e6901a3868c98426cb263c6ce98387519d3470c9c3864c1a3e5cc9c3474c1a385ce9b3678c983068d174464e1f3c74e202c68d984864ea432991993274e193884f303468c183a6509e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 572349504 96 0x3060f9a3a5cd263668e1d3268d19346cea23870d192c68ca13a68ea03c68f1c3274c182e6d09e32710193870b183878ea14464b96348501a3c890994270f1a3458e213a8931c3670c1e466ce20485cfa03a6cd183e6cc9d3a7911d4078c1a3c6101e3888f9c326cf9f366ca9d368961e3094c23386cd1738910183460e1e3874e99366519a2e70e1d4064c1d3265299345cd9b3278ba23260d1a3468e9f405cc1d4670f1d347cf97 (by decide) (by decide +kernel))
    (checkedLeaf 573135936 96 0x367101c3a7cd183064d203c650204874f1c3e70f1d386919a386cf1b4470d963068c9a3e6cd9a3860c9e3e85098366109c465d220408511c3e68ea12e68c9a3068d9b345cf9b3274e9a38852993a6cd1a3860ca33e6cc9f347cc9d4864b9d3c60c993a60c9a3279019366cd9c3674f1d365cd9b365cd9e305d4174474c1a3a70b9b3068ba13a78b98368d09a3c80e9a38a0c9d3a68e9a306cd193670e1e3680d9b30651a72e64f19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 573922368 96 0x346cf1c38750a1387531b366d21c3a78c1c2c64f173c68b9a3a60b1a346cd194258e1d3a6d01a3274c983864d1c366d11c3688d98466cf192e750184074c9d2c74c203068e9f3c74c99347cf973a78c234c78f1a3e6cc9934691a1328529b3e70ca44074ca43a68e9a3284d9b3664d9c3475499326cf9a3460f1a3470e1b3060c98386d1203e713973070d9732551164068e9f3684f1a327ce9d3a6cc9d2e70d1d366cda5346cc9a (by decide) (by decide +kernel))
    (checkedLeaf 574708800 96 0x3864f9e2a78d1d4668e993484d19386cd193898f183c78e993858d223a70d983668d233a6cc9d3684b9a4874d1f3068e9d3c84c973270d283058e9e2c6cf173660ca6427cb1b2e60f1e3668c1b365911f3064e9a3664c193660f1a3a60f172c5cca0348911f3080d213a58c1e3868e1b3e8cf213c6ce9a3660c1a3488d9f3c64d9a2e54d9b3c6ca9a3484d182e64d994078ea03e71017366cc9a307cf174664f1a3470c1c3471399 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 575495232 96 0x4278d183074c9f3864c993a9ce9a3880c9d2c68d1f448d1953c5cc9f3e70ea23080f1a3a60e263054f203670c1a3c6cf1a366cc973e68c1b3464e9d347ce1a3078d1b2e7ce9d4e6ce9b4660f1d346cda22a64e262e6909b3270c9b385cd173a6cd9d3a60c1c3c78f1d2e58e9a3a8cf184268ea0407101f3e74c99348cc9f386ce224874f1c2e68f1a3e6d09a3a6cd994274e1d3894e1c3264e18348cd9f327d0194e68da1366ce1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 576281664 96 0x40991972c5cb973a90b9b406d09c3c68d9b3e74fa44454fa33068d193064c9936c8e9c3c8cc1830913973270d233a84ba72a84e9b2a7cc9a3864e9a3868b953e6cf98365cc1b3a98f1f3468d9838653193268e952c64c222878c192e750a82e6911d3a68c9c4674c9d3a6d0183a68d9b3864e183a60d9c3c6501b3a60f1c326cc163860e9834690a03868e184a80c9c2a7cd1a326519c3e88f1b3480d1f2c60e9b3c9501b2e64e1c (by decide) (by decide +kernel))
    (checkedLeaf 577068096 96 0x3070d9b3870b9e4074d9a3688d9d4268ea43270c99405d29a3a64f1d409cf1a345d39c3860ca0385cd1932695a35488b9b3074d193078e9e4a88ba23a68f1b3674e18366cb1c3278f263a68b1b2c70d193470e9f346121b4280c20467cb1f425cf192e60b1e5878e1b4058c9c2e6d1283854e18426cda03688e1a3270ea03e80d1e3e68c2142611a03c85021386cf1e3064f1a3269098466d0183668f97346cda13874c9a346951a (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 577854528 96 0x2c80e1f346cb9a3470d9d3a60f1d306cd98326ce194264d1d3868d9a3c74e9942b4d23426cf9e4480f1f3c70c973a70c9f3c68e1e3860b993e60e983268c1f44810233674b982c88e973279017367ce213a70e1e3e70e1c3264f1a3a78f9a4c74c9d3a84e1c3e78f184868d994050ca8307cf1b3e64d173470f973e68e99366cd99366cd1c366501d4e74e1e34910213470c96326cc9c3258c9a3464c9d3a74c9f325919b5068f1a (by decide) (by decide +kernel))
    (checkedLeaf 578640960 96 0x2a78b9c346119c3a68da14090e992c68f1e386cd1b326d21c2c68b9b2c68c203468b9c3a68c97526ce193884b983264f992e64ea23a8121f3c80c1b307519e3278f98388cc1a3a68d9c38691952e70c9e347cb23325d12a3668d9e3078f1d3a70e243670e193470f1f3c8cd1c2c68d233464d983674c9a2a60d193a68c993a58c9d3864d963064e193c70e9b2e6ce992e6d018306d1a6387cf1b3080f16346cc9c3c6ce233c90f17 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 579427392 96 0x3a78c173068ca63880e1d3868f9c4470ea53c98e9a406ce1936752993e8ce983681198385cd20346cb9b4075197387cd1d388ce1f346d2183278f1c326cd1b387d29b4274c153864f17326d19b3674e9b326cc233e68ca03858f1d3e84c9c3474f203a6ce193664e212c74e97345cb183a90c16468cd1d3870b983e70e9b3084da2307ce233a5cf1c369cdaa3aa8e1f406cc1c466909a4060d963270d243664c9a2c68f9b3268ea4 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 580213824 96 0x2c94fa23a7cf9f3674e993878ea34078d9b3870d1c4088f9a36690993478f1b448501a4068e1a307d31632993194c84f193860f973c60d1c346cf983c80f994060e9f30710193464e9d3470ca14460c222c6d01c4468f1e4084da23a6911d4878d263884e9f366519d2c74d9c4080b173a70f233c6939e386d49a2c64d1d3460d19486cd9e2e7cb1a3870da72e68d1b347cd20346cf9d3078d1c345cd9b3870c9e3c78e9d3a5cb9f (by decide) (by decide +kernel))
    (checkedLeaf 581000256 96 0x568111c547909c2e88d20346cd9c4a98e1a3a70ea03680d994264c1f3668f9a3870d9f3a78d1b3668f9d4664fa23280ba03a611182e64c9c387501b609cc9c366919b2c5d19a2e60e1b429101b4e5d1983a6101c3459020365ce963c6cc1e3860f983060e984078c9f4054c9b4068f96386cd2d306ce983c5571b3870b9d368511a345cd9f465cb983258d1f2e78d19465901e3a70e184668f9b3464ca13884b1b2e78ca03c60b19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 581786688 96 0x3e7121d3a74b183c7111b3664d9e4278e973898d1c3664e223660c1d326cc1f4064d9d3c74f1f3260d983670e1a3864e973474f1e3860d9f328109e4268d9a3474ea33e58f9f425cf1d3060f17387539b3678e973874b2238c8d993070d9d4068d9b385ca973274b9e328cda03660f9c3664c2644950214060b9e4280d18366911b3a691193e70f174c68e1e3a70e963274e1c3474c1f386cc224678aa73494d1e3684e1a3a64e98 (by decide) (by decide +kernel))
    (checkedLeaf 582573120 96 0x407d01a3484f1a3e68c98385ce1c3870d9f3e6ce9d2c60d1a3070d1d328ce9b3a74da63c6cea45678e173470d1e3068e9b3a6cca23464e15426109d3258d1d3c70e193e70f163674a974084e993670da23270e9e3678d19386cb9a3470da33c54e23426cf98306ce9c2c7cea33e80c1e3670e1a386d1203870e98407cc2c2e64b962e8509c3c6cc9e387ce1a4468ba73264e1d3e74f18325d79b3668b233e70f9f3290d9a3e60e9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 583359552 96 0x4664e1b3e7cc183864b1b2e651223864ea42e6cd963e8509c3678e183c78d1b3868f1e4a68c193e68d1c3478b9f3284d1e2e6cd9c3868f9934790963670d983c78e194c68b983870c9f3868e1a3c5d1a62e94d213a6ca9a348cc983e68d283a6cc18345cd1f3460e273070b1d3268e974468f1f366cf19365ce9c3060c9e3c7cc9b3e6509d3068e973c68d184a74c1e3268c173884d993a6cc223664b203264d9d3080d1a3c71017 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 584145984 96 0x3254da03670e9938b0c9e2e5d31c3854e183668b9f34690193468fa3406cd1b36811a73668e16507cd163a80d1a3070b9f3c68fa13878f98366d09a2e68e29446931a2e6cd983674d2f326cd9a3298ca1466d69c367101e5060f1a4c80d963a78e1b3c690a03a64d1c468cd20327d0962e6cd1a3264d9a347cc193c6cf973a6511a3a60c1d2e60e18306ce9830750983c88c1f3c68d163a8111d3474ea5487cd175284e193070c25 (by decide) (by decide +kernel))
    (checkedLeaf 584932416 96 0x3e7cd1d3e70d993a70e1d3870f993458c1b307cb1b3e6cd9a327cb263670ca0346cd9a3075217327101c346ce1b4270d973488e1b3268e9b3080e173c90ba03460c98449cd9c3474e9d3a70b9a3890f21366cc1b2c6101c3068d9a4070f9c3664f9b3e84e153070d1c345cb9a3668d1d3874d9f3a74b9c388501a3a88d9e3c70f1b4278d1f3660b1f3a68f9c307909c3658d183478e98346119b3268f204094f24386cf9c3e58c1c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 585718848 96 0x3e9ce993e6d01d3264c97346959b4c64da13c6521a3290c9b3068d9c367cf1f3670e183870d1b3098bac3084c9f4668e1e3a68e983a6cc9e327d29a3075097348511d3478d9d3e5cc194c64e994a650a33874d1e4c74e184060e9e3c7141e3871123326cf9c4870e1c3c78ea13670e9a3e54d9e4470c9a3268c1f307cb993e64f993269699427cc1a3c54da42e68e1a2e7cd9c3a84d9f4084b1f3668ba130691203070c1e4494b1e (by decide) (by decide +kernel))
    (checkedLeaf 586505280 96 0x3c60e1e3e64ea24478b98366d19a307919c3e68e1a3068e1a307cd173e70c9d3874d183684d1a3a88f1c3664da03270c283868c1b3c68f974274c9c3470f1e329cc9b3c7cd9c326ce1a2e70d9a369ce9d326ce9f366d123405d0213484e2132711183668d9d386cb984a84f1c2e6cf193878d1b4460e1e3664d1c366cf1a4a90f1e3a58c9d486cc9a385cd192e70c193e6521a4480e1d346d01934650172e5d09c38591203888c99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 587291712 96 0x5c74f19365cf1832611193864d1f3278d1b5064d9a486cf982ea8d1e447cd1e368cc993a70d9a3c8511b3878c9c3260c1d385ce984478d1a328cb1e3e64e9f3070f993464b9e3474e993c5509a2e64ba43a98f203668c1c2e64d9d3288d20365cd1c3a653984078d1b3468c20346501c367ce96365cd1e3c74f9a2a68d9c3c84c9d486cd1c3aa8c1b4068d253480fa03064f9a3a60c9b3660d1a326ce16368cc9a328101b3a5cd19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 588078144 96 0x366d01c3660da43864da13664b9e3664b1c3664d1a387cea23474c193898c983474d17365d23a2e5cd185670f233c74d9a4274d983674b182e64d223664c1c3478d204488b983070d1738651a03670e9a3a64b993068f9b36711994460c1e307101d366501f466cf163474c193474e1d36690183a68d973c74f993a611173874d23387101a426931b3c70e973660d1c3260d9c3460f18469cc193478c99326d01e408911b3c84d1a (by decide) (by decide +kernel))
    (checkedLeaf 588864576 96 0x3270d1d347d01b3e7cd1b3070e193484b9b4c80c963268d213a60ca33450d1a3e6ce1f38590282e6cd1c2e5cc1a3464c164878b993468d163490e173070c9f387151d3e60e9a3858ba33e692194a64f9a3484e1c3468d1b3c68e164668e993074f183480e9b3860da5427551d3868d9a3470c983280d9a386911b3e60b1d4264c9d3880d203268c165e61097466d71a3474c9a3654ba33474d992e6cf9a2e710a13a68ca13e58fa2 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 589651008 96 0x366d21c3878c993c7cd173668d9b2e94b1a387cd1c3a60c1f30710213c64f1c366cb9b366cb18446531b3268d9a346531c3080c9b3294d9c3068e9d346d4a03264fa03c60d984064f1f4290a9d4e74da05660d172c58c9a3a78d1c3674b9e305cc9d4070f9c3474e194a94d1d3668f213668f9c426d0203484fa63a9101e3460f9c48650983a78c9d3074e993890d9b3278fa14a64f203a8d19a3660b1e3268e1a30715223258e19 (by decide) (by decide +kernel))
    (checkedLeaf 590437440 96 0x3474e9e3c88ea33874b16386501a366cb1d2c7cb984458c182c70d174268c9a3868d1a30614202e74c9c3260f193470c9b3a74e1a367cc193664d964a74b1b386d2183a64e16565ce173c68d9b3070c972e5cda03a64da14470e173e5cc192c84c9b3860d1c3878c1e3674b203060c183a78e9c346111c388911a486ce203274c99325cd9d386ce993e7cc97486cd1b406cf9c3a74f1d3068e99307d523308101a2c65099347111b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 591223872 96 0x326ce9f526cea94088c1e4894d173678f1c3864c163e70f95386181b3e74d1a3660c993488d98327cd982e8d197386509a3a74e1d406509d326d01b3678c1a2e78e9d3488e963268d203a74e19347cd1a3a70f9b3a60d9d3e7cf9b3a8909a386ce9e3664f973890d9b3664d1e3e68e1a386ce9a347cc182c78d1d3a74f9e3874c183c8501f6674d1a36691173064a9a307cc9e366cd982e7cf943e74e9f3a81398407911d3a5ce18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 592010304 96 0x3654ea53668e1f4e6d4973a88e9c3e950193e70a973474fa438b4c9d3a651a33a6509a34810a4325cc1d3c891a53e64f1f3e70d194888c1a3a68ca03080e9c3658e9d3664c1a40a8e184278b9b3271120308ce9d3278c9e3a7cc9a366cd9c586cea33264c9a347cd1a3668e1d3474c9a3e6ce1e2e88d9c326cf9c2e64f193c70ca23460da2327cd9e326cd9f2884f9d3e750a93258f173664da03ca0d1e2e74f984a5d09c3c78c97 (by decide) (by decide +kernel))
    (checkedLeaf 592796736 96 0x2e80f9d3470f1d4268b983664e993680f1a3474c19365cf9b3c8502b3870b993a64c19427cda1307cd1a2e5cf1c3078d983c64d9c3878e1b3a70d19308119a366cf2966a8b213668f9d4080ca0326cc9c2c70d234278c9c365cda22e7cc1e3658c9b306cc973080d1e32b0c9e2e80f9b3074b19388cc9b406d01a2e7cd234264ea03864d17387cd9d3c7111b3e70e9c4a80e1c346cd9a3a84f17347cd973464e9c3268ca1386cb9a (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 593583168 96 0x3674e163070ba24084c99386cb9c3268d1d3c64c9b3e60c97366ce1b365cd1b386cf9d3468c1e38711223458c992e60d993e5ce9e30acf1a3460f15347101f368ce1e3c60e9b4084f22406119930691183460fa53268c9b3a70da13490c983078c9b2c60e1d347cc9f3460e1c4268d1c3a5cd983878f1d34691973464e1d3658d9b3a60c173a70e1d4660c992e6501c3270d1d3658c97526521c42a0e994270c9a3e64d1c3660e9c (by decide) (by decide +kernel))
    (checkedLeaf 594369600 96 0x306cfa1387519c447101d405d0993270c1d3e88e9f427cc1f4c78fac3e64e183e64f1a3480d1b3a90f9e3068f1e406511a3880e1b2e9ce983678c9a386d11b4474e1838751173868da23864b1b3c94c9e3a7101e366ce19389ce98406cf1a366931932710a03864a9b3468b9c3680e1b4a64e9a36a0c9d3674d1d385d1a44478d1a3854b9b3668d953ea0daa3c80a992e7cf1e327d49a3a8d1993264e204c750a72c5911c3a78d1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 595156032 96 0x2e7cda23088e1a3a5cf1b3284f1b3c64e1c448571d3464e1b387101e286cd9a3c70e1e3090d983e7131c2c80e1c3858d17366cd9d386cd9c3a58c1c3c5911f3c6ce1c3478c974464d9c3a58e9f445cd9d3270da54e60e1b3074c1b4ea0f9e2e712194058c1d407cd24346129a3260c9e3468e1c2c78d99386ce1d40650243c78e983864e9c4274c1d3064d1c4270d9b2c6cc1e2e6901a386ce1c4270f1d3c594972e64d1e4e6519d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 595942464 96 0x4060f1f306d09c387541d365ce1e3084c9b4a68d223678f9a3a70e193c64c97306ce9f3684c183a6cca0385d1243a70d993668c99386501b3a6d0173a88f183679319325ce1d3278b194484f184070b1d3064ca43a60d9e3a60e9c4a74a1e42511973664c1d38794ad3e6d09a306cf1d366529b3884f9c409109a448d01a2e60f1e3e8cf1c2c78d1836b0da03080d9a4288d1e3278e223c7ce20308d09b4070f193468e99367119f (by decide) (by decide +kernel))
    (checkedLeaf 596728896 96 0x3464b163664b983284d1c4464d1f3c90c193460b9f408cb9b3e64c9e3064d973874d1e3874b983864f183e6d39a3e7ce183664e98386909e2c78b1d3a68d1c3080c9a4264d1a3c64e172a80d9d36790993474e1a38652973874f9c4674e9c305d11b3c6909f4258e1b3674c9b3a88ba03e68c993260e1e446ce223874ea13a7551a32650a03460e9d387cf9e305d0195270da23074da23090f9b3494f9f3074c9c4e54e1f3884e22 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 597515328 96 0x408519c3074d183268d974060d9c2c7ce17426cd1b3e64d1a3c90e1f346109a3a68d1938612183690c1f3070b1d407cd153a88f9e3464d1d3678c9a407cc193470e283c60c9d3864b9f367131a387501e3c60d1c3074b1c2eb0e173064c983464ca42e7cc1c306cc9f4068c1e4e78e19347d01c3e80e9e2e64b9c3c70d9b346101e36a4e99366101c3890ba03070d9a326509a406cf9c4268c973c8901a326cc9a38713993a88c19 (by decide) (by decide +kernel))
    (checkedLeaf 598301760 96 0x3480d163478e982e64d183494d9b3674d1b34690a23a90c9a3460f1c527cca33e58e1d4458e1c3264d9e3a6109f4c58a9d3e7509b3a64c964688d1b406ce1f4060d182e78d963270e9b3654e983478d1f4e80d9e3c60b193460f9a3478e1b3a78d1642750993a80f1a4064c1f3a80c1b3c78c9d36650183668d9b3878ca04a80c1f3060f9e3260d19425d024385531d3261399368d01c3c74c1d3658c22387cda23460f993aacd1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 599088192 96 0x34a8e183460b9d3270d1f3c78e964064f19386119b3680c1d2a7cd9c3484d9b3874f173068e184064da04278b9a3464d982c8cc9c3478ea73474f193268f9f385cba32e88da3446cb99328519b4064d22346cf9c3a78c9b2e74c9d3e99197407cc213e6cda43460e9c3c64c9d6e74c1b2e58c9b3660e193e68d1d4860b962e84f1b366521e3c6cd9a3e7cf27426d11d3478c213c88f9f3674e1d367129f387cb24387919b365d09c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 599874624 96 0x467cdad346cb9f3c84ea03470d964264c21366cd9c3464c1b467cd9b3258c1a2e74d1a4a60c252e7cf9d4c5ce1e3a68e9e2e58e9a36651a23480d183064ca02c7d71a3480d1f3270e9b3068f953c70c214068e18307131b2e68e1e3a5ce9c3c6cc9b3068c183c80da04c78c984468b9d407cd1c306ce1d3664c1e3464d984860f9c346cd192e5cfa02e7911d3a78e1a3469116387d01838654273e890993884fa03860f193c60e1a (by decide) (by decide +kernel))
    (checkedLeaf 600661056 96 0x2e9519b3a6cc17307101c32890234e58e993c70b1f3870c1c348501c3260da6386ce183060c233685497387cd203094fa33480f1b3a6939d3e54e9d2e5cc9c3270fa1387ce1f4278e9e3874e9b305921b405ce1e366109c3280d994260d1d3468f194688f1f3a6cd1e426501e2c752993088c9f328101f3c80f993a5cd1f327d2164054d9a3c60d9a3069da23275018425cfa134610273478aa03e60e203864e193664c17426cfa4 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 601447488 96 0x4c6ce1b367cc153c7cd9a3464d1a4c7929d3c64f9b467cc9b2e70e1a3e84d99406cda23e70fa03c84d963270da03858b164a6cf9d4464f9c3c64fab3278d9b3c6cc173464ca83c84e1a4270c1d4460d164e7131c3278ea32e58ca43e60c9b2e8cd193660f1d4254da13684d203284f1c3664f1d3c70c953e74d9b3a6cd9c327ce993c7101a308109d3a5ce193c64c994e5ce213e751a432a0e174070e1c3060fa03c80c1e3a74b96 (by decide) (by decide +kernel))
    (checkedLeaf 602233920 96 0x3288e9c3090e9e4074ea34454d173a78b1b3c64e1c38590a14074c98345cf27307101a3264b99345cd9d3e8cc1b3674f973a7d19a3650da03c68e972e58d203670f9a3858e9642850193468a9b3e70e9a3aa0d9b2e6cc193068c1f3e60b173474b193a6511d3274d1a3670d1a3268b9d366cda8305ce974080e19306d01c3a70d99345cc19365cc193070e19406ce99365cc9b3280d9a3c6d1994468d1b5060d9a3468c9b366901a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 603020352 96 0x3c64d223a6d0203854c1d3278c973c78e1c3e70e994664e1a346cea53068d993870d1f3a6cd9c46a0f253a5cd963e64c9d4070e18587d0184664e1a3670c9f3674b1a4078ea03e70d9c3874c1d4a5cd9b3660c983a80d9f2e650233e68e183678e1c4078c9a3478d9d3e7cb99585d29b3a68d9a347ce9b2a74c9f2a70c9c3260d15368cd1e3a68d1c366529d4268e184260e193864d1b4674d994458c1d3278e992c64e9c3660e1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 603806784 96 0x3e68fa24264e964260e1d4074d194674da1385cd18366cf9b4060e183a60ea2406ce264874d9c3290d1d3a64d194064c964460d974860da23680c1c387cd963664ea22e78ba03894da2408ce1d3084e19326ce1d3678d9d4074e263670b9f386cd993684e233074d973498d213078e9b3871022306ce163c60e213868f23429d1183a590213274e9f3c60ca42e60f19346ce9d2c84d993a64fa22e74d1f4480d223e74e9a3668d1f (by decide) (by decide +kernel))
    (checkedLeaf 604593216 96 0x2a5cc98348cc9d3e68d1b3864d163074e19347cc1e44610a23e78d9c3068e19386cd1b2a64e1b3064f1d3268f9c3268b973470c1a326cc9a3a64c1c2e64d9f388cb973e5d09c3868e223278c9b3284e1d348d31a327129f3064b213c7d01e347511c5094f9f365d19f4460c9a3ca55983478f9b3a84d9c405d0183a84c99346ce184070e993a74d1b347cf213270a1a3688c9d3e7501b3a64f1e3c7ce1d385cf9e3a68d1d3260d19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 605379648 96 0x3864d1e427cd9b3660d9b3874e9f3868c1c2e74f1b3484d9b325ce1d346ce9b327cf9d388cc9f2a58c9a2e657183878a193a6d11d3078d203084e17386cd203e6cd203e68c1a386909f5274d99427ce183670d9d3e60b9c3a8511c3a6cb1f327109b4e74b993870e9a346d01c3864d223260c1f2e70c1b3a64e9b407ce9f3a78e1e2e60c9b3e68c9a4668b1a566cd233860d9834a4b9b346d0a3366919e386ce9f367cb9b365cc1b (by decide) (by decide +kernel))
    (checkedLeaf 606166080 96 0x3a7cd9d34750193858e1c3870f174e7cb994080a9d387501d2e74d193a60d973e70e98306cf9a347501e3c6cd1b465d0283880e9c2e6ce9d3078c993674d19327119a3668f1b3464e993c5cc153464d1b3a70ea54084d9d5268f183878c9b4080d163268c203070d1b3a6ce992e78f9c3674c1e3670c98365ce983a7511a3c7101a366ce9a3a58c984c80c1e426111a3668f273888e203e6501e3258d1d3e70ca73c84e2036b0fa1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 606952512 96 0x4460e183068f173a7cb1a32751183680e2332710193264d993280f993478f1a366131b326cc193884c174264e9c3474c21326929c3a68d992e691973668e223264b953e7cf1b2c70e1c366cd1b3068c9f3675199347cc9e3a90d1b3a70f963480f975260d98427ce193684e1d365cd9c3c64e9f4a6d11b4078c9c3080c98326ce1d2c64e9f407cc1736acf1d3e74d983c8111a2e7cd1b3074e1d3e6d0193260c202c8cd9e3460e9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 607738944 96 0x2e6cd1e465cf9b3484f18466911d406cb18346111f3288d1c308139b3688c9b4870d194470f9a3e58d1d386ce97345ce9a4068fa13670d1c4268c9c426cf984c5d1192e6ce22425d11d3a7541c3660f163c5cd1a4c84f1c446109a3e7931b326ce1b346d1193478c993a74d163274f9c5064d9832650224078da13278c97327cf1d3e70d1a3a5cd1b38750973a752a0345ce973268ea7367111d4494e9e327cd9a347cba24470c9e (by decide) (by decide +kernel))
    (checkedLeaf 608525376 96 0x4074f1d387501d3a64c983070d9b3478f1e305cf97386ca273e64e973464ca23078e9b3e64c9b3e6cc9d385ce1d3c74d973060fa14064b993c60d99307511b4460d1b2e8119730a0e1f36b8e1a3868b9d3aa8c1b3c5cb1e385ce993084e983868c213480e9e4284b19326cc265478f223a78f1f3c68f1a3674d1a3c691a34c5d01c3a64e9c42751a02e60c995058f253e58d194284e9b386cd9c3478f1a2e68b9a387cda13c64d9c (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 609311808 96 0x3e68b964280e993a74c243674b1c4a80e293a74da13660c18465cf1a3068c1c405ca194074d9b3668c1e3a7ce1a3e64e9d4e6cb9a3858c9c3a5cb9c3864c9b386cd1b365ce184668e973278c9b3858c98326cc1c3264ba32e792264c6cf1a305cb9a3c550193c64c173c78d973a80b9b3070f1a3078d1a4454ba13ab0f1a347911c3464f20426d0993c6ce9a326501f3674f9a3468e22326ce1b3c74f194670b9f3c80d98468161e (by decide) (by decide +kernel))
    (checkedLeaf 610098240 96 0x3860f984074e20325cc234664e163460d164478d16425d09c3a64c213c74f1b3c751a33e78ea43c8909b347d01d4084c173660e9c3e84f1b366559b386cca53e64c18365d19c3068e253484d992e68b1c3080e9a3a68b993070d192e68ea4306d5213060c1c3864c193880e9c3664f984e8529f3680b1a3e6111e3868f982e64e153c7539c3c84c1f4a70e1e309cc983664b9d325cc993e6ce9f3a60e1e2e68d972e710213474da5 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 610884672 96 0x346cb98346939e3e90f1c3a5cea34c6cd213e74e1a4868d193060e993478c213280d1a4280d22346911a3068e1832851973c6cf1b405cb9e4080d99406cf1b4468c16326911c385ce9934790243068d193864d9e3a5529e3474d1f347129a4258e98366cc1e3058ba2345d2a23a78d213268c97306909c3e7d1152e68b993688e9b3258e1e38792973a6cc24366cc1d3674f1b4078c9b3c7149a2e74e9f3664b9c3484c9f346cc9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 611671104 96 0x4878c9a366cd242c690213280b9e386cc1d347101f386cc1d326d19b4070e9b4864b204464f9c488ce1a4874b9d2a68d1d3a74d1c3c68f9c3a68d994868b194a64d9f447501d3670c173278d9a3c98d193e84c9b4854d213e6cd97346909f327d41a5260d183e7911e2e6509c30712953c650203278d1a345ce204278e1e3c60d993c70c993460c973e80c2136acc9d527919c2e70f973660e1a3c6109f2e6cda43074d994074da7 (by decide) (by decide +kernel))
    (checkedLeaf 612457536 96 0x3a8cb1a3a68ba2426cc9736791183a7109c3294c99386d1263460e9d2a68f1d3c64d9e3670d9e366ce9a3c68d1d346911d3a78e9a3e64d1a3c751183c6ce1c3c6ce9d347919b2a74c9c3064da03270ba73070fa33460ca04aa0d9d3c6cf25405ce213458c9d387501c3e5cd9b4684e1b3268f973064c2434590973660e1a34711a53a65099487cc1c32a8b96447521a3468d1b4264e993a70da03c58e99386d01c387d295325ce1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 613243968 96 0x42659193864e193a78c193075226447cc9b4468fa22c84c1c3874ca23664c254a8d19a326cc993468b193c74d1b3a7121a3864c193e70f182e70f1a3a6521a4868e1a406909d4268d183c6d19a465559b3c6cd1a4068e193c60d173a68e19506519f305cc9c3080c192a6ce19545cea040890a2406ce9c3c750994298e203a64e9c388d19f4874f193c70c9b3e84e193c64d1f3464d1f3674f9e3278f18367131c365cc152c9d12a (by decide) (by decide +kernel))
    (checkedLeaf 614030400 96 0x309ce163a5cea92e84c9e3aa0c992e5cd973068d184064d194a68d9b346cf9f386101b3c7cca03a7501d4278e192e7cd1b3488e1b387939c30a0d1d3478c9a3a5ce163a7cd9c3674b184264ba33c88d9c467919d385d21a2e6ce183c74d9a2e78e9b3a9cd203474a9a3e64c9b3468e194874f993258d9d3464e1d3e71121466ce972e7119c466501b366519a3078d993074e973c68c983690f9b348d39d387901e3670e1d346d11a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 614816832 96 0x3468f1b3c80d193e8ce182e80d1c2e64c1d429129d4480e19366ce9b3e6d4953074e953864ba23a6cc18405cf97345cd1b3a6ce1f3e70c97367901e3471021328cca54264ca13668da73c8cc1c3a7101a3678c193470c9c307d21e2e90f20327901f32812a03c68e9d427cf18485cc1a2c74d972e652993c6cc983c70c1c3e58e1e306909e3454d9e3470f173664c9a346cc194274c1c2c74c993480d9e3a64d1d407cc953471120 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 615603264 96 0x2e650204470c1b3c80da43e70d9b3a60c9f3268da73670c994260d1a386cf974670c1d3e950183a5cf193078f183090d172e60f1e3a68d993c68a1a4698f20367111f407ce183a84b9d3484c973484c1a3e80c1c3478b1d3a64e243c6ce19386519d3e64b983860e1d2c70e1a386d09c367111a3a68c9c3660ba13258d1a3078d174680f9c3a78d1d3674e9a3274e9c3c5cea43660f983270ca13068c1c3864c183260c9c3a68c1a (by decide) (by decide +kernel))
    (checkedLeaf 616389696 96 0x466911d3a64e993c6d09c3c810a34468ba55274d1c387cd9d3e78e1a2c5d01e3660e9c4464d1d3664c1d4a68d173664ba14a5ce164a70c9c3288b1b3254e9b326cc1e4aa8f163060e9f347111c3464b1a3680d9c4068c9b3c6cc1a2c78f163c78c1e3474c1d4c6cda04874f1e2c68f9d3084b9a3660c1e3860f203060c173268e9a3868c99406ce1830690234260c993268f993e78e9b3864c9932690993c70d983c6d01c4064c1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 617176128 96 0x448d0983a70e9a2c88c1c3674f193060e9b3271119366909c2e70c1c407501c406cc1e346ce9e3668d9d306cf1c346551a42950993070f9b385ca994670d9d306cc1c44652162e64e233c7ce183068c9e3a84e234268d2140692993480ea23460b9c407d1162e78c243c59195387921c2c79098364cc1c386cda138a4d23467ca9b3070c983888c163664e9c387cf9c3888d1c3094da03064c9a3264d994064e9d3668e9f3e90b9c (by decide) (by decide +kernel))
    (checkedLeaf 617962560 96 0x3280c9d30691983884c1b3c58e1c30690213c58d1e2e7cc99386cca23878f9c3468e202e70b9e3e70b9e3264b993074c9a346cc1e30653a93664b98386101c3a90d9c3280f1c30714213668e1b34611183268d173e790992e8cf263874b1c407101a3c70e193278c183c7cc9e3278c9f4864d9b346519e32850183460e9b3460d1f3260b1b3a6909f4260c97347cd982e6cc9a3c78c1b36a501a3668e1b408101b3870c9b2e5ce9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 618748992 96 0x3684c9e4c78f19305cd9c329cd1a3678f1e3894c182e68f193a6109e3090e163468d19386cd973a64e173a78e1c3e6ce173e70c9b4e6181d3a6cd1a3468d193a74d193278b983064da13c64f98306911e3668ca03e6501e3870c9b346cc993074c993c78e99365cf243464f1c32751213e64f9a305cd993880f98307cd9c3678e963270d1c2c94b9b365ce293e78da0386cc9c307501c30811223e6cd97327509e3064e193460c1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 619535424 96 0x5870b9b3664c9d4074c9e546cd2136890174c6ce983a94e1e3460d1a4e70fa74e5cf18366cf174290a9f2e78ea23868c9e3464e18406501b4464d994c6cc973464d1a3c80b1c3e70c9f3a6cf1d32790a23070d993060b9c38612193e64ba43a68c233470e1c3084f213c6cf9e347139c2e70da63e60d1f2e80d99385cfa2367521e34a0c1e328cda83478f99367cd98347ce1b3c5ca1c4c6cb173294b9c327509b3a8cf1d3674ba6 (by decide) (by decide +kernel))
    (checkedLeaf 620321856 96 0x3858fa12e80e9a3468d9c3a84b1d38611203e6cf1c4068f1b305cea13878ea63e64b983c5cf1a2c7ce963c60ea1406cd183060c9e3c70d174264d1b3c5cc9e3c78f193a711aa346d0993a80c9a447529c347ca983280d17306cc1d3679018366cf9e3264c973254e9d327cda73468d984670f992e6cd9a3a6ce1b407901c346cc183a78e9e306cf212c64c9f30814a03078da6346519a3c60d1d307101a3274c1a4264e203a80e1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 621108288 96 0x4658d1b3a68f1b3271098428521c4c68c184e70c9a4060d293a652a32c58da73e78ea15668d203658d963268d1e388ce27327d417306cd1c3884c1a369121b3e5cb9d3a6cc9a3268f1c328919a306cd1c4674e1d3c6cb99366109d4688c9e347901e3070e9e3265195307911a3264d194a6109d3878d1b3664d183464e213060ea25270d194474f17307cc1a3a80e172a68d194e71398387921b3e7511a3674b1c347501a4469217 (by decide) (by decide +kernel))
    (checkedLeaf 621894720 96 0x2e78f1a3a70b993268d9a3860f993a5cba0326919b465901e3e610193260b253678d97386cda53678d183690c1e3674f1c3060c984859217426cd9b2e64e973e64e1a3e98b9c3668f993e5ce1d3878d9a3468d1f2a68f984078d173668c203480b1c4068f9b346cd192868b98367529c3260e1a3854d983a60c1d4068d1b3c64c9e3890e9a3080d9d3e64ba23270e9e367111b3a6cc953678a9e3268d1b36a0e9c3e7ce9d3670c95 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 622681152 96 0x3060e993278d9b3e60da33868d9a3080e1a4a70f183e78c1c389ce993a64d193278f9a3474d9c426d115427cfa13a9109a2e54ca03668c9c4c893192a78b9b2e6ce1d2e7cc9e3270e1c3874e9a327ce9c3268d1e2c70d9e3c68c1b307509e3270e1c3888fa03664f194a64d1a2ec4e25367cb1a3484c1b4860b1e3870f973868e1c2e74e1b367509b4258e9b4c74c182e8ce99387109c3270d9f4078b1c36650173c68ca33c68e99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 623467584 96 0x3c68c2b3870f1b366cc9d3a70d9b3064e253e5cca03064b182e6cd9a3670e9c346d11f388d021326cca43a68e233491098326111e386ce9a3a80e9e3278d173874c9b348d1184060f9f347919b4278f983478d9c3a6cd283e7d09a366519d3a68e1b3a84c974c64d9f4060e1c3058c9e3468f193860d163c78b243678ba03c74f9f4e98c183270d222e812233064f96386cc9f3a892173878c9d3668e983868e9d3468ca2365cf9c (by decide) (by decide +kernel))
    (checkedLeaf 624254016 96 0x386909c3c7cca74290d1c3460c97306cc9e3468b283484d193a6901a426ce1b3c751a43e80d9f3a60d1b3a7cca2525ce243880c983a6909d2e60d973870e9f345cb9c4070c18406cd1b2e793a03a716a15468d9a3070c9a4074c184060f263074c9c366cd1c307531b38b4e1c3870d1f3274e9c3c98d183a8102b4070f1944a0e1e367d09a3064f253260f983071018427cea03c70faa327909a4c68e973880e233c5cd203c98d1c (by decide) (by decide +kernel))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 625040448 96 0x3664fa13684e963260d9c306119a3464d9b3470e1a3868d982e8cc213c5cc9a4284da03e70f9d3060c1d3078b1f4258c9c3c8cca13264d1c4288f1a4480d203268b1a3484b1c3280f193458c9c348551c4068e9b3668e983888c9b2c74f9a387ce1f4864f1e4684e1c3c6909a345cf9a3c6919a367101b2e70ea1325d01a4068e1c366cc9b3a7cd953a60f1b465d0223260d993474d9a327cb18346cc1e3260d9d3a8ce9b468ce1c (by decide) (by decide +kernel))
    (checkedLeaf 625826880 96 0x3868c1d3e98d9d3660d1d2e68e9b3c64d193464c193078b1b3070e983064d1a465ca9b4c80f98306509d3c7901c326ce953c6ce183688b982c68f993e7ce20387ce1c3a54f1c326cc9a2a60c9f3c58d9e2a6cc9a349cd9c326cf1a4c64c1d3a6cc9c3664d9f3670c993c68da836a0e1b347cf1f36751223e74e973471097305cc1f3c71117367cc1b3864d9a2c64c9c3678d163a5d0193668e99426111b3658e99386cd1d3268b9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 626613312 96 0x448541c3c70f1a3a5cf172c74b18486cf1a3274d9d4a78f983a58c183e68c9d349901b4460f1b3670d1f2e68e9d308101d3070d9a3664e1b3a8501b3c6d09b2e80b9a326cf1a3864c9a4460d9c3478b9a347cc9d366919d4068d963674e1b3864d1b2c68e1f3464a1b386cc9a367d1994280e9c407501942694974e68c983874d982e7921b3480d9a306cc982c7909e3660d202e750a33278c9f349509e325cd1e427cb9d3680c18 (by decide) (by decide +kernel))
    (checkedLeaf 627399744 96 0x3a6cc1b3e753213e80f994064b973c5ce1a325911b3074d973e58b9a387ce9d3e80c213e6cb18388cd1e307d29a4274d1c3078b19387cb9a3660d9b326cd982e68b9d3468b203c64d9e386ce203c70e18386ce22347d016429cf9e3094c20325cd19345d0993e84d1c3478e1b3e70d9a386cd162e9cc1a3464e1d34751233a7cc974a5ce1b3478f1f3455098366cda03a88e9d307101a4a64b1b3880f173c68f9b4c8cb173aa0da2 (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 628186176 96 0x3e74c213468d213c8109d3068e9b2e70c1e3e590194260f1c3c6cca12e5cca0407ce182c7cd9b2e84d9f3480f22506109b327cc9e3c88d1b3e7cea1327941e3c6949d4070d1f3870b9a368cf1a3c9ce20446139c3a6909a3474d9e3a74f9e3a80da13494e9b3084d973c6cea0327d09c3c64d973464b9c3258e1a3470e9b3068f9f328111a3c60e9f3064ba23070d1a3a64ea3346cf1a327cf184068d1d3c74f993668e1d3270b9b (by decide) (by decide +kernel))
    (checkedLeaf 628972608 96 0x3e7ce1b3e78e9938690a23e68d9b325d19a389cc9f3c68c1b326159a367cea03c6cd9c3a6cda24690da1326cb1e3868c963664dae3084f1f2e74d1d3e6cd993874b1a3c6cc183a68c203a7111f3684c193064f9a366cd192e64d193668c1a406cd9b3868d97348ce1c3680c9a307909f3a6cea03e68f1e3a70ea33480e98407d11b3664c9a3e8cf223254f1a445cf203c8111b3874d1c3668c1c3884d97346cf173c7cc993e60d1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 629759040 96 0x369ce1f3a6cc99307cea23c60da43660c9636b101e2e78e1e4460d9c3684e95447cd1c347119b3878d9d4c64d1c3268d1f3a64f9b3464c9d3464d9e4284e1c3e590ac38650993668fa33264c1d3478a983664c993a750173a7cc983a74b943a68b983468c9d326cd1a3c68e9e3260d1b4494e1946750173a7901b3878da02e68f193878e1a4c58c99405cd9a4278d9c3490b253c7511c367111b407cf1d388ce18465d19d3278c1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 630545472 96 0x3a6cf1d3c74fa03a6ce1a36810993870e183064b9f366509c3e70c243468c9f2c60c993a5cf193a78c193868e993c80c953674e1a3878ba4366cc9a2e5cba23c70ca43260f18306161e2e68c233c6cb1a446101d3464d993e70e193664f9a386cf993674d2434710153e64c9a3688b952c90d1e3284c983268f993070c9a3a60c9b388cd993070f1c3a64d27325cf1c4070c992c78e983e7921b386cc1a3058fa7386cea336951a0 (by decide) (by decide +kernel))
    (checkedLeaf 631331904 96 0x3e88d1b306ce9a367101734652182e6cc9a3e78e9f405d09c3680d9d3880b9a3878c9a306ce1e3868e1a3270d9a3668da33460e992a68d9f3a78e963c8109a347139944612192a64ca33a61119307ce1e3888d1838a8b99408cd1c3858c9b3074d9b545cc1a308cc1a3a78f9c348cda22e6d125346d09e3870c234258c18365ce1e346cb9d3870d973c64d1e2e74c9f4a64d993c7cf1a3c7909d345d0a8306101c326d21e3cacd23 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 632118336 96 0x427ce9c386cc1d3678e1d3274e193864e9d3864d984c88f98406cc1a347d11e3674f9c3274ea238811a03868b163a70e1b3474d213884e9d3a7cc9d366959e3c64d983a7d01842650183480b9e3e68c1a386cc9a3e6cd193a88b1b2e6cd9b3e6909a3a74ca13a70f1e388d0a73c79199328921d3e58e1a4478c223c7cb9f326ce1a3c90d9c3a7cd9c3278c17427cd1b4a5cda33664c1c328501e327d21b348121b3e80b1e3c68d16 (by decide) (by decide +kernel))
    (checkedLeaf 632904768 96 0x2e60e21305ce983468e9e3660ea03c7901a3670e1836950993a6509c3660d1b366cd23406949c2e5cf1e3c70c9a34654993a78c97366941c325cd1b405d11f3a74b203878d9a3270c983670d98328cb994480d232e68c9c3a65221327cda3425cd22327509d328d09f3070f9b3480e9f32690192c78e99366509d3a71415365529d3070b202c68d9f2858e1c4660b9e446ce1d3e70e9b34791153674d9b3280e193668f1d5e78e18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 633691200 96 0x3a6d09b3c68d213e68b983280d993668e9d4e74c153a750973874c1b3464c143068c9a3478c193cace1d4264d9a3c60d9830790213060e9a3e78e173e64e1a3e68c9936810183870f9c3c74d1d306cf1e347ce1a36693983e64e9a3a64c1d3a6cd9e4264ea0366cd1a3c70e98386ce1b306cd1e3664d1f3e68f973a6519e2e7119d305cf153a58e243464e19467109744b53a13494ba13264d963a6cea1345d09b3470da05470c19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 634477632 96 0x3254f183074c983080a1e3c74b183280d1a345cd9a3c80c223464e1d4268c9d3074d1d3e64e96426ce193a74d96386ce183664e9c3678d193268f1c3064c9c3660d1e306d019566cf9a386d0183a70b9a4469019426cea33070fa23860e193c60e1f3a5cf193a88d9c3470d1b3464c9d3e78d9a346ce1a325cd9a347ce9a32610222e78e9b385ce233474b9f3461522388d0a32e6cf1d3e68e9a3894f183c74e994c78c9f546cc9b (by decide) (by decide +kernel))
    (checkedLeaf 635264064 96 0x3274d9c38717974278d9e3460f163674f9a465cd973280da2406cc1d4664d1f3484c9f3064c1d3660e183494e9a3a78e9c3c64d983e651183e70e193878c9b2e5d0993860d98386901d3064e9a3068e9e3c5cc1a3874e1c345a0a0387519f2c78b973260f183c64f203084d1a309cf1c3664c9b3a68d9d427101f4488c164878d1d3280e9e2e70d1d2e68e9e3a691223064c1c2e78c9f3260e9e2e78c1c3480e1b386901e4678f27 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 636050496 96 0x3a6ce1e3a68c21347111d3480f193658ca9406cd9c386521a3074f99329d1153a80f17326cd9b3664d1d3670b9c386cd1b34811182e70d9e3c70c16305cf1a2e6cf1a3464ca43e6d0203c7cc9b3a70b1a3460f1d345cb213878da63a70f1c327501b3268c9c4860e9d3e60e1b3a64b993678e9e3664c1b4e78f1e3684c9c3c70f1f3a6ce953674e9b366d198307cf984268c9c42790963270d172c70d973e8cd9a346cba14a8ce1c (by decide) (by decide +kernel))
    (checkedLeaf 636836928 96 0x305d0993870e983664c1c3288b9d36b0f9b3e70b1a3068d173660da13874c1f367ce983290d18367cc9a3674d973278d1d3c70f1c3269015326cf1e4064c1e3e60d184664d9d3860a18386cf9a3060c193e78d1b3090e164c6ce1a4068c1d3468d163888e164880e214270d193e60c223874e1b3c74b993e5cc20347111d306cd9f4280c9a367cf1b3268da23070e9a2c78c9c325cc983e6cc9a367ce173c78f174864d1b385ce98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 637623360 96 0x3074fa1325cd173c88c233874c9d3674c223e60e1a3668c1d3868d223458f1b4454d1b2e78f9a3a7ce1e406cc9d365cb1b3064d9a2a78d193a60f193a7509a3264b96366ce9b3888ea3387501f3e7cca32e68d20407509c3e68f1a2e6ce183a68d993860fa1345ce243464c193664e9b3280d193c78c9b2e5cd9b4078d1c3464d97366d2993a68c193480e223068f1e386131a3668d1d3e7151a3c64b1c3a5d0992e68d1c345cc9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 638409792 96 0x3088ca34680d1e346cd9e3a7cf195660c9e3074c993874e1f5888f9a4e74eab3a90c9b4274e18366d1963e68d9a3e8ce9d3874c9c3278e263264c183474c1b3c7d21c2c6d0193260da03860c20325d01f447cc1d3e6d217367911a3478f183878e1c3a7921d3e691a13e60d9a326cc1e346911d34a0d1b3474e983874e9c2e7cc9a3e78c9a467959c3a70c213c612993e60fa13074e9e4084e1744613a13c6509b2e64d1f2e7cd9c (by decide) (by decide +kernel))
    (checkedLeaf 639196224 96 0x3a7cf193c64e9c3a78e224058b9b2a68f2258b0d9f3c74c18425d01b30652982c54e1c306929c3084ca43e84d98346ce1f3468e22326cd97386ce1a36611203a64d98387d31b48712983278d993e64d9a407901a4068e1b3c6cf1d3c60f1938650194a74e983068ea12e84c9b366d11e327161a3a84f223674c9b3270e1c3674c9f446d29d3a84b203674d2940850193088e9f2e98e1c3488f97349cc1b3080d97447901e3470e1b (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 639982656 96 0x3e70f983c68b9c3868e1d346d119308cc993464d1b3c70d1a32650a22a78d9a3c7521a385cf974074c263a64d1b3664c99307cf212a70c9a446cf9d426909b42650203c791183674c9b325cd9a3c8d2175060e9e3864e1a345cc9c3e84f9e365ce263c64e164088b1f3664d995474b1c287cc9c3c80c1d2c64d1b3c60d193c6cf21385cd1d3068d9c40750993a68e9f3260c9a3068f9c3c6cca72e6511e3468f19387cb9f3a9d01a (by decide) (by decide +kernel))
    (checkedLeaf 640769088 96 0x3a78d9d3468f962a64a9e3c70f9c3c6cf1f2e90b983878c9e3a84d174664d9d32a0d1a3268c9d3a68e173264c1a3a6cc9a387ce1938713973458e954678d9b3074b993e6d1173894e9c3264f1b4c6111b38a501d327cd1d3e78e9c3874c172c8159b3464d9f3e74d192e74d1c3e60b9b3298e203c7109a3c8cf1a4260c9c5068d183278e9d367cc974c60fa33c60e194288d1b3268ca33484d1b367cc19307121f4070d253868b9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 641555520 96 0x306ce1c3a70d183a6cea03ec4e1b406ce1f348cf9f386cd9b4268d2f426cd9a4458d192e750182c50c2040750973674f183e70f9e4270c203a70ca23c68e9a38a11a14658f9e3868f9b34690a84c64c1a3a6cc9b3670d974264d1a4480e1b3078d1e3068d1e2a6cda33074c9f3e80f162c7cb973678d1f4264d27369941b346cc9b326d0193c61318406cd9f2c910a0325cc9e326cd9e3480d233e6cf183e8529c3668e1c3c6501c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 642341952 96 0x3a80f9e3a6d2213298c9e3c7501f34654174264e1f3a84e193a60f9d3871099346919f3a64d1c347111a3a6cea22e80f9b3c70e1e2c74b9c3a64e213268c9c3880d1e3860b9e326d09c3288c163074d1e3268d1f3078f9e3878e982e84d1d3470c184680c9d3468d9a4088c9b2a60e1f4478d203e5cc982e8101b4270d223474e1b3668ea1467cf96466d09b3278d1c3884f1b3694a9b3e7511e3474c9f2c68e1a4684c183c6501a (by decide) (by decide +kernel))
    (checkedLeaf 643128384 96 0x3060e1a4278d1a3678f9a3a7cca02e8121d3268d9d2c6cc1c387cc193468d1f3a68d9a3464f1c307cda0365cc1c2c8cd97326cf9a3a70d9b3664c9c4070b9a4068e9d365cf9e2a6501e4c6ce993484e1c3a68d1a3868e22325cd9a3468d9e368cf17386cd9c327ce1d3860e1b2e6cfa34c78d204084d1b3658d1f2e6ce9b3a5cd9f3664da03468f9b2e58f1b4c70d9a3a54c1c3c60d1f3670d9a4a78ea1366cc1b3c74d1f4664c19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 643914816 96 0x3c80c1f386cc9b3878f173660f9e3060e1c3a74d292c88f9c346cf1736752263468b1c3e68d9c3488b9b3a80d163e74d9d4660ea13464d1b2e64a9e3c64ea23668d18427141c3680d20346cf203a651a138750993c60c263e5d0203664e27406511b3e68c18366cf163668f9c3870c9a3c74a9b3058d9d3c60c1c3c6cc1c4270c983870d983890f20326cb993264c9d3a7121a3a80e9a3484ba03e70d1c3280f9c326cf193c80d99 (by decide) (by decide +kernel))
    (checkedLeaf 644701248 96 0x3874d1b386cd1b386511c3864d192e98d183874c973e74e9b3c6cd1f2a5cc983a74a192e60b993e74d9d3c70c993880e963a58c9a3c74e1f3470f1c36690183ad4b1c3a70e183e88c9b3290d1d4460ea04a74e9c388cc243860d1b3078f9d2a6cc1b326ce1a4a78c993064e1c3680e1d3c64b9b3a5d11d3468da3345ce1c3864b9b406cc9e3460d97365cd19386911c3e64e18326d098306cf98369cf1d387531d3e9cb1c3460c9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 645487680 96 0x3664e1e386cba3327ce96326cc183890d1c3858f9c3880c204060ea23274c9b30791184670e1d3484e1e326cf203e5cd1a3064c994484f1e3064e9f4478b9e306ce9f3670f1a3864f993654c1c388ce9c30790192e60c9d3680f9a3670d9934812a02e5cc1b52890233c70c9c5884f1b3a9cb18367531b3e6919a4474f1a3870d9e3e8cd203889020505cb213c80d213454ba0307509d3c710214654e1d4064f193690e9d3674d25 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 646274112 96 0x4268d992c78c1d3660c972e714213868c9f3264d963c78e1c3670d993e753993e78f254298b9c3660e9c386509a346ce1a3c7129c3c6509c326cd1e325ce163e78d9a3e5cb9c3290c1d2e6cd9f4058d99347ce2f366cb243e64e983c58f9a2c68c334670f273c64d1e326519d3478c9e2e80d9d4070ba23a64b154674d1a4c610193278c983a81019387d5212e78fa03c591995a6cc183e6ce1b2e64b213670e1d3a68c9a4665022 (by decide) (by decide +kernel))
    (checkedLeaf 647060544 96 0x2e650a13464f983864d9d3498c182e60ea0349119e385d0a1388509834750253c78f1b2e710193c6901a3a64fa24660e9b3e6cf1f4e6ce963c60e1a3a80e9b3274e9b3a60c99306cf1d367ce9a4060e9c3664c223e68f1d3c74c97425cc1f3e5cc9d3664c1a2e6939b3a5cf1c2c6cc98366cc9f3670c9a3664fa0368d31a3c68d9a365cb9e3c6cd1b4a70f1c3c71099347ce1d3a90c9d3664c1e2a74f19365d0283280e9d3a64f9b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 647846976 96 0x3278c9e346cd213270d193864d9a3670e9f3280c9b4888da53078f184074b9a3280d1b3864f1e3264d1a367cb9a366cc9c3670e9f306d01c3070d9a2c6ca9b306cb974260d9d427cd9d3864d1d4078e1a2c60c253274e9b368cc983664d9d3a64d1e345cd1b3a6cd9d2c69216346131a3064e183a7131e3e70c9c4c70c1b3e70e1d3e74ca34298c1d347cf1f3e94f1c4e750a03668e1b3468d243478f1e407141c3084e1a3a6cd97 (by decide) (by decide +kernel))
    (checkedLeaf 648633408 96 0x306cd9a4678d214258d1b3664da14a650193474f9e5280ea03a64c9b3674f1c366ce9b2e74c9b408939b3e74e1c4674e984274e25505ce1b3a5cd9b306cc1d30651164258f1c2e6ce1b3a70f1c426ce183071116405cf1c325d0a13c78b9b406d01a5060eaa3084b993474d1c2c88d9a4490d1d3c64b1836690193474c1a326931d466cd9f445cf164270e1a389ce2130bcea5346d19c3a74d1f3a64c953c6ce9a3a74ea04e70d9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 649419840 96 0x3864da03480a983268da2366cba13468f1e306cd9e3c6cc1c3878f1a4860c9b3874d213870b9d3aa8d992e6cf18366501b3080d183664f1a3070c203e58d9a4c64e98346d1a03670c9c2e70c1a3478e1a4474e993c88e184c70e9f345cc194460f9b3a98f183678f994870f1b3660d9732a519b4458f9d3468c172a6ce9d3a6511b3474f9d3874f9c48811183a6521a306d0a2466ce9c42651a92870c18346d09848712993a8cb1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 650206272 96 0x307cc1f4a7d018388cc9f3664ca33258d1c3e54d1a3c712193260e1c2ec4c183874a9e3e5cc9a3868ca03a78f1e3460c204078e1a3470c9c5278ba02e60f9c34650983a5901b38b10213060f19326931948711183288c215678da1326cb9f3880e1c2e60ca23e70e213474c214480c243a80e1f3278f9b3e6559e3660d9a4470d1e3c7909e3470e193e58d1d3870d19306cf1b4e60b1a4e7cba32c6d2182e78d9c2e5501e348109d (by decide) (by decide +kernel))
    (checkedLeaf 650992704 96 0x3e7cd1c3c74e173864c942c78ea33458c9d3a74f18326cf1a3260d983074d1a2c7509b366519c3490e9e3e5cd1c2e9509e3c711213874b993880d1b3e64c963a64ea13268f1d3c78c1f32650973460e983464d233064d9b3c64c9f4a80d1a347cc193264e1e4668d1e347cd9d3468b98346501c3a68d993c88d9a386cd963e70c1c2a60c183474e1f4678c97328121c3a70ba33680e224658e9c4080d9b3460c1c3468e9f4480e1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 651779136 96 0x387cf1d3650fa13464e163cd0c1c346d21d2c6cea43668d9c2a6cc1f3890f9c3a78e1c3854d9e3860e1a3664c9a386cf222c6cd983468c1a3c5cf9f3c94e1d3278e972e70c9b3a68c1b2c7cd1b3a78f2c2e68e1c3268ea23e74f9834711203e64d1c2e74d204078d203e6951a3c78f1b4e6cb973868b1848697a13864f99308cc98387d099367111b2e70d1d4674f183468d1d3a80f1c3a6cc15365cd9d3a6ce22305d2183078b9c (by decide) (by decide +kernel))
    (checkedLeaf 652565568 96 0x3068e1b3a74c9a485cd9b3a6cda23060c1c3a5509a4890c1c406cd983070c1b3a7511c3874d193c7509d4a54e983470d9e3a6cc1d306ce1836acd9a3270d23346ce96406cd1a3c6d2973668c1b2c64e193268ca06074c973498d1e3880d9c3c74e9b3090e9c407cb994668d9d30752193a691233860e983688b9c3e6111746acf1c3868f9a3658d18347cd9d3874e992e7d0193278f9d5284e9938690a43888c9a3858a1c2c5cf9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 653352000 96 0x3c94e96327ce192e5cf153a7cfa0386509d3e68f9a4684e9d346ce97486cd1d3680c98326d2183068e1d386cd183a7ce9f3460e9d3a7cd983878d1c385cf213670f174a60d9f2864d982e74e1c3e6cc1c3c5ce25326cd1e3c78f1d2e78f99407ce1f4860d1a4660c164468b983660d9b3a74c1d3674d993870d1d3470e9d3e74d9b3468f9a388102c4a692aa3068b223c68ea2326511b3478d254060aa8345921a3a68c183884f9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 654138432 96 0x405ce9e4c5911a3c6cd183668e99349101c42a4d964270e26345cd1e306cd203679022406ce1f3878d982e6ce17407cc983470b1a445911b346d09d3c64e1d345cd1e368ce1a3e74e1c386939b3e6cc99326d09c449ce97327cf1c4c78c1d3e68b193670f9b487cb9c3a5cd193668d244c6cc9c3888a9c3c70d9b3678c993271d99365d0183894d18386d09b3478d983070d9d3890e1d3864c9738a0d9c446ce193478c1d5070f19 (by decide) (by decide +kernel))
    (checkedLeaf 654924864 96 0x3680e9932793193880c984ca8d153c6cd1d3c90d99366cfa33c58e1a3894d213a80e9f3674ea23a6511a3464e9c3464d17309ce213c6d11b3c70b1c3664ca13a74e9e3e74c1a30590213688e9936610a13294b993864c1f3268d9d4478d1e4e7cd194c74c173c80c1f3280d223678e163464e19365929e3a68c9b3c88d1b386cd193c68c9a3884e1c2a68c1a3a64d203c68c1f3268d9c3c60f1c4464e183e75398367cb9e345ce9d (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 655711296 96 0x3090e9c3a68e1c365cd223664da3306cba14670f1a3078f1c3c74d9c3464e183064c213a74d9b3870f9c32511194678c9f408919a3260f973468d1b2e60b9d3078f963664f9f3470e98386141d3a70e183474ba13468f9c3a7ce173660d97366caa1385cd992e60e253c90f1d4460c1d3c60a1a406d19c3e68f9b4e6cb193e5ce9a3060e15346ce163a5ce9a6474e9a326cc183464f9b3474d9b387cf9b4468f1938a0d9a32a4b9e (by decide) (by decide +kernel))
    (checkedLeaf 656497728 96 0x325cf19347d2183464f1a3880d1b3060c9a3c6cf97327cb9a30910a72e78e1f2e7ce193278e1c3070b184468e1d2e64da33068f1d2e5d01d306d19c366ce1d2e74f1c3a78b183674ca73670d9b2e70c9d326911c3864e972e6cca13a8ce1a486cd9f2e6921a3a88e1f3280d173064d233260e1e407101d4c6cd1c32651204e6ce1a346cb164070f9f2e64d1c3084d1938750214068d9a3e5ce1b325cc1d4c6d21f3478c194078b1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 657284160 96 0x3c60f953e88c163c70e1a3a8921e30791202e5549e3a64c183a68b17386d29d4068c98347ce9a3c68c9e3270f1b327cca05664d984064e9b3a64c9b3870c1f4264ea24664d9a3a64c9b3a796194280c983c70b9a4080c993294e9d3a9151d3c68c1f3280d9e3a64e183e6901a3a64c9d3e64d163670b193c6cf1e3468e1e386cd96327531a366ce1a449ce9e3e80c95429ce9c4c74c20368131e346cc1e4070c193e68f9f3470fa2 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 658070592 96 0x386ce9f3674f213664c1c3e691183684d9e34a10993c611974c80f9d4884b9e3e60e22305cc2038710a73e70fa0325ce213264d21327d09c3a65697405959a346d12138611a03464d212e60d182c74d1e3464c97586cf983a78d993474c9c2c7ce9e368cc252c60ea33c70c1f3cccc9738650213664d19446ce1c3868d9734790993264c984478d9f2c78e233268f992e60b9c4860d1d3670c98388cc22526cf993a78d99307cd99 (by decide) (by decide +kernel))
    (checkedLeaf 658857024 96 0x3460e2f3e714203270e993a7d19d346cda03e64e9c4874c962c6cd153878f173068c283e8cd1d3e78f1c3690d9f4884d973280ea23288c973870d963464d1a2e68e1a366949b367cc1b326ce983474c96366509f3a70c9a3478d1b3498ca03e78f9e3a68e9c327cd1f3454d273674d9b2e70d1d32711183e80f173470b1e306531f4470ba03a84e19385cd183474c9e4868e183e64e1948ace1a32ace9b406919f3260e9b306cb99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 659643456 96 0x3a68e1a2e7cf9a4264d9d4c68e163468f1f42790a736750995c70d984065118326d11c3c64b1858911994e68c9c3664e1f2e64d1a387109f2e54e973474f1e368109b3468c9b3080b9e34991153470b9d4078f22326cf193a78e15385cc1f3c6cd173c6cb9d3480e183664d1d3668c193680e9b5260e982e68da03c78b9c3a88e9a406ce9a5a84f9d3278e172c5cf1e348111b3a60e274294b9a485cf9d2e58d9946c4e183e7d218 (by decide) (by decide +kernel))
    (checkedLeaf 660429888 96 0x3a7cf192e6ce1c4474d183260d9c4468c9d366d0a13678c1d3060d1a3aad19b2c78e1d346d1993060b1a3e64d203288c183a84c9f3e74d1e429519c3870f1a3878b1c326cd1d3c74d20305cd18386cb993468d9c4674d1c3274ea13678e9c427ce9c3469098366cc214270d9c385ce98466189f345cf1d3268b9c3c64c1c367121d3e7ce1b3084e2b2e74b9d3a60ca62e5cd1c2e7cd9e305d11840651a5407ce9f3a7d09b345ce1e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 661216320 96 0x3a6cf99326522452753a63a6d09a3664f1c3c9cf9a3a6911a3490f1e3c64c9a3658c992e6d01a3471119506cc963c74c203474c9b3464da53464f174e70b9b3a78ca13a64c9d386cf214080f9a3c6ce9b3468b99368cc9c4060c9a3a750193270f193660e1b32a4e193068d203664d232ec0c983678e993e68e9a2e80d193284b9f3470ba13c64d1d3c5cca33a5cc982e58d975298c993a69099387d0974078f1b3871197445ce1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 662002752 96 0x2c54f1b327ce1c4874d1f3c6cf1d3670e9c3c84c1a2e64d23325cd1e3a6cba03460c9e2c68f1a2e70f1a427cfa0326cc9e3054c1d3e60c1b3a68d173868e18368ce1d3688f1e3664c9b3a74ba3446d19a428109c3678f1a326cc1a3480d1d528161d2e6931e3478c9a3860f1a54690163884e173c5cc1c3a70f993878c1e3858ca5348cd953c70e1d3c60c9c3460c193684e983864a99347139f328cd9c2e70c184460b9a4a64c19 (by decide) (by decide +kernel))
    (checkedLeaf 662789184 96 0x3c64d183c68c1838750993e78d19365909a4e711193270c9f4270b993a64f9c387cc983a6ce1f446941e4068f9e426d21d307cc9c387cc9b3660c1f3870e22365d018487cd1a3270f1f4670e99308cb993c5cb9b388529c4270c9c4070e98466cd9b3460d9e3258d193a6d09c3e70f1d3c60ca02e68d1a4280c993a7ce16306941b3868f1b3278d1c3268d20307ce173a78e193e74f1e32610a04284c9d4074c9d5e74f193264d9b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 663575616 96 0x4ea4d1a2e70f213e90f98385cc9a3060e9c3664f98366509f3e70b9a3a68c1a4c852263874d1d3678ca0348131a3080c1f307512738710183a98da03464d193a7cc973e64f9a3890c983074e1f3a64e9b3259018487cf1f3c59019365ca983664e9b36653153284e9a3e68f172e7901c30a4d95367cc2036612173c78c973478e1b3870da03a78d1d4680c1738a0ea13864c993468e9e3474f163a60ea54284e1c3888d192e74f19 (by decide) (by decide +kernel))
    (checkedLeaf 664362048 96 0x387ce9b2c70c1f367cc9b345cca0447ce9f2c78d984864c9f386cc1b3268c193e68c973488e9d3468da3365cca02e64d253c6901b3670da53480f99346cb9c328ce1c3c74e1c3c64d9a3c753993474d9b306539a3e90b9f3064e9a486cc1c366cb9f4260f1c3268e1f3c68a9f4074c1d346cf1f388509d3470c9a2e6ce9d345ce9f467d01e387cb173c64b18466cc9a346cda23280c98326cf9b307ca994668ca23e70c9b3070e9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 665148480 96 0x4274c9b3084d9c2c88e1a346d396387101c3c69015326ca98486cca02e70d193668d9a3c74d1f3c6921f40a0d2436611203084c964858e1e50810ad3a54c1b3260d193c60c993664d9d365901c3c69021345cc9c327901c3478e9a3460e1a3684e1b3e74e9a5268fa1326cca23468d213475017406ce185260d99326cc9d366901b3874e9c3868b9b327ce9f4070f9d386cf9b3c64d182e5cda03c70d98366111c2e70b993268daa (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 665934912 96 0x3468c993874e973a74f9d2e7ce1d38792983264d9830792a84470b9d2e7501d3868f203860d1b306109b5270da23c70d20366ce1d406cf163664e1b4c90e22406ce1a3674f9e3a8509b4054ca13a5ce993884d184864f98346d11a3e80d9b4860c1b3280da14c60e183070b973c74c1c3268f1c36690203668f983a75316305cc993a80f9e2e5ce1a3a60b9a3260d1c3470ea04060f993674e1f446ce1a3474b9a2e68c203660e9d (by decide) (by decide +kernel))
    (checkedLeaf 666721344 96 0x3670e223890d9b4078f23346cc9a40591a03e80f9d3a90e9b3464f203480e2d3664f225e60e973278d9d466919e3870d1f3674b163658e1f3c70e1c4268b172c5911a2e70c9c446901d347cd1a3a84e1a4078ca3326ce1b366cd9a307109d2c64d9b30692973478c1d3464e1c327ce1d3474b9c3260fa4306cb9d387d0153e70e983870d9b5e58e9d4674c9b3c7501a347cc992c84c9c3c64da33460f183a90c9e366cc1c3884c98 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 667507776 96 0x4870f983a6ce1c3464e9b407109b306cd98306d19b4678ea03e7109e3678d183868e162e70e973670f972c6cd18307ce1a3a84e1b486cd973070f182c7ce9b3e691972e6121b3490ba14474f1f3688f1a2a64d1c367cea82e7cd193064f9e407cd9c3a58c9e4664e9d366cd9636710aa3c8909a386cc973a59299366cea23874c1a3270d1f2e6cda53878b9f3a68c193074f9c3268f162c5cd9d3a74d9e3070b1b3878f9f3490e98 (by decide) (by decide +kernel))
    (checkedLeaf 668294208 96 0x2c6901e34790193c60c1b4a650a03e6cc163070d223670c1a3c5cb9e3678e9a3860c1b3a710993260e1e3694f1d365d01e3860d253680d9b2e60c1f386ca9d4e90c17425ca9c3274f193274c9a3068d1a367ce9c346cc1c328101b3474d9a307d0253661897326919d4078f193e6cf1c3c68b1c32810973c7939b3060e983260f9e3470b174064c993c70d9b446ce9c4074b9b3c74c993a6901e3664d993e7911f3864ea03a70e23 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 669080640 96 0x2eb4d983c68e9d2e5cfa13460e1c3870f1b3a84d9f3690d1c326cd9b2ea8d9e3a68d1c3890e1c3478f9c5064d1f3a88b173e7509b4074d9f42790183e6ce1a3c94d9f346cca13260c1e305ce1a448109b3a74d9c3468c194478d1f426cca43060e1a3c7911c2a6cb9a3a8119f3664d1b3474c1e3268c1a3070f9d3468f193274c994468c9b388d0213a5cf213064f183880d99306ce173270c16308109a386cc993ea121b406cc1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 669867072 96 0x467d09c2868c1a3060a9a305ce963e7d11c2ca0d973870e9c42651963a7cc193478c983270c983468d1b4074d9b2e692963e64c9d346cf1c3074ba1365cc1c3a74b9c3490c9c3c7ce973870fa24e5cf9d3a654203668f173c6cd9b3680e993a80d1f3680d1b506941b4470e172e5ce2036a4c213268b162c50f203460b9c4660e193260d993664c9a3294e1c345cd183468c17386cf9a2c80f9b3474c9d3a6941a307ce213264d21 (by decide) (by decide +kernel))
    (checkedLeaf 670653504 96 0x3685116346ce984660d9f2c68e984074d1b30751182e78f1f3670e1d3480f193064d1a3264e20387d19f3680b173c6921a3270d22366d3233e70d9d406cd263e70e9e388cba53e78f9e3668b972c60d19466cd234668d1b3454d99346cf1e3a691212c84d18448d025348511b2870d1f367921d3478eaa3478d992e8ce1a3274d9c3e6cd9b4674e24326511f328cb9b48610973874b9e3474c1d2e68d1d3074e963078f9d3c7cd9b (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 671439936 96 0x3e64d20486d01a3664e9c3460b9b3a6cd193060c14369cb1a3a74e9b345d0215270f1f3084e1b3080d24386cf1a446d01946b509f2c64c9f4684d9d4878f203864e163c74f20306ce1b4e5cc183a74d9c4278b2b3078e1b3080e1a3470d992c84f963668f18365921b3e80a953a70ca23274b9b3074c1c428cd1f3a68d1d3a6cd983a7109f4e5cc203680e993670f193c70d96366cc1a366cd9842610993a60e1e2e60f1b3e60e17 (by decide) (by decide +kernel))
    (checkedLeaf 672226368 96 0x3474f9d5a5cc9c3068d9e2e88ca04c692233484b193478c1d4a6ce193870e9a36651203a7cb173a70e1c3678f1d486cc1b366cf1f3464c1a3864f183864c1e3a68ca23868d9f3a7ce1e365ce1e349d11a406cc9c3870e9e3a690a1426d2a8307d01a3e74e9e3c6cb9f2ea0d9b2a74d1b3c54f213a5d09a2c5cd1a3470e9b4658c9b2c70b1c3c6cc9d367d11d3280ba03664d28327ce99308901b3674d17425cea1345ce992e6cfa3 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 673012800 96 0x3c690994068c22385cd9b3680e982e70e18385cb983678ba02e70e9a3888e1f3e60d1a44790a02a650204264c194e64d983464c223070d9a3078d1c4868e99386cd99345d01b326d6973064ba12e64f1b38711992e8ce98386d21c2e84f9f3284c1a2e8cf173660e9b3a64b1c3084e9e367cc9d3280c963060ea73270d9a3274b9f2c5ce1f3a78c98387cc1f38819184470f994068c193488f993c60e1b3a74f9f3264d183674c1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 673799232 96 0x2ca0d1c385cd1f3470c9c3664d193a78d1b366cc1f3064c9d446cc993e6ce9a369cf9e34a8e993868f9c3e74c1d486ce22387cf1e3068c9a3860f1f3090e163668d1a3c64ca13c98e9c4c81199346529a3a70f1d347141b3460e184a74f1d30695184270b983268e223898b1b4080f9f4468b1c3078d1a3064c1c3888c9c3c6cb233860f1a3470d9e3c6cd9c3468c1a386d01c3a69099465cd1e3868c993280f193875119507cd9f (by decide) (by decide +kernel))
    (checkedLeaf 674585664 96 0x3064e9d3e7921a3264e1b407129c4a68d993464e9a345d019306cea13668e1a408cf213a7ce963868c1b3668d1a5860e1a3898c1c5668c9c3068c9a3258d983270da7346ce1d329cb993c74e9c3888fa52a7d11f3a6cd1c3468e21566cd1e3a78d193898c963870b1c425cc9a3264e2040650183c68f1f345cea73858d9c345cd1e3a6ca9c3a84e1c2e78c1f3468d26326ce1b3c68da43670d1c3a70d1e3e58e1f3488f9c3674e97 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 675372096 96 0x468511f3650f9c6678c173884c194054f9e4458c98407cc205c60d9e4468f953864e17366cc9a2e58c20347101d3a6d0183e58e983c58c99345cf9b3660c98506ca9d3c55199386d1982a7521e3cbce9b3074a9d4070d1e3864f9b3a64e9c3270e17406119b325cd994260c1a406539c2a60ca43c79215306cc9c326501b40710a23e88ca03074e9f3e80f993e94f9b3c64d213070d9b3468f173a70fa64468d183c84d993480f99 (by decide) (by decide +kernel))
    (checkedLeaf 676158528 96 0x3869023487521a3a74f185088e9e3c68b1a4058f223264e97447d31f36b0b9c2c88d9d3858e273484d9e3858d26345cd1a3670e9b367cc2d3a7101a34a5122345ce18386cca83e5cc183668d9e3a95123467cf9d4c68c1a3c50f9d36791213674da5366511c3898e9f4478f1d2e68c1b306cd954e60f2032850183a6d3223680d1e3468f1a3a60d153288c9b2c64f9f3a5d3223498aa1364cd184278d203c8cb9b3a8cd213290ea2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 676944960 96 0x3cad11d4468d1e3874e9e4894f1a366ce1d4c6cb1e3a6cd213c78f193a70e974068d1c3878e1e385cb1a3864e9b3880f203a74d21346d0974264e1c3a613174678d25306cb9b3a694202a68e9b4060f203c5cd213c78c222c74d983678c27405cc9a347ce1a3278c1e38a15a4366cc203e90c1c2e54e9c3468f202a6cda33a6cd9b406cf195098c1a3a80f9d3468d9d50650194090da22e5cc1a3068c193664e1b327cd16345cc9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 677731392 96 0x4c71298325cd193870d983c60e9b3660d222a7d0203250b18426911a3454f1a4c64d1a306cf1d3458d1d327d0982e9101d346cf9a4e70d9d3a64c1b3e7cd1c386ce1c3e78b9a3c58d1d3674e1e2c74d163868a953068c1c3260c97366d21c3488c173aa8e9c4264f9c2e6511a4464f9a3474f1b3460e273c54e225858e9f3274f1b426cd9b3464d98328ce193074e193c6cf1d3c64da93e74d983e70e9a3661019325cc1d3c84f9c (by decide) (by decide +kernel))
    (checkedLeaf 678517824 96 0x307cf993e78d213a70b9d386d0193264f21327cc14386cc183678d993a6cfa2366cb9b2e68d20386139a347cd213278d9a3e64f203470d983a60c1c4c6ce993e58c1e3a6cf1b3a68c993860c1b3a7ce9b2e5cc9f3080d9b3078d9d4064e1f528ce173280e193a74d193c74d1e3c70f9d2e84c183a78d963078c213458f243674e973264d9b3668e96306cf194674ea03a70c21346ce223e7ce972e70d1a3c74d9d3870d9c4068d97 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 679304256 96 0x3664ea0368101e3468da13a80ca1388509a3e68d9e306cc973a8cd99386cd203674c1d3468d9e3a75099407ce1f3a94b9c3c74d1e326cd9c3868c9b347ce18348d19e3858e9a34754184074c1e3674c9c3868e9d3278e1f385cb9b4098e9c386cd982e70e1e366911c3068d20346501a3c6111b3084c983084eab306cf9d327cb9d386cd1a3c88f9c306cea23288e9d36690993680d9c365ce1c3c60e983468e1c2c6cfa0428cd1a (by decide) (by decide +kernel))
    (checkedLeaf 680090688 96 0x3864e993480f1c2e70b9d366cd203478b9f4e60e97385cc214074c1f387901a3864d2b3084c9d366511b308cd1d3688f983a68e183a6cc1a3460d9b3e6cd9e3a54fa83c58d1f346d09b3064b9b3460d1c387cf19384d39c3868d1b2e74d17328519e3c58f983270c983470ca03a6cba33a68f1a306ce1d3c70fab3288ea33e8111b3a7cc9b3a64d9734a8d9f366ce1e3e7d31a2e6cf193674f193068f9e4274c183084d983484d9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 680877120 96 0x3070c993e60e983c70d183068d214674e9c3678f1b387101a327121a4268e9b4a60e183a6cd9b3474e9d3270ea5307911e3c792a13884e1c3870e17366ce1d3860da13c60c1c50b0d20366cc963c6911930710a43450c17468119d3a74d9a40810a04658e1a3074c993468c9e345ce1d348cd9a3a74e1a4464c15325cfa1346cf193660d1c3a6129a346cc993470c9e3478c1d3470c97366cc9e3469098306cc1c3a6529e347cc1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 681663552 96 0x3660f1c3864d9f4070f98427d527405ce995274c24366ce964068f183e60b983e6d0993268da13260e994068d9c3870f1f3a5cd992e68b9c347d01b6890c9c3a74d983268c253e90ca13e64d1d4068e9f366cc1c3c70e993e58e193c5cc164294f9b388cd18326d21b386ce9c3464e983264d203a58f1d3660e263288e952e68e1a2e80d183a78b1b3468c9d3268e1b2e70c1b426cc984290e18366cc1a3e68f9e4060d9d347cf1d (by decide) (by decide +kernel))
    (checkedLeaf 682449984 96 0x406cf973260d9736691213a6129f3464d1b3678f9a3e7cd193270d183a70e9e325cb9d6c78f193670c1a547cd182e68f98326ce193264c994074c163074c9a3074ca0466cd1a32a0e1c34650184068b1c3a70f1a4678d9a3080f1b3c68c994c68d174268d99385ce244064e18388531c3860f1a3460d9b3470c1b38710183a68f1c3878c984270d1e3e84d1c3660c963a7d2183c90f984c6cd244064e9f3684f173670e1a4058b18 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 683236416 96 0x307cd1a367cc993668d163474d9b366cd173868e982a70d1e4270d9e4084c9d3060f973e78f1f3288f19347cd194268d1a3070d9b3864e183084b963868c9d3668b173a6101a347cf24346cb19368901c3884e1b325cc9c3a70c1e4064b19365cc9b3a74f1c4080b9e2c6d1993c60f9b3464e253a6cd1f3464c9a2c6509f3a6519e3268d1d3e5cd193474f9b4a88f1d4278f1f5088d983674b963a78c1d4268b962e78e18505cc1f (by decide) (by decide +kernel))
    (checkedLeaf 684022848 96 0x3498e1a3c68ba63468e9b3690d9d3c68a192c88f1d365cf19409cf1b3e80f18486901a3474e983888e1e36650223864e2836ace1b3a84e183a80e1f2c78ca42e8921c3c70d24387d41b3468d1e307911a3070d9d326ce9c3688c18385d0154664e99386cb203c8ce1b3060c993894c9c365cd992e74f98326909a3e7109d3468ba2328501f3668c9a3470d1b2c68ea12a68c173c98b163a753973a8cc983860c9a346cf213660f99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 684809280 96 0x3868d1d3a60d1a327cf1d4864e993270e9e4078d20389cd9f3e78c1b3064c1b386cf193678d194460e1c3280c9d307ce294480b993c94c9d3860d193468b193c85019367d1183454c2a345cc9b3464c9f2c6cf9a3e68b963c64e1d348ce9a3054d1b3658d18307cb9b326cd1b4064f993460c18366cd203464ba530710253e6ce1a346d31c3684f1c40a0d1c3c68e223a7cd9a326d11b3c70d1a3664b9d3a68e173878b233a5cc9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 685595712 96 0x407131f3474c193675098369161e3860f1b3a7921e367119e2e88ca03c8ce9f486cc9e36a101c3860f9a3864c1a346d01c3c70d99325cea3306112b3868e1e34791184084c98365d11f3c6d01f3e70d983a6921c2e7911d3068e2236b0d993678b1a4c78c1e3660ca54050e1e3868e9838690213c610183e70e9a3c64d9c3c7501f468129b3a80ea1325cf1a365cd20387cd1a3a5cd9d3660d9838acf19347901e3e68f1c4874e9d (by decide) (by decide +kernel))
    (checkedLeaf 686382144 96 0x3a58f193e68d193080d993474c173068f243884c9f4660d9f3260da2306cc9e386cb1c3e74c973664d1d3a750a92e78d9b3e74c9c38a4d9a3868a1c4e6cf1a3a7cc1a3a6901f346cc9b3a9101a4680f1a30a4ea0386cd244678ba73eb121c3a5d0193860f9d3a60f1b4a60e183a90ea63478d1a3668d175664e1e4a6d0193a64ca838650a43a7cea43470c9b3268c1a3080e953a64e1f3674e9d3475117307cd1d3c60c9e2c74e97 (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 687168576 96 0x346cf163470e9b3c84d984670d213274c963c60c9a2e7529e386cf1c3668d1c3a5cb173680e194284e1f2c6ce96307ce193288e9e3868e9c2e58c1e4874d1f425cc193a68f1c3474e98347129c5a64f1a3060f1a486911d3a90c9c385ce9c3c78e193480d1e3e70d19327cf9a305d01e3474f9f3e60e1b447919c389cca0327ca9f3a60c193488c993284e97345cc223064f9a3070e97407cd19387ce9a3a64ea13484d992e88f9b (by decide) (by decide +kernel))
    (checkedLeaf 687955008 96 0x3870f9730a4c98327ce183c70e2a3c68d1d365cd1c3a68da03a64e9d387d31c3088e1b3070f9a3c7cda04454e1b3c68f19428901b365cd1d6c60d1b2e6cf234c9cc1f3c78c983870d993a78b1b387521b3468e1f366cc9e3484e96346cd964660da53e60d1c3264ba23e710a3329ce9d3468f1b407121b3e6cc193874e97308121c346cc1a446cb194a70e9c4474c9b425ce1930852a2307909f3a78e9d508d01b3868b1a346909d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 688741440 96 0x3270c9e306cd20346cd9a3a791204278e23327cf1f3a5949a386cc9a427501e346ce19346d0983070d9e30750183c64a9b3460e1f3664da73464da73864c9d3480e9f3060d993a7d21e3e50b9b3868c9d425cf1d3e6d8953a54e1e3e70d184464c9e2c7139c3c70f1a3a84d194274c1c426cf993e74e983a6ce9c2a5ce173670e253864f1b3670d9d3464b173278f993464e193a751973260b9a3c84c1b3698e9f3670d9f3e64e1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 689527872 96 0x3e7ce252c8cf9a3689094406cf2030b8d28385d69b347101e406cf9b2e7921c366cf203a60b1a367d11b3664d1a3e74e2b3a7d31c308cb9e3674e1a4c64b1b3c65019347ca183e6d3192e68f1a3a6939c306901c366cc9b3468e9c4660d183c60f19347cc983270f9b3a60c9b2e68b1b3c7501f4098c22428cfa13264e1a348cd1a446cda12c60c9e3a70d9f3068c9b386101d4068c974874f9832810983a84f1f327cb9b4664e2f (by decide) (by decide +kernel))
    (checkedLeaf 690314304 96 0x3064d9a3290d1a3068e193c60f983680e9a3074b1e3c6521e3e70f1c4a850a2369109b3a68e9b3e64b24368ce983684f1a38a0b182c74e9e2c7cf99346d19d36810993c5cda136690233060aa23470e9a367cc193c7109e306ce963a5ca9d346511e307911732a0f18388929e3a78f9b36791193a78b9c5870d203c610233e74b9a425cdb43a6cf192c7d19b2e70c9a3a6cf9a2e80e9a3470e224268e9a2c6cc9c3e74d1b3c89417 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 691100736 96 0x306cd9b3e74d993c6cd173670d9b426cd1c34711983a5511d387129c3a64b993c7ce9a3c7d0213a70e9b3870c1a3878e193670d2d3270c9a3494d9d3c712a13880d99307cc183460c973e6cea74090e173860c1b3088e163a6d124385539f3e7cca03274c983278b173a5d3a22a6cc1c30b911d348cb203858d193864c9e6260c194278d9e2e70e202e64e1b3c64e22306cd1e3470d984080d1f487cc9e3e7cc1e2e64f972e60e9c (by decide) (by decide +kernel))
    (checkedLeaf 691887168 96 0x3660d9a346ce204074c204678d9d38a8f993c84e973270e1e406d3182a60e1a307ce9b2c80f172e9d1a44060d9d4064e1d3e80e17427cf1d3474e9c3070ca3425cd972e812173284e1d3c70d993460d1b3674e9a2e60e212e84d994668c9a4c74d9e306121c3464f9f3a60f173678c173a8101a4464d9c425cd25385d019385cd9e3668f9b306cd1b385cd183a6901a3a94f993c64b9b3c74d993a64d9d3478d1938690983a78e9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 692673600 96 0x3c54ea03264d163884f1b3860e1a3880f9c3660f242c64e1d3e74f9a3464c9c4664f18325cb1e3680c1a3074d223474d1f3a70f1b3490d1a386cd213678f1f3660f9a2a70d9a386d0183468e1e3260e992e64c1c4270d1d2c80d1a3a70d9e3064f9d407d0213698f234e80a9f3660e18386cd1b4264e1f3c90c982e5ce283658b9b3e7d0993e70c9b3258c9b3074d1d4458da13a84e2b4068b993860f1c3268d1a3294b9a326d31a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 693460032 96 0x3a74d9a388d01a4c88f1b3a691203470c99425ce1c3468c9830613233868e223c74f9b3a6cf21407cd9d3c810a83a64c9a3464f9b3678e1a3464d9e326901b3c60f1d4e70b9b3a58d9638710b13478d1c4084d972e711193874da04674e173e68c1f4854f9f3074d9c3460c223060c9a386149c3c54f1d306cd9e3470d1a3a851213664c9f466909d3464d193a75120365cc9f367cf215274e9d4070d1f36611183084d1f2e7109a (by decide) (by decide +kernel))
    (checkedLeaf 694246464 96 0x2e7121b3ea4c1c3c6d317486ce983a70b99368501b4268da24674d9a3074e9e3078b9b3278c9d5660e1a4a60da34a6cda03a70ba7385cd993268d183868e1c2e719183660e1a4260e16328cf1b366ce9b387d01b34a0e17328909c4078c1b3060d173860c1b3460e9e3268d9e3458e1e2e6cc97327cc1a3a68e1e34810a42a70f182c70e1b2c750a12e80ea33864d23386cda13e5cc213468c9b34692203c7ce1b2e60c9b3e7cf98 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 695032896 96 0x4674f1b2e70ca53484d1a3874f1e3860e1f3e70c1a3874e1c507919d405cf1b3864d1c346919946611193c90d194464f1e3a6d01f3e6cd173e80c9c347cb9d365cd1d3a8ce1c306cd1c3268d9b4468da24278c96427cf193e5cc1c4a6cf9e3a6521a4470d1f3288c9b44698173260d972e74e9e3c60e9c446ce9c3c88d9a3e90d9a307d0992a60d173480e1c3e70f1f3c6121932793166654f982e6cb9e2c7cf2130712a33088d99 (by decide) (by decide +kernel))
    (checkedLeaf 695819328 96 0x44a519c3a68fa03e70ca73078ca12e6cc993a7cb18386111c386d21e3668e9b3484c1938851203284b97348149c5660e9d3a7121e345cd1d3e68c1b3a64ca5387cd203a64d193860b9e386d09b5078d1b3870e1b4a60e9d3680e972e80c9d3458e1a3260b963c7cd173c70c172e6cd23387909a3670c9f4864b983870f263a74f1a3275119445cd9f3c64d193e692182c6ce1b36610993268e233860b1a3870d1f2e70e173674da1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 696605760 96 0x345cc1e4264f1d3478b9d3464c9f3074e1e367cd283668d1e3c64e1f3270c9a3264d1c3a6921b2a58d15346cc193670e9d3c797993468c1a328cea13868d1f5864d963264c183264ba13c68f9c306ce9c3274c1d3a78e9c2c68d1c306d09d3264e144c68c193660e9f3868c9b3c9cfa04c60e203864d1b42850173468e1f3258c1b3664b1b42790213280c1b566ce1c3a78c9a3858da33a5cf97346cb1a4658e204e60e1a4468b9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 697392192 96 0x3650c194074f28345531e3a64d9e3460f1c3260fa13068d9c3684f216655025427521a2e78b9d3074b1b327cb973090e1c34752983460d963e7cf1a3888e9c32990a13470e163c8121b409cd9a3a94c1f4294e183094c9c3e60f202c711a14874c1b3a64d24346ce1a3464f99566cea33a7d01d3260e1e3e60c993070b9b3688f1e4864e97347cd9b3460f27447541d465cd223a60f1a3a74d9b4064e1a3264c1d4464da03865398 (by decide) (by decide +kernel))
    (checkedLeaf 698178624 96 0x3a7101b4074d9d2e8cd9e3464f1d3470c213a650214068e9f3c5ce9c3690c973c68e1b3a64f9a4e60f1c366511a346cb9f3668da13a64d1d3a70d1c3a74c9f3a5cc9c3468d983678f1d3a6501b305cba132791203e7511b327cc194a7cf183468d1e4a6509f3664b1a3e58ea43c70d99386ce183868e983068f1d3270e1b4278da4306cd1e3a74d9a327cb9a2e5cea53890d9a346d19c3c74e9a3a58c963a6cd9b3478e1a386921d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 698965056 96 0x4264b1b3a60e193694d1e3868e282c68d1d3e70e193660e973474e18427cc9a3678c2734991a33668b973c84d9b3a6cba12e64d9b326d2a6406901b3078c97306cc1a325cf1f3290b1e2c64f1d3078e9b2a70d1d3868f9a2e60f1c3a610193c70ba03874d9b4474d9b346ce163878c9f345901d388101e3464ca03658f9e426cf9a3c9901e3660d9c3a84d173470d1940790993c610234268b993668e9e2e70c233c7ce1b507cc9b (by decide) (by decide +kernel))
    (checkedLeaf 699751488 96 0x3a7cd1a3298c1a325ce99345cea24288c193270b974464d1b5264e1b3c70e9a325cc193860f243c8ce1836992a42c60c1f3c68d9b3c60e202e74d9c3a78b993a74c9b2e78e1f4664d993884c1c6274d9a385cca3406cf974884ca23e78e9b4478f1b425cf1f366929c305d39e3088c1d3070d154250d1c3068e1a3280d97387909d4464d1c3690c194674d993864e1b3c8cd1a3460f1b546929f3274c18368cf213c6cf263060c1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 700537920 96 0x3264c9d3698c16365d19c34652a03670f1a386cc1a3e6cc9a3670c963a68c29327d11e3a80ba23e80e9b3688c1d347ce1b3094da04470c9a3064f21345921a3a74f993264ca13a5cd9f3c88d994264d1a3084b982a6cd1634690183278c9832854a1385d21b2874d9a3068d9c3a78d1f38790994264e9a3a64d1a2c60e183258c18307cd1a3c7d09f366501c3688b9f3860ea33e8101f2c70d1f3c64f17387cf99386929b3668e1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 701324352 96 0x3c60f1a2e70d9d366cc9a386101f3460d993864c1f3664d98346d21b3258d183068e9b4878d983490c1d326d4973670e9e3c751193e64d1a3470e983a78d963468da33868d9c3a6cd19346cf992e60c9b4860f1e3068f1f3468e1b5078c193070f99386cd9b2e7d29a3e70e994074d9a3c78f19388519a3e58f193a5cb9d2ea8c9a3474ca22e8d0993e8d4253874c193c6d018367ce9f3668f9c3478f1b3669025445d11b4680d1e (by decide) (by decide +kernel))
    (checkedLeaf 702110784 96 0x387cd9e2a78e9a3a6cd98346541e2e68e273a60f1b307cd9a325cc233c7cd9f3270e223664ca23a64c973a50d183a88d9c3a8cc9d3a6119a38650232e88da03680d9a306cd1d36710a0345ce1d3aa4f1e2868d1d4470f995468d1a447cd1a308cf1e348901b2e7cc9b3274b993688f1b3668ca040693203070c9c327cfa13c58d9746711203668f203268d99426129e34710193c88f19366109d4688d9a3260c1c3664c203860f9e (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 702897216 96 0x3e7d11d3470f1d2e88f9c4270f1f387509e3478f183a70c183674c98389981d467cea0366cc213a64c1a328d0194664e213064d9a3c90da0346101c366cd1a3670e1b3468d1a3e6ce193460f9e3068d9b3268d213278d9f44a0f9832713a7386d21c3a60e9f3464e29326cea13464ea04870d993680e1d3470b9d426d7163860d1d3e6511a3868c9b5868ba33c74f9736710174470c183868f97567ce1e2a610993a6cf9b3a6ce1c (by decide) (by decide +kernel))
    (checkedLeaf 703683648 96 0x2e5cd9f3a6cc984c68ca33478d183a6101b3c7511a2e7111d3a70d1c3868d1a3864c9836593193470f18347d1993468b9b3480f1f3470c1a3a8ce9e3260ca03858d9a326cf9d306ce1c3e54b184e68e9f2e7cd173878f193860c1a2c68f9e345cc203664c9c3878d9e3c6ce1a3c60ea43078ca53460e9b4074b953c6901a3888d1836750183670d17367cc963e791ac426cc9d3a80e214058c9c3c64c973a60b98367cd1a3c68d96 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 704470080 96 0x2e80f98306cc9a3c78e9d3a74d1b3c6cf17348cd9b2c60c1b3e9cf1b326501d3860fac2e68f9e4a7cf1a345cd9c388ce2140611943484e183c6cd985064d9d386d19b36550193c816183e64c973c5cea03858e9d3e6ce19487909b3c84b993c6cd9b2e60e9c3a64fa04288f1c346cc1f3a6cd183e88e9f3668e9a3690d1a2e7cc1a2e64b173c5ce9a4278d1b3260c9c3278e193474c9e3c74d193880f993c68b1b3060d99386d01a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 705256512 96 0x4074e99426921b3480b992e68f9b3e64b9e3674c1c4454f9a36a0e993a58ba0385cc1f4c74f1f386cf1c3a6961c2e6cc9b3e5cf173478d993884c9b2e5ce9f2e64c9a3268d1f4a8901b427909932bcda13264e1e3a7cf1a3674d1d366d020366ce19326ce9c466cd9a3a68d1e486919d466909c3860da03e7cb993e7cc9a3a6cd184a6cd173c78e1b3270d9c347ce1e368cb9a4c6cd964484c9c2e94e253478d1c327511a34850a7 (by decide) (by decide +kernel))
    (checkedLeaf 706042944 96 0x38710203468c993a78d1a3280e1b3274e203668d1d5070c9c3c68c9c3a74d183c7d0213268d99347ce223868fa03270c9c3660f233e8511c3860e9b6060f973e80e993684d1c3a70f1a3a5cd1a3270c1c347539b3260ea43a6cda3347109f3e7cc9e34791a1366cd1a386ce1a3868f9d3674a9c4698c9e3c64f1e2e64d233c88f9d3264c983688d963481219325929b5474e21385ce1a405d09b4074f193a80e1b2c60c1b3c74f1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 706829376 96 0x3080a973674f1d4278d2030c129f4e9cd9a446cf203670b993270b9d3668c193660d9f3660e1a4c60f993475423366cc1c3074ba03470c9b366519c30b4ea338692a13080f1b4070c15366d1203870d9c3268c1c3274d1f36594212e80e1c4268c9b385ce9d3e6511d347901c307cb1c3674d1b3664f1b3080d983c64c1c3870e1a4858d9b3c7cd1b306cd9b3464d1a3a68b993074da0546519c427d01d4064c1c2c74d1f3674c9f (by decide) (by decide +kernel))
    (checkedLeaf 707615808 96 0x2c60ca02c6cb973a754233294d194c8ce1e3c6cea42e60d1c326cf163eacc9f3a84c9a386ce1b3a58d973c6ce993670f1b3860d973468c9d3454d1f3078c9d3460c993458c9b3060e98388501c2e5cb1e3294f9b3c60ea32e7909e2c68ea0308cf993c80d233679099346d19a385cda73270e21369cc1f3468f9c385cc1d3a68f213e6ce1a2e8cc17305cf1e3a7929b3a7cb9b3c60e9d327501a345921f3e691983894d9d4088f1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 708402240 96 0x3e64e213c84e1b3080d9c4668e1d3674f1d2c74d9644791154474d9d3470d1a3098c204c5cd263e60c223c64d1b3674d9c3464e983e60e183e80c9a3274c1e3674d9c3a98f193268f163870ea440690213a84d99346cd982e68c203478e9b3264e1b3280b9f3870f213c74c203460c1a3260e19427cc1a466109a388cd953a5cc9a3674d9c305cd203268e1e3470f9b3e5cd1f466cc193660f163668e214864e192aacc182e80d99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 709188672 96 0x3c78e223468e9a367941e3e84d203e68f9d3e78d194a70b1d345cc173c78b184458d1e487cf192e652a5426cb983a7cf9a4e75218368109a3298e193e64e9e3464d1d3874c993868d9d3c78d9d347ce1b3c58c993874d1a325d21d2e80c96387cd1c3a80e9b3880f184068f9d2e84da13c9141c2e70d184278e284460e992e7cc9c346ce9d4060d993268e1e366129a3268e1e4688f1b3e70f983c5cca43664f22346cb9c3064e1d (by decide) (by decide +kernel))
    (checkedLeaf 709975104 96 0x306511c2c5cb1d3268d993a78c9d2e78d21608ce9c5264a983c74d9c3278c193860b213e70da13a7509f3a64e1d3478f19405cc1f3260da43664f9d4888c9a3464d9c3458e973460c1f4e68c994280d1b4078f1d545cc1d3664f192c60d9b4ea4f213274d1c3688d9a3e68c9c2e70d9b2c6d3983668ca43e68f9e4a74d193a70f1b2c68e192e64d1f406ce19326911e3460f9d4870e19385519d486cb993c60d9d3670e1b3864c9b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 710761536 96 0x3864f19447cc9932691193a5cd183864f9a4468c9a3e6cf193464f18346cb9a466cb1b2e60f9e34712193868c9a3490c1b3c74e224c5cc9e3864d192e6ce223868f203e60b1b427181c3484d9a3a712a33a65017487d3a23268a974664d9d3868da33668f9e2c6cf184c90d1b3e6cb9e3a70d164470d1e3e8cb1c4454b9e3a78d9b446cb1b3e5cda0385ce9a4690a993264ea74258e154684d16365cd263a61099366cd9f346cd9b (by decide) (by decide +kernel))
    (checkedLeaf 711547968 96 0x3a68d202e54da83c78d1b4478f9c3858e98365cb243090e9a3a64d9c2e70e983460c183874d983a64c173a7501b2e64e18387d2983074f173478e1d305ce9b3a68c9942a8d1a3a64e1b565cd19466cf224064e1a3074d975468d994e68b973474d1a3498fa8487d09c4a60e993480c1a327cd9b3064f1c32950174a64e973868c9b3468c9b34812983260f233284c983660e1a3a5cf234668e973a60f1a3c70d1c50610a43c60b1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 712334400 96 0x3c70d9b3268e984078d183680d1f3468f1d3668b1b3a70f1b2c6cea03674d1b3c64ea23474e2b446d11c366911f3a7cc9a327d0223864f143c70c192e7119f325cd1e3260d9e3a78f203074f97386cc9d36591993468f1a3e6109d388cb993e70c9b2c70d9b3884b172e5d0984260fa12c60c9f2e60d1a329cc993c70c9732851193874d192c6cc9d386cd293674d99308cd15346cf9a4274e1a3290d9a3a611183864f97308cd1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 713120832 96 0x36792173064aa23a7cf973878e193c80ea83e54c9b426951f406521b3670e9b4060c9c3864d1b38a0d1e5a74e9e32cd4214870ca23464da54674c9b3a78c9e3e65022445cc9a4090e1e3474c963264e26388101e3670ba23474f194470d1a345d0203270c9e3894d1b3694e1a3a6cf203074e1b3a80e9c3a74e1e3670e173e70f9b3e6161d3674e1d366cfa14070e1b3e6cd18326ce1d306499c4280c1e305d1a23c68c1b3664f1a (by decide) (by decide +kernel))
    (checkedLeaf 713907264 96 0x2c60f9b4c78ca03a60d9b4868e983280e96347cb993880e183864b983260e9c3868b1a3e68c1b3a64d1e426cb9c2e70c1c3e60c1d3260f1b547509c3a64c1d30a0d20349cd9a3c5cb1f3c6cc1e3878f9d3078d9d3a691163868ba55688e1a4470e9b4474f193e5cea53468b994c5d319346cc1a3274d184e6cd983674d1d3e6cc982c7cb9c3298ea52e6901e3c8cf983c60d1b2e6cda43260b98367cd9a5a70d203688f203884f9d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 714693696 96 0x3274da02e6cd993664c98346ce9b3074d9e346d19d2e70c9744bcc984070e9e3e64b183288f963469219427d11a3e611a4446911d3674b992ca4c9a3e6121a4474e9a4270d9a3e68e184a70b973070d20448cd1a4079120408cd9d2e5cb255894b9e347ce1e4e7cb182e6101a3a74e1b3870c1c3a68da03095096487d01c3c7cd9836611333a80d9b428cca63070d9e3c691182e7cf9b3868c9b386909a4280d193a7cb993e69299 (by decide) (by decide +kernel))
    (checkedLeaf 715480128 96 0x2c9cc183e60e183864e193c68c9b386cf1c3a74d9d3c58d1a3480b983858c9d3c74d173874d9b3280e9f3868f9c2a6509f3a68d2430691163080f193280d1d3464da2489cf1a2868e9a4c7cc1b3478f18326d11a367909a3898d9a3480c1d3264d9d366d0193a58e1c36690193088e972ca109f327cd172e74e19368cc194eb8e1b3c84f1b3a58d9d3480ca03c60f232e70e205058d9e345ce9a3064e9b32ace9e3c7d020569ce9f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 716266560 96 0x3a60e1c306909d3e80c9a387901b366cd1e3268f994470d9e3a84c203c70e9a3680f183468f98325ce153458d9b369919a3464e9d3670c963e64ea13274c233290d9f407931c2e60c9c328931c4270e184478d15406111c346cf1d3e6d0983074c1c3860c1b3c68e982e68e98328109b4684e9e3c78d9c2e6521a3668da0386939a386d29c4288b203060f23345cf9f387119a2c64d9a2a84ea03a6ce19346d11a328cfa0425ce23 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 717052992 96 0x306cb9c2e74d1c32790993674ca73a70d1e2a80f1b3064da03e6909a3460d97346cc9a445cd213c8cd9d32651963064d9c3a74f193668e99328cb184a64d9f446901a327901b3074e973088b234060d253674d1a367111d347cb95307cd22385ce18345cd9e3478b9e387109b4864e1a3ca4b983278c1a3a78d9b3868e1d3c5d2a43470d1a3881120469cf9f408901b3068e164074f9c3478c193064d222e7cc1c3e84e9b529d019 (by decide) (by decide +kernel))
    (checkedLeaf 717839424 96 0x4270b9a367ce182e74e9e347d11c306901d385cf1a3670d172e68c1e2c60d1b3668f9a4670c17346cd9c4a58fa02e74c9a346121e3c70e203a70b9a347cd1c3874b1b3884d9b3898f183088e1838710253a6901c3e7cd1f386cd9e5464d9d3868d9c3060d9a3858b194464c9b3878e9d3264d1c3e753a33868c1d3690e9e3e78d9c3a64c99367ca9b386d09a346921b3e84c9c3474d1d38a8f1c3c68e983478d953a6d49d327cca3 (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 718625856 96 0x4294ba03690c9a6888f16308cd1a3070e18406109a3274d974074f1c326d2973294e9836710174060d163864c9c3074b9b3278c943a84d1e406d19848655264468d183e6ce9a3e64d98407cc9d4288d1b3260c972e6949730611a12e7509b325cc9a3e70e993e58e173858f96386cd973c70f173a54c9a446cc182e64f1b3274d19326d1223870b9b346d2213e80d1a3a6ce1b5260f1b386cd1b3a7109f4268c193680e1c3868e98 (by decide) (by decide +kernel))
    (checkedLeaf 719412288 96 0x2e64d213264d183e64da14a60d193458f1e326121c3a613993a94c9c3e78f9c3c60e203868e173468e9c3460c973860d9b2e790183480d203e7cdab4060d9a3874e233498b1b3a68d1d4484c9d3664e173c60d154084f1a4868d963a68e184a690973668e1a3284e9b3870c97346cd9e4478d9c326ce1b327ce213070da3346501d4e6cc1d386cb1d3e7cd1d32553974080d173278d993e951203660e1e3458b973860b973c64e9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 720198720 96 0x2c6cd98445cd1b3870e194474e9a2e68e1d3858d183e68c9f46713223874c993a6cc9d4870d9f3470f9a3470e283c68f9b3878d193a88ca23c74da42c68e20346cd1d4a6d1995e78d9e4474e9a4090c97366cd1d366ce1b3e58c9f3e74d974464d983268c9936a0b1a4668c1a3a6d2193254e193078e1d3660f2738a12983e60c99406501b34692a74270f993a64c9c2a70c963c6921a3680d213869018388501d3c7101b326521e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 720985152 96 0x346cd1c387cd1c30790183078c9b3260d24387ce1d4a90d173c78c1c3c88f202e68d983288da0346911c4a64d9d387cc9b4084f193468f1c347ce9d3868c974060e1b3070d993470d1a3a80e193a6ce9a387529b4084c2534651173860d1c4080e9b4878d973674e1b346cb9a3e78d18326cd97307cf1f3a70c9e3e64d1a5085197327d3984c80ba13678d1c3478fa03274f1d3090b9c3c6111a4460f1e3c692183670e1e4278f19 (by decide) (by decide +kernel))
    (checkedLeaf 721771584 96 0x3a64c1c386101b3468b9c328101938690993e75022327531e4068c9a4068f98366d01e3a5d1183e68c983868e1b3a94c194860e1d327cea64084e1c3c7d022406cfa8386cc983270e1b3468d9a3a78f173870c1b346cc203a68da4367ce173470d9e4274f1b3684c98347101f3878d1b2c88f9c2e68c99406cc163868e2538b0d17388cd1d3c80ea13c8cda038753963668e9f2e70b1b3264b983660d983694f1f4098d17487cd19 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 722558016 96 0x6664ca2366511a306541f4491026366ce973a68c9e386cb9e307109d3268d1a3270e193a60c9c447cc19445cb993858ea13468d1b3469018346cd9f3460e9e426921a487519a4264c1d3464c99328d01f3688c193e78f22406cb1b3a70d1e3460da04280d993478a982e6cf243e5d1ab347d11b2874f9a3c7cc1c306ce173268c9a3c64f22406cd1e4c78d223674c9e3871399406d01a3470e1d325cc983064d9e2e6ce193858b9a (by decide) (by decide +kernel))
    (checkedLeaf 723344448 96 0x348101a4070d193c7cd9c2c68d1d3664d1c405ce1c3080c9d4670e1e3668e2b3078c203278c1e3c851253870e9b3a5cf2134710143058d9a489cca03e70a96347d2194294d1c426cd1d3464e993a78d9c346cf9a3274fa73a6cd9b3c64da1427ce2334650983a78c9a3070b9b3864c182e64d162e6cf953264e993660c9c3e6ce97406919d346ce1b3a68e9e3a64c1e3660c9c42713173a891a23870d1b3a60d193468d9b4474d98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 724130880 96 0x3ca4b9b308cf1b328ce993464c97386931b2e68d9a446cc213874c9836710983270d1d3468d182c60c1b2e60b9b4058c9d3a6cc1a3478d1a3264f1b3474b1f3e61220327ce9c3e6cc9f4278c183660c9f3070c973460e1a3478d96367d09e426d09d348d0994264c9d4674c1d3258e163e64d1d3274f193e68d983c6cc9c5078c1d3068e233e70da03468d182c6d21c3c74d9b3870c9c3668c9d3c68e9a3274d173668d9d3270e9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 724917312 96 0x346911c386cb173270f293e7cc1a4458e223a68d9b2e7cda13678e203a6d417328cd193668d1b4a78f9b3260d9a3068e9c346d2183c88fa2309ce204458c9c4a74f202c74d993c74d193068f993a5ce174674c232e68e193894c992c60c9e327cd1f3a78e1f3268e99346cb9b4668da13868e9a3260d1b4064ea6326151f3a54d153268e193270e9d3668d1e3678da13288f1d3a7cd9b326931e3270c1e3264b99307cf9a3070b9b (by decide) (by decide +kernel))
    (checkedLeaf 725703744 96 0x4078d1b4068da2367cd1e3068e9b3278e97366109b3460d1f3694d963a8ce1f387ce9f3e70c20308cd9e3a6cc9a4288b172e84f293490d9a4a8d21e4870d193074f20386cf9b30650983480d99307cc1b306cd9b406ce1d3280f174074d183a60e183090c9c3a6549832650993670e9c306509a368cd9b3864e183c78d993e60d23345cc9c346cd9c307939c3660d9b2c70e9c2c7ce173e7cd192c6ce203874c1c3860d9a4284b9a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 726490176 96 0x3884d234c6cc1a3c7909d4260c982e6cd27367d31c3e64f1b3464d9d4a64aa1305d0204a74f203260d983880f213e7ce9c348109c3a6911b3670b9d4e70e993074f1d3c70e9d3874c194478f1a327d11b365511934692a6446ce9c4e78c183864b1c3a64d9b4074c253084c1c3660e983470d984268da0405cc992c752ab387cc1a3e88c193c78e1c3478a1c4468e9c346cf254088ca63858e1a48c8e95366cc9d3684d1a3288f1a (by decide) (by decide +kernel))
    (checkedLeaf 727276608 96 0x3064e1b3e8d11e3480d183060c1d4070d1c306cd983470f1c3464d973c58d1c2e60ca43e90c1b307109d3e58f974668e9e366ce1e3a7101a3c68d983e7d3a53864d1a3654d953058c983864f193ca0f98307d51d4668d1e307509a4a750993c78f1a3a74e214860d9c2e94b98405909b3868e1d3484d21466521a3870f9e3e7901a385cd9e4c6cd9d385ce9c3264fa03674d9c3c60d182e60c18347cd9c2c6d2a33664aa03c64b9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 728063040 96 0x3864d183868f1b3664d9a3878d1b4688c98467ce1e3860c983894c9f2e64c1b3474ea0366d51842710994480c203678e9b3868d1d426ce1a408d0993870b9b3c78f202e70e993288c1e3470e192e6cd9b3880d9b386cb953c88e193880b9a4a74e963074e1d3260e95306519c2e64d993074fa6367cf1a3668d1c3c7d0993070e233668e9a3a74d99348cc192e6cf193864b20306d0194e58f964a610193e68f1d3a6cc275880e9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 728849472 96 0x3680ca23290f1a3460ea34650e183e5cc9e3878c9a4278e993e64b9b3478f9a3080d163c7ce194268d9e4060d173a5cd193a68d1d3678e1c3a6901b3468b9d4074e183260c1936690192e78c1734a11222e54d9c3a68f9a3a70e9a4a7ce172e6cf993874d9d4274b173a68d98326501a427501e408cf1d3888c1a426d0183e74e193c5ce1a3864f9e3270c223a54baa346d01b32850a63478d963a64e253c78f9b3664e1e3078d9d (by decide) (by decide +kernel))
    (checkedLeaf 729635904 96 0x3464e9f3274ca0326d0a4306cf1f3e70f983070d1b3a60ca03478b973468d9a3264e1b367d6963470e183c6cc203a64e1b4068d9e3884d1c3a74fa43860e1b4464d154064d9b327111a5668f1534a8c9c3a5d9203458d1c30612983870ea25084d1f367ce1d3268c1e3268b9e3c70f183c78c1e325cc194858c193464d963e70f264274c9a3c60f183478d9a3478d1c2e892a04068f993864e9c30811223298c9e4c6cd9f2e64e99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 730422336 96 0x366901c4478e9b3898d19407909d3858ca3305cea03670e233c58d9d326cd183278c1d328509d3074d19386d01e445ce993c5cf2338752173e80d9f3268e1d2c70c1a387d2203688d223c5909c2a78d1a4278e1d2e6cf234454e164060c9f2e64d173668f9b3668d19309cda2386549a3c6d0193468d9b3464b9d4694c243868b973678d1b3c68e96386ce9e365cd9b3c6cf9f3a5129c3a7d39c3c8cc9b2e64e9f366d31d3878e24 (by decide) (by decide +kernel))
    (checkedLeaf 731208768 96 0x429501f3c68e19386cf1c2a68e96366cd96366129d2e8cc9f3274d20505ce1b2e690973678e1e3a6cc193c6cea02c5cf9d3664da33264d98366901a446901b3ab8e1c3468e983874c9c3468d1f44694192e510183074c9f3870d9d3474b9d3274f9736610a53c84e993874e254670da03cb4f1b3a6d01c3464e1c3660d1c3c70c1c3460e19386d49a3274d994254f983a790993c5cd1a3a64a9a4060c1d3284c973a54d1936750a2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 731995200 96 0x347d09c3264c983cc1a183484e1e3674e233070d96427cd203670d9a3460c9d3460e1c4470c1b367cf9d326119d3064e1e2e84b9f3e6cf1b386ce983680ea43e60c983c6cb9c3474e192e70c983680ca32c78b253a80b1d3664c994e68f21385ce9d4054d1b407cc9a3c68e183c68c213664e983e68ca33a64e9d4e6ce993a74fa12e68e24366cd1b3674c9e3c78b9d3a88d194670c983868c9a2e70c9f4670e9b348101c3a74c1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 732781632 96 0x3a74e992e6909f386cd1944811204258d1a3a74d1a2e6121d3a6cd9a3468b993078d9f3a58e333c60d1f305cb9d345ce1d3a95199425cd9d3a7cd1a3a5cca92e7581d365cc9f2e6d699385ce1a3068d184284e1c3c74f153c68c9a3078d9d3658c9b4264d233e6519e3458d992c64e9e407919e3060d193660f9c3074e983670d1f4264c9b3a5cc9c345ce9b3e70d1c3c6cd9b3c5ca973a74d1e4864c1f3094ca13459119387909e (by decide) (by decide +kernel))
    (checkedLeaf 733568064 96 0x3064c9a307541a2e68e9f2a64ca23888c993660f163e88b9f389d01a387cb213c74e19506cd203c60da04a68c183c74f17306cf9a3ca0d183e58e9e3a7cc1b446cc1a3288d193a60f1d3084d194484d99405d09b3c60d993688c9f4868ca3388cc983658b9d3664f99387911f3070f9a346cd9b466ce1b346cd1a3868e1c4464c18326cd183a7cd1736590984064d9a307d21e3c74d993680d193484e983270f9c447cd983454c1a (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 734354496 96 0x2e68e1a4874d9a3c5d01b3874d983a60f1b465521b3e74f2134891182e84c1a4464d982e78e1e3e691203864f214664f9d4260e1c30750193678c9c3268e1b3864e9a2e64d983274d1a4288c98387509e3280b213470f1a3468c183c64c9e34710a0346131d3878c1d3a70e9a3678f1c3060da33a5cd973260da04068a9f386931b2e60f1f3e68b9a3270d9f2e78b9c3a78f9d3668c195084b1f346d0174090d1a3c70d9e3875720 (by decide) (by decide +kernel))
    (checkedLeaf 735140928 96 0x326ce1f4060c973664e9c3474c9e3465196345ce173c68d1f3674c9b3a7cc993468b9a386cfa0446d41e3680e1a3278d9a3874e993284d973488c9b307cd973491020366cd9a387cd9e406d0184a7cca03e64f1b3678c223484b9a4068d1a3c64b9c3684c9c4470d99445d096348131b3860d204260e182c793193a7509a368ce993e78d203e80ea16058d1a388cfa0386ce9f4288f193e68c1f3268d9f3888d18425ce1b466d236 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 735927360 96 0x3264b9a5674d1a3070c972a68e1a385901d3084c9a3480f1b3860b9d325911d3c6cca13e68f9a3264e1e3874e9d3870f183878d1d3c80d9a326d11a3c60c9d3c5ce9434711962e70d973a853164268e193c74c983260c1e3678e9a325cc973c6cd9e3a6cc9d4078d9f3484f9b3668fa63474d1c305901b3670d232e64c243270b9b30c0c9d3890c9a366cf9a4864ea040951973c5ce1b4464ca63260f1c3480e9b3878d1b3e68b19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 736713792 96 0x3868c9c486161b3e68d1e4870da44490e9b2668f1d4a74ea43c8cca1306901b327519c347109a348ce193a74d9938950a4385cd993268c183864f1d4664b972e7151f3c6ce18387cf25386cea35260fa64c64f1a3474d9c346ce193668d1e3260f1b44a4d213c6cf164274c213474f193854d1d4260f1c3a74ea02e80d243664f1a4a7cd192e6cc993e8cf1f2c6ce18408919d3858f2638852193470d194290b9b3664e9734810a0 (by decide) (by decide +kernel))
    (checkedLeaf 737500224 96 0x3680f1b4484d9c406d19d3278e1f3268f1a326ce1a3a78c1c3874f1e3c6ce183690c1c3a5ce973874d964864d9d346cba13a6d01b3474e2c407109f3850d1d42612183260c9c386cd943874f223a6cd96386cc9c366d1253e5cd1a3268c253c7109b3478e9b3a64c9a3484b993460b1b3870d162e60d193c64f993a80f174474e9d3670e1c346901c3264b1b3a6ce9e3670c173c5d1aa368929b308ce9d3c70e253264c1e345919c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 738286656 96 0x349ce1d3a98e1a3078f214660d994070f193478d9c3668c9e4078f9a3468d193a6ce9a3084e1b4468b953a74d9c3460f233060f96327ce192c64e20486d39f3260f1d34a0c33306ce1f3484d9a2e60e203a7d29d2e70b973a64c1b345cd9f347509d4074f98345cd192e74e9c3868d173088d1a3070c9a3474c1c406101d4465019385cd1a3c70f193268e1a3c8cd183664c1c4065220367cd9e3458e1d386ce273660c9c3270ea0 (by decide) (by decide +kernel))
    (checkedLeaf 739073088 96 0x3278f9e3a80b9e3a74e9d446cd224864f1f347cc993a6551b4470d9a3468c9d385cd9b3488d9f4a74e993a64e1a32690173488ba83a6cc9d3c70f254084f1d346911c3c70b19367119b4c5cc20448d0993264f2040891213264ca2327101c3658b9d4670d1b3a7cc1a3a64fa33070c203668c9f3c64d2b3c80d1e4468f213e88d1d3a7101d3260c1a3074b973a80e1a36611213080c9b3460d9b3e5cd1b306ce252c8cd184294ba0 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 739859520 96 0x325cb9b347d0222e78d9c4c70d1a3c78f1b3c74c1d3268c9e3a64e193470c283e74ea33074d2b308101c3474f1b386ce1d326119a3c78c9e307cd994e7cf9d4864b963e68ea33e64f1e32a0f204068f9e3470d1b3a94c1a42790173060e1b406539b4a70c1b3e6cd9d3268c1c346cc184474ba53880d193c64d233474c9d4a74f283a80d20367ce9e2e64f193284e9a3274f9a4060e9e3864b9e3a58f99405cc983660d17446ce1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 740645952 96 0x3680ba33058c9a3478d1f3664d9c3468f9c366cd163e6cd1c4260a9a3c74f163c5d19c366cb9b3070d1a366cea22e70c9f3c64f233864e9c3070c193a9109c446cc1836850193878b173e70e9e3a7d0a53c651a03664c1d326ce203070f1d2e88d9f4470c1b345d623366cd1b3e68c983870d2b3a74d19387d19e3270a98386109f4468e9c4884ea93e68f9b366121d3670c25305d01e34710223278c9e3a60c983680d1e3264d9d (by decide) (by decide +kernel))
    (checkedLeaf 741432384 96 0x328d119406cc9f3058e9d38650163a90c1934655993a80b99387921c30690194264c1d3468b1f326ce993c54d9a367919d3668a9a3c70d1b366d31d3850d9d3c60d9c327cf9a3c68c1b3058c1f345911c3c6cd1b3a6cd172a5cf9c3a68c963679a1a387cda22e70c994c9cda1405cf1f3068fa03068fa0305cda04860d183260d1b487cd9d2e98d1838a0b1a4e68d9c3c5909b3480d9d3a5ce9a3060f9b487cb9b3a78e9a3664c27 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 742218816 96 0x3058d1d325ce1f306511a487cc1d2aa8d223470c213a71c1a326ce9d2e78c1b3a60d9d4864e9a4494e1d3870d9e4078a9b428cb9f44711203a6ce162a80f1c38892a33c7d222387511d3c64c1a3e64c20326ce1f3a6521f386911a3060e983690e9c366d2973c68c19386cd1b3880d1e347521e3864d1a3270c972c6cd973a5d29c3a74f9a3a792a43c64e9c4258ca548a4e9d3c78e9e345cb1b4660c9842a0d1e3a8d31c345cf16 (by decide) (by decide +kernel))
    (checkedLeaf 743005248 96 0x3a5d21e38791984078da4345cd1940793973070c9e3480d1f406909b345cca13c6521a3a84d223e7129b3678c1c2c70f16407941c3084e1b30750173264d183a5cf97385cf243868e9d2e7cc963664f193468e9a3a70d1d4874d9b2e68e1c4464d1a3c8109b346cf1b3260c203a84d194a60c1a3068b9e306cd214064e183068d963aa0f1e405cc1c328cd9b40acb20328d21e3270d9b3a750213c80f9b348cd1b4268c273e70e24 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 743791680 96 0x3670c163860d1e3658d993c80d9a3e68e19385cc993c68f9c306caa23870caa346cca13460f9a365cc1a4288f9d326cd992e5cd1a5060f9d2e5cf19306cd1f3664d9b2e6cd9c32850973264f9a367531b3a58f163a6cd9c346d0964a74f212e6cc9d4278d1c3660e1a3474d9734594a04088f983e70da242790984868f1d3060b9a34912a04468e99405cca03c64c982e74daa3255119386d1194464fa33280f263a78e26428d599 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 744578112 96 0x3e6ce183864c9836695a93290e9b4060f1a3468d1b347d2183a651b23864d122e5cb984260da53084e164094d163c64c9c3a6cf9f3a68c183470c993468e1b446cd21366cc1b3854c9a3c80b233694f9d3064b9c3278f1b387509b3074f1e3058e993a64c1c42610993870b983c68e22389cd982c7d0173270c993a70d163e6cc1f327119b3060c223e78f1a4274e183664f193084d9c3480b993668e15346cd9a2e6149b4075022 (by decide) (by decide +kernel))
    (checkedLeaf 745364544 96 0x326cc99325cc173684d9b3660e203a60d183078d163678d1c3070e233a78f9d3870d9b425511f3a64f9f3264d1b3470c953c94e9f325cd1c3878e1b4e60f973e68e1b366901c4458d223c6cc99326cfac2e74f24406cd9b3868e1b3270c9a3460fa1367929a3074da130a4f983c78ea9345cf204460d184a70d223a68e963e6cda04470a9d3074d962c70d184270ca13870b1b305cc99446121a428101c3c84b1f386ce9b3070d9d (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 746150976 96 0x3888d1a4c58c9c3a80b1c3a64f9b3268d9e42692183264c9f2e94f1e4e7121f425ce9a3e70ea32c88b9d4068e9f3864b9c2e690183468c9b3e8cf203068d1b3268d183a5d3993e6cd9a3870d972a7911e3c8cfa0385d125346cc1c3468d183c80f9f3470da238850973660f1f446cf194678ea73c80c983858e9a2e68f9f408101a3a6ce193870d194470ea03468f1e388cd1b3c70b9438692203658d9a3474f1c3e6131f4054ea0 (by decide) (by decide +kernel))
    (checkedLeaf 746937408 96 0x3a8cd1c30650163e5d01e3068ea44688d98388d19c3888ea2386cc183a6cc1b306111a4474a9f366d11b327cc1b3678d9d306cf1938652983a64da23c6d11e3a6cf16406911c388511d348119f3668e213a6cf9b306922a30a8d9e32891234065498466ce9a5264b99367109a307d01a2c74d1c3278f9b3e7cca13a790203664c20345d21b2e60e1a406529a4c8ce1d3870d994264da0367ce993078d963264d9c3c80e163ea109f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 747723840 96 0x3a6cd1a3c64b9c3e7cc9f3a5d09b3074d9a3690c1c326cd163668c193278d9d366cf98426121b2c68f9d2e78ba13074d1d325d0265264d1e387111a3e74d9d3090f1e4268e172e6cc193270d9b3a64f173268b993c610243e5911c3068c1f3064f1f367111c3894d9c3c70e9e2c60d993c6ce1b3e78c1c2e6ce9a2c70e203658a1a2e6111e4480c213e68d9a366cc1d306cea23680f982e5ce1f2e74c984068e1e46a0c1b2e64f1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 748510272 96 0x3660e993278e975285917326509a3260c9f3268c1c348d59732810163484e984280e993270d1b3e7cc1f3a64f1f427111b3c7cc1e3a6901e5298d1d386d29b3a78da23074e1e346cd9a3658f1e347cc173654fad48811243074c96467cd1f3a7d01f4a68fa43464f973470e2348611193268d1f326cd9c3268e9a3a5cc173264d9d346581e34650a54a84fa03474da13460d973c7d1983480d9b3a70e9c3670d1d3a8cf1e3884d1a (by decide) (by decide +kernel))
    (checkedLeaf 749296704 96 0x447cd9a3674c194c7cf9c3664d1a3078d203078d19388909c3c5cd95305d01b3c78d9a3488f1d3658c974068fa2365cd9a5094e1a3e64f1c346d21e368ce983c68d1d3a84b9730750173e60f1c3a74c243c64d1c3869099326ca963c897163870da23468c1b325cd183c88e9c3888f213468ea42e64e1a3c80c183a60d9e3488c1f38693193a64d1f3290e9e426ce1e3e5cc1b4068c9b325cb983a70b9d366cf223e78b1b368cd1c (by decide) (by decide +kernel)))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 750083136 96 0x3060d9b2e68c963a592993878d22306111e4668e9d326cd993a68f9f3659119326d09d365921c2e68ca1488911a3680f993e58f1d426509a386cf203474f97388ce9e2e8ce173a70d9c3278ca34270b9936712193474e98325ce193670ca040650953a64d9d3868c973665397326cda0385cd1a30a4c1d3088f9c3c68c1b3260e1f4c70da03268c193a68d203a7909e4c80c983678f213c60e1f4e98c1e2e60d1d3c6ce1c386cc19 (by decide) (by decide +kernel))
    (checkedLeaf 750869568 96 0x3e70d9c346cc993894d223470d1a3478c1830791193668d9a3260f213c98b9b3e5cd1a3474d982c5d29c3e6d2a2446d09c367101a3a64e97306cb9b3c84d9c3670f953a70b9f3688d1f3664f192e653993064c9b3670f9b3264c9c365ce1c3c64c192e88c1e2ca0ea02c6d5193064e9c3060c983460c9b3264c9d3e58c1d3268c9b3e60c993464e2a3c90f9c2e60d953474e9a3664d1d3c94e9a3a6109d3864d973668e1b3064b1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 751656000 96 0x46a0d17346cb1f3e64d173878c98366cf9838610993678c9a3698d1f3880d163870c993280f983c64c9d4498f193670e18347cf9a327901c3c5d11a3878e1a328501e306cc9d3c6ce1c386cda63e85196487cd2b3c6cd9732651213a693244064e1c3a60e1c3e60d9b2e70f15306109f4458c9b3e64c1f3274c1f388509a3464f1f3878e173a80c203270ca4365521d3460f9a2e64d1f3c60e1e3c74f1e3a78e1b3480c1b3480d1f (by decide) (by decide +kernel))
    (checkedLeaf 752442432 96 0x3660c9b4c6cc1b406d01d3c70d1b4068f984074e1b3474d223270d9d3470f97365d0a43074c192ac4e9c2e6cd9b3c74d23386cf1e3c70d1a3e64b1c3868b1d4a68e983a68e9b3a90e9a4678e183678d973c68b983480c1b326911a406909d3270e9c3898d1e327cb973068d9a2e70e9e3670e1f3c5cb22306509e4458b9a34810a32e790173e78c1c3c5cb20346921e4a6ce1b466111c3a70c18366cc183c7d4983470e1c3868c18 (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 753228864 96 0x3274d963670f1b346cea33264f23426cea7385cb9c2e68d183280d193ea0e983a6ce9b3c64d214c690182c68ca42880c9b3a9ce9f3864e9b3278c9c429149c465939d2e7cd9a2e9131b386cc983064d192e74f203a80d9b34a8e273260e223469020506ce1e367d41b3860c253e6cd9f365cf213670c203468da23a6ce9a2c64d9b305cc9c3474e9f3a64e1a3668f1a30811193060b233c68b1d3a6cd963c54d1d4a84e9e4064e1c (by decide) (by decide +kernel))
    (checkedLeaf 754015296 96 0x346909f3660b243084da13c88f193a80d1a3c68f9e3e70fa9428ce9a368cd994690c9f3e78f9e3e78c1a409921a3e68b1b3a6d11f3868d1f3674e22487101b3e791a03480d1d4068f9c3284c9a3264c1b3e60f9f3864e983868ca43e60b992e70d9c3068d963e84e1c3274c193a68c22366cca23a64c983a6cc193c70f1b4680b9b327d11d3270d1c3084ea23271517446cd1c4284c9b4288e1a4070d973270d9a385d31a348d018 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 754801728 96 0x4264c993870f1b3478e9a347cca13264f1b4688f96385cc9f3689297387ca193674e182c74ba13678f9d2e88e193678d1b3e6931b3e6131a3674e183484f1f3668e9d4060e243880e1c4070d9e425cc9f3e652973664e1e4474e15346911d3464d1c3c88e9a387cc273468c1e386ce984074e133084e163c80c214068d963e68d195060e1a3478e97347ce1d4674a9e3668c1c3460d9b3274e254494d1e3c5ce183864d303a74d9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 755588160 96 0x346ce9b36612973880e1e3468d97346121f4460e992e8d01f3068c9e386d0983e6101a3060fa33460c1b3870e173084f1d3080d18346cd212e60d993e810193668c9c3280da23e6ce9d3680e1f306cf9a386109d3464b17345cd194494b9e3668f233068c972a58c203465123306cd9a328ce233e60e9c3a70d98346531b365d01b3c711a642690983064e1a3868e254260f1a3470ea43e70f21366919b367cc1a3280f2a3674d96 (by decide) (by decide +kernel))
    (checkedLeaf 756374592 96 0x4e64c1a3868d193484c983a690173280d982e70ea136651193668b9a3e70ea04284f993864e993258c9c3058e1f3068e9d38790973a6cb9b44c8d1b3c70f18365ca9c3064e1d3668e1b3ca0ca03268e183264e1f2e60e173068f21408ce9a3870c18427cda13464d1c3e5cca84258e184678f1b346921c2c94e9c387d19e3668f183460e173e64c25348cc1c3a70f243278b9e327ce1c4c8cf9a345d11a3468b994070b97506cd18 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 757161024 96 0x3268ca43460c993874e1d3694c983e7cc9b3a6cd263c58da73680b263e79421367509730750203480d9d4a64d9e3274d9d345ce9b386cb1b325cd9b3464c233c58c9f367d09c467cd1a3870ea03488e18368939a3068f9a347cd973e70f1d3678f9d4c64d224668e1c486ce9a3468f1b3e64d1e44710172e60ba23878c1d4088e163898e9d3068e1d3658da1366cb1a3c8cd9c325ce993078da34268ba34078c9b3068c1c345cd9b (by decide) (by decide +kernel))
    (checkedLeaf 757947456 96 0x3868e1a4260e1e32750213264f1b3a74d223070b9f3c90c9e3480c9a32710a2346d1963a78e9f3464e1c3a7cd1f3470b9c3a84d98407cd233a70d9c3474d9c3874d203e8501a307d01d3a60e9a3064e1b42650a34068d1a3e5d01c4c70e22348cd9d3868d223670da03c7cf1a3680c9e3688d254688b1e2e5d01c347101b3074d1d3c6121f3e6cd1a367cd1d467ce9d326d21e3460c1a305ce203878d9b3a6ce9d2e60c9d3e74ba1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 758733888 96 0x407cc9b2e88d263e7111a4268f9c3660c9d5084c982e74c263a84c1d347cc1b3c84b9c3660e9a3474d1c326d11d3470b184098d1c3878da02e7cfa53260d9a3468d1b2c7109a3c9d09f3464f194078f1c3264f172a74d1930a0d9c3270f18507109d309cf9e386cc1f3690e193280d993a60e1a307531b387d0973a70d1b345cd9b4460c193064e1a2e5d1193a7cfa22c60f1e3c70a1b34611a84660ea13e74e982c70b9f325cf1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 759520320 96 0x366cd9d645cc993c84f183480e1b3660e1f347cd1f3668c1a2e68e16466ce183c84d173a70c974070f1b3668d21386d09c3260c9d3888c1b4280e264064d244268e1c3688d1a3068c982c60c983a64e173a68d97306cc992e78b1a3068c9e4284d1b3270d9a4068c9c4078c183464e17405cf9c3674f223464c993c74e9a4288e993460d253e5cda04084c985464d1c4274d17406ce1d347cc223470e1f308cf9a3a7111e3694d1c (by decide) (by decide +kernel))
    (checkedLeaf 760306752 96 0x3660c183080f9d3468c98447ce9f4078b964860d184074b9d3068da33668d9a386cc1a3480f1b34a0f993474e1d3c7cd213888e1a3278c1a327cc993470d963268b9c4e7d01c385d11846690213280e963280e1d3884d1d3c74e9b3274f9d3874f983e78d163084d99327cb203464fa63268d1c2c6cd9a3470f1e32610193680c1b3879097407cf9a4a6cc99367ce1e3e7139b466cc1c3e68f1c3a84e9d385cc1f3880c9c3c6cc97 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 761093184 96 0x3460da33c6cd9d3464e99366cb984278d1a32a4f1c386111a3c58d1f3c5d122389501a4484da33288f233258c9d3a68c1d3c6ce293e68c9b3460d9f407ce1d4078e1e3670e1f3c70e1a3a6511a365cc23406cd9a30650983470e9d346d099386d21944652192e74f9b365cd24368d115507101b3680d984464e213c6cb1d3278c9830694173e7cea74a68f182e74d9c3c68b183c68c1f3a64ca13478d1c326541e4090ea04274c18 (by decide) (by decide +kernel))
    (checkedLeaf 761879616 96 0x3c7d01c386511c348cf1a427cc9e345cd1b5260c9d4664d18446501c3680d1b3a90e993480f993874f1b3a84f9b3a68d9d3c890193064c3044a8c994480f1b3a60f1c4a68ea33870d9a3e68fa13868ca1406cfa23c60d9b2a68d974270c1c5260d1e3c6531a2860c9c3670c1d3a6cc2136551173474c254480d263260d1d286931c307cd1a327cf1c346cd973260e1e3c650204a64b99366cd193a90f1f3a68ca92c64c973274b98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 762666048 96 0x347cf9d3e70c9738793194274c983a6d19a3264d1e3664c9c366cf1a4064d1c3e6d19a4470e984668e9a3054c173698d972a7cc1d3461517466ce9c3c78e1a3454e983670d9d3680c1b3660c96386d11b3868e1c368cd1a4e64fa03270f1e30752a0425cb1b34b4da23884f9a2e58c1a3a6cea236a4e1b3868c1e3a8ca98345cc9c3c90ea94280d172e6cd1d3e70f9d3890b1a325cb9b4458d9d3c70e1a3a74e153270e1a3a90c17 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 763452480 96 0x4480f9d3674e973274d1c347ce994e74e19306cc1a36650183280e183470d153660c1e3a68d9a2e74a9b4278aa2466921a4690b9d2e58e9838acd164460f1b3c84e1a4074c9a3278e1a2a6cc9e3868d1e445d11d4284e9b3e8cc183a70d993684c9f3658d1a3a5d01d3064c204478c9b405cb9b3870c24326cea1325cda23e6ce2c5660b97426cc9c326cb9e2e68ba328711a13474d1c3c60d18347511b3678c973278e202e90c1a (by decide) (by decide +kernel))
    (checkedLeaf 764238912 96 0x3078e9b3c68d9748651974068d1b346cf1a3870f253498c9e3468e1c3070e1f307119e4c6cd993c7919f3864f9b367cc1e3e791983080d193264c9a3060c973c64e1c345d59a346cb9c3c70d204278f273661095425cea0407d19d346cd9c3278e9c5268f1b3c70f9f3868f1a4468c9c3c6ce9b3268f1e385cf9a2690f9c328121e3c68e19389ce1d4e68e232e68e9f3268f9e368501a3264f193c68ba73074c1e3c74c9c3264a98 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 765025344 96 0x3490c163064e9c326d0993468d1b4e70d1a3e5d2223e70d1934611963064e9e307cd184268b9e3068d1b38811982e60e1a3a64c1f2e70e1b365cc263a64c1a4c6cc18328cd173670da05e8ce9a3074f17386cea03270e243270f1e3e84c1d3e60d1c3694e94306cf9a34652203a5ce9f4464d9b2e78da0386d11d3c8561d326511f3064f983a80c163460d9c386ce1b405d019366cc22346d11b3074c172e6d29c2c7cc9e3490b1c (by decide) (by decide +kernel))
    (checkedLeaf 765811776 96 0x3670da04c591a12a80d9d3e5ce1a3684e1d2a70d194080c9b3864e1b3068e1d4470ea53a60e9d447929c3c64e1a3c64f984084d983264d1b305ce983864b1b347cd183478b9c3c90e1c3870e264274d9d3c64b9b4070e194474ba83864e21366129d3a70d9f349921a326569c3a78e1f3690b183c7cd9e4470d1f3678c993858f96328541d4c5ce9b3e64f193c60f183e7531e3a91197626cc9a3468e1d3864f163258e233670c1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 766598208 96 0x2e60d952c88e20406921f3870c183878d9c4c70ca3447d0194664e9a4670b9d3278d9e3a6cc1d3684d1c345cd1f386cc9a366d11a36651243270d9d4e74e993468d9c426d0193a6ce18387d09836a0da13e6cf1a4670d223274c983c5cf1f347109d3470e993c5d19f3c74e9a3868d1b367cda23c68d20386cc1a3460b993a58f17405cc1c3070d1e3068e983a70b9e345cc173864b9b3664e9c346cf183a5cf9d3e5ca99467511b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 767384640 96 0x3864e1d4068b1c406cc9a3c74d1d4260b9b5060ea63a58b98365cf973e78c993264f1a3268a1b325cf9b3e6501c5278e173e74f9f3a58f1a36791173a68d183460f1a3264f9e3874c9c4270f203a6511a367919838610183079024465cd193480c1f3c60e193a74d9a325cc983668e173668d9e3474c1c506d0194a78e1c3a6cd9a3868e192c74e9a3264b9c48691a33c74e192e68e18345ce193468c183290b9b3e64f9b3a7901b (by decide) (by decide +kernel))
    (checkedLeaf 768171072 96 0x3068d9a306cc9d4468e1a3a80d1d387cc9b3260e9d3660c9d2e74f9b3e88ea0365cd1a3470da636752223280d95309cd193a912a4327cc17326cdaa3084d9a367cea12c64e1e3468b183270ea13254d20406cf17587ce1d3870c973a6d01f3e70d9b4060f20307101a3c7cc1a4260c184260e1b2e74c9c3a60e9a2e70e98306d09d4884f213058e1c3c58d263068e97366ce203c9cc9a306101e3a88d17347cd1d3a6cf9e34811a6 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 768957504 96 0x3a6509f3e710a23a74b1e3660e9c4664d1c32790a24064e1b367cd16386ce203264e193678e9836a0b984670b9a349ce163c78e9a2a98e223664c9c3a7901e4c6931f4270c1c3c90fa4367cb9e3864e9b366519a3eb0b204864d1938a0e983854ea03870f1b387cc193664ea738711203e64e1e387919b5e74d9d2a6d39b30790a15880e183874d21386d220349cd21366ce984464b963664f233a64c1f2e70c253078c1e3068f19 (by decide) (by decide +kernel))
    (checkedLeaf 769743936 96 0x366cca1346cc9a3880b9d3260c194a80b9b3878f1c4098f1a2c5cc9f367cd993270c9c3c7111d3460d1d3e6d29c3484d9b3674e203464e142e6cd9a447cca43854c223e70ea04e70e9c2e69116407cc9f4260d1b3474c9a4874b1d3060f253484c9e4e6cf9c3458d163e84d204464d9c386cca02e80b9f3e74c193c68d9a3c68b993261399406cf9c3470e9d306cb21488cc953864f9a346cd99347ce1d42650975a68ca0429cb98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 770530368 96 0x3e64ea12c5cda43474c993694d964a64c9d508cd9f3c7d123347cb9c4c70d1d3e78f1c3268c1b3458b98347cd993870c1e3484d1d3a68b1e48713183860d244064b9f4090b993078e9e3470d9e446cea0366cd22305cf1d5879016386cb9d2e70d24386119c3a58d1e4298d1a3874e223a78d212e6901d50810212a70b193474d9b3074d993670d9a306cc19366cf173254d983664f1a4484da2366ce1e3060d983c7901e345cf1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 771316800 96 0x3264f983a70c9f30652a2429cd983474e1e44650253a80d183a7109e5868e9e3268e1a3c60b9d3468ba1326911c3a84b9c327909a4268e9a3674c1e3674d1a326cf1d3868c9e4660d984880f184278d9b406d31b3c6909b3078d99407ce9d5a80e9d349ce1e3068d99347949d3460e1b3c5ce9f3a64da13c80d9a4474d1a3274c1b3a650a13670e1c4470c9e326cc993664e1e346cf973064d1b3270fa33068f9a3a70c9f2c5cc18 (by decide) (by decide +kernel))
    (checkedLeaf 772103232 96 0x347521d3684d9a3484d9e3e74e182e81118425cd98346cf973c5cd1a5878ca04074b9b3278c174478c9d2c78b9e365cc9b3070d1c366d422308909c326cd164278d1b3268c23386ce1c3a6109f4465299468cc9c349cc1a3c88c223270d1d4090e293078c9d367109b3270e993888b9f366cd1c3e60e193064b9f40652182c60d1f36711193670d1a3288e1a3a5521f3460d985670f1a3870d182874d9d3064b9b367cf1a4274e1c (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 772889664 96 0x3c6cc163868c205460d9a4a70c183a70c183480b99387cc993868e183088a98309cf193260c28368901a3c6cf1f2a60c9a3c64d1f2e791233664e99366d2223490b1e4260b9c3a68fa23870c1a346cc9b34714203288d983a74d1b389d51b3e6cd193e5ce173c70d9a42a0e1c3c84e9d3c7cb1a2c60d9e3678c1a3e6cd1b445d020406951a425cd9a3c8109b466cc9e389cc203a5cf983e7cd20445cd163068c1d3474e163468e1d (by decide) (by decide +kernel))
    (checkedLeaf 773676096 96 0x42692182e8919a305ce28365ce9f3068f1a4c750174064e1a305909b2c651193c7101638810203668d1d3c6cf19367cd9a3e70aa0326cf1c326cc99326cf1a3280ca030a14192e58f193688e98448cd20365cd1c3a7901b5a6cb173c80f1f346cd254660d1d345ce213a64f1b4e84f20345921f3474e9d348529e2e74e18426ce1e2e5cd1c4460d1a2e78f213e60d9b345ce1c3864e9b3878d183264d1c328d11a306ce153e5cc1f (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 774462528 96 0x4474b1c4a5cea53474c1d3478f1b3a6ce184290d19426ce2c3690d9c2e64d193a60d9f3470e1a3864b163498d974460c1a3884d193860d983474b9b347cd22306cc9a4254d9d3890d1a386ca1b3e64d1f386ce9e3878f953470e1d3268c203264b993260c9d3a7ce974270d9a3068d1b3264e9e3a64c9a3670e1b3678e973254d9b3868e1f386cfa12e74c9f3a5cd1a3a68c995270d99345cb9b3464c28427939d3860eaa3468d9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 775248960 96 0x3060f993a84e9b325921c3274b17346121a3c5cca23a6cd1c3270d994260c99347ce98367cb9d4268e1f4a60e203c70f9e4870d1b32710a43288c21429519a32810163a5cc1c4c74ea34460e1e3494c19305cf9f346cc9932690993460e1c4465397426ce293a54d17385cf183a64b193a5cd9a32651a23260d993268c223c60d1c3674d1f2e5cc1d3478d224468d1f367d11b3858e1b327129d3270f173660f212c68c1e487cd18 (by decide) (by decide +kernel))
    (checkedLeaf 776035392 96 0x4084e9a3c94d9c4c64c21329cc9c2c70b19406ce983664d17326d11938a90984664f203054b9c3264d992e7ce9e3c6d39a3664e1c4668a9e388111b485cf9e4e74f284868e9f3270e1c2c80c192a7cc9b3268d963660c993c6cc19305cdac387ce233c64f193674fa33278d1c387cc93386cd1c3e5cc9c3e7539a4e7ce96366901a3064c983660d193288fa23e88f22446cd9a3478c224ca0e263e70e1b3a64d9e2e70d1e3860e16 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 776821824 96 0x4c70e9a3684f9a347109a3a692183c8ce9a328521b3670f1c3678d20428cba23c5cc173c64d163278e9630750213684c1f4270b9a4678e203484e193090f1b3858f9b3878d1c3c80d99446d0993a64d1d369551c3860d1d42695203c70e9c2e78e17405cb18387ce1e3e5ce1b4670c183854d9b32690a43e70c9b307cd9e3088d9d4290c1840611a03e60f1e386909c3a64f9a587129a3c74e9b5264e183668f213c5cd1a366cc9a (by decide) (by decide +kernel))
    (checkedLeaf 777608256 96 0x345cc9b2c80e183460c1c2e6d19c3468d973060b163a80e263268c184e98b973268c1c3668d9c387ce9a3468f9b3864da04c88f993e64c9e3674e1e3260f1a3c64e183668b9c4a60c1e3e5cf213a60b21347129b345cd253058d1a4c78b203664c192e7ce1c3660d193070ea73a6cd1d3088e1a407cc1b366cf9a3864f213870d273e68eaa3a80d213080d9d307d2963a88d1a3464e1b4068d9a387919e3264d243a5d1183870d9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 778394688 96 0x326cc9b326921e3ca4c9e4260f1b3070c1e3470e18387caa13050d9b3684f223468e1e346d11c3278f1e4870f9e366929a3c84e9b3480c9b3698d1b3664e1b306d0a43268da6467d09c3258e19327cf1c3874d223e58c9b4a6d0973a5ce1a3a6d0973c64f973674d163868f1b3468a993a64e9c3a7cc1a3c78b9a3a6d09c327911f448109a3068e1e2a64e1b2e60ea53e5d121366ce1f407511c3478b983e68f9e3c74e193e78c9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 779181120 96 0x3260e214064b9e3c70d1c367cd1c3868f992e6519e349cb9d3660c9a3270e994064d973470d9b3684b9d4258b9b327cf985664e203274e153468c9f3a70b193474f9c3694e223284d1e388529b3a70f9c306cd1f3278ca13a64da13660b9d4080fa04488d1e3078da4306ce9a4060ea24a60d19407501f38a0e9f3070c9c3a60d992e70b213a78d97408cb9d3a70e9f448cd233470f1d3a80d213670e9a326cd233264f1a3264b98 (by decide) (by decide +kernel))
    (checkedLeaf 779967552 96 0x2e88b203484c1b406969c3a6ce9e3e8cf9c3060b293478d1a3870d184688c183c70e203880f9d4860c9a3468f21485cd1a3864d9e3e64ca33e64e1f328d1173478da13c58c99408109a3478d972c68f184264e1d3088ea02c60c193c80f9d2e94d1a426909c3874ca03c6509b3468d993488b9c3478e193460b993674c983e78c9f3a890173488c1d366d1973490d193874d1b2a9111d3a74c212e68d9c3878c9e3e8d1183458eab (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 780753984 96 0x2e7cda23660e1c4070f1e4078fa7326109f4e98d9c3694c9c3e54b213064e243478d1e3860d203c78b9a368cd1b326cf154260c993868c9d3478d1c346501c4870d9b3660e1a346d0a63898d9730850173658c9b2e5d1a13880d972c5901a3468b973864d193070e1b367ce9b3668e992e70ca03e6931b3c94d984e7ce9d3a64c1b3454d9a3468c9e3858c19326ce224264d1f3264e9b3664d9e3268ea23680d1b3a5cd9c426cf9c (by decide) (by decide +kernel))
    (checkedLeaf 781540416 96 0x3260b9a385ce173c6cd9e3c80d9d2e6cb9d367d01b3484e9c447cf1f3674caa3661198426d5193660e1b3064f9a3a753174068d9b3a58d9d3864ea2346cfa0385cf163258e224c78e17425cd1c326d0973270b203ca0c98305d01a3690ea02e651974c70d9f427ce1c566cca93a68f9d3468b973a78b203a6cda43e7ce1730790223c60d9a448cd963a6d21d366cd193a84e192c84b9b4c84c222c64d1a3a68d9d3a8909e386cfa8 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 782326848 96 0x3880e1a326d0a13a78d224c5d0192e64d983080d1e3870c1e4284d183c6cf9c4a68d254478e1e3e84d1b3470f9c3c60e9c366921e346cf1d3a8cd163270e204a6cc1a3670d1c3470ea13670f992c68d9c5c68f9d348cf1b3a7d3973e64e1e465cf9c3064d963278f173280b9a325cd9d367901f4264e992e691213870c9a3884f983e68f173878d9a3e610a8467cd9a3478d1c2c88c963274c9b406ce9a3078b9b3c64b974268e1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 783113280 96 0x306cda03a88c1d3868eab3e68d9d3a5cea0386cc1b3460c9730690143c64c1a3c70f993471021366d1a3386d01a3274f1d3c68c1b5660d1e3a54c19328cf9b2e64e1d3464d994858c1b3a7501b3a60c9a2a60f1a3874d1b3cb511a409d21b3c90e1c3864f9a3068c993e5ce963488e1e3070e233a7cda22e60d1e4294e1f3c6111d366cf9d4464e973268b982e60d97366cd9d3aa4e9c3a60f194c74fa2385ce973294d1c2e60e20 (by decide) (by decide +kernel))
    (checkedLeaf 783899712 96 0x3a7501b3c6cda7346501a3c6cc193664e1b446509a4868e9f3474e23466cc154274e1a3468d9f305cd17408cf193868e9a38790234260e993684c984a6cd193260e9b327cfa23668d1b347501f3878d18346cd9b345ce9c3c8509a3068d1b2e84c993468f1b4688f1f3a80f9a385ce983870c973668f184090c9f3460d974070e1d345cd253874e994080c994a68b1b549cc1f345cd214674da0348cc1a3668d173a60f993e58da0 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 784686144 96 0x3a80f1e308ce9f367909a3274da73088d9e3a70e1c2e80ba82e74e1f329d09f3874e9c366ce1e3464d1a346501e346d19d326cc1c346cca33c710182c6cc1934710973a6d3a2346559e3068e173a711243e78b1b4a6d29e3c68d9c3074d1d366cc1d3278e1e3e9531b3078d1c3458c1b3060d973a60c9b326cf1e3a6139b327d39a3264c183668ea44474f9b36810194860d1e386d01b3a7cd183468b18326ce994069397368101d (by decide) (by decide +kernel))
    (checkedLeaf 785472576 96 0x2e5cd9c3488d9f346cc9f3e7941a3070c9e328cc1b4a94b9c3a80c1c287911d3874da02a6529b3ac0d193a5cfa03e68e17325cd985298ea13c5cc9a387d19f3280f193c6cca23468e1d3e70d1c4274da23c58d1e4264d983480e99466ca1a3c6911b469cd1b4e6511b365cb1b3a78d993c650193874d972e70d963a750153084c9d3668c273a80f9a4668b9a3870b21386cdaa3478c1f4270e1e3884b9b386cca23668f9a3684ba1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 786259008 96 0x4478d1b4064c1f3660e9532811973264c974a714234a68e1c3060c9a2e5cb193c69117327ce9b3c84c9a405cf993674e9b385cd1e3898d9a3a54d1f3860f9a3c84c952c610a33a84dad3a64d1d3a68f1c3278d18446cd9e3260c9e465cd9d32ccc9c3870e1c3864f1934912a7426cc185e710163884d9f345d31f387ce2a3688e213480f183268ca13064f1e3c80c9a30691183675596306909a3a6cc1c3468e993e60d21308921f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 787045440 96 0x4260e9f3860b1f426cc204e6ce993c80d1a325cb1b3870c9e386cb1a2c74f983280ca94e5d1183070da03a6cf1b367901c2e6111a3080d2e2e58d9c387d3204080b173c88c99347ce9f4254da43675318467ce183080b993674a98306d29d366cb9b3498c993270f1b3a6cc972e5cb99327ce9c38a0f1e3c5d2a034690173a84c203064c9f3e8541e3e64f9c3270e9c346d39b3e74ca83658e9c306d09b3458c943a60b193064d99 (by decide) (by decide +kernel))
    (checkedLeaf 787831872 96 0x34711983274c173a78c9a3870c1b3e7cf1e3068ba73468c9c3670e993e70b9f5274f994680d164070c983260c1b3488d9c3c6ce1c426101832754a23460d1a366ce9d387d49a405cf192a650a23a68e173c68ca83264d9b3a5cd193a68f1a3474e1b3868f1b3064e9b3470d9c3c68e9a3a74e1f3e68d9c3860d9a3264d1d3290e1d3e70e173e7901b3868e1b4278d193664c1a2e68e1b2c78b1b3a7cd9f5064c9a4470d9e2e5cf1a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 788618304 96 0x325cf9a347cc242c5909f3c80e192e78c1d4078e1c3c64e19428cf982e70f1b40652973870e1c387ce9d3878b9a3c79317345d21c3878ca03a64d183078f193a54e983270fa03e74e993068e1d3a68e1e425cc9a3a68fa13460ca15274b994874d1e3c70d983274d9a3280d1c3460e214890e1f386101b4874e16446ce173a74d18447d1a13264b1e365cc1a3264c203a88ba33064f9f3264b184870e9c3468d1a446cd223470d98 (by decide) (by decide +kernel))
    (checkedLeaf 789404736 96 0x4068e1d4464e1d386511d3478c193a6d09c2e60e1d4064f9d325cd9e2c64b9a4478d953288f9d3a80c163874e992aa8f1f3470ca032710a0466159b3860f9d365d41d4a6cc99446cba0366cc9b3e8501d3264c9a3250b173874d993668e99307509a3880d204a84e1a386ce9a408cd9a3660d9c3a7cd1c3c7ce162e6111b3c6d2253c74d1b3680d21366ccab3670e24427cd9d345cd9a3a54c1c307119c3474d1b3a84e1a3858f20 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 790191168 96 0x386cda74a68b973478c1d3e88f17326cd163270e9b347ce9932c0e1f3c6ce184068f193a6cf99386d316427cd213c80f204870d193679219346d021346cd993464b9a3868c983868d9c2a64a9b3878e183658c9c3094f20366cc9f3064d222e7ce17366d01b3670f96406cc993c7111a3068e1c3268e9a445d29d346ce194478fa64074e193470c193068b232e5cf9b3668e1d3c68d964278c9a386ce9a406cb9a3260e254074b97 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 790977600 96 0x3068c9b3a78e9a2e84d9d34690a53478da2346ce183861198345cfa0386cf1d387901d2e64e993478ba13c78fa33c64e17506d697386cd183474d983464e194060e9d3680f9c386cd9e347909f308919c366ce9a3670e1d366901b4c78c9b2868d983e54f19467cd9a3c54c1d36892993658e173064d993c88d1b3a690183660e1c486ce9f3284f1b365d19b547529d387101d3270f1c3a7cf1c2e88d1f3668f1b3a64ba13464c9d (by decide) (by decide +kernel))
    (checkedLeaf 791764032 96 0x3465119409ce18307101f3084d9c3c68f173a84e9c328129b3464e983490e9e347cb9a407cf9f42613203c7cc1932690183868f1a386cd9e5274d183670ca13268e9a3e74da44268c9b38851a2345cea32e68d9e4664d223e68c1d3c74c97426cc9c3c7d397365ce273264e9d34690194684c19327cd9c366911d3a64d98365ce1b3268e1f2a68c9b327501e385cf1a3680f233060d163674f164088b9e3264d9a4088f9a4488d9e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 792550464 96 0x3a74c9f3884d9d368919e3264d9c3070da8326cda73098d18386ce99306919b3878e973c610a1387111e3870e1a387109a3469115345cda23854c1a446cc9b3680d993e64c1a3e5ce1f305cf98346ce1932a0d982a70e9c327cb9a3274d9f328cc1e3468c95427131c3860f1b366529d307cc19307109e4460c973c88c98346901b3458d1c4270d174070f1a4278d193480e9e346cea33c80f9a2e74d9b3e68c9d4464e9e3480c19 (by decide) (by decide +kernel))
    (checkedLeaf 793336896 96 0x3074e994078f9b3e90e18385cc243c5cd1a4260fa53c6cd9e3874d9b3e84f243890c1b325ce1d467cd22305ce1d3474d183870d243e78e1d4464d1a2a68d182e68ca73c6939a3c64f9e3468e1e3678d243478e9f3878f9b3865019326ce18306cd223c64c98387cf173870f9e466ce9a326d21d3270c9a306d09b3474da4386cc1f388cd1c34790ab2c74b193a74da13a64c963c6cf9934790973478e193268d303670e18466182c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 794123328 96 0x3668e9d326cc973e70c1e3064b9f346cf1e328d01e40791182a7cf1c4278da6426cd1a346d29a3a6d399366ce9c4660ca8307caa5366121d3c8d0183678c1c307cd19326cd9c3e64d9d407929d2c68f1c407cf9b3c60e9a307ce1a3e7919a3a70c1b4874e183260ca83071015325ce243c6d0973678f1a2a60e993868e993680d9c446911d3284f203c6539b3c64e233660d1c3474f19385cc9e2e88f1e3880d163c58e952e7cd9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 794909760 96 0x34510183868d1d3470da32e68e1a366ce9a3858da63c68c992c64d9a327919f3c78c1b425cf1c327cd9b3888d263858e203060f9e3a70a9b386cc1a48817992e78ba7386111d3e68d1b3270d1a4274ca4327909d3a5ce9d3684d993a70ca03c69018345cf1d385cb9e426cd9a3a74d1d3a78d203668ba13e68d9a3068e9d3a58e9b3c7ce99306cb963678e1c3870b9c3888fa33270d9a3670e9d468d41c3474e99366ce23346cb99 (by decide) (by decide +kernel))
    (checkedLeaf 795696192 96 0x2e54d982c6cc1e3664f9e3260c2532710164054c1c2e68e1a4478d223468ea25068f983868d18307cf9d36790194050e1c346cb953e6cd1f346901a3078e183a64f1a3280d9c2e60e9a3c60f203654c173084e253268d1b4874c1f3868e99366cc174c61519306911b3484d1d3664d1a347d09a3674f9b3c6cd1c3264c1a3860d9a3668e173c5cf1d4264da33260c1c3064d1b2e6ce9b40750a43a84f1b386cd9c3468d20326cd18 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 796482624 96 0x3e7501a3e8cf9c3a68d9f3898c9b3064ba53670e21326d0213880f9b3678c99326ce9a3c68d1d4a5ce183a70e175c80e9e3068e1c3679225466ce18327cf1a3864e983868b9f3680d9a426d1173a68d223c60d9c3864f1a3c78d183664c1c3e6d19f3e64a9c3e60c193274d1b327911b3e6cf193e60b993a6cb9d305cd1d3a74d283678c1c4274f16405cf9b365cc9b427cc9b347d21d325cf994478d1d326551c3c6d1184278ea1 (by decide) (by decide +kernel))
    (checkedLeaf 797269056 96 0x3c78c983e60c993898b9b4498c194064d9a4a68c1b3a64e1b3874d273870ea03668e183a70f223a88f1c3678e194a70d20326cd193e60f1c4474b9a2680f994280c1b3460c1b4264e173a6cc1c3070d1748851183668d1a3468e242c64d973854f1a4674d17327cda74260c234064f19366cc9e2c74b99427cd1f2e6ce9e347119c3668fa138550203674f1d485909d3460d9d3264f1b347ce194878d9f467cb1a3a6cf993e68f1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 798055488 96 0x3c94e194064f1b327cd1f2e84f1d3670da0386cd1b3468f9d3a68c984e791985068a9c3270d1d385cc993a74d153a60c9f36711263254d1e346cc1a3c6519b3270d1e3e6cd213c6101b3860d1c4260d1d466911e3474b9c3464f9b3e6cc9b3c84e15347ce9d2e6501f3c6cb9c4058e232a70c1d40792983068f9c3088f1b3494ea13070d1e325d09c4668f9a4c60c194870fa03068c9a3288f99309cf9b3868d1f4060cad3870c9f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 798841920 96 0x3070e9b347cd9b3c6ce20346cd184e64c9d3e68ba532650a32e68f193064e193670e19506cd9a44950a73e64da14474f253274d193464c1b3488c96346cf212c68d9d327cfa5306ce9c3454d193a6109c389551f3680c99405cc9e3268f1f3864d1c306921b3c84c9a3ea8c9d3c68d9f34acea04874d9c3681117368cd9c34611173e6cda33c78c9e3a78e19347911f3270c1c3660f9a40710993a70e1a34a0e183678e1c327d119 (by decide) (by decide +kernel))
    (checkedLeaf 799628352 96 0x3468e183a60f9a3888f1b3c74c9a3888d1d308cd1a2e68c983c74e1e4058e193478f1a4c70d1f4660ca0346cda52e6d0a03270e193c84ca4306cc193c69117326cb9d3864ca3446501a347501c3488c9934711174270e9d2e7d09c386cf1a3a80f9d3a60c9d2e70e1d3268c9b445cb9a3e68e1b2e80b172e78da03c7d199346cd1b3078f223e6ce192c54e19365cd9d3060d194474e1c4278d9a3060e1a346901b306549836b0c9f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 800414784 96 0x2e70e9f3c78d983c692193060b9c327cb1f405cd1934a4d9a3658e9f3658e1c3870e1c2e6d0153270b9d3264d1d3a60c973264e98346cf1a3064f173c74c983658c1a3884da7366111d3a64c21366cd1f3488c963c692243e68f9e385cd9b2e64fa3386ce1d3858e193c68c9c3c710233e80e233a653194a58d993468e193260f973474ca2367cd1e4470d17546cb9e3268f193e70d9c3264d993078d213a65019467ce193e70b1b (by decide) (by decide +kernel))
    (checkedLeaf 801201216 96 0x34a4e9a325ce1c3460da43670e1a3670c9c2e7549e409cd9c4470da23a6141b3e60e9b327d09c408cca23868c9e326cd213870d993078d1c3454d23445cc9a4674f173870f1c3e5cc962a6cc973474e192e84c963c6ce1a3468c1e406cd993668e2536590983e70e984e68e9e3474c993494b9a3478f154a64d97346521f4668d213688a973468f9e3668b1d3874d1f3678f18466901a44a119d3464e1632652313e9549c3e80c9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 801987648 96 0x2e6cd973254f9c3c80ea04a84e1b3c68f1b3280d9e3668d21367521f3068e9a3c64d9b2e6d0a6346909a3888e205268e1c406cc1a346cb99347511b2c7cd182e70b242e78c9e34691203868f9a447909a5aa4f9a2e6d3983478f1e2e6cd9a367cf1d327129b347509e3870c1b3274e9a429d19a366951934690964078d9a3a6d11b34711993c74da7366cfae567cd983070ba1326ce1e3460b9b4064e1a4058c9b2c80e1f3a68ca0 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 802774080 96 0x3684d9e3460ea6386cc9a3494d18346909e40751a13460c9f3e70c9a3c74b984464c9d2e6ce9a565cc9f346cd253460a9a3c78f98385ce163c850173a6cd983c78d17426d2993a78d99327941b3264f163468c1c3a78f9936690193e68d163870ea130851163460da03274b9e3070e96347cd19366ce1c406cd9b306ce9b3460e243470e1a3070d19326cd184490d213470b98406cc192eb4d183470e1e4c70d1a3a5cd1c3664d1f (by decide) (by decide +kernel))
    (checkedLeaf 803560512 96 0x2a68c1b3c64f9c4254d23346cc9b3c74e15507d1994068c193474c9f367901f3664d173c5cba33a8139e3270d953a60e19366119f4c5cf1b3860d1b3678da93c68e1b3690d983aa0b9d4e5cd9a3250e99387911b4464a193a5ce27386919c4074c983478dab366cb9e4864f1d3460d184270f1c3c74e2432a8a96406cf96347cd994a54e153084c192e70f1b3c6cbaa3c68c1b346cc1f38a0c9b325cb9b3464e9a3674fa64668b9b (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 804346944 96 0x305909e3a7d31d327109e526d1183664b1d347ce1e3c6cd9f3a6cf1b3660ba33e5cd98307cc9a48690a23260c1a4270b1a3a74d1a3e68f192e58d1b3264d993e78e1a2e78ca63678f213879221325ce9f387d0203c88e9a5060e193e64d193880c243278e2f306511b326cd152e7d19e3478f1d366509f3a74c992e6d01f3458e1d3e74b9d3268da33c7109a4470c1f2c54e9f42a0d9c2e84d993254ea1326cd9c3a64e1a3a78d1c (by decide) (by decide +kernel))
    (checkedLeaf 805133376 96 0x3c54d982e8cf173c78e9b2e6139d3470d173a7cc9e3a90e183868e99348d09d3e6cc1a426d01b3068e9a3065318328cd193e6d1193860c9f3868b9b486141b3468c9e2c78b9f3c611203460f97306cd992e70e1c3a70c1c407cc9e3680d9a406d0253a58e19305ce213874e163e60f1a2e7d11b446d01d38710194478c9e3070d202c8501b3268f982c70f1c306cea33870c9b3268f1f3e78f1b3254e9b4088e9a327cd1f347109e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 805919808 96 0x3664e1846791223c78d963c74cab426cd9b468101d425d51c327ce9e3a60d9a3c70c21406111a306ce9d307119b4060d1e2e6ce1d2eb8c1b32690223864c9e3a84f19387519c2e68d1e466cf97365d11e3678e99408cd1c3684d993c60fa63874d1a347cea13e60d1e3674e1d3274c173470d1a3468f98506951d346ce203868a9a3c80da5447ce193860e9f567cc1c3460c9c36651223260d1b405cc1f3270b9b3468ba03e88d21 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 806706240 96 0x388509c386cea53478d193c7cf9644711242e64f9c3078ea33674f9d3a60a9f447d29e3c7109b2e60ea73074b9c407cd984270f993678b9c426cea83c6cd9c2a5ca1c4280d9a3e78d9e2c60d98406921d4268da14264e1a2e78d1a2e68c1c388ce193494b95326cd9d3460c213864f9f3874d1a3e94d1b3260e1f3a5cd1b526d0212e68d9836711a12e64b99387d39d4480d17308cf164080e962e6929b3688b1a3c60e9e327119f (by decide) (by decide +kernel))
    (checkedLeaf 807492672 96 0x3e810182c88d99365d19b3e68ba74274b193c88b98345cc9a405901a3464e19388d219346cba04084b9c4a6d0183888c9b2c84e203c94f1a3470b9e34611173079099448ce9f3a6901c306cd9a3484c1b3680e963084ca84270c9f3874d1a3270d9b4860c1a4470f1a3e7ce993c80f9e3c68f1b3a6ce184068c183480ea04460f193860b963a7cd233284f992c60f9b3064f1f3060d1e4688f233a90d1a2c6ce1c3870c9e3c58c9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 808279104 96 0x3468ba03c6cf1c32754224084d9c3494e193070c983468e9b386d09d3868f9e406d1193868d98386ce1a3a7cd1d32653213e6ce99387d19c3060e993869199427119a386cd982e68d1e3278d1a409d1193e64e193a6d19b3c64da0386cc9f368cf1c3858f973e68e9b3c88d9b3080d173a78f203c64d233880c9f3870e193490b9d38a4f9c3278f9d3670c23346d09f3884e154494e993284c9a386d0162a70f1f2e60d99366cd21 (by decide) (by decide +kernel))
    (checkedLeaf 809065536 96 0x3a6cd203674b9c36750994a70e973a6ce9740890a34868da034690994c84f1d38691203c7101b5264e163488b983468b284464f9b406101a2e6501d34850153670da1387ce18486cd1b326cf9f2e80b99305cc1730750193e78f1e526909a307cc1e4c5cc9a3871097385ce223080d183e5cc99366cba13c60e973c5d19c345d022347cf9f4464e9a3674d215674c1a305d0a2429509c466ce9f2e590203a7101f386d01d3c68f25 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 809851968 96 0x3478f9f3860b9b348cd1c3e70d1d3064d9e5660d9c2c70f1f38717983c9111c3688d1c3894d993e70c9a2e80f1d308ce9a3080c993a7cfa13268f983c80e9c307cb9c4270d16327cd195670c9b38850993478f973270ea63264c9f3464da43674e1a3270aa14268f1b3460c9c3678f9d3c5929e3468d163268e993270c1b3c690983268d183264a983078d1a3a6ce183868c1c2c5509a30690245868d9c3e7cc19445cd203c7d0a2 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 810638400 96 0x3681016385909c4c610252e64e963c78e9d4c9ce943c68c1d3e610983478c2c3678f1d305cd173668d973c68c9e2e5cd9b308529638a0f193680d1d3470d1c2c70d213e78e173864c9c3464d1b3a88b1850952963694d9e5070f203e64f16365cb983c68b19307d4a43868ca33e58d1742651184254f982c64e9b3e691173864f9c3688b9e3c88e1f3c7cd9c3a68c16306109b3464da23068c1a3498f183a6921b346919c3a78e9a (by decide) (by decide +kernel))
    (checkedLeaf 811424832 96 0x3470f1e3668d193261019346cc1b2a90f9a2cb8f1e4058c184064e1c32790223470da33a74c1c305cf1d347111a3264ea232850224074c9d3068c184478e1d4074e1d3274e9c3a5cd9b3858e9e3280b9c346ce203490c1c3698e183660e994074d9a4a58d1f2c6cb2b2e7cd9d3870c1d3a6129f3888e9c3064e9d3464c963484c9e4074d18447cb9b3488c1e3e58c1d2e74f19386cd18407d19e3470e9d386cd9f3068f1c305cc1e (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 812211264 96 0x446909d3a64fa630710a04060f9b2e6d01b3a690183874b183a80d9d327919a3668f1c3264c9d30712973c78d1d3a6d0a43660b1d3a7921e3a5cc20487ce1b3e60c183660f183c58f1d3064d97386cc1b2c8cb9b3878e993c6101c3468c9b4460f975e78e9c2c6cd9d405ce283874e1c3a70ba14668c9c3070c9c387101d3874e9c2e98d1b3878ea02c64e1b32690203a5d31d3c70a9e5268da85068ea34281120385ce9e325cf1e (by decide) (by decide +kernel))
    (checkedLeaf 812997696 96 0x4e7cc973260d9a3a68c9a3870e9e36751a53280fa13080f9c2c68ca53278ea53684e9f3070f182c7cc1a3084d993c80c9b2c78d1a3c60d1d38691963484e183c58c1c4478f9d3268d22366cc193294da44260fa2487cd1b4a5cf9c2c78d213474fa15a5cf23306d2af3278b993c6ce2b3c88d9f3698f9d36992a3306cf994a7109d3c80d1b3e74d973c950174294c1e3c5d01b3858f173864e9d3a74e1b3280e1b3c98d983664d1e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 813784128 96 0x3670b9d3c6ce993870e9e4a88e163864d9f3264d233864d252e69097387cc9e4068e173c84c972e74e2a3c6ce1b3068d9e325cc1d3078e1b3864c183668c1f2a6909f3a5909c3e5cc963c70e9c3660a263470d193e60da73278c1b3260a9e3a68b993e7909d3a8cf9a3a8cf9e3c890214474f9d3c58e99307d2174e7ce9c3860e9a366139d32a8f17306cf1d4c70f1b3064c17365cf9c3e7d0233274e183854d984474c213270e1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 814570560 96 0x3e6ce973884d983e6cda13c80e9c3470ea24c68d1d3850e223864c183260ca1347909c326929a3264ba12c64d1a3274f173664e1c4c60f184288ea8428101b4270c173c70c1a3874e212870d223664c1b3074ea03660f1b3460b9b368501c3c70ea83084f983664e9c326cf9b3a74d1a3c70e9a3284a99326d1222c7139d3884b9c3a64d183660e183264c982c6ce992e6cda33e64b99426ce243660e16426501b3478c9b3860f24 (by decide) (by decide +kernel))
    (checkedLeaf 815356992 96 0x3864c983a70c9f2e71024406cf193088e193cb91233c74d9d3678f9b2e68d1b3468e973474f1d4274e9a366cc9d3660e993e78d1b3864d1a385d1223c68d163268c1a326ce1c3a54b1f3668d9d3474e183468e983a64c994064fa63a752a03470c213270d9c4e70b992a78e9d3c7109c3a90c9d2e7521c305d09a3268f9b426cb9f487cd1e4a693243278da32c84d993480c1f4c8cc172e70e963a5cf1b3084d184474d9f2c68e1e (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 816143424 96 0x3a70d1a3e9101a365cf9f4260b19327101d3070f99365cb3b3c64d202e64f162e7909c3268d16346931c347539a4070f9b3e58e9a367cd1a4a6cea93e58d194068ea2566ce9e326ce1c3c70ca33480d1e3a68e9a3e7ce9d3a64b9a3078a9a3254e9c507cf9a3a791a73c68da83458d19365cb9c307cf193270fa24c70f1e3264ea13878fa53860d163c70d1b3274c963270ea15070d1a3860d1a3c88e9a4060e9b4264f9d2c64e27 (by decide) (by decide +kernel))
    (checkedLeaf 816929856 96 0x2e98da14074e153a80c9c3284f9a3a68d993a5cc9e326cc994064da32c6cd973468f1c3a6cd1b3a78f9f3e7ce19407ce183264f1e3068e1b306519d2e60f9d348cc9c3a6921e3278e192e60f213280e98306501a3664f1f3460c9a4858c9b3a60e2138a94163470f1c307ce1a3e88e154864d1c46b4e173268d1e367cd9c2c80e9c3c6ce963258c1a367cd9d366cd1a3660d1b3a70c24346cc1b308109b3868c9a3064da034a8b97 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 817716288 96 0x3e80d983ab1219347d01f4068e1a368cf9f3070e19386cf9b488111c306cd1d3a78b974abcf1e4058b1a3880d1c2c6959b3664c9d2e7539a388cc9c405cf213678e163860c984674f993c64da03a70c96307109f3a70e1e3e64c9d42713973c74d963468b993468d9d2e6ce1a38952174288c9c346cf9b3e78f9a3e98e18307929e3270e193470f9a3a6caa33e64b9f3664e1d3a6cba13e7111d3278f1d3a64c973a74c22365cd18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 818502720 96 0x4888b9a2e68c9b3e6901e3a88d9e38753253a650263068c1d2e84d992e7521b3c6ce183264d203664c194a98d1b328d11b3a74e993468e172e7cd9d4268d1e32a4e1f3e64f223684c9e36793a2367ce193058d994470c98366cb993458d9a3c68c99306cf983668e1b3c9cd29386cd1b4070d9e3e64f9b3870e1c3c88ea032b4c1d3070f163464c1a466cc9b40755973868a163e60d1b405d01d346cc9f3860d96467941f3078f99 (by decide) (by decide +kernel))
    (checkedLeaf 819289152 96 0x3074c1a36b91253868c1b367509a3660c1d3068e9c3460e9c36613193e890994270c9b3860e173078d183a90e9a2e68d213068d1a3a5ce172c7ca9a427cc1f3674da23670e17326909a3060d1a366cd9e3268f194268d193488f9c346ce1c3468e1d3c78c263490b9c4a58d9f3a64fa4387111b42a50a63870d1a326cd2e3684d1c3064d982e652a03098f9b3064d9e34614973670d9b3a64ca03684f993088f244668d9c2c6501a (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 820075584 96 0x366529c2c550263e64e27367d0982c78d9c3a652194064d9c3870e1e4c70b9c3e717985070c9930a8d97326901a348931b3060c9c2e690183a6cd1b3a70f992a84e1738acda13060d973864f263c6561c3264e183674d9b3a68db0326d6a2349519b3270b994284e1a3270ca04458e212e78c243454e223a8d09b3a78e183088e1c366d09f306d3233a68f1d2e6cf9d3688e9a3e60e1d4064e1f3a790243e650973654e1d446509e (by decide) (by decide +kernel))
    (checkedLeaf 820862016 96 0x3274d993e8d0214470f9a3268f9d2c64c9c3884e1c3a80e183c60e983c750203878d1d38650183c7cd983a64b9d3678b9b3a74c9b405cc9c3478d9a3668e1e4260f1c3a78d193690c9f3864f9a2e68c183a68ca038712193874c173874d1c3478d17486cb9b3a812213674d9c345501c32710173260d9b486ce184284f9d3858e1b3a60b9c3478b1b2c6d11b367cd1a2e78c193c80c183a70d9d3a60d1d4698e184070b98447ca9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 821648448 96 0x3e68d9b3070f9c367cc993480b9b446cd9b546cd9b3660e273470f1b489cf184488e9c2e5922e4064e203c9d2173e78d1b2a64e17366511b3460ea1348911f3a7cea22e68d182c6cb963c7cba2446cc193e68da23668c962e5cd1f3470e9c3a7cc19405d198347cd1d3a60d1a3278c9c2c5ce19346511a3c60f9f3a84b994870c9b4a78c9b3470c1d2e58f9d367cf9e3270f173678f193668c183668c1a3a74e9d3c88d9d348cf1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 822434880 96 0x3e70f1b3468d973064fab306501d3e7ce9f3068d19306d118385ce172c64b9b407cb9a4070d1944850183270e1a3460f24426cd173670f1d4274e1d3474e203e64c203468e993c7cc1b3060f214a8121d306cea0487cd9c388cc1c3a60d24306901e3e84e213c64f9d3c7111f3a60d9e30a0c173a78d983c70e973a74e9d3e64b1e347cb9d3888f1d3c70c1840853183c611a13068e233460ca12e84e213074c983468f193e65118 (by decide) (by decide +kernel))
    (checkedLeaf 823221312 96 0x4288e1b3a6cf9d38710293c5ce183a70e9c327d01f306cb1d3aa8f993a6cc9d3c68f193260e973c60b173868f1a3470d1b3258d1a3070c22347119e306139b2a7541b3870e9a347131c2870e9b3870b9b3a81017406cf9b3668d243880e1d3c58d1a3298b193c64e1a2a6cc1f566cb233e7d0203284b974068f9f386919a3a60da45464d183468b9c3664f174268c193e64b192e891193c650a42e70d184078ca23c74c183674d1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 824007744 96 0x4e78e193274b9f30713214280c183670d99365cd983468c973278f973060b9d38711993868d1f307d01b3864e1f4258f9c3874f1e3e64a9d3090c21426cea13c7ce1f3668f9e3a88c9d3674d1c3470ca038b529f306cc20366cd993478c9f3068c973c6ce1b367d11d3c60e9f386ce994a6cd9b3264b1d3874c1b3868d9e387ce1e3658c163c84e1a426d01a3670c9b4660a24367cca74260c233a60d9e38712173c6ce1b2c88e9b (by decide) (by decide +kernel))
    (checkedLeaf 824794176 96 0x3c5cf1e3670e163458c98368ce9d3a64d99366cda53e5cea03060c993468c9a3c58c1f3c74d98366ce1b387919d4260da14658b9a3074f9b5a7929a3878e183664e9e3660f982e68b9c3460b203460c9e326cca03860e244474d9a3e6cf1b3a7ce1e3a78ba13288e184260b963278f1c2c58c9c4470e1b347cd1f3e6101d366cc263068da03070e232e80f1c3c80c213a6501f4a74c153a70c1b346ce9d3e58d192c64c1c3878c1e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 825580608 96 0x3aad01c3a94c185a65098506ce2040713283e90e1c3e5cf97447131d3270ca63c70fa03e70f23365ce9e3e60e983c80ca2365cc1a3460c9a3a7cf193860ca23c6cca23a6501c3068c184a7ce1c3a60f20367101f4e60f264074c9e3468e9a3860d994a90ea12e811963e58d173658c223c64da23c9ce163668e9e2e68f1930b0e1d4a80c9f3270a993664ca0385ca9d4074c9a345cc9b3a890a0387ce9c2e6541a3a6ce9a3474f1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 826367040 96 0x3e60d9e348cf9c3884e9e4884d9f406ce99386cf1b3c60d1c3280d9f3268c96346cd942e70c234874f1c3a7509a3c74e1d3474e9a486d2974260d98328cca0366519b3874e1a2c6cb1b4070f194278f9b3270d203c6cd9f4264d1a306cf1a3484d1e565cc9e366ce1b3a64c973268b973284da3347121b4668f1830710a62c74da02c60d1942653973688c1e3c70c9d3e6501a3468d9b5270fa04664e1c2c80e994270b99407cd9b (by decide) (by decide +kernel))
    (checkedLeaf 827153472 96 0x3878d17386ce9d3e68c9d5471319427d299347cd18446d1993870c1a368cf9f3480c1b4c790203674d9c32a0e9932a4d1e3870c992e78aa62e64e993468c1f3a68e9b366d59b3e88d1c3c60d963e78e164260f243e6ce19427cb9c4a6521c4a6d1a03e5cd172e78b99446cd9d3e60f173898f293a64d9e3c5cc9a365cc993868d172e74e252c6139b3674f1e3aa4a9c3e78d9c3878d1f3c795202c64ba63270c1b2e6119a3c70c9b (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 827939904 96 0x386cd9b3884c9b32690974460c9b447cc973280f9b3278b993674d973c74e1a4278f193a68f264274b993274d9d3c78c974264c22305cd9b4278d9a405ce9a3a8ce193c9d317306559d3674f1b3e6501b326cc9b3464c994260b9d3c68f1c2e7cd98345cd9a366109b306d11d3a68d213664e183070da13674e9d3a68e973a84d1a306cc1d3470d1e2a6ce342e68c1b4464d1e307929e3680fa0387d1963a60d9c325cc9e3268da4 (by decide) (by decide +kernel))
    (checkedLeaf 828726336 96 0x366101c486cca1385cd1e3680f15345cc983070d183080b1b346cc283694f16366ca9c3064f983864ba02e68c193670f1c3868ea33458e233288d194270d9e2c5cd1e2c5d31e3c7cd1c4674c1e4084d1a3a64c1b386cc973c64c9d2c88d1a2e650213660ca33a78e1c347d0212e78d18365cd1d5a5cca14064f183484c99387cc2b3888e9c32691163a68a97386ce9a3260f984264e173284b204474c193664d9f3a7d1163884da2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 829512768 96 0x3670f9e346cd9a3680b9f326cc253884e943470c2144b8f9e3464e9b3e6ce192a6d11e368cd1e4464c99467509e3478e1f38652a06080fa1366ce1d3060e193660e283c9ce1c3a610263e5cd983668d954a64b1e3a6ce193878c263a70d182c60c9c3254d9f385d11e3468e15326d1a33264c9d4874c193064e99367cea63878ca33a78da33c60c1e3464d99445cf182e70d9e3670c1a3c70d983e68d9b3a68c983064f1c3274f1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 830299200 96 0x3664c96387919a2e88f992e610973c5cd9e3e6cf1b3a70f9c4480d1b4064ca24e8ce18489cba4286cd1c4080e183271027426511a386ce183a6d2a03c68f192e68e163070c1c3868b184068e1c3e6cc9a3068e984860d16386d81c4a5cb9d3878c9b3670c9b3a64f1b3a80b983270d194460f173e6cd9e2e60d9b445cd183480b983a78c9c30a0e9a3078d254464e1d3a64e993660c173084b983864b9d306cb9c3858b9e3a74e1c (by decide) (by decide +kernel))
    (checkedLeaf 831085632 96 0x326cca13468c9838a559d3e74f1c4a64da0346cc9c2c68ca03c80e1c307cc18366ce19366109a307cd9c3a88c1b4268d193068c1e368cc22387cd9d5080e183090d1d4069124345cd9f4274d962e6911c3a64c173c6cba04064d9d3068c983678c9e2c64f9e3264f1a3868f9a426cc1d3a68d99389119f3a70d9d4a6ce9930590973c6ce203c68c173274d9d3470d183a790162e58f9d3a84e9826650a03459321346941d307cca0 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 831872064 96 0x3268c1c3270e9b3c60f1d3aa0e184070f1836a8c1a3468e21325cf9f326cd9b3e6cf984260c173a5cc994864d993288d175268d98346d29c3074c1c3a5cf95345cc1c3678e9e385d1214060c9d2e68f9c3460f1e345d5223270d9634615973450d9d3c7cf203070fa0366d01d3280d214494ca33664d993a78b1a3064ca1406cd212e6cda03480f193898e193c78d962c80e9b306d1183a70c9c3ea8c1f3858d1e30a0fa5385cd1e (by decide) (by decide +kernel))
    (checkedLeaf 832658496 96 0x3470f9a3a7901f3a6cd1b2c68f1e3870b1f3c74f193664b973658c1d447cd1b569ce9e3280d184284c9b308909c3480b1c3c64f224288c9e42b4e172a7cf9c409cd193c6d11a2e6cd992e6cf1c346cda23260c243c60b9f3460e1c3664ca234751a44480c2732a0e293e7cd9d32710974060b9f4868e984c7ce1d3258e22328929a4668b9f2ca8c183c68c9f36810194888d9c3a8511b3e80e1a2a70b984060d9e364ce183068da1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 833444928 96 0x3078c1b327cf9f347941b3680e9f3078f153068c18386cd9536851993474c9d3868e173860d9d3e6cd1e3474c9f326cc9d366cd9b3e85025387cfa03278b1a3060e1c4070e975274d1a4260f9a5660c163a68d9c3e5919f2c7d09d4290ea0347ce9b2c80e1e3860c99326cd243664d1c3688da63898aa03c74f1f4c5d299407501b3074c1b3a7521b406cd21307ce995290c9a3268d983080f183860c1b467cb9d306cd19389cc9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 834231360 96 0x30751972e60d9b3074ba5387531e3a80d992e8cf1a4064f9d4c710183e6cea0467109a3274f9a3078d1a3c6cf9b2e5cc1d3c611a44664c9e346d41a4064c194268f9a4260b9a3c6cb993054d233084c9f3c98d96345cd9f3884e1c3e80c1f327cf9d326509c2e78f9d4668f182e9cea4325d0173260e1e3060d9b368131b4068f9a306ce9a3a64e16348cd193860c9a3c6cf983270ca03074ba132790a0326cfa23e88e1e3270e9f (by decide) (by decide +kernel))
    (checkedLeaf 835017792 96 0x3878d9c3678d9c4268c1e3a64f9f3684c9c3e64d9e326d2193080d9d327cd1a3c6521a326cb1e3a6cd173660d9d387cc9d2e6cc1a4890c993464f184278f9b367cd9f349111d34acd993470b9b3e61218346ce98386cc9b3a8cc993664e193468e153068b183870d1b3c78e9a2e550182e68c9b427501a3a90d1e326d1193c84d1d3088e1b3468f182c70f193c80d9d3460f1c3068fa23868d9e387cea2329509d3478e262e68e1f (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 835804224 96 0x3c70c193668ba6406509c3668d1e309cc1c3460d1a3c74e1d3a78b9e4278d184474f163668e25426cf9d368ce9a2c6d01c34750213ca4ca13284c9d4060d98346509b348cc9b3278f9c346cd1c3664f1e2e60d1b365941c3660f9b306cc1d3878b9d3478c1e427101d306cd1b2a6ce252c6921e3668c982e68e982e8cf9e366cd9b4074c1c5084c9c3668c9a3460b9c3888e183a60e1b3660c173e6cda93678e173a68e1c367901c (by decide) (by decide +kernel))
    (checkedLeaf 836590656 96 0x3278da15270c1f345cd963a6ce9d3268e173c6cf1b345cb9d3488d1d2c6cd9a3474b993460b9c40711193460c97466119a3e74ea23464f9a3688f994e64d963868c193474b9b3061418447ce973284e1c326cf184074f173464f1d3e7cb1c3464d9b4474f994460ca23c60a983c80e9a3274f1b3464d233e64e9a3068c99327cd172c64d1a4064f183074d1d3269319426d19a3474fa23864c983a70e9a3870d99387911b3680d9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 837377088 96 0x2c64d1c3e8d01d3080c1c306cb99365919a347511e306901f3474cac346919d3474e9c368ce193070c24326cd9e3674d1c3264da23080d233e70b973274d1a4890e9c3c70d97366d29b5274f993e94d1a466cd993070f154a68c9e3a70d1d446cfa92e68b1a425cd193c68b9a3880d972e74d983668d9c527909a3078e1a3468b1a4068e9b305cc99346cc9b3a84c173c78d1d2ca0d1b428cc973a68fa04668c172e7531d3278d1f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 838163520 96 0x2a6cc9b4a88e9d4064a972e70e213e84f973c6cc9a3c64d9e349cd9a3e54d1b3868d1f2a8cf9a3e60d9a3460d1d3e50d9a3088f1a3670ca33668c1b3074d9b3478d164c69118325cf203e7509940912963464f9a3664b993e64d9f3274da3307119e4068c993878c9b38690183260d1e3a64e9d3e80c233074d1f406ce1c328ca9b4c5cc1a4e84c1e3e850964488c1c3674d20307529d3474f9c3a84ea13a70e1e3468b1c3e60d9b (by decide) (by decide +kernel))
    (checkedLeaf 838949952 96 0x3a64e963c68b1c4c5ccad3460fa52e60c1a3870e182c64d982c6ce9c3c80d9e3c60e1a3078d1f2c80d9a4e690a83668b194670dab40755a53660ea2466cda03a74c993a6d21a2a79120407901c406cd1a5478fa244811a032710183670e1c4264da73468b1c367521d325ce164080d1c2c7d19b327101e34a0f1a3e60d1a3a78f983664ba03e78c9a446cd993a68d1a3678c1c3058d9b4278e973a94f1d34853173874c9e2c7909f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 839736384 96 0x2e6cea53464f9c386d11e36650153c6939e406cd1d327cfa33a70f9f3068d1b4074d9a5074b1e3468e9d3270d9c346d09f2e74ca13268d973278d193674e9a487cd9c3868c1e4074c983a710a4346911d3664e1a327d0163294e203070d1a34850994084e1f3660e1d3a7cd9b366cfa0346cf9d3470d9a34a0e1d4084f9b3468e9a3850c24326cd1e4a7ce18366109b3874c9b3064f224278c973e68b1b3864c9a3878f194668f1e (by decide) (by decide +kernel))
    (checkedLeaf 840522816 96 0x3664f1c3260c1d3e5cc1e347cd9c3668d993858e1c386501f3060d1a326cd1c3470b9d3e69118365cd1c3490fa6406d01b326cf1e34590183c7ce9c3268c18329ce99346ce1f3468da63470fab3c8cc9a3874d183264f1f327111a4c70ba0386cb973c64f17368911b366d1a54260da34670e994a70e953a60c984090d204260d183c80c1d3868d9a3478e283089019306ce183270d9a327cfa14868d1d3480f9c3058e1e2c68f99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 841309248 96 0x3a60c1c347941b3e6ce973278e9b3a74ea13a6519f346cc983a6ce1b3e78c193c7d01b3074e19345cf96306cf19325cc9d347121c328ce973a70f1d4668b9e329cf9e3264e984280c993a60c1d30a0b18345cd9c8668d983e64c203270c1e3660d1b3094fa24684c9c3488c1b3870f163270d9f42acb9e2ca12a13088e1e3094d993a64b9d3870ea23470d183860d1c4464d233c78e99465cea13c64d1a3a751234064b993260f18 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 842095680 96 0x348181c3270e97485ce1e365cc1b3c78e973474c1c3a7109a3854d9b3470d1f345cf1d4280c9c369501d3a7ce1a307921b385ce1c3a68e1c3470d9a4464c972a94f1b3c84ba0387cc9c3464f9b3a70e994464b1f3874d18346119a3268f9f3c89499305cd9c3c64b993864da0326ce193074d983a610993a5cd19386cf9c3478da24c68c9c4478f1f4478c98325cb953a6cd1b4258c993e74f164874c1c3268d99346cd1a2e7ce99 (by decide) (by decide +kernel))
    (checkedLeaf 842882112 96 0x4270d183a58f1d2e60e1a30a0e9d3070c1d308ce9c3e78c1a426cc9a366cc984a74d993c64f163670fa13c64f9b3e70d9a427509a4670e9b48614992e84f9c34590983864f9e3884b983a8ce9b4494e1b366cc99306cd1d3260fa23668ca13058c9b3a9ce9c366101b4070d1e3274d21325d09e3a755192e98f1c3274f1c3260c9a2c80f9e4274ea23c60e1c3a70c1b2e80d1d3a5cca43a74d9c2e6ce993c78d9a3068f1d3a6101e (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 843668544 96 0x346501d40650a53a6cf1a3078c193668e9a3464e1b3a58c1a3c5cc9c4874d192e6cd182e60c1a3074c9d346d19e3674e993854e9a3c6ce983c70c1a388cc1f3284d223474e172a74d1e3080d1f4278c1d3864e9e346cd9b386d1243e78c9f4060d20308cf1d3278c992a78c183a68d9a3070e983278d9f2a60e992e74c9832650a53864ca14a60c1a306cd1d5664d19326501f4c710993870e1a388501d32ace9b4668f1d3a70d18 (by decide) (by decide +kernel))
    (checkedLeaf 844454976 96 0x3e78e96445cd183264f244264c9c2e78d9d3474d9c366cf9a407d11d3480e223a790182e78ca23478d9c3464d1c387d11b3674c263278d1f3868e283c90e194678ca1366cd1e366cd9a3a68d1f3868c98347cc9a3c64c1f3875019366501b307cda03e68c1c4e80ea83658b9d3480f994460ca73864c984088c255674c9d3260e9b44711173268f993e70d1e3a5cc993c550a33458d9c3c60c9c4e60e9e3878f1a3674c992c9111b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 845241408 96 0x3484f99368119d3068d273268d21325cf213460b9c3268f1d329cc193254f1934791172e88ba64084c243a6501e4478c973274e1c3a60ba0446911a3064ca03e64d193664b1e3874ca63a74c2036a0c9c2e592193678b1a3864e162e90d9f3870d9b3274e1b3a84f9b4e80d193c64f953c6cd193e68e163c718983e60ea034751953a60f192c74e993860f184064c9d3464b9a325911a3e54cad285ce203264f203a78e1d3868d99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 846027840 96 0x3e74d1b4270f993478b1d3a74e98367cda13250e993060d9b3664e9a2c5cd9c365cf9b3a70c9f385d01c3c74d1e3068ca43c79218329541b3a80e1a3464e1a2c70f1a368cd9c40655983c8901c3278c974c60e1b3670e1d466d5993a5d41c3258c1a367cba54284f1b3a6101a3688c194680d99388cda22e611a6366d2193678ea13678c1f2e6ce193c60c9e386cd9d366cf1d3a6521a4868c97386d4223280d1b3e64c9a4664d1c (by decide) (by decide +kernel))
    (checkedLeaf 846814272 96 0x3c591a03c70e173478fa43464c1e3068d1b3860c993070e193664d1934655234470d1c3860ca04460e9b3868d9c347cc9c4678f1c44710983a650184078e1d3a6cc983e70d9b38790233a60ca244891203a59399367d09a3c7511d3074fa33a7cc1b3064e19448cf99385ceaa3480c973060d9c3688e9b2c6cd194c6cf9b3690e1c4880c193678c953668d203a7cd9f4268f1a446cd1b3485199425cd234080f9b3670ba13e7531f (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 847600704 96 0x3688f1c3c611163e7501a3a6179b5670ca25064e9b326cfa63868d973e7cc993a64e183470b973864d1b3a6cc99367cc9b3678d9d36692982e60f17346101d3c651993698d9c4074c9e3860d19365cd1e385ce1f3274da2425cd1c4a74f9b386cea4526cd17426d21e3e7cd22308521a2e69016407cb9c3c6cea138691193a64c983e88e1b3864d1c4284c9b3268e9d3c78e9e2e711a03c74b1c425d29f3274e183c78c9a3664c22 (by decide) (by decide +kernel))
    (checkedLeaf 848387136 96 0x3488d214270c9e4474ea5366cd9a2e64f973a751243268c1d2e64e9f2c64da74270d213064a973a70ca23c7cd9b2e68ba33670c1b3074e1b3068d9b4068d9f326d0994880f1b3260c9b3e60d1a2c58d1e3a88c9e2c70e1f3868da03e7919c3e7cc954070e1e3278b9c3674c9a3468ca23894d9d3e84c163878f223e68d9a48652193664f9f425cd9f2c60ea03279019307cd9c3880d1d2e74ca63284c1b327109d3460c183e58a9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 849173568 96 0x2c64f1f3888c9836690193e78e9f32714982e6911e2a6902244712a5305921f2c78c9a328ce233c6d09a2e64f9b467cd1f687d417345cf19348ce9c3060d203e690183e7cda13464e973670b9e2e68e174260c993c7cc9c3668d984a64e9d3e75099347519d3884d1a386cd1b3e68c973a60c1a3278c974464e1a3074ba12e692a43c64b9838710982c6cd1f3264e993274e9a325cd173084ea6465cd1e4284d1a2c68d18347ce1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 849960000 96 0x428cc1b4074e1f425cd1a3884c1a3c68ba0346ce9d3070e1b3c7cf9f4884da14684c9b3c64c1c3480e183864d9b30750a02c5cd9b446cf973664c174264d213480d9a3c94a9d2eb0d9e3e60d983878d973a8901a3c6cc1f488ce204064e9d3a64d1a4278b9b2c58e9934a0e9a2e64e183a80c9b448cc18365cc98427911e2c7ce9e347101b309909f3664ba13668c9b3a64f1c3460ca23a750243470da2346cc9d46a0e1a3c68d9d (by decide) (by decide +kernel))
    (checkedLeaf 850746432 96 0x2e68e20386531b4068ea22e64f97385d123388cd9b3660f992c60e9c3674ca04058e9e3464e9d3478b9a3a68d9d3478e183c64d1f3670eaa3660c9d305cc963068d9a3264e183a6ce202a78e9b326901f3464ca1309ce193288d26386cf1d3470e1b3480d1a346cc983c6909a3670e203470e1e406909b3e78d203070d253874d1f306509e4474f173268f9e366ce1e367151b3e64e9b4264d9d385cf1f326951d3478f163a71019 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 851532864 96 0x38750943858d97348511e3c90d1e4c88f1b3c64c1b3c60f202e78da12a5ce1e505cda334650a13e60e9b3a74d1f3c60b9c4878c162a60d1a3a78d972e68c983280d984aa0d1a3869098386521a4675097347ce9c3870f1b3470b9c3470e9c3664d1d2e6d01e3080f9b526cd9a367561c34850223670e203260c9e306d01d3c78c9a3a75317446cd963c6d199346cd183c80c9b4480d983e84a9d3a78e1a3e80e9d367ce1e367ce18 (by decide) (by decide +kernel))
    (checkedLeaf 852319296 96 0x325cfa13a60f1a307d11f325d0973468d9c3668d9b3e8cd1b446ce203474d9d3264c22346cc974a68d213874c233c60e253474d184c68c992e70d213c68e1f3a70e9c368d0193468e18367ce1e347ce1b4e78c1a3470b1a3464d9c3270a993260da34060e9c2e80b174a74e962c74da13c6d01d4068dab4c64da23270c9d2e68c1d3a68c1b3a7121938611183080e1d3888e9a3268ba3346521b347cc163a74e984478b9c385ce18 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 853105728 96 0x3c78e17345cf9a3a5931d3e6911f3474c9f3074a1a3a78d9c3a7cf9e305d31f3664da13068d1b4460e183468e184a64c9e346501c4468c1b3890c233668e1f3468f19346cd1c3080e9a3478d1f3c7cda03468fa136710263074e253268e1c3c64e1e468cf1b366ce223c5cc1b345911a4270b9a3a78f1b4268e202c70f1b385cda24470c1a32912972e74f1b307cf192e80ca03060c2c38890a5345cd18406531d3c64f21306921d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 853892160 96 0x306ce1a3888c1a307cd19326cf1d326d39b367cd183a8d21a32590973a6cf143070c1b3280e993e84d1a3c6cd1d3470d9a367cd24347109a366ce9f3864d9a3c68c18445ce1a307ce1c365cca640711173c74e214264d1a407501b3684c9a3268c9c4088d1e36611972e6cca73c64f1a467cd993870d9f3668f97306cc9d327cf173c70e994264e163684d162e88e1a3678e98407ce9b38b0ca04288da03480b9d3a6cc9f326cba3 (by decide) (by decide +kernel))
    (checkedLeaf 854678592 96 0x366cc1f3270e1b3074ea43e8911f2c70da83c6ce1d2e64e153478ba03280c1d3864c963c5d11d386d0282c70c9b386d01f3e8101e3e60ca0327d0183098ea0347cda32e7cb9f3068d9a3054f233070fad3a652974a50e1d2c60e18387101a3668d1a2c84f99305d5983480e97305d19c3e68c194474e973674da13264a183878f9a40650993658e9b326cc97326519d3278b1a3468e9a3684e173264c9d3688e1a3860f9f46811a6 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 855465024 96 0x3e80f2140a0e9e345ce194660d1b2e5d019326cd193c68d193a6ce1d346cf983e74b96366101a3668e214470d964268d173c88e213c7129e368111b4280c9e305cc9f446511e3278d9d3c5cc9a2c8541d3278c983e5ce963690b253664ca33670c9f3484b952c74d9f3c6541a3868e1f409d0185280f203664d9a3c64f1c36610973a7cc1b3c60e1b3a78f9c4c7cea34080c9e3c70c9e4e750183888d1e326ce964a68d9c3664e1d (by decide) (by decide +kernel))
    (checkedLeaf 856251456 96 0x3cacd1a3068f9f3a64f183888f1b3664e1b3080d9d3080c994278ba5327d09d407cd9c347cf9b3470d1d3c70c9f387cb173e6cea5306ce9f3264d173464d9a407cda13270e18346cda33868d1d3458c1b5074c1d3058e1b368511c327d2983c84d943c590253c7cb193464e993678c1b3c70f1a3e64c1b3060d182c810993268d984874c1f366cc9c2e84f19345cca93498d9f3c68d993460d183461223327cf16386cf17406ce1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 857037888 96 0x3074c9a5a70d9e3464f1a3868d993a58ca0406cc173464e9c406cf1e2a74f9d3ca909e2868da03664c9e2a74d1e40690193268c173268c9d3a6ce9d4458d204280e9a3270d1e3060e1b3064e982e78e1b3858f1a346109b3078d1f3464e9d447911a3074d193688d9c3e78d1a3870b9b365cd9f4060e18347909b3c6529e4068f1c3688e983674e183074b1f3a68c992c6cd20306ca9f3874d243c78fa32c6cc963474c9b3868c1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 857824320 96 0x406909b385ce1a369cd213088e25427501f4e6d79f3474c9d2e68d19387929f2e6cb194064c1d2e60c9a2c60f97346cd983c60e1c3058d9d3e80e18448cd993868e1b3878e9c406cca13c6501b3068c9d3690da14070d1d3478f9b2a64d9c3678f993e70e9d3c70e193264d99326cf1a3270b1f3868b9f3a6cd1a346cd1e427cca4427111e387d0a13478e183c60e203a58b9d3464e1c3c60b1938650a14660c9d2e6ce203470e1e (by decide) (by decide +kernel))
    (checkedLeaf 858610752 96 0x2e6cd1a3670d9b2e70c1c3a68e2030791203260ca13864c9c367cc193a850a5446cea14e6931c366cf9a4070d183c78da33c9cba3388cb163884e9d2e70d9e347ce1b447139b2e88c172e6d1a43084c983088d223058d9b4074f1d3a60e1a4868f183670b1f386cba1346cd9b3068f98347cd96308901e3278d1c346cda43a84e184060c9a4060f1e3a6d01c3460d9e3860c1b3670c1c3870d1e2e8cc974464c1a326d3173065118 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 859397184 96 0x3064c1b3870d9c3674d20426cd9d4ea0f18347d1193c74b183c74da14074b233c6959b3e68d9f3268d163c74e1b34790993e64b994668f1e2c68e1b3870e1e3c70c17465cc9b3060c994678f9b347cca33a5d01b3278c1f3674da03870f1732750993268d203870c993e5cd174074d1a3660d9a34694183c6d01d3c88b9d3474b9d388921d386929e3660d972e98d9f3e6901636691203684c193e8501d3c7919b3c6ce1a3690f19 (by decide) (by decide +kernel))
    (checkedLeaf 860183616 96 0x2c7111a346ca97308d4a330750163464f263680d1c3c64e9d3060c983860d9a3c58c9b367931a2c70d184490e1b32a4d193264d982e64c192a60f274260d9b3264c9b3670d1f3c892a44c5cdab3068e983260f1c326cd1d3888c9a346cb9e3474e203488f1a346d3983870e213070c993464e9d3a64f1f326cd9b386ce9d3468d2e2e9cf9c32650204070c9e3a58d9b3284e1d4878c9c3864b9c3a68c1c3878c9c365cd184080e99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 860970048 96 0x4064d213460d9d326511a3670b97447cf9d3e90f972e7509c2e6cf1c2a64d203274e9d34791a34864e1b4c60d19365cf1c5e60e1a3658d1a44691242c90b9b2e5ce9a2e64e993c74ba1425ce1e3e5cb9b446cf163e80f1c3074d973878d1d4c64c183a7ce173468b9b328cd9d2e7d01c386d21e386cf994074e9d3880c1d3868e9f306909b4270d253890ba03a852963274f9f3a64e1e4460d99327cd9b3c64ca3366ce1f4060d23 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 861756480 96 0x3690d1f326cf193c7501a385ce9b2c58ba13260e9e4c8d31a3a810184078f983a691163678c9b3470d1c3668c9e325cf1c306911d3a68e9a3260d1b3878f9c326119d365cd163c68f9a306121d3864c1d3668d9e387d01b2e60e23386cd203668b983a70d193c7cd99345cc9e3268c983e80f9d36610174a6cf9d325cd173898e153c68da0586cc1a4268c184070c9b4060e1f3464d1b365ce9a486cd1a3474c9c3664d212c64d9f (by decide) (by decide +kernel))
    (checkedLeaf 862542912 96 0x2e74d98466911e3688e192e6ce1c4a68c1c2c68e1e367cc1d3e68f1a2c68d983a7cc212c5cd973a5cb9b366d01e3068c19307ce1a46691973464ea03060e183c70da23884d19349cca23a64e1e3a60f9c4080c1a3278c9b367cc242c80d993088e1b3868e143e64ca73478c1c3271019348939c366cc223a68c9e4284ea63a6ce984464b983e7ce9b347cf183c68b9c3868f994a70f9b3e699974258c9c3268d1c2c74b192a78d17 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 863329344 96 0x3088f9734710202e80f9d3c58d99305921c3668c973678e2b3c6d19f3678e973c78d984058f1b3078d193668d202a5cda13e8501d446ce9c3878e982e6cbab4074f9b408ce1e407ce1c3470e9736692983458c9d3c61021307cd9c3e792974474baa3668d173870f163a78c223c74e173a60b9a3884e252c74d1f3a6cc254058da0406d01936692a33a610983c64e993274ea5326511c3064c19326ce192e5501c3a7ce983660ca4 (by decide) (by decide +kernel))
    (checkedLeaf 864115776 96 0x445cba5467509d3c5cfa22e593233268b9b3274d9b4498f1b3268c173a88b9a3060e1f5868c253868c26367cc994c88f182a64d184060d9a3264b98387d4183674b992a9cb172c6921d3268e9d3669196368cd9e3a70c9e4070c224c74fa02c5cc18385cd1a4060d1a3a5ce263264b203858b193060d193268e1f3064e1c30711213670d9b3a70c1a2c58d193460d993e78c1b346cd9b3284d213474e193274c9a3668e172e6931c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 864902208 96 0x2e5cd1f4464c1b3478d974270b1d3e68d1f3c5cf164c68d183e6549a3274e9d466909b3470e9e346ce204668f9d6278d9e4e80d183858d1b3c70c9c3278b1b3474c18347109a4280ca030893a03e58c9d3660d9d3064ca4326cc9e3e750984c6539a4068d9a366911a3e70d1b466909a3868e19366ce1b345cc99485cd983664f1f3a5cf183e84e983884e253878d1e3668c9c3274ea03a616983a6101e4c70c18407ce9c3e68e9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 865688640 96 0x3a88d9a306cd9a3460f99327cf9d447cb1c3478c1b3264e9c3480f1b3098d1d3070f193470e1d44751a038a0e1c368cf195064f193868d1c3264c983470c9e3864aa03868d1b2e60da03a8cea52e68c96386cf9e3e7cd9d4a7cd984474c9e4c6519b2e70c9a4c60da83078e16307ce993260b9b367d11a306cc1c3c8cd154ca0e193a90f173480d193e6cd99307902036650993478d1c506909d566ce163a7cd1b346ce1a3a8ce1f (by decide) (by decide +kernel))
    (checkedLeaf 866475072 96 0x3a7101e3c695183c68d21327cd9d3c60e1d36692a03460f1c306d21a3a70fa03664ca03c6cc1a3694f962c6cba03c5cc1c3c68f1d3a6ce213c88c1b3c751153e74fa852850183c60f1f2e6cf983670c193c75421366cf1b3870ca1445cd99366cd1a3c68d19506901d388101f346cd9d38a4e1f367d3193478d26386cb183a70ca13c7cc993a5d5193e80e1a327cd993494b223a60f1d346cd173270e9c3a68d14367d1193894f1d (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 867261504 96 0x3e78d984254ba04268c973884d1a3470c992e68ba13060e984478d194478f9a366cc9838912163674b9f3c60faf3864d1c446519d385cc9b488cc9e3a74d18326921a3868f1a3e60a213c68c193458e1f40752183074d173e6ce9a3078c9832892972e74e1f3c64d1f3e78c9b3e68e9b4288e173658e17386ceb03664c9c3674b1a2e5cb1b347509e3878f1d2e70b253c74c993484e194664d173864f243c6ce203080f1e347502b (by decide) (by decide +kernel))
    (checkedLeaf 868047936 96 0x326ce973a710173a70d9d326d11e2e64c993284f98306d01e386101a3c6509c2e68b9e327509d3c74f254278c9a3270e982e9d2993454d1d3c70e18366cb9f4468f182a8111d3064e9d3678c182e74e163078e1b388501c366cc184468f993c78c973294c1b3668e213c6cd194e6cba33678f2b325cd9b36a0d993474e9c4e650243068c993e6ce183068c222c78c9e3870f19366909e3068d963460e1c386549c3c74d9a3c71099 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 868834368 96 0x4460c97386cf1b3a74faa2c6cd9c327ce193878e983274f183c6ce1d3c6921b3864d9b3c60d9b3a98e993864f1f4260e9d32691a13668c9e3e75399388511b4480e253280d182e7ca9d426cf1a366cc9a3a78d995275199326cb99307d1193478e9a3264e22306141b3a7121932690973268c9e3e68b9a3268d1d2e60e1a3884d1e387cd183a6cd9a3278d1d3a60b9b366cc9a3c68d983878e192e84b99445939d3860d9a3280f1e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 869620800 96 0x3074c9a3a64da43670ca13c751194474d993268b993468e1d38794993c60c16347ce1b3684f1e327ce1d3a74e982e68f1e3864da03464ca63678c1a2e6cf1e3a5539b3064f22427ce1d3a60e95407d194307501a3a64c1d2e60ca7367cb1f3e6cf9c3264e993068f163088e1a306cc9f3c5cc974058c9c4870c9c4260e99347121d386d59748650183668f194274f9c2e68c1b3a78f1d4280f9a3a6ce9d325ce984674b9e3660e1a (by decide) (by decide +kernel))
    (checkedLeaf 870407232 96 0x3864d183a64b1f3480c183868e9d3a5cc1e408ce983058d9d2e6ce143470c25406ce1c2e7909b3484e9a2ca0d9a3a5d0193c64e953c58ea14260e1a427529c3858e9a3650c9b3a64e9a4879625327cc193a88d1e326ce973678ca63460e9e328cb9b3e70f9848690983c750172e58d1d2e70c1e3471ba03264da13660d9c3868d1d367931d3688f9c3864ea03270e1c3a68e17308d0993674e203e74e9e3860e203a88e1a2e6ce9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 871193664 96 0x3864e19486cc192e6d1993e74c1c3060da6329ce143864c9f3669117307d31f3898d213468c952e6909b2e68a993660f1e326d19d3a60d1d386cc9c3060d983c78d1c3e6ce9d3470e20366509d427549d3270b1b488d01b3e70c9b3a65024385cd9d346cf982e68c9e2e54d203478c1f386cf1b385cd1b3678d1b3890c1a3e5cd983078d203664ba43670e1e3274c1a5c70c9f3e5cc9c3270ca33274e1b32650234270ba0347d31a (by decide) (by decide +kernel))
    (checkedLeaf 871980096 96 0x3688b9c36b4c9e2e8cb1630811263a64e9f306d0993874e972a74e1a3288e2244753973c6111c3060fa94281020368ce203c6ce19368cf9b3c64e9d3c64e1a3470c1d3690d9a2c6cd1e325ce1b30b0f164084d9a3e78e1a3871099348101a3668d9f2c90c9b3870d1b447cd9a3268c9c30790974278ea13684e183071629325cb9d3674a9d4074d9a3678c19526cc1b3274d1d3264f97466d019386cb1d406d19a366cd194060c1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 872766528 96 0x2e6509a3680e1a4a78b1a388109a386cd1c5260d994c58e1c367099a36851a03064d993660c213870d183a74e9a2e8101a4658c9f3c5cf98367cb9d307cd22345511e326cba03a78fa03e693973058e1b2c897203268d1c4860d9c346ce992e74f1b305cf1e348cb193674f9d429cd1730690a13874e993488d9c2c90e1c3670d162c88c9a4e651963464c1c4a5cf204064d9a4068f9d4668b1d3860ca43a5cda0425cc1e386d11b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 873552960 96 0x3478d19386ce9f366cd953874d1e406109e3064c19427cd1b3064b2c326cd1f3678ca53a5caa3407cc97367cf193474fa93a70e9f3670d9d3a64c993e84f1f3268f1c3284f18385cc1c305cea33868d1d3070f1c3489117486cb983e6cc963490f1e3ca4f223674e19387901a3a84d22387101d3678e993864b18327ce193c70d963468d182e74e192c58f9c3e84e183064b992e88c1c3068d9a3470c9e4860d1c3c60d1c3e64f18 (by decide) (by decide +kernel))
    (checkedLeaf 874339392 96 0x2e7ce183490b9c3474f2132c4d9d326509a3078e1a3874c9a326cd9c3278d9b3a80e974074d18346cf214264c1f3094f9f467cd962c78e9f326539b2e5ce993a6109c407ce1c3488d1b325cfa0367111a386cf9b3a8cf9a3a74b993280a1e34650193460e9d3664d9e3478f1b4474f193880c9d3460e1a3c74da1426cb993c6ca9d30613a1387901b3268ea24264c193a68c1f3e5cda03864c1d3664ca33884e992c9cd993a6d31d (by decide) (by decide +kernel))))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 875125824 96 0x3a70f1b3a70f163a64e1f48890983670e983e98d2834510973070d9c48613984078c204e5d09e3ea0c9d388501e3a64e19347d0173670c1a3a78c993c74d1a2e68e1b3868d98345cc23308101d3a6d19c3874c1c30a111e3468d173e69023367cf1d2e6ce9d4264c9b345cd98446cb974e58d1b427101a346cc1e386501a4454b9d2e84f97326d09d3868d1d407531f2e6d49d345cc9c3664e9f42712983864c962e6cf1b3868c19 (by decide) (by decide +kernel))
    (checkedLeaf 875912256 96 0x3c68e174a70e9d4674d202c84f194a70c9d4074ca13065019406d11f3468b213260c963468b9e3078f975668c1e326d31f366529a4274d1b347909b3878c9b2c70e203678b1e3464d1b2e653193468f984a64c1a4c6ce9e3678c1a3c60b9b3e84e9b305cb9b3464e98386ce1b345cc1a3868b952e84e17325cd9b3268b9b3460c203080b20466cd1d34654a13a5d39f3e60f96325cd963460e1b327cc203074f973c74c9c446d49a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 876698688 96 0x2e5d11c3a5ce993868c993460b1e3668d1a32597203a6d01c306cc1e3c70e9a3688b9f3470e9a4680d9a3260f2f3274e992e70ea53474d193c8cd9b4a70f173c88e1c3470b992e60c173070c9a365ce18445cd9a3688c183660c9d345d199326cb9c3a70da23684f183c5d01c3a64e1b408111a3288d233a94d9d4064c993254b9e3474f1f3a711a03874e213a7909e3480e9b3888e1d447101b32810202e5d1983258f1e386911a (by decide) (by decide +kernel))
    (checkedLeaf 877485120 96 0x306cb9b3078e98365cca03c64c9b3074e173c78ba32a7d19e3884c173a610185278c9b2e7cb9a3864c1d2e7ce183a891a13458b9a3688d1c3c75020386cd97307ce1c2c8119b3278e983c68e1a3a74d1b3860d1b3a60e1b3a84d1f366ce9a40a4d1932a0c9d346d01a3464c9d3e78e9b4c5ce1c3064c9a3a68f1b3668f1f446cd194084c20448109a3c5d0993068fa030851994064f9a3a70d1f3874b1a3a711983a58f9b4278d1d (by decide) (by decide +kernel))))
    (covers_join
    (covers_join
    (checkedLeaf 878271552 96 0x3860e223c80e1d366ce183268c192e893244e6cf9e3864c173a7109c2e8921e3a5cc1d3280e184470a9a367cf9b3084d983468f19366131c366cd1a3470c9b3c79018306d29b3670b9e466cc99306cd184264e973660fa33268e233c6911e3864b1a4868c9a2e7cd9d346cd1b3a9ce264064c9b2a6cd99368109c3c7911b385cc1c3668c183478e9d3860d98366ce1c365d1973260e99365cd1c346ce1b349ce193c6cd193870a9e (by decide) (by decide +kernel))
    (checkedLeaf 879057984 96 0x3678f1f347cf1d3468c193078e22307cc9d3a60c9e366cf212e68d9b3268e203084d993c64c214e7ce204658d973470e9e32910193074ca13a64d993a6cca1385cb982e6501c3070c1c3880d9c385d29f347cd983864e203674d1c2c58c9a3c60e1c326cd9b346941a38650a92a6ce1d3870d9f386d01b3888c9c388cc9a309cc9c3471122387d19f2c84c1a2e68d173468c1f3484b973e792995470f17406cf1a3688f9e4aa951a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 879844416 96 0x348cd1a3270f1e3489a1a3474e183a7909c3c64d1b4884c1a3a78b193098d983e7cd9b4664d9d3c7529c367902432810264078c984c7cd1c406d99e38615173470ea03a70e9a3864d993664f1c426cd973668ca13660d1e3890ba13a6cd9a3a6d09d3880d243874e1b4870c983270d164860a9f3a78d1c3a74a98346cc9a3c70d1c3a8919b3278e993a64d1d4a7cd9c366cf1d3a6cd1a4470c9a3a6cf193c94d244070c9d347511c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 880630848 96 0x4484c9b3c7ce1b406cf264290e993870d9a5264c983070c993c60ea1406911c3288c22345cb1c4870e9c3450d993a60e252e68e163880b983c74d993868c9d3460d182c68e9b3464e9c3864e993e68d9c3c70a9e3c70da03a7ce1a306d1a13870a973870f9a3474ea83478c1a3070e173664e9e3294d1b3674c973278c1a3c6cf203c60ea04a5cb9c3680c983c68b9b347d01c4468c9b3060d193068f203c8cd203e74e1a506ce99 (by decide) (by decide +kernel))
    (checkedLeaf 881417280 96 0x328511f3c6121b3080d9b426501d3c6ce1932698973074d1f3874c1e3a5cc9a2c70d993464e233a7d017406d19f2e64e184058e193674b1c3a68c9b327d19f3664c1e468cf1d4284fa42e6501d3a6cd1a3268f9f4a78e1e3a78e1a3c88d1c3478f9d4270c984478f163c64c9c3268c9a3268f9e3460e1f3678e1f2e6901e2e60d18346d11f3880e1a3294b9836d0d1b2c68f1d3a60f1c4664c264eb0b9a306cc9f345ce9d3690e97 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 882203712 96 0x3454ba03c5d09a3a7129a346109d3664b983668e194860ca13a78f9e2e6911c3260d9a3468b9b3264f1f3860d1a34650a44a8cc9c3c58f173a7cb9f2c84f1c3474e9a2c6d4a93e90f1b3678f1a3664d184290e993868d1c4a70d22406ce1b3058e1b4064b163460d993484d1b2e60f9b3a88f9b3a64c9e3a68c253a74e9c366cd9c3a60c9a3e74f9d3070f1b3480e99326cd9b3068e9a4274e1e367cc9d4670f99388cb993e74da0 (by decide) (by decide +kernel))
    (checkedLeaf 882990144 96 0x3e8ce1b326519d3058b9b3474c974690d973e70b963264c162e78da634710203c78d152e5cf1d367ce983c78f20367ce9c428131d3a7cea85674ca134a0b9e3880b9e3e6d19d3a6cb9f2c68d9b4464e183884e9a3e64da13264e9b3460f9b4860c9b3a7cd203a70e24427131e3658d983464f183064e9f4470c9f3678c1b3078f263470c21346cd9b3264d9d3a68e1d3064f174880c1c3c78c983e68b9c38610a23c7cc9d3278c98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 883776576 96 0x306d2183870d2036710193e6cca1345d0993268f1848910974298f9b3270e1d4870e1a3278d183470f993664e174274e21366cd1e4670d1f3488e9a369939a3874ca54464ea13a7d01b3c5d19e3264f1f3488c9b5474e183660c99306cf9e387cb9b3c64b9b3684f99327ce243e80c9a3278e9d3a753a03478f1e407cd213080c1c4070c24306d11e2e70c1b3068f9e389ce1b3868e1a308119c3a68c9f42851224660e1b3268e1d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 884563008 96 0x2e60e232e64f1d4670e9c2e70e153660da65468f1f3e74f1a3068e1d3480ca32c7d1183470fa4345cd9d386901a3488f9a3a5ce9b3478e1d3470d1a36611223658d973874d9b34693a52c8cd9a4a90d1e3868d163280c9c3c88b204280e1c3874d9d3c8cf1f305cc18306901d326909e3470f1e386501c2c60d9e3480a9a3268c1d3674d1a428cc9f2e7cf223074d9b387d49b3268c9b3870d97406cd1f3860c1e2e88e9d388cca3 (by decide) (by decide +kernel))
    (checkedLeaf 885349440 96 0x32a0d193660d9c3870e1a326101b406cd1c327531a2e80d1b4864d9732750ab3a88c1f3090c9a366901b4070b213e74f1932951183278c993898d1b305cc993470b9c3c78c9b3e80f193670c1c38752a43a68c1b3260c1d3664e9f3674f9f2e64c232e64e9a306cf1b3864e1d306d398406cd1c3280f193470e9b3468f9c487cf9a3a4cd992c64f9d3278e9d2e70b973868c993660c1c3c6cd1e3460e1d2e80d982c88f983a94e1b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 886135872 96 0x3074f1e2e7949b3678c1f3a78d1d3874d9c3478e1a3058d1c3678c9d3c6d31f3070c9e30693183e88f182e6d49a2c64d1a3470d203268f182e74ea0306cb203074f1f3678b1f388d099347cda03c64e183064ba43670d1b347511b386cd253c8941f445ce193e5ce9b3c60c983c88e23408cb1f4a6cd183870c9d3c6cba230692183674e1a347cd9e44a8c9e3474e1c3080d9b3264f203c6cf984494c1d3c6551c326cd9b3064d20 (by decide) (by decide +kernel))
    (checkedLeaf 886922304 96 0x406cf983c84d1d3864da83a80d194268b18366cea03674d1e405cf213e68e173084c183070f233460a164068e9f3484f25386d21a3484c193e64b983494f983484d98426ce9f3060d1e4a7521c3664f9c387cf1d366cf1d386509a3484c9d3e68c9b3078f203a74e1b4270ea13a70c1c3a64da1307951d3864c9d346ce9b3c74c1c3c596163e7909d3e7cfa1387cd183464f1d3664d973c80c154a60d9d3278c9a3660c9c3858ca1 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 887708736 96 0x3264c9a3e68c184668f1b2e88d9b445cc983464e9f3474d1f349901e3c74f9d367cd98366ce203860d9b4060d9f406cb1b3ea4f99427cf223274c973470e1d325d09f2c84d193674c9a3464c972e6ce183684da13278b9e406cc97485cda14678e993a6ce9e546cca23278da23c7cda0366519f306519b3278d9a3c78d1c3664c9f3e64e1c406501e3274d964e74c9e3c74d9d3c650992c6509a366cf9d3a70e9d4268b96347cfa1 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 888495168 96 0x2e84d9c3484e9a327901c48690a92c6509d325d0192e5cb974478d9c3e690153878c193858b9a2e6d2993c7cd193e7101c3260c153864d9f487509d405cc983c6cd293a70e232e68f9f2c5ce193880e203a68a9a3688b9e2c88c1f3e74d212c78fa2345cd9a4c74d1f3480c1d3468d9b5264f9a3868ba23894d193664d1b366d2173a60e224060e9b3c711214270d993078d973a70c1f2e70b96466cf1a3a70f1c3260e983c64e96 (by decide) (by decide +kernel))
    (checkedLeaf 889281600 96 0x367ce983268c273070d1a38610984094c193a7911d3664d9f3288e2a3264f1e3668d18466901b387cd9c3e64c9d3478d183678e99307509f3268e9f3a74b1a346cd9d426549e366ce1a426111d3858f1e388ce1b3460c1b3660d1b3658f9c42691993274d1d5070e213870d1d365cd1c4680d9934790a2486cd253658c9d3a6d1194854e183460c9f3884d263864c953c6501d446cfa73aa8da6407d71d367d29a44b8e193688e1d (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 890068032 96 0x305cd1b40651993270b9d3274d9e4468d983864d183c70fa43670f9a3a60b9e3470e9a3474d993470f963674f994868c973e60c1b446cc1c306ce9a3670e1a3078e963258d1d327cda3346cf1c4864c1c3c8ce1c2c64c9f38a8eaa38692a33e70d9c4068e18386119b3a6ce98305cb18326d21d325cd9d2e68f233668f1b3890f1d387ce9c4068f962c6cc9c3a6141a365cc99307ce9e3c80d98367cd9e3468e9a3264f9d3099898 (by decide) (by decide +kernel))
    (checkedLeaf 890854464 96 0x2e78f263470f193888c2b3674f1f466cc9d329cd963868c9c46751984278f18309cf9e3060b1836690982a70f1c326d01934710993c6d11a307509b408111e3e88d9b487cd993684d1b3480f1c3678d193a64d9b4068d9b3680ca1346cc2436acc19325cd9940750193668e9e4074e9b4698c1f5468d9c3a68da13a70b1e3c68d9b3464f1e446cd1b4670d9a3c90d242e70d16365cc19426d11e3c88e1e3a68da43864c22365cda2 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 891640896 96 0x446d0993464f9b366cc9c368cd1e3470d203c5d61e2a7911e3470d1f3c9101f3660e1f3464e9a406529d3458f1d3064e993884e99347cc222e70b193870fa0386cc1b4074ca0366cc9c3668d993064e9a386ca9c4074e9b36710172ea8da23270c172a70c9c2c7cf9b3064f223c8ce9d3484e183a74e193a78b9c3478d9c4074f1b3668f9b485d0a73670e15346cea0407119c3a7cd983a613152c7ce1a3a60f1f3268c9a4868e9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 892427328 96 0x447d01d406ce9a3674faa3064f1b3264c1c3c74f263874f194274ea32e6509d3c5cf9c3e60c9d3c5ce9b405d295326cc193e5cf282e64b983a78f1b4670d993074ea0346cf9d3264b994078f193458c9d386cc2a3078c193670f293a70b1d367919a3c70f172e7101b369cd1c3468b9c3668e1b3074c1d386d21f3260b9c2e690973c78c1c326cd9b34756a1445d09d345531b3274e9b3668d1b34a4da13268e1c3254d173a5cb1d (by decide) (by decide +kernel))
    (checkedLeaf 893213760 96 0x3c58d9a365921c3058e9a4c64b9d3474c1b3a7109c307cc9a3a54f9a366cd1c307101c2e78e9b3c6d0203a7139b406cf1e2e84c243a60b1e405d3263068e223a80e1c3260b9f326931c3274d9b2c5ce1d3070c9d365d31940712993a64d173074f9b3084d953e74d9b3874e172e9111c2c6cc9d34690173e70ea14070d9c38a4e21346cb983a68b1f3a70e9d4264d1c3a70ea44060d2234653173264b183a74e193474e9b3c61219 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 894000192 96 0x3478e993264e9b3a68d9e448cc992e70e1c386cd183460c9c426101c3860c9c3678c1e3668e193a68f21366cc9f2e68c9e3270c9c3a6501c386ce1a3064d1f3c690983468e983868e163a68c1f3888c1e329509c3688ca132710243a78f992c78c1a365cc994c78d9f3c84c183658f26306cd1d2e68e9d3e74e9c3664d16566ce9b3298d1a3e74c1d386cf1f3274f1c3274c993c78d983c68a19328511a42691a62e74d9c585d01d (by decide) (by decide +kernel))
    (checkedLeaf 894786624 96 0x3a60d984270e9a3e6cfa13864e9a3270c193a70ea1386d1194e60f983c68f9d366ce18308501b3690c99389cb1a5c84c993864b9d386ce174080d983260d1e3e70e1b40650234e80a982c6cd194468f18367d09a4264dab36655993660a983a54d9734a0b993488c984264e9d2e6d018306ce1c3478ea12c5cf1f347cb9a3a74d193688d1b3684d1e3868d9b427509f3e84e9e3c7921b3c74b9d4a6cb1c3c68c1c3060f1a3468fa4 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 895573056 96 0x3480e9a3294c9c3274f1b3e6cea32a6cc993868ea1307cd1a326cd213068f19366559b3260d1e3478a9e4a64d9d3c70d1f4074f9a385d0974a78f9c3274f9a3468c973ea0d9e2e60c18427cd9c40752192e70ca83e60d993268e993c74e9b3660c9d4078f9a2e7901e3c610193c90c9e3274c1b3a78e193a7cf1c3074f2036710193c78e9b4468b992e64d96328911634714183470e1b3660d9d4264e9d3068e1836a4f1d3670d9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 896359488 96 0x3674e20409cc203a8939f3a60e1d4670f1736710a3365ce182c60e22346cb1f38593183c6d51a427141c368d095486921a3870ea63478e9c347521a3a68d954084c963668c9c2c64f1b3e7cf22306cd9b325cf183c64c9a4674ea2347ce1d2e7101a2e6121a3074ca03064e9e3c60e195e70d1b3c5951c5c70ca23674b9a3a64e18346cd9f3a6501f3658d1a4a70e9a388119e4274c9a3a6111b467ce1a387cd9d3860d9e3664d1a (by decide) (by decide +kernel))
    (checkedLeaf 897145920 96 0x348ce9a3c64e9c3460ca35088c9f3068e993698b1e3c6511b368cf9932690194260f16306cf1d3e64d964664d9a3270c9c327111b306901a3674c9f385d2973258c9e4278d9d3270d184264e173c84e983674f1c34754173e6cd1a3264d1c3864d1d505cf1b3858f1b3c78f9a3870e9b3874e1a32691943274c9b3690e993870fa43688b184870d9e4068e1b368ce964470d173e7cd193a6901c4a98e99305d0994084c17307109e (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 897932352 96 0x3860c1b2e60c263260b9a3e64e1c3c64e9b3e791212e68c9e4e8cd992e6cf1d3e64c1d326909940750293284d9c3870e9e347519b3468e993474f1d4898f193c70f1a3e60d9c3470e193e8cf983260d17366ce20367d11c3a60d1b3e7139d38790982e78b973264f1b4e80d992e591193664c9a2c7ce203a84e20425cca23c60d213878d24406cf174c60c1932acc1b346cf1c3a6caa43874a9d3468e1630610154878da33c6511a (by decide) (by decide +kernel))
    (checkedLeaf 898718784 96 0x346cd1a3870f9c3070f1b3270b9f426101e4468b9a4a6cd9f3270f98326d0183a64e1c3470d9b3c80d9a3a60d9934650243e64ba1345d1173280c1c366d09f368109c305cf98326111c3c80e1e307cb983e74c983264d9e3268f9a3070d1f3868f1a346929a3860e1d38650183c5ce1b3464d99367cc9b3290b9d3070d1f3670d994278b993654e963474da73a5cd1a3c90e1c3868d193864f993274b173274f163074ca0385d119 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 899505216 96 0x386cea0308521f347cc9b3c68c9d447cea23e88f193ca91173a78d1b4061019346ce9d386d11d3a64f24385cb993870d9a387cd9f4258d9c3a6cc993668c9d3e6d2213858d973a64e1e3270f983ea0f9c3078d983a84f1f2e5d0283660d9c3e7cf183a5ce173678c984664d1a3c94c1b366121a3058e9c366ce9a2c6d2183e78ea33678e173c6cc193a6d0194084d9c3668ea43c60c9d505cc193a6929c388109b3c6501a405ce9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 900291648 96 0x3680b9c3e74ca03c64c1a349911a4658c1f3670c1b2c6cd9a2e64e203080f243474e1c3270d174280f1d407cd9a5260d9b3674e1f3464e1e2c60c1938710184288d9b3064c992e6d01e4660f1e4468f984268f1c3e7d1163e90d9e387ce9c3060b182e74fa9365ce1a326cf1a3474f982e6cd1c3678c9a3a5ce1c2e64e164e64e233878f9d3868c9f3270d1f4670c1d2e74d252c80b1c366ce1d386cb9b3e78d1838790a0307ce1c (by decide) (by decide +kernel))
    (checkedLeaf 901078080 96 0x3084f9a3c6cc1e407d199326cda13870b9b446ce173a74e23446cb9e366cf17366cc193660d9f4484d9b34613183660d9646691a0346cd1a3a8109a3674e1c3670e98326131f4680d1f38810264280e1b3278e9d3668d1c307d3204258d21386ce993e64b9b2a7901e306911a3068fa1305cda03e74d213e751a1386d09a346cf9b3e6cb9834710203e7ce17427519a3264f9c4c8501b3654f9d385901b3e60e9a3e7cda94080e9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 901864512 96 0x3a70d993a64d1a3c5ce9b3674e1a3868e9d3c68ca23c68b9b4684c9d367901a3e74e9c3e790a1345ca1a3264c984a68e1c3c64e193c68c19406d0a036690253c60f183870e253470b1b2e6cc9d3670c98447931d3868a9a3678c9d3a68f1a3c88b9b3e88ca04070e2b2e712982a68e962e8121a386d5993660e1b2c6901d36752173058c183660e9e5064e194678ba934652172e68d9a3a692993270d173864e1e3a68e1b3264d1b (by decide) (by decide +kernel))
    (checkedLeaf 902650944 96 0x405cc974068fa43854d993664e263a64c1d308cb1c3688c9c3a64b9f345cfa5326cc9a30650213060c9f365cc983c59098386cc1b4084f1c3278c953074c203060f193c64ca2366cda03a70d1c307cea24264d993074c213e6cd9a3e70f97367cf9a3288d1b3e78e1b367cc9e3e68c984a88d9c3c8511d3064fab3080f9b365cd17347109d4664c9d2e6cd1b3260c212e74e21447d01b3c5cc9f487109a347cc1c34710222e5d098 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 903437376 96 0x3e74e9b446101b3a64b194680b9c4878fa63a58c983c90ca23a74d993a7111d2e8cf1a2a84b19346cd153c78e182e64c184270f1a4268d9d2c68f993c750ad4488c1d3688c21366d51a2e6cd1c2e7ca9d3860e1d3a7d0213470fa43e74e9b3a7519a348ce1f3a94b1f327cf1a2c80c9b5664d1e347cc9c3a650a23468c174068b9b4260c9a3ea0f1e36792983260f9c3e64d97328cd9b3e88c974c78b973e74d9d3478baa3874f23 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 904223808 96 0x425d29e4260d1a3e58d203258d1d3278c1a387ce1e3a68d993064d213a58e184078da14074f9b3c80f1a2e64c253478b9c346cf1d326cd1e3878f163864d1d3a60d163c90d1f347cc9a4e6cd1a3c6cf9b3a70d1e3658f173a7d29630792a14a58e1c3074f1c3470d203278d1b385cb9b4680e1e3878d1c32690182ca4c9c3868d9b3678d983c7ce1a306d1163868c9c348cc212e78f993e70b182e64b1f406cd1c328d0183261119 (by decide) (by decide +kernel))
    (checkedLeaf 905010240 96 0x306519c3268e183c70d973a70c1a40810a02ec59994684e1e3670ea33880c9c325cf1e30610962e64aa43068d1932650a43064e9d4064b1a4468e9c3294c963a74d96346cd9f326101b3070e20325cd9b385cc183668d193a78c173c6cfa23e68f182e70c9c325cf1d3a6cf9d3c70e9c3e810993460e9a3468d1c3068c184870e1a3478ca33c5cda2348159d3470d993890e99307901c3488b982e68d9d3e60d17386cc983254f9b (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 905796672 96 0x3a6cb9944590192c6cd1a3670d9c4494c1f3474c983c74c1d3c64f1c3068d184878d1b345d098406cb993288d9938850993260e9e446cd17326d11d4080d983264da13e70d9b3480c993a8cd1b347921a3a60b9f3484c993880e9a406109a3678e9a3464d1b3678e9e32690983870c983664f1a2a60c1d366cd99546cf19347cf183870f1b3858d1a365ce1c3e60e9d3080e193e8cc97447d01d3660d9a445d11d406cea13474e1e (by decide) (by decide +kernel))
    (checkedLeaf 906583104 96 0x2e64d9b3868e9c3e9ce9f4090b9a405cc1d4464d972c7cc1b305cfa13848d1a3664e1a3288e9d3c64e9a2e6cd233c6cb993864c21406ce22427cf9a347121a446cb9b3460e9a3c80e213a70e213870f1c3878c192e80d1e4070e9b3c8cb9a32610183e7ce233260e993e5cd9e52752983e88c1b366cd1e3c8101f3e80d9b386cf1c426ce183898d1a2898da542692a33a8d11f3468d9d3e60d9d3460d9b3e60b202e94e193064c98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 907369536 96 0x3884e194078e1c367cf1a345cc98385cc98447d11a3e9d11c3a5cb993484c9c32710194c6cc9b3468d1b36653193a78f9c3e68e1a367cb1b36710203458b192e6cd9b4470e9f38951173c5cf9e4664e983ab52283e6cc983470e9c467cc9a326911d3284ca23c74e9a2a88b1c347921c366cda23c78e1f3a70b983668d9d3e70c292e74d17349521a3e74d1a3884e23286cb9c3a78d1b4264c973a64d183690c9d369511c3c74c9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 908155968 96 0x3460ea44e5cd983c6519a3470d21427cf9a486cb1c2e70e194e68e1d2e6cc9942610a43274d2e3860b183084e963664f183c68ba24080d194a6cd19426ce283088a9f325ce9b3678e1c5a6ce18407ce9d2e6ce183e6ce9d2e6901b346cd9e3e68b1a3470f9f326cea0326cd9c3c7cb1b386ce1b5a650203860e99366cc9c3268e9c3274e1f4860d98368cd183078ea7327cd19407cd973c5cea83070c9d3c7cb9d349921d347149d (by decide) (by decide +kernel))
    (checkedLeaf 908942400 96 0x326d41c4864f9d3e68c9b3e611a74278e223670c1c4878e1c3274f193484d9f325d0243860e1a3254f17367519b385901b405cc9e4e5911a3460e983a6d0182e74e1c328ce1a36715994a78e993074d203870da22c78d1a3470c9a3264c1b4078d9b3c6cdb13068d17386d11c3c80f213268e193670d1b50a4e9b347519b325cc1e3668c224684c1a4468c1d3e611192c7919932891153e60e163668c233870f293464c9c3e7cb9c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 909728832 96 0x3464b99328cc193c5cc99307cb1c3c84d193e6911c30712a23874b963c80ba23c70da3386cea73464e1f4270e9b3670d9d2e68c1a4084d1a2e98d19367ce9a3868e9b3a84d17428cda03478d224084f183664d1b4260c99345d1164268b95366cd9a3c64fa63a68c293c70d983484f1c305d01d406cd1a2e5cc9d4a6cf1b345cd19386cd9a2880e24447cf1a3864e1a3264d18466cca42c98b9c346cf993a54b9c387909c4469019 (by decide) (by decide +kernel))
    (checkedLeaf 910515264 96 0x3c64d974060e204664c9e408cd1a3a7911c3a64d9c3e64f1b3a5cc174474c1e4470e173668e9f386cd172e70b1b3064e1d387cd173298f993e6cca33678d1d3a690196064ea03a78e23366cea63070e1b3670d9b3660f183668ea13e84e993880d21346cc183e71023345ce194668ca53884b9d3278d183078e1a365cd1b3c80f1c306ce9f3260e1d3690d1e346929b3c68d1e3a78f193e64f1d2e750193c6cd1f3670d1d3074b1a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 911301696 96 0x3464d1c36651963e78d983254d2334750233e78ca13e70d27366cb9e34a111e2c8d01c3068e1b3480c9b4078e9d3874b9b3a74c9d3268f2b3860f1b386cd1a365cd184270c1b386cf973c6cc185e58c963074d1c4460da03294d9e3c90f9d4068c193a7cf9834590303255096425cd9e3e58ea13c68f9a34b509c3e750184480e2144a0e9d34a10203870c1c487ce1e3678e1d4261223405cc1d3060e9a3c6ce1c3a68b963c59119 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 912088128 96 0x3268ea5346901a4074f9b3a64b96366cd973458b993a5cd184688e9a3a68d993654e184c6199b305cd9f3c65318309d01b3870c162e6d0184264f193c70c9a5078d1b3868c173c78d98366d1183e70f1d32692184268f9f445cd213664c963870e9b3868b1d4a68e195068d1e427cd1b366cf194e84d9e3274c984058ea1366539b3054c1e3470b1c3a84f14347cf1d2a64b982e64c1b3480e9a3864d1b3684d963460f163c88d1d (by decide) (by decide +kernel))
    (checkedLeaf 912874560 96 0x2a6cc973868c9c3494d97327ce182c60c9b3860e193468f9a3e70c9d5e68d1a3888f9c3484ea02e6901f406cc1b4060e1a326509b3264e1b3c6cd173658d9e3868b183c6ce9d32792983860b1b3664a9c368cd1b30a0f19306cc1c3260d243264ca24a78d1b3668b96386509f3460fa23480d233264d193474d20327cc983c88d9f3a6cb182c64d205e68d173a78d9f4864d9f307109d3c74b983e60c9a3a70d97387d0993458f18 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 913660992 96 0x3278d1e348cb9a38750b22e64d213c60e193054c9c3a90d984260c993c68e163664e1b38611194478f993078f193888c1c3670e192c7d11f327101b2e70e193468e1a386cd9b3c6cb984268e223c78c96347ce1f3c74c193464e9f4260b993288e203e6539a406d19c4070d1d3a7901b3668e193474ba2329ce1c348ce1b3288f233468c9c367109b3e8509a345cc983e617963268e1c3260c983870e1c3675319506cd9c2e64c1b (by decide) (by decide +kernel))
    (checkedLeaf 914447424 96 0x3c812a02e78f1b4a5ce193654e9f307109a3664e9f3474c974860c1a3a5d11c3e70c1c407cd1f3670d1c34652a04460c9d366d01b3868b17326ce213e68d1d3e70a9e2a60d9d3a70bad3074e9e3288c973a78e1c3e78c1c326cd9d2c75020446cc9e3a9919b3e58f9b326919b2e690a0347101d326d1183a5d01b426929b466cd1c3e78f1c327cc9a3074d1f4068f1d3268f9b306cb193c78e21446cd9c3664e193468d9a3a74e1b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 915233856 96 0x30810993668f1e487d0a43a5cd213a9d21e3058c1e2c64f9c2e68c97466d21f3c70d9b4678c1a3c64c1c307cd1c3e64d9c326cd98327cd9834b0d1e386ce1e3664d1b346921d348cd21306d0982c68b213268b9f4c7921a3460ea04058f173468d953064f9d3a94c21346169e3a80d9c3664f1d3060c99426cea73468f972e6d19b388cb144458c9c40711993060c20387ce1b3a6909834795173c7cf9740710973e6d11b386ce1c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 916020288 96 0x3a60e1a30850303664d9b3288e9c3858d993480c1c366cd9c3678d1d346cca03e64c96306cda83860f983a6ce1e34650963674a1e2e68c1a385cc1a3878b9d347cda53a74c193e70ca0367cc983070ea73078e1b4694da3306cc193660f20386911b3670e9b346d21b2e84b984898b1a3288b1a32c4ca34874c9a3474d1c3c7cf9b3a6109f3e8cf18386501a3478c9b4070e1e3470c1b3c60e9d386d19f3a7519836691ab3a60d1a (by decide) (by decide +kernel))
    (checkedLeaf 916806720 96 0x3c68d9f426cd9f2c6581d3874c994470f1c2a7ce17386d11e3668d173478e1a3864e9b3868b1c3674f19387501e3658f1b3068f1d4860d1f42790223260e973668d193680c194270f2034751a03268c9d4c88ca1425ce233e78c9a3a68c1f3668f1e426501b4680f1c3260e174488d9c3e610963268c9d425cd1f2e60d1a308cd9d3870d1c409511b3260d183468f1b366cd1d2c70e1c3294da0346cc1d3474c193a5ce1b3c610a1 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 917593152 96 0x326cfa33660e1c3864b1a3c60d9c4a78e1a3884d233474c9c3860d1f426cb9e3a7529b3264f193474b9d3e68d1d3e64e19587109a366d09b3688d1a3870ca23258f21368099b3a84e1f3470ba136ace183a58f9c3a68d973c80e1a3c78d195060d973868d984474e1936750183078f9b3a6901c3a7101742713983278c9c3c7cc163064d22385d19d3665096386ce1d4670c964880d203a74d203078fa24870e9d3064f173e8139c (by decide) (by decide +kernel))
    (checkedLeaf 918379584 96 0x546509d3c64c1a3470e9b366cda33080c18366d31f3674b1e367cb1a4661098345cd1a3864f173c70c994658c184a74c9e2a7cd19385cc9f3a6cf223664e19486ce9c4270b9b3c78b213e60d1a465cc19366919c3270d1b3674d1e5c78e233088f1d3874ca03060c163460d1f3460b9e2e80e193e70e984468d252e80e1d2e5cf273a60d1e2a84f964068e983470d244664c994870fa23a9cf9b4e8cf9b3270d9f426cf193c81220 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 919166016 96 0x2c6ce9d3268d1d3e74d983660b964460d173464c1e347cf192e5cc993a7ce194678c9a3464e1e366cc1e3471198308ce1e4668e193a7919c3668b223864e992e70e1a4064ca43e6901e305cf9a3a70f1e4264d9d3c58e173c60d9a3a8901b50651183e6d09944791983270c984060c1a368cea0306cc1d2a70f1e3470b993458d994070d964e5cf9a386509e2a74e25387ce9d2e5cda03074c9c3280c9c3a60e993488b993468f1b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 919952448 96 0x386cb9d367cc99306cf1b4478d1b3469219366571a2e8ce9a3870e972c70e9c3860d9d3a60d1c3c98c195470e274284fa4407129c3c60f9a2e60c1e3054c9d2e74d1f3054d9d4674c9e3068e1b305cc9c3860d193a74d994c74e992e70d99345cd1b3660b1a2c74d9f3a84b193660e1d4668d9f3860e193664d9a307901e3698d1c4c690193680e1f3a64e96487cd1d366cb1c4060c1a3e74b9a3674f1d3870b9b3660c993864e1b (by decide) (by decide +kernel))
    (checkedLeaf 920738880 96 0x3e6101f4c64b9a4864c1b44851285074c232c6cf1c3460da53490e1d3474d983a893a1387cd993674d973e693203694e19406cb983a7101730950204a68d9a3864e1b386cf183070c174c8cf1b3878e9b3068d2e3a751993a68d1e3c68d1d3071199365cf1f3c68d973468f18307d01f3a6cd983864b983a64c975084f1c3064b9a3278c193468d9c3c558a03c6cd1d3864f1e3260c9a3a792974680e9a5278f1b346cb9c366cc9c (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 921525312 96 0x305cc9b3a60d993c650253490e1b4a58c983264e9b3474f994258d1e3664d1e366cc9c3254e1d3058a9b2e74f9a4460d9b425cc9c4274d1d3698d993e68f9a3270d1d366cd243e7cda44070c16348121b48693214660d222e74fa03460c2136611a13a58c9c4670ea13a68d1b3488c1b368509a3468c9a3268ca13460d282e78e9b3a78f1d4a7ce984474da43e74e1d3a7ce1c3284e9a3074c1a426ce194058c983264b9b3464a9a (by decide) (by decide +kernel))
    (checkedLeaf 922311744 96 0x386cd9a366cd222e68e9b386cf983258c9c3a6cd213a64f1b3a7cc1b4260c9c3878f9b4878d193c68c9f305cb9b388cf1a3a6101c688d3a0347cea73c6cc1b3070d1b36750a64870c1c3a6cc223c84f1e3868d1e486cc9c4258f984c58c9e386911c3e70ea23694eb0326ce9a3668d99368501c367cd1e32954193284e9e3a80f993e6cd18406cf1e4e6ce9f386501a3a6ce29385cd174278d19366cc9a367101e3084c9b2a68c9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 923098176 96 0x4068c1842690184674e9a346911c3e80c9e3274a993a753183e90ca03464e1a328cd9d3480d9b3460c973e6cd1c3260b9d367caa53e58da3366cc9c3278e283e5cc9c3a7d09c30610183a58b18366cb982e6cd1d3a78d183c70da0326cd974478c163a68e9a2e74e1c36693193a71098328111d3a7d09e3270e1c3888c1a3a6cc1c3e7511e3264fa0305ce9c2e70f983660d1834853173470ea52c697233660e1f4a70d1d3684d9a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 923884608 96 0x3c70b98327511a446ceaa34791983e58f9c4094ca53690e994470c99366cf1a367cc983268ea03274d9c3e80c99387522a34951233a8902a2e650193860e172c5d32a3670c223670d1b326909b3c74e973c68d184060da63884d9d56690993260c9d488121b3c84e1d366d0213890e1e366cd1e3478c173674d994480e1f2a64e21467909a3c68b183a74f983468d963e68c9e366161b388d01a3a70d98468901a3274d9d3660e1b (by decide) (by decide +kernel))
    (checkedLeaf 924671040 96 0x2e68c9c3470f1a3094f99466cd1e3e84f9a346d39f3880f1a40b4ba242690a03870f193464f1f3684e1a3a64d183074ba138a90153e6cd1d2e8d09e4678b9b3070f9a3c70c1c3480c984054b99346d71e306ce1b4278d283c74b9a3c68d983470e9f3488d9d3060da1388cc1d306921c3864b9f3070c1f3474e9a387101c4084d1f3294f97346d09d3460d2230791974878e983e74e9d4c7cd1f3868f194080c9e365cd9e3464d17 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 925457472 96 0x425d0244474ba53a64c1f3254d194060e173270da13670c963e58e1c30691993a78b963660da64070d993070d154e6cba5306ce1c3e78d1e367cc9936650203a5d0a6405caa13c80f9e3c70f993c9cf193864b9d3870ea03868d244680e9a3e5cd1f3460b9d3678e1d3678d1f5474e9c3660c9c3c68b193678b143658f213a74f9b3674d1b4e8501b446ce1b466cc983c6921b446ce9b4858e1b405d11b365d2a2486d0293060d17 (by decide) (by decide +kernel))
    (checkedLeaf 926243904 96 0x3878ca33064f1f366119b386ce994484e194674f993878d1830610a03664e9a3658d1e3474f1c365cd993868d9f3e6cb17346cb985470c18366d0993270f9b4474f9d427cfa73668e993280f9a3e78b993260c9f2e916174470f1c34693a93860f9e367cc1f346501d3a68f1c2c68d993a7121d3258e253468c9f3270f1a307cda03664c163c70a263a6cc9b48691993664f233a6911b367cc1d385d0243074f1e3268f9d305cc98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 927030336 96 0x388981e3274d9950690a03c74f9e387cb9e3ca8e9b326112038690993e6cc1b3464f173a88d953e80d1c3894f2032658a13a84d1d32610233470d9b3a792984070e183688d9f5858e1f3258d9c405cd1a38710213464e163274e223a652a33870d9a305cda02c5cd9b2e78c1e2e6d19932851993a60e213668f9a4278e173880c9e3e6ce1a3a691154a64d9e3060b9c4058b993870ca33670e1c4070d1d2a7501e4264c20366921a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 927816768 96 0x3864b9f3e58c993464b9a3070b9e3a60c1b328ce983078e1c3474e183474c9f3670e1d486cf1a3e6cf1e3658b1e3e6ce1f3e68b99325d19b306ce1b48711993c6d0183278e963870e9c3c80f1c3864e1c3878c9e346509b3c7cda53074e204074f1e3e614982c650a03880d9b2e64e1b3274b9b3c6cf9a3678f9e366ce99367909b366ca993678f193460e9c3c88ca53c7901a3e98d1b3074e183864d9a346d0983a94d213674f9a (by decide) (by decide +kernel))
    (checkedLeaf 928603200 96 0x3a78d9f3c8cf193e64e19385cc973870c1c3470da02c54d1d3280d1a3a6cd184260d193474ea0366cda03a5ce1a3860a9c2e78c1b386ce1a30750964698ea13488d1a4488b1f3460d203860d1c425d0253c80d1a3a74f9a326cd173a5d19b3858a96328131a3868d1b307531c3a64c96306d01a4868c183660d9d3684e1b3460e20365d0a04260e26387109f3a80e1936a4f1b3a78d203a70c182a5ce233658c9e3c68e9a3a8901e (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 929389632 96 0x3c70d9d3288f9f4058c9a3e84f1b327101a3870c972e80e1b3860f9b326cf1f406cd993a78f9a3470c1e3e64e1e2c552263868e1a2e98c203264e1c325cc1a3a64da1348d1993678f213464e983878f1e3268b993a64da24878f193860e1a4070e1b3070f19366cd184268f1b326cc1e3a70e993a9cf172a64f973478d193278f1b3864c1b3c68e243a74d1a346ce233a7531c3068f18365cc9b467cc1e3468e9b2e6d01b366cda7 (by decide) (by decide +kernel))
    (checkedLeaf 930176064 96 0x3460e1d3060d9a4068f2942690173478f1c2e68c9d366cf163660c17366cc1e3860d9c3880d174680c1c366cf193068d1e4068e2356a111d3e68ea52c6529932650993068f9f345ce9b446cda13678d17428ce9a3c74c1b3e68e9a3688e983c8919a346d2194878d244294c9c347929b3c6cc9a3870e9d365ce984264c193270e1a3674e1b3c7cb1b3a74da63a5cd983880b1b387cb9f3274b233a6909e387cf9c3c6cc193a60ca7 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 930962496 96 0x3e68c193679016547111a30656a0366cf9b347cc98327cb18406cd1a3860f9d3a90c993070f9d325909e3a90da1367509a327119f3270d1c306911b2c6cd21306901c2c60f223664ea1386101d2ea4c21467ce213280d1a3068f983c6d01e3088c1e3464c193664d1c327521b3460c1a306cd192c78ba14280d9c3278f1b2c64e1b387109a3668e983e7cd1a2e64c1c3074d193ca0c1e366cda03e6ce9d386cb9f3470e1a3e64c9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 931748928 96 0x346cd1d3a71118306d0264668c1936a92224068e193060b9a4464f9e3a60b983878c9936a4e233080e9c3c80f984264c1d4264c1c3a78d223264d9b2c78e1d4270f20309111f325cd193868d9f406921c4468b1d387cb22467ce1a3278f1f3c70f193068c993070d9d3c74d17467d1a0326ce1b407cd9b3a74e1d3260f983870c1b3a68f9f3870c1c3a6521e346ce1a2c78c213a64d1a3c84ea43e6cb972c70e1b3e6cca13864c9d (by decide) (by decide +kernel))
    (checkedLeaf 932535360 96 0x4278c18346931b3490d1c5c60d1e3684e9b3a60e1e3460c1a2864e1b2e6ce19346909b2c60c15326139a387d21c3278d1a3870f1d366919b366111f4098f983c60da24270d194460da13270e1a306cd262c6519f3a690183280e1f4464b9a3c64e9c325d0173278b1e4074e33325cc9d345cd97307ce983684d183c5cc1d36610213078e1c4468d994c88c1d2c70b1e365d09b3464d17307cc9b3a550273088fa14478c9a4070d99 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 933321792 96 0x3a60c992e6931d3e64d9e347909b3c9129b3668d1f4080d203878c193a69118366d3a05e5cb9d4468d1b2678b172e7cc1e365ce993468c1c3c64d9d2c68e262c8ce1b3e78ca54a84c1a3a68d9b3c6909b446cf1b3e60c15406d1a14070d98385cc1b4060e15406919a3c84da43078f9e2e69097465cc9d3e78f22507ce9b3c5cd95427ce193a7141e3e5cd983c78b1a3080e983c69118347cd9d34a0c1f34712183a70f973e60d1b (by decide) (by decide +kernel))
    (checkedLeaf 934108224 96 0x3a68c1b3e84c1d3c70c1f3e70c9b3a60b9c3a691a43068d1b4e64d9b3664b973c54e1e3c80d1a2e691a03a78e9a446ce1b325cd9b385931736b0e9c446cc9b347ce1b365cf1e367152a4c58e9e3070f963a54b24306cd1b307ce9a2e68e192e6cd9e2e6509c346cf183468f1b346cc1d5c74f1b346531d3270f993674d164480d1a3a60f172e78e1d3c81119407d21f3264da13664d26366cf9c3a691193278ba1326cc1a4864e9b (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 934894656 96 0x3e5cf163a80c953060f1b3a7cd98368cf9c3674d183e6919c2e64e9d3e5cba22c70d9a366d1183a68c20327939c4a78f9b3a68f99345cea03874c1a2e68c213080c9b3c64e184078c28325cd9d328cb195464f9b346cc9a2e64d983e6cf962e70e1c386cc1e487521c3688e1c3884da24068e1e34694203868f9c347cd9b3e6cd1d32610223870b21386ce9f56653a4326139f4258e9b365d01c3874d9b3c78b9d2e6cc9f4c68f96 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 935681088 96 0x426d01c3868da1368909f38994214c790a23460e193464c984058b9d3868d1c3aa0b173460e202864c9b3a78c993268c212e74d9d3a5919c3668d1e34a4c9a3488d972c64b953c6121a4264c993874c9d327cc1a367509d2e70f213e64e99386d11a347109e386501b3e64c1d468952332c0c1b366ce1d3c74e9b326cf1b327cea03281299367cf213664e99386cda03c6cc253c60d9e327cf9a3670e1b406ce194468d1e3070fa5 (by decide) (by decide +kernel))
    (checkedLeaf 936467520 96 0x3260e973668f9a4088ea1326cf2630712203a652993a78f1c4880c9a465d11d3464ea53254e9a3874d19307d2a43880b993084f183c60f9c3678d1d3c7cc1a4a64d9a3e6caa12e64e1a385cd9a2a68c1f426cda23674e243278ca03474f9c3874e9b3660c9c3a6cd1b2c70b9b3c74e993a70c1f347d0983e84b99348119d3a74e1e3a68f1f3c74e1e4264b9a3868d183c60d1d2c5cf9c3668f9e387cc9d3078d1c368189c2e68c95 (by decide) (by decide +kernel)))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 937253952 96 0x3664e213084f9d3674d9a2e94c9e3ec8e1e447519e3870d1a346cf183868b96426cd153a64f973068a9c2e80d9b3a60f994a7929f386cd17347cd194678d17366cd9d3498c16326cc9e3464e183460d9c2e5cf9a326cb9c3a58e183e60e1a366cd954a7d0194a7cd982e68f17366d31e306d4193870d173c68c9a36790203c60c9a3c64f1f5278ea1367cc9e4a6cf9a3088b1a4098e265464e1c3268f984a8529c4a69319387ce1e (by decide) (by decide +kernel))
    (checkedLeaf 938040384 96 0x3a6559d3e84b163480d9a408cd1a326cc203669118345ce1e3260b993c74d983a5ce9a3a6ce163468c1d4288c9b3468ba0465cca3326d09b3a7d09f406909736598a23674f1d3474b9e3e7919e2e7511c306119d3e78fa1325cc184478c984668f1d3c68c193660d9c3468f9a3660e193270e19305cc9b2e60e20327cd17305cc1f325cb9c3478e2b326119f3a9911c3e8cf173a5cd9c3474e25327cd1b3c78d163a752973c64d9d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 938826816 96 0x366ce2c2e78da23094d1a388cd9b3674f962e90c9d2e6cda03288ca33e6cf1e4660d9e346cea83664f20487d01e3660d9b3a7909b485cea22c64c1e3064da83468c1e3a70b9d3a78e9c3878e1c3a751234880b9f5858da42e60d9b3260c1c3278d173e7109e3270fa42e6cd1c4868f1b3a9cc9a3060d192c78d213c7109b466cba34c74ea03a6ce1a389531a347cf203260ca13664c9d3268f1e3a84d24446909b3680c1d307cca2 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 939613248 96 0x3468e9d3a6ca9c3478e1b3274e1c4064b993e74d9c3c50f9d3078e9b3064f1c427cc193c7501a3c5ce9a3a70f17365519e3864e1b4464d9d3480c1a3088c973664f9c3290a964480e193060d193080b9d4478e973264d183060e1e305d01d3088c984078d1e3270c993874c992a78c9b3270c993060e1d3468f9b3c84c1b406cf9a2e68f1f3259019328d0153668ea03c6cd193660a9730610193c7119b4298c9d3068e992e8ce1d (by decide) (by decide +kernel))
    (checkedLeaf 940399680 96 0x347cd1d3074fa13268f20389d19e3684c9a3478d1d3878b983884f1c34acda33664ba13660e1a325d01c3268c1b3e60e1e4894d1f3678d9f3670d1d327cd993c6d1a63694f193c68e9a2e7509a3a70d1b4c850973280d1d3074d204284c9a326ce203674ca1445ce1f46650173278d9c345989e445d09e5a6ce1a3e84e1e4078c9c3c88b984270b9b3a690973e68e9f3678c9b3474f1c3270a9e4060c1e445cca02c78c1a3a7ce97 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 941186112 96 0x406cc1f34651983c70d9a348cea13c7cd1e4090e213e64c993860e9b467d61a3e74c9b326511d3860e183668c9e307d0193664d9e3ec149c3878e1b426cd9d5458d973668c1a3470c233a78c98426919e3464f1d4868d16408511b3e64d163064e9b3660d9b306d01d3e6501a3068c9a3c88da2407cd1f2c8509f2e64d993a84c9a307ce1f30790193a691a33070c1c386cd253660d9f326cc9a4878f1d386cd99387101c3a84f1a (by decide) (by decide +kernel))
    (checkedLeaf 941972544 96 0x3a68d95385cda1367ce1540810195e6cd1b4c84c1e326939b2e7ce173e74fa23864f1b368d5972a6cd993878da83258d1b426cea2347519c3274c1e3470c9a3e78f9d3670d173270f1b4c64d963464c9e3054d1a3e80c9d4070c9f3a6cc9f388cd9938611173e5909a3e5ce1c3a64d9a3470ca03488d962c68e9a2c84e1b3668e223868b173c50f1c5a90ca23068d964660c1f32592a13070c253860f9a347d41e3678da73e74d99 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 942758976 96 0x326901e3468d9a4868c263058d9e3464c19346cd963274e203660f1b388cea63674f1a3a74b9c3a70e1a50550193aad0173464c20366cb1e367d01e3c78c99325cd193268c1b3274c1a4470f23306991d3c80c1f307d0243870c1a3278f9e34711993478ca53690b1f4268d993a54d9b3474e1c3060e1d3074e9c425cd9d327ce1b3a70e163660e1d4a6cc1c3c6cc9b3874e9f365cc1b4a88d2b3860d1d306cd21367109c3e78f9d (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 943545408 96 0x4078d9e308cd183464d9f3a68e194078e1b2e7cb9a2e7cf9b3a70d9e3464f1f326121a306cf1c2c68e9d3a60f1b486ce1a408149a5064f9b3478f9a3a68d982e691985684e173c74c1e406179b3e60e982e68f192e80c9e3860f9c3874c993670c9a30a8c994878f1a3a68d9d3a6d19c4494d1e3258e193a78c9a367129d38750983470d9b4480c98328ce1d36652972c5cf1b526cb1a3870ca13a70d9a4060ea43a88f192e7cc1f (by decide) (by decide +kernel))
    (checkedLeaf 944331840 96 0x4064c983060d2038b8d9d3270e17406d01c3260e1a326cf9e4060c9c3a6cf1b3468d1736691204688c963660e1e3c5cf9c3a78d182ea0c1e3864c1c3868d9b487911c3274d1c3ea0c9f348cea02c71116346cc9b4280f1c386d2243c710a3485cd183e74d1f3274d9a349129e388ce993075417308cc9f2a650173a6131b3878d9c3c84e964268f9a346cc1b328121b586149a366cba83264ea5326509a3458b9b4270c963670e25 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 945118272 96 0x3464d1c366cb9f3664d993070f1b387d11a3a88e202e7cf9b3478c98347961e3e6d4193284c192e60da22c64e9b406cd95445cb9e3a7cc9c2e94f1a3e74f1b4074b185c74c2f367d1a1446d018345d21e3678d163878c9c4660d974284d9d3e5909a3074f9b4064a9d347519932993aa3c9509b3270f183470c183e60ca0385d1972c70a1b2e74e9a386cb9f3850e9c3480d98366961b3068e193488e224c64e1c388cf9a3274c9a (by decide) (by decide +kernel))
    (checkedLeaf 945904704 96 0x3870d9b3088d9b3454e1a4058fa03a6d0212e74f1a3270c9b3474b9e3c60ba02c68e183e64e213868d19366d0173870b9f3868d983a90f1a3668b9a406cc182c7d01b3460c97366901a3e84f9c425cc9f3670d1b4868fa23271025407cd254678ca2346cc993c6cf9e407551f3670d203660d2542653223664e993264c97307cf9b3a64e993868ca23c7d2194a54c9e325ce983470f9b3c58e1c347cc983c64c9c426909d3078d9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 946691136 96 0x366501b4264b1e3268d183670b1d5084c9c3e6cc9b4090c273a70e9b307cd9f2c70e184280ea93c6cc9a3064f1d327cb9b2e74d16329501c4270e1d546909a3060d1e2c74f1a5c64f1e3e6cb964080e1e366ce9d365ce244070d1b3064f9a307cf9a3084b1b3688c1d307119a3670d9a3460c994864e9f4664b183878f1b36710993670d9c3280f202e70f973688e98407ce233060f1e3278e18326d01940acea43880b19308cf20 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 947477568 96 0x5c616a13e9cf9c4e78f214670e173478b9a326d422426141b3268ea32c64e163a7d2a23c64f15346d09a38790993888c1e3a8d01d4458c243674c973c88d9b3e70b983268d9f4084d9e3278e1d3664e1f326501e326509e3ea8d274260e1a4070e1a4278d1b346cf1c3870ea23674f983074e9c4e64e183270f9e3850e1a3c651173c64a193078c1d3278f1f3664c9a445ce9b326cf974270da03274e20305cfa33878b9a2e58d98 (by decide) (by decide +kernel))
    (checkedLeaf 948264000 96 0x3474ea5306d121347d1193c6101b3c78c184e64c984878f19428151a4260c993e74d1b3064c973690d25346901d2e61018306ce1b4264e1a3e88c9a3a74f9b386cd97326cf1b3664d192a64d99327541d366cf9a567cb9e347101b3890e9c366cd9d3058f173070f982c78ea03e60e17369ce9e4a6ce973068b99346cda63870f193c70f1b3460d1a3468e9b365cd9d3460d273a6cd273460e1b4278d9a3a68f1d3a90f9d3e80d1a (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 949050432 96 0x3268d9c3468b1e3e68d1a4264d192e6cd1f366cd98388cea6326501d4094d233868d19367ca9a4470c973a894184298e273268e173a64b9d3070c9f2e90f1c4090f193a8501e3870c9b3270d9d3458d1b366cd993860d1a5070c16307919b3698f1c3674c993254c9f3e84c9a385ce16307101e4264c9f406cd9b3274b9e347cca32e7cf9c3268c213aa8e1d3894d22348cb9c3670e983e68d214858b9d3a6cc9a2e68e183070d1e (by decide) (by decide +kernel))
    (checkedLeaf 949836864 96 0x366cc9b3660e18446cc9a3a70d1f3e5cc963684f193e70d1b38611183a78c993468c99428ce193c7cda44278e163670d995c78d9d326cd953c650213a60e964474c203478d2136810a33280f17326901e3284c9a2e610183474c984464e963a791994068e1d3864b97447cc193074b9d2e8961c325d19a3668e9b3468d1b3a5cca02e84c1e407d01a386511e3c70e98385ca9c46ace9d3474c993460c9d4870d205280e202e68c1e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 950623296 96 0x3884f1c36a4e17307ce163468d1a38610183c7531b3060d96326cd313c80e1f327ce96426cf19346d21f2e850194874c19326cb9d3468c983268c97446cf1a3874d9a3668d1a3e78f9e2c8cd1b3678d1a2c6cf964c84f193470e9a3870a984070da32c54b99365509c4a70f1b3e70e1a4498d9c3864c18345d0973c64f1c2e64e193870b9838a10223e7519d3270d97387cd994468e9c2e5ce253a8d1194070da13864e143a75022 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 951409728 96 0x3458d9b3680da14264da93268f1a4070d1d3468e1a386ce1b387501b326d016406d01b3cc0e1c2e68b19326111b2e690173664c993468ca03070c9c2e6cb9f3860d1a2c70a1d3a84e1b366cda4327571a3e7cd1b3678e1b3e6cda73a7519a3478c1a3c70ba43a6cb1c2e54e1d3078c1c3a70e1a306cf173658f974a81324386ce1a3078d99366909a3070f1a3470d983864e1c387d0173e64d1a3a6cd173268d1a38691983874e98 (by decide) (by decide +kernel))
    (checkedLeaf 952196160 96 0x2e7d1212c78f1a325cc173e7cd223864f173c74ea23080d9c3270ea6326111b3c64c973e8912330610183060d1d3064e173a70c9c428519e3c6cd1f4468d9b307109d3e68e993060f9a3c74c9d2e98d984074ba03664e192e64d993884e19366ce203464ca23464b193868f243864f243478f1f3c7d01e3e74d9d365cd193a74c30406511732610a1486cc963090e1d3c6519b3c6cd1b3e8119d3aa0f213480d172c84f9b347cd9c (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 952982592 96 0x36652194678c9c3054aa23868c1a3490f9b3a98d1c3a70d9a3a74e993c64ea13268b9934712213498d1b366101b306921f3470e97349929b3c70c212e5cf9d3260c9a3078da232810a2387519c2e6cc1a3a6cd1f4a5cf993a8ce9a3058d1c307d39c3070f193080d233860d1e447501e3074c1d3a6ce1c3064e1b3a84ea1307d028345ce1d3a6919c386101b3470b983078d9b328d11d3078c1c3c6cd9d367109a406ce1b325ce9b (by decide) (by decide +kernel))
    (checkedLeaf 953769024 96 0x3270f9a446cd993e6ce19387cf1a3a88e1c2e60f1c2e64c1c3e64e1b3870da13a7101a2c80d193a6cc283270a983c7101b2c5cc953078e183a5cc9a386cd982e70d973a84c19406911a3894e9e3a64e9c4080c1b385d0192e60b1d3464a9a3868e1a4058d953268d173c6ce9a3c64f9e4a6d11d446cf18445911d2e60ba9428cc193a7919b346cd194065119387109c2c74ca03a650173a5ca1a3874d9b2c74d1b3c6ce993a58c9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 954555456 96 0x467cea5386cc983a811983a68e9f2c78c1a3e60ea0465ce982c68e1a288cb9c346cd99365cca3467cb9d3088e1a3084b9b4470d993460c1d3c64c9c425cba83a64f9a4278d1c3068b9e366cc213490d9b3e80c963074d1b5090f9c3064f1a3c68ea32e7cf9c2c60f263c6cd9f3c6cc9a3e8519e3e64c263064d983a6cf9b3c9cd99326ce9c3894f1f2c90c9b3e68fa14264d97325cc9e2c652193c5cd99468cda0427cea03670ca2 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 955341888 96 0x385d8182c70c973e50ba03278d993c695194860e9c367cf9c3674c173868e9d3874b9f3c70f1b3494c9e2e74d26426ccaa366501c406931a3464c19347ce203e64c993688f1d3680ba0306139c346cc1c3c591212e74e1b3064d9a327d09a3e6ce973478f9834691183474e1b3660f99486ce9b44512183a78d9c405ca95386cb9f3c98c1a446901c2e7901b3665119387d119386d19b4a7111d2c6501e408109e4a790983c78f9b (by decide) (by decide +kernel))
    (checkedLeaf 956128320 96 0x345ce9d4060e973a61097446d09d3a70c213464f983e60f1c5060f9a3274f9e3a68e194868d18407129a3a64d194c78d9e406cd9b326111e2e58d9c44a0c1e3a7111f4084f233664d1c547ce9d3668c9b366101f3670d973494d193864e9b3074d9d346cda33464ca83280b1d366521a325cc9d3684d9b3470e1a3670aa23c94e1b4478d9a348919c367511a346cc9d36712a43e54e9b346cf1d4074d953e64d9732b0f9a305ce23 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 956914752 96 0x4c78e203c60d1d3a6cc9a3868c9c50691163278d9b446511e5668c163470da13c78b9c3a8cf9c2e58d973a89094406cd1a3874b19306cc1e3464d9b3480e9e4878f993470a9c306cc1c5468e1d3464e9b3a70b9b3868b9c388509c326cf9c36810183484c1c3474e994084ba53660e1e366501e3c64a9b3884f983e70f223268e1c3e64f9d4690c1c3098d2134c4f9d4068e1f3460e223e78e9a4274f9c3e6cd9e4c70e993c8cf25 (by decide) (by decide +kernel))
    (checkedLeaf 957701184 96 0x3668d1c3064c1a3874f193678bac3c8511c409cd9f3694c973268d1b3858da13a7cd973070b9b4070c1f3c68da03460c1b386ce9d3a8cf983474c194858e9f386cb9f2c68c98405cf183070f1a3c60e202c70d1a3cd501a305cca42e74c193278d9a386cd243284f173064d1f3670c9b345d11f2c68da0386cf1b4054e174060f9b3664c1b3674c9f3e78d9b487909e3a60d213c78b9d3284e143670e1f3468b983e6cc9b40acc21 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 958487616 96 0x3878d1d327509a3a68c1a3664c993678d19306cf9f3060e973a8ce1b3480c2236a4c9b306901c3270c1d2c74d175c88f1c3a6cf1d3c80d9d3258e1b3a60b963e6ce9b3e78f9a3288e98307ce9a327901d447911b3070c1a2c60d1c3078e9936792192e88d163478eb2426919c406119a3065219369cc21346909f386cb204e6121f3870e953060da23674f1b347cc99306cf9f347ce1b366cd9a3458e9c3274d1d3e64f24386901f (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 959274048 96 0x3e5cd2a3a7cd1a3678b9b3c7901e326cb9a4260e192a60d1c3660d1a2e54e9a3684c193e6cf9b366cd1e326cf97306d51d3260ea03a6129a467139a367cd1d4464d18506cc972e68c983264b97306919b3458e203c6ce26546cc1b3660e974084e173268d183870e1c3670d9a387cea2348cf194078e973070ea34068c21365ce222e65396306111a2870f193e6cd1c2e70e9d486929a3270e9b3c70d9e4c74d21326521e567cd95 (by decide) (by decide +kernel))
    (checkedLeaf 960060480 96 0x3c60ca13a64ca4366cf19347cd1a405c9a12e791183860d193e80c2a3074f1a326d0982e6cf9a36691964274f1b3a6cfa03270d9b3e78b96347d09b4c6911a4274e1b327d19f3668ca02e74d1b3464c9d3860da12c68d173874c1b3c74d1b3860c1c3460f173c74f9a2c98d98405d4a43870e9d4258e9b4068e1e40812992c60c953c715993264e212e711993e80ca12c5cf19386cd993e60c1c3274c1e367cd213660c1c3458f98 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 960846912 96 0x3464e9b2c80c1c3494e1a327901d3098e9e3e54d9c3a68c97367cc9c3274c9c3c88f9a3458c193c6cf993869119386101d3a74c994258fa0427d01c4070e1f3864c9a327cb9b3a68e1d3690f183874da2326101f3a5ce1d3680c2e3690d98346551c4668d9d3478f1b3a60d983670d984078d97326909b367cc193864f9b386cd15446d11d3074f223468ea63464d9e3078b203a5d01b366cc1a3c60e193c90d993464d1c3070ea4 (by decide) (by decide +kernel))
    (checkedLeaf 961633344 96 0x3474f1a327d2994460e182c612973678d283684f293a6cf1b3e6cc9c3264e9d3278e993e68ea33a80d1f3478f1a2a74c1b3070d9e3274e9f3470f9e4c80d233874d9a3268fa14674f99387909a3660d98368101e2e8cba23668e1c3e64d9b3660d17447cd9c3478c1d3674e1b3e7901c345cd983a58e194268d9a3e6119c3e8d217328cc9b366cd223878e9c4e89018346509a386ce183e68d1c34611984474e1b3880d98386cda0 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 962419776 96 0x4e6cd164280d963264d983a74d9d3284dac4878f163864b9a42550213878d213074c1d3258d1b2c5cc993088d9e4064d183c80e9b3c6cb973c68c9f2c6931d4664c9a3884e2c325cd1f2e74e1f3a68d99467d225326cc9e328cc1b3694d193280d9a3c70f213064e97327cca02c64a9d3664e1e307ce9a3470d9d2e88f193470e1e2e58d9a3070e1f3284d9c326cea63674f1a4060e9f3678f9b3084f1b2e6911e386cd1a3c60c1a (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 963206208 96 0x429ce963e6cc193a64c9c46a0f9e346cba3306ce193060f984478c173c60d995260b193a6d0252e68a9c3480f1a3474e1c3064d1e4478c1b3e64f1b3484c193c68f9a4898f1b4060d9d327cd1c3460c9c3c690172e7caa44c58f174484f9b3c88e264c80c9b4c5cc184668d993478e1e2e7cc9f3660d16467ce252e60da0326ce1b4a68d9c3c60d22366cf18348ce9c405cb253478da33868c223a6919d325cb183a6121b3078e19 (by decide) (by decide +kernel))
    (checkedLeaf 963992640 96 0x3268e9c3c64d993c6d119327d01e3a814183868d993e6cd173c6d0193a6cc1a4870f1f4270b993a88c9f3260e9d445cf1c3c60da0326cd9b2e98d9d507ce994670d99326cd9a3a6901a345cc9d306ce173464c994074d9e4868f1a3678d1d349cf163880d9a385cf9b2e80c973e6cf9e405cc1c40612195464c9e366d01d386cd183874d173c80b993a6d0a12e690a138791a03664e223660f9d426cb9a4e64e9f36610a43a70e1c (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 964779072 96 0x5e68c1b366909a3660c1c4264ca23c64e1f46891272e8519d3878c1c4e64f1a3c64ea44a64c9f3c68e1d3a70da12e58f9a2c80da4426cf9a426ce172e60f193e750a24478d953268f183674d193c80e984078e993494e9b306cd98466cca0346cd9a4064f203480c1a307cd1d4084e183e650973664c9d3a6ce1b3e74fa6348ce283658f1a386929c487cda43668d9836852214265017446cc973678e9b366cd983e74e9b3074da4 (by decide) (by decide +kernel))
    (checkedLeaf 965565504 96 0x2e98d9b3a60e9c3e8ce9c3e74d9a5279099327cd18385cf1b2e64ca4346ce974268f173a7519b386cf9b387cda12e78e9f34696993678c993084c1c3068e233684c9f4468c9a34610233470f1632691a04c6d21d3c6ce173670d1e3e7cf993274da23464d9d466cc9e3870d9a2c650ad3668d963c7cc1a3a6cd9c366511f32610182e68c9e3a68c193874d974270c173068d9d3078e9b387ce9a4260b9e3260d1a365cd9c3464f9a (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 966351936 96 0x3a78e9d2c64ca23474e1b2e5d0993c74c1b3284e1a3a70d1c3478e9e3664b9a3284d1c526cc993a651183498e973c68c9b3264ca03aa4da5485cea33e64c9b345ce973a6d31d3e84d193860d1b4068d193664d9c3060d9b3278e1a3864c984070ca64664c1a3e70b97367511b346109a486d8194068e1a3e88e1c3c80b9f3671416306511c406ce214268a97385cb9f4078e1f3280d194668d1a528509d3064e9a3e5cd1b4294f9e (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 967138368 96 0x3070fa53864c9d34a909c326909b3884e184270c9c3868d183e68e9c3070d963670e973294c1d3068fa23484f992e6cd21388541e3470c973060c1f3278e1a3e6cc193458c9f2e7911f2c7cd9b3a78c192e58ba63c64b97346cc9c3688c9f2e80f283474e9a3a74b9c326cd253664ca134a8e17367901f3864d183c84da13a7cc19327cf9b3290d9f3078e9f448cd9c3278d9c3c551a12e70d1c386131c3088e9d2e70ca03864b1f (by decide) (by decide +kernel))
    (checkedLeaf 967924800 96 0x366121a3890c973c74c9d386cc173664f9a3e6cf1e4060c9d38694a03e8cc9d3474ca738851193664e9b605ce9f2c70c1b3c74e9d3c64b9a3874c973a5909c3078c993898c9a345ce1a3c64ea43e60c1738610263a5cd973e6cf18326cf1b42713a03674c1f345cc1b445cc9e3068e1d4484d992e74e1b2e6cd1c406cd9a38652203e90b9b3468f99327ce1c3668b99426cf223698c203a74d1b306cd9b3670b9e4478d9d3480e9a (by decide) (by decide +kernel))))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 968711232 96 0x3060e1c3660d973868b9f3684c1b327119e387cd9e3858e203c94d9c30792163474f9e3464e9f3468ca14c68d984068d1f4468d183874e16386132b3458ea13864f9a3064d23426ce9d3a6109e426cd233ea0d18346cd1a328ce173670c993c80d204270d973a64e1c2c68da03a84c97387d11c2e70e963a74c173670f1c4078c9c3690c1c4a68d1f3270e1b3e5cc9f349cf9c3674d223a8cd1c3270c1b2e60f25405cd1a2e58faf (by decide) (by decide +kernel))
    (checkedLeaf 969497664 96 0x3868c194464d9d366d0183660a9e2868da8387cb1b3e78e1b4274f1b3670d223260e1d3474c1f3260e993874e1832810963064ea03c58e983a64c183080e1e32714a0366cf193860b9d3268f18369511d565cd99346cda03074e1e3e68c96325cd9b406ce1b329501838750962e68d1e306931d3468c963470d973464d9a3c64ca2368cd213264b9c386cf1b4074d9e3060c974264c17325d19a3278d9f3c74d1b2e5d0183674d1d (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 970284096 96 0x325cc1d305cd193a6cd99306cf213880ba33c6cf1a3870f172e74e9d3e70d9a3888e993c88d1b3674e9c3c70f1c4478d9a4068e1d3a80ca33c5cc9a347121a347101a4664d1c34690193e60c9d366cd193078e192a6cc1f3488f1e3c690183278e163274c9c3a74b9e3088f1b4868e202e68d992c714983870c9d3c80f193a84c9e3e8901e366d11a405cd193e6d0984870d9d3870d993288c9a366d19e2c74e9b386cd993064b19 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 971070528 96 0x3864e9f3878ca6346cc974674c983464e9b3e68d1b2a6cf983a64e9e3270c1f3c60e9d4260f1b367d0a43c6d0163a68d1d36650183c78e97447cd1a347cd1c3c70e9a2e64c9a3ca0da534610233288c9e3070d1a3878d1b3470e2144610234068c1f3268e9830b4f193864f1b3878c9e3a690183a64e1f3858d1d34650254e60d9b3064c9d3c74d98346cf183670e9f4668e183274c1d3660b204a5cc96326cb9c3a58e9f3874f19 (by decide) (by decide +kernel))
    (checkedLeaf 971856960 96 0x3a7cd9e328531c386cfa2305cc1b3270c9a407d1163284d9b386921a3264c9d4478d9a4080d1d2e6cd213868b17347119c4a94c1e3290e99365cc1c3670f1d4864d9e3c9531b4458f9d4c88f193c750154274ba13298f1a3c8d0993a84f20306cfa1387519a3e80c2e34790a83064c9c2e8cc9d3884e9d308cd1b4878d193290f223070b1d4e70ba1305cd9d4280d983e78e173860fa2345cf9b3258d193664daa3478f983878c95 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 972643392 96 0x3a5cd194090a9e2e90d1e3288e153864e973674e1c3264c9c3a5cf1c4e60f9a3c60c9d3874da1346cd1b3670d1c4464f19566ce9c427101a3e64ea1366ce993c84c97386cf973658c9f3470e9a4280ca12e68fa0407ce9b3288b9d386cb1b3860c962e70c9d2e90d983878d1932612a0386cc992e6ce1b3464c9c367ce9b3a6519d365ce244c78f222a60c203460e1b3c64ea13884d1938951963e6d09d3278b232e6cd1b4064d1e (by decide) (by decide +kernel))
    (checkedLeaf 973429824 96 0x327cb963a64ea1486939d32791973a6cd19385ce9d3c88c9b3480e203060d1b4058d9b4674d1f3a64d193880e9f3658d1b3a58d153064b993671120367901d3868d9f2e60c983c60e203670d202e7cd9b3688e1b307549b466589c3a74b9f3274d9f3868e21366cba63668d1b366901a305cd9e3a58d19307ce1f3264d1f385d29b2e70ea2346cca4547d399305909d4a6cc9d328901b2c7101b386d11e3a74b974698f984a6d219 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 974216256 96 0x2c70d983668d163a592173870b1a3074d9b3278b9932752a02e74c163a88e9b3470e1b4058e163c64b9c3664b9a3078f1a3e6cd9b446ce1f3c60d9836690242a6cd974c6ce192e68e194474ba12c950274068c993c6d01b327129d3a70e193264f193468c9d3c7cd984088b96365ce1a3c7cf972e64c183a68e193c7111962710183268c1e3c614184a64e964274dae347cf9d3e651193470d1e3060b983c7cca4365d0973e88e98 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 975002688 96 0x34acd1d3270b9a3e6cc963870e1a3470c9e3a64d19365ce973478dab366ce9d365cd98486131a3468d1b3468d95406501d3274d9b3874ea0306cf9e4064c213a6cd9d36b0d9d3c64f1a387d39c3688e1e3664c9b3468d983864f9c3884e1c3e6d0183c74d9b48890174a6cd9c3670f1a3464b9c286ce153a90e1a446cd9a3064b1d3260d1f3078e9d3668fa7367d1993880e1a4e74d212c50c1a2e68f184470c9b3278c173484f98 (by decide) (by decide +kernel))
    (checkedLeaf 975789120 96 0x4264d9e3288f9a3470d1b486cd15346d39e386ce9b3268d97346901f366109b2e58f22307cf9f3880f963c58e9a2e6cd993654fa13680d9b4080c23387cf1c3284f9d3674c983e6cd9b3c7cd1a3068cab3e80c99406cb9d36855a0346ce9e3e78c9a3058b9c4a790195274d2b386cd1f3c8cd1d3a790192c7cd973c88d1e5470d982c6cb1a367cb973c84c9d405cea2466cd9a4474c993678e9e3464c9c4270f9b388109a4264e22 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 976575552 96 0x386cb9a2c5ce243068f9b3474d1a3a68c1c446cd1a2c64e9d3474d1b446cf1b3070c9e3268e9d3260f1a367cd9f3888f1b3468c213864c212c6531d3068e963270d1a447911a3484d9d3c88d20386cd153484e1c406cd973e90e214268d9934a50195268f224478d1f3a60ea136710994264f9d4060e9f2ca5016306cc183aa4f973a64f9d3860e9a3a78f1f3868e9c3e6d1a03860e1838790183064da02c68e153890f9d3068d98 (by decide) (by decide +kernel))
    (checkedLeaf 977361984 96 0x3c68e97327ce963a60b9f325901c3274f1b3298f193e8cf9d4868e153260e253e60d9a325d0a1305cc1e368cc9d3274d1b2e64d184054d9d3694ea2406511f3c58c1c348d09a2eccd9f3860c1b3a80b1b3678e184668d1f4060d1b3678f18306cca14ca50a23e6cf9c3468b9d3a68f9d2e68e1d466d19a32718173878f1a4080d2034650993a74d172a7cd2238790993670e9a3078e213864ea13c68d9b3c88c192a74ba1366cd9c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 978148416 96 0x4260e1f427cb983e98b9e4464e9c2e74fa33468b9e3274d193064b203668c9f4474e163864e9e408909b2e84ca23268ba03c68e1b526cc1a3674c983274c204c78cb03a68fa33080b983464e993064da23c5d29f3470b1f3a74c1d507ce1d3e70f1b386909834a0e9954a8f18365cc1c4a5ce9e3a79296388ce9e3478f1a2c70e193a88f1e3660d184a74f204280d983a64e98366109d3268ca03878c1c4068ea93c6cb993a68d9c (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 978934848 96 0x3060f9a3c78f193670e9a407d09a3078e9d4070d163260e194268fa33c6cc1d4a6d31a346d3993870f1b3070f9d3458d183678da74070da534a129a3074d21386d19b3868d9638752193868f9a4860d9a387cca53a68f953460d982c68d9c3a84d1c3868b1e3c70f9c3c64da6346901b34a0b17386909a367cf9a386ce17327d0993e5d21a3680b9c3264e204e6cc9a3c78d9b3884f994e64ba23e70e993260c9c3270e163e58c9a (by decide) (by decide +kernel))
    (checkedLeaf 979721280 96 0x346cc1a3280f1734790a3327cf1c4670c9a3e64e9b4a58d193870da33260c9c346cd202e6cca03874fa43870f1a3e70d1c306ce192e810233e64d9f3074d193274d9a4060d153664d9932b0b9a3a94d993e78b1c3468b9b3668f202a70c97405cb9d3054b9e3678da03a6cc9e3264d1c4260b1e38b8c973a70da13a74d214070e173e61096447d09a3264b993a84b1a4084e9b3e8cf183888e1e3268ca13274f1a3864e1b3e80c9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 980507712 96 0x3474c173064ca02e6d01f3654e983270b983090ca33e60f173670c203860ea03e6cca33278c213860f213c78d2038610a0366951f3c710193664c992a78c193868e203874d9d3270e1c3c74c9b326cca15274f9a3864c1e306101d345d09a3878f173a7929e366919c2e74d1b3e78f204670c1a2c68ca33e74c1d425cf274088c1b3468e223a651194860e202884f202e78d9c405d0993e5cd193064d1e44612a1388101a3264d18 (by decide) (by decide +kernel))
    (checkedLeaf 981294144 96 0x387ce164070d1b3680da038713aa3668d1b3478f1e367901f406ce234e60e1d346cc182c5cc9d3468d204284c19386cc1d3888c9c3668c1d3270e993c6cd19365cca33a68f1b3260da1368cf1832610242e9901c4284f9d527101f4478d1b3274d1b2e58b9c3e60d1e3468d9d327521a3468c193660f1a3694e1c36a4e1b4058e27427ce20306ce183274d19327ce973278c17347509b4058e1a3264c982c5cca1366ce1c2e74fa4 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 982080576 96 0x3268e1b4068d1f3664f1b3260d973488e973054e9d3c7cfa03e68f9d2e6cd9d3a74f1d3e60d9e328501d348cf193894f204c64c9c3884d9c3668d243668c973c7ce982a60c1d326cb9b4c6cc1a386cd1c2e64ea03a7921c3874c9f3664f19326cf983e84e9c385ce1a36650223670d9b387911c386909b346d1243858d1d3874e183e68ca13a6511e4464b9a3884c222c6cb9a3c64c183e5cd9b3870fa13060e954868e1b4268e9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 982867008 96 0x347ce174068d9734615183a68f9e306901b3868d183a6cf9a309901c2e74f213468c1c3460b9a3084e9a3e690193a6109b3264d1c3254d193c7cb1b347cda14670e1b366cf992c78d194070d9c4460fa03080f972e80d1d3690c9e2a68d213c80d1b34750aa347909d3070d1a3a60c9e3e70f263e6cc993054e18425cd183878c183664c9a3864c9b366d7963a80d9c3868b9c4a70d1e3480e1b4474e9d2e80d20386cc202e68c1f (by decide) (by decide +kernel))
    (checkedLeaf 983653440 96 0x4a70f1d3668b1a3460e193a70f21446cf193870a1a4674d1a2c78e173e6ce1e4690e983c88c1b3868d1a3e64d262e5cd1e3470c9f3678c182e78f203a6cb964668e9c3a6ce1a3278d1b346cea13874d1f388cb994068d9d4068e16346cc1f4070e984480b9f3c60d202e757994c64d19386cd9e3a68c9a3470f1c4a6119d3e68e9b326cc183278ca03e8ce165e58d17387cbae3e9cf1d3a78ca43871017446ce993858d21329cd99 (by decide) (by decide +kernel)))))))
    (covers_join
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 984439872 96 0x3480d1b2e7ce183268d994a64f99405cf163078f14405cc993874b1b367909a386509e3270f9d3278c1d4868da5387d01a3c60f9b3068e222e5cd9c3a68e9a3878e9b2c991193280c183a68d944284b1a3684e203858d9c4084f1c3c8909c386919c2e6cc9a3878b974468ba33a84e9d306929c347cca3407cd1d3a6cd1e3070d1b486ce9c4460d993c84d334070bae2c6cda04090f1c3e693193864c984084b9a326cc22306cf1b (by decide) (by decide +kernel))
    (checkedLeaf 985226304 96 0x427ce173c58e9c4068d1d3878c963278e153870b1c3858e253684da1367519b3064c994290c9a3270c1b366d0213c7cc1a3850b9b3460d9f3864f1a3670ca73274e1f385cd984060e212c64f1a4068ea13e98e144e70e1e386511c3a70d9b3464e193a58d1c346cc193878c9b38613993880e9a2e9111c3268d193264d1f3874d992c64d9b3c78ca03864e1b3c88f21386d020467cc1834713214064ba03a7cf9a3458ca23458f1c (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 986012736 96 0x3e6ce193268c203270b1846794a03058e9a3a6ce1e4068f9a2e98f1d2874d9f3070d1b4c70e1c326ce202a5ce1c3460f993a6d19a4464c1f3e88f9d3e64c1a385d09c2a74d9b3868c1e4068d993268d1e3460b1e4474d223c60d984254b9e32651a1365119c4288d983a6509a4274f9e327cf98367501a3ca4d1e38692253c713243470e1a3065097326ce1b306cd1e3e68d1c3c68c193c7cd973478e9d3280d972e88d9c3669098 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 986799168 96 0x3860b9d426cf9d3478d19386cd164070bab4660b203871119347caa02c6ce172e70e98346ce192c5ce20367cd204478c9c3698e9a2c70d9a3674e9a30750a04458d9e307d218347cf1c3260c1b2a5d01c386cc1d3c60f9e3e70d984074ea1305cb993878d1c327509d2e84b9e3670d19387cc1d3c68e1a2e68e9b3460e1a3878c993668e213868b9838591983e68e9b4878e9b3e64d193658e1d3284f1f3090c9d3480c9a5064e1f (by decide) (by decide +kernel))
    (checkedLeaf 987585600 96 0x3c790243260f1f407d01b366d2153078ca1325d319347cd202c5cfa93e74b183474b9c489cd1d3a70c983e7d09d3a70b1a3670d9f3a74c1f3664c253a68d1f3e64e20386cf9e2a68c193e78e18326919b367559f3e70ca02e9d0223870c9b366cf9b3c84da1386529a4a84d963668d9d3a68d993a68f973868b1e3684d183a54b1f3670c9d3c70d1936890993660ba0305cb9a3a6ce1b306cf983078e212e80d18446109e3478ea0 (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 988372032 96 0x3680c993a94e9d3860f9a3860c213a7909a3c6d3983064d1a406509b3a74e172e5cf1d3660b9c2e58b9d3278e1d3274f983674ca6345cb9a3068d9f4060c983c94f1a3860e193a6d19f3654a994268d1e3a68f193a64f1a3884b192c74e993678d9934690232c5909d3a74c1c3a60d1b3480d173270f963e64d973e64c213864f153264d9c3670f233890c1b3a70d162e68d994288c1d3a68e1d326cc994260c1a4c88d1c3c58c15 (by decide) (by decide +kernel))
    (checkedLeaf 989158464 96 0x3464a973668e1938692992e68e243a70e1a386cd1e3e8ce9a3a74d9f4470d9a3460c213868db03c6cf154660c984070d9c3688e182e6cd213464e1a4074ea0426d19e3469199365cda03260c1f2868c9d3078e9b3e68b9d3478c9b3a8d09e448cc184c68c19386cd1e2c750183658d212c64d9a3c90b224078c9f3c68b1b2a64d9c306901e4680b1b3a60d163a70e233064b9f3878b9b3a74e9f3a751194080f204e74e1e366cc98 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 989944896 96 0x3860c1c3470d213274d992e64d98328cf1a3868da44064b193a68f1a2e60d173290e9d366cd1c3e68f9f3460c24326ce183e74b1f307921b3860f192e6cd9a4058fa03a68d9d3664d9c3a74d1b3678b9a405d2992ca501e3264d9e4261098346519d3874d193c68d9c3664d1f348cf9c4c6ce9c3670c9d3a7d01b36bcc98307ce1c328d29d30690a13c6ce993680da03e74d2e4078d2c425d0203264c9c3468c9f4864d222c95198 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 990731328 96 0x307cd9d447cd974c80b9d3e78f9d3460a993068da53270d1d3670d973460c153684d973270fa63864e984058f263268e19345cda53c68d9f2e68e20388511a4470d26407501a4064d984880d183a58e9d3668d9a3864f1c3464b20386cf1b3464c29566511f328ce1c4658f983a7101c308921c326532536810a034a0aa03468c153880c9e3680f1b445cda93874ea03060e203478c1a3a750185260e993498c9e3274d1b4a60a99 (by decide) (by decide +kernel))
    (checkedLeaf 991517760 96 0x4274f1c466cea14c60aa32e790a13c74d282c64d993870e963e74b9d2e70f153460b9d3860d97346ce1d3c6cd983870e1d3268e1d34651173a64f9b4278f172c68d174e74d1b3a64b983a74da34a90d9d306ce163c6cc9d3a810974e74ea83e6cc973860e203864d99365ce9a4068f9d306cd9d3674d213660e18346d3273268b233e64e9e345cd9b3a54d1d3268e213258f1e446cda73a74f1b3a74f9a3070b9b3270e983074f97 (by decide) (by decide +kernel))))))
    (covers_join
    (covers_join
    (covers_join
    (checkedLeaf 992304192 96 0x3474b96346cc9d3268e984e90e193088d9c4e84c183478c9b365ce9a326cd183264b1f3278ea5367cd1d3068c1e30a0e1d3e64b992e68d19325cda03470e9a3c60e9e3280c183268d1a3c80ea232696184064d97467ce9c466ce9d385cf9d306cc99429cd963c5cfa44878ca13078e9c3864c97347cf99365cda53670d9a347509b3a58b973c64f1c3a5ce194468da33e70fa3346119d306911b3280d983268ea0547d01d3274e20 (by decide) (by decide +kernel))
    (checkedLeaf 993090624 96 0x348941d2c5ce303c60c9c366cd1a3a88b9d3e64f99325cf1c4c88c9c4464e183868d992e58d1d407cd983284da134a0d1c3a78e9d4680c1b367cd9e3c70ca24c5ce9e3668f1b2a5cc983a64b1a3e8cd99367501b2c74e983864c183a7cc202e70b973a64d1b3270da4347cd202e70d1a387d1a1345ce953288d9d3e7cc984088e1f346ce9a3890f9a3268d9e4088ca03478b1d2c78d1b3668f2034b8f983464d9a2e60d19366cd95 (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 993877056 96 0x3e60c1c367d09c345d21b3a7cb9d3664e1d406ce273c6139a30a0d203668e1f2e68e9e3278d9b3268da13264ca02a84e9d347ce1f4670c1a3894e9a327cb9d3a7ce183e64f9a347cc1d348cd973874f164268b994664e20506901a326919b3a7ce9a3688d1930710203068e9d3860e17365ce9c3470c9b3c70d9b4050d9b3a68d1c345cb1d2e78f9f4c64e9b388cea33e6979d3660c9b3e6cd9b527cf1d3470c9c367509a3a64c9b (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 994663488 96 0x3e58f233c64e9a3c98b9d3a5ceaf4068c9d2c94f1b3e78e1f3a6cda230792153874f1d3468c193278da8365d017386cd9c3068f1d3e5cf993670c9f3474b9f3864c9e367cf9d3278d173074d1c426d118367cc993664e1e3a88c1c3e64d9c3274c23345cc9a385ce9e3878d983a5d0213460f9e4881217366ce1d3474f193874d1e3874f1f3068f1a367109830791174078f9b3c64e97405cc1e386cc1b3a68ba23864f1a3878f1d (by decide) (by decide +kernel))
    (checkedLeaf 995449920 96 0x3c6909e4884da03e6cc1d3288e1a2c60d1d4890d1e3c84c9a3a68b1a4474c163e74d9d2e64e99366911a3a790993a7cf1c38890192e58f26445d01a3a64b283a78d1d387d11c4074d194070ca03884fae3470fa240611193278c973a74f152eacf9c3e6cfa03280f1c32a4d1b3680c9d366cc9c4c84d9f3474d9b4e74e1b349ce193060d1c3c88b9b3e78f194c6cc9d2e70f9a3a74b213264f173678e952e70c993664f1e3068e9b (by decide) (by decide +kernel)))))
    (covers_join
    (covers_join
    (checkedLeaf 996236352 96 0x307cd9d3c74ea53664c9a368901c3e6ce98307cd1b3474e963690d9c4090f23346cc193868d193ca4c2e3874e1d3e7d21b347cf183874d973464da13464f175298e99328ce963870e9f3664d1d2e60e9e3478c994878c1b448d01c4a5ce963874b9a367ce1c3a60e9b3670d973464d963674e9a3a5cf1d3080c203074c1e3c7cd1d3a80f9f3280e1e4268fa4387cc9a386cc174c78c1d2e5cd193058f173a810974260f1e2e7509c (by decide) (by decide +kernel))
    (checkedLeaf 997022784 96 0x3490d9a366509a386901c30b8c1b426ca9c2e6cc1a3478d1e3884d9b3070d962c60c9a3a5ce1a3058c9a3668b18305cd983878c1a34812a45c691a04a90d2a3e78b193870f19406cd9d3858d1b4464d1b4868e192e6ce173868e192e70ba13088c1b305cc9a326ce1f3c6cda14688d1f2e70e1a30c0f9b4a655a53064e9c3e713983a80f98426519f3e7cba22e78e98386cba63484f9b3064d993264f183c6cc1d367919c3a7cd9e (by decide) (by decide +kernel)))
    (covers_join
    (checkedLeaf 997809216 96 0x326ce9d3268d992e64e9e5c64c1d426cdad3a60f25367d3193e84e9b4068c9c3474da23e7d09c267cc9e2e6cc993858e1f34651163c5921a3c70d9a3a690183858d1d3c60d9c3088d973884d98327cd1e3674f9e326901b3674c9c4484ca43a5cd21545cda3347ce1d3c78c283a8cd9f3c5cc983284c1c3a5d2994060b9b3e64e9a3a6d01b366cda23c68c9b3664d1e3c70d974268b9f3a74ca13c78d99487109e328cc1d3678f99 (by decide) (by decide +kernel))
    (covers_join
    (checkedLeaf 998595648 96 0x4464e1b4278d9940692194c70f983090f202e8cc9e326ce9c2e68c9a3c68d173878f9c3888ba13474c983858ea03880f1e3c70ca63a64d9a3c715a03058b1c3475119346cc193c80e1842693a33a6cb1f3258e9c4890c993690c184a80e183664d9b3470c1b3a80d1f3450d1b3088ea23268fa4367101f367cd1c2e68e1c3074d993a60f9b407109a3c74ba5366cb9d3094f963a74d173668f9830990a24c68c1b4064e183e78f1b (by decide) (by decide +kernel))
    (checkedLeaf 999382080 76 0x3668e993078c1e3a74ea038ace193464dae3a54f1f36651204070d193464d98426ca9b2e74c1b3c6ce9a3860d983c68b9d407ce253a70d173070b983468c193464b9a3e80a993aacc9a3460d1830792174060b183c6cd1a349cf223494c1d387cd96307931d2c6cda93268ea13464c1b3680f9f3c74d1a4a64e1d3670f1d3c74d993c61215 (by decide) (by decide +kernel))))))))))))

private theorem region : Covers 499997760 1000004672 :=
  block0

end SixDigits

private theorem digit_congr {x y i d : ℕ} (e : x ≡ y [MOD 10^d]) (hi : i < d) :
    x/10^i % 10 = y/10^i % 10 := by
  have h : 10^i*10 ∣ 10^d := by rw [← pow_succ]; exact pow_dvd_pow _ hi
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (fun v => v/10^i) (e.of_dvd h)

theorem OMA.solution : OMA.R_oeis_a131616_R1_H1_R1.H2 := by
  intro r lo hi low
  let k := r + 500000000
  obtain ⟨j, hj, hit⟩ := SixDigits.region k (by dsimp [k]; omega) (by dsimp [k]; omega)
  have step : (3:ℕ)^500000000 ≡ 1 [MOD 10^10] := by
    change (3:ℕ)^500000000 % 10^10 = 1 % 10^10
    have hd : 10^10 ∣ (10:ℕ)^202 := pow_dvd_pow _ (by decide)
    rw [← Nat.mod_mod_of_dvd _ hd, OMA.R_oeis_a131616_R1_H1_R1.shift_value]
    decide +kernel
  have eqLow : 3^k ≡ 3^r % 10^10 [MOD 10^10] := by
    dsimp [k]
    rw [pow_add]
    exact (by simpa only [Nat.mul_one] using step.mul_left (3^r) : 3^r*3^500000000 ≡ 3^r [MOD 10^10]).trans (Nat.mod_modEq _ _).symm
  have prod : 3^k % 10^202 = (3^r % 10^202 * (3^500000000 % 10^202)) % 10^202 := by
    rw [show 3^k = 3^r * (3:ℕ)^500000000 by exact pow_add .., Nat.mul_mod]
  refine ⟨j, ?_, hj, ?_⟩
  · by_contra! h
    exact low j h ((digit_congr eqLow h).symm.trans hit)
  · rw [← prod]
    exact (digit_congr (Nat.mod_modEq _ _) hj).trans hit
