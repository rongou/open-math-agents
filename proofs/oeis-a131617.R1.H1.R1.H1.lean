import OMAReductions.R_oeis_a131617_R1_H1_R1

-- Step oeis-a131617.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a131617.R1.H1.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/oeis-a131617.R1.H1.lean of this repository (merged batch PR #172832 by @QYshen-0521; it credits @TerryFYL, PR #142552, and @woud420, PR #164307),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: H1 is the parent's statement for the residue classes it lists (extra hypotheses on k mod 500 and k mod 5000).

/-!
# Decimal digit 5 in the first billion powers of 3

The packed BCD arithmetic, soundness proof, and interval composition are taken from
@TerryFYL's digit-nine checker in upstream PR #142552 (commit
2c36011962805f5f36180daf52ca2eb88af2acac), via @woud420's digit-eight
adaptation in PR #164307. The three low bits distinguish decimal digit 5 among digits 0 through 9.
The lemma `hits_cons` proves this detector, and each certificate recomputes
the actual power residues in the kernel. Each hexadecimal digit selects a verified precision from a sixteen-entry table.
-/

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

namespace FiveDigits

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

end FiveDigits

namespace FiveDigits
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
  | zero => simp [encode] <;> omega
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

end FiveDigits

namespace FiveDigits

def hits (u x : ℕ) := ((x &&& ((x>>>1) ^^^ u)) &&& (x>>>2)) &&& u
def marks : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,x => 16*marks d (x/10)+(if x%10=5 then 1 else 0)

theorem hits_cons (u A b : ℕ) (hb:b<10) :
    hits (16*u+1) (16*A+b) = 16*hits u A + if b=5 then 1 else 0 := by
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
  have lo : ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) % 2 = if b = 5 then 1 else 0 := by
    change ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) % 2^1 = _
    simp only [Nat.and_mod_two_pow, Nat.xor_mod_two_pow]
    change ((x%2 &&& (((x>>>1)%2) ^^^ v%2)) &&& ((x>>>2)%2)) = _
    rw [h0, h1, h2, hv0]
    interval_cases b <;> decide
  change ((x &&& ((x>>>1) ^^^ v)) &&& (x>>>2)) &&& (16*u+1) = _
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
    ∃ j<d, a/10^j%10=5 := by
  induction d generalizing a with
  | zero => contradiction
  | succ d ih =>
    by_cases z : a%10=5
    · exact ⟨0,by omega,by simpa using z⟩
    · have hh : marks d (a/10)≠0 := by simpa [marks,z] using h
      obtain ⟨j,hj,w⟩ := ih _ hh
      refine ⟨j+1,by omega,?_⟩
      rw [Nat.div_div_eq_div_mul] at w
      simpa [pow_succ,Nat.mul_comm] using w

end FiveDigits

namespace FiveDigits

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

end FiveDigits

namespace FiveDigits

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

end FiveDigits

namespace FiveDigits

end FiveDigits

namespace FiveDigits

theorem low_mark_witness {d a : ℕ} (h : ((marks d (a%10^d)+(16^d-1)) &&& 16^d) ≠ 0) :
    ∃ j<d, a/10^j%10=5 := by
  have hn : marks d (a%10^d) ≠ 0 := by
    intro zero
    apply h
    rw [zero,zero_add,Nat.and_comm,show 16^d=2^(4*d) by rw [pow_mul];rfl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
  obtain ⟨j,hj,w⟩ := mark_witness d (a%10^d) hn
  refine ⟨j,hj,?_⟩
  have ds : 10^d=10^j*10^(d-j) := by rw [←pow_add];congr 1 <;> omega
  rw [ds,Nat.mod_mul_right_div_self] at w
  rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d-j≠0))] at w

end FiveDigits

namespace FiveDigits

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

end FiveDigits

namespace FiveDigits

def vg (codes : ℕ) := min 75 ((0x4b322c282624232221201f1e1d1c1b1a >>> (8*(codes%16)))%256)
def vd (codes : ℕ) := 3*vg codes

end FiveDigits

namespace FiveDigits

def vtag (t : Lanes) := (hits (vunits t) (vpack t) + vmask t) &&& vguards t

theorem vtag_sound (t : Lanes) (h : vtag t = vguards t) :
    ∀ p ∈ t, ∃ j<p.1, p.2/10^j%10=5 := by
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

end FiveDigits

namespace FiveDigits

def f9 (u x z : ℕ) := (x ^^^ ((x ^^^ z)>>>4)) &&& u
def raw9 (u x c : ℕ) :=
  let z := 15*x+c
  z-6*f9 u x z
def sweep9 (u mask guard count : ℕ) : ℕ → Bool :=
  forceN (8*u) fun um => forceN (8*mask) fun m => forceN (8*guard) fun g =>
    forceN (2*u) fun lower => forceN (3*u) fun upper => Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ next x => ((((((x+upper) ^^^ (x+lower)) &&& um)+m) &&& g) == g) &&
        (let z := 15*x; next ((z-6*f9 u x z) &&& mask))) count

theorem sweep9_succ (u mask guard t x : ℕ) :
    sweep9 u mask guard (t+1) x =
      ((((DecimalHigh.high 2 u x + 8*mask) &&& (8*guard)) == 8*guard) &&
        (let z := 15*x; sweep9 u mask guard t ((z-6*f9 u x z) &&& mask))) := by
  simp only [sweep9,forceN_eq,DecimalHigh.high,show (2:ℕ)+1=3 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

def seed9 (jump : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,c,r => forceN ((r*jump)%10^225) fun q =>
    (seed9 jump n (c/16) q <<< (8*(vd c+1))) +
    (enc3 (vg c) ((3*r)%10^225) <<< (4*(vd c+1))) + enc3 (vg c) r

def word9 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,c => forceN (vd c) fun d => forceN (f d) fun v =>
    (word9 f n (c/16) <<< (8*(d+1))) + (v <<< (4*(d+1))) + v

def vtest9 (start W T codes : ℕ) : Bool :=
  forceN (word9 (fun d => (16^(d+1)-1)/15) W codes) fun u =>
  forceN (word9 (fun d => 16^d-1) W codes) fun mask =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (modular (10^225) 32 3 (2*T)) fun jump =>
  forceN (modular (10^225) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => sweep9 u mask guard T x

def stride9 (u m x : ℕ) : ℕ :=
  let z := 15*x
  (z-6*f9 u x z) &&& m

def witnessMask (u hu hm x : ℕ) : ℕ := (((x+3*u) ^^^ (x+2*u)) &&& hu) + hm

theorem witnessMask_eq (u m x : ℕ) :
    witnessMask u (8*u) (8*m) x = DecimalHigh.high 2 u x + 8*m := by
  simp only [witnessMask,DecimalHigh.high,show (2:ℕ)+1=3 by decide,
    Nat.zero_mul,Nat.add_zero,Nat.one_mul] <;> rfl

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
  forceN (modular (10^225) 32 3 (2*T)) fun jump =>
  forceN (modular (10^225) 32 3 start) fun r =>
  forceN (seed9 jump W codes r) fun x => grouped u mask guard (T/4) x

theorem vtest_group_sound (a w t c : ℕ) (ht : t%4=0) (h : vtestGroup a w t c = true) :
    vtest9 a w t c = true := by
  simp only [vtestGroup,forceN_eq] at h
  simp only [vtest9,forceN_eq]
  have result := grouped_sound _ _ _ _ _ h
  simpa only [show 4*(t/4)=t by omega] using result

end FiveDigits

namespace FiveDigits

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

end FiveDigits

namespace FiveDigits

theorem high_chunk (d u A a : ℕ) :
    DecimalHigh.high 2 (16^d*u+ones d) (16^d*A+encode d a) =
      16^d*DecimalHigh.high 2 u A+8*marks d a := by
  induction d generalizing a with
  | zero => simp [ones,encode,marks]
  | succ d ih =>
    have pivot (v w z : ℕ) : 16^(d+1)*v+(16*w+z)=16*(16^d*v+w)+z := by rw [pow_succ]; ring
    have eqd (b : ℕ) : b+2=7 ↔ b=5 := by omega
    simp only [ones,encode,marks]
    rw [pivot,pivot,DecimalHigh.high_cons _ _ _ _ (by decide) (Nat.mod_lt _ (by decide)),ih,pow_succ]
    simp only [eqd]
    ring

theorem high_packed (xs : Lanes) : DecimalHigh.high 2 (vunits xs) (vpack xs) =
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
    ∀ l<t, ∀ p∈xs, ∃ j<p.1, (9^l*p.2)/10^j%10=5 := by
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
  | n+1,c,a => (vd c,3^a)::(vd c,3^(a+1))::rows9 T n (c/16) (a+2*T)

theorem word9_spec (a T n c : ℕ) :
    word9 (fun d => (16^(d+1)-1)/15) n c = vunits (rows9 T n c a) ∧
    word9 (fun d => 16^d-1) n c = vmask (rows9 T n c a) ∧
    word9 (fun d => 16^d) n c = vguards (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have h := ih (a+2*T) (c/16)
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have e : (16^(vd c+1)-1)/15=ones (vd c+1) := by rw [ones_geom];exact geom_closed 16 _ (by decide)
    simp only [word9,forceN_eq,Nat.shiftLeft_eq,rows9,vunits,vmask,vguards,h.1,h.2.1,h.2.2,bits,dbl,e]
    exact ⟨by ring,by ring,by ring⟩

theorem seed9_spec (a T n c : ℕ) :
    seed9 (3^(2*T)%10^225) n c (3^a%10^225)=vpack (rows9 T n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    have bits : 2^(4*(vd c+1))=lane (vd c) := by rw [pow_mul];rfl
    have dbl : 2^(8*(vd c+1))=lane (vd c)^2 := by
      rw [←bits,←pow_mul];congr 1;ring
    have bound : vd c≤225 := by dsimp [vd,vg];omega
    have dvd : 10^vd c ∣ 10^225 := pow_dvd_pow 10 bound
    have enc (e : ℕ) : enc3 (vg c) (3^e%10^225)=encode (vd c) (3^e) := by
      rw [enc3_spec];change encode (vd c) _=_
      rw [←encode_mod (vd c) (3^e%10^225),Nat.mod_mod_of_dvd _ dvd,encode_mod]
    have succ3 : (3*(3^a%10^225))%10^225=3^(a+1)%10^225 := by
      rw [Nat.mul_mod_mod,pow_succ' 3 a]
    simp only [seed9,forceN_eq,←Nat.mul_mod,←pow_add,ih,rows9,vpack,Nat.shiftLeft_eq,bits,dbl,succ3,enc]
    ring

theorem rows9_mem (a T n c i e : ℕ) (hi : i<n) (he : e<2) :
    ∃ d, (d,3^(a+i*(2*T)+e)) ∈ rows9 T n c a := by
  induction n generalizing a c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have z : e=0 ∨ e=1 := by omega
      rcases z with rfl|rfl <;> exact ⟨vd c,by simp [rows9]⟩
    | succ i =>
      obtain ⟨d,mem⟩:=ih (a+2*T) (c/16) i (by omega)
      have eqn : a+(i+1)*(2*T)+e=a+2*T+i*(2*T)+e := by ring
      exact ⟨d,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rwa [eqn]))⟩

theorem vtest9_sound (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) {k : ℕ} (lo : a≤k) (hi : k<a+W*(2*T)) :
    ∃ j, (3^k)/10^j%10=5 := by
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
  obtain ⟨d,mem⟩ := rows9_mem a T W c q (r%2) bound (Nat.mod_lt _ (by decide))
  obtain ⟨j,_,dig⟩ := vsweep9_sound T _ pass (r/2) (by omega) _ mem
  have eqn : 2*(r/2)+(a+q*(2*T)+r%2)=k := by
    have z:=Nat.mod_add_div (k-a) (2*T)
    rw [Nat.mul_comm (2*T)] at z
    change r+q*(2*T)=k-a at z
    omega
  change 9^(r/2)*3^(a+q*(2*T)+r%2)/10^j%10=5 at dig
  rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_add,eqn] at dig
  exact ⟨j,dig⟩

end FiveDigits

namespace FiveDigits
private lemma nd (j : ℕ) : ∀ x : ℕ, 5 ∉ Nat.digits 10 x → x / 10 ^ j % 10 ≠ 5 := by
  induction j with
  | zero =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      rw [pow_zero, Nat.div_one]
      exact fun h2 => h.1 h2.symm
  | succ j ih =>
    intro x h
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · simp
    · rw [Nat.digits_def' (by decide) hx0, List.mem_cons, not_or] at h
      have := ih (x / 10) h.2
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

def Covers (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → 5 ∈ Nat.digits 10 (3^k)

theorem covers_five (a W T c : ℕ) (ha : a<2^32) (ht : 2*T<2^32)
    (pass : vtest9 a W T c=true) : Covers a (a+W*(2*T)) := by
  intro k l h
  obtain ⟨j,v⟩ := vtest9_sound a W T c ha ht pass l h
  by_contra miss
  exact nd j _ miss v

theorem covers_join {a b c : ℕ} (left : Covers a b) (right : Covers b c) : Covers a c := by
  intro k lo hi
  by_cases h : k<b
  · exact left k lo h
  · exact right k (by omega) hi

/- Each hexadecimal digit selects a decimal precision for one lane. Every witness
is verified by checking the actual power residues at all 8,192 offsets in both parity classes. -/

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

def seedGroups (jump n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun _ next c r => (next (c/16) ((r*jump)%10^225) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^225) <<< (4*(vd c+1))) + fastEncode (vg c) r) n

theorem seedGroups_eq (jump n c r : ℕ) : seedGroups jump n c r = seed9 jump n c r := by
  induction n generalizing c r with
  | zero => rfl
  | succ n ih =>
    change (seedGroups jump n (c/16) ((r*jump)%10^225) <<< (8*(vd c+1))) +
      (fastEncode (vg c) ((3*r)%10^225) <<< (4*(vd c+1))) + fastEncode (vg c) r = _
    rw [ih]
    simp only [seed9,forceN_eq,fastEncode_eq]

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
    (fun _ next c => 2*(vd c+1)+next (c/16)) n

theorem precisionNibbles_eq (a t n c : ℕ) :
    precisionNibbles n c = layoutNibbles (rows9 t n c a) := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    change 2*(vd c+1)+precisionNibbles n (c/16) =
      vd c+1+(vd c+1+layoutNibbles (rows9 t n (c/16) (a+2*t)))
    rw [ih (a+2*t) (c/16)]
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

def testFastLayout (start W T codes : ℕ) : Bool :=
  forceN (allBits W codes) fun bits =>
  forceN (word9 (fun d => 16^d) W codes) fun guard =>
  forceN (bits/15) fun u =>
  forceN (bits-15*guard) fun mask =>
  forceN (modular (10^225) 32 3 (2*T)) fun jump =>
  forceN (modular (10^225) 32 3 start) fun r =>
  forceN (seedGroups jump W codes r) fun x => grouped u mask guard (T/4) x

theorem testFastLayout_eq (a w t c : ℕ) : testFastLayout a w t c = vtestGroup a w t c := by
  simp only [testFastLayout,vtestGroup,forceN_eq,seedGroups_eq,(packed_masks w c).1,(packed_masks w c).2]

private theorem checkedLeaf (a w c : ℕ) (ha : a < 2^32) (pass : testFastLayout a w 4096 c = true) :
    Covers a (a+w*(2*4096)) :=
  covers_five a w 4096 c ha (by decide) (vtest_group_sound _ _ _ _ (by decide) (by simpa only [testFastLayout_eq] using pass))
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part0 : Covers 40000 499162176 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 40000 256 0x3551d54b94370360c5447c3a33298ed83acaa7c4237971393744e045446831674746a4865407381b31877a401b611b03a336424206681464d535a440353b964c3b69691d387663a4d2614656b52630928240a35756453504a3434972e68433855425b842552260742084352362660475265a4584c5126226c04293527052254a (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 2137152 256 0x0773452a1243e1c68a2d1854a80bc59d7b5327804427663125214a070183553e6805a7e446d93428227b305d2553d66556861b2361da2c45395131a6b61d346d43d827b551c7d21946b2318b904b2a03214b5448044dd95527537b6d4d62808d6782285471bdb625b461565bb360735e61225b47431d352523038b42642b5528 (by decide) (by decide +kernel))
                  (checkedLeaf 4234304 256 0x54a7c9e9246869772264b571a1464a563732365f132821423b65b91731b2029b1a563467359434c06615881a39553c336130b6544940527a37283f73a678db2267780033468248603b8e53524a4c4d79466ca627346b25516b62644ea67c04337b9250952b50124f73b5366743747515a68285b5224353869415c9455337d515 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 6331456 256 0x16430216a8347a67ab5732b05e553460753c45403574b442688d5471343189a388cd48730273b2b1a80032790613036660b721972553a2962a401609043b754465b33351db4254236379c7b25eb067533b5970717557c9196300351342530521d327d3aa2a1b29c97b560258e0318435435d862b6118664109073936c580334b (by decide) (by decide +kernel))
                  (checkedLeaf 8428608 256 0x709b3022804d49b18875504473365569542b23a69559278b737645859a4366b183667a3c61733282184784172a9f8da2676c355336b19b441b0b59647c1c26c30367190846718db038297654b417539331027126294c70437d683507785833c100536caa42e354151943c4ad4322441951679a13cd2715c37bdc7d665058356b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 10525760 256 0x8ac7cd4e7ab44a866866450993c666533223348392a972253e386476a74ba652634483409bb0825426643b3b04a242369a316420d0205a9582887473736016b263524b81710355674a364d6615b49323845bd522284b15424c5615bb89696c273b20364d357b6cb35b142dd300462250726852a677774b72249417752836554d (by decide) (by decide +kernel))
                  (checkedLeaf 12622912 256 0x564ac63a66731c21283123405186422435334d472129053176205737663da3906d57603270b12dca65a3923495368d5237037241215136894a26837823764736121b966b4334843d141c61b6b97c015049303884109626665764265606872a7511d97d57b6fb485542232db216385837372429025a11699583130537a75e7364 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 14720064 256 0x558b4764735e3b3642350794768d57487163c43e77127ab113b71d55335c045b241884666954687604a5899438b7824681159300d7422d42d38b6d0e78b7002a3501f324236351546105586126686e5b9568249585147044b706526554682b36ed47854713128844c484150b426443c2312844151163375544b1092a33465485 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 16817216 256 0x0370044532897053445232236bba37c7742059873c8b373b050a8b4cb455148d073236b54b847d460b26087b282e76746520745684c1141a52708d4143323e4163a13d653559172030093422b095499165305a55c528752460c76932283d78a23293823b5b696345b98c4478819f53422a224555b87915014dad205665cb6492 (by decide) (by decide +kernel))
                  (checkedLeaf 18914368 256 0x98b716925267493400220894177c51754091354b525582234a33341884c6a3664a4c0635852c602a83203d724c9b83d5d334647490c7106233323c38a1848c55d95a6b4440c88452561222028250d1ac1a3024577971933378894c376b44c6335757606233016880053485450469124463054375a74355d74002104937749487 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 21011520 256 0x61803648334b4355c6306a40c2665b7545647342e463487458a8149273083429163c52618b4093858174c3477493846463506616a0b425665896754d63a7168d97234a657f45413b54ba0d634c6758830aa6927506755386633737372344b447a1b262652bb67a49374a2029346204659046756584515c033314970321569312 (by decide) (by decide +kernel))
                  (checkedLeaf 23108672 256 0x65456430691078da6b788277512523a3d5b1343111b5206e4420a6a163b448a417aa634b425c321b540681265d756898448542116b2e69b847b0a356248271b9760345343410a534cbd6624a463976b6240574c36267442204308036aeb6b239237d4341c730550066a9465d4144bb6366a3393828322b54336d035628618b46 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 25205824 256 0x9398534604525a01058442652677885441b87a480256467c855067cd7e43510d5b70756e2549593031a15eb2017333992394425766252b6813511a92123534224b55b1465584c375775bb5685092db44ba5162531410a493ba24d3a39456087a127970b61dd8c60363843927397d266538d0052c7c16395793105b34d699462b (by decide) (by decide +kernel))
                  (checkedLeaf 27302976 256 0x45b24122126292a4031668963644adc25252183520d663648196d657407244b5a3250145907981426b70b6a1009244064375c25313e4017235242559632573034d3844d5601535574b802859a561155c161292360ab74401531242d0929941699657002384e3d6548358143ab02204325554593c325558612415423ad87c3455 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 29400128 256 0x81154d458c115d5b340a7a1022333305059b0a14032654a645042b94ab38697b8a917307136af194836c4454183b994220d3443c44212a6c407022457527344904932972537569831770555454700344436d7038658db669897d5030730898138663a292546562cb664657244295b524eb3bd785526973411160339562130c0a (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 31497280 256 0x0318281a15b6846540d12113b727255744b3d452013564c36d474a57634615db383473c54866a25836378738aa43674316b949997622a27a15765313c8264724653154c72774b853267457271731741d6039567209653547537334d82812a74a3b292312138352bb367362542063078266aa86b06a4047132146520da4501655 (by decide) (by decide +kernel))
                  (checkedLeaf 33594432 256 0x031643549545953b8b900b5a24152480763478840745534116b3c85490db4d1958b577641a268241263889543171859729179833c633076243270773365855c73651130565636256c236c0757136e648389355b7a2417d3435d8c6044d3714d3429b844835b41ac5784a668856d5511845a560884805235131002734307a63a7 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 35691584 256 0x052147a06339521b573572a26569b76d33504c86b0a2d54123005c82034a383281a53b44329b2637447d954153d34447743227421258266749d2413537973bb444e5867753b77aa717ba4035414153aa545556232eb0c72545436526e26276b4a1c1282e50323da511541705353936555795b50482a2775018023b0721598406 (by decide) (by decide +kernel))
                  (checkedLeaf 37788736 256 0x050cd13b642c7759580454b368b354ad246886b4a5367322b17745119aac444215556ac5682481d34340750659220d694328476499a032bb34826a1803684973c8522548784c2a52c4144558d1650410977540512b19311c0343877435c576d35ac0c92a7d766744cb49979843059eb58957bc98422a53b6b493744b62642a36 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 39885888 256 0xdd8b3614b867f254356544110541888484262d068375c3b7a3c3e77760c52592277324c8205440b6e5246a4c32663910989488098425635c709422352685516306112663a49b9133711ab013381502b41852b26904504650651aca5523306150453a2355609d74094b64717055f3128483153233907a2962253bb254343770b5 (by decide) (by decide +kernel))
                  (checkedLeaf 41983040 256 0x525d96552516e6312722559578b320c3b6441220594342b142546328569cb328649232936164ab08b3096105a8852a608342a904762c7b2894bd7280524283395aed45374642568314296082e6b8b325b092b24653748502e2733d1133124b877363a2b2834491342b53b8368726596463972c4376438329515675e374354304 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 44080192 256 0x476929a50626555348332821b658841758a3a0b501b45566187614b732364b61a319925c045da25b2120a4972140121927645436242b530702363532e235265b445369457a334c31c450576311034b07444db56483b4095d34b336135b16b1db332528a75b3bc34224764305661a6b3683892423b32a47b015d44338722a9115 (by decide) (by decide +kernel))
                  (checkedLeaf 46177344 256 0xb63c04467b74326a28acd439442570a112a847013123b406692a62350292621020774335acab37532ac854a0d4385d5041364953257980b24226cd58241955074274998c3b5167ad61480010b5002440a90683559d36bd49a627a548b6a345c3103c72528023898607a7511843873442c33808b80704786782c9214795155776 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 48274496 256 0x01947d034132801551b64352d55236bd83123aa51a23178556b883aa572d24281281246ba3440428e5107274259134835447c374654538927366324626a333842d5c049ad6a9626304933188564433421b19aa8f76a5209c05bc87258375cc35894b2222030363c357204697844582391461845bb46b4432b0912d553602e070 (by decide) (by decide +kernel))
                  (checkedLeaf 50371648 256 0x4639a2355465493528a63b442b3d5696a015195324338630a134473cb9945136034b35d254352373320780414c591761522555177834de555479011d0566778a6134592517581c3552576639c16817455b3213140c132646b5115a9a2e8b421a441224a0685726795507aa50a17852399054041655626325979800052145250c (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 52468800 256 0x9447407d32a569497d204401294b04940378b254cb2a106588d7203016343541656b3c37110569616844670354575a054b324695ba464dbb7997a44237b2751062785c51c7934659cc621c9557b61866233463d5983252c5e62734706375c62a491247b52c20b74568314899530a3cb0126b6545802116672157352656453748 (by decide) (by decide +kernel))
                  (checkedLeaf 54565952 256 0x18a62449858016013ce8323a213c34347427449a85c1560761b3273203d14329146a1b0750963c636b431533c12016c6e8b7b93ac62426444d941441db298360b3351771400b45254725020b155362053843a8c151615649a4b348a3751971605d6a3454573dc728045127964e6db130026930c2b406b8343252923345b483b6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 56663104 256 0x259790381cb520436c5a9025c26166087196972012666e6b48307945c244c256644714747325552104541c84665a97923756b267815841273c6244484b565253c843d8358d650a6725041310731264db2264844834b88b613444188527436d29750324223407827706151544659362349897752535b568466b0519b421719073 (by decide) (by decide +kernel))
                  (checkedLeaf 58760256 256 0x3a844325525b16204550c355b6db487171b7405eebae54a4066484c442652247632434457334a4494491c54ad0c4377980056015a7b04934ba0165637834659333583e7246c0d52382595c7247b524433c33413473484017898645545964da0a43650024765602385d1793333241473042b6048964d767d32d61073233715cb2 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 60857408 256 0x634c37476a0359b537a6e32ae53784455ad6b663324285c808902a84436369252610a845a66980c27765163146257433b1457929948478b46a0526d697a4dc2761238583c91ab23b31d7bb232c5164328694100225171326248d2485db41644e66441690015430898069c879b0365683704886d41658443364b073b065171940 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 62954560 256 0x067648314157143491444d169a84245d9a4465cb57087a39d98127207278b22904720984852553549506a5e715c5932303ba7275162273b47014750810c2b2224d2b1336d20876792b45337414560b6a128bda3511765b066b3478859577658d725d120444443d4026329c32211d71446043033145673a82258408b423503651 (by decide) (by decide +kernel))
                  (checkedLeaf 65051712 256 0xb9458a006b49e6523236a734b51287b19509b45231f19728a42671a4341870846ca93256b943175443633b32a752132647b77533173894440482a50407a59856554523542440293226783225251c3a2424b668325317832b473776b511524093586333a85a89741444100b04242c5547ba2056382151733373ba35041ccb0773 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 67148864 256 0x05435666bc3414795289743544512370318012034a3601442204675610423e1b1956d6436332a3144170723b525173243cc2491c77214038a0b772b568bc872322555237356437415834254d6342755306212825379bb0300012b60328157575493ba084a0949351709a66073b65143dbc53c55724c51463656497561a366520 (by decide) (by decide +kernel))
                  (checkedLeaf 69246016 256 0x5083c2a724306a136738ad453742130776b1370a5722b384ba49833244eb695421342524363a49941bc84611b267110289375e62137c743a35734b55543c3b4409c9470d5c35051491245347684741049aa763a245d3b64807237706953b9040c636380c63b153b542258aa1084945a2c548682c625753346755540693506661 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 71343168 256 0x51929b6b070245b8591614832c51707341124245268b90b607b41089915661203646951b8c8992b5a53d185485d05240458723587450836a8a83408868c8985482b645a09c452c03bd3426664333255b595262418365357447bb1255724648bd22566927583652a212226435023b54789b86526198345b063023937354022322 (by decide) (by decide +kernel))
                  (checkedLeaf 73440320 256 0x323112745236dcb67d51ba0d0f665914324d814690d16498c3963046b2397b343456c0465305207655230d15963726c56444631846f08b94a464428d3354c951a7e2555139220d11220d233560622443344464609c5c2b4bd417334a23814867455b3441a997934955a25312c877215659260394336398b21b317c5889590a65 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 75537472 256 0x5461623616234246059933440b3c262f45b452367316542442756bce76418b04b4198983781456aabc833b5436595a7655594643b0123370a8394acc772a63e11472b165686a0bc4147450475331b834429713433a75457a68c50346279289509844338a28574147264e56b8a7a80448a3d61c44536d09622276633851661281 (by decide) (by decide +kernel))
                  (checkedLeaf 77634624 256 0x0626678134a3533132e8523025594437b642399510bd7d4b7921c524c017a6512814c78c5734620087c291132414544b9881cd650c53a194534bb3393645274335b354bc9b844565926710655236346323294c2012545d187c8865608536641237a22a7d688c37622397345d461465b3257134597063061092454652c37bc08d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 79731776 256 0x6b64320967bb7d564975c05a352129c8454b344c4433647b822b1416016823850844927573689444454d7823c5914c16658771532769346dc60158328ea469309c4467c38535b04774c2547025ec0417571428b54ac4838753681723930661306e5c0d088333d9a5d5b47a01e428477428915717574b9b960533a5563a636d95 (by decide) (by decide +kernel))
                  (checkedLeaf 81828928 256 0x8313c3372511271713576a638722354274c6416a83226ba256316e0e33d4546c6303b2486853d640696123c9201405515e48042b5628600183a5095453b788196505317593938854a8a3247b156609233ce928675bb713623a0855e131548239183d4129548c7156669984373298c71a3453430994a3b00284d4694639555426 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 83926080 256 0x16d780797556a2a0a62a215163f458475066659346403606616814638c66a6231208522633a383520935328229952336777d154364a25a751b8b83c484558734d4181468b345b2609622749ba5623b413117d34b116042114bb760a8d33774c60012b07b8e282204b49236864113b8446060754303735a35c35127b113295255 (by decide) (by decide +kernel))
                  (checkedLeaf 86023232 256 0x2181116576282974b743325963b72635801462587372b063607183b5516e23983c576b502959065c79a16763b47a0040125811431563948971127d7241443453758242cb047261383604542820455545622381b845964a43093326cb712453b506386e3354f5662231d133a874332d36722c04255b92186415720d9141663403 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 88120384 256 0x300555181212a43c6742e6ca56c633057453163556254865699552ab653554495e726524624d201c915bd3d115710508643352053c613663d1b7a351c4b47562826861981ba2182636d23032a2d1373624731249624b21af4542786617d961b37a933661312204678864627787157d6cb61bb68558b464d13301739c05640467 (by decide) (by decide +kernel))
                  (checkedLeaf 90217536 256 0x8250341082541b855bc114433875b6369070c16751171429622a7333520264326741d7988365b7406c6315659494293844768514737072b7bcb61b054342b5335348b735b0902087f4436c22301ac64047355d15317ba1741386a2b1429d69159a45243437c24a7a4615728a6a37a44aca764d30506a80a2b7a3370b90092538 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 92314688 256 0x5a943554c374353953344353e270660725822432d431175428533d8268310abb328397762570b4706ae662a948329996c86255a8843ca0430a2252726f1a05567245276414529a0a4b8545c357d62694318b0646545174828b87382525d56ab6054272250081b852640e453318b0460b4101531e3981020621570a256088a052 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 94411840 256 0x473a6434272c551756764a36b31646713251581842777024b162924a578098540483747159a2b23711364b1b05b3325b71495d31120a544828157437851551a81b9533a0d377393b2177512b59c525a73763186314290b335b571b3b44c3666033722ad0833148606c87e1384752497653a5b44d0435375c439192552dc8c260 (by decide) (by decide +kernel))
                  (checkedLeaf 96508992 256 0x56358cb64b5aa3a51626284164166373072013b68b741e63345367a058929b0f64245373da6492254362817778213813a7957658c458972717590291a84975b4a3043238726157a5d25415e41d442933283d22703133667c5093b1b30143044748a87b2331a6c434a534c4b0c6a7297070889609984b441427747be0890083d4 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 98606144 256 0x15c49333b4208595dbc20527d957b9610666464634b2064d435142b5bd74c48da56d125446250e3728d8ba2723225013862608bba41836256baa249e4444a23275947a87080494ca3325bc3984d31b64348de3b324402a42a352112c3b8261ba2558330b42b46507577a3b836037b233d2347f2db6a4a445664a0b3711385638 (by decide) (by decide +kernel))
                  (checkedLeaf 100703296 256 0x82485333d3064525c725476a44a8658674b34997443a3639973db33a6729734457816c96fd96534216886587414217c144b948313a85c6593e01a540254721535a1500734d5d65492498265eb044b346486a6021b73b4c68b9b98104435673216442c6353a834834bcc964a3137768a6a31bb4c3737c6d161586a5973e4e3130 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 102800448 256 0x6935455557c40646358c6732883b18815472ac5344423097463526a2548658237739d7546a185024ad03214347d510661075a357523b9558d847859343dc22f7d3de003732bbdb19033c7523ba3402374402b773a48c4c3450068255284c703c5ba04b0294ab240b0388d5010c9b3852e001d4a174017856ab063130629d9b78 (by decide) (by decide +kernel))
                  (checkedLeaf 104897600 256 0x28d58215e41303254751242837239480d486570846b925337762d61506a6c9331117bb3325c0053965323cab07232442026529116d949a607a596254a14db226979794357cad6069a934357b19b5b074675924407064857960b151352bba724d438422b3267356552760435b6d53758b25150353540339562346936105232162 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 106994752 256 0xd71ab1b561116577687254951040d23b23d4471653972d2595668a6b32249357943311844186ba763ab2a6671531532d56548d4464d3a43177183129bb25722964bd19b9502858856ab470c659832343768a00103a863972a6823914656a6c80c9857c2447169775242b7853515761212679d620a33952535453740402c614d4 (by decide) (by decide +kernel))
                  (checkedLeaf 109091904 256 0x200554324080316416021a4333675256950ea780b41b5b3747964444b515329326673a2646c685772a60560b50814987310d6284a03b88c437416686b70db5c03635b644343533d3a566823242b47524d251b96053789333ac3c13063781091c6246533b4213b30b4324006a9596b62460187a62a4411612732364c11542704b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 111189056 256 0x334664809101ac34694272b84a3a676511567465d071219611c62a8462ba720a533402216030830854064363243537d8769d741656a1f63525b3895167621034723315347663534232731e144c250612a6149535bc41b5500275704e872685a4b1683637555874242787317d4090b921730387211b90a4a26173ccb203749018 (by decide) (by decide +kernel))
                  (checkedLeaf 113286208 256 0xb7847908954754702185b914014861c5b8834a4b24b1493a584389b335432542a562b6bc583157827a761519341494374b8533824354c4004d2bb8524896b3495692a414601310251213662d534041ca4007954334a5345bed216d5ac03061552940b697385d7562d54c51653d4438419525430b6b87157288273a1e46427125 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 115383360 256 0x3212547a098482735783b6152359645254e1b2680c486571043a79222547dd6000c1a713277b27b19a1098c6b8754348757561d6337017346906563698c3330253813345b81a0a05522414c5815269d46326968153e092b8325354b4ba5b8b32ab12566242294923a6616c44b5b40007c33a26232847bd410b3817d527848a13 (by decide) (by decide +kernel))
                  (checkedLeaf 117480512 256 0xb65175d1c8248226ec9be706578649b493288e707b3362612924a941525b249446c56847ae062432246654185a08765323367207bd12164133456946722386b69268b65475244147b3b1243d31b4477626221a8b16baf42d8a9a26dc45b871d826aacc5be762b704632a22743371655447663547764940b53345566a87404b08 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 119577664 256 0x97942521999458404708b82cd6322b3045086405622269cb733a7b1742a058022a38735a472463170636c2431163044724a386b04300b0744491619b555b6300a056d1c33a583507b72666051d0781b3260bc15cb3dd3735a37e3609ab5950b34c6155630687b6559974114446b3053a51207b417bdb552585503da494c64184 (by decide) (by decide +kernel))
                  (checkedLeaf 121674816 256 0x52246405235cb405702b18c34598347759716301027883321236280835768636b2a9354b64c484c181866429043258436328216108053ae56493d24301349f125126661e43bb68442642c29047215a42445a9a456376414d6453a666200743b1075d1741d1128c0a720227523b633235e1e25036228214495c932612363a4128 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 123771968 256 0x6539c47693882b6d876354c511341485737bb36aa362987d5b0870c621208473365677512315956857d0a8c90f8618d4590820ac345446284148677927371356a8665a219a96534de2a32416366b94506029a4893b2652994887dc211a9043c92a84715b8514382c67451646490e48952037c4537072064591432c2b8867a447 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 125869120 256 0x0215221b063951b4971431c5f8224b7262519b3657308427c546415323b6171b9531b712a59603114d03404d412390a12c5312332b282661775499c14b447b12144433671369429571944537a10d2172662534b2bd448537434281053371121003575332450a448b2474968a6656714627b1422036b434c726a6da3324d56a79 (by decide) (by decide +kernel))
                  (checkedLeaf 127966272 256 0x502bb9c600216c3960085c321658786157b2b257c083d55675637909897431ab0b26725b81ac0677c741624629d3b6b02343d17725356868952a43970412439942219b7515a335991154035833a543371888a8555336a06017421c68ab4bb53705b291556b5c11533092568260649b14a26541b63d01421156b4c36379a16591 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 130063424 256 0x53177758967213269816394b21845429542883ba00466203406429303727676c691760b2752781b845116a9b52015628653327b446128d00a2456b4bb107259c991201332d906154611be08261611130b3529c43212344643b508451479985838e3448386735a9434555662b68d6c3643b4b4742b9393565442a26a2004023c1 (by decide) (by decide +kernel))
                  (checkedLeaf 132160576 256 0x58d9262873556a69ac91724000234689a4642e83a5b8517824b3ad37968393556ad35375231738452396b8474b3b7723927d8a237799379321116b3b7483aa82615d4c04b40509431b6954a7a7e237bc65a522c335190a336e222620c4a468bb574a13447a1244aad84685731291be8541122d0043c021630402a4e3a79c6443 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 134257728 256 0x4807885423abb19827722e9248932c3246302360624b204324252a357b991561019446126c71ba92a36b2061803579c43751f49b8963536532a1874d60731940998ae4cd5638b154b37684555144602464107cb0352366613b42b42b9481a2424c852ac72566342055b7bb267713b479324b1657847587982c37525ab9832583 (by decide) (by decide +kernel))
                  (checkedLeaf 136354880 256 0x5f72724c4752827beb947e44db4a297a27419d02305555b27754767cb48676a62259a2560b75a04226a00465566887530868cac6763b0bbb3525354273402765092a5141847b65b979b377228553b10e236ac211584553146b2697573b86423c303270cb01b465a1b964a414562486566431045cc34752c03b323743730546a2 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 138452032 256 0x194452105338681903a725a61531a41633731127113755d00b8363193024964046342663b6348f2acd05a983949533513612bc7268333e10863f5a43f3695a9616be7759449527e363426d2469b82860675531845937177b5db15363324c0246b3382685a64504d340779bb673294153982c42248247d4658631c983652482c3 (by decide) (by decide +kernel))
                  (checkedLeaf 140549184 256 0xc3556095a7695832784977c3734224a2634292537619446b9a42654aa87154677b4582188583776b6328848727a8029273445549166776068c64dd5001a36573615a190a243947c265ec435781600382d749500997821ab60451879741542114131b57081545c4041a7463b224a7443c55b538634183559550283b4a25482b4b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 142646336 256 0x5440923aa9244ed7a3333727470564b7613396b355a45022238052bd3d74b47515ca924bb0a46609181552315605d546aac7523251278690345322294700a14066b4b50418765049485b954ce1185b6670b3870902663505c224a2438257735158cbad28363d814076233076403be2b54aa4652337185d57395c30d7129385c2 (by decide) (by decide +kernel))
                  (checkedLeaf 144743488 256 0x4b6b850b0232158005e6d323b3785665c7b7344b54456944767317210229556712a15130127acc3a46125531736b8127338cd9f65482c3475465295233245b72984c457a3177a159301437b679c31b433a37666c3927d9c23543377c93a17365422424529143d6a35618c8ba3350509c038800258130896814444c6300551691 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 146840640 256 0x350384562d56425a623374574014232335443ba0947a2502867d515551767898166b49836634524198502180704154d8722d63322624430328394383c98a7282e7a442026122342004283c44064adb721e2b62a29455322420e38413544e6b98037d58898367b5358914161a64367422a04b58219730945250321189b230b256 (by decide) (by decide +kernel))
                  (checkedLeaf 148937792 256 0x2bc790d5233b02141572746071877d503408b74ca2b394022b4a5d4546a837c5191162628cc222449043c24347c3354c332925fa25c0271d05223355607066d295484325cb6349b83774645524843cb12745436441568795a530cd95922c8899231248957c3399d60822b3135284136aa83b049355510ad096c688344a385707 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 151034944 256 0x9071115b138b28a325234105132203493e7b7518419c564843575b66347d44138a63694bb3248a9552d553567a552332072181357103112837459170744478358b534547245aad684b6d139713085031472466495a44295657623706614593c17a76411192a2c38522697592253b33926155b83640b8c2072737098646544191 (by decide) (by decide +kernel))
                  (checkedLeaf 153132096 256 0x37148356c390222d04036a22a6dd630cc246a666d996276a4f2a74312484161501b0655a42667224511685184454678053a3519046c330760386a36452092957e33b5b138113443295686465460b7457aa3764c52925445463412b58379134b42d36322097869021c4035217b344707726d555513ac055522278c2a55989481b (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 155229248 256 0x620406c2341307c3670b9d3732c71254365743336634113319819b70b8b23420955b732b3260003a034663462476a81b53937344b32b2aab34227cc03149205804c44d3b4a75256c6675263877538a03843247667c442036b41b9d04a0e5b9420ba5139964479c396c112369b424407226533823711514d3b564374e929a1832 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 157326400 256 0x23246584421223242444625b8566831082352375772a2029ddb2499262145443d06a525ab08775d1d33485b68437a73b044036a6a3b4b2237463546b2405a5600a8373692014a291532ac22279235453b4150339251958b2711345d24d2404698422a47444465b2244153b05337b3274970072282b0455544479144522292636 (by decide) (by decide +kernel))
                  (checkedLeaf 159423552 256 0xb40012381d24232d836030655450b23a22150501085126773265052841c442822155be370a38b424611312c4d7964ac1672018035a674bc2757036024a12444031271405a5880391a9e62336121ab47c32b06b6c4262607b0c3425263350d16b89370127722422231413256855a5164a75b301006cd311b53d8344435d6c5460 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 161520704 256 0x51515812c313750c2345a7543650647901a30372702903b1835b5938aa30d964736035305895b2cb03235268b544302868281079842254335784882c75810513c955465256487a63b50c62600d6766149352c44491716bd4543c2645b4a464872857575a2c97d55f23606db8d6234ed4408ca32932e7a162206943d061594721 (by decide) (by decide +kernel))
                  (checkedLeaf 163617856 256 0x5902371374324ca240d5aa406886cc672310a7275d33946d4167488354d8183852904713d75b964870354a9fb8228134291a2032543a3471063a62118b02961769214c9435b2a644d113743714b10b738d1d4515b4d331497ccb149a682145b12c65a599124225b83ca3306718308973354cb5466c733b45624b8742393a5273 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 165715008 256 0x6586a7307526706756cc96959127b373618869931a4016b8820d235704544413402663b99405285534856a616034361b570b107521b54527a247b750a5223c2b614b900c23490739592558674933a66643c48d44a93036533635c31729908209c7360055d72d3a48a0276536643b78851b35371642d403393503673568206330 (by decide) (by decide +kernel))
                  (checkedLeaf 167812160 256 0xbb311839421647d8651b57e2955533b7582b1241168693833024555658c2b82b2132138595b1803424254b466b544148802270227a28256721d55820339623a7092204355c6919a48a12b73956635b37288774b7222b2647402688726bc598b7630832b51b5d5184056194a7d0222757809c44167234d26624827416885b5274 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 169909312 256 0x6b6cd6b7962477c31123176157404d4564a079512321005b8161238742ce7d1767a2d900d761b315901d993909462b03433c687424399544553560a3696b6606809307094c80347426317203d725034237472c792243d93c33b084b75c436bc1a34638067e277b500bd044063153427d7d2c556566403433a378883825687730 (by decide) (by decide +kernel))
                  (checkedLeaf 172006464 256 0x667930386403515b663954563d90507d3442655197a01067166b034c66202070d4047babb566489d25a5254578b8164c5a36cc34352d518652b750190338493c7745302a20113550034a741526633166829578493b83529a34103724009557558591c4bd37940a72918a7241135269823634904884ac826575363b735010307e (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 174103616 256 0x8190194256064636825453a51a26869713683b1642565ebb17094480567b46431048969164cc3633766b00171c539413475d623315066a18777d32b73c332576d33b4928279955845686311aad26a6667341364319b561a7743223d1037730259356d5a8c689d84435444b44516a222b82222a50744a9841751244b454657631 (by decide) (by decide +kernel))
                  (checkedLeaf 176200768 256 0x5a76b706e9c675078256c49061234b2971c6360214c25425729227351549a7946aa5546d556d5034491763a76414ae30a105252c492120d65c75d4324197605463b989b342342b2780435787803452660764cb125579b6754289c256234b265718d636c38520586038444025754c8257059651331442013663524a2e7953e502 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 178297920 256 0x46846843455bb2486186131336a53e313463570c556044245bab1a2826a5200445537530638413a10734907b0117a4c20a126333656267469694b73665bb88536568737d5453b2023b483149b1b5556948753176506210134d504653402776bb3b74c6041b681b3305b220587e69dc48366174c3543247d5524bcb833da5717a (by decide) (by decide +kernel))
                  (checkedLeaf 180395072 256 0x0988b94b2db5a5ade2223423a86454a268a9626670126632430428348d03515232a57be47c61037034487520185887549ca52bb6149080985c27323544242b85a2104e73c15051457a75783b514a43246599c865605cc3b0bd461475373391a66686171770183798723cb53005a4a9293b731127853ac63241603c8b30a51602 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 182492224 256 0x1726304c4c733558691768a35c23491444037152616691c07bb45a92a36994750457025b5723771e268495a73747454079cbb418935ed985654a7d3468a78e5030d069320595857b2796a63302212534193178415940a4221b20b5371a23426329a51267310d4684a301352647002b8198941b44707b644f1612982325816440 (by decide) (by decide +kernel))
                  (checkedLeaf 184589376 256 0x52a455727c688501299a840b24a744086a1c68521414957b681a47e65c555427534366c6b052477197e09a346989352b5d52782b66317511c3c8e18cb343634b64566145d243535177b81b5289a27677a8835020813867600b844644c254c43067b34a6702573381c6848d3c3b6a60227c8372423b15d247288b792d1a2b1821 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 186686528 256 0xa572c21307439156936c27c730593445b55b39492405622523650432172619db5b5740939555c6a8545249492022615864c33cb4056bbb861b59c7256a4503da042237bd2752096213296b57989483280018445873670633424102539b41434319925335606a830420553711340636c5937972888703e98b251662614671c523 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 188783680 256 0xa6656339693667c765624374b021637b376a67866b239104b533723ae946335224c76633433334453bbb306abb2e022414047941ac351641c8aab624251962c64573529363a06834bbc54aca5330460e567211434954b156a8d259242e033d5435b143a5376601d262a414455462a4aa7569b23844791262722934874a68c1a9 (by decide) (by decide +kernel))
                  (checkedLeaf 190880832 256 0x816e1c33263976763938795a15a56db58638723648b336735d28c2a53434ab8456373220bc669226030171218323bd087c261322a221d8356472563a2558383a24305a057b44120c4b120448657609384876575812629428260071a14232841d6326868b6d345983644237204601969cc433658a5269d856313948757038772a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 192977984 256 0x6150b83815338a354b35bc58195ba856963316354bd4b84021334b855629c455442442521695624873829150b293266b0460152510a5606440509b477233157643462bb467542456552149611337654573439808459a6312b89884043b83702b5992d6a4072c312562273a2432551950914a1a59496245c64144e1385a427c43 (by decide) (by decide +kernel))
                  (checkedLeaf 195075136 256 0xcb64576613c2146b3205b8da5562123a459671aa45497656b7541714430519cdb31c8626c2a15013733b35957742375905d3532135e514db96340580892122084269c5290765454575169b5a1944d437a638153455c10624b310431346223136262025a1464371d123b6350071648842786264640678b04112148310583c4232 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 197172288 256 0x83a324c2864427794486265513e6ba44b6407950853671d3b27041295428242d353b723bc52413aa46332b87455297c306c0a6420c6303a95387554e4242633ad138003313453e046355837934a64663173ba62cc3638410b452187443463363b7551dc299b72993021240c56424a5266430590b34193306153bbaa4b593549a (by decide) (by decide +kernel))
                  (checkedLeaf 199269440 256 0x52390b0016737346548eccd9252a251555417523522b1b71b4c10467508a4236439d5b30b223108d530a14bb2b84175a548729ab746598e55a7572d835267d34b957343b3467995a527301458474639b38154634c582c4304622b973653560323b26489644580442c733682c8b456844466b19b83c2721733051469268273752 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 201366592 256 0x1584460a3112885ba9c94b634c629684742314cb4352c761255c2984c1b25471b470575518244db2035013554390624310a0209da46327450253d33318193945328e116265b02cb243828542a34b8945a1b66865633451bc716348475a8550664725858349a4394c85a2214b73a2266027388674930c7542952064344225329c (by decide) (by decide +kernel))
                  (checkedLeaf 203463744 256 0xd4b6126ea3258c8b4b41282847c2b2bd312864d9b71c20522530635547464c341339845688a8c23d25038d46276282330153c7a412a618413c34472904495884876748152b602abdc211a661145634b6b45312d5c6c41845102342e9d17355301526646aa4502381564580a6398a22c93b6864550c463020a24535574ae64139 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 205560896 256 0xb64011303597a361ad5531153b251b4b50559b546d41214b42c40b619b7654b2680655c459311255756687263ba8a2627263446485b3542b4389b44a0b53978321304828066ca51a40333b472750c7044146b546ce73040b428b132615749835633833a260442375443d3c2309b520515c346958399611764377701675bb6739 (by decide) (by decide +kernel))
                  (checkedLeaf 207658048 256 0x63188683584556227b3406b657d9406430886b2a2d35caa21d373046446022a2647554284a25b461b35038792933a031165c7c23a356553279586b4b173410640706520a2640201408c2b5289442695bb36a445c4432118635832256eb484810c30b4650a364834385461542816465253206c17083921529889b04d15140b632 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 209755200 256 0x33636a2532433a27275b97c874c792b8b36b87d628211c9143b70ac27125147054911b698170713b639b4b463c265493d569b2456543874253554491252a1159e062a49736ab39642368a26971b3a2234a83163094a2da1253857766d661794614b63292288150d42c5753c2130114cf13154284503d8d47358ad161282da259 (by decide) (by decide +kernel))
                  (checkedLeaf 211852352 256 0x3611675399572955378231f30290221922e2486a373217c68814697a57271c5389aa70227b317f4ad434470a62645349b62b54bd342321621142348a6634a8014205c71477c10916451e4d7611e231737147383504402872134c237c54873126168c923914c198912146ac56d823751039855549bb614563524156134021f444 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 213949504 256 0x20128004436b11236969244452513641485a8d293c838b14563a86229467231b57309164632a38a44c035b751892cba593834116274385a00445463384c8116935664866783949172a42232343269585d1b0c73586130205b280084754b5cc7354634855a56876a5545636756c9533c6609776273121682967768d0c10923c58 (by decide) (by decide +kernel))
                  (checkedLeaf 216046656 256 0x890664760407395a9065051e8244b952d4b4b33767bc5016475138c95c070a55018e964222053724a6138384e2b0c5950942417437a515533186539274805153030106b061b442607660562044c8967035276040597ad3367636515445854384433a6432675870333041455aa96001db165434022273733a6268413611155470 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 218143808 256 0xb1735566014a22b30cb689b5aa153d76bb2511926355821340677586bd96187235b91010557615574409927828754b4e52024a71bb3b1c5b1e464676215453434864300c55c31b39142a40341471a6591b8653295234d8b49b959c61a983a0924451670c0384d7125690516000d32533c0c3425633622a16b67167b355f96474 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 220240960 256 0xd43274136228a3b07498a28a37c5758a6727b3884444235655333bc466398e95323457312b47ca473b486149ba87c6626134a5645303198372775608302025207349183797030836444531ac313341782507455a0225375971919918c2546454bab166423899317a053562223a349824229388c05b3d1c31d743614537b52292 (by decide) (by decide +kernel))
                  (checkedLeaf 222338112 256 0xb152268617164233701a7224453a52361572579230712034748403a80b85256a5a44b649482603742aa255b2246545244248301c524881244ac423512225915cb4427464ba164e654542018dbc52366e19872553250652321725bd153251421a25552653123ba640142e7aa7d0409405381044641780b512a8767a3550125931 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 224435264 256 0x9a2563a1b5516132441152842647824685c592984259583ac8434b103a36729326b1b263433852872557d20364756859201973642257139254989854302b465721265375733555338632be3669684223619c8c66db527c256642461370226b2053010a67455658715855c9163850351a1d35985b403568896192e20b64506455 (by decide) (by decide +kernel))
                  (checkedLeaf 226532416 256 0x32a3b3466aa724d6a2c5291735105276763469c983280185c426721b318451274654735b41b4255565400ba53441504d82048253c74727d0373448a4593c444303269064742465482644c955593863a302536a252b035275da53242145871934a343965536833b9043666607654875a7bb4c514548683059983ab6b104c28707 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 228629568 256 0x40681027c82299bd23146523633c790464a81607435c66424c8491121652932949162b65467954465c9a385a9dae4778403164890e31262635d41a764a00593686b164864b44dd0240753b81b5b448687a0894a8a7d03315a1a2605039a7581cb640364115159c2c4488425562314d43438b2b02774554336421201255c52347 (by decide) (by decide +kernel))
                  (checkedLeaf 230726720 256 0xad321223b302d71b96a3603957804663164261e441b4a504d4005753687446a26b6584b0b9357427028224640180558a6339792c2951261d6a59a1564b410369233434206b4565b611b1d55045b5421a65b3903934db5750ca4321de04233bb6b0235d23506425573726593059730743707e235042e288896246962673b22b9b (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 232823872 256 0x1712c7a4c5445835bda56b37a34850432a624535c753961846897a95c49b825623723345b37859400537372218c47c45064439668320557a3554349932a78354aa65766525522c49942686b693f647e65b29040aba93c515432474b34679b6b082bb43284a4a31c60145328530b06745419ae287791a67666561002908734582 (by decide) (by decide +kernel))
                  (checkedLeaf 234921024 256 0x51066636d107224a6567574a23b9b714a264b8584769253049eb9dc524c35751a2b969c45566644816703152325d9455455772c463201a34986315250c096a78e53b23865370b72455552432b6636a716409557c2272b271ba075445638ba44490d1610c62b5334a78b75425482446591033883a184607bb73120293b873332d (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 237018176 256 0x7371e42427635852268630b163777c6bc11185a4266574571c124075443682330868723b7bac9239110324477a245605504b77304493427b43c376872205c3644455177804488b646962b04d43512c5335343b4554354922866194976b85512054403ab2804c74d351b88a60029446d326641b406b56675575286134721d4b67 (by decide) (by decide +kernel))
                  (checkedLeaf 239115328 256 0x3a3125b2b9308562bc0668395800130e51332685309a0d68dc79255564961673a7d9bc9804466192c4c3829bb3a79544c18549853233331977aa5055b29540746b15206300585392b76a7b576345a27015624537e578265a03b7a0567b526020739432090aa4015119d25740169a3b215b4234413b067061026496144b5b3346 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 241212480 256 0x334062d380378a6b52076522244872bb013765959b45b5553505d454553c3979520ab743348637003533737a481236ca7333330b24629023a7c93b74456425682a788210546b206334310233cdb82353f60335371bb5798427ac563b3a8877652050320534b83bd4446459350b3b9a6423bc1501103232203c5407b2d189237e (by decide) (by decide +kernel))
                  (checkedLeaf 243309632 256 0x6a2605c84293035e353767049c4c4a24b096074948762222367000754ca54814b55a069d3457ccba2721b4c1943001a545128414838866432aead06b1634637a969c6ba3545133d2153a65631663ab730424256a83d115785135565317e387302151523110637b598572347763166716d4623c697755533bc4b2b26068d6b457 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 245406784 256 0xb7a1c5bb6535410556885b3882a694c97923923b556a5a33231a379c63b6a6340580586308711418326838830597d40c6a4a7555415366635219531136563558229488527b743608513451a71197d749a417543d0b231953273156b9e1229a07d7b55ba1c811b23a5a32bb44380694548bc384d0252dd8046a675455642c4863 (by decide) (by decide +kernel))
                  (checkedLeaf 247503936 256 0x523d88958511e76619466b04443857591f14ab43cbb45442c628aa8786518c8d55595644153a6321a2b5541085843a1d12c282ab5116251c4be67633472536b0d7b7281461558473336855346222135136865229b7d163504844138865543616702325963079872522b44b344245411c57ce5a15854966954d75a6873d3763e8 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 249601088 256 0x060639630813355733ba5a0541773d74b42616793b3519ab28746494488501566cd547d751184de64196359352387040654c5992c74874264724835613db9615278038b50943731b0ae706366645313b726996336685067848636155538d06749c78a535b000e2959455555340c3832455b13334455b93944720c7295c624500 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 251698240 256 0x9a37263457a60639a486483027b236b3589a44a462d78742163a28f822539b04434814465c741b508a734879843744717356b47a4da44455c61392363262849788422b2034933554064872244255b51638529711a0320384594275d067b6973722c01209117e7846a733a8397551b7a66118839255569507336315e2b6784587 (by decide) (by decide +kernel))
                  (checkedLeaf 253795392 256 0x515c382a55683283056b433bc731a318311152c5b73735804b7807685a50460b6351d75ba07a5c815706aa2952c7a024b17a9954541214a74241b3634c02c5b4e8244628a0945bc5a74a7452b1d24620304c8321552361454955446c5100d5d2132b343619a42385309555a227d67497e3533c53466c06028d7145d551873433 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 255892544 256 0x2b427844c565c3064804274a0d43b0963777c236047603a8c240a5125ab71821646430875887a35437843c46582235ca704bb4e826216b572034753a30342b57629342157dc73a2a6d662d6330863667627742391105d287266b223850b58351a43611735614b66751914e55d00351582488ba8474c846957433481966596a46 (by decide) (by decide +kernel))
                  (checkedLeaf 257989696 256 0x80318612862b225d54c6576382b5b46698807244b678685b4a502862420522592bc7644255124e3b2b91d56b07241657045a7c56566212781e62349787b53d7512b64d6020a125528d1ba53571499746263b134c8504c228954eb83a881bcd7416e25648b0435c461914473757650683302413d00885385714753183c3557c98 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 260086848 256 0x54229c0c43a64241760315380304302920265513e576319325757724199921b47d78325b277cb86d3462a307100d213478656162494b4477a354359173b5b154c0317d8542499945555823b58671908803168a5462a7a3313843b08331e322b8522065b2388ab2563326436323bd73680a706340146638b36388a230c6c51b13 (by decide) (by decide +kernel))
                  (checkedLeaf 262184000 256 0x67875567b3964803274692e259b0b6373494816d71324674b256a46c7c4058842a655787a57428797232625b13849a437699065537a71774471137478dc7672826b68f9534542c8668037c802274438022615205776496a32cc6047724430526b07dc81f310224092d87522a924b6704b0783591042342c4d31d9855846220d8 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 264281152 256 0x963224c43863167614742a8049256647446514470353642458a45154420635296461696c6489b421662458a632538388125087207446335d5323a834929b54859575423831886531b863b4b9435224745546e3d39a24673493064326b22a45b7643541113450b4563678154183c556583254261d34608228084dab565136d56b (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 266378304 256 0x058a5151c7516748ada47735490700531714636652168234150b64064a7d906c343467545012338373524b4bb74661414332047888385c929044382264674341264832026336c6b361734c6376334c5632770b622064353ab03251444033838b66552b3b684ca302343655c277655b6655d56706ab5b18c7b6123b5da9a07076 (by decide) (by decide +kernel))
                  (checkedLeaf 268475456 256 0x6980d018133d1694bac0a7765351b9356c8333b26265794270242d40922c50d6167dc076490603430236d4882a7290366600b5546ad33431544b58352063483345d06218a975e93002344175793639874024c3b46ad4155a2636445033d63d654b4520558a947ba2311e8065562541780460b8299b4323b297d4283123543504 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 270572608 256 0x1d9e1024aad3242846497267573b5a32447d4abb5456743b605873140756086214984a5d1306753753443986b93a1495261a3b1238464a0379b2293b683014b29964084445427459372b365c4c9137e64385555476786c753747b83893253a74a8156db4222388635b6451d5545b3b8565c83b4a6b515220504745843203b817 (by decide) (by decide +kernel))
                  (checkedLeaf 272669760 256 0x6005626c6400d93c46403c24697873a101b65232157451a72937a635197d23d455438432547773c323ab254a0d447695b97857b37342c7063219b7695b75392d224b04434465a7b4417124b4428b4096c5313557635c201317a125335246672382866ba74dc3877643255667613d63106c597643338011d2842d70cd21811390 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 274766912 256 0x6477136b55896c590774e2a831223703d1367a537411234963e586020458557637d74686c242862083013971342a18658990702165444541024a66b2323a440394955e2c9a745204391256225b6986a70322a7d3994544853005ada945b15434c49b3268533d5360a2505517830153585b0409044744a2b6443e6b1372547308 (by decide) (by decide +kernel))
                  (checkedLeaf 276864064 256 0xd3b065d0336a43277632646aa004c6350550438d4183872287742232e430177aaada3138f198a5b4679b296a125a6853a84074361b9794680813246a45323b37912713b15a357b279b81c3343a73c8499828594c3a87625613272264b64ae6b25235423cc108c88b5964941516644756235b4b12b63859338550763940461533 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 278961216 256 0x84bcbb4471292a336324053058704216136369ac5c3432bab623211e51445241842678187297d596cb70835b82853315b0354445bd3274463c23302906b115c66c742706086a084455947b8b165ac6345629ec1405fa26215052245e88b603b3b27263b8713686553503818322540b079a36a8665628310507b3154a24207535 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 281058368 256 0xa353a64b52764659858323848335c8ce24236655373242b746817608566d7633453a320465b500238395278622152783b22a24271348b6572340736816c7b52b86158b55449827076a9456406a745b5cc5433305573c641a3474667334b3c7a0965123354237844b61bb5234a6660428711e55908442592255bb206e3c505841 (by decide) (by decide +kernel))
                  (checkedLeaf 283155520 256 0x3b23719c0a6044466d07a2635063550283443143923672745952a682ac217056740339995b577b584b8d654513a735866a30330949b2132653553c869c318c60b6363b9a025a406b562ee22d737398750202b672b60790841984646d22421537644357892833bd282812d8887b460cde1a67154c58b638118548386697647b35 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 285252672 256 0x342b230c60b4bc3a0b76725b668548a300452697327b32046334814171662a635333b458b9c2245084823134404a11553848a5287743b321b28b1362608902232513c25203304327692363577a641c16b855746809883349ea4767282433f06360c9155304b21603134215638bb6c036563874766b553d537b8b9844157a68a6 (by decide) (by decide +kernel))
                  (checkedLeaf 287349824 256 0x6546b5866c95e6509755246a690006516b5183b3563819b5e61329164517b505347a647d5e7444312677493417a051b311b702b31130262017010301c590b502d983430c3854435e50590c5e452acd16b55c22932c0424028237b195266a636a54b65c34745305125833a458a27b67361b686a814586b110151193d4436a6155 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 289446976 256 0x5a4088060a061424936623a1d1097ad673176853a75233837ac3c481632277042945272e830dbd05166b9743342b14ace1555461bb59325401441c28b2856439835c234054019b472768a234208466503426674775266843c626a2559226290153472859530d503e663d42564349110c94369a32056484964cb17b6015036623 (by decide) (by decide +kernel))
                  (checkedLeaf 291544128 256 0x599dbd57d254664566a996746798544b27550b229338770385b17a47627daa640528546921d05404344658422972139b00088733474856c695238a406703361c5aa100e568c8458fd2c543598142205b1a543533554621213360b505406733263bbb3531494d42c2388180705695422d1531743bbd5179762382a86102413362 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 293641280 256 0x1b4b35206665c0b3a4922848270706a70343366ba6b1032463123811a155530460b32538da3594734b4546426d9e847ac333413530914595d777764103060216422093b74750213173a4857d4bb623d1b419c32571a73314804a81b4136788a783a703109238423d24030956d224a408942565b56859b685279365cbe414706a (by decide) (by decide +kernel))
                  (checkedLeaf 295738432 256 0x323334b9634090b3b6b630b8a55b315769c51679313444565715a77bb5b4725554954643003848243a8e341b0790a2631373c7c037946532438241323237426b00164635e6129629b53844bb45024d528444d0782973346823371710c8472327720d02457a32613b276219095a43395442b54806555863e36a45bb7732e2042b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 297835584 256 0xb524450257338580441346831882dab62605d5c98314b27063293bbbc2b34732834196339265233332498d43c28576008b2cb2716d43560435345401878533473609c327556534669a54061b0bb31254530815a723cd4254143b6648b452743383b504a34031893e11a0a532d4468b7330b2d5122a927bc62535954671331630 (by decide) (by decide +kernel))
                  (checkedLeaf 299932736 256 0x6857a36f271bd533520c87925eba7946673834358508b249cc7251a3ae5bb42d591c34017464432d8a4423219b3063332747039480b2453090352c1767666332b44f1578858236573a6355480445264335238422254d645218393750960d4512673928270bed32539da09a8a375591a9275a87068245b15616b8379438482552 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 302029888 256 0x5a0617471523cc802b5772109710752a43487822a585b668443c5d323264c3200461116c134828384a3071230575cc441221028276b0c6aa459725bb58444d35600385459b268510665551d77a411b5256240b261770b76bdd3482088541852547125387a8a04c422645d4c007da433134448624457843006d1698129053023b (by decide) (by decide +kernel))
                  (checkedLeaf 304127040 256 0x4a4346435644b174838552538756a47b69299436744065162ca52774b265436877478015b4796703a347730d31a90426685398702b229045045ab546036887167c1303a5c3524651343b135a54ae24703713465b4a50505d253313d739b48a6145a324509e2b222303c933254293b431597819b8798556305565433347435976 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 306224192 256 0xada745736291a1142b5634696347bb769d137c66704e1723d885d904322578362d3cd1073bc456837b5696374046758c43d47122901c25083506547e395241d314783342868b5266d447933912239132d4354cbb49446653a717867544b785466157220c0a3469441541001d22229b055774758b5ed04433744161532d6210b6 (by decide) (by decide +kernel))
                  (checkedLeaf 308321344 256 0x36681009560c5635252101785895053a6172d30568248d34625158230350906752455b4433cb7a31987111744094311d74242d8665393c868ba45d924b18442b74a06a426b396802825873784d099216515b9c5e6953c977580725a21b3a88717d44c76646652bdac136b6b34237c39231838431b821525037712086a230c757 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 310418496 256 0x99847638512641975dc123972410576750e5336c28959db853a335332327a45a3d0a35d951500a250779a33c462a990e3743bb8762139957c775628a167a157b844644241465b3428c04aa7852149911c6ba761b68122833436e548357276553a76013198783e5a1327082a02794834d54516d1296a53822703b3573682b2210 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 312515648 256 0x41264c25d3404344217077ab5a965442e2522bda74235b0b12784147547934965c92644604a83411b350665bb20163a050001d6384416d932b7775845b4404544d4969324ac02233b33526976134b33143722462354556a41a183370db04a11dcaf57b253097527b135ba5043408b62246b84b60006054c46653680b34341516 (by decide) (by decide +kernel))
                  (checkedLeaf 314612800 256 0x9382121bb17223e5b32ca31679127bb452ad9158446a3666b64a547505056384332b3087478b3ac042848861382b82448822350726b33341635c39c9678445758443894414554c084520020244701034768086236dd425b0b53a3872456c64565033796776813155402284a655344243125824b7c5b039b3020c7567555128b7 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 316709952 256 0x180230dbab956273e414532462593b7c46d9b0764c729c7477357c864137293350683676b9615315582624827195b7453074342c044d67055d564595480575023c4610160753100297230195423727997343040341513a7aa9746320251335d944872750505b39244a0a6a462682b348127b69634b472c37496b84516b256b8b (by decide) (by decide +kernel))
                  (checkedLeaf 318807104 256 0xb087d6aa723302868658e26a6a51956462a26d262784873a33973344d19d054c6226619320804865489b083b5235231a6369096b2c44c422540269940749a4a4543ad45bf1e223515371b52439024550b406bc65ae59566532a6856b674b5403cbda2082b4333394b88345902a3653b443707418806b28041493042a1aba3467 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 320904256 256 0x7558032a13b8a543866273c2d5761ba91d4ba2572a0966244baa3064707457b3932290265246e1339a243331667b02644352b9bc79481604b1557128554555b3b024a2e6305c7990400c045012164023603342cb57077496b0745115371d0551315a063e2a8c341441b6b47036641a4865365c72620bc773280a989837752336 (by decide) (by decide +kernel))
                  (checkedLeaf 323001408 256 0x0536b341384364814337ad381d457b5b2754b2bb51a22518461bdd855422460416d673150b664327d732b1725398736a267a0e237886250243094c223a494763851cc73713f427b829a5ab5bc254685c772453a48563d6537397934d192a24274d55bd374064c47b6216344bac06133233975471171613383c7103623a358c81 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 325098560 256 0x93310d927cb894046232b089757682458391486164593d745154721b14165813b4d0646c8de352238ad2047932152389c88c515762353281173137bcba54c2a304735682b432ad1693932b7636b44b972d83563370330294632b773b9db54e96218639b3135526150448c8e656a33a8c23b253b7503a0206901310402334da05 (by decide) (by decide +kernel))
                  (checkedLeaf 327195712 256 0x3712a617d32c368c3220721e4a2a3527b1634cb36835482336a62442624363884bf82658928361323b532934c55967144d64d6532b1183a5291ae34555761955472ad95125947540678362640d65a0c190023369d624923754524d7833732b6127435323e85677b282444359d817276488c3993513535b363408ba33458b8575 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 329292864 256 0xb1455545835813744a640926ca67465618446433291a2264461482c33766948568406336739474c385d16413475fb132620478876355b54451850476202625842502b8214c86a67553a336486620e39422599627936636031032076686683524218a84668043545896a828252773017c8834483b73b1092433b644852e757559 (by decide) (by decide +kernel))
                  (checkedLeaf 331390016 256 0x893832b803537535316336423863225283414418545764637dac42466267b4a2d72246515a452755204600953b46087272928365838837d06c6712166454a723094016544024511830b347d327340624052280375364247465393254148827316637561583a32622c4dd24230422315124404344477b69a134d22c1b65824811 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 333487168 256 0x38554886628a65722c61286a123735057a3281c86569424c55560022c309638457344476da9dd2a64377305904645118a8b4253ad3195886921679336d8171b3586725547623424310b248410eb6a7504238b41811146214b845033b3584d7a5777671207093282437555920e379367538774b4103b949a34c23375d95b0730c (by decide) (by decide +kernel))
                  (checkedLeaf 335584320 256 0x41d6d73520c35004a05b73d32b31366115217267245a42a4020322d4ab01672c53e4930c54824d462161707717105255d2a35b58853656025d343108792385b143157652173741387b7208678353abd677134750252d1415395473759278347920273463061884534443545c26610057457578434724454b3782a08e73b73729 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 337681472 256 0x3d27358ab2380887973d7a452672991b5bb8169b479332a7b354230549925708604668763347974386d41419525000107c0e1213a2c95045973d3b5809032421467bd8492a54b84263050085b6672505251b6233261896396643374013c84084374c6868e1401695601a077c214959123b53bf239147024db27b3525743e1955 (by decide) (by decide +kernel))
                  (checkedLeaf 339778624 256 0x997874737776659677418986629d557514665274168d86b71843031674463bd494c430a126070e67ad91733d9247a7d312a901624528393153293676815575130377a92051436a41627564aa326a433115668683012232586b22825d8d6011e9482425702b45735430030639696537753353094ed904292337652c0277852a99 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 341875776 256 0x9786642c54b1a135530928454697aa256778d58580a03359567036835908aa4153353b626094483757644331b162a414d4624d63049773b66c0bc48142320185715715d58a85576c5572c9971337b06cb7b6124a762b5c2440653d7371b99661a0477267250c8616713512923163678448e10426604213022217336508994d65 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 343972928 256 0x2b3276086014d52ea5d4a0a415a3c114546948895414c4c523804848755982e1058571764343304ca0306788542275508c70409164d26687443052c4598311a367649239811444621303ca4b74268275665beb59776566243356065415404717364030b3762a420a988440b39738404d5a478048724537512320c992941a95c6 (by decide) (by decide +kernel))
                  (checkedLeaf 346070080 256 0x3777ba17801967303766230ba59225202601ab86803a4c5940531b3741151752517448435c23120b51480b71a1504cdbc6123827686e514d2717b355514b5311785587485738534839a1841415c701b1615aa6748d452731025c3b3b535163150030571a4823030d4dc5042c561aa30844014a4409c440b43d0633c73449b4c3 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 348167232 256 0x665173941626055b90d548369473d6c4246645195239947b26303eba162985084571261209d63518a12964c66560867374b1e879687c26490e25272808513255db3384e10581b387938a1b137597c78c39836747b3ab6965626b85353889448059841156b8342ab0244b83461a0367313c443b5376664986982d05b781123713 (by decide) (by decide +kernel))
                  (checkedLeaf 350264384 256 0x837565b35445260c2651547ba048824152a4843748346d444645c0551b6669c1043144843b43a0554067544e34a172ea26853631b4081314c5470381d92343a758640ec7b124bd96e7a12220096289607203788434a52d29444700623c572ab802b4471b2b2882c324829ab11694d35096182baa849145c592227b1232148464 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 352361536 256 0x833636121b2671103534594859624360aa46596c17167501805647b57557b164800506624653243729c67649328b288074562776b5402a3a05803c77e8e4535625445630235c034816840451b338651e7336c630a7b2258684177a3440dca872906d274b23d9b92482c083567678e99455144a353a07646157731b4168b45567 (by decide) (by decide +kernel))
                  (checkedLeaf 354458688 256 0x039d71ac3b2471133878d8355cbb61447d3761703481a5bc7c70644776d776488d80990348a288eb7a146678a45903252368153154749c481665328237b062673e35101d93199717055686865120b4a3478a9593474503707789608b0f10243b791873a60072465732b905b42989d3c3071b274769235444d27d5957637540b6 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 356555840 256 0x25b4534465146447bb31355b156d4a94318564496711dd23551d2742695a38285254a2612852d2deb084694372dc1257bb6356b691a6632406740c5684554884561158a44493681a863222296905442102406162373446d43bc5438136b6495567523786529c30ca08a476c33219777183b5356233057c873675165973108613 (by decide) (by decide +kernel))
                  (checkedLeaf 358652992 256 0x737b94777168132961869454b31420106435446614521373bb6b8b313298277b32d1a37c62b4477399366224035c07723344844c6b75134350b79004b001841320774048632da4024dc24926b53813a71495023627178548725b3342992787343310272544d5652765479da46344492530b30237624460637557339551494b15 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 360750144 256 0x511088796830b28d92816783a9705e535236481306456a55241d3335e5b815942c171cb83486b2819b53134877503a665683d2125636843432d4a2595445d559403610703d3517b3335572c676539642712245989b9413239080069a9b4233ba16cd202b2cb0165088c98891185317d251707140b8329d0964c3944335364168 (by decide) (by decide +kernel))
                  (checkedLeaf 362847296 256 0xc634496094ba6518a152863a41854767aaa521648c836674131781156ab565c1a05038129f15705574439a47002621a6663361414593d6556353350277926266442004047d9930b52656643d3d37b77ca6db6454483832b54d6451346d64525573a257533335975730ab5244b33570732a833406572aa07230d21348479282a2 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 364944448 256 0x54471572176305825324b09852c5819957b068785123c53c3263956b8015196d650413738742494046152040317724445302b546b4c0203a2b14a8602679522b579b8426546381260c6227a0c083382586807048072087c3188d24054571523b74006b1031635272947b3430753c436b2450b579e7c474b51d3e25327c432241 (by decide) (by decide +kernel))
                  (checkedLeaf 367041600 256 0x2533a95638805998214ea36192445554be4624873473261307679e60736a63685333346366435235550277154414126742463583163025bab6008db54395199497762865005b38472ccc461b183075624770a48251048a8403603847282565314944747302787a65734376782214752952a2b75ba777010851a752272ccbd419 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 369138752 256 0x62424ac2b6156444c9135a30d43b3744a4740b47025317760217419412561956345588ab07548548242bb22362b0804c57922d3443486745524602667517848b8bc7331360737610624c305067267593616b5b918139648bd0004614574357092c126b2d34806313596410344491c6291344a7401052342b3c6b672b1378704d (by decide) (by decide +kernel))
                  (checkedLeaf 371235904 256 0x518475504564723182b896473e2c0b1701152c11253a4542621a94873140c05562a452384802015a7d58474ca5375e621262daa57562404300b35486042556546443b3b60261ac2400910d3d2dc3444542246754b28523aa753027322d65e53357661305709551084694041526542500458943d647e1ddcaa875326556284913 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 373333056 256 0x6274441358920540765b3e1db89434a2816314451ae1562014c4467346a581451aa639a4531005454758143002644bc29b43028d6bd57a544951b6681280672208b59d2754534d62b6cb465c262123a395428d2334485624176552059a27d13556ab8278638629265c360315946840372d22234b32276343b373a332142a8333 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 375430208 256 0x26775e7ab4729a83563db5916485c4211623d6db6326055137a6331c66224558c24a984b2322e568725efb1a2687784d65364698454169753b3a4a465035647654b04523c1548561b59555693aa87515b83e40052c73635334ca702315b630a61c6cc631b6341525515926826a03161403417b23345279384744df4412b3082b (by decide) (by decide +kernel))
                  (checkedLeaf 377527360 256 0x22253a4371251c13b187612275400c54737a45349274575627264282729566943835d4497bc12ad91324464b244374aa735726367499b422055a4248726274d8a130124656321b9cc3352322143765d21473046891792226c26a53632674052570a1178e89ad4a787de2c364e480311c2636210362636563955177710427b63c (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 379624512 256 0x650459235373294584e57637a5d3b750523d478192372c440b26781625d7c745548742634464713313a01b21587445512246b31455a26092a3b33320414554737404d67ab223a500559411a77714561266a56b671692e3407457b15b5353054b33b2b424476856535541b64813cad483623a20041b423d20709a26226b31ab68 (by decide) (by decide +kernel))
                  (checkedLeaf 381721664 256 0x191d4706f457d5972172b387347261d847741319543332587132a0609b298656332364161f764bb5837536a06b00b0223c727b9065b451d47335b68623803143560631363141725523473901c27212819766616333700046325c105644908287925040798c322c042374528a314569b1784b6517783462425db44114456b12d4 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 383818816 256 0x20165080173c0a40711253b4739137677611933a4d794d49878762558945613e2565c81557415372516914ac2480643a13373b20b22236b3e84c58222337484434d037950b64355326c674d33849341587c87453108bb32c61d65075692237654496cc33527325026072c67425527492801309f2725852b23105449e8d210354 (by decide) (by decide +kernel))
                  (checkedLeaf 385915968 256 0x575264767e8801212b308672135a561d556049a63374ba4880206654714054a237b7e2fa42617782992045552c55562ea4903925c0433601457660674770d4045a79003372756b7b760531632b3374309794122414094b48c07630754356504472046761a84580b0571415b6612b35499a75733253015b1561a14a63b3965592 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 388013120 256 0x9662980b88553d1bb06115818c9656061646a24a1614433544b38828615026592077935171184b372bc3d6d9bc429c8595a584346721380669356828d565b5bc501637132d686130434d40273765a3223b3d7503dc11254513c88c3ca9606450747786488262033847b62b19033b52c448514270c8516047243a848a162b4643 (by decide) (by decide +kernel))
                  (checkedLeaf 390110272 256 0x6967a0126b337d7294c34e7cb8cbf505831b343c7ab6577238b58262049c3d04d1b0727c690150504368678340063e34d839a3462941266b2606573b5d277349628c5b566670735d4145286634275a375a322a7d15a38835385667325a1b215252bd748c414414044e33931b2613622152336405473855682843844410583713 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 392207424 256 0x51553823a3770088795917033234044a935e556d3700284b2db091b1662015455809289634096926453972a40653983842d2448f216d1505c95722da8b0ba0127260435b8b783453c95181b2740e630004555655319974a668a55834525483c75b1c55153b1741647553a237540c4200463586734562601b00383e5b6e37612a (by decide) (by decide +kernel))
                  (checkedLeaf 394304576 256 0x265150099531252715f81a4441a5834a246b564496b291159d47a33b64778444d685670c27ba4442719735436c87430161d5455137366563c44942366040b34451133772538113d8686712538464d935740b30410501badb272863639383318aa1b78cdb1955145666290c4059408364b5c79161400b2c55674315441a56582a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 396401728 256 0x22d4711124c025b3d24058581597314074474b74452b840603b2528050636b6ab34d5b24b5383635458674c1cda47741624b6b250a03962655564589346498707445139315936c0294067ab3c65323543619b856e232ba71559b2092bc78447ab66640316a3280753a859343d4543e72689e40bb417d390643b04bc3505aa1ab (by decide) (by decide +kernel))
                  (checkedLeaf 398498880 256 0x72c892754a2525650151b83411872a19765567351a92b96774266521098754d51c6434a21d1635564911b42957b5b27225781b4967abc8405269b7832d349c509249a3bd16162333445ce0258a44c4216766f343b644b73322897566532526b16dc5a6b332c801a663823845a2bc2873551536c6a77574b7390a3611e650a2ab (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 400596032 256 0x036b25cae4a205044a76030430c12022a21423157943543b21244318269107194ad8d8429453348c4a33854d3d247a6584519400723ad935e459c73773597128c38b46231482bd317d318bc31a70060a62132baa285b1265b14c79538855483248068744d59baeac8b1036da579663d26431087b4d5c6209b36c58347765437a (by decide) (by decide +kernel))
                  (checkedLeaf 402693184 256 0x805427663303c056d0852724b1cc405386b58a4b5233aa15677846001423992729548d22242647a9a92255605858635686674848593377134b04433372437d81e403a74055613a416370947265622819751277c27b1336179259213390d6377562a56a2802d38c3524240043475289b47374376b004b4b2cd868ab73e252b4a6 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 404790336 256 0x7b730374224b4445d83e47163433b764433e7e23a237124d06b841e543938a087b1752b625b32441405545709a85b17326122779bb3745188228781a58964024677b56a580440312133d0914150885c45450a19157eb47e02a3d47336c1b419b462421650105446423c07b84543451d2d57a564781217208115a0473a6391574 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 406887488 256 0x3d24284414548c55376119a445ca3c5da419298492341447066848721d645406841087240d9571123872c36225377ab6757216668a564728458342d545d4f0b035417019b74c4e5426009a287b04807351b7c32c744567658704821566428451993253404327404c734872848724d5c545355347d360748825767b1139634880 (by decide) (by decide +kernel))
                  (checkedLeaf 408984640 256 0x6455a71485830d44252413634424c53556c568d2396b4265a73225b92086d46564345879b5525477b71292037b32d6a278d36487dc0b425883c83c2531b78042a0b5d3385796e65940bec848350636118b4527621a03494b05b83596b61441b394a1c0750bbb5b46178561421461264c888430ad8703206197a1603485263174 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 411081792 256 0x64214055857346169158b9b791bd3495c441660659634995511b05455162125253825679766508c99a063682874c99c41512373602b97220771375981b3770024163405d334636494bd9a226879488b2c55145246472577a393643077697523168664180b316244b195315403545578508321953286108b4514521954694b687 (by decide) (by decide +kernel))
                  (checkedLeaf 413178944 256 0x6490c727c864712738474346513a7168a88b45625038910433304291099c08419d746961677821245b80178519433744655b765e551a70d63465b8514832b8b757844025528904975b31064c165a41a2641664b26926893a305c455d43495773631320385452d7603b0b099424a6b140607721c813456773b636e4b222eb8be2 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 415276096 256 0x6430025b75c368356b44a088ea92d8b9b4c3443805862828368a216166b454daaab527030414061a533142835708d254d23b42285c2674d4620264635082d72332d22c0378b944a364040366735537423b307416573668153b0443282a70987992561242057b28d546723670d164586a4c27495433723bd7d51323146a82a373 (by decide) (by decide +kernel))
                  (checkedLeaf 417373248 256 0x1810b510503794a432126a678959135263693d472a363649154306868c824ab47915252b3c5069952a9e103533558114232432955257607495997ca336415b570522a52753345539363844c4d17c26a52303d1823b8433528428539248a53a20266350a55b5b604422d27e77163713b8a92252642ba512770607419b94675839 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 419470400 256 0x16622b1330db66531334a12d370625e53424773aa118924702a5416396804732537e834611ac01219a1504799b669821a014503066c1536519706a085437463593562837335d5545682a4143b1514219303883b0256347223755a0b51557535396417b117721671a5154fe2332a32546238a548004ab2a3dd42a52810683a2ac (by decide) (by decide +kernel))
                  (checkedLeaf 421567552 256 0x1075307427a5091232293434ab6258556226332133222683b4565528a923583143723455430752517336924c25736799120a62256d2722205573921587403468b4b21b830805a82b2a173b6669752734b645a1403667281372b06328616291816d32295121b458a59a60b35425250866924517649b33464398943d51b34798d9 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 423664704 256 0x940271040b4c035432b95973925302194b564463440423046502c42534747b84129545631337d34463ce43a0189697208b2931663890679a04590744c5147184c6552018404724da18518a4225119d776536549a613a492155ba2312500a387a043374340ea34599b07b5825b5638b415030645963816451a64660ba3d629834 (by decide) (by decide +kernel))
                  (checkedLeaf 425761856 256 0x1173b116d2b0459140593a532ca0135712445bb677a262595712531b594382292ba57649218b78673783a011441cb098e78578438030464446985d504368b6b24947270774555486252c71712d5c270a0398772343197d9e7a084162964819572545443b1554678164863418a4a5c7a09622d6919b65563a46d4552946174977 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 427859008 256 0x288830a42110343387a4381b169972b4067b1621785d3808333016964679243ca4626352311407615977236c74a643843950726bd1a5443c54ab446c2610067693b33344b26353e02c265489230b4642558054254d0959bb3b4753460675b2981c13cb1267424d2432504545417c906387649b3b73380c251552744723492c47 (by decide) (by decide +kernel))
                  (checkedLeaf 429956160 256 0x47570282852c69472dd042b322545e229273d74bcc3245a50622650e22344aa42348d309922c369a61246145802ba273c683458872a8655745665341b6236674a54c373067854400d3321784820c717aa590c21083108942e8c6b13d354b73307963481521b4b0b4214544764638f755083382835608a034725609c827477856 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 432053312 256 0x44946475636a137325325b3884266683a83506822414448b556247426c35560d46b77447c94541952493b5145b2240741147557554a5086346859551942283c4d3b51285bb7744a413130b3203c6c4162c4757b23941245cc8801a68875466d206a225c475d305247214161c4055425a5533688c84431590785d926483104cd4 (by decide) (by decide +kernel))
                  (checkedLeaf 434150464 256 0x422938171447a71163932322240c78740982d54b4642022464d9572127125a224731613544963921533349b12a99206a344305935512265450d5a6076644694b3d48d745b8769553a284833b232eb4426c4b7a3324e29705415425468a8962643846597906528d28634e2378833050b3358b136129ad8523660b8158435c9787 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 436247616 256 0xea3a311374ab5110a93c8252a62313695777c3a4ab567102dac7ba7b58233b41ad24b22c4f887335b4c5d5171824638882a35e1e075500169370b982337872811773496962ba6b603522660b52667c2b354da911075231a96e6d0621075a96954344165d3a564953a50095934222a4320455b21626461272178301503162a737 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 438344768 256 0x80480bb84401c4727b121346969a179a52236d650b62a5835461033465785724b383204707935331292048364b224d85d43841574c338606b574360a0353756a266043c45b75844950756021865d103151636142448aa04113914d362b09722b1618792516935605305351c1a23c82166151d273439724685dc42075622c7834 (by decide) (by decide +kernel))
                  (checkedLeaf 440441920 256 0x7429b72b2d835069d32313414b26951177107496074347a4385a62874814514578b666b418ab25294136541109a717a373568570b9244544311367c93b39449b4234523310850dd36494318963b74693d36952b409316543481468547336db144662693343961952b2422749d1054a2153c79a007033a54564b31c12258e4254 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 442539072 256 0x7652479c9a9464095150d955b5a6244853776167468249149c613663c336432463558256b0154534c0c37d1503b32296844bb92633ba1268d065a658557bd85684090965d183a34353353560447660004349546537ba814f124131349006204002528413495868706b9159011ca1d8b4d766433248bb4a2220cd793571067376 (by decide) (by decide +kernel))
                  (checkedLeaf 444636224 256 0x365372728b53d678c614b91334d24694d3a266c58ac66c1b27525274527b349245a3117922b427384b5048532d705643541771339109253403272418334738c0343534eb91464482653324b4287250d7b36a4457763c3053045412259a720102bc7309d40593022150b314675573bc4570892a8d17254696bc2748d4da960530 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 446733376 256 0xd2a2028328193299c6384a9cd8b776c757014523241326d6529317c583456bb918468415722b884a0631417053153b63bc227473076d7253d1450136b33826939184333507614832054277dd981d72432c124d48396659701b3647b1586028576c5573232b3684139946127294ba274b34617311dc61043455c5294691232143 (by decide) (by decide +kernel))
                  (checkedLeaf 448830528 256 0x15422742565511d4e176928b73615137877136a847967b693a02576825a26346dddcd1383558776c11d544678693b54a46d502447077860a2532623b15575367b529c40450cb97550b8277248803b02733040113302060420414ad495d722d253a318268d11105514ab85774b0c1352a7523c25734434d331567707652b36116 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 450927680 256 0x257546276c584820d1704c6557086510dc16079645543a6b7156b8c559439ac43105b432c08449093324305b7585cbb41bb936a14a4340a03125109874b3408b266353631461c5459182765533044175a942a62d47650405448264229a2055265bc0bc47684254135b129ba676172a5c8896a626557b40843478374574a01553 (by decide) (by decide +kernel))
                  (checkedLeaf 453024832 256 0x65a9a3138a99c0468291253a9573551d5835697c7626b40c124782d7d0160477966374944020417140555321731a7152a03256904647732c435669324557ab34666422452c35626262b727893725c0160424aa8a795c7a29102c04a04042c4051b364258b32adfb1ba86b3643017717767c3d396436bb34952ca943421db8837 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 455121984 256 0x304093454c10915ac4738a98323447350763442385720710150959b58a913137a3b56316a8272581325247396b23b8b84377137b783a0561588649767650610b277a467c150bb96507a8321124236213981404a34bb6b3c1268a4bc7248a803627570a856b32b5b7c74751222123aca6174b62976bb631b33337874be6985052 (by decide) (by decide +kernel))
                  (checkedLeaf 457219136 256 0x4338234160b05125116237b53628532203893039e54870044694a527429833313205372d4789544440e311a26537533c4856d843e78d63b23b62724189133612383305473248046908644b5d779b812b55916653825369307dd3b25452243375605a885565da546483305531b053b378bb84c751c8754494b62953b547a3a8c4 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 459316288 256 0x6134c61041584b33945544826585154ab343224328bd7443660499d76bd571b6d1b3db6659986749153355c613316f3b66759561106d69b55676437aa04625d1a71155472722c13b130a27c7b821a84633b773410798ba2b6639a0a2248db217770b4b3706576d3b4763cea43424374451a75474423923009473b8874a539070 (by decide) (by decide +kernel))
                  (checkedLeaf 461413440 256 0x18a654e22644b22780bc426d9b7962263833a434c6394035e8a9466b4756054535c7566563738414844355655624477b55722645627283144c062c8315243970065c521be271e2c35323147048275474b08c463a631a45375213533c655148363955633d0050d5828034c32252325107a50a82b3095084575545c94d53020375 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 463510592 256 0x40366d3157925378b2590546593b9450c7c8b467c4766e775231b76c814687128f96333b650d381b450668135a487a9e3925542b720b48031634218b0b894255146b8c6541b2331039563443178a1975365537862438264d7656537563d144367724638743b750b447781b79181995322023329245746237423541c4a221535b (by decide) (by decide +kernel))
                  (checkedLeaf 465607744 256 0x38ca24590a366670604553b86523314470679bb20230e4b174a4564668254531ca06333b4330d3322363311a041210b38a58080a70065946c0465ba044b8428254c115735d3885236b3685a6546b4c86848c43c495671079819ba2440929363813da472291c4595960295348577a64330634576bb35397b11b52072371653b30 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 467704896 256 0xc04b31343098667943b35042b1313525574eb3265588b463a5b445388ab50086b0b2b7011424344c344d71f0329246a548e2b6b23c6dc89167c90774941945bbe35603862092585400422465240c04345798625a0772456765233063965f934386643347205523a772528544235551557179919663170034661b406338132241 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 469802048 256 0x04ab04a425c3c75648128198597d3338264b8c410b20476487bd4b63b282a8a41355d38150705b233a8f834db660b88b0b3007b93386ad205360a547262a5b5451364666266325744674663463c8b45178b275082526979444560bb60895d666a234821388a72167cb62706b85573666d950a334985b841a4b55297e2766a663 (by decide) (by decide +kernel))
                  (checkedLeaf 471899200 256 0xdb313005527072a630837802c3db424cb663c9847b232627a135a632347cb402b202d96b528b6dca4474525b127566d1142035530e11ad5b290b8164d07552b363dbc89898856a423b95466761a3371831358d31ce54680810c883479456b0837656a66322cc221b1ec12212e309021b2b0072672b339679638b822694810358 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 473996352 256 0xa8b959aa7036972295380644425b1049345243003d644a73374838a450b551b2874c3237a84954651089562316094351492c547246613a768b7833372dc4b886827565722733468626c51572ca0732443346575591bc3bb30287025553320642567a069142961020157178e01556179a47c921c756592290a05847970a833667 (by decide) (by decide +kernel))
                  (checkedLeaf 476093504 256 0x6c1974385085155742915b822173b08b974418514352a232c5a34d46497ba4b534d465ba6d36a15532890a23013635c7745b44042746584268613534263e004642533b694240a5b0a04b3c479929087157d05992327095d327674f7a33322d5338660199825b34850b5a7182425a1652792461307078122b6755374d4b530227 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 478190656 256 0x558328457b491443272115c826b767748de546e58436c701a25e6ac4b148647546782740f6272710146293d13a60438283c816727446d4467a65085286534296516844284003865358a74855b195ad44120148b95a70422169234a4475a652d8d525103330050b478731263136b6813282260b2516284544273164357d427795 (by decide) (by decide +kernel))
                  (checkedLeaf 480287808 256 0x140bd109d20286d030a5536356272645e4045483750da784285160438447462525b43584b594b330371530174e79670b877b4e322641b3653aaa55356a03c952696448906964c5624065a533443c8d24b534963a36a183006aae6576a6342b56d8a6593041d3942249165d202c724473a408a1540528323976976b1174db9abe (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 482384960 256 0x44898193a45643b6451247b64b87452475561257a6c05542637153a5d68402444858611ad771174442c224c62359a36b97448d4263dd27494776d7a024434966530670942641b35f1a1426350408542b84b3d623e138126295161319437182215b3236b592b523419a685129bd89d64790522d8303500375a75b316946346d35 (by decide) (by decide +kernel))
                  (checkedLeaf 484482112 256 0x2b366a7033254649c525333a330503651b739531a6230368455044254259345770d0892149385117d124a1725272754616296828915b467519ae69201370188b56b72112477433632562b4116635394a72c288793638a2d5326627553354a62742745183564642833442979dc95953304d5839330b0d46115841701384a31a03 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 486579264 256 0x83bb5b5b62a29b6b557b45d74638640751843a73425a91bbb3a4e8d4b78b291853273260745eb34183b1292c640cb55184343894240755870337b538c2840230446bab61256b3526068531443c52b439ab052387e356446b45a89b46423d496201b252253b71c9a0644426427b84785102c63a572802360bd7584a613ea53439 (by decide) (by decide +kernel))
                  (checkedLeaf 488676416 256 0x02221638323ac76022a61442044153920134925833516c564d65135d280d29489d674607a7624329114235282602766472024b64543bd03704512c66745312d0575a76da343bcdd0528b5010a6736c62578266414487ba394455d34a622522cd5534693d63410417057791414530117b28383abc3540223104d5560922755072 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 490773568 256 0x27254505153572168953335b553040333726857364c7213c655db8580628675b7904c155034334544d34841556690744a7737588b4676b6cb1d539b40961667929123635210aa8343324d6140363750873115748223682773ac530a4622d612044935053a4b27cd532d324ac4846c262234c5340316279649260b644b15392a2 (by decide) (by decide +kernel))
                  (checkedLeaf 492870720 256 0x1d62c7602a747540561a354363657db43749366760476661542138297843d4604827374526543b172353e50a57a4686a126525b232b348c532414a0aa0a529712443673b535503724643613152a8528336c935868585052889044333103cda150a1c4e32466453172b84513b7972062425c657bba5b89645a0806336744248b5 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 494967872 256 0x722524761a1943033385676683221524d23c6885573b2266d6b523364856655902367333373571240573a5475d5ba544a29851cb39dbd75b198250444856a4a06007152269a0b9858320584b2622438b3c72145413d56351276305330625645477885b7356430361959633253266f14143672083c2145332960455a77b149d07 (by decide) (by decide +kernel))
                  (checkedLeaf 497065024 256 0x635877533456a63368e46043a370302b4206352804606b55804075322d92a3210565527b235799051e83474c322168be3167b346869a13a3bc0963923c5642c316a63685341a85606302b582496283032607237704621c3712251654672597a0167654162162466b36d546c88470a42084da8590822862dd244dd48549a4b333 (by decide) (by decide +kernel))))))))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem part1 : Covers 499162176 1000119360 :=
  (covers_join
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 499162176 256 0x60355d5462563b39545694b71b5833b126b46663845436332555235305705716da52c5bcc83057258307040097501272220b8c898686a23b746603737785132022b34176bc077254b74574871b47635b1328b126140d197d378855469a9686876634344a54714758a949233778b89a639272375646232391b2435252972476c3 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 501259328 256 0xb95b574d52829234353935433a870400b393967478649ac11a85444306330264073abcb566e941855b937d03aa9393541a72624787a614b4d3622797e1d534778655573723b89bd893135325733c44413b1d42708b99278a7027137141b8a85e10119d103293213a253663477977710cb3354913967623849429884614b4188b (by decide) (by decide +kernel))
                  (checkedLeaf 503356480 256 0x7772146b605056654754256d72885223b37323b5b296b43b1bd9212384b58b7592988c5020351473e251b322003558a4db4883748169865416890967328b51544c5475a2c3842690e55537330215786761a25374240140500145347a763593e906a47c343b1643d20677b349bb4cd6463833753733813145420167134355224a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 505453632 256 0xe24732322678543b74924150c713ab224530382021484b7a963908368a500761850515634558942ba372b817a6b1124b394650e55321022394661496152711d0413837710a72635a46548805577068d4c6d5b5d2b82a5d2b0d010a09d35428aa04876683255c3b4284756726580c1842025b77455536b34b43242e7576762151 (by decide) (by decide +kernel))
                  (checkedLeaf 507550784 256 0x12012538c54421b231630b3a23783657933a46641b022db0015533a452677697bd2b43822d7251235e63c0e2a464639604cb57a27b6b4604b37a2330aa366824244749063615a012751054386227450e184b47138845392235363187a781386a4637d7b826389739526160677c293118884529b984337570523092753a732731 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 509647936 256 0xa8dae46804e73323544a4720257cb4d32a75c13321153ca6412814d2845121c0d65249050059e4630a3851b2204625b36958632428951740847037319601730436a0b47a430654da25b645532696145545214817381605613548485317014d568006646470366647725404b396274ab7232083bc0536a73a990302a645846364 (by decide) (by decide +kernel))
                  (checkedLeaf 511745088 256 0x1526952829889082749064a40e3381156888c49034761549335814a806e6396904a4b3d63341812946908bc225c35d312464007926935657594b0862453216199b5a42140a4952b30687583563432540654009565c770cc84ea0d317275d45719486d33c5a4d613a593866d9764276ab772462395230ea504412477634546639 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (checkedLeaf 513842240 256 0x39b31a96416b4b339646c119430b2044735798335098898557a785a085ba236b4d2257a40b6d283392242913550b056851345243534d75560826524c4413153531044045145373665424747897248d4161382c41239648a48b322465671662c25b5637454a6d33b5d385dc55042354b3532a3940a656cd2735a98433d444bd6d (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 515939392 256 0x13a66502667a86a64534a148834093873335561662156b33687a40384975a13a50b33ac706437b328208035153586cb545b334a4f985d4b457a397079442276ad8b43802003e668323b4414465cc61522d6520567217d897a65367253292603230942561637a58217c3571075b723416553ba32b3747835a2c735d1713b76742 (by decide) (by decide +kernel))
                  (checkedLeaf 518036544 256 0x2528469041b76630286c5d64d527686955b6a728221c58b363250a2523153d4697222242000251384440124484771466936aa628b65c809202122865514bec2461507ab753a4bca14178532ab8736e759847437020f38142c62110cb2865d5954e9393791297245626c94ab45806528db72a7b65823132d54d3c5967668389b6 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 520133696 256 0x036481522d65b22055240306b88454581316c57755045bb585424235353741824676ac1944225184b5622a4391154bc3627881211b4a4255a217812da35423363448547a984244d1672bad64d493b13253468343d041345720662b255a41764312d881331a4a90b357722460404a22c0367d3c50136646164055746b6442b053 (by decide) (by decide +kernel))
                  (checkedLeaf 522230848 256 0x3589db3e536582448107725403b4415416c622a64cb31415bc30d3173b20c2e439639731018367d1491ba75522a743258112b5083c0412d5242b352b6555b286b959793317510580b4364037524356448969719119540643060abacb46442945046773078318606270596236d31809043c27e36954b23c5105410bb3d2306360 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 524328000 256 0x0137754c82c145b3835871b40b0b6b20597273b44792104433d30671b641445815954b7044423325073a437435312f307547b0265524b2026893633d1158b3689741b612300756207c2d443675199d18403b458404d67b72443a3924a34721456ad2c48564b5c426253a3971de7a1164304cb7ea2c6ba7957506667c945586ba (by decide) (by decide +kernel))
                  (checkedLeaf 526425152 256 0x04f6b63f4958271227740765306631446514b235125560623b827261197983c0505373735411a25d7823b4341596655644745615b91037784cd72442a919336431651a5123207348dab545934272653294a05585385e5406112654544679d6a3a0190347683a61b66252024590233072472a9324524e585605262645944ac0b4 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 528522304 256 0x1655cbc474428615788e164263222726451b94615be5c270dd06585232621354a51546771203696466427395796b144b2a459d44314494643727972c29154134025b2928428667650682659470664480a235b3871517333a813d34b3d64a4095434872275442688a921156238456a332bd63715ab9c014646925265364113851 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 530619456 256 0x141dd0b24c5b5dba965403c83a0468483b703a55c923857b4b407394cb415036360815946246b65749a1bb54c2b41e24d4188b439348407a03c745456440672626b646055685556abd11234653446c43d47985537303a355117c5525330627031806a13240c430a8b619605c45043d2c90d42426ac410b7b521730634484a656 (by decide) (by decide +kernel))
                  (checkedLeaf 532716608 256 0x063459a5d16a4b2b3671312744055460a4c544775149483660061275b5c2b347733664336326122362c50346519b04324420544995355240595555545474b208781271aa4856e8644b5b628228318714524ce6a88845b0891757915d995f09277501338554745668307a654b6238b73d236251641da75125348500586b244213 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 534813760 256 0x8c377413921757633734369553882cae485a133544073735b7106b7972323704730d1c1279b09604435a74b421a3b2b74bc223758241103274c36c8471405444a09c9599518172837cb2147548338a69341757b26054606265b7a660a4616b12052953053221a1453525a45499355605320657422624b6261b6995494931926a (by decide) (by decide +kernel))
                  (checkedLeaf 536910912 256 0x5335748301c0020296bc335785b158c2352c38583d2776674842a554358003d58e76756d6684d00706344353c7313666085fe833b23594556443521377be61ab2b7724796665520340b7e581937280025860350256d49b4177651448276413e479da325a80513674329f45a52374c1bcb9873057011141a564e87a491747295c (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 539008064 256 0x907be351b930cbb449383006d44624bd21725462199b0785724393c68685c33321533c79a5c881190635794c6f737563359b1b8437602830402871d3b7d814795560684542b73ad019440a23013125ba312109353a98b61782104891555834c1da214563c5354c1223813547169a632b93248346817051c597038c54052b3464 (by decide) (by decide +kernel))
                  (checkedLeaf 541105216 256 0x557836c7683864053547b0373bd1d7ca235b976125a477184b9547774630492d53109475737165c5665690b49327371b08b75739739a778422a021c3c463585556d4965b54d67b5077472757951583bc456402233358351785012570b4470816693322531694542a95e6532342822c545357021216661210d35373b193730491 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 543202368 256 0x7b43c935442d2466558b446e53594310553770849482b4b71d262530bb23342c42724ba94925a53455545747768a74756777162b239156710659b3028241733063050164b51562342424613120977790b47a62757906a8738b656a58b452836c432155153c97697a22663464c227642523646114451447051233807d11290377 (by decide) (by decide +kernel))
                  (checkedLeaf 545299520 256 0x656908d9ba4404a4945200b415382453d1470196d6a9425045991831676053b15a43b02584024d271152b3999b73d81310734763703851b13095665077509275313238512a35b7133c11c53a021350649d69665627c18355a65446799473c5957626c7860615b2375914506b4289b1332a708c22939fc4463105755d75647238 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 547396672 256 0x971268496523954404905a303d25533e67b214c23223abfc773252c021c62672746b1637114b3435497b7c44267584a368c276c622b243749536476837548856055410502776031463124093a26b771425375a5575004d43a374c5294832120460226245317526294674f6324abb22028ad18ee42513022a4e3b22331e22855d (by decide) (by decide +kernel))
                  (checkedLeaf 549493824 256 0x767a63b594703194716204d151d71483526262657722a97b6458547b834d58079332523a5abc432333731105152828831486b2687c105e8631573935a31744d73a1da861c255c86525380b1186737336d55226873244232647795563455323b088173640048873a416511564b3445724154544448261861190663a5770578826 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 551590976 256 0x11104a20333872541282772b11251c70b6a6153b4b041460512440154a356562d4581163b3a3b466346353706a867d7142634a045245095602c3323468449202d75206677d742070b21e346b34e5254b5541158644e5b812ab279001d05ab1766349656322322a5765733144619e1f74d7674515134840321c73824559584b28 (by decide) (by decide +kernel))
                  (checkedLeaf 553688128 256 0x54565b6306567e341a652005227d15049421b253d37c1492333b205b65d457241d011da1991287627329202390b547486a5951aaa8363564ac76516a65686854260824a700986537590a34229954c54a197a2a31d5aa84353153b0a5b48853684356476b311b8c52029b0330742367556620823351c8124c93454d1740a4ab50 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 555785280 256 0x619a18d8b5aa2c6867095d656c43654b0365223b4a44179bb46336224139b2001622326580025595858586615367347875b45670367235854583568425a503703256784b3398a64641326442c438304a58485b32925226459190a9877b53b746a504c2145342076822973818206a29632c8633a7428146136310766210528232 (by decide) (by decide +kernel))
                  (checkedLeaf 557882432 256 0x278903654c915b6b8b914065352334c619a35155828698b355976c58c4277ca47216db1982a60554560136853b046b03262936c0c442401259b34c87796a2c1634c7258032179754141ba22053084731524639cc376a4b2765523b9b52764646d42c7581e7936437552964184984649106b2213587394680901374046d30b778 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 559979584 256 0x635632775561a0459370326c41587c3233618d3323c68546734984095b33423727414891741051c3b17276794877043547796b914737d019542428c83863513512b29c38944044442e7023735457854bc9c6b963b9a18a05547478665233a1982440913575144415ca986b2749eb3742523516255559275531a2400b35161274 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 562076736 256 0x33127386b376c46185c16b532c61a1b685629202883434435461c533457736256601302314c5394a8a8429d28501264542635373512c0a6d867643b71c27a66387276861316915821d20070d4874953b350933790525c120d067242335839336cac8965d0593405dac9440425303c25b2745cb436718d96325187836c6260d9c (by decide) (by decide +kernel))
                  (checkedLeaf 564173888 256 0xa44672a437654d735578154383426265c5a51623b5b231d0046fc236d5234026334b45895f39b68c23b613b410bb604b623b366193160a3b8935b87b5757bd0555292a44d3cb821508362711c346b10a6503893534519821c1a365153536407556770c77542a12ca993752d0e375983323a331141412741529217a13ba82bc07 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 566271040 256 0x70339d47a5ab64342188a560098c4071255584f66531353024234b025633531545a468d1154457772b136518127750402014747a5065421a34b801844753d08dd8306c41364773d6117240242e784c9a97582726336828b14408d65d44e3486a1348e6a6341c16c46187b7445743332166625c13963c42061a84a15bd3253b02 (by decide) (by decide +kernel))
                  (checkedLeaf 568368192 256 0x6ac48215d5335446330f04183247d753c208b24b674078587633326660a32c36ca195e5979d40742151321a239211497216595b15604c6225bb1102587a0337634996ba25ca56784a4a6153a7432b0483334267575896254324a364565439855ad5734a152a2a027183d404b251ad6b97ba44ba04b436289473c15469744c424 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 570465344 256 0x34b59745876a9d635483861b7238b445c368949319368442b5440e17581344556475ca5360a2c974755303ab38437062359264925564030241854043c55437e38234b34791758653322b24c2824954602b0b44ab4616a50a264052706563b4546730869c236255161363c34456c16821712b294d174465563604243263576839 (by decide) (by decide +kernel))
                  (checkedLeaf 572562496 256 0x361594597734b3c32b36814a022a76b6133b51cd763b18377bc68b7b06865b18466202537569c272d10744455a1074701306335c276a304717d139820a9b43746614996a70374448624846a357c8673a43234853145b8b3b9453abc5952482bb0b3171333426c216e63c7c24840695665955b4c44d380327b4d77b85a24467d4 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 574659648 256 0x3b6c64824433b691a3807b03310541255c26446855543806bb0343915b2e3b449543514a24c97245d8665814267717804536667444d1081aa564616a653736033356a4218a65317835833274480295eb695463e650358256436175cda925444545d07b9a0a28557c78162942051257830253b7a0325306053537531527213636 (by decide) (by decide +kernel))
                  (checkedLeaf 576756800 256 0xa4282691c34482b5659ab376a2324136054c3333543665204316d2185465b3c35388d508456de3ba77622037504923b4207b19201b948067431424a6023240156b03336722a71044424da1736311433613866bc46632524079b01975102a282166212c0310234c828a766ab312544274769c61672d485b7434b4615735d73416 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 578853952 256 0x4b503497557651132120319415cd876ad37830294143a646a4244712da2571524b87427334b15842312d7256c0d34702a636374964ba562145b39c45948455d564b9607413c6761d9a1294bf0851b52613a199dd2c37515a4b430538147a727314a5b4c00277381747784261210792043bcd28710c56664626473c1909b84877 (by decide) (by decide +kernel))
                  (checkedLeaf 580951104 256 0x7443800b46922595a431454296550215849296450346022355933d73478345441598779ed3b072b31438350338052a180cc962972743236b441604a4626541b870493c126042472038820de4964001e3597324a79d20664336241748c3480624559709555d5646409842d7643166817642ce8002266ba3632047bc11420a6620 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 583048256 256 0x6856ab36c5c3b42a929a165696b717636d45123681cca13b272255326950d1b646566632734221c179776776d039b7243623416889768199153509156625463010d44edb6b31a38941217627d27e3115a3584421b84b5333706b052714390349967ca44525718325198352155a348462cd7c44344046c746b96164a664e6b942 (by decide) (by decide +kernel))
                  (checkedLeaf 585145408 256 0x64274462471432b8973d50929997cb0744334d12555674135704a5c7c7076452314018688246966813440757525862767a0de7985623431e9881862574450376225b530348e362494a7b1837b431a41c355072821317ba452c7505e3665344a74e6478309435273843d94051b74066d25413c144955b24483a124b8cc1a73591 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 587242560 256 0x31119741271c86882622362cca6135182433c02d54237085443881b7833356384521641172a36d3b245411322138584684794331049323235297d526b55844dd0024233761746954dc44441a3d57284640305723243216233424542547b58959256c193c235203e57c3325358441bb5c8035a031b03466937708352147275744 (by decide) (by decide +kernel))
                  (checkedLeaf 589339712 256 0x100284883741966686b915461473395d343a46257537d5257808297659122669385581106473ca3175d8126b048630533408bc31b260773915695343e0824498841b014b4303436628435565653a55016b6647c26716697344b2b2b0b7979057a32657a4334038b6270a088e413593a4ca9132744b32b2c6b95573825b9c5117 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 591436864 256 0x106b27615b6652a6654744414c132040bb2d0566565b645481332694a4935229726699619764586916706166422a2c2d745232104b457470417405381773620854853776458584323a6186b154345b10455e9c4665c99494733200221a1730855634016c25546b47a61672356247b647539423b89580a68358916c30d23e4c4d (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 593534016 256 0x2324977b31275601c005636356835dd954583239330b4245c269e7515549157135d7433945649115705d56c4a4979402b4747224aa38720403253865b83608642a732039c2111394277811349727803823539e76977afc0331714384223a212823673538a58412449664225744105654509334135895466a265a255464b54b12 (by decide) (by decide +kernel))
                  (checkedLeaf 595631168 256 0x3836a26670286840018763353694284932401d2493d523246e9a41127331aa1235312e056407671142520777b916985830317281785d50e63357417a541304710783163e41b33530725947a5ad330534335c6301749c614b76123b79d9672555d474643353513c42d3d5792dfd3845662762478a96113906698044bb1a361605 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 597728320 256 0x566b02795b8132ca039d222a1951ab5050856141718346287232659238ba3084b086053975256750b3b05934e5062663254560232467c92d7452697c465854c046a11530e355265463345318473502066467566a25970c0235930d263b67b9482347123827ab556450510c946952434d9c3233216b041685c07883bf2487b5d8 (by decide) (by decide +kernel))
                  (checkedLeaf 599825472 256 0x9016d23a623734741b559b373612595564064c41bad37663348427b53b43b606d31b953c4176544b13884529c362257b80064302485a76555b833550742b142855d30222563083423d54c62254a9a270594a324b276117682434920564419131396584318050f434b4542d7860569625da338543b323563c64e46500b2548455 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 601922624 256 0xc7b110ab472753579a213952954395453549777547268896c0a5431b7b66a55750628bca44134341060005255280969a0a294274d59457b75785771bc193279023cc4d4a2749b353a9a274801b432b3804a42a32341c568597681789a15503b4786768827a6644557c2962916b97844233c192512757705448074451971a9d35 (by decide) (by decide +kernel))
                  (checkedLeaf 604019776 256 0x0a5726432b9d43967b167754448346556d444a32a608198345a04352a0442e64282428a6b208a264750a683860d4e513682203b95b9c866784a31d87142549247578601564564932984c824346573a43b52d4d72444444316573c833410743353242dd332aa53b8368240646647178ec9a234a1365558d636148651b2393324b (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 606116928 256 0x941563578f58650b3295356b8c6c0508720482495007995a945650d427b743695672a749305375864257632633b3626533b4b47497c27b67695291b3496c35383544547785305d45665b0b74374221d030626c78347a24182664575480881734935d3813e3435132440a9f3453c586074864435097ea3406100b6416d0731d31 (by decide) (by decide +kernel))
                  (checkedLeaf 608214080 256 0x543843b755456e75b29468a37893568a236427912b65925aa8b4b55702455b064047b26c129b6b3453781671331a6b8b3c42a8554b8349dd327437a3854726632c0d0074193b8a9a83671e43796753b788731433393b95327b305dd67746b2444a327752c927142da34304455434086485356a7798c523134013441550408944 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 610311232 256 0x40b5a585b7186923458c43646216645623b4e4407b7293bb264265d424a8c43962c55860db1613876a7740259313062145ba8421633628466241900267a1065bb64529456e58686a2759765d49badc9649c105537961397a332765586718668457234816634042324b62236346c25018773d53272270899842423e8317380460 (by decide) (by decide +kernel))
                  (checkedLeaf 612408384 256 0x2384822858bc2135a48b2339b061606902711593623b79448565e324087a2205223323591811938a8b68636233a70a2554486d0955cc706a406324369352b176320355b66122114812720bd8331547227af832a9832373460252ab7418566c42823cb48725327435258995b41241ca29847a52c38c315432480782995127b5b5 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 614505536 256 0x286396248283a35954147a64606bb14e54c7264422bc2ba3435b4063517576136b674663cbdbf920075692913016923346c52d818b3878652b2116515e5b3293758517846367021b4237d9a565a54b94a334c55cb63442868078059847a2274445513a28564237c62474570553645554134943c86d22c47248b3b2c3b0bb2d14 (by decide) (by decide +kernel))
                  (checkedLeaf 616602688 256 0x071a223254337519944616b423c71b5383207630945a465087946680498144ba58324652755c75265438574663a3174b835765d6482b4244dd861356352201d8200136247a34d7456713870522821414138a97c377946502043433d05833a044351144842545863470c316c3b70475597409a7243141b234ed866b6926225754 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 618699840 256 0x9243a38493488402524116825ab6b8431317203b105359b52d245a2157006622b242230240c0552347cd326835b525c760ae44b8602b9c03540866cd8875a2412a334084300671b12c47c80669613639a260432bb78dc4140b374447a73037a8cbc2d3b9842894cc10b65b6696cc173b04883d01213638b65b554413074ca338 (by decide) (by decide +kernel))
                  (checkedLeaf 620796992 256 0x633340341c6773209b2334246981ae3786130164c02886464666574545051b63339172a31241584495a14193611809600733657a37265d69485508b1495455d4585cb761433437415dd6b935826c03c97352073404272db224562b647460d9236431489247c4298507463340d86b5142870540b24dd1be28631162627ee60204 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 622894144 256 0x04650a3b5663780232cb2c2a691dc9667156de55521803533338b6465a4618091348b26414442541cc395b27274b1731459b673277a7528369278329b2c45b68405448277a19360ab425abc034527242425226853a2259dd87264c85733244054c574767387354518b404953335507694250bd50442b58440361119571380713 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 624991296 256 0x472985354374d4b93553b654a5579b2544577a338221222692d326365e744da64a250219482811527983a3391357be4850431736952e354b537140006c42588c755eb65654625416d5b723217c264b021656935b499232c564720b3b97a003393b099a93785a21623b968a563b4ca4402814bb9bb539742321b354a44483a102 (by decide) (by decide +kernel))
                  (checkedLeaf 627088448 256 0x52902356504472b0d0404f7b236bc354a835583341bb48868974755c8303732814826432d2a32346688977065406b391a8657b0694c52b255446850876b233751293512c83946d722b814703a221511193b48843233294347114438897894797168b73b7711b954309485477667455042865c52056b3b563722544705ba50350 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 629185600 256 0x5dc11330183b322ab93423932348735672360cb766612435235443395a67436a69a083394571537a14393744a624360a55d651a8378a5c257c50c31cdcc34492b48a61a588802693470053887023b3ca25077984454945373368922b71859368636136465d3b7883c96572251d33273c7541652a7b08b7767734916853773989 (by decide) (by decide +kernel))
                  (checkedLeaf 631282752 256 0x86476d472a1d398076727723a741064022ab13293155bd47572131502313534b9249bc431559738039830553285838352c35c842848c45863597538b582341e4125710430da6c564055622a2a034a26416ba0978680cac194933b384d808a8b7805663941806e00756803571d187831bc19285395b736b47746957879824258c (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 633379904 256 0x61533b8016c425517042603654741c4206591236641132576347613301577251629a75051676c1372467368057247c5040693634052564216081176633001372a210a6c15520944a1352547dbd59b54b25625067512057b7358581ea6b73166667653c87211866536187c76a3ca42e82b2441484860243652e766983338d8423 (by decide) (by decide +kernel))
                  (checkedLeaf 635477056 256 0xa3bb49422350554031655115a241a6597563104853767e52326560363578971671d677243c9041c0587b22a712c985555534b4b2158675090cb65852b717368763b1353700475551b5c04d645374348423a4235a64125401182b1705224861b770531a3116840354433297ba945a235346602c5034756453047b0747167bf215 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 637574208 256 0x3601d44b04950b16b77808338387171682170187338b244363583673d30331334b6b237641aa672c73467b256b7322353853145a454a467211013560e0694635442450557253145255331606491bea277474b5b169c22e92ab9a56345922c735a1475567145488460a470034235759594383662e473537484674b42b46901c46 (by decide) (by decide +kernel))
                  (checkedLeaf 639671360 256 0x7264b244a1947e4812c952132b24888c6ab75954497888119c6a714472a4d020497e128477943998524520b6081b2356c62171c0c7a2c44214977dbc48e53521405044c74c80c762703680607a75b15a530b10144761c383de6d5b109026371754b5ab765557644633d4136463d38074355626d0695522526a0856708628d0a0 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 641768512 256 0x5578ceb247ab62c87744358404660b2259535254ba231586bb92e48a5b4392645d49050b344058308727941393b777ca55335114cbd7715673667d787364bb9447aa54113334891095959bb677884bb140784d59427d453472a8615263ba355430373b4ab405469105c442253592a8485a628c4552b05aa062e614a4488792db (by decide) (by decide +kernel))
                  (checkedLeaf 643865664 256 0xa613259cdbe26373665e055bd989491368ac37685244395b5d1541451a210cb8bd62460bb6b15db8242553432863028c62331235b362015533ab11532b0173ba2b68b66872038386450249b53658759416036208303a9b488757d688a50b82851d2984b9a22b3d663877e4bc5b012a646787cbd086a77600033b6b35063103b0 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 645962816 256 0x5c430c5b3842104453578301e1747b67270763473d461611b9075315730123a6149c5a17b543457396967a8854948747a08047287b43c45b36a54a68a4c9b600727e6a7260318268366a57763166c45b7006b4548c843452a24597b4b308b782290309021830226242c54658aa497c318eab56313b20bc65db591216b02568c6 (by decide) (by decide +kernel))
                  (checkedLeaf 648059968 256 0x2992863466605b625712a2b70409594269132ad5a374d06d5451576b6444b4b2441005446d5609136f7122482306d1e4d666332271536203d55a7d203b434d0533536a5504966665656ab1154231886394d3235544cc132646b45b442937726464d65bd12623b865571a6662771646386a244856516853c5443459394745b424 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 650157120 256 0x682a2256b474a152c66812783c4ba41044b3d14a1b5d24b2438464b6147b004332392915857b4d37545c0642a20008657b72548a653c513c3d444554c5328018064b1059061496850672c26a07b8a507048755453333865564b7a1345435144b685138244d533775481145967462cd64343562f557a68554724144e439531203 (by decide) (by decide +kernel))
                  (checkedLeaf 652254272 256 0xc9a41924a8979548a410517428023971d727516363846c9885873c8a3506429c56058647c5446322322a8c8544632c17417e2a230454711611e34868695534a049537125c62533b36b35571443c7b92d82646201a4835314723d94f53286204163e75729b8074148b444511b635731d42844807744445889506250153d535678 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 654351424 256 0x39736c82055d1b03428ac07955738509b6b83551a7043918643415d5000b3605582336a012755036438653513b77b5a586845324b370b775bba47a58652472363a784c75398270b532940151d7545d86b5144636434373c206c22324a841311c415126da23d7684b533885572b469a519a5b06a1d680bb457b025a61cbb47373 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 656448576 256 0x224520c3d72277345012923c0262a203485639c56234545402672046c048572b733135245a3d563359621eca9321b157d2ba4e560ac628b5a9c43535524143d639903250326d2e3612235713976354d26351a4d55b571a67198b4344228773a3a54636643156a95222463548336065106372c9c37d90786cd895696896515043 (by decide) (by decide +kernel))
                  (checkedLeaf 658545728 256 0x271354a550840226c682b367b376bc085b2c413545631462935032b45d80a162223b04942a235017444216115d6584bb1a9372a687c424682052a2944745b2335263140176869463465337b63983b6286175819d307a51252a86575b721707ea2615a9c245c42c364814037863895405b53b54d38773b7782832d50d725554b1 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 660642880 256 0x86579173816657547565917536308d6a61b091639cc89c332242571c842710547b412875031578515625d50399612644829a8212b8117b3606385806d6855b6722c698424646145982a185b56783a144575a679713413287335263283661b86b4676458756639b746205425914d908334b5b66b79e2d44073a7c7486068142b5 (by decide) (by decide +kernel))
                  (checkedLeaf 662740032 256 0x0a7550626957651b6b360b4151b6521555544765dc140d6e0a5518b58526b43163404276508b4542765dd752c48c666bc34b3a169c8b433342706b17d419b2037629cb162cda66359674664623544451b752544622be57653b400441281647347a3514350b68274a45ac3529765452738654b40343e94813a585b5b191284b55 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 664837184 256 0x54684a3555022917479754052ca6174324323713769e78969482d50665581392b17744723cc68547b435557a495164327183250702c0774c50667c5785bb444a1298377227bb25c5b35a2425728525545213639a35543264700a5924712870e527b8422c650259354837121677273318cb4158348d88ca42565064362720506a (by decide) (by decide +kernel))
                  (checkedLeaf 666934336 256 0x92013ab7770431626432109052b1c132a45b1d5a455bb105182a2134172335508365343d7556b1752789700bc231b624c6467322a1014054204b7541c32d5682433434b7666c8951692477a7647d356584662e46843d471b9348c122d54676021912bb221654b50624397323041dc54396b1626b4445075606a6739b66055432 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 669031488 256 0x1b3886774329a6755132472371c53063255234947842199526462c8d2a55dd933246255274737d2318731855a07b354042752c4237643c23210b054663a2d546e68b407264c84028b91d7311941bb742243076bb74b77d22ac45660234281a23a46568445563d8932821311534b5b4455625546d52a24062753b53766c332626 (by decide) (by decide +kernel))
                  (checkedLeaf 671128640 256 0x02a6587517386021282367515047035395134c66d5493644790352448a3c64573a923932678b72b21740430dc3117016b65898c6354e146579377658a00164b54814a5b515bb3d33402b51385083a75d561575070cba645636e231b74881852747bc741417a5444534e7654a94391a731212969715111c060b4d6ac4cd025431 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 673225792 256 0x7b123610bc3c925641725161a474e575551b6125b66b14141a79e10535b414461a34a863439562248992c36108b689b54a83b90961b64db3425653664025946144837563b2c51480e972b7516542958771d61cb44345668386b539b12b4749a6d461207155810996a3a657b5063d4365b4657858536155378013134b07383780 (by decide) (by decide +kernel))
                  (checkedLeaf 675322944 256 0xa7437565576bda324678a131b430c343820055b36a4203221c1911335548307aa9e423853c3a27565346641229315517c88320b4c2459298623719c5063b9c0b593254436318265791613b012d345335a9037e248b5914717644608635990cb73a4b606314874b966368d7299456950591492653275b58383a55492739606945 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 677420096 256 0x6114b6774465a650a673363dd3346b39d31121a24a8607755d42274c42917194dac28602a80179b49242534d566b461d28595cb316650a35129b2a556947a5094438271369339294053c6755804a3e64d5c693735363311316e654a2709a250447346410a67a673a006319a56641b43b4a97e618e37b2a12162268387640837c (by decide) (by decide +kernel))
                  (checkedLeaf 679517248 256 0x93410696b65d322530067512a228955b89b44c73e76658b75a5a5a991e5647260915bca26b97a4141815330439523378281d317c9582644590246c85442767a644774938b47b77133854c4a5641557628a4323a383656605a776275607d47462882c165b37933a225534297204434b43467e3237c43164522aa3651635a02433 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 681614400 256 0x65b0361c10747543750881b45436c3b097333c49013355a6271218275374669a745243535a7525375b17d06650874034352514353f76061402c2442447d1544521d935157543573484274800157144b840114a4375210ab06365134152e56146b3205225571237663bc5502cb1282d744d61d3a35c174371181b124222c57b30 (by decide) (by decide +kernel))
                  (checkedLeaf 683711552 256 0x2cba7b1ba913171594022256d03441589a6156464553a640c139018d261bb7065a3161c4c22a246246b90677386853540063021334ac349d75436c3523b43641453511c3351a254a8b2634a0635403900807822c31b342a1449d1c576855da8144452b34937581944442ab5455023442d11b1714552772752576411b0976d526 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 685808704 256 0x3c3697e36256b406d6136080447157b3093657435045d5c8b1a674cb4353010315593153745344c3481934b3490e525b24860581ba47504217578849364404d450a036a285250637872a408a2562d895660609555c3670425970ccb35401356031729d83667034714944231c2a130712748963b42511365c8854701544512b71 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 687905856 256 0x259376467412540b6551653a5a5423b424655eb084a1453130992335e19b4b746b7c1443665595b7638645903035e3a123192b30a7641a386354414f803663c50842372ae873970755755b2b37168d32c52876112536480b65635435a4007b760b8788032884754b1252ad691387070735b234265112c28551223a02736b1537 (by decide) (by decide +kernel))
                  (checkedLeaf 690003008 256 0x95845aabb42b3463897929d2606133287789336804414566bd4474725636b71dd5c8a348b679847465124dd44833d36942b06155b751534a2386894116c25537561da5a356637d515cc48a824455547015433912436425b3346442b36824253d537b2657b027c8505502071b35957854b123089862861c664825398616060563 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 692100160 256 0x427525217d14314066777c5b50e751248a526bb6892b5182774953b15b99537473902333d2329d25b03483e45067232bb957932387c316c8434d9cdd396555454542a44797545451a150242b0b2351a2a362d76461b66842197495ca5983281151316d77d2a997b8ab86227658524311269a46533663347461708ac316615456 (by decide) (by decide +kernel))
                  (checkedLeaf 694197312 256 0x68163421614b743967668d23041524b4783937120e39a3971c7872645525633c854685637a03a5375a4a2182767b588314532388fb312045c810537b541035a34b669ac88b8b90455444d4004535327775339aac5b65b55375413b798b4a575831324364411242316535604590a00863352523c5112d0c362a40658432654155 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 696294464 256 0x247377832ba2d4935430b1415d3f4370cdab526ab6436716960317a23039160c370316a364434894986b47ab5a862647e58582c3cb760a4338435539ad4b493d47060b65038436a2292573234250150b9511b234a21a510cd7bc423b33b026733cd6a460140311412c344124547d276683481458b2b137755b10b1a25161c474 (by decide) (by decide +kernel))
                  (checkedLeaf 698391616 256 0xa5390597135544676a3484465d838c52547b734653403568a9215b6d368443bd3004488265b1715748015532e7344459c4d4627d344a3b8e3e9304b7325042705146b2499620650159c464459913a5322536138340b35765423405840a9b14306b28522a0a545574d1111a4051606527c6b76b32b68332bb7366a18505db4087 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 700488768 256 0x9740617398d43357ad3b755574033325023474631bb8511b2a425a44d247bb5c0570a2640ed2a7bb64941374762413242805720414523604105127465223323499746d23b22790177841705c21c44536532d9bca16c30d416b85561553346b495b47b282112357426747426618c62b82b55630b4604442652852270301353773 (by decide) (by decide +kernel))
                  (checkedLeaf 702585920 256 0xb657165b1db77833b8755943311ba385282375ba907680832645a4554ba0ae3980aa14c46944b07339cb871796734051313276165b56c2c324153444579a3450cd38b31575b1226db4280717521671d95a62a9668c443836a052633637183bb12c13a74846109a353277428003c052358d671031405636b74c224434b1b44047 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 704683072 256 0x676a44426277357b4721238d216114434595284664974416be793441c492162582768b4c17264545cf86cb29d6378b5b535448d11c6c31140053502890185403a6d2bb43b36077a53d6473761541a6da2774572559e6014536863238362bb40b52325742478b29668116a770272c4b5dc61223536cd632160b670b0431079547 (by decide) (by decide +kernel))
                  (checkedLeaf 706780224 256 0x098124b016254564653475539157277467876245bbd097580116364324ba4190447275332b030c284925b404272825993645442b325396dc34b18c3038034234cd18378b406b2736570616248bb938b31dc7784864c923875687250672d95570137935d3a82778922b6b33356b6464b5535885803956684457b51b5235865b2b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 708877376 256 0xcb8974455522c9b148732d54bd0a4802865364c0970481c3d024ea39b3443b59cbb92318133824b6683593864ad6401131669855097667445c9d48c646c384325364694bb414820a835ca01664ab3210645452364cb4b5d62c373166572b68c84dd11814b146cd2e8432486c04323564662620853d4a8cd882d83742424d20bc (by decide) (by decide +kernel))
                  (checkedLeaf 710974528 256 0x624946aa365674ca921bc5046843705a4614876348b0602cc1823683550bb76404b06260701d49b30322a31c288377726cc6042634ea0525433ba8805952654b02db656374021a4646717569a5147a5c295b40835452a054735643034bb6d68b5645499162776633539d575c86362823792cbb625b2420302484d7415e6d21e6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 713071680 256 0x40126535826c646c407390a0c305b46675853254c7139537b711249627948823137635b46b3b168574905d29631424d62830b451402525a4f49835b664624854565201d55b836621556425dc175d03479c084444a86a884642c222641fc51eda72aa383425c2338391642362426b2749e9421716742722c54e49855435a672a2 (by decide) (by decide +kernel))
                  (checkedLeaf 715168832 256 0x0068647274293379459704336c802247a6614b318d549a5762159562852b638b6a05a35ad8346467c59b187a736023ba8182723c54508868c1366628433504a90316376356b4bc42861257bc59b117b50739c2371a8d0194a2a753254b73619468904154a775c41266472526432254e4873d82bd639b84b7d211b1b034046645 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 717265984 256 0x33512c8a514666647c036c05ca8033664590579124606043517675739141319436a7023215320393e635633627226344751810286b373248a68074789e09bb124c2670213638370d26c42034584b110853374112c663414379623976667e3953c3d5655635c524c109331822471d94a4c3648406b506371b6c55311214565776 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 719363136 256 0x1a515767620644851a3183740643b05433890a8c65435b0122793356bd4341440719d81049279854788890447961ca366033d88112167ad262f38602a6038a7a632242c77795320125772842995c121204e27660d5aa545857532ba182433313305248c26860c4843b9766b749776b15935ab3b2138e676e25a241a360766663 (by decide) (by decide +kernel))
                  (checkedLeaf 721460288 256 0x414317378761c4b3578435c53c671bb54216903453539d586e829c0165132b6543647d181d632ad430b2b5486234043663e191662d05b312235486715d752a2356d69325547618d6720405736a165154b195256688bb6c654b611054c983a634d1c31452a2326a465a55e4163a2c2668a63253b445153a3e8366d8a746325682 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 723557440 256 0xb77913486422305d240662c6424b16842c073275643a0b7894985975240711c52102c9c0447aa7478b63c80c616b33c70743b0a71232b741355c497e9b783c18355285718bbb22a44362b2544292914b725a3937433c7700673576448785e3753222568ea8434064a68831a24061051b61415121484783b534825d622b3d9454 (by decide) (by decide +kernel))
                  (checkedLeaf 725654592 256 0x2b26445337d544835890b6b5d8a5913d6424460745008d86067c34625145376253300122b832d520b23c96871448a27366313552582a96a3381b6841069bc5355233be541648901977aa5872b71043773656444a256a068c02b3b0a5c7666a35555061924512bc1306922428d4a0a19a245731a95314a65875b4723650b41c72 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 727751744 256 0x59812703142963222448336030862c7025a8535b3654c016453c44ba6358442c296143677251e5c6135a72416b2a1088358d1a9b2b8237a272a573e3065b8166243716a2b840b2bd73376108d6b3a5662420248736341ddb853ea1162ad2984d22a535d42896226342a6636a96705b33434685313a715763e88521b160499258 (by decide) (by decide +kernel))
                  (checkedLeaf 729848896 256 0x631ad164b645775934c40a54dd75b323701d8354549a4102217644596747a4089c5152484e721b45b3167402e8b57631240b2458621935b4372b235642434c44709157684a825b63757d9856357227860b4b4cda4b756053221a263771905836540a4210a6551a54aa80e5226345522552266933534220464694277bc6847752 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 731946048 256 0x2441b45a459035d64272454749353487d350250727d94252365168646429e5b51a215014632e639369c950271d3a6443e94239662034261b331775d36276ab41623642d8554a23780609c09414205336806a679240234872040ab587a24e1c08f9531576cb5871c447b1a653255bbb2357443c82895972837d6038361c229742 (by decide) (by decide +kernel))
                  (checkedLeaf 734043200 256 0x62364148936419d8621573d068849355b10111c00449c613389d7248a46697c13e242984b1180507a9210b0003391023a6275c34a673376a796c89a85bc373132954361bd540a254230795b836653e58009056669226656a87c031c0e419469836931155c99285313b3a15d693373b7013758b6b9d9478522b4542d54b36b093 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 736140352 256 0x930ab5359b94d38086823828377934a20bb3e7c72746853264e5560345654e7563444585047158d8452a4083b616e5686550c83155564614433b5d90020413ad8413814439585a8387c72780268613028393995c655644486b1323266a7426b7463d216214b961513267215d6265e21145256b1332239670882528030782249d (by decide) (by decide +kernel))
                  (checkedLeaf 738237504 256 0xe620316a4864078051165690699b3c4475400927322c78346863337d25c258a15788477b5434757b8134d2e2b716719b425259642689860c27456634ca381574944590211b665cb98655098102644046497154b9c23b7967fc18483652501a68d461d452422075493a12824704644216ab842867761071c877551a766123b738 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 740334656 256 0x36b4b2a65410b25052d16d14c883658062414e1335b80546b453b5a0691c4a1462428283c152ca216d28012207427104ad212c8632b31bb3557e30117556eb12eb825662687593404a72b22b4e26a2096d8a5646166b325884532132564ea6a433044a4026a63877034677b95453aa23851a252122347451c5932697e4464423 (by decide) (by decide +kernel))
                  (checkedLeaf 742431808 256 0x942235d6439b61541a33663489a1633ad73678a6626014a42bd9520415494332810501445034b2425c428a3874d183204045306a77b2a88885426223b5539565237372940706476712217246304353a567071d325640a74c29656414b367628501b631419a55d663667e12362e5593753723516163095b8a6303493903755640 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 744528960 256 0x12dab22465c9078616d453482175364c7671d371a1d3a714305302465311775b76812553734c457337948c10da3397339922b10242025383b8ed5238b7461368081a23c71be69522375a28c215b501487c2294b571a26662596437c3543978ac3835d642b4b26b30a454230b7203594943111456b867316593c081d858872552 (by decide) (by decide +kernel))
                  (checkedLeaf 746626112 256 0x9c070928c7b7a004b9267653bbd1214815249979a2b361838454333c393e6cc81657363e65304071404164a294271a3cb47aa1966087b49930985789285852f3d806582813346383715775867508a2b2d4c394424b35b50201621cc823456f69891c46b92a63737807382506416632b5b6f316b5503722a242243ba330193602 (by decide) (by decide +kernel)))))))))
    (covers_join
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 748723264 256 0x25244c012716400337238142146e372d04611a9c517cd14626710d52d514937436395c64b3245855163b44b4d776aae4225564293212762267e057382603d8769645325c8343266704444a17b56929623033c529b3556554926294e53ba277457684337420807361974b37555724d73b0892031c51026717735b5718ba343858 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 750820416 256 0x6d4de4347532acb53856a1012727b62343313c43450748780595026618259084d6394697239402bb8374e58a95a7a0d574a43456b5778ca24675337439280633631116352731611110455b68b228c655325416062425b4045975113a25651656202b6108c4ab47bc5d223172314918327572149b6062473342811a4163693998 (by decide) (by decide +kernel))
                  (checkedLeaf 752917568 256 0x428774313975275c5318639271457497d6d4205636653c40644a53334252637b0a367e7506801574755742d963303358b322715243599826d1375551606788451754145326755062524709a54c561195293072723163635c286a66555b56420315d1a37c79521167d6340abb3382952769ac3a815b15c2b8772078705763940a (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 755014720 256 0x467b883003a43d32a22575785b338b41dbe397b242173731c2453a788d40366b44ab66344b3a316412a762b4414748ac9b212411991494b5561142135b3b3b6b6942033839bca7547675614186b967569a66165c356509856500662373515024d312215322748b33d347bba5a1b1b38231356690028486257945702932454127 (by decide) (by decide +kernel))
                  (checkedLeaf 757111872 256 0x7b64c73320563b3baa7cc600835075c48516264392483862549475c6467ec4634c666b26809444c729260333c521324481987682d04535357d351970da12522b70444234765d215b50617002211bb404ba047348ad4477a744a674c662b49355834252319d16ca320573543463268087018473d157b1156c8281836c68332876 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 759209024 256 0xc624550048630984bab79a7433b04a2426622726a38771217337e2156d42161d695570555314550c77745b286581a17d093980a368426361d44551681812135151a0344470444d5a048040657ce3573b64b8746843141404354679668667402b474b535d7973235a8702152d54b48cc74205474895595037672a055569b3376d (by decide) (by decide +kernel))
                  (checkedLeaf 761306176 256 0x64566139b31a11b54c22c444950373da7987b47258a353a877246c95936767305178842552875655a83634310433c26713534719664367ab4a4672d6506d789763278aaa053c725846080238513b37925c121934d9b1524616d7354093662531468c549bbb254052b5072372a322c5119c01b5d84823b771523da2ab350ac356 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 763403328 256 0x74b6997029831a838ab7a69eb835832925660261b80679a98855d2f73381022102014471121937731375e41633593159873934893a4494696f52274282773225427520a0c0643e87305736b636619645b30a23083b2690220a275838a4430056991154a85444488a86ac25a5d37446556572c2a3133b317359b49343853603c5 (by decide) (by decide +kernel))
                  (checkedLeaf 765500480 256 0x694522c377505c4343426b21716447b41d2a62248d3c3049b56dc783db55004243592a209235c2bb35d7b5979600119327a70376a457d40867745a4234a13429987151349c4cc87d525b5a33a231420306928565a954666a643c04a39163ab4092a32397a45357000858e6b29529474230435920662133e6942598d0731553b0 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 767597632 256 0x37752c38238a6b0496b3b72181b4c5524347d81209232b62327b2517261192332603332603827631337c562745785725857b5072c7650346963a303122d451b7325261a81829505b971a9c424725b7462444c0578092a023497003654625751b9c723821c7e312b670292b6ba33339d7052d108751b2b55385a0d176002743a3 (by decide) (by decide +kernel))
                  (checkedLeaf 769694784 256 0x94b63b95155a4664d49076362365773c4505c911b44b7305375354512b308442743403483271556628355053b3a43c5752340954262603b71193356c4b642236504128265c975a96652d7369532d5c973373b72370352852436167825013946d7771778c374c365835d13a3d6b032535202631d718b17d3bb05326815890b53b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 771791936 256 0x3835666931e50466d1415635420cc130d671041a80095c6203544cc834c14054166433abb5b12422039bb482d5804d60b342493b4423724721b2422079529175883813b3203681329ad579364340330394724a6062855986b34209b3942c257561b6536b395a3629b724066f2517cd2265456569a7995b2564331958065b4c47 (by decide) (by decide +kernel))
                  (checkedLeaf 773889088 256 0x1a72285045673983624e025ad6859b700802838256a009b10c75834298165677b64448c467467509534c1c6943c26722184c844616467b37b371233490c430631e2a74c1646202b3030137c3762d3682733275864412331258413a2d022d9236162addb20635538406185811557b5340334585735b408544953721341b237260 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 775986240 256 0x34917895d8666bb369bb74aa081c245949455b19c344652b9a9857b9647e8d85339b7765159423b79179913761b87b350648d843417d1b6339554967b453a425059193605977424bf43557736a57771c586404734258665b833d53984b262973d438472168637600a6636e23204236444827516b82c532465d8232e67124584a (by decide) (by decide +kernel))
                  (checkedLeaf 778083392 256 0xb4939637725320563823430c62e843aa624400622a6806b4613b3b0773741264357f540766173541069565475d697732826c654970380463086873863734b0695e1913043370a787d73d1a12628bc972985a57b4541564665182539691711426b7252086042504904b25495b31243a0628713471692351ca07892443934c4844 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 780180544 256 0x7948384483b3363549783283ac327309a43d48577cb62b1a2545514d7192c60e78087d720032855530533b49798b25992159b7d3451a772b3d506512845945ab80548d782e3a51cb3267628a164c642bc1c8ce07326338c7143d86127541529349066741538f35a2624758d418420c74314227b359941676897b69992b21124c (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 782277696 256 0x448478a42383664167879512a626445bbb781382849a22695c656461515b55bbd1750f7bb51e0b755544769778b5552c2bb43227552bb03434955724443e2aa1408226a30585b753455469823169a82c068e4341237c78322c218513db325e1463345b83a27764d545b211a057781d479c681623942664465644593b557c2831 (by decide) (by decide +kernel))
                  (checkedLeaf 784374848 256 0xc433803932730772595645d56642d7833b27a14a638965534858c4833b3876045b70642051331a4b60a23d9034b2411b2417d969034b831698233767323448667a6345253860d64b4613986a326c28a459846c1930b426024673c677434397481331b6c525748869418627741bb3890422371531029d88494837964b86348921 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 786472000 256 0x14d56f44230440270002546d92037567854dd74d19e27357b341038766103183bc262d470071413484543d53532aa4963418265b7bd1663d54032d751021151416637533b554502106e566739690bb27551be584660275bb3761122d84344662366f12736a1c844158ebd34b8c6859b107a66485a0a7425168135ab3a27b83b9 (by decide) (by decide +kernel))
                  (checkedLeaf 788569152 256 0x11d1057b3d23391835324379267327b0c996e793671a26133120bb625a6d027d6b524c30b5265b7275946ac1326b1ec241174a9313622d1593320186607a1943d87357d3b6b46503239724755c42527426462225403944b8a4b1530495632296a0145db274285757d360315014b21195d13647c1463854411a8814666265b533 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 790666304 256 0x647b2d4257a8290384440e82683e242446995863185153c8413bbc92b56566950283350a42b1b6022763413264179a6143b12532947987163a3326881853325361597073454374a239b6c217d038ae9282b3351660676aa1a32828db81c447231177d4b8c3728362b0934330745c24367125b143a4d38a299462a53439944752 (by decide) (by decide +kernel))
                  (checkedLeaf 792763456 256 0x0476488332a7688315553a537224869543837c4213b3da4b23d1624418a42075b0e93d230144c66a7b335283a63742847435a3a55c67055b9b31a2704189c38b64345847586d21885d9725204b62e2a3a9193330d315435553620374532003726966253b81436cb4942b2944764b68017cd04b4555870366355c953362c8b306 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 794860608 256 0x917c75c563776553228384506313349865b5c963c343613345a23244331333274662a145450b34648aa83212974482b0a1780322a53b25831353a922a15393a47316c7536523ba34377453780224570323a4b386e26a2172902190b7b9bb5655a1490a82614714a6075b528ae5cb85c7d4774218424727154a3396262149b734 (by decide) (by decide +kernel))
                  (checkedLeaf 796957760 256 0x2227ba1133632803843c57343366243b98546135b734491d1a69552d6398250811b46b8dc152242540c541a8938c93255634303136384631052c4d4552018656822591a4559eb388b992272e86530bbb7434646563954a02513442251755685136888047a3038a3357349b8004b25c92b64751445c488b0417aa4511421c1154 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 799054912 256 0x2bc7c5b27241a05455b0637b213455581b2b251d5a62a051e4b68422581e327583b5212b754b95873b1372744074331e838486d58927453b72127a15857783880317548075227211083d44878807c03485272029218c8ca0b92be297a521566a0bb2380803763924d882546b6c2217018e53149445304296d8715b4620324415 (by decide) (by decide +kernel))
                  (checkedLeaf 801152064 256 0x91da40b5a447a449a4dba1304b461a76d362340022b350422d705583733b496363142a6224b9062ea58266562a8523a6d954e3bb63708aba046286161533ba59464b42246d1113b585d4d220d66bd3cb335506464642b53bc5042744727a83347a74ba8b3447a372628254545c6c2416284b75d5bc58499896d08327306b5435 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 803249216 256 0xc5136a63c058cb08077c2830774281bd06aa83c21643a3413426738042a36713974710857764bb323316b73712aa5803824db61084763557a158650e193d74359464a0337364b341720323342da482852411215328445a122623104a422226b02e165615a1a54b6bb85267016679177938bba77c65557ab57802bb258e729a53 (by decide) (by decide +kernel))
                  (checkedLeaf 805346368 256 0x55253b867701829225413687c5312167872588497c27625435035b4475062920b7b662b321666845c33588251b478249344459821a4372646471247299c71351a175b22333240666210b66b426d2c24e615102866c42590a257564335020506295434080253a335404644b64518662a12b2d392b078a276672055955743631c6 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 807443520 256 0xb724b1828276365a4893c345982a733c457b27a4755b96450812525b395c7213857563637015a5005506556757374313534039655254523202045665470335933c20c27655973645b11787523920a7b8ab22336358567732bb4e42a20b650848744b02022276a904728262a1232d2580246965741433596952944339cb612503 (by decide) (by decide +kernel))
                  (checkedLeaf 809540672 256 0x835812358c5605143370304b6894740d6c2935422047059b642d84283830c5d5c6d85340391d7a252247578532b6267a9480733843d6b76001dd6550273524424cc6342b341b36b55039502098758b4564250652c419dc44a910355094706493355966723224894364337582816502b7cc778643076b4592a4238565b608b995 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 811637824 256 0x291b162239911b0b0737a6b558c645176782546097525063b05895124a61682c8a216b92c19a6064b634244625a2624822371541357051571533d312d204bb28a535923b49ccc8415b4a400b15c466664d262a668796043977734373b36b9083717957885775142b23645a3128a412585227584c456261868532264545a0b352 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 813734976 256 0x03375525716223318c7523613d7e1926538da549865294683637784a93828a8321614292c05673607844ba21286014424bba1a236a21b23778864435bb37145b568963664e845346005378c0b1417578b5086494343ab332032320162d39b736a55b9031aaa84172823d0bb5d9172512484ba63208b333073347cc8535246207 (by decide) (by decide +kernel))
                  (checkedLeaf 815832128 256 0x548566822d025895ab588943c5323a1a412416b24b196470402553726a604ba906346375733478334580213a38b527706ca22c54536804440171c86cb57c56333584b40baa6a834c56324b4753b234849871838704523312365834683263996074ca487425556532715622a962455366236202a8b5158a13e6b6cb1868396351 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 817929280 256 0x924175583bb233862854754a1960b6a35b22b42bbc94476161a1ad136d752454aa2c815d45216364766814779674503547e41d0d70090335436204757577753043747371e35434809024c4646085252360392598265b375244b37d32ad92372566435391956d778334453a15ad6233682d063259655e2234b53938b5b658962b (by decide) (by decide +kernel))
                  (checkedLeaf 820026432 256 0x403a446213365a661d31535426491289242017277254142b8860226cb261579523c3a73120564c0426981b6256278102665705e34517742183358232a344253625b595486733e12b01b573844a179b6e7c4664e66235611c2519aa654578b2175242b9533670444544678b62c7d4a55644225b3229d153969531a605234354cd (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 822123584 256 0x33545b423453836755245691606b24cb14e516633ab56686380128069450036d24674662c7676b5214144509843075a74d64650011426d96385b630741a9b4363e563a53504e96117b62603341564466077007685b873b51303344b6035923014970b7a5138b64702845694c869133533084502a667b00572861346710466726 (by decide) (by decide +kernel))
                  (checkedLeaf 824220736 256 0x09334a557008263630723a6130b4274734c67944916251b65b52b4568c4194682a5b23132518446160b22236505342663b8924815545d4871194ed897c75a826d561513143834544b953750414973cc465a2a8030b8a1435462165204943797ab376543b1015553665868027440061a175b2246208235458336614839290d216 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 826317888 256 0x65814334064727b02180140034b2b937db70624d4325d7455654692352bb4851928620b513384932247227b3255157415734468583d83d510984c653341067575935245094369532450c642103131030231258b1b931793c4b106a506844d934c513066306905c52756a3cb0c3750599dd9165474c2a3d6b02b0495406062825 (by decide) (by decide +kernel))
                  (checkedLeaf 828415040 256 0x44186021246474266674a03ba2b8d490a60438264c505452435d12532133347b528257844047233844465257452281cc41a264632824279bbdbe821a45ac35885927543a6d2be293697e576c4678445363a653652a6198530296b9409794745192ad4c65138728411355ca21174188326951c42458813976bd0546257b77164b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 830512192 256 0x3797504430887412466a6a33276484834a134170018168675d18655f3a4b1175535f267374882b28744423435b245d2722759a4391cd44485342ba33372d1664426607b3027d7524734505dc3b456c71d4d3428ca56714467c7849713694241eb8d7a230b7c4a832b43c67a612183055210300764b5596964648c6269002d658 (by decide) (by decide +kernel))
                  (checkedLeaf 832609344 256 0x468355761642526c26c1771434a026753064c0bb4072e272619633c22a366a493b0175202b414a28a5a447a353985ba5a4074041d9d69b4b64855550d4664305b2eb7032e57d53223375c352068229a58380273b574030295969a641123162b2d00c4297b131a45660507bc36517046623596524338697553497333725729505 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 834706496 256 0x4922b45b8347018892463462442057c35941b9464c815378a2484525118343c7c5356476301a523706526323460a47665787599b05d73554513569d4335b3656518b3913212751171833725592d01d98ab750263542942a4b4545d022920396771b8134d0b264632d5215357356332854678921b654000878623526372410c36 (by decide) (by decide +kernel))
                  (checkedLeaf 836803648 256 0x7402537322743619553768498361a5d025ab3336b43a681414b65053582182e27b65490412536d5344444152c70345a76b42179646a2b38a853744171c67d33543b4083468b0212d1a435e129475a032c4442b7457453c59737a57b79490636bf4a2726337011b1d24d47b30838002a35271a2703222425855b5c6b455412759 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 838900800 256 0x4217645015633930d624466305138a2276677450333875589334536652b49737b40253562035a24161442ca254272334b926864b63533d5120e334599845476834830b515b4171422962897b5785a37963521b3a64488b240532a7b44b766210794254164313d3a28123296775214c1544db369580b4153525266a5253506500 (by decide) (by decide +kernel))
                  (checkedLeaf 840997952 256 0x3b2526404832434526503b406714318036a316266b6b6696bd026947d34694526061224324465a400084c4c054d1405a7444c68333763572514c61b00243421826585b3734140c0909b155603356502395789435496c085666831644eb53294745294773063098562bcd382920a56b7933947d25c65663043835343923739354 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 843095104 256 0x5106387750370b562012433500a600018547572d13735dc2553314944b23325b47159501150171b51135724433115a825b322143413415413757144b3b3472159b4a559a3c176c16516663357619196664a46b7a950245564014bb8557387440b41147bb83536bccb4563599352d3d58d254b66c4ab6738584685f53c4c77c48 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 845192256 256 0x940a30d29374751630c738383b5475a821b25954c6719a0b51066011b4870819b3e659a4348d12056b45bc1d0d42416b2a77956b2383cbc87456166837a3541557a478045525b6936972117551487435a4853da889ab470a8930093170c772786a49464ab3527127656697cb7435155c84be06a449b72973cb63438438786397 (by decide) (by decide +kernel))
                  (checkedLeaf 847289408 256 0x8470340bd045058b248547a101706744e19249463449326423632455b116246b1ba60194570144686a4c3b4c44d5851524339075243440b65462961418400277504543534346a633e3658786037770a3101624335458e51a15c085a729513109275573b2c135c103443324c0432ab4b5c44346d1d93367174016bc60a6756009 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 849386560 256 0xd9643b311a4577150579395b05477345490341949334c1614276a87c7223349474824a564764506658a45b351362e609211550502ab11d73b916252686cb164248230d67959619c053cd7043c4453440db70d43904194b502725b04054c3144c9236870968787266b459c403022332b0b674b043244a643d837a9a7556639735 (by decide) (by decide +kernel))
                  (checkedLeaf 851483712 256 0x7453257c2b667c4859d220261b3c98155100832235cc1232792721637652768730315a5b17474b56a1092158f4b6293a5250c3005608a74d36944d361811648737137dd56c3333c67d20250864747b55db3362367c08025473928781a2b2a88b397dba394c312432713d6209b871652702424ec379c235048157144514598633 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 853580864 256 0x09447dd34d043b32b5869c7b6387434925e986554212804343f7428b422acb157714740b6893043b54803484c2663e6b7ac71b46794aca4137870620435ca9295488653360c52b362239943645352578d47246e250c423635a2c73d574242d258a31644b69c66ba274a3388a6c7228762861353333bc0179231264b5335418b0 (by decide) (by decide +kernel))
                  (checkedLeaf 855678016 256 0x7a55645634503648e77d398710b67132250573405b225265544c95223e2750bb364070b354c8586b884712234cb1282725ab35b4d9212ab9023b4864ca98479995a5c1636734665c40585b52624692c624568a9436594509742244045c1204958a76002001759d64b16707bd50162d7a95d2734153c24a23229414cb05256827 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 857775168 256 0x78873325150418636b54823692303ba0068123607d537438205591484c653d433844a80283c2b4341d46256941b13883b876302c05544da43e54a5b522232816b12852403b5bc4143a3b9835ce02b2cb59624881c0c3345875bd70a052366b365bb568c99487b5174306427c7794d333477b531725a93e13c28305252643c005 (by decide) (by decide +kernel))
                  (checkedLeaf 859872320 256 0x3943779089524382cb698b0a67323497384493c8b69474725b35626196819a20e48bb12d78641a85c2d236454874582a34885a40234101188412636513965a22a31291438642479a8791536548a0763127bb236019107534326364ad2225c9a7208776c22028c93109d85b35ac8b48a36157773960da666c1852925744aab854 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 861969472 256 0x104d2162654c5212e11b5b1c05777721aa304377213406585e5684079ac336712789284200330b61636389375413884662723d4021dd0228b3158296b6544b6435348852878437942381540166320776e74351775cb8456b4814152201a71595a495575b600d486b44922c4247954c66046d9b33d9377437a0c6418411689360 (by decide) (by decide +kernel))
                  (checkedLeaf 864066624 256 0x3304b03bcb435392501936aaa64b35661c3d696705771378265b555a63a94217b3586534402a935aa85220091402b85826338458d8553483325ba3b269058391654858628293859063da449b9419485286745841e3337822394852aa59383366247116529c84736585764546332853454660c215bd24725433709a8200558804 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 866163776 256 0x4537045346534132836b427c5937876c8c45334095403c24b22098234693b9e3242b2203437273404c3048c3b1d5a28026452119a3b226da88629a5c120138550554380a774740ca64837b6327b764547029b2c986347023342d54b35f29a96622513544567347418855d7620b466442b566969527b814610845a45541abb972 (by decide) (by decide +kernel))
                  (checkedLeaf 868260928 256 0x60b2c3597634a438843732166723a9958c472523498990435564da534438612b5851221e9a35950aa47b5b6865626255a295651b231d63443234145517bc22c44918a848508dc2694482b4777e78c048033035025c5258225633373d344433973ea827e2743b172445453c335b52839d67ca8b320b6c202a1b24d642531f7847 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 870358080 256 0x8aa18016262116dd04644057bb4be321904f364059501d4332a63436b62d67755d54040a8c3ea53760911117732c134c74a1a3b066726a0747d76277840b81104b36491152640552b452a4470b4c22710266c145da485b4b559a9986091227b2206346a797424769870602361c39463402335442497799a25573443a4590c587 (by decide) (by decide +kernel))
                  (checkedLeaf 872455232 256 0x032a15a577842323229025376393415d845370084b9c06a423d7a4517b85188a8135527343b058b995484489291662c5861c657b657da25786521b2b05486736a891428756862224246b3325d366104536367408973b72a233b082125018a6318448051310836456241705035266289a0a3446340444bb25532c52637a431a42 (by decide) (by decide +kernel))))))))
      (covers_join
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 874552384 256 0x15369432c89badb3424326bb00046946d534b347057d62716a34245203106a16d41a3539521b30d240b262476b24904873764336a36347496505267335656648768063170132a540223611ca556482434357115c14dc7442637b5054a762839813048b162077a2b1377c317832c69266245948327a69910993c37b67b55a9343 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 876649536 256 0x35a498276d103536345486202d222296061184c6233432620605ea0054b51854823627249a08a4b64571418d56452043453322854a395782365825436069c6336a12b43040726d3c15863c675815c624632233b5803430c3331c4758b44133a27cc344d11a5d219492829443661934556252437237124b53948370466946565e (by decide) (by decide +kernel))
                  (checkedLeaf 878746688 256 0x276564a522098758625346914b123448aa4b665a4c53504b2437723233535c442d71a01244783c0245a0060583b57d145c0376594406b387708abd504614648d2471c4a25608545415b2b2053bb430536270466b71724853a009a355053121d76c1512337a8c6391577a8847443751d7ab6386564230d59573db322716629753 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 880843840 256 0x952625356d4008c1294b78a03b445314ad2265ba4dd5239bd068c0404c230a646822874555f5372449431423035046114a590026e62275dc5301d63824769489307c2592e57961f471a38189793656058a1845843d362d9c723d7313741cd45435d423446507316b4745669607468da7a824fd74d64254003832c54675279459 (by decide) (by decide +kernel))
                  (checkedLeaf 882940992 256 0x49b4053861733804847637b1b27154c7305d025b42b211254998ba74b5249206b117bc46b660b917318b48171365b9c30066302272b75062d7498c368659240644610505d226057222c68b5262a31284b64ac3500254511932020a13545c96265423a85c462016b74a45a0442523a5044452736d495360233866954c23637406 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 885038144 256 0x1758746488447216a6111a8c60453253333a641672463745d9343296cc59a425a384d23926674b3b16708668399d227bd8c3a321e60c8b2303113734628c3d453c8373274939825427010e6655a8368b8019842383c9834b73575674253818c66886a791475e247547c716b35932b3bb035255bbd60318634ccba145565537c1 (by decide) (by decide +kernel))
                  (checkedLeaf 887135296 256 0x2627441b1445855e6463728581b7a31425316930453a06795c534a9212db2747365a15475214c32611b320873253c23746a52794ce72198267863635859244043db66427131817561b4103510144146645634516050bb11428b36305b842b7444a5184470b045761a6554282a572535b2594abb2328d512ae48714d113672953 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 889232448 256 0x906055c740cd281c391725a3164231431423c1d34838a4265312523d845eb8464354403a2ba0359314107e44bc8688465e536b51126221943c273353324d9aa2081737a2434b5c433e327924810352122526844466a5d451619465196678a5d35626931c34434915362354367a2223725784959b550d12634a7dbb33140343d3 (by decide) (by decide +kernel))
                  (checkedLeaf 891329600 256 0x3a58471868d389e5718aa1909958564354d8bd5483a419315b77057533474897600305e80b87935a2571633365260393168350a7902721383ed8819d30272b60351196667a25a4d66446912224733b8096c7456439711444465752640144627214707455756744275b123784806384495c711825453146bd288a5523113b9447 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 893426752 256 0x291741032c87215b67618018415364914202a7873784662863285319b71d03105a356778431d2236400e86a83a56c350475c3d496254212232208012778700d829d9b313031c23622ac544474b64c47793544518772cd97802547aa3828843239223783a46426248665037a4426a585952342427724661e4385181a214565334 (by decide) (by decide +kernel))
                  (checkedLeaf 895523904 256 0x533a946ad25b2135c7744795415759362b706accc6749b475236400222c27bb933d9822287583757554656d4b55809634291901325b466a0ab3894a65c0923886623b940834423253376501491106d7a686421b4084543969c17572432832464d452ab300396235495c217336403176445b133a48264384200738541ab14239d (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 897621056 256 0x6363762441039aae53388561b177b4413107698b536665436d48c52787d4b200d46796312e62b7880164640718d87b375668c22dacd632a0730c204346917344473745307c7256444334b545a564a62873777296419bd665572d133830666443533191bc57316d78460323db6518209060c414590b5616727776256305756368 (by decide) (by decide +kernel))
                  (checkedLeaf 899718208 256 0x30d4260a5133d38064015ce396c14531c43bd4459200645846229733736835505000b23388662010024cc7781426150b560805257581357234a50634191657d3ad5140a341c6eb141a029e4362a72213683b7079779220483a4518376a7c31554a3958d3412160db0d81649e3a32aa3454847852118832564013753054136ba1 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 901815360 256 0x0535144a7315a915b377680306760543838534bb3532c72863b9277629712209c77194a1b570d2893629d654371632964388093358c61828d0283212413319543143209044b6b14ec82ba042092a0386703714466181c508844952c74217266135ba3e41a3722230356b40043347a5c748e6b133055a240d635343304143b626 (by decide) (by decide +kernel))
                  (checkedLeaf 903912512 256 0x975234b2551b26525a57097703426686084b673266d7a637651340733439731817734261531901243b9707bd353320d432586264b107cc1252c85174963546a60a122142c667031214311214b1e30557326507971145e240556311c553d8021bc26155d406d54a034315829cca52536d566429a27302b3b23d5303204b2d4450 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 906009664 256 0x552d750c0658680655679725076801d94163847406a3300c7b8442240c2822d234b34ba5203c448533138b07736d41db4c75254ac46700544aa77162135530337236c916022b955306414522405d2885087da1bb53ab25ba696924dd823516b21954086c183263ba893231a7383601343735172b5b1c46da0465e48d5505aa14 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 908106816 256 0x283ab75ab4d67559c2029198615138726c627412b515249599a1414a54250354d9393d7620b64ce80355135b622453651354102b459c29b60529887b365941971022158216c35215726189226689254374d74250438c0061744650362c31a68758b765337b4a8551631250a7698943753361712697cb4484250b6d422d494b48 (by decide) (by decide +kernel))
                  (checkedLeaf 910203968 256 0xdb334a47786b94210b4a32c7666b68229a832c6466c40629544b45927b762a548074a56336403cb2350687a16523464410c465356247a25436403b33353071461280357645286596554135832604791248270788a3257d77461235b63da66697a43d40792844456705b63424627d309569836c6626a61050cc8522552a5d6371 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 912301120 256 0x726c153363424b8e396578915d651b46597986618794453c123cbb0402661396785875573274666867c7472389332743107558398a7246b0820d7639b8433c656544a1b38151572b65d13890a2722754444b64cb533565da7241664c22b8437343632464b41251420126439846a8ba8524251243eb0684195831b202a1025a77 (by decide) (by decide +kernel))
                  (checkedLeaf 914398272 256 0x65321756281c7648541354b2763c412191634632546b6662d33310b96264e114457929b29d4484bc3a0626273773bd3a5416926257e8d0c62abc2588d83ae64a44103483b9fb338785658562971827a2752436339b3834586603b454517b74a6563353543537f8db1572676945490135b04351a0a78072396913244335208452 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 916495424 256 0x9cda257620561013242b57c669b57a47716d91342695504309152315ba20a8b74272e30247151b5244844a70aaa4604b66523184732a924647425a865426cdc5343496b38523874564834e8c3244b3344358506cd8d97301f56c7288d153b2b6424497da647384643d506be9628d1284887b61b9182c5d802893580bb9655759 (by decide) (by decide +kernel))
                  (checkedLeaf 918592576 256 0x205633a013000510803677853385db52144568a697b2acd522588386733b710634462b767131b6b93241655aa8205b5c20060852b57b08341223704548125488853650552238339bd8958974b11a19033703d556b9bd6b3a53a3137944a3a24200360a7dab6b24b26707b057163b392429559436324536237b776b5bb4436753 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 920689728 256 0xb4a95d236023c5a308922434201754c326c85a09672256838563038c5a035742240113b98628481d0935c894a5b310562c5deb277b845b98392b5574d60632573e2792e1143b57174499c569533399516c51905b5b4ab3412334d3293b4563448919257145239472a4168635111314d95c1164424483544202051357897088a4 (by decide) (by decide +kernel))
                  (checkedLeaf 922786880 256 0x9941585144273b6a729b855b2e0c203525297282a3c53734454209337940018476a2bc516a93a55bb530d8a4ba23c71a3242208239531c304b04412c7cd9384261654d50555104264b41fd0d7a43600404585467070365e3b4a7343802243a935b6372661783dfd7549222664262315036652175045611a794b742b60e448704 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 924884032 256 0x246a4624069dc042367191835234543411154421742631263c601033b8411545c45595469c3717a5c7371a15b887a6ad1071c34c6253ab008661724a396155d175521aa7b723608b66715d430bd7c64806049438097914214454344677047a51973381228b0492373bb84ac26756d2b67bd304833544bd220c43242270c56413 (by decide) (by decide +kernel))
                  (checkedLeaf 926981184 256 0xb0051038755214548313228512c964b3358b91457965802596063c04477318370735a86255b35517b13b669865ac353572d632256664a1c6631c7265322426511614664305bc510612503534310735225803620268399b8b35db9171a761d076142b829246692451db78576ab5544e06b54274634678b927d7b87011804d174b (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 929078336 256 0xc6052405b2371746b73b2648826d58577451d77b065614a496489bd128947850a13cbc67625233731d48ad6b840658a533d46b310b4628229005b5c7833d2254535d968938277302800238f0817626373711543230fdd045611741613845428c4309163a5028a0889d4724874d6432802868a35075023904b412466325816c37 (by decide) (by decide +kernel))
                  (checkedLeaf 931175488 256 0x410139b9258526bbbb4853203c47502473054b53213141334d5820b63920042554a745506a460308943262232aa8b480286578756290a2543264132396d61d034c551671170035325445007916873252355e6411284532a4984848906192624483339645c245423522a98c34a4894131a3a5419357d464b5453515ba22065758 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 933272640 256 0x325240573b745063cbcc8564434277b33d0506d456b415138254875ba3161b052228887433240609744203786417863b675c30793a5558b544994b15343804685bb77cb3160a6b3b44526a9457637229c634481b3197630a2459ac765c6a725a610774b445443b455135827925bb24759877164678117c7572425072620b0357 (by decide) (by decide +kernel))
                  (checkedLeaf 935369792 256 0xd860521702331114383665d76408551854216865027b403242a42b22191553ab52db39365b2123469247d778b416114a523466d7012806220a7207659d88527245752620c5a3652d8b4a7104b03d7b15347547769c75914985241536227c82a64e40b7d215c7953242558bd61a28854526d4bb32890293220b36b5267420b467 (by decide) (by decide +kernel)))))))
        (covers_join
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 937466944 256 0x263254564220d302b0351694a844a682207455733444292a7374c4882b4153a42b0178a60d534166a3422766176513588912c6b769b2b15bdb07342684143358c54407452b67553c2725269b3c36c416d3201226d538132d13b674a1e5097d525c5332673b23713453036b6b2f224469077a54bd1708b816b654a2067503cf08 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 939564096 256 0x400b65b46c3d240696874436289654c058c0394236b77775231733b400581d344771498b38311136a2083077349836613605aac70335073c33134c4585b56222428568338637820433a1ae5721454354506845430c3484266465007623513adb925778137bc45dc493975416b8a451253c267b583c62632230949438da476338 (by decide) (by decide +kernel))
                  (checkedLeaf 941661248 256 0x1c1a684403444665265882b79958a0539b76cba4b775162b769352665404d469536036bb23334a7316c495a25464d33342908479305c4729854846a66e359d308013393ca74c2707225299a8a446449532b45272022217a8d446814406a52356045b3c89756860276b26b69b43478698641131339641c85843794a374b4905b3 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 943758400 256 0xc3436295395b6851624463104b35835869a369b942066457b95526a5a76687633aa57b0414455c22633b04e504227c2871937d14b48830197c6c5538b7332555124753620838a5313892965b9316335c53404b3383dd44384b192234168411636492767b175493d4338343314c352b12726063b036c84468817ac77c24329485 (by decide) (by decide +kernel))
                  (checkedLeaf 945855552 256 0x81b502451a9133b634703b596b250a4d3d364d5b33040442336654142bb2694ada865614216321645cb022c42908e7486a6da1721560b4767b743d11668241d914944512a553ca435335d67472899532327744e8701364dc43566d65899142bc4288d981004951c5f3364065605871a547a954023695057c3631319445434174 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 947952704 256 0x233fa255b83748502e6524489183670056b122b75279a4d6839991262466ba816163212536296550b36140537c41425607f365a231086382b230544403828b25640993494220468333b978a06087161a22920453347340424b936262524327379b415d58cc16785c585666707dc5d73a253870a3718a14532456823347443583 (by decide) (by decide +kernel))
                  (checkedLeaf 950049856 256 0xd448c4cd241018a240a1734820716c3bd06577588515456342082261920613c92552137d7a843b057322b084463536645e65a54945553b8654b0086615143706cd88e564746a8404b36023532428453385835607c598719556b27590651582a55542547130b8425a330360d8636b74860065ab735348442b2db44269221b3265 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 952147008 256 0x325d48c23395153b6cd9443d336a6a557246160972132829d55071180a54a4556254463704578142d81b322320b85b65139b7a22639be62a1535b0a55499972c4b6455936a8086887882547296543321522584a3214565292943653802a46626741636043950a660b55922a91246741b8e5343465b16bc4316562352c2623793 (by decide) (by decide +kernel))
                  (checkedLeaf 954244160 256 0x330b4aa076305694184592314638a5743685063242293a2b8756a5a5a08849d0157201a018477d3992a2413534d0668374444d646a4363623d74862773136456044205d4540c372d0347b9668b84932a2449d23c3835307d51531aa47600d410560c60ab20d23434592643312972a86612a9d667a3358140553b3521875b2b81 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 956341312 256 0x496762736301c9351b035012b500b2d24636955c29685524246085b6382167a13a5b25845135977289d4986aa4001442814404741666d4300d1035531d3857bb7d186534cb46a487766464865b700d415b2686911930b76427517db509554473483944cb4c408acb00881673a3234307603946d3d011552526c6a2062b922038 (by decide) (by decide +kernel))
                  (checkedLeaf 958438464 256 0x058a6381531650c71b256e2b91b1b2531d2b22455934565a595466131d7c2656690094167a66635a092245787a5a205c334286506173618370d5555639d4162484678450325b4729b9645245712a230a935618861440738da2407244b1b034331774e539303ec0170928645b44434718c3738546b7924343947b264d9d64a381 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 960535616 256 0x34597902174127245780128db3cbca52539357558a9a9420841db205749638b40a843464714632a6104915d7ac1858427133893c9459219284639d9425443b56b9d3a186c6bd5350a3749513094306658e273178979b5847850644e50368a56a130463855239955609252226285455052605253d5845732c36866435a3321620 (by decide) (by decide +kernel))
                  (checkedLeaf 962632768 256 0x74340a84912a442d379a5443592ca372006785424ab2b27398eba1b823ca64524251366c754247321635753236a0b503759be031323487a9c26646ec5314652dd553a91582654129208eba16605254090516057a6a4340116c632a804029c033665645e3a78936567173a41539451035720954647a7775ba5a7c53877436521b (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 964729920 256 0x6232a7585654254054a535135b367747890b2445443a1875235336d5467594691884614c3588356a936b234274567245551b51014522d13451529985d8873667231890cb693814c788856336218ba6561ad93b15034ca99234053721c8643056234b552634169356c72a018312b6233b34644205212365336221634505339453 (by decide) (by decide +kernel))
                  (checkedLeaf 966827072 256 0x74b5a4d68433594b19716463729db32a2db6437b9656502876361073ac169b95867120c5103935721613dbb9223a5456623b570a460584c5406856376558164b8722852b311435516d2150f63025043875363bd16520b810403b0156e2776664120637a146496608139b04be13996672d0012c6307670480786b650764e043d6 (by decide) (by decide +kernel))))))
          (covers_join
            (covers_join
              (covers_join
                (checkedLeaf 968924224 256 0x4f08a60b5014434272459083454d3c56b5334560cc81e4c5317249766c4b7d2103236bda3451272554246066a6901c05a6962291062e295b7338e1b2303834344eb37cc3487525153219b35552675624461573216073dc2ea8739d42925a2c53867502190445aa3b5b7779a8a817228d14020051322423b5767b33665a712730 (by decide) (by decide +kernel))
                (covers_join
                  (checkedLeaf 971021376 256 0xaa702254124280512bb2b34476125218425d096704ab65a39b53e113176451842965c33a2263955b3330be45178436b0b36b76949a03930b549aadb03699c549a9473069673bc7a3504ab9933566457185631a75063188404108645674144db325031c992047d928187241dccae330466132228e615d36a4d040ac6155905840 (by decide) (by decide +kernel))
                  (checkedLeaf 973118528 256 0x035668bb06204c21779c98494bb4d07272b9536524525c480194784371860a6150713048192394c074eb7733dc4045415b5b455d31a91135d121d82323d437537d34628d13244724ce977563590441434089a2022021e3344526378167274b581348633c4970c6673a25723a5eb3547404938d44a3c942387a52c63854530064 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 975215680 256 0x158367527b4a3550775285151c51754130443423a2a38e9773a56568d9b2633a2d59b8302a643600aa441257c67d3857570521522484460b9b460ba35637355266ab048672637b999349462300aa180730539595571c86bb4a686430013292840071b4456408711634266633a684b9b24c738062610457075057197113d43552 (by decide) (by decide +kernel))
                  (checkedLeaf 977312832 256 0x597885333402574150d038ba688b239655838a208a81274c43892b45545306a7d253c7529b3c45c612487ac674ab84a6b7253271770396998844639576344039955e180a02c472c3788b0959d65825725853458515192260275c2d05e46685385207227ae25500c420b8531d77226c023dab91054c843244ae01c12832385da1 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 979409984 256 0x3846442705973b8080606c1843b7754527371632292630b65862c7362637306c329b4530893b2a244393a69cce66779c73a43230768681117b55554e7c353333971647e79c4b6457234622c505552929718713663840183ed3917179793392544644407717b6c535b424c4735b537c73915593bb8a326041410b445b33729720 (by decide) (by decide +kernel))
                  (checkedLeaf 981507136 256 0x0285a73430b645371bb69054588567987652239e626580a49379424324643455b4ddb4462478b775899564a79a306312355036d35145645513568a365326dc43532620427700b4c05876b4847364686766c494b496763b318500de7a3b202b04a28285207483562ad7415ed8452573a5558511713b2223533664ac4818066470 (by decide) (by decide +kernel)))))
            (covers_join
              (covers_join
                (covers_join
                  (checkedLeaf 983604288 256 0x41780343536845b2d91532494b32384785487b12822682376212377a225661625126509a87597ab05664062756421360a22854da60312584a25572db788e4538315413077385614942200683410751a241854962b29364ba3612729421894645276a05094853928355554533355472422b18153203c61061293b845a8618000a (by decide) (by decide +kernel))
                  (checkedLeaf 985701440 256 0xa5379210343a54e7295163c1b257250147338a883129158315137793564315a9a3b355123445672b234de0033367466db565769b167213c466069334095599433a240884752c4005c875743ab375b5c3b419344268409201303d155e421254a5c37234562334ca24635545024073a8a984b38cb5756c6d33ab79954c40d5844a (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 987798592 256 0x883c77980a245c64295d6b81a9d952c382204116443d353748376b920804589a6565162485284a411392b33e357006b37ba014b233a14517665a44601b5615b960b17349380446257a27e549452bb7462141a45347b70217222973403473273705002887835b624696303591932c4d6d450976315725527556b5938761807a52 (by decide) (by decide +kernel))
                  (checkedLeaf 989895744 256 0x96236f42335182313938c354455911d0a56595007bb565146333833931b5299b32e40a235d3b415b40a47971028262e737558d39532222736650650355064d4521363a036257a95554bd8765978553854135397d75d303249a41573db33334a35d362cb53124b9807a4941118142b04b6378443ba1293445ad1055212797b946 (by decide) (by decide +kernel))))
              (covers_join
                (covers_join
                  (checkedLeaf 991992896 256 0x15c3b3b926b44b391c22b160adaaaeae537118782829206344011a06b42302280c957023999727006245a2a553d0d1164738327b352047424483b852547431117d66342861ba2352d529514a46970254332dab2a7aa51950b6733b0733565c25c6539969196865a365c28b43d2416b18070785dc202537045642c20c44797ab7 (by decide) (by decide +kernel))
                  (checkedLeaf 994090048 256 0x276d4536d4730041672604007265c75d323847553401457508146573323c57b643928b2066633227d3750c4461127b1279363dc60c87201452430356172503388576426777521777558333c52242726334b5088317561063402a5222007b1395849234316711b533438569408676633d7ba45975e21c57675449255494aa3781 (by decide) (by decide +kernel)))
                (covers_join
                  (checkedLeaf 996187200 256 0x4158d13292445537b9002b3d994146a448cc1768374643840449a6a648344b47bd575642c043620b235644306212651a34726062385bb366210e1b752b7524da74243642a473814a2552a67426846246211099544128134016e35b5464543474172848429c8b3844d1c94b98086d84539c12b6992a546061589014a342431706 (by decide) (by decide +kernel))
                  (checkedLeaf 998284352 224 0xa04a53e21c04c5426756625811930831ed58432520643a84145384443c3d48886116868652c383262731a6cd348b2d231da1db31bca663a92383250888842922d1e7343c89bb5326a596572726e4645153842cb38631d22726b228b640233356d61467337325a5362654ba04c1742490 (by decide) (by decide +kernel))))))))))

theorem treeRegion : Covers 40000 1000119360 := (covers_join
    part0
    part1)
end FiveDigits

theorem OMA.reusedParent : OMA.R_oeis_a131617_R1.H1 := by
  intro k lo hi
  exact FiveDigits.treeRegion k lo (by omega)

theorem OMA.solution : OMA.R_oeis_a131617_R1_H1_R1.H1 := by
  intro k h1 h2 _ _
  exact OMA.reusedParent k h1 h2
