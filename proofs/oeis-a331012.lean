/- OEIS A331012 (Hugo Pfoertner); registered Lean statement by Sudharsan Rajendiran. Registered statement: SudharsanAnimations, lefttosolve2/open-math-agents#82032, Apache 2.0. Enumeration proof: Hermes. -/
import OMAStatements.S_oeis_a331012
set_option maxRecDepth 300000 in
section
set_option maxHeartbeats 90000000 in
section


namespace OMA.S_oeis_a331012
abbrev T := ℕ × ℕ × ℕ
def sides (p : T) : T := let (x,v,w) := p; (x+v,x+v+w,x+2*v+w)
def gaps (t : T) : T := let (i,j,k) := t; (i+j-k,k-j,j-i)
def val (p : T) : ℕ := let (x,v,w) := p; x*(x+2*v)*(x+2*v+2*w)*(3*x+4*v+2*w)
def heron (t : T) : ℤ := let (i,j,k) := t; (↑(i+j+k : ℕ) : ℤ)*(- (i : ℤ)+j+k)*((i:ℤ)-j+k)*((i:ℤ)+j-k)
theorem gaps_sides (p : T) : gaps (sides p) = p := by
  rcases p with ⟨x,v,w⟩; simp [gaps,sides]; omega
theorem sides_gaps (i j k : ℕ) (h : i ≤ j) (h' : j ≤ k) (ht : k < i+j) : sides (gaps (i,j,k)) = (i,j,k) := by
  simp [sides,gaps]; omega
theorem heron_sides (p : T) : heron (sides p) = val p := by
  rcases p with ⟨x,v,w⟩; simp [heron,sides,val]; ring
theorem side_bound (x v w : ℕ) (hx : 0 < x) : x+2*v+w ≤ val (x,v,w) := by
  simp only [val]; have hp : 0 < x*(x+2*v)*(x+2*v+2*w) := by positivity
  calc x+2*v+w ≤ 3*x+4*v+2*w := by omega
       _ ≤ _ := Nat.le_mul_of_pos_left _ hp
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
private def oldSet (A : ℕ) := ((Finset.Icc 1 A ×ˢ Finset.Icc 1 A ×ˢ Finset.Icc 1 A).filter fun (t : T) => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.2.2 < t.1+t.2.1 ∧ heron t = A)
private theorem mem_old {A i j k : ℕ} : (i,j,k) ∈ oldSet A ↔ 1 ≤ i ∧ i ≤ A ∧ 1 ≤ j ∧ j ≤ A ∧ 1 ≤ k ∧ k ≤ A ∧ i ≤ j ∧ j ≤ k ∧ k < i+j ∧ heron (i,j,k) = A := by simp [oldSet,and_assoc]
theorem fiber_eq {A : ℕ} (S : Finset T) (hs : ∀ p : T, p ∈ S ↔ 0 < p.1 ∧ val p = A) : f A = S.card := by
  change (oldSet A).card = _
  refine Finset.card_bij (fun t _ => gaps t) ?_ ?_ ?_
  · rintro ⟨i,j,k⟩ ht
    obtain ⟨_,_,_,_,_,_,h,jk,tr,eq⟩ := mem_old.mp ht
    apply (hs _).mpr
    refine ⟨by simp [gaps]; omega, ?_⟩
    have e := heron_sides (gaps (i,j,k))
    rw [sides_gaps i j k h jk tr, eq] at e
    exact_mod_cast e.symm
  · rintro ⟨i,j,k⟩ h ⟨I,J,K⟩ H eq
    obtain ⟨_,_,_,_,_,_,h,jk,tr,_⟩ := mem_old.mp h
    obtain ⟨_,_,_,_,_,_,H,JK,TR,_⟩ := mem_old.mp H
    simpa only [sides_gaps i j k h jk tr, sides_gaps I J K H JK TR] using congrArg sides eq
  · rintro ⟨x,v,w⟩ hp
    obtain ⟨hx,eq⟩ := (hs _).mp hp
    change 0 < x at hx
    refine ⟨sides (x,v,w), ?_, gaps_sides _⟩
    apply mem_old.mpr
    have bd := side_bound x v w hx
    have he := heron_sides (x,v,w)
    rw [eq] at bd he
    simp only [sides] at he ⊢
    exact ⟨by omega,by omega,by omega,by omega,by omega,bd,by omega,by omega,by omega,he⟩
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def walk (q : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, i => if q i then i :: walk q n (i+1) else []
theorem mem_walk {q : ℕ → Bool} (mono : ∀ a b, a ≤ b → q b = true → q a = true) (n i j : ℕ) : j ∈ walk q n i ↔ i ≤ j ∧ j < i+n ∧ q j = true := by
  induction n generalizing i with
  | zero => simp [walk]; omega
  | succ n ih =>
    by_cases hi : q i = true
    · simp [walk, hi, ih]; constructor
      · rintro (rfl | ⟨_,_,_⟩) <;> exact ⟨by omega,by omega,by assumption⟩
      · rintro ⟨_,_,hq⟩; by_cases e : j = i
        · exact Or.inl e
        · exact Or.inr ⟨by omega,by omega,hq⟩
    · simp [walk, hi]; intro hij _; cases hj : q j <;> simp_all [mono i j hij]
def value (x v w : ℕ) := val (x,v,w)
theorem vmono {x v w X V W : ℕ} (hx : x ≤ X) (hv : v ≤ V) (hw : w ≤ W) : value x v w ≤ value X V W := by simp only [value,val]; gcongr
def xs (C : ℕ) := walk (fun x => decide (value x 0 0 ≤ C)) C 1
def vs (C x : ℕ) := walk (fun v => decide (value x v 0 ≤ C)) (C+1) 0
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
theorem bits {F : ℕ → ℕ} (h : Monotone F) (C n i j : ℕ) : j ∈ walk (fun a => decide (F a ≤ C)) n i ↔ i ≤ j ∧ j < i+n ∧ F j ≤ C := by
  rw [mem_walk]; simp
  intro a b hab; simp only [decide_eq_true_eq]; exact fun hb => (h hab).trans hb
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def guess (A x v : ℕ) := (Nat.sqrt (A / (x*(x+2*v)) + (x+v)^2) - (2*x+3*v))/2
theorem guess_val (x v w : ℕ) (hx : 0 < x) : guess (value x v w) x v = w := by
  have hp : 0 < x*(x+2*v) := by positivity
  have e : value x v w = (x+2*v+2*w)*(3*x+4*v+2*w)*(x*(x+2*v)) := by simp [value,val]; ring
  have sq : (x+2*v+2*w)*(3*x+4*v+2*w)+(x+v)^2 = (2*x+3*v+2*w)^2 := by ring
  unfold guess; rw [e,Nat.mul_div_cancel _ hp,sq]; have hs : ((2*x+3*v+2*w)^2).sqrt = 2*x+3*v+2*w := Nat.sqrt_eq' _
  rw [hs]; omega
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def shortRow (A x : ℕ) := (vs A x).filterMap fun v =>
  if A % (x*(x+2*v)) = 0 then
    let w := guess A x v
    if value x v w = A then some (x,v,w) else none
  else none
def shortPts (A : ℕ) := (xs A).flatMap (shortRow A)
theorem row_mem (A x : ℕ) (hx : 0 < x) (t : T) : t ∈ shortRow A x ↔ t.1 = x ∧ t.2.1 ∈ vs A x ∧ val t = A := by
  rcases t with ⟨i,v,w⟩
  simp only [shortRow,List.mem_filterMap]
  constructor
  · rintro ⟨b,hb,he⟩
    split at he <;> try contradiction
    split at he <;> try contradiction
    cases he; exact ⟨rfl,hb,by assumption⟩
  · rintro ⟨rfl,hv,hA⟩
    refine ⟨v,hv,?_⟩
    have hg : guess A i v = w := hA ▸ guess_val i v w hx
    have hd : i*(i+2*v) ∣ A := by rw [← hA]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    simp [Nat.mod_eq_zero_of_dvd hd,hg,value,hA]
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
theorem f_short (A : ℕ) : f A = (shortPts A).toFinset.card := by
  apply fiber_eq; rintro ⟨x,v,w⟩; simp only [List.mem_toFinset,shortPts,List.mem_flatMap]
  have X := bits (F := fun x => value x 0 0) (fun _ _ h => vmono h le_rfl le_rfl) A A 1
  have V := bits (F := fun v => value x v 0) (fun _ _ h => vmono le_rfl h le_rfl) A (A+1) 0
  constructor
  · rintro ⟨i,hi,hr⟩
    have hpos := ((X i).mp hi).1
    obtain ⟨rfl,_,eq⟩ := (row_mem A i hpos _).mp hr
    exact ⟨hpos,eq⟩
  · rintro ⟨hx,eq⟩; change 0 < x at hx
    have bd := side_bound x v w hx; rw [eq] at bd
    have Hv : value x v w ≤ A := eq.le
    refine ⟨x,(X x).mpr ⟨hx,by omega,(vmono le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans Hv⟩,(row_mem A x hx _).mpr ⟨rfl,(V v).mpr ⟨by omega,by omega,(vmono le_rfl le_rfl (Nat.zero_le _)).trans Hv⟩,eq⟩⟩
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
theorem count20 : f 226195200 = 42 := by rw [f_short]; decide +kernel
theorem count21 : f 230630400 = 52 := by rw [f_short]; decide +kernel
theorem count22 : f 372556800 = 55 := by rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
structure Ranked (A k n : ℕ) : Prop where
  freq : f A = k
  recd : IsRecord A
  index : Nat.count IsRecord A = n

theorem Ranked.next {A B k l n : ℕ} (h : Ranked A k n) (hab : A < B) (hlt : k < l)
    (gap : ∀ t, A < t → t < B → f t ≤ k) (hb : f B = l) : Ranked B l (n+1) := by
  refine ⟨hb, ⟨by omega, ?_⟩, ?_⟩
  · intro t ht
    rcases lt_trichotomy t A with ht' | rfl | ht'
    · exact (h.recd.2 t ht').trans (by rw [h.freq,hb]; exact hlt)
    · rwa [h.freq,hb]
    · exact (gap t ht' ht).trans_lt (hb.symm ▸ hlt)
  · have hn := Nat.count_succ_eq_succ_count h.recd
    rw [← h.index, ← hn]
    apply le_antisymm _ (Nat.count_monotone IsRecord hab)
    by_contra! hc
    obtain ⟨t, ⟨ht,ht'⟩, hr⟩ := Nat.exists_of_count_lt_count hc
    have hi := hr.2 A ht
    have hj := gap t ht ht'
    rw [h.freq] at hi
    omega

theorem Ranked.term {A k n : ℕ} (h : Ranked A k n) : a (n+1) = A := by
  unfold a
  rw [Nat.add_sub_cancel, ← h.index]
  exact Nat.nth_count h.recd
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
theorem guess_mono {A B : ℕ} (h : A ≤ B) (x v : ℕ) : guess A x v ≤ guess B x v := by
  unfold guess; exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sqrt_le_sqrt (Nat.add_le_add_right (Nat.div_le_div_right h) _)) _)
def window (L H : ℕ) : List T := (xs H).flatMap fun x => (vs H x).flatMap fun v =>
  let g := guess L x v
  (walk (fun w => decide (value x v w ≤ H)) (H+1) g).map fun w => (x,v,w)
theorem in_window {L H x v w : ℕ} (hx : 0 < x) (lo : L ≤ value x v w) (hi : value x v w ≤ H) : (x,v,w) ∈ window L H := by
  have hb := (side_bound x v w hx).trans hi
  have hg := guess_mono lo x v
  rw [guess_val x v w hx] at hg
  simp only [window,List.mem_flatMap,List.mem_map]
  refine ⟨x,?_,v,?_,w,?_,rfl⟩
  · apply (bits (F := fun x => value x 0 0) (fun _ _ h => vmono h le_rfl le_rfl) H H 1 x).mpr
    exact ⟨hx, by omega, (vmono le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans hi⟩
  · apply (bits (F := fun v => value x v 0) (fun _ _ h => vmono le_rfl h le_rfl) H (H+1) 0 v).mpr
    exact ⟨Nat.zero_le _,by omega,(vmono le_rfl le_rfl (Nat.zero_le _)).trans hi⟩
  · apply (bits (F := fun w => value x v w) (fun _ _ h => vmono le_rfl le_rfl h) H (H+1) (guess L x v) w).mpr
    exact ⟨hg,by omega,hi⟩
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def capCheck (k : ℕ) : ℕ → List ℕ → Bool
  | 0, l => decide (l.length ≤ k)
  | b+1,l => if l.length ≤ k then true else
    capCheck k b (l.filter fun n => n.testBit b) && capCheck k b (l.filter fun n => !(n.testBit b))
theorem cap_sound (k b : ℕ) (l : List ℕ) (h : capCheck k b l) (a : ℕ) : l.count a ≤ k := by
  induction b generalizing l with
  | zero => exact (List.count_le_length ..).trans (of_decide_eq_true h)
  | succ b ih =>
    simp only [capCheck] at h
    split at h
    · exact (List.count_le_length ..).trans (by assumption)
    · obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      cases ha : a.testBit b
      · simpa [List.count_filter,ha] using ih _ h₂
      · simpa [List.count_filter,ha] using ih _ h₁
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def areas (L H : ℕ) := (window L H).map val
theorem f_cap {L H A k b : ℕ} (hl : L ≤ A) (hh : A ≤ H) (hc : capCheck k b (areas L H)) : f A ≤ k := by
  let l := (window L H).filter (fun p => val p == A && decide (0 < p.1))
  have eq : f A = l.toFinset.card := by
    apply fiber_eq; rintro ⟨x,v,w⟩; simp only [l,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨_,e,h⟩; exact ⟨h,e⟩
    · rintro ⟨hx,e⟩; exact ⟨in_window hx (show L ≤ val (x,v,w) by simpa only [e] using hl) (show val (x,v,w) ≤ H by simpa only [e] using hh),e,hx⟩
  rw [eq]
  apply le_trans (List.toFinset_card_le l)
  refine le_trans ?_ (cap_sound k b _ hc A)
  simp only [areas,List.count_eq_length_filter,List.filter_map,List.length_map]
  unfold l
  simp only [Function.comp_def]
  simp_rw [Bool.and_comm (val _ == A)]
  rw [← List.filter_filter]
  exact List.length_filter_le ..
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r1 : Ranked 3 1 0 := by
  have c : f 3 = 1 := by rw [f_short]; decide +kernel
  have h0 : ∀ B < 3, f B ≤ 0 := fun B h => f_cap (Nat.zero_le _) (show B ≤ 2 by omega) (b := 2) (by decide +kernel)
  refine ⟨c, ⟨by decide, fun B h => by have := h0 B h; omega⟩, Nat.count_of_forall_not ?_⟩
  intro t ht hr
  have := hr.2 0 hr.1
  have := h0 t ht
  omega
theorem r2 : Ranked 63 2 1 := by
  apply r1.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 4 ≤ t by omega) (show t ≤ 62 by omega) (b := 6) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r3 : Ranked 1575 3 2 := by
  apply r2.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 64 ≤ t by omega) (show t ≤ 1574 by omega) (b := 11) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r4 : Ranked 5760 4 3 := by
  apply r3.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 1576 ≤ t by omega) (show t ≤ 5759 by omega) (b := 13) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r5 : Ranked 24255 5 4 := by
  apply r4.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 5761 ≤ t by omega) (show t ≤ 24254 by omega) (b := 15) (by decide +kernel)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r6 : Ranked 51975 6 5 := by
  apply r5.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 24256 ≤ t by omega) (show t ≤ 51974 by omega) (b := 16) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r7 : Ranked 80640 7 6 := by
  apply r6.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 51976 ≤ t by omega) (show t ≤ 80639 by omega) (b := 17) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r8 : Ranked 172800 8 7 := by
  apply r7.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 80641 ≤ t by omega) (show t ≤ 172799 by omega) (b := 18) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r9 : Ranked 322560 9 8 := by
  apply r8.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 172801 ≤ t by omega) (show t ≤ 322559 by omega) (b := 19) (by decide +kernel)
  · rw [f_short]; decide +kernel
theorem r10 : Ranked 403200 11 9 := by
  apply r9.next (by decide) (by decide)
  · intro t ht ht'; exact f_cap (show 322561 ≤ t by omega) (show t ≤ 403199 by omega) (b := 19) (by decide +kernel)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
-- A computational proposal only: the endpoint inequalities must still check.
def quickGuess (A x v : ℕ) : ℕ :=
  let n := A/(x*(x+2*v))+(x+v)^2
  let seed := 1 <<< (n.log2 / 2 + 1)
  let step := fun (q : ℕ) => (q+n/q)/2
  let g := step (step (step (step seed)))
  let r := if n < g*g then g-1 else g
  (r-(2*x+3*v))/2

end OMA.S_oeis_a331012
namespace OMA.S_oeis_a331012
end OMA.S_oeis_a331012
namespace OMA.S_oeis_a331012
def fastStart (L x v : ℕ) : ℕ :=
  let g := quickGuess L x v
  let j := if value x v g < L then g + 1 else g
  if j = 0 ∨ value x v (j-1) < L then j else 0

def fastRow (L H x v : ℕ) : List T :=
  let a := fastStart L x v
  (walk (fun w => decide (value x v w ≤ H)) (H+1) a).map (fun w => (x,v,w))
def fastPts (L H : ℕ) : List T :=
  (xs H).flatMap fun x => (vs H x).flatMap (fastRow L H x)

theorem fastCover {L H x v w : ℕ} (hx : 0 < x) (lo : L ≤ value x v w) (hi : value x v w ≤ H) : (x,v,w) ∈ fastPts L H := by
  have bound := (side_bound x v w hx).trans hi
  let j := if value x v (quickGuess L x v) < L then quickGuess L x v + 1 else quickGuess L x v
  have start : fastStart L x v ≤ w := by
    change (if j = 0 ∨ value x v (j-1) < L then j else 0) ≤ w
    split
    next h =>
      rcases h with h | h
      · omega
      · by_contra! bad
        have hle := vmono (x:=x) (v:=v) le_rfl le_rfl (show w ≤ j - 1 by omega)
        omega
    next => omega
  simp only [fastPts,fastRow,List.mem_flatMap,List.mem_map]
  refine ⟨x,?_,v,?_,w,?_,rfl⟩
  · apply (bits (F := fun x => value x 0 0) (fun _ _ h => vmono h le_rfl le_rfl) H H 1 x).mpr
    exact ⟨hx,by omega,(vmono le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans hi⟩
  · apply (bits (F := fun v => value x v 0) (fun _ _ h => vmono le_rfl h le_rfl) H (H+1) 0 v).mpr
    exact ⟨by omega,by omega,(vmono le_rfl le_rfl (Nat.zero_le _)).trans hi⟩
  · apply (bits (F := fun w => value x v w) (fun _ _ h => vmono le_rfl le_rfl h) H (H+1) (fastStart L x v) w).mpr
    exact ⟨start,by omega,hi⟩
end OMA.S_oeis_a331012
namespace OMA.S_oeis_a331012

def spare (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::bs => (if b.testBit i then 0 else 1) + spare i bs

def putBucket (i : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | b::bs => if b.testBit i then (putBucket i bs).map (b :: ·) else some ((b ||| (2^i)) :: bs)

theorem put_le (i j : ℕ) (bs cs : List ℕ) (h : putBucket i bs = some cs) :
    spare j cs + (if i = j then 1 else 0) ≤ spare j bs := by
  induction bs generalizing cs with
  | nil => simp [putBucket] at h
  | cons b bs ih =>
    simp only [putBucket] at h
    split at h
    · cases e : putBucket i bs with
      | none => simp [e] at h
      | some ds => simp [e] at h; subst cs; have := ih ds e; simp only [spare]; omega
    · simp only [Option.some.injEq] at h; subst cs
      simp only [spare,Nat.testBit_or,Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst j; simp_all
      · simp [hij]

def bucketRun (p : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | a::as, bs => match putBucket (a%p) bs with
    | none => false
    | some cs => bucketRun p as cs

theorem run_le (p a : ℕ) (l bs : List ℕ) (h : bucketRun p l bs) : l.count a ≤ spare (a%p) bs := by
  induction l generalizing bs with
  | nil => simp
  | cons x xs ih =>
    simp only [bucketRun] at h
    cases e : putBucket (x%p) bs with
    | none => simp [e] at h
    | some cs =>
      simp only [e] at h
      have H := ih cs h
      have D := put_le (x%p) (a%p) bs cs e
      by_cases E : x = a
      · subst x; simp at D ⊢; omega
      · simp [E]; omega

theorem spare_zero (k i : ℕ) : spare i (List.replicate k 0) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,spare,ih,Nat.add_comm]
theorem bitmapCap {L H A k p : ℕ} (hl : L ≤ A) (hh : A ≤ H) (hb : bucketRun p ((fastPts L H).map val) (List.replicate k 0)) : f A ≤ k := by
  let l := (fastPts L H).filter (fun p => val p == A && decide (0 < p.1))
  have eq : f A = l.toFinset.card := by
    apply fiber_eq; rintro ⟨x,v,w⟩; simp only [l,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨_,e,h⟩; exact ⟨h,e⟩
    · rintro ⟨hx,e⟩; exact ⟨fastCover hx (show L ≤ value x v w by simpa only [value,e] using hl) (show value x v w ≤ H by simpa only [value,e] using hh),e,hx⟩
  rw [eq]
  apply le_trans (List.toFinset_card_le l)
  refine le_trans ?_ (show ((fastPts L H).map val).count A ≤ k from (run_le p A _ _ hb).trans_eq (spare_zero k _))
  simp only [List.count_eq_length_filter,List.filter_map,List.length_map,l,Function.comp_def]
  simp_rw [Bool.and_comm (val _ == A)]
  rw [← List.filter_filter]
  exact List.length_filter_le ..
end OMA.S_oeis_a331012
namespace OMA.S_oeis_a331012
def walkBind (q : ℕ → Bool) (emit : ℕ → List ℕ → List ℕ) : ℕ → ℕ → List ℕ → List ℕ
 | 0, _, acc => acc
 | n+1, i, acc => if q i then emit i (walkBind q emit n (i+1) acc) else acc
theorem walkBind_eq (q : ℕ → Bool) (emit : ℕ → List ℕ → List ℕ) (f : ℕ → List ℕ)
 (h : ∀ i a, emit i a = f i ++ a) (n i : ℕ) (acc : List ℕ) : walkBind q emit n i acc = (walk q n i).flatMap f ++ acc := by
 induction n generalizing i acc with
 | zero => simp [walkBind, walk]
 | succ n ih => by_cases e : q i <;> simp [walkBind,walk,e,h,ih,List.append_assoc]
def fused (L H : ℕ) := walkBind (fun x => decide (value x 0 0 ≤ H)) (fun x => walkBind (fun v => decide (value x v 0 ≤ H)) (fun v => walkBind (fun w => decide (value x v w ≤ H)) (fun w acc => value x v w :: acc) (H+1) (fastStart L x v)) (H+1) 0) H 1 []
theorem fused_eq (L H : ℕ) : fused L H = (fastPts L H).map val := by
 simp only [fused, fastPts, fastRow, xs, vs, List.map_flatMap, List.map_map]
 rw [walkBind_eq (f := fun x => ((walk (fun v => decide (value x v 0 ≤ H)) (H+1) 0).flatMap (fun v => (walk (fun w => decide (value x v w ≤ H)) (H+1) (fastStart L x v)).map (value x v))))]
 · simp [Function.comp_def,value]; rfl
 · intro x a
   apply walkBind_eq
   intro v b
   rw [walkBind_eq (f := fun w => [value x v w])]
   · simp only [List.append_cancel_right_eq]; generalize walk _ _ _ = l; induction l <;> simp_all
   · simp
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
def digit (z i : ℕ) := z / 64^i % 64
theorem digit_succ (z i : ℕ) : digit z (i+1) = digit (z/64) i := by
 simp [digit,pow_succ',Nat.div_div_eq_div_mul]
theorem digit_sub (i j z : ℕ) (h : digit z i ≠ 0) : digit (z-64^i) j + (if i=j then 1 else 0) ≤ digit z j := by
 induction i generalizing j z with
 | zero =>
   change z / 64^0 % 64 ≠ 0 at h
   simp only [pow_zero,Nat.div_one] at h ⊢
   cases j with
   | zero => simp [digit]; omega
   | succ j => simp only [digit_succ, Nat.zero_ne_add_one, ite_false,Nat.add_zero]; have E : (z-1)/64 = z/64 := by omega
               rw [E]
 | succ i ih =>
   rw [digit_succ] at h
   have hz : 64^i ≤ z/64 := by
     by_contra! e; exact h (by simp [digit,Nat.div_eq_of_lt e])
   have hz' : 64 * 64^i ≤ z := by omega
   rw [pow_succ']
   cases j with
   | zero => simp only [Nat.succ_ne_zero,ite_false,Nat.add_zero,digit,pow_zero,Nat.div_one]; omega
   | succ j => simp only [digit_succ,Nat.succ.injEq]; have E : (z-64*64^i)/64 = z/64-64^i := by omega
               rw [E]; exact ih _ _ h
def slotRun (p : ℕ) : List ℕ → ℕ → Bool
 | [], _ => true
 | a::as, z => let i := 6*(a%p); if (z >>> i) % 64 = 0 then false else slotRun p as (z - (1 <<< i))
theorem decPow (i : ℕ) : 2^(6*i) = 64^i := by rw [pow_mul]; rfl
theorem slot_le (p a : ℕ) (l : List ℕ) (z : ℕ) (h : slotRun p l z) : l.count a ≤ digit z (a%p) := by
 induction l generalizing z with
 | nil => simp
 | cons x xs ih =>
   simp only [slotRun, Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul,decPow] at h
   split at h
   · contradiction
   next e =>
     have D := digit_sub (x%p) (a%p) z e
     have K := ih _ h
     by_cases E : x=a
     · subst x; simp only [List.count_cons_self]; simp only [ite_true] at D; omega
     · simp [E]; omega

def seed64 (p k : ℕ) := k*((64^p-1)/63)
theorem geo64 (p : ℕ) : 64^p = 63*((64^p-1)/63)+1 := by
 induction p with
 | zero => decide
 | succ n ih => rw [pow_succ]; omega
theorem digit_seed (p k i : ℕ) (hk : k<64) : digit (seed64 p k) i ≤ k := by
 induction p generalizing i with
 | zero => simp [seed64,digit]
 | succ p ih =>
   have E : seed64 (p+1) k = 64 * seed64 p k + k := by
     simp only [seed64,pow_succ]; have := geo64 p
     have e : (64^p*64-1)/63 = 64*((64^p-1)/63)+1 := by omega
     rw [e]; ring
   rw [E]; cases i with
   | zero => simp [digit]; omega
   | succ i => rw [digit_succ]; have e : (64*seed64 p k+k)/64 = seed64 p k := by omega
               rw [e]; apply ih
theorem slotCap {L H A k p : ℕ} (hl : L ≤ A) (hh : A ≤ H) (hk : k<64) (hb : slotRun p (fused L H) (seed64 p k)) : f A ≤ k := by
  let l := (fastPts L H).filter (fun p => val p == A && decide (0 < p.1))
  have eq : f A = l.toFinset.card := by
    apply fiber_eq; rintro ⟨x,v,w⟩; simp only [l,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨_,e,h⟩; exact ⟨h,e⟩
    · rintro ⟨hx,e⟩; exact ⟨fastCover hx (show L ≤ value x v w by simpa only [value,e] using hl) (show value x v w ≤ H by simpa only [value,e] using hh),e,hx⟩
  rw [eq]
  apply le_trans (List.toFinset_card_le l)
  refine le_trans ?_ (show ((fastPts L H).map val).count A ≤ k from (slot_le p A _ _ (by rwa [← fused_eq])).trans (digit_seed p k _ hk))
  simp only [List.count_eq_length_filter,List.filter_map,List.length_map,l,Function.comp_def]
  simp_rw [Bool.and_comm (val _ == A)]
  rw [← List.filter_filter]
  exact List.length_filter_le ..
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp11x0_bound_scan : bucketRun 32749 (fused 403201 1195200) (List.replicate 11 0) := by decide +kernel
theorem Grp11x0_bound (t : ℕ) (hl : 403201 ≤ t) (hu : t ≤ 1195200) : f t ≤ 11 := bitmapCap (p := 32749) hl hu (by rw [← fused_eq]; exact Grp11x0_bound_scan)
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp11x1_bound_scan : slotRun 1021 (fused 1195201 1209599) (seed64 1021 11) := by decide +kernel
theorem Grp11x1_bound (t : ℕ) (hl : 1195201 ≤ t) (hu : t ≤ 1209599) : f t ≤ 11 := slotCap (p := 1021) hl hu (by decide) Grp11x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r11 : Ranked 1209600 13 10 := by
  apply r10.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 1195200
    · exact Grp11x0_bound _ (by omega) h0
    exact Grp11x1_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp12x0_bound_scan : slotRun 8191 (fused 1209601 2145024) (seed64 8191 13) := by decide +kernel
theorem Grp12x0_bound (t : ℕ) (hl : 1209601 ≤ t) (hu : t ≤ 2145024) : f t ≤ 13 := slotCap (p := 8191) hl hu (by decide) Grp12x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp12x1_bound_scan : slotRun 2039 (fused 2145025 2822399) (seed64 2039 13) := by decide +kernel
theorem Grp12x1_bound (t : ℕ) (hl : 2145025 ≤ t) (hu : t ≤ 2822399) : f t ≤ 13 := slotCap (p := 2039) hl hu (by decide) Grp12x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r12 : Ranked 2822400 15 11 := by
  apply r11.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 2145024
    · exact Grp12x0_bound _ (by omega) h0
    exact Grp12x1_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp13x0_bound_scan : slotRun 4093 (fused 2822401 3914675) (seed64 4093 15) := by decide +kernel
theorem Grp13x0_bound (t : ℕ) (hl : 2822401 ≤ t) (hu : t ≤ 3914675) : f t ≤ 15 := slotCap (p := 4093) hl hu (by decide) Grp13x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp13x1_bound_scan : slotRun 2039 (fused 3914676 4435199) (seed64 2039 15) := by decide +kernel
theorem Grp13x1_bound (t : ℕ) (hl : 3914676 ≤ t) (hu : t ≤ 4435199) : f t ≤ 15 := slotCap (p := 2039) hl hu (by decide) Grp13x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r13 : Ranked 4435200 17 12 := by
  apply r12.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 3914675
    · exact Grp13x0_bound _ (by omega) h0
    exact Grp13x1_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp14x0_bound_scan : slotRun 4093 (fused 4435201 5626035) (seed64 4093 17) := by decide +kernel
theorem Grp14x0_bound (t : ℕ) (hl : 4435201 ≤ t) (hu : t ≤ 5626035) : f t ≤ 17 := slotCap (p := 4093) hl hu (by decide) Grp14x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp14x1_bound_scan : slotRun 4093 (fused 5626036 6870975) (seed64 4093 17) := by decide +kernel
theorem Grp14x1_bound (t : ℕ) (hl : 5626036 ≤ t) (hu : t ≤ 6870975) : f t ≤ 17 := slotCap (p := 4093) hl hu (by decide) Grp14x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp14x2_bound_scan : slotRun 8191 (fused 6870976 8164800) (seed64 8191 17) := by decide +kernel
theorem Grp14x2_bound (t : ℕ) (hl : 6870976 ≤ t) (hu : t ≤ 8164800) : f t ≤ 17 := slotCap (p := 8191) hl hu (by decide) Grp14x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp14x3_bound_scan : slotRun 2039 (fused 8164801 8870399) (seed64 2039 17) := by decide +kernel
theorem Grp14x3_bound (t : ℕ) (hl : 8164801 ≤ t) (hu : t ≤ 8870399) : f t ≤ 17 := slotCap (p := 2039) hl hu (by decide) Grp14x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r14 : Ranked 8870400 19 13 := by
  apply r13.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 5626035
    · exact Grp14x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 6870975
    · exact Grp14x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 8164800
    · exact Grp14x2_bound _ (by omega) h2
    exact Grp14x3_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp15x0_bound_scan : slotRun 4093 (fused 8870401 10235615) (seed64 4093 19) := by decide +kernel
theorem Grp15x0_bound (t : ℕ) (hl : 8870401 ≤ t) (hu : t ≤ 10235615) : f t ≤ 19 := slotCap (p := 4093) hl hu (by decide) Grp15x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp15x1_bound_scan : slotRun 4093 (fused 10235616 11648000) (seed64 4093 19) := by decide +kernel
theorem Grp15x1_bound (t : ℕ) (hl : 10235616 ≤ t) (hu : t ≤ 11648000) : f t ≤ 19 := slotCap (p := 4093) hl hu (by decide) Grp15x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp15x2_bound_scan : slotRun 2039 (fused 11648001 13095423) (seed64 2039 19) := by decide +kernel
theorem Grp15x2_bound (t : ℕ) (hl : 11648001 ≤ t) (hu : t ≤ 13095423) : f t ≤ 19 := slotCap (p := 2039) hl hu (by decide) Grp15x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp15x3_bound_scan : slotRun 8191 (fused 13095424 14573559) (seed64 8191 19) := by decide +kernel
theorem Grp15x3_bound (t : ℕ) (hl : 13095424 ≤ t) (hu : t ≤ 14573559) : f t ≤ 19 := slotCap (p := 8191) hl hu (by decide) Grp15x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp15x4_bound_scan : slotRun 8191 (fused 14573560 15523199) (seed64 8191 19) := by decide +kernel
theorem Grp15x4_bound (t : ℕ) (hl : 14573560 ≤ t) (hu : t ≤ 15523199) : f t ≤ 19 := slotCap (p := 8191) hl hu (by decide) Grp15x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r15 : Ranked 15523200 20 14 := by
  apply r14.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 10235615
    · exact Grp15x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 11648000
    · exact Grp15x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 13095423
    · exact Grp15x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 14573559
    · exact Grp15x3_bound _ (by omega) h3
    exact Grp15x4_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp16x0_bound_scan : slotRun 4093 (fused 15523201 17054499) (seed64 4093 20) := by decide +kernel
theorem Grp16x0_bound (t : ℕ) (hl : 15523201 ≤ t) (hu : t ≤ 17054499) : f t ≤ 20 := slotCap (p := 4093) hl hu (by decide) Grp16x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp16x1_bound_scan : slotRun 2039 (fused 17054500 17740799) (seed64 2039 20) := by decide +kernel
theorem Grp16x1_bound (t : ℕ) (hl : 17054500 ≤ t) (hu : t ≤ 17740799) : f t ≤ 20 := slotCap (p := 2039) hl hu (by decide) Grp16x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r16 : Ranked 17740800 26 15 := by
  apply r15.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 17054499
    · exact Grp16x0_bound _ (by omega) h0
    exact Grp16x1_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x0_bound_scan : slotRun 1021 (fused 17740801 19322303) (seed64 1021 26) := by decide +kernel
theorem Grp17x0_bound (t : ℕ) (hl : 17740801 ≤ t) (hu : t ≤ 19322303) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x1_bound_scan : slotRun 2039 (fused 19322304 20923175) (seed64 2039 26) := by decide +kernel
theorem Grp17x1_bound (t : ℕ) (hl : 19322304 ≤ t) (hu : t ≤ 20923175) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x2_bound_scan : slotRun 1021 (fused 20923176 22562499) (seed64 1021 26) := by decide +kernel
theorem Grp17x2_bound (t : ℕ) (hl : 20923176 ≤ t) (hu : t ≤ 22562499) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x3_bound_scan : slotRun 1021 (fused 22562500 24219648) (seed64 1021 26) := by decide +kernel
theorem Grp17x3_bound (t : ℕ) (hl : 22562500 ≤ t) (hu : t ≤ 24219648) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x4_bound_scan : slotRun 1021 (fused 24219649 25908099) (seed64 1021 26) := by decide +kernel
theorem Grp17x4_bound (t : ℕ) (hl : 24219649 ≤ t) (hu : t ≤ 25908099) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x5_bound_scan : slotRun 2039 (fused 25908100 27622080) (seed64 2039 26) := by decide +kernel
theorem Grp17x5_bound (t : ℕ) (hl : 25908100 ≤ t) (hu : t ≤ 27622080) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x5_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x6_bound_scan : slotRun 1021 (fused 27622081 29355075) (seed64 1021 26) := by decide +kernel
theorem Grp17x6_bound (t : ℕ) (hl : 27622081 ≤ t) (hu : t ≤ 29355075) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x6_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x7_bound_scan : slotRun 1021 (fused 29355076 31119231) (seed64 1021 26) := by decide +kernel
theorem Grp17x7_bound (t : ℕ) (hl : 29355076 ≤ t) (hu : t ≤ 31119231) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x7_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x8_bound_scan : slotRun 4093 (fused 31119232 32900175) (seed64 4093 26) := by decide +kernel
theorem Grp17x8_bound (t : ℕ) (hl : 31119232 ≤ t) (hu : t ≤ 32900175) : f t ≤ 26 := slotCap (p := 4093) hl hu (by decide) Grp17x8_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x9_bound_scan : slotRun 8191 (fused 32900176 34698375) (seed64 8191 26) := by decide +kernel
theorem Grp17x9_bound (t : ℕ) (hl : 32900176 ≤ t) (hu : t ≤ 34698375) : f t ≤ 26 := slotCap (p := 8191) hl hu (by decide) Grp17x9_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x10_bound_scan : slotRun 1021 (fused 34698376 36514800) (seed64 1021 26) := by decide +kernel
theorem Grp17x10_bound (t : ℕ) (hl : 34698376 ≤ t) (hu : t ≤ 36514800) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x10_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x11_bound_scan : slotRun 2039 (fused 36514801 38366055) (seed64 2039 26) := by decide +kernel
theorem Grp17x11_bound (t : ℕ) (hl : 36514801 ≤ t) (hu : t ≤ 38366055) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x11_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x12_bound_scan : slotRun 2039 (fused 38366056 40219200) (seed64 2039 26) := by decide +kernel
theorem Grp17x12_bound (t : ℕ) (hl : 38366056 ≤ t) (hu : t ≤ 40219200) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x12_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x13_bound_scan : slotRun 2039 (fused 40219201 42108975) (seed64 2039 26) := by decide +kernel
theorem Grp17x13_bound (t : ℕ) (hl : 40219201 ≤ t) (hu : t ≤ 42108975) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x13_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x14_bound_scan : slotRun 2039 (fused 42108976 44010371) (seed64 2039 26) := by decide +kernel
theorem Grp17x14_bound (t : ℕ) (hl : 42108976 ≤ t) (hu : t ≤ 44010371) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x14_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x15_bound_scan : slotRun 2039 (fused 44010372 45926595) (seed64 2039 26) := by decide +kernel
theorem Grp17x15_bound (t : ℕ) (hl : 44010372 ≤ t) (hu : t ≤ 45926595) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x15_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x16_bound_scan : slotRun 1021 (fused 45926596 47865251) (seed64 1021 26) := by decide +kernel
theorem Grp17x16_bound (t : ℕ) (hl : 45926596 ≤ t) (hu : t ≤ 47865251) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x16_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x17_bound_scan : slotRun 2039 (fused 47865252 49812480) (seed64 2039 26) := by decide +kernel
theorem Grp17x17_bound (t : ℕ) (hl : 47865252 ≤ t) (hu : t ≤ 49812480) : f t ≤ 26 := slotCap (p := 2039) hl hu (by decide) Grp17x17_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp17x18_bound_scan : slotRun 1021 (fused 49812481 51789888) (seed64 1021 26) := by decide +kernel
theorem Grp17x18_bound (t : ℕ) (hl : 49812481 ≤ t) (hu : t ≤ 51789888) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x18_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp17x19_bound_scan : slotRun 1021 (fused 51789889 53222399) (seed64 1021 26) := by decide +kernel
theorem Grp17x19_bound (t : ℕ) (hl : 51789889 ≤ t) (hu : t ≤ 53222399) : f t ≤ 26 := slotCap (p := 1021) hl hu (by decide) Grp17x19_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r17 : Ranked 53222400 30 16 := by
  apply r16.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 19322303
    · exact Grp17x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 20923175
    · exact Grp17x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 22562499
    · exact Grp17x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 24219648
    · exact Grp17x3_bound _ (by omega) h3
    by_cases h4 : t ≤ 25908099
    · exact Grp17x4_bound _ (by omega) h4
    by_cases h5 : t ≤ 27622080
    · exact Grp17x5_bound _ (by omega) h5
    by_cases h6 : t ≤ 29355075
    · exact Grp17x6_bound _ (by omega) h6
    by_cases h7 : t ≤ 31119231
    · exact Grp17x7_bound _ (by omega) h7
    by_cases h8 : t ≤ 32900175
    · exact Grp17x8_bound _ (by omega) h8
    by_cases h9 : t ≤ 34698375
    · exact Grp17x9_bound _ (by omega) h9
    by_cases h10 : t ≤ 36514800
    · exact Grp17x10_bound _ (by omega) h10
    by_cases h11 : t ≤ 38366055
    · exact Grp17x11_bound _ (by omega) h11
    by_cases h12 : t ≤ 40219200
    · exact Grp17x12_bound _ (by omega) h12
    by_cases h13 : t ≤ 42108975
    · exact Grp17x13_bound _ (by omega) h13
    by_cases h14 : t ≤ 44010371
    · exact Grp17x14_bound _ (by omega) h14
    by_cases h15 : t ≤ 45926595
    · exact Grp17x15_bound _ (by omega) h15
    by_cases h16 : t ≤ 47865251
    · exact Grp17x16_bound _ (by omega) h16
    by_cases h17 : t ≤ 49812480
    · exact Grp17x17_bound _ (by omega) h17
    by_cases h18 : t ≤ 51789888
    · exact Grp17x18_bound _ (by omega) h18
    exact Grp17x19_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x0_bound_scan : slotRun 1021 (fused 53222401 55226655) (seed64 1021 30) := by decide +kernel
theorem Grp18x0_bound (t : ℕ) (hl : 53222401 ≤ t) (hu : t ≤ 55226655) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x1_bound_scan : slotRun 1021 (fused 55226656 57239811) (seed64 1021 30) := by decide +kernel
theorem Grp18x1_bound (t : ℕ) (hl : 55226656 ≤ t) (hu : t ≤ 57239811) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x2_bound_scan : slotRun 1021 (fused 57239812 59270400) (seed64 1021 30) := by decide +kernel
theorem Grp18x2_bound (t : ℕ) (hl : 57239812 ≤ t) (hu : t ≤ 59270400) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x3_bound_scan : slotRun 1021 (fused 59270401 61323603) (seed64 1021 30) := by decide +kernel
theorem Grp18x3_bound (t : ℕ) (hl : 59270401 ≤ t) (hu : t ≤ 61323603) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x4_bound_scan : slotRun 1021 (fused 61323604 63393408) (seed64 1021 30) := by decide +kernel
theorem Grp18x4_bound (t : ℕ) (hl : 61323604 ≤ t) (hu : t ≤ 63393408) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x5_bound_scan : slotRun 1021 (fused 63393409 65470464) (seed64 1021 30) := by decide +kernel
theorem Grp18x5_bound (t : ℕ) (hl : 63393409 ≤ t) (hu : t ≤ 65470464) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x5_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x6_bound_scan : slotRun 2039 (fused 65470465 67558400) (seed64 2039 30) := by decide +kernel
theorem Grp18x6_bound (t : ℕ) (hl : 65470465 ≤ t) (hu : t ≤ 67558400) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x6_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x7_bound_scan : slotRun 1021 (fused 67558401 69672960) (seed64 1021 30) := by decide +kernel
theorem Grp18x7_bound (t : ℕ) (hl : 67558401 ≤ t) (hu : t ≤ 69672960) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x7_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x8_bound_scan : slotRun 2039 (fused 69672961 71792640) (seed64 2039 30) := by decide +kernel
theorem Grp18x8_bound (t : ℕ) (hl : 69672961 ≤ t) (hu : t ≤ 71792640) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x8_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x9_bound_scan : slotRun 1021 (fused 71792641 73930431) (seed64 1021 30) := by decide +kernel
theorem Grp18x9_bound (t : ℕ) (hl : 71792641 ≤ t) (hu : t ≤ 73930431) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x9_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x10_bound_scan : slotRun 1021 (fused 73930432 76083840) (seed64 1021 30) := by decide +kernel
theorem Grp18x10_bound (t : ℕ) (hl : 73930432 ≤ t) (hu : t ≤ 76083840) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x10_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x11_bound_scan : slotRun 1021 (fused 76083841 78249015) (seed64 1021 30) := by decide +kernel
theorem Grp18x11_bound (t : ℕ) (hl : 76083841 ≤ t) (hu : t ≤ 78249015) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x11_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x12_bound_scan : slotRun 2039 (fused 78249016 80424768) (seed64 2039 30) := by decide +kernel
theorem Grp18x12_bound (t : ℕ) (hl : 78249016 ≤ t) (hu : t ≤ 80424768) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x12_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x13_bound_scan : slotRun 1021 (fused 80424769 82612224) (seed64 1021 30) := by decide +kernel
theorem Grp18x13_bound (t : ℕ) (hl : 80424769 ≤ t) (hu : t ≤ 82612224) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x13_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x14_bound_scan : slotRun 1021 (fused 82612225 84823475) (seed64 1021 30) := by decide +kernel
theorem Grp18x14_bound (t : ℕ) (hl : 82612225 ≤ t) (hu : t ≤ 84823475) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x14_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x15_bound_scan : slotRun 1021 (fused 84823476 87048975) (seed64 1021 30) := by decide +kernel
theorem Grp18x15_bound (t : ℕ) (hl : 84823476 ≤ t) (hu : t ≤ 87048975) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x15_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x16_bound_scan : slotRun 1021 (fused 87048976 89275095) (seed64 1021 30) := by decide +kernel
theorem Grp18x16_bound (t : ℕ) (hl : 87048976 ≤ t) (hu : t ≤ 89275095) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x16_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x17_bound_scan : slotRun 2039 (fused 89275096 91520000) (seed64 2039 30) := by decide +kernel
theorem Grp18x17_bound (t : ℕ) (hl : 89275096 ≤ t) (hu : t ≤ 91520000) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x17_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x18_bound_scan : slotRun 1021 (fused 91520001 93772800) (seed64 1021 30) := by decide +kernel
theorem Grp18x18_bound (t : ℕ) (hl : 91520001 ≤ t) (hu : t ≤ 93772800) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x18_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x19_bound_scan : slotRun 1021 (fused 93772801 96039375) (seed64 1021 30) := by decide +kernel
theorem Grp18x19_bound (t : ℕ) (hl : 93772801 ≤ t) (hu : t ≤ 96039375) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x19_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x20_bound_scan : slotRun 1021 (fused 96039376 98318079) (seed64 1021 30) := by decide +kernel
theorem Grp18x20_bound (t : ℕ) (hl : 96039376 ≤ t) (hu : t ≤ 98318079) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x20_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x21_bound_scan : slotRun 1021 (fused 98318080 100611251) (seed64 1021 30) := by decide +kernel
theorem Grp18x21_bound (t : ℕ) (hl : 98318080 ≤ t) (hu : t ≤ 100611251) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x21_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x22_bound_scan : slotRun 1021 (fused 100611252 102925823) (seed64 1021 30) := by decide +kernel
theorem Grp18x22_bound (t : ℕ) (hl : 100611252 ≤ t) (hu : t ≤ 102925823) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x22_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x23_bound_scan : slotRun 1021 (fused 102925824 105241383) (seed64 1021 30) := by decide +kernel
theorem Grp18x23_bound (t : ℕ) (hl : 102925824 ≤ t) (hu : t ≤ 105241383) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x23_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x24_bound_scan : slotRun 1021 (fused 105241384 107555139) (seed64 1021 30) := by decide +kernel
theorem Grp18x24_bound (t : ℕ) (hl : 105241384 ≤ t) (hu : t ≤ 107555139) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x24_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x25_bound_scan : slotRun 1021 (fused 107555140 109900800) (seed64 1021 30) := by decide +kernel
theorem Grp18x25_bound (t : ℕ) (hl : 107555140 ≤ t) (hu : t ≤ 109900800) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x25_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x26_bound_scan : slotRun 2039 (fused 109900801 112254720) (seed64 2039 30) := by decide +kernel
theorem Grp18x26_bound (t : ℕ) (hl : 109900801 ≤ t) (hu : t ≤ 112254720) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x26_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x27_bound_scan : slotRun 2039 (fused 112254721 114605651) (seed64 2039 30) := by decide +kernel
theorem Grp18x27_bound (t : ℕ) (hl : 112254721 ≤ t) (hu : t ≤ 114605651) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x27_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x28_bound_scan : slotRun 1021 (fused 114605652 116979200) (seed64 1021 30) := by decide +kernel
theorem Grp18x28_bound (t : ℕ) (hl : 114605652 ≤ t) (hu : t ≤ 116979200) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x28_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x29_bound_scan : slotRun 1021 (fused 116979201 119356895) (seed64 1021 30) := by decide +kernel
theorem Grp18x29_bound (t : ℕ) (hl : 116979201 ≤ t) (hu : t ≤ 119356895) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x29_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x30_bound_scan : slotRun 2039 (fused 119356896 121757823) (seed64 2039 30) := by decide +kernel
theorem Grp18x30_bound (t : ℕ) (hl : 119356896 ≤ t) (hu : t ≤ 121757823) : f t ≤ 30 := slotCap (p := 2039) hl hu (by decide) Grp18x30_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp18x31_bound_scan : slotRun 1021 (fused 121757824 124158375) (seed64 1021 30) := by decide +kernel
theorem Grp18x31_bound (t : ℕ) (hl : 121757824 ≤ t) (hu : t ≤ 124158375) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x31_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp18x32_bound_scan : slotRun 1021 (fused 124158376 125798399) (seed64 1021 30) := by decide +kernel
theorem Grp18x32_bound (t : ℕ) (hl : 124158376 ≤ t) (hu : t ≤ 125798399) : f t ≤ 30 := slotCap (p := 1021) hl hu (by decide) Grp18x32_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r18 : Ranked 125798400 34 17 := by
  apply r17.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 55226655
    · exact Grp18x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 57239811
    · exact Grp18x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 59270400
    · exact Grp18x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 61323603
    · exact Grp18x3_bound _ (by omega) h3
    by_cases h4 : t ≤ 63393408
    · exact Grp18x4_bound _ (by omega) h4
    by_cases h5 : t ≤ 65470464
    · exact Grp18x5_bound _ (by omega) h5
    by_cases h6 : t ≤ 67558400
    · exact Grp18x6_bound _ (by omega) h6
    by_cases h7 : t ≤ 69672960
    · exact Grp18x7_bound _ (by omega) h7
    by_cases h8 : t ≤ 71792640
    · exact Grp18x8_bound _ (by omega) h8
    by_cases h9 : t ≤ 73930431
    · exact Grp18x9_bound _ (by omega) h9
    by_cases h10 : t ≤ 76083840
    · exact Grp18x10_bound _ (by omega) h10
    by_cases h11 : t ≤ 78249015
    · exact Grp18x11_bound _ (by omega) h11
    by_cases h12 : t ≤ 80424768
    · exact Grp18x12_bound _ (by omega) h12
    by_cases h13 : t ≤ 82612224
    · exact Grp18x13_bound _ (by omega) h13
    by_cases h14 : t ≤ 84823475
    · exact Grp18x14_bound _ (by omega) h14
    by_cases h15 : t ≤ 87048975
    · exact Grp18x15_bound _ (by omega) h15
    by_cases h16 : t ≤ 89275095
    · exact Grp18x16_bound _ (by omega) h16
    by_cases h17 : t ≤ 91520000
    · exact Grp18x17_bound _ (by omega) h17
    by_cases h18 : t ≤ 93772800
    · exact Grp18x18_bound _ (by omega) h18
    by_cases h19 : t ≤ 96039375
    · exact Grp18x19_bound _ (by omega) h19
    by_cases h20 : t ≤ 98318079
    · exact Grp18x20_bound _ (by omega) h20
    by_cases h21 : t ≤ 100611251
    · exact Grp18x21_bound _ (by omega) h21
    by_cases h22 : t ≤ 102925823
    · exact Grp18x22_bound _ (by omega) h22
    by_cases h23 : t ≤ 105241383
    · exact Grp18x23_bound _ (by omega) h23
    by_cases h24 : t ≤ 107555139
    · exact Grp18x24_bound _ (by omega) h24
    by_cases h25 : t ≤ 109900800
    · exact Grp18x25_bound _ (by omega) h25
    by_cases h26 : t ≤ 112254720
    · exact Grp18x26_bound _ (by omega) h26
    by_cases h27 : t ≤ 114605651
    · exact Grp18x27_bound _ (by omega) h27
    by_cases h28 : t ≤ 116979200
    · exact Grp18x28_bound _ (by omega) h28
    by_cases h29 : t ≤ 119356895
    · exact Grp18x29_bound _ (by omega) h29
    by_cases h30 : t ≤ 121757823
    · exact Grp18x30_bound _ (by omega) h30
    by_cases h31 : t ≤ 124158375
    · exact Grp18x31_bound _ (by omega) h31
    exact Grp18x32_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp19x0_bound_scan : slotRun 1021 (fused 125798401 128233455) (seed64 1021 34) := by decide +kernel
theorem Grp19x0_bound (t : ℕ) (hl : 125798401 ≤ t) (hu : t ≤ 128233455) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp19x1_bound_scan : slotRun 1021 (fused 128233456 130656240) (seed64 1021 34) := by decide +kernel
theorem Grp19x1_bound (t : ℕ) (hl : 128233456 ≤ t) (hu : t ≤ 130656240) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp19x2_bound_scan : slotRun 1021 (fused 130656241 133086591) (seed64 1021 34) := by decide +kernel
theorem Grp19x2_bound (t : ℕ) (hl : 130656241 ≤ t) (hu : t ≤ 133086591) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp19x3_bound_scan : slotRun 1021 (fused 133086592 135533775) (seed64 1021 34) := by decide +kernel
theorem Grp19x3_bound (t : ℕ) (hl : 133086592 ≤ t) (hu : t ≤ 135533775) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp19x4_bound_scan : slotRun 1021 (fused 135533776 138009456) (seed64 1021 34) := by decide +kernel
theorem Grp19x4_bound (t : ℕ) (hl : 135533776 ≤ t) (hu : t ≤ 138009456) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp19x5_bound_scan : slotRun 4093 (fused 138009457 140469888) (seed64 4093 34) := by decide +kernel
theorem Grp19x5_bound (t : ℕ) (hl : 138009457 ≤ t) (hu : t ≤ 140469888) : f t ≤ 34 := slotCap (p := 4093) hl hu (by decide) Grp19x5_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp19x6_bound_scan : slotRun 1021 (fused 140469889 142953255) (seed64 1021 34) := by decide +kernel
theorem Grp19x6_bound (t : ℕ) (hl : 140469889 ≤ t) (hu : t ≤ 142953255) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x6_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp19x7_bound_scan : slotRun 2039 (fused 142953256 145434915) (seed64 2039 34) := by decide +kernel
theorem Grp19x7_bound (t : ℕ) (hl : 142953256 ≤ t) (hu : t ≤ 145434915) : f t ≤ 34 := slotCap (p := 2039) hl hu (by decide) Grp19x7_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp19x8_bound_scan : slotRun 1021 (fused 145434916 146764799) (seed64 1021 34) := by decide +kernel
theorem Grp19x8_bound (t : ℕ) (hl : 145434916 ≤ t) (hu : t ≤ 146764799) : f t ≤ 34 := slotCap (p := 1021) hl hu (by decide) Grp19x8_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r19 : Ranked 146764800 35 18 := by
  apply r18.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 128233455
    · exact Grp19x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 130656240
    · exact Grp19x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 133086591
    · exact Grp19x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 135533775
    · exact Grp19x3_bound _ (by omega) h3
    by_cases h4 : t ≤ 138009456
    · exact Grp19x4_bound _ (by omega) h4
    by_cases h5 : t ≤ 140469888
    · exact Grp19x5_bound _ (by omega) h5
    by_cases h6 : t ≤ 142953255
    · exact Grp19x6_bound _ (by omega) h6
    by_cases h7 : t ≤ 145434915
    · exact Grp19x7_bound _ (by omega) h7
    exact Grp19x8_bound _ (by omega) (by omega)
  · rw [f_short]; decide +kernel
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x0_bound_scan : slotRun 1021 (fused 146764801 149267391) (seed64 1021 35) := by decide +kernel
theorem Grp20x0_bound (t : ℕ) (hl : 146764801 ≤ t) (hu : t ≤ 149267391) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x1_bound_scan : slotRun 1021 (fused 149267392 151769088) (seed64 1021 35) := by decide +kernel
theorem Grp20x1_bound (t : ℕ) (hl : 149267392 ≤ t) (hu : t ≤ 151769088) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x2_bound_scan : slotRun 1021 (fused 151769089 154312560) (seed64 1021 35) := by decide +kernel
theorem Grp20x2_bound (t : ℕ) (hl : 151769089 ≤ t) (hu : t ≤ 154312560) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x3_bound_scan : slotRun 1021 (fused 154312561 156835200) (seed64 1021 35) := by decide +kernel
theorem Grp20x3_bound (t : ℕ) (hl : 154312561 ≤ t) (hu : t ≤ 156835200) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x4_bound_scan : slotRun 1021 (fused 156835201 159376256) (seed64 1021 35) := by decide +kernel
theorem Grp20x4_bound (t : ℕ) (hl : 156835201 ≤ t) (hu : t ≤ 159376256) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x5_bound_scan : slotRun 1021 (fused 159376257 161929335) (seed64 1021 35) := by decide +kernel
theorem Grp20x5_bound (t : ℕ) (hl : 159376257 ≤ t) (hu : t ≤ 161929335) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x5_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x6_bound_scan : slotRun 1021 (fused 161929336 164491635) (seed64 1021 35) := by decide +kernel
theorem Grp20x6_bound (t : ℕ) (hl : 161929336 ≤ t) (hu : t ≤ 164491635) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x6_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x7_bound_scan : slotRun 1021 (fused 164491636 167064128) (seed64 1021 35) := by decide +kernel
theorem Grp20x7_bound (t : ℕ) (hl : 164491636 ≤ t) (hu : t ≤ 167064128) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x7_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x8_bound_scan : slotRun 2039 (fused 167064129 169641815) (seed64 2039 35) := by decide +kernel
theorem Grp20x8_bound (t : ℕ) (hl : 167064129 ≤ t) (hu : t ≤ 169641815) : f t ≤ 35 := slotCap (p := 2039) hl hu (by decide) Grp20x8_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x9_bound_scan : slotRun 1021 (fused 169641816 172212480) (seed64 1021 35) := by decide +kernel
theorem Grp20x9_bound (t : ℕ) (hl : 169641816 ≤ t) (hu : t ≤ 172212480) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x9_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x10_bound_scan : slotRun 1021 (fused 172212481 174824375) (seed64 1021 35) := by decide +kernel
theorem Grp20x10_bound (t : ℕ) (hl : 172212481 ≤ t) (hu : t ≤ 174824375) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x10_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x11_bound_scan : slotRun 1021 (fused 174824376 177422336) (seed64 1021 35) := by decide +kernel
theorem Grp20x11_bound (t : ℕ) (hl : 174824376 ≤ t) (hu : t ≤ 177422336) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x11_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x12_bound_scan : slotRun 1021 (fused 177422337 180028800) (seed64 1021 35) := by decide +kernel
theorem Grp20x12_bound (t : ℕ) (hl : 177422337 ≤ t) (hu : t ≤ 180028800) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x12_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x13_bound_scan : slotRun 1021 (fused 180028801 182661479) (seed64 1021 35) := by decide +kernel
theorem Grp20x13_bound (t : ℕ) (hl : 180028801 ≤ t) (hu : t ≤ 182661479) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x13_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x14_bound_scan : slotRun 2039 (fused 182661480 185278016) (seed64 2039 35) := by decide +kernel
theorem Grp20x14_bound (t : ℕ) (hl : 182661480 ≤ t) (hu : t ≤ 185278016) : f t ≤ 35 := slotCap (p := 2039) hl hu (by decide) Grp20x14_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x15_bound_scan : slotRun 1021 (fused 185278017 187931520) (seed64 1021 35) := by decide +kernel
theorem Grp20x15_bound (t : ℕ) (hl : 185278017 ≤ t) (hu : t ≤ 187931520) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x15_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x16_bound_scan : slotRun 1021 (fused 187931521 190550415) (seed64 1021 35) := by decide +kernel
theorem Grp20x16_bound (t : ℕ) (hl : 187931521 ≤ t) (hu : t ≤ 190550415) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x16_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x17_bound_scan : slotRun 1021 (fused 190550416 193233600) (seed64 1021 35) := by decide +kernel
theorem Grp20x17_bound (t : ℕ) (hl : 190550416 ≤ t) (hu : t ≤ 193233600) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x17_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x18_bound_scan : slotRun 1021 (fused 193233601 195897735) (seed64 1021 35) := by decide +kernel
theorem Grp20x18_bound (t : ℕ) (hl : 193233601 ≤ t) (hu : t ≤ 195897735) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x18_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x19_bound_scan : slotRun 1021 (fused 195897736 198549183) (seed64 1021 35) := by decide +kernel
theorem Grp20x19_bound (t : ℕ) (hl : 195897736 ≤ t) (hu : t ≤ 198549183) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x19_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x20_bound_scan : slotRun 1021 (fused 198549184 201237095) (seed64 1021 35) := by decide +kernel
theorem Grp20x20_bound (t : ℕ) (hl : 198549184 ≤ t) (hu : t ≤ 201237095) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x20_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x21_bound_scan : slotRun 2039 (fused 201237096 203900375) (seed64 2039 35) := by decide +kernel
theorem Grp20x21_bound (t : ℕ) (hl : 201237096 ≤ t) (hu : t ≤ 203900375) : f t ≤ 35 := slotCap (p := 2039) hl hu (by decide) Grp20x21_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x22_bound_scan : slotRun 1021 (fused 203900376 206611776) (seed64 1021 35) := by decide +kernel
theorem Grp20x22_bound (t : ℕ) (hl : 203900376 ≤ t) (hu : t ≤ 206611776) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x22_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x23_bound_scan : slotRun 1021 (fused 206611777 209315939) (seed64 1021 35) := by decide +kernel
theorem Grp20x23_bound (t : ℕ) (hl : 206611777 ≤ t) (hu : t ≤ 209315939) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x23_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x24_bound_scan : slotRun 1021 (fused 209315940 212021040) (seed64 1021 35) := by decide +kernel
theorem Grp20x24_bound (t : ℕ) (hl : 209315940 ≤ t) (hu : t ≤ 212021040) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x24_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x25_bound_scan : slotRun 2039 (fused 212021041 214728759) (seed64 2039 35) := by decide +kernel
theorem Grp20x25_bound (t : ℕ) (hl : 212021041 ≤ t) (hu : t ≤ 214728759) : f t ≤ 35 := slotCap (p := 2039) hl hu (by decide) Grp20x25_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x26_bound_scan : slotRun 1021 (fused 214728760 217462595) (seed64 1021 35) := by decide +kernel
theorem Grp20x26_bound (t : ℕ) (hl : 214728760 ≤ t) (hu : t ≤ 217462595) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x26_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x27_bound_scan : slotRun 1021 (fused 217462596 220204656) (seed64 1021 35) := by decide +kernel
theorem Grp20x27_bound (t : ℕ) (hl : 217462596 ≤ t) (hu : t ≤ 220204656) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x27_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x28_bound_scan : slotRun 1021 (fused 220204657 222941763) (seed64 1021 35) := by decide +kernel
theorem Grp20x28_bound (t : ℕ) (hl : 220204657 ≤ t) (hu : t ≤ 222941763) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x28_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp20x29_bound_scan : slotRun 1021 (fused 222941764 225694080) (seed64 1021 35) := by decide +kernel
theorem Grp20x29_bound (t : ℕ) (hl : 222941764 ≤ t) (hu : t ≤ 225694080) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x29_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp20x30_bound_scan : slotRun 1021 (fused 225694081 226195199) (seed64 1021 35) := by decide +kernel
theorem Grp20x30_bound (t : ℕ) (hl : 225694081 ≤ t) (hu : t ≤ 226195199) : f t ≤ 35 := slotCap (p := 1021) hl hu (by decide) Grp20x30_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r20 : Ranked 226195200 42 19 := by
  apply r19.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 149267391
    · exact Grp20x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 151769088
    · exact Grp20x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 154312560
    · exact Grp20x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 156835200
    · exact Grp20x3_bound _ (by omega) h3
    by_cases h4 : t ≤ 159376256
    · exact Grp20x4_bound _ (by omega) h4
    by_cases h5 : t ≤ 161929335
    · exact Grp20x5_bound _ (by omega) h5
    by_cases h6 : t ≤ 164491635
    · exact Grp20x6_bound _ (by omega) h6
    by_cases h7 : t ≤ 167064128
    · exact Grp20x7_bound _ (by omega) h7
    by_cases h8 : t ≤ 169641815
    · exact Grp20x8_bound _ (by omega) h8
    by_cases h9 : t ≤ 172212480
    · exact Grp20x9_bound _ (by omega) h9
    by_cases h10 : t ≤ 174824375
    · exact Grp20x10_bound _ (by omega) h10
    by_cases h11 : t ≤ 177422336
    · exact Grp20x11_bound _ (by omega) h11
    by_cases h12 : t ≤ 180028800
    · exact Grp20x12_bound _ (by omega) h12
    by_cases h13 : t ≤ 182661479
    · exact Grp20x13_bound _ (by omega) h13
    by_cases h14 : t ≤ 185278016
    · exact Grp20x14_bound _ (by omega) h14
    by_cases h15 : t ≤ 187931520
    · exact Grp20x15_bound _ (by omega) h15
    by_cases h16 : t ≤ 190550415
    · exact Grp20x16_bound _ (by omega) h16
    by_cases h17 : t ≤ 193233600
    · exact Grp20x17_bound _ (by omega) h17
    by_cases h18 : t ≤ 195897735
    · exact Grp20x18_bound _ (by omega) h18
    by_cases h19 : t ≤ 198549183
    · exact Grp20x19_bound _ (by omega) h19
    by_cases h20 : t ≤ 201237095
    · exact Grp20x20_bound _ (by omega) h20
    by_cases h21 : t ≤ 203900375
    · exact Grp20x21_bound _ (by omega) h21
    by_cases h22 : t ≤ 206611776
    · exact Grp20x22_bound _ (by omega) h22
    by_cases h23 : t ≤ 209315939
    · exact Grp20x23_bound _ (by omega) h23
    by_cases h24 : t ≤ 212021040
    · exact Grp20x24_bound _ (by omega) h24
    by_cases h25 : t ≤ 214728759
    · exact Grp20x25_bound _ (by omega) h25
    by_cases h26 : t ≤ 217462595
    · exact Grp20x26_bound _ (by omega) h26
    by_cases h27 : t ≤ 220204656
    · exact Grp20x27_bound _ (by omega) h27
    by_cases h28 : t ≤ 222941763
    · exact Grp20x28_bound _ (by omega) h28
    by_cases h29 : t ≤ 225694080
    · exact Grp20x29_bound _ (by omega) h29
    exact Grp20x30_bound _ (by omega) (by omega)
  · exact count20
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp21x0_bound_scan : slotRun 1021 (fused 226195201 228948615) (seed64 1021 42) := by decide +kernel
theorem Grp21x0_bound (t : ℕ) (hl : 226195201 ≤ t) (hu : t ≤ 228948615) : f t ≤ 42 := slotCap (p := 1021) hl hu (by decide) Grp21x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp21x1_bound_scan : slotRun 1021 (fused 228948616 230630399) (seed64 1021 42) := by decide +kernel
theorem Grp21x1_bound (t : ℕ) (hl : 228948616 ≤ t) (hu : t ≤ 230630399) : f t ≤ 42 := slotCap (p := 1021) hl hu (by decide) Grp21x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r21 : Ranked 230630400 52 20 := by
  apply r20.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 228948615
    · exact Grp21x0_bound _ (by omega) h0
    exact Grp21x1_bound _ (by omega) (by omega)
  · exact count21
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x0_bound_scan : slotRun 1021 (fused 230630401 233424135) (seed64 1021 52) := by decide +kernel
theorem Grp22x0_bound (t : ℕ) (hl : 230630401 ≤ t) (hu : t ≤ 233424135) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x0_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x1_bound_scan : slotRun 1021 (fused 233424136 236187171) (seed64 1021 52) := by decide +kernel
theorem Grp22x1_bound (t : ℕ) (hl : 233424136 ≤ t) (hu : t ≤ 236187171) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x1_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x2_bound_scan : slotRun 1021 (fused 236187172 238972800) (seed64 1021 52) := by decide +kernel
theorem Grp22x2_bound (t : ℕ) (hl : 236187172 ≤ t) (hu : t ≤ 238972800) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x2_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x3_bound_scan : slotRun 1021 (fused 238972801 241768695) (seed64 1021 52) := by decide +kernel
theorem Grp22x3_bound (t : ℕ) (hl : 238972801 ≤ t) (hu : t ≤ 241768695) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x3_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x4_bound_scan : slotRun 1021 (fused 241768696 244557495) (seed64 1021 52) := by decide +kernel
theorem Grp22x4_bound (t : ℕ) (hl : 241768696 ≤ t) (hu : t ≤ 244557495) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x4_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x5_bound_scan : slotRun 1021 (fused 244557496 247376775) (seed64 1021 52) := by decide +kernel
theorem Grp22x5_bound (t : ℕ) (hl : 244557496 ≤ t) (hu : t ≤ 247376775) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x5_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x6_bound_scan : slotRun 1021 (fused 247376776 250192131) (seed64 1021 52) := by decide +kernel
theorem Grp22x6_bound (t : ℕ) (hl : 247376776 ≤ t) (hu : t ≤ 250192131) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x6_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x7_bound_scan : slotRun 1021 (fused 250192132 253007216) (seed64 1021 52) := by decide +kernel
theorem Grp22x7_bound (t : ℕ) (hl : 250192132 ≤ t) (hu : t ≤ 253007216) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x7_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x8_bound_scan : slotRun 1021 (fused 253007217 255830400) (seed64 1021 52) := by decide +kernel
theorem Grp22x8_bound (t : ℕ) (hl : 253007217 ≤ t) (hu : t ≤ 255830400) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x8_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x9_bound_scan : slotRun 1021 (fused 255830401 258666831) (seed64 1021 52) := by decide +kernel
theorem Grp22x9_bound (t : ℕ) (hl : 255830401 ≤ t) (hu : t ≤ 258666831) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x9_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x10_bound_scan : slotRun 1021 (fused 258666832 261511040) (seed64 1021 52) := by decide +kernel
theorem Grp22x10_bound (t : ℕ) (hl : 258666832 ≤ t) (hu : t ≤ 261511040) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x10_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x11_bound_scan : slotRun 1021 (fused 261511041 264342375) (seed64 1021 52) := by decide +kernel
theorem Grp22x11_bound (t : ℕ) (hl : 261511041 ≤ t) (hu : t ≤ 264342375) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x11_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x12_bound_scan : slotRun 1021 (fused 264342376 267213375) (seed64 1021 52) := by decide +kernel
theorem Grp22x12_bound (t : ℕ) (hl : 264342376 ≤ t) (hu : t ≤ 267213375) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x12_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x13_bound_scan : slotRun 1021 (fused 267213376 270084375) (seed64 1021 52) := by decide +kernel
theorem Grp22x13_bound (t : ℕ) (hl : 267213376 ≤ t) (hu : t ≤ 270084375) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x13_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x14_bound_scan : slotRun 1021 (fused 270084376 272920851) (seed64 1021 52) := by decide +kernel
theorem Grp22x14_bound (t : ℕ) (hl : 270084376 ≤ t) (hu : t ≤ 272920851) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x14_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x15_bound_scan : slotRun 1021 (fused 272920852 275832063) (seed64 1021 52) := by decide +kernel
theorem Grp22x15_bound (t : ℕ) (hl : 272920852 ≤ t) (hu : t ≤ 275832063) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x15_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x16_bound_scan : slotRun 1021 (fused 275832064 278706560) (seed64 1021 52) := by decide +kernel
theorem Grp22x16_bound (t : ℕ) (hl : 275832064 ≤ t) (hu : t ≤ 278706560) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x16_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x17_bound_scan : slotRun 1021 (fused 278706561 281593584) (seed64 1021 52) := by decide +kernel
theorem Grp22x17_bound (t : ℕ) (hl : 278706561 ≤ t) (hu : t ≤ 281593584) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x17_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x18_bound_scan : slotRun 1021 (fused 281593585 284487255) (seed64 1021 52) := by decide +kernel
theorem Grp22x18_bound (t : ℕ) (hl : 281593585 ≤ t) (hu : t ≤ 284487255) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x18_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x19_bound_scan : slotRun 1021 (fused 284487256 287393015) (seed64 1021 52) := by decide +kernel
theorem Grp22x19_bound (t : ℕ) (hl : 284487256 ≤ t) (hu : t ≤ 287393015) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x19_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x20_bound_scan : slotRun 1021 (fused 287393016 290304000) (seed64 1021 52) := by decide +kernel
theorem Grp22x20_bound (t : ℕ) (hl : 287393016 ≤ t) (hu : t ≤ 290304000) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x20_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x21_bound_scan : slotRun 1021 (fused 290304001 293216000) (seed64 1021 52) := by decide +kernel
theorem Grp22x21_bound (t : ℕ) (hl : 290304001 ≤ t) (hu : t ≤ 293216000) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x21_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x22_bound_scan : slotRun 1021 (fused 293216001 296150400) (seed64 1021 52) := by decide +kernel
theorem Grp22x22_bound (t : ℕ) (hl : 293216001 ≤ t) (hu : t ≤ 296150400) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x22_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x23_bound_scan : slotRun 1021 (fused 296150401 299067923) (seed64 1021 52) := by decide +kernel
theorem Grp22x23_bound (t : ℕ) (hl : 296150401 ≤ t) (hu : t ≤ 299067923) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x23_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x24_bound_scan : slotRun 1021 (fused 299067924 302022000) (seed64 1021 52) := by decide +kernel
theorem Grp22x24_bound (t : ℕ) (hl : 299067924 ≤ t) (hu : t ≤ 302022000) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x24_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x25_bound_scan : slotRun 1021 (fused 302022001 304962048) (seed64 1021 52) := by decide +kernel
theorem Grp22x25_bound (t : ℕ) (hl : 302022001 ≤ t) (hu : t ≤ 304962048) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x25_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x26_bound_scan : slotRun 1021 (fused 304962049 307922615) (seed64 1021 52) := by decide +kernel
theorem Grp22x26_bound (t : ℕ) (hl : 304962049 ≤ t) (hu : t ≤ 307922615) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x26_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x27_bound_scan : slotRun 1021 (fused 307922616 310861719) (seed64 1021 52) := by decide +kernel
theorem Grp22x27_bound (t : ℕ) (hl : 307922616 ≤ t) (hu : t ≤ 310861719) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x27_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x28_bound_scan : slotRun 1021 (fused 310861720 313815495) (seed64 1021 52) := by decide +kernel
theorem Grp22x28_bound (t : ℕ) (hl : 310861720 ≤ t) (hu : t ≤ 313815495) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x28_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x29_bound_scan : slotRun 1021 (fused 313815496 316797975) (seed64 1021 52) := by decide +kernel
theorem Grp22x29_bound (t : ℕ) (hl : 313815496 ≤ t) (hu : t ≤ 316797975) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x29_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x30_bound_scan : slotRun 1021 (fused 316797976 319765248) (seed64 1021 52) := by decide +kernel
theorem Grp22x30_bound (t : ℕ) (hl : 316797976 ≤ t) (hu : t ≤ 319765248) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x30_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x31_bound_scan : slotRun 1021 (fused 319765249 322754775) (seed64 1021 52) := by decide +kernel
theorem Grp22x31_bound (t : ℕ) (hl : 319765249 ≤ t) (hu : t ≤ 322754775) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x31_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x32_bound_scan : slotRun 1021 (fused 322754776 325721088) (seed64 1021 52) := by decide +kernel
theorem Grp22x32_bound (t : ℕ) (hl : 322754776 ≤ t) (hu : t ≤ 325721088) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x32_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x33_bound_scan : slotRun 1021 (fused 325721089 328734720) (seed64 1021 52) := by decide +kernel
theorem Grp22x33_bound (t : ℕ) (hl : 325721089 ≤ t) (hu : t ≤ 328734720) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x33_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x34_bound_scan : slotRun 1021 (fused 328734721 331739715) (seed64 1021 52) := by decide +kernel
theorem Grp22x34_bound (t : ℕ) (hl : 328734721 ≤ t) (hu : t ≤ 331739715) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x34_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x35_bound_scan : slotRun 1021 (fused 331739716 334740480) (seed64 1021 52) := by decide +kernel
theorem Grp22x35_bound (t : ℕ) (hl : 331739716 ≤ t) (hu : t ≤ 334740480) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x35_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x36_bound_scan : slotRun 1021 (fused 334740481 337756160) (seed64 1021 52) := by decide +kernel
theorem Grp22x36_bound (t : ℕ) (hl : 334740481 ≤ t) (hu : t ≤ 337756160) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x36_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x37_bound_scan : slotRun 1021 (fused 337756161 340750575) (seed64 1021 52) := by decide +kernel
theorem Grp22x37_bound (t : ℕ) (hl : 337756161 ≤ t) (hu : t ≤ 340750575) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x37_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x38_bound_scan : slotRun 1021 (fused 340750576 343779840) (seed64 1021 52) := by decide +kernel
theorem Grp22x38_bound (t : ℕ) (hl : 340750576 ≤ t) (hu : t ≤ 343779840) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x38_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x39_bound_scan : slotRun 1021 (fused 343779841 346803200) (seed64 1021 52) := by decide +kernel
theorem Grp22x39_bound (t : ℕ) (hl : 343779841 ≤ t) (hu : t ≤ 346803200) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x39_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x40_bound_scan : slotRun 1021 (fused 346803201 349848576) (seed64 1021 52) := by decide +kernel
theorem Grp22x40_bound (t : ℕ) (hl : 346803201 ≤ t) (hu : t ≤ 349848576) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x40_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x41_bound_scan : slotRun 1021 (fused 349848577 352894080) (seed64 1021 52) := by decide +kernel
theorem Grp22x41_bound (t : ℕ) (hl : 349848577 ≤ t) (hu : t ≤ 352894080) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x41_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x42_bound_scan : slotRun 1021 (fused 352894081 355942656) (seed64 1021 52) := by decide +kernel
theorem Grp22x42_bound (t : ℕ) (hl : 352894081 ≤ t) (hu : t ≤ 355942656) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x42_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x43_bound_scan : slotRun 1021 (fused 355942657 359024640) (seed64 1021 52) := by decide +kernel
theorem Grp22x43_bound (t : ℕ) (hl : 355942657 ≤ t) (hu : t ≤ 359024640) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x43_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x44_bound_scan : slotRun 1021 (fused 359024641 362042835) (seed64 1021 52) := by decide +kernel
theorem Grp22x44_bound (t : ℕ) (hl : 359024641 ≤ t) (hu : t ≤ 362042835) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x44_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x45_bound_scan : slotRun 1021 (fused 362042836 365133159) (seed64 1021 52) := by decide +kernel
theorem Grp22x45_bound (t : ℕ) (hl : 362042836 ≤ t) (hu : t ≤ 365133159) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x45_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x46_bound_scan : slotRun 1021 (fused 365133160 368179119) (seed64 1021 52) := by decide +kernel
theorem Grp22x46_bound (t : ℕ) (hl : 365133160 ≤ t) (hu : t ≤ 368179119) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x46_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
def Grp22x47_bound_scan : slotRun 1021 (fused 368179120 371259999) (seed64 1021 52) := by decide +kernel
theorem Grp22x47_bound (t : ℕ) (hl : 368179120 ≤ t) (hu : t ≤ 371259999) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x47_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem Grp22x48_bound_scan : slotRun 1021 (fused 371260000 372556799) (seed64 1021 52) := by decide +kernel
theorem Grp22x48_bound (t : ℕ) (hl : 371260000 ≤ t) (hu : t ≤ 372556799) : f t ≤ 52 := slotCap (p := 1021) hl hu (by decide) Grp22x48_bound_scan
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem r22 : Ranked 372556800 55 21 := by
  apply r21.next (by decide) (by decide)
  · intro t ht hu
    by_cases h0 : t ≤ 233424135
    · exact Grp22x0_bound _ (by omega) h0
    by_cases h1 : t ≤ 236187171
    · exact Grp22x1_bound _ (by omega) h1
    by_cases h2 : t ≤ 238972800
    · exact Grp22x2_bound _ (by omega) h2
    by_cases h3 : t ≤ 241768695
    · exact Grp22x3_bound _ (by omega) h3
    by_cases h4 : t ≤ 244557495
    · exact Grp22x4_bound _ (by omega) h4
    by_cases h5 : t ≤ 247376775
    · exact Grp22x5_bound _ (by omega) h5
    by_cases h6 : t ≤ 250192131
    · exact Grp22x6_bound _ (by omega) h6
    by_cases h7 : t ≤ 253007216
    · exact Grp22x7_bound _ (by omega) h7
    by_cases h8 : t ≤ 255830400
    · exact Grp22x8_bound _ (by omega) h8
    by_cases h9 : t ≤ 258666831
    · exact Grp22x9_bound _ (by omega) h9
    by_cases h10 : t ≤ 261511040
    · exact Grp22x10_bound _ (by omega) h10
    by_cases h11 : t ≤ 264342375
    · exact Grp22x11_bound _ (by omega) h11
    by_cases h12 : t ≤ 267213375
    · exact Grp22x12_bound _ (by omega) h12
    by_cases h13 : t ≤ 270084375
    · exact Grp22x13_bound _ (by omega) h13
    by_cases h14 : t ≤ 272920851
    · exact Grp22x14_bound _ (by omega) h14
    by_cases h15 : t ≤ 275832063
    · exact Grp22x15_bound _ (by omega) h15
    by_cases h16 : t ≤ 278706560
    · exact Grp22x16_bound _ (by omega) h16
    by_cases h17 : t ≤ 281593584
    · exact Grp22x17_bound _ (by omega) h17
    by_cases h18 : t ≤ 284487255
    · exact Grp22x18_bound _ (by omega) h18
    by_cases h19 : t ≤ 287393015
    · exact Grp22x19_bound _ (by omega) h19
    by_cases h20 : t ≤ 290304000
    · exact Grp22x20_bound _ (by omega) h20
    by_cases h21 : t ≤ 293216000
    · exact Grp22x21_bound _ (by omega) h21
    by_cases h22 : t ≤ 296150400
    · exact Grp22x22_bound _ (by omega) h22
    by_cases h23 : t ≤ 299067923
    · exact Grp22x23_bound _ (by omega) h23
    by_cases h24 : t ≤ 302022000
    · exact Grp22x24_bound _ (by omega) h24
    by_cases h25 : t ≤ 304962048
    · exact Grp22x25_bound _ (by omega) h25
    by_cases h26 : t ≤ 307922615
    · exact Grp22x26_bound _ (by omega) h26
    by_cases h27 : t ≤ 310861719
    · exact Grp22x27_bound _ (by omega) h27
    by_cases h28 : t ≤ 313815495
    · exact Grp22x28_bound _ (by omega) h28
    by_cases h29 : t ≤ 316797975
    · exact Grp22x29_bound _ (by omega) h29
    by_cases h30 : t ≤ 319765248
    · exact Grp22x30_bound _ (by omega) h30
    by_cases h31 : t ≤ 322754775
    · exact Grp22x31_bound _ (by omega) h31
    by_cases h32 : t ≤ 325721088
    · exact Grp22x32_bound _ (by omega) h32
    by_cases h33 : t ≤ 328734720
    · exact Grp22x33_bound _ (by omega) h33
    by_cases h34 : t ≤ 331739715
    · exact Grp22x34_bound _ (by omega) h34
    by_cases h35 : t ≤ 334740480
    · exact Grp22x35_bound _ (by omega) h35
    by_cases h36 : t ≤ 337756160
    · exact Grp22x36_bound _ (by omega) h36
    by_cases h37 : t ≤ 340750575
    · exact Grp22x37_bound _ (by omega) h37
    by_cases h38 : t ≤ 343779840
    · exact Grp22x38_bound _ (by omega) h38
    by_cases h39 : t ≤ 346803200
    · exact Grp22x39_bound _ (by omega) h39
    by_cases h40 : t ≤ 349848576
    · exact Grp22x40_bound _ (by omega) h40
    by_cases h41 : t ≤ 352894080
    · exact Grp22x41_bound _ (by omega) h41
    by_cases h42 : t ≤ 355942656
    · exact Grp22x42_bound _ (by omega) h42
    by_cases h43 : t ≤ 359024640
    · exact Grp22x43_bound _ (by omega) h43
    by_cases h44 : t ≤ 362042835
    · exact Grp22x44_bound _ (by omega) h44
    by_cases h45 : t ≤ 365133159
    · exact Grp22x45_bound _ (by omega) h45
    by_cases h46 : t ≤ 368179119
    · exact Grp22x46_bound _ (by omega) h46
    by_cases h47 : t ≤ 371259999
    · exact Grp22x47_bound _ (by omega) h47
    exact Grp22x48_bound _ (by omega) (by omega)
  · exact count22
end OMA.S_oeis_a331012

namespace OMA.S_oeis_a331012
open scoped Classical
theorem completeRoot : (a 20 = 226195200 ∧ f 226195200 = 42) ∧ (a 21 = 230630400 ∧ f 230630400 = 52) ∧ (a 22 = 372556800 ∧ f 372556800 = 55) := ⟨⟨r20.term,count20⟩,⟨r21.term,count21⟩,r22.term,count22⟩
end OMA.S_oeis_a331012

theorem OMA.solution : type_of% @OMA.S_oeis_a331012.main := OMA.S_oeis_a331012.completeRoot

end
end
