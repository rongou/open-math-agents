import OMAReductions.R_oeis_a228730_R1

-- Step oeis-a228730.R1.H2 of reduction oeis-a228730.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a228730.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a228730, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a228730).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# The greedy walk with palindromic consecutive sums

OEIS A228730, https://oeis.org/A228730. The Lean statement is by @PieLord757.
Thanks to @flash631 for the simultaneous reflection count in desk note 586436.
The argument below uses that count to amplify a hypothetical omission.

At scale L, at most v(L) visited points have a successor below L. At every
other visited point all reflections into [0,L) must have been visited.
A bounded signed sum of padded palindromes covers a long arithmetic progression.
Plünnecke–Ruzsa then gives expansion inside residue classes. Reversing the
decimal prefixes mixes these classes, yielding a two-step density decrease.
Once the density is small, the integer expansion bound beats the lower
bound on visits forced by the first crossing of each scale.
-/

/-! ## Padded decimal words, reflected prefixes and the digit identities -/

open OMA.S_oeis_a228730
open Finset
open scoped Pointwise
namespace PalWalk

def word : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, x => x%10 :: word d (x/10)

@[simp] theorem word_len (d x : ℕ) : (word d x).length = d := by
  induction d generalizing x <;> simp [word, *]

theorem word_lt (d x : ℕ) : ∀ z ∈ word d x, z < 10 := by
  induction d generalizing x with
  | zero => simp [word]
  | succ d ih =>
    simpa [word] using And.intro (Nat.mod_lt x (by decide : 0<10)) (ih (x/10))

theorem word_val {d x : ℕ} (hx : x < 10^d) : Nat.ofDigits 10 (word d x) = x := by
  induction d generalizing x with
  | zero => simp [word]; simp at hx; omega
  | succ d ih =>
    rw [word, Nat.ofDigits_cons, ih, Nat.mod_add_div]
    rw [pow_succ] at hx
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hx

theorem word_of {l : List ℕ} (hl : ∀ z ∈ l, z < 10) :
    word l.length (Nat.ofDigits 10 l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have ht := ih (fun z hz => hl z (by simp [hz]))
    rw [List.length_cons, word, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (by decide : 0 < 10),
      Nat.div_eq_of_lt ha, zero_add, ht]

def rev (d x : ℕ) := Nat.ofDigits 10 (word d x).reverse

theorem rev_lt (d x : ℕ) : rev d x < 10^d := by
  unfold rev
  simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
    (l := (word d x).reverse) (by simpa using word_lt d x)

theorem rev_rev {d x : ℕ} (hx : x < 10^d) : rev d (rev d x) = x := by
  have h := word_of (l := (word d x).reverse) (by simpa using word_lt d x)
  simp only [List.length_reverse,word_len] at h
  unfold rev
  rw [h,List.reverse_reverse, word_val hx]

theorem rev_inj {d x y : ℕ} (hx : x < 10^d) (hy : y < 10^d) (h : rev d x = rev d y) : x = y := by
  rw [← rev_rev hx, h, rev_rev hy]

theorem rev_succ (d x : ℕ) :
    rev (d+1) x = rev d (x/10) + 10^d*(x%10) := by
  simp [rev,word,Nat.ofDigits_append]

def Pad (d p : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = d ∧ (∀ z ∈ l, z < 10) ∧ l.reverse = l ∧ Nat.ofDigits 10 l = p

theorem Pad.lt {d p : ℕ} (h : Pad d p) : p < 10^d := by
  obtain ⟨l,rfl,hl,_,rfl⟩ := h
  exact Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hl

theorem pad_nil : Pad 0 0 := ⟨[],rfl,by simp,rfl,rfl⟩

theorem pad_dig {x : ℕ} (hx : x<10) : Pad 1 x := ⟨[x],rfl,by simpa,by simp,by simp⟩

theorem pad_zero (d : ℕ) : Pad d 0 := by
  refine ⟨List.replicate d 0,by simp,by simp,by simp,?_⟩
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, Nat.ofDigits_cons,ih]

theorem frame {d p a : ℕ} (hp : Pad d p) (ha : a<10) :
    Pad (d+2) (a+10*(p+10^d*a)) := by
  obtain ⟨l,rfl,hl,hr,rfl⟩ := hp
  refine ⟨a :: (l ++ [a]), by simp, ?_, by simp [hr], ?_⟩
  · simp [ha]; grind
  · simp [Nat.ofDigits_cons, Nat.ofDigits_append]

theorem twice_pal (l : List ℕ) (hl : ∀ z ∈ l, z < 10) :
    ∃ p q : ℕ, Pad l.length p ∧ Pad l.length q ∧
      p+q = Nat.ofDigits 10 l + Nat.ofDigits 10 l.reverse := by
  induction l using List.bidirectionalRec with
  | nil => exact ⟨0,0,pad_nil,pad_nil,rfl⟩
  | singleton a =>
    have h := pad_dig (x:=a) (hl a (by simp))
    exact ⟨a,a,h,h,by simp⟩
  | cons_append a l b ih =>
    obtain ⟨p,q,hp,hq,he⟩ := ih (fun z hz => hl z (by simp [hz]))
    have ha := frame hp (a:=a) (hl a (by simp))
    have hb := frame hq (a:=b) (hl b (by simp))
    rw [List.length_cons,List.length_append,List.length_singleton]
    refine ⟨_,_,ha,hb,?_⟩
    simp [Nat.ofDigits_cons,Nat.ofDigits_append]
    linarith

theorem pad_99 {d x : ℕ} (hx : x<10^d) :
    ∃ b c e f : ℕ, Pad (d+1) b ∧ Pad (d+1) c ∧ Pad (d+1) e ∧ Pad (d+1) f ∧
      10*(b+c) = 99*x+(e+f) := by
  let l := word d x
  have hl : ∀ z ∈ l, z < 10 := word_lt _ _
  have h1 := twice_pal (0 :: l) (by simp; grind)
  have h2 := twice_pal (l ++ [0]) (by simp; grind)
  have hlen : l.length = d := word_len _ _
  have hv : Nat.ofDigits 10 l = x := word_val hx
  simp [Nat.ofDigits_cons,Nat.ofDigits_append,hlen,hv] at h1 h2
  obtain ⟨b,hb,c,hc,he⟩ := h1
  obtain ⟨e,he',f,hf,hf'⟩ := h2
  exact ⟨b,c,e,f,hb,hc,he',hf,by linarith⟩

theorem leading {n u : ℕ} (hu : u<10^n) (hl : 10^n≤10*u) :
    (word n u ≠ []) ∧ ∀ h, (word n u).getLast h ≠ 0 := by
  have hh : 10^(word n u).length ≤ 10 * Nat.ofDigits 10 (word n u) := by
    rw [word_len, word_val hu]; exact hl
  have hw := word_lt n u
  generalize word n u = l at *
  induction l using List.reverseRecOn with
  | nil => simp at hh
  | append_singleton l a _ =>
    refine ⟨by simp, fun h he => ?_⟩
    rw [List.getLast_append_singleton] at he
    have hlt := Nat.ofDigits_lt_base_pow_length (l:=l) (by decide : 1<10)
      (fun z hz => hw z (by simp [hz]))
    simp [Nat.ofDigits_append,he,pow_succ] at hh
    omega

theorem sandwich {n d u p : ℕ} (hu : u<10^n) (hl : 10^n≤10*u) (hp : Pad d p) :
    IsPal (u*(10^n*10^d)+10^n*p+rev n u) := by
  obtain ⟨l,hLen,hlt,hr,rfl⟩ := hp
  have hword := word_lt n u
  obtain ⟨hn,hg⟩ := leading hu hl
  let w := (word n u).reverse ++ l ++ word n u
  have hd : Nat.digits 10 (Nat.ofDigits 10 w) = w := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro z hz
      simp [w] at hz
      grind
    · intro h
      unfold w
      rw [List.getLast_append_right hn]
      exact hg _
  have hval : u*(10^n*10^d)+10^n*Nat.ofDigits 10 l+rev n u = Nat.ofDigits 10 w := by
    simp [w,rev,Nat.ofDigits_append,word_val hu,hLen]
    ring
  unfold IsPal
  rw [hval,hd]
  simp [w,hr]

theorem palEven {n u : ℕ} (hu : u<10^n) (hl : 10^n≤10*u) :
    IsPal (u*10^n+rev n u) := by
  simpa using sandwich hu hl pad_nil

theorem palNines {d : ℕ} : IsPal (10^d-1) := by
  let l := List.replicate d (9 : ℕ)
  have he : Nat.ofDigits 10 l + 1 = 10^d := by
    unfold l
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
      omega
  have hp : Nat.digits 10 (10^d-1) = l := by
    rw [show 10^d-1=Nat.ofDigits 10 l by omega]
    apply Nat.digits_ofDigits _ (by decide)
    · simp [l]
    · intro h
      have hm := List.getLast_mem h
      have hg : l.getLast h = 9 := (List.mem_replicate.mp hm).2
      rw [hg]; decide
  simp [IsPal,hp,l]

theorem arbitrarily_large (x : ℕ) : ∃ y, x < y ∧ IsPal y := by
  have h := Nat.lt_two_pow_self (n:=x+2)
  have : 2^(x+2) ≤ (10:ℕ)^(x+2) := by gcongr; norm_num
  exact ⟨10^(x+2)-1,by omega, palNines⟩
end PalWalk

/-! ## The greedy rule and the global bound on exceptional successors -/

open OMA.S_oeis_a228730
open Finset
namespace PalWalk
noncomputable section
open scoped Classical

theorem pre_step (n : ℕ) : pre (n+1) = pre n ++ [a (n+1)] := by
  simp [a,pre]

theorem pre_mem (n x : ℕ) : x ∈ pre n ↔ ∃ i ≤ n, a i = x := by
  induction n with
  | zero => simp [pre,a,eq_comm]
  | succ n ih =>
    rw [pre_step, List.mem_append,ih,List.mem_singleton]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨_,le_rfl,h.symm⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.eq_or_lt_of_le hi with h'|h'
      · subst i; exact .inr h.symm
      · exact .inl ⟨i, by omega,h⟩

theorem greedy (n : ℕ) :
    IsLeast {y | y ∉ pre n ∧ IsPal (a n + y)} (a (n+1)) := by
  let S := {y | y ∉ pre n ∧ IsPal (a n + y)}
  have hS : S.Nonempty := by
    let T := (pre n).toFinset
    obtain ⟨p,hp,hpal⟩ := arbitrarily_large (a n + T.sup id)
    refine ⟨p - a n, ?_, by rwa [Nat.add_sub_of_le (by omega : a n ≤ p)]⟩
    intro hy
    have hmem : p - a n ∈ T := by simpa [T] using hy
    have hle : p - a n ≤ T.sup id := Finset.le_sup (f:=id) hmem
    omega
  have he : a (n+1) = sInf S := by simp [a,pre,S]
  rw [he]
  exact ⟨Nat.sInf_mem hS, fun _ h => Nat.sInf_le h⟩

theorem inj : Function.Injective a := by
  have h : ∀ i j : ℕ, i < j → a i ≠ a j := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (greedy j).1.1 ((pre_mem ..).2 ⟨i,by omega,he⟩)
  intro i j he
  rcases lt_trichotomy i j with hh|hh|hh
  · exact (h _ _ hh he).elim
  · exact hh
  · exact (h _ _ hh he.symm).elim

def vis (L : ℕ) : Finset ℕ := (range L).filter (· ∈ Set.range a)
def v (L : ℕ) := (vis L).card
def holes (L : ℕ) := range L \ vis L

def Good (L x : ℕ) : Prop := ∃ n, a n = x ∧ L ≤ a (n+1)

theorem mem_vis {x L : ℕ} : x ∈ vis L ↔ x < L ∧ x ∈ Set.range a := by
  simp [vis]
theorem mem_holes {x L : ℕ} : x ∈ holes L ↔ x < L ∧ x ∉ Set.range a := by
  simp [holes,mem_vis]; tauto

theorem v_le (L : ℕ) : v L ≤ L := by
  simpa [v,vis] using card_filter_le (range L) (· ∈ Set.range a)

theorem holes_add (L : ℕ) : (holes L).card + v L = L := by
  unfold holes v vis
  rw [card_sdiff_add_card_eq_card (filter_subset _ _), card_range]

theorem Good.hit {L x y : ℕ} (h : Good L x) (hy : y<L) (hp : IsPal (x+y)) :
    y ∈ vis L := by
  obtain ⟨n,rfl,he⟩ := h
  refine mem_vis.mpr ⟨hy, ?_⟩
  by_cases h' : y ∈ pre n
  · obtain ⟨i,_,hi⟩ := (pre_mem ..).mp h'
    exact ⟨_,hi⟩
  · have := (greedy n).2 (show y ∈ {y | y ∉ pre n ∧ IsPal (a n + y)} from ⟨h',hp⟩)
    omega

theorem Good.seen {L x : ℕ} (h : Good L x) : x ∈ Set.range a := by
  obtain ⟨i,hi,_⟩ := h
  exact ⟨_,hi⟩

theorem bad_card {L : ℕ} (T : Finset ℕ)
    (h : ∀ x ∈ T, x ∈ Set.range a ∧ ¬Good L x) : T.card ≤ v L := by
  have he : ∀ x ∈ T, ∃ i, a i = x ∧ a (i+1) < L := by
    intro x hx
    obtain ⟨⟨i,hi⟩,hg⟩ := h x hx
    exact ⟨i,hi,lt_of_not_ge (fun h' => hg ⟨_,hi,h'⟩)⟩
  choose! f hf using he
  apply card_le_card_of_injOn (fun x => a (f x+1))
  · intro x hx; exact mem_vis.mpr ⟨(hf x hx).2,_,rfl⟩
  · intro x hx y hy hxy
    have hh : f x = f y := Nat.succ.inj (inj hxy)
    exact (hf x hx).1.symm.trans ((congrArg a hh).trans (hf y hy).1)

theorem bad_or_hole {L M : ℕ} (T : Finset ℕ)
    (h : ∀ x ∈ T, x<M ∧ ¬Good L x) : T.card ≤ (holes M).card + v L := by
  have hb : (T \ holes M).card ≤ v L := by
    apply bad_card
    intro x hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    exact ⟨by by_contra h'; exact hn (mem_holes.mpr ⟨(h x hm).1,h'⟩), (h x hm).2⟩
  have : T.card ≤ (T \ holes M).card + (holes M).card := card_le_card_sdiff_add_card
  omega

theorem first (L : ℕ) (hL : 0<L) : ∃ x<L, Good L x := by
  have he : ∃ i, L ≤ a i := by
    by_contra! h
    have : (range (L+1)).card ≤ (range L).card :=
      card_le_card_of_injOn a (fun i _ => mem_range.mpr (h i)) inj.injOn
    simp at this
  have h := Nat.find_spec he
  have hmin : ∀ {i : ℕ}, i < Nat.find he → ¬L≤a i := fun {_} hi => Nat.find_min he hi
  generalize Nat.find he = i at h hmin
  cases i with
  | zero => simp [a,pre] at h; omega
  | succ i => exact ⟨a i, lt_of_not_ge (hmin (Nat.lt_succ_self i)), i,rfl,h⟩
end
end PalWalk

/-! ## First crossings and simultaneous reflections of omissions -/

open OMA.S_oeis_a228730 Finset
namespace PalWalk
noncomputable section
open scoped Classical

theorem count_hits {A C D E x L : ℕ} (h : Good L x) (hx : x ≤ C*D)
    (hu : (C+A)*D ≤ x+L) (hf : ∀ i<A, E ≤ D ∧
        ∃ p, p<E ∧ IsPal ((C+i)*D + p)) : A ≤ v L := by
  choose! p hp using fun i hi => (hf i hi).2
  let F := fun i => (C+i)*D+p i-x
  have hv : ∀ i ∈ range A, x + F i = (C+i)*D + p i ∧ F i ∈ vis L := by
    intro i hi
    have hit := mem_range.mp hi
    have hD := (hf i hit).1
    obtain ⟨hlt,hp'⟩ := hp i hit
    have hle : x ≤ (C+i)*D + p i := by rw [add_mul]; omega
    have hhi : (C+i+1)*D ≤ (C+A)*D := Nat.mul_le_mul_right D (by omega)
    rw [add_mul,one_mul] at hhi
    have he : x + F i = (C+i)*D+p i := Nat.add_sub_of_le hle
    exact ⟨he,h.hit (by omega) (by rwa [he])⟩
  have ht : ∀ i ∈ range A, ∀ j, i<j → (C+i)*D+p i < (C+j)*D+p j := by
    intro i hi j hj
    have hle : (C+i+1)*D ≤ (C+j)*D := Nat.mul_le_mul_right D (by omega)
    rw [add_mul,one_mul] at hle
    have := (hf i (mem_range.mp hi)).1
    have := (hp i (mem_range.mp hi)).1
    omega
  suffices (range A).card ≤ (vis L).card by simpa [v] using this
  apply card_le_card_of_injOn F (fun i hi => (hv i hi).2)
  intro i hi j hj he
  have h1 := (hv i hi).1
  have h2 := (hv j hj).1
  rcases lt_trichotomy i j with h'|h'|h'
  · have := ht i hi j h'; omega
  · exact h'
  · have := ht j hj i h'; omega

theorem visit_lower (s : ℕ) :
    10^s ≤ v (10^(2*s+3)) := by
  let Q := 10^s
  have hq : 0<Q := by unfold Q; positivity
  have hl : 10^(2*s+3) = 1000*Q*Q := by
    rw [two_mul,pow_add,pow_add]
    unfold Q
    ring
  rw [hl]
  change Q ≤ _
  obtain ⟨x,hx,hg⟩ := first (1000*Q*Q) (by positivity)
  have hh : 10^(s+1) = 10*Q := by rw [pow_succ,mul_comm]
  have h2 : 10^(s+2) = 100*Q := by rw [pow_succ,hh]; ring
  by_cases h : x ≤ 500*Q*Q
  · refine count_hits (C:=6*Q) (D:=100*Q) (E:=10*Q) hg
        (by nlinarith) (by nlinarith) ?_
    intro i hi
    change i<Q at hi
    refine ⟨by omega,rev (s+1) (6*Q+i),by rw [← hh]; exact rev_lt ..,?_⟩
    have hpal := sandwich (u:=6*Q+i) (n:=s+1) (by omega) (by omega) (pad_zero 1)
    rw [hh] at hpal
    convert hpal using 1
    ring
  · refine count_hits (C:=10*Q) (D:=100*Q) (E:=100*Q) hg
        (by nlinarith) (by nlinarith) ?_
    intro i hi
    change i<Q at hi
    refine ⟨le_rfl,rev (s+2) (10*Q+i),by rw [← h2]; exact rev_lt ..,?_⟩
    rw [← h2]
    exact palEven (by omega) (by omega)


theorem reflections {d U M : ℕ} (hu : U=10^(d+1)) (hm : M≤U) :
    10^d*(holes M).card ≤ (holes (U*U)).card + M := by
  let t := 10^d
  have hU : U = 10*t := by rw [hu,pow_succ,mul_comm]
  have ht : 0<t := by unfold t; positivity
  let P := fun i : ℕ => (2*t+2*i)*U + rev (d+1) (2*t+2*i)
  have hq : ∀ i<t, IsPal (P i) ∧ U ≤ P i ∧ P i < U*U := by
    intro i hi
    have hr := rev_lt (d+1) (2*t+2*i)
    have hP := palEven (n:=d+1) (u:=2*t+2*i) (by omega) (by omega)
    have hhi : (2*t+2*i+1)*U ≤ U*U := Nat.mul_le_mul_right _ (by omega)
    have hlo : 1*U ≤ (2*t+2*i)*U := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul _ 1,one_mul] at hhi
    unfold P
    rw [← hu] at hP
    exact ⟨hP,by omega,by omega⟩
  have hsep : ∀ i j : ℕ, i<j → P i + U < P j := by
    intro i j hij
    have hr := rev_lt (d+1) (2*t+2*i)
    have hhi : (2*t+2*i+2)*U ≤ (2*t+2*j)*U := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul _ 2] at hhi
    unfold P
    omega
  let T := range t ×ˢ holes M
  let F := fun z : ℕ × ℕ => P z.1 - z.2
  have hi : Set.InjOn F ↑T := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy he
    simp only [T,mem_coe,mem_product,mem_range,mem_holes] at hx hy
    specialize hq i hx.1
    change P i - x = P j - y at he
    rcases lt_trichotomy i j with h|h|h
    · have := hsep i j h; omega
    · subst j; congr 1; omega
    · have := hsep j i h; omega
  have he : (T.image F).card ≤ (holes (U*U)).card + v M := by
    apply bad_or_hole
    intro x hx
    obtain ⟨⟨i,y⟩,hy,rfl⟩ := mem_image.mp hx
    simp only [T,mem_product,mem_range,mem_holes] at hy
    obtain ⟨hp,hlo,hhi⟩ := hq i hy.1
    change P i-y < _ ∧ ¬Good _ (P i-y)
    refine ⟨by omega,fun hg => hy.2.2 ?_⟩
    exact (mem_vis.mp (hg.hit hy.2.1 (by rwa [Nat.sub_add_cancel (by omega : y≤P i)]))).2
  rw [card_image_of_injOn hi] at he
  simp only [T,card_product,card_range] at he
  exact he.trans (Nat.add_le_add_left (v_le M) _)
end
end PalWalk

/-! ## Signed sums of padded palindromes and the Plünnecke–Ruzsa bound -/

open Finset
open scoped Pointwise NNRat
namespace PalWalk
noncomputable section
open scoped Classical
variable {R : Type*} [CommRing R] [DecidableEq R]

def pats (d : ℕ) (w : R) : Finset R :=
  ((range (10^d)).filter (Pad d)).image fun p : ℕ => w*p

theorem patt {d p : ℕ} {w : R} (hp : Pad d p) : w*p ∈ pats d w :=
  mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp.lt,hp⟩,rfl⟩

theorem pmem {d : ℕ} {w z : R} (hz : z ∈ pats d w) : ∃ p : ℕ, Pad d p ∧ w*p=z := by
  obtain ⟨p,h,he⟩ := mem_image.mp hz
  exact ⟨p,(mem_filter.mp h).2,he⟩

structure Reach (m n : ℕ) (T : Finset R) (v : R) : Prop where
  mem : v ∈ m • T - n • T

set_option maxRecDepth 4096 in
theorem merge {m n : ℕ} {T : Finset R} {a b : R}
    (ha : Reach m n T a) (hb : Reach m n T b) :
    Reach (200*m+m) (200*n+n) T (200*a+b) := by
  obtain ⟨x,hx,y,hy,h⟩ := mem_sub.mp ha.mem
  obtain ⟨u,hu,v,hv,h'⟩ := mem_sub.mp hb.mem
  have hA := add_mem_add (nsmul_mem_nsmul (n:=200) hx) hu
  have hB := add_mem_add (nsmul_mem_nsmul (n:=200) hy) hv
  rw [← mul_smul, ← add_smul] at hA hB
  refine ⟨?_⟩
  refine mem_sub.mpr ⟨_,hA,_,hB,?_⟩
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  linear_combination 200*h + h'

theorem rep_99 {d x : ℕ} (hx : x<10^d) (w : R) :
    Reach 20 2 (pats (d+1) w) (w*99*x) := by
  obtain ⟨b,c,e,f,hb,hc,he,hf,h⟩ := pad_99 hx
  have h2 {i j : ℕ} (hi : Pad (d+1) i) (hj : Pad (d+1) j) :
      w*i + w*j ∈ (2:ℕ) • pats (d+1) w := by
    rw [two_smul]; exact add_mem_add (patt hi) (patt hj)
  have hh := nsmul_mem_nsmul (n:=10) (h2 hb hc)
  rw [← mul_smul] at hh
  refine ⟨?_⟩
  refine mem_sub.mpr ⟨_,hh,_,h2 he hf,?_⟩
  have hh' := congrArg (fun z : ℕ => w*(z:R)) h
  push_cast at hh'
  rw [nsmul_eq_mul]
  linear_combination hh'

theorem rep_long {d z : ℕ} (hd : 10000 ≤ 10^d) (hz : z < 10*10^d + 1) (w : R) :
    Reach 4020 402 (pats d w) (w*99*z) := by
  cases d with
  | zero => norm_num at hd
  | succ d =>
    rw [pow_succ] at hd hz
    have hA := rep_99 (d:=d) (x:=z/200) (by omega) w
    have hB := rep_99 (d:=d) (x:=z%200) (by omega) w
    have hdiv := congrArg (fun t : ℕ => w*99*(t:R)) (Nat.div_add_mod z 200)
    push_cast at hdiv
    rw [← hdiv, mul_add, ← mul_assoc, mul_comm (w*99) 200, mul_assoc]
    exact merge hA hB

theorem plr {M i j : ℕ} {w : R} {T : Finset R} (hinj : Set.InjOn (fun z : ℕ => w*99*z) ↑(range M))
    (hR : ∀ z : ℕ, z<M → Reach i j T (w*99*z)) {X : Finset R} (hne : X.Nonempty) :
    (M : ℝ) ≤ (((X+T).card:ℝ) / X.card)^(i+j) * X.card := by
  have hcard : (range M).card ≤ (i • T - j • T).card :=
    card_le_card_of_injOn (fun z : ℕ => w*99*z)
      (fun z hz => (hR z (mem_range.mp hz)).mem) hinj
  rw [card_range] at hcard
  have hh := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hne T i j
  have hrat : (M : ℚ≥0) ≤ _ := le_trans (Nat.cast_le.mpr hcard) hh
  have hreal := (NNRat.cast_le (K:=ℝ)).mpr hrat
  simpa only [NNRat.cast_natCast,NNRat.cast_mul,NNRat.cast_div,NNRat.cast_pow] using hreal

theorem exp_bound {d M : ℕ} (hd : 10000 ≤ 10^d) (hm : M ≤ 10*10^d + 1)
    {w : R} (hinj : Set.InjOn (fun i : ℕ => w*99*i) ↑(range M))
    {X : Finset R} (hne : X.Nonempty) :
    (M : ℝ) ≤ (((X+pats d w).card:ℝ) / X.card)^4422 * X.card := by
  exact plr (i:=4020) (j:=402) hinj (fun _ hz => rep_long hd (lt_of_lt_of_le hz hm) w) hne
end
end PalWalk

/-! ## Partitioning visits by blocks and congruence classes -/

open OMA.S_oeis_a228730 Finset
namespace PalWalk
noncomputable section
open scoped Classical

def sl (q r : ℕ) (T : Finset ℕ) := T.filter (fun x => x%q=r)
def blk (L u : ℕ) := (range L).filter (fun x => Good L (u*L+x))
def bad (K L : ℕ) := (vis (K*L)).filter (fun x => ¬Good L x)

@[simp] theorem mem_sl {q r x : ℕ} {T : Finset ℕ} :
    x ∈ sl q r T ↔ x ∈ T ∧ x%q=r := mem_filter

@[simp] theorem mem_blk {L u x : ℕ} :
    x ∈ blk L u ↔ x<L ∧ Good L (u*L+x) := by simp [blk]

theorem bad_le (K L : ℕ) : (bad K L).card ≤ v L := by
  apply bad_card
  intro x hx
  obtain ⟨h1,h2⟩ := mem_filter.mp hx
  exact ⟨(mem_vis.mp h1).2,h2⟩

theorem sl_sum {q : ℕ} (hq : 0<q) (T : Finset ℕ) :
    ∑ r ∈ range q, (sl q r T).card = T.card := by
  unfold sl
  rw [sum_card_fiberwise_eq_card_filter T (range q) (·%q)]
  rw [filter_true_of_mem (fun x _ => mem_range.mpr (Nat.mod_lt x hq))]

theorem sl_sum_real {q : ℕ} (hq : 0<q) (T : Finset ℕ) :
    ∑ r ∈ range q, ((sl q r T).card:ℝ) = T.card := by
  exact_mod_cast sl_sum hq T

theorem sl_one (T : Finset ℕ) : sl 1 0 T = T := by ext; simp [Nat.mod_one]

theorem sl_sub {q r : ℕ} {T : Finset ℕ} : sl q r T ⊆ T := filter_subset _ _

theorem vis_sub {L : ℕ} : vis L ⊆ range L := filter_subset _ _

theorem sl_le {q M r : ℕ} {T : Finset ℕ} (hT : T ⊆ range (q*M)) (hq : 0<q) :
    (sl q r T).card ≤ M := by
  suffices (sl q r T).card ≤ (range M).card by simpa using this
  apply card_le_card_of_injOn (fun x => x/q)
  · intro x hx
    have := mem_range.mp (hT (mem_sl.mp hx).1)
    rw [mul_comm] at this
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr this)
  · intro x hx y hy he
    change x/q=y/q at he
    have := Nat.div_add_mod x q
    rw [he,(mem_sl.mp hx).2, ← (mem_sl.mp hy).2, Nat.div_add_mod] at this
    exact this.symm

theorem sl_le_vis {q M r L : ℕ} (he : L=q*M) (hq : 0<q) :
    (sl q r (vis L)).card ≤ M := by
  apply sl_le _ hq
  rw [← he]; exact vis_sub

theorem sl_le_blk {q M r L u : ℕ} (he : L=q*M) (hq : 0<q) :
    (sl q r (blk L u)).card ≤ M := by
  apply sl_le _ hq
  rw [← he]; exact filter_subset _ _

theorem decomp {q r K L : ℕ} (hl : 0<L) (hd : q ∣ L) :
    (sl q r (vis (K*L))).card ≤ (sl q r (bad K L)).card +
      ∑ u ∈ range K, (sl q r (blk L u)).card := by
  let F := fun u => (sl q r (blk L u)).image (u*L + ·)
  have hs : sl q r (vis (K*L)) ⊆ sl q r (bad K L) ∪ (range K).biUnion F := by
    intro x hx
    obtain ⟨hv,he⟩ := mem_sl.mp hx
    by_cases hg : Good L x
    · have hu : x/L < K := (Nat.div_lt_iff_lt_mul hl).mpr (mem_vis.mp hv).1
      have hx' : x/L*L + x%L = x := Nat.div_add_mod' _ _
      refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨x/L,mem_range.mpr hu,
        mem_image.mpr ⟨x%L, ?_, hx'⟩⟩))
      rw [mem_sl,mem_blk,hx',Nat.mod_mod_of_dvd _ hd]
      exact ⟨⟨Nat.mod_lt _ hl,hg⟩,he⟩
    · exact mem_union.mpr (.inl (mem_sl.mpr ⟨mem_filter.mpr ⟨hv,hg⟩,he⟩))
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans (sum_le_sum fun u _ => card_image_le)

theorem decomp_all {K L : ℕ} (hl : 0<L) :
    v (K*L) ≤ v L + ∑ u ∈ range K, (blk L u).card := by
  have h := decomp (K:=K) (q:=1) (r:=0) hl (one_dvd _)
  simp only [sl_one] at h
  exact h.trans (Nat.add_le_add_right (bad_le ..) _)

def turn (q c r : ℕ) := (c+q-r)%q

theorem turn_lt {q : ℕ} (hq : 0<q) (c r : ℕ) : turn q c r < q := Nat.mod_lt _ hq

theorem turn_mod {q c r : ℕ} (hr : r<q) : r + turn q c r ≡ c [MOD q] := by
  unfold Nat.ModEq turn
  rw [Nat.add_mod_mod, show r+(c+q-r)=c+q by omega,Nat.add_mod_right]

theorem turn_of {q x y c r : ℕ} (hr : r<q) (hx : x%q=r)
    (h : x+y ≡ c [MOD q]) : y%q = turn q c r := by
  have hx' : x ≡ r [MOD q] := by unfold Nat.ModEq; rwa [Nat.mod_eq_of_lt hr]
  have hh := hx'.add_left_cancel (h.trans (turn_mod hr).symm)
  exact hh.trans (Nat.mod_eq_of_lt (turn_lt (by omega) _ _))

theorem turn_rev {q c r : ℕ} (hr : r<q) : turn q c (turn q c r) = r := by
  have hq : 0<q := by omega
  have hm : turn q c r + r ≡ c [MOD q] := by rw [add_comm]; exact turn_mod hr
  have h := turn_of (x:=turn q c r) (turn_lt hq _ _) (Nat.mod_eq_of_lt (turn_lt hq _ _)) hm
  rwa [Nat.mod_eq_of_lt hr,eq_comm] at h

theorem turn_sum {q : ℕ} (c : ℕ) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ r ∈ range q, f (turn q c r) = ∑ s ∈ range q, f s := by
  refine sum_bij' (fun r _ => turn q c r) (fun s _ => turn q c s)
    (fun r hr => mem_range.mpr (turn_lt (by have := mem_range.mp hr; omega) _ _))
    (fun s hs => mem_range.mpr (turn_lt (by have := mem_range.mp hs; omega) _ _))
    (fun r hr => turn_rev (mem_range.mp hr)) (fun s hs => turn_rev (mem_range.mp hs))
    (fun _ _ => rfl)

end
end PalWalk

/-! ## Reflections before and after a change of prefix -/

open OMA.S_oeis_a228730 Finset
namespace PalWalk
noncomputable section
open scoped Classical

structure Reg (u L q d c e : ℕ) : Prop where
  pos : 0<q
  clt : c<q
  elt : e<q
  size : L=q*10^d
  head : ∀ p, Pad d p → IsPal (u*L+q*p+c)
  next : ∀ p, Pad d p → IsPal ((u+1)*L+q*p+e)

theorem make_reg {u L b d : ℕ} (hu : u+1<10^b) (hl : 10^b≤10*u) (he : L=10^b*10^d) :
    Reg u L (10^b) d (rev b u) (rev b (u+1)) := by
  refine ⟨by positivity,rev_lt ..,rev_lt ..,he,?_,?_⟩
  · intro p hp; rw [he]; exact sandwich (by omega) hl hp
  · intro p hp; rw [he]; exact sandwich hu (by omega) hp

variable {u L q d c e : ℕ}

theorem Reg.reflect (h : Reg u L q d c e) {x p : ℕ} (hx : x ∈ blk L u) (hp : Pad d p) :
    (∃ y ∈ vis L, x+y=c+q*p) ∨
    (∃ y ∈ vis L, x+y=L+e+q*p) ∨ (∃ y<e-c, x+y=e+q*p) := by
  obtain ⟨hx,hg⟩ := mem_blk.mp hx
  have hlt := Nat.mul_le_mul_left q (show p+1≤10^d from hp.lt)
  rw [mul_add,mul_one,← h.size] at hlt
  have hc := h.clt
  have he := h.elt
  by_cases hz : x≤c+q*p
  · left
    let y := c+q*p-x
    have heq : x+y=c+q*p := by unfold y; omega
    refine ⟨y,hg.hit (by omega) ?_,heq⟩
    rw [add_assoc,heq,add_comm c,← add_assoc]
    exact h.head p hp
  · right
    by_cases hy : x≤e+q*p
    · exact .inr ⟨e+q*p-x,by omega,by omega⟩
    · left
      let y := L+e+q*p-x
      have heq : x+y=L+e+q*p := by unfold y; omega
      refine ⟨y,hg.hit (by omega) ?_,heq⟩
      have := h.next p hp
      rw [add_mul,one_mul] at this
      convert this using 1
      omega

theorem Reg.simple (h : Reg u L q d c e) {x : ℕ} (hx : x ∈ blk L u) (hle : q≤x) :
    L+e-x ∈ vis L := by
  have hc := h.clt
  have he := h.elt
  rcases h.reflect hx (pad_zero d) with ⟨y,hy,hx'⟩|⟨y,hy,hx'⟩|⟨y,hy,hx'⟩
  · simp at hx'; omega
  · simp at hx'; rwa [show L+e-x=y by omega]
  · simp at hx'; omega

theorem Reg.rough (h : Reg u L q d c e) :
    (blk L u).card ≤ v L + q := by
  have hb : ((blk L u) \ range q).card ≤ v L := by
    apply card_le_card_of_injOn (fun x => L+e-x)
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact h.simple hx (by simpa using hn)
    · intro x hx y hy hxy
      change L+e-x=L+e-y at hxy
      have := (mem_blk.mp (mem_sdiff.mp hx).1).1
      have := (mem_blk.mp (mem_sdiff.mp hy).1).1
      omega
  have h' : (blk L u).card ≤ ((blk L u) \ range q).card + (range q).card :=
    card_le_card_sdiff_add_card
  rw [card_range] at h'
  omega

theorem boundary {u k ℓ : ℕ} (hu : u+1=10^ℓ) :
    (blk (10^k) u).card ≤ v (10^k) := by
  apply card_le_card_of_injOn (fun x => 10^k-1-x)
  · intro x hx
    obtain ⟨hx,hg⟩ := mem_blk.mp hx
    change 10^k-1-x ∈ vis _
    refine hg.hit (by omega) ?_
    have he : u*10^k+x+(10^k-1-x)=10^(ℓ+k)-1 := by
      rw [pow_add,← hu,add_mul,one_mul]; omega
    rw [he]
    exact palNines
  · intro x hx y hy he
    change 10^k-1-x=10^k-1-y at he
    have := (mem_blk.mp hx).1
    have := (mem_blk.mp hy).1
    omega

theorem index_case {k n u : ℕ} (hn : n≤k) (hu : u<10^n) :
    (∃ ℓ ≤ n, u+1=10^ℓ) ∨
    ∃ ℓ ≤ n, u+1 < 10^ℓ ∧ 10^ℓ≤10*u ∧
      Reg u (10^k) (10^ℓ) (k-ℓ) (rev ℓ u) (rev ℓ (u+1)) := by
  by_cases h0 : u=0
  · left; exact ⟨0,by omega,by simp [h0]⟩
  let ℓ := Nat.log 10 u + 1
  have hl : u<10^ℓ := Nat.lt_pow_succ_log_self (by decide) u
  have hb : ℓ≤n := le_of_not_gt (fun h =>
    (not_le.mpr hu) ((Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp h)).trans
      (Nat.pow_log_le_self _ h0)))
  by_cases he : u+1=10^ℓ
  · exact .inl ⟨ℓ,hb,he⟩
  have hh : 10^ℓ ≤ 10*u := by
    unfold ℓ
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h0)
  refine .inr ⟨ℓ,hb,by omega,hh, make_reg (by omega) hh ?_⟩
  rw [← pow_add,Nat.add_sub_of_le (hb.trans hn)]

theorem rough_block {k n u : ℕ} (hn : n≤k) (hu : u<10^n) :
    (blk (10^k) u).card ≤ v (10^k)+10^n := by
  rcases index_case hn hu with ⟨ℓ,_,h⟩|⟨ℓ,hl,_,_,h⟩
  · exact le_trans (boundary h) (Nat.le_add_right ..)
  · exact h.rough.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hl) _)

end
end PalWalk

/-! ## Two elementary consequences of the power inequality -/

namespace PalWalk
noncomputable section

theorem power_linear {M X Y : ℝ} {t : ℕ} (ht : 1≤t)
    (hm : 0<M) (hx : 0<X) (hxm : X≤M) (hy : 0<Y) (_hy' : Y≤M)
    (h : M ≤ (Y/X)^t * X) :
    X + Y*(1-Y/M)/(t:ℝ) ≤ Y := by
  have hxy : X≤Y := by
    by_contra! hh
    have hh' : (Y/X)^t ≤ (Y/X)^1 :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hx).mpr hh.le) ht
    rw [pow_one] at hh'
    have hz := h.trans (mul_le_mul_of_nonneg_right hh' hx.le)
    rw [div_mul_cancel₀ _ hx.ne'] at hz
    linarith
  have h1 : (X/Y)^t ≤ Y/M := by
    rw [le_div_iff₀ hm]
    refine (mul_le_mul_of_nonneg_left h (show 0 ≤ (X/Y)^t by positivity)).trans ?_
    rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hy.ne', div_self hx.ne',one_pow,one_mul]
    exact hxy
  have hlin := one_add_mul_le_pow (show -2≤X/Y-1 by have h0 : 0≤X/Y := (by positivity); linarith) t
  rw [show 1+(X/Y-1)=X/Y by ring] at hlin
  have he : 1-Y/M ≤ (t:ℝ)*(1-X/Y) := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ (show 0<(t:ℝ) by positivity)]
  have hf := mul_le_mul_of_nonneg_left he hy.le
  convert hf using 1
  field_simp

theorem power_tiny {K M X Y : ℝ} {t : ℕ} (ht : 1≤t)
    (hk : 1<K) (hm : K^t * Y ≤ M) (hx : 0<X) (hy : 0<Y)
    (h : M ≤ (Y/X)^t * X) :
    K*X ≤ Y := by
  by_contra! he
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have h0 : 0<K := by linarith
  have h1 : Y/X < K := (div_lt_iff₀ hx).mpr he
  have h2 : (Y/X)^s ≤ K^s := by gcongr
  rw [pow_succ,mul_assoc,div_mul_cancel₀ _ hx.ne'] at h
  have h3 := hm.trans (h.trans (mul_le_mul_of_nonneg_right h2 hy.le))
  rw [pow_succ] at h3
  exact (not_lt.mpr h3) (mul_lt_mul_of_pos_right (lt_mul_of_one_lt_right (by positivity) hk) hy)

theorem linear_loss {M X F : ℝ} (hM : 0<M) (hF : 0≤F) (hFM : F≤M)
    (h : X + (F+1)*(1-(F+1)/(M+1))/4422 ≤ F+1) :
    X + F*(1-F/M)/5000 ≤ F+1 := by
  have h1 : 0 ≤ F*(1-F/M) :=
    mul_nonneg hF (sub_nonneg.mpr ((div_le_one hM).mpr hFM))
  have h2 : F*(1-F/M) ≤ (F+1)*(1-(F+1)/(M+1)) := by
    field_simp
    nlinarith [sq_nonneg (M-F)]
  linarith

end
end PalWalk

/-! ## Expansion in the integers and modulo a block length plus a shift -/

open OMA.S_oeis_a228730 Finset
open scoped Pointwise
namespace PalWalk
noncomputable section
open scoped Classical

theorem expansion {R : Type*} [CommRing R] [DecidableEq R] {M d : ℕ} {w : R}
    (hd : 10000 ≤ 10^d) (hm : M ≤ 10*10^d+1)
    (hi : Set.InjOn (fun i : ℕ => w*99*i) ↑(range M))
    {T : Finset ℕ} (hne : T.Nonempty) {f : ℕ → R} (hf : Set.InjOn f ↑T)
    {S : Finset R} {Y : ℕ} (hs : S.card ≤ Y)
    (hp : ∀ x ∈ T, ∀ p : ℕ, Pad d p → f x+w*p ∈ S) :
    (M:ℝ) ≤ ((Y:ℝ)/T.card)^4422 * T.card := by
  have he := exp_bound hd hm hi (hne.image f)
  have hsub : T.image f + pats d w ⊆ S := by
    intro z hz
    obtain ⟨v,hv,u,hu,rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨p,hp',rfl⟩ := pmem hu
    exact hp x hx p hp'
  have hcard := (card_le_card hsub).trans hs
  rw [card_image_of_injOn hf] at he
  exact he.trans (by gcongr)

theorem coprime_cyc {d : ℕ} (ho : Odd d) : (10*10^d+1).Coprime 990 := by
  obtain ⟨t,rfl⟩ := ho
  have h : (10*10^(2*t+1)+1 : ℕ) ≡ 101 [MOD 990] := by
    rw [pow_succ,pow_mul]
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ]
      have h' := ih.mul_left 100
      exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 99)
        (show 10 * ((10^2) ^ t * 10^2 * 10)+1+99 ≡ 101+99 [MOD 990] by
          convert h'.trans (show (100:ℕ)*101 ≡ 101+99 [MOD 990] by decide) using 1
          ring))
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
  unfold Nat.ModEq at h
  rw [h]
  decide

theorem cyc_inj {K G L d : ℕ} (hg : 0<G) (hk : K=10*G) (hl : L=K*10^d) (ho : Odd d) :
    Set.InjOn (fun i : ℕ => (K:ZMod (L+G))*99*i) ↑(range (10*10^d+1)) := by
  intro i hi j hj he
  have hm : L+G=G*(10*10^d+1) := by rw [hl,hk]; ring
  have hh : G*(990*i) ≡ G*(990*j) [MOD L+G] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hk] at he
    push_cast at he
    linear_combination he
  rw [hm] at hh
  have hh' := Nat.ModEq.mul_left_cancel' hg.ne' hh
  exact (Nat.ModEq.cancel_left_of_coprime (coprime_cyc ho) hh').eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

theorem turn_eq {q r x y c : ℕ} (hr : r<q) (hx : x%q=r) (h : x+y ≡ c [MOD q]) :
    y%q=turn q c r := turn_of hr hx h

theorem Reg.cyclic {u L K G d c e r : ℕ} (h : Reg u L K d c e) (hk : K=10*G)
    (he : e=c+G) (hr : r<G) (ho : Odd d) (hd : 10000 ≤ 10^d)
    (hne : (sl G r (blk L u)).Nonempty) :
    ((10*10^d+1:ℕ):ℝ) ≤
      ((((sl G (turn G c r) (vis L)).card+1:ℕ):ℝ)/(sl G r (blk L u)).card)^4422 *
        (sl G r (blk L u)).card := by
  let s := turn G c r
  let f := fun x : ℕ => (c:ZMod (L+G))-x
  let S := insert ((L+s:ℕ):ZMod (L+G))
    ((sl G s (vis L)).image (fun x : ℕ => (x:ZMod (L+G))))
  have hg : 0<G := by omega
  have hL : G∣L := ⟨10*10^d,by rw [h.size,hk];ring⟩
  have hK : G∣K := ⟨10,by omega⟩
  have hi : Set.InjOn f ↑(sl G r (blk L u)) := by
    intro x hx y hy hxy
    have hh : (x:ZMod (L+G)) = y := by unfold f at hxy; exact sub_right_injective hxy
    have hx' := (mem_blk.mp (mem_sl.mp hx).1).1
    have hy' := (mem_blk.mp (mem_sl.mp hy).1).1
    exact ((ZMod.natCast_eq_natCast_iff ..).mp hh).eq_of_lt_of_lt (by omega) (by omega)
  refine expansion hd le_rfl (cyc_inj hg hk h.size ho) hne hi (S:=S)
    ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)) ?_
  intro x hx p hp
  obtain ⟨hx,hxr⟩ := mem_sl.mp hx
  have hkp := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hK p)
  have hm : c+K*p ≡ c [MOD G] := by
    unfold Nat.ModEq; rw [Nat.add_mod,hkp,add_zero,Nat.mod_mod]
  have hm' : L+e+K*p ≡ c [MOD G] := by
    rw [he,show L+(c+G)+K*p=c+K*p+(L+G) by omega]
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_add hL (dvd_refl _)),add_zero,Nat.mod_mod]
    exact hm
  have hcast : ((L:ZMod (L+G))+G) = 0 := by
    rw [← Nat.cast_add]; exact (ZMod.natCast_eq_zero_iff ..).mpr (dvd_refl _)
  rcases h.reflect hx hp with ⟨y,hy,hxy⟩|⟨y,hy,hxy⟩|⟨y,hy,hxy⟩
  · apply mem_insert_of_mem
    have hys := turn_eq hr hxr (y:=y) (hxy ▸ hm)
    refine mem_image.mpr ⟨y,mem_sl.mpr ⟨hy,hys⟩,?_⟩
    unfold f
    have h' := congrArg (fun v : ℕ => (v:ZMod (L+G))) hxy
    push_cast at h'
    linear_combination h'
  · apply mem_insert_of_mem
    have hys := turn_eq hr hxr (y:=y) (hxy ▸ hm')
    refine mem_image.mpr ⟨y,mem_sl.mpr ⟨hy,hys⟩,?_⟩
    unfold f
    rw [he] at hxy
    have h' := congrArg (fun v : ℕ => (v:ZMod (L+G))) hxy
    push_cast at h'
    linear_combination h' + hcast
  · have hy' : y<G := by omega
    have hxy' : x+(L+y)=L+e+K*p := by omega
    have hys : y=s := by
      have hys := turn_eq hr hxr (y:=L+y) (hxy' ▸ hm')
      rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd hL,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hy'] at hys
    rw [mem_insert]
    left
    unfold f
    rw [← hys,he] at *
    have h' := congrArg (fun v : ℕ => (v:ZMod (L+G))) hxy
    push_cast at h' ⊢
    linear_combination -h' - hcast
theorem Reg.integer {u L q d c e r : ℕ} (h : Reg u L q d c e) (hr : r<q)
    (hd : 10000 ≤ 10^d) (hne : (sl q r (blk L u)).Nonempty) :
    ((10^d:ℕ):ℝ) ≤
      ((((sl q (turn q c r) (vis L)).card+(sl q (turn q e r) (vis L)).card+1:ℕ):ℝ)/
        (sl q r (blk L u)).card)^4422 * (sl q r (blk L u)).card := by
  let f := fun x : ℕ => (c:ℤ)-x
  let g := fun y : ℕ => (y:ℤ)+c-L-e
  let A := (sl q (turn q c r) (vis L)).image (fun i : ℕ => (i:ℤ))
  let B := (sl q (turn q e r) (vis L)).image g
  let S := insert (g (L+turn q e r)) (A∪B)
  have hhi : Set.InjOn (fun i : ℕ => (q:ℤ)*99*i) ↑(range (10^d)) := by
    intro i _ j _ he
    have := h.pos
    exact_mod_cast (mul_left_cancel₀ (show (q:ℤ)*99≠0 by positivity) he)
  have hi : Set.InjOn f ↑(sl q r (blk L u)) := by
    intro x _ y _ he
    unfold f at he
    have hh : (x:ℤ) = y := sub_right_injective he
    exact_mod_cast hh
  refine expansion hd (by omega) hhi hne hi (S:=S) ?_ ?_
  · exact (card_insert_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)) _)
  intro x hx p hp
  obtain ⟨hx,hxr⟩ := mem_sl.mp hx
  have hmod (z : ℕ) : z+q*p ≡ z [MOD q] := by
    unfold Nat.ModEq; rw [Nat.add_mul_mod_self_left]
  rcases h.reflect hx hp with ⟨y,hy,hxy⟩|⟨y,hy,hxy⟩|⟨y,hy,hxy⟩
  · refine mem_insert_of_mem (mem_union.mpr (.inl ?_))
    refine mem_image.mpr ⟨y,mem_sl.mpr ⟨hy,turn_of hr hxr (hxy ▸ hmod c)⟩,?_⟩
    unfold f
    omega
  · refine mem_insert_of_mem (mem_union.mpr (.inr ?_))
    have hm : L+e+q*p ≡ e [MOD q] := by
      rw [h.size,add_comm (_*_) e,add_assoc,← mul_add]
      exact Nat.add_mul_mod_self_left ..
    refine mem_image.mpr ⟨y,mem_sl.mpr ⟨hy,turn_of hr hxr (hxy ▸ hm)⟩,?_⟩
    unfold g f
    omega
  · have he' := h.elt
    have hy' : y<q := by omega
    have hh := turn_of hr hxr (y:=y) (hxy ▸ hmod e)
    rw [Nat.mod_eq_of_lt hy'] at hh
    rw [mem_insert]; left
    unfold g f
    omega
end
end PalWalk

/-! ## The loss in one residue class and the sparse case -/

open Finset
namespace PalWalk
noncomputable section
open scoped Classical

def fct (G L r : ℕ) : ℝ := (sl G r (vis L)).card
def fblk (G L u r : ℕ) : ℝ := (sl G r (blk L u)).card
def en (G U L : ℕ) : ℝ := ∑ r ∈ range G, fct G L r * (U - fct G L r)

theorem fct0 (G L r : ℕ) : 0≤fct G L r := by unfold fct; positivity

theorem fct_le {G L U : ℕ} (hg : 0<G) (hl : L=G*U) (r : ℕ) :
    fct G L r ≤ U := by unfold fct; exact_mod_cast sl_le_vis (r:=r) hl hg

theorem sum_fct {G : ℕ} (hg : 0<G) (L : ℕ) :
    ∑ r ∈ range G, fct G L r = (v L:ℝ) := sl_sum_real hg (vis L)

theorem sum_gap {G U L : ℕ} (hg : 0<G) (hl : L=G*U) :
    ∑ r ∈ range G, ((U:ℝ)-fct G L r) = (L:ℝ)-v L := by
  rw [sum_sub_distrib,sum_fct hg]
  simp [hl]

theorem en_nn {G U L : ℕ} (hg : 0<G) (hl : L=G*U) :
    0 ≤ en G U L := sum_nonneg fun _ _ => mul_nonneg (fct0 ..) (sub_nonneg.mpr (fct_le hg hl _))

theorem Reg.loss {u L K G d c r U : ℕ} (h : Reg u L K d c (c+G)) (hk : K=10*G)
    (hr : r<G) (ho : Odd d) (hd : 10000 ≤ 10^d) (hu : U=10*10^d) :
    fblk G L u r + fct G L (turn G c r)*(U - fct G L (turn G c r))/(5000*U)
      ≤ fct G L (turn G c r) + 1 := by
  have hg : 0<G := by omega
  have hU : (0:ℝ)<U := by exact_mod_cast (show 0<U by omega)
  have hl : L=G*U := by rw [h.size,hu,hk];ring
  have hfn := fct0 G L (turn G c r)
  have hfl := fct_le hg hl (turn G c r)
  have hbound : fblk G L u r ≤ U := by
    unfold fblk; exact_mod_cast sl_le_blk (r:=r) (u:=u) hl hg
  let F := fct G L (turn G c r)
  have heq : F*(U-F)/(5000*U) = F*(1-F/U)/5000 := by field_simp
  rw [heq]
  apply linear_loss hU hfn hfl
  have hf : 0 < fct G L (turn G c r)+1 := by linarith
  have hfm : fct G L (turn G c r)+1 ≤ (U:ℝ)+1 := by linarith
  by_cases hne : (sl G r (blk L u)).Nonempty
  · have hb := h.cyclic hk rfl hr ho hd hne
    rw [← hu] at hb
    push_cast at hb
    have hx : 0<fblk G L u r := by unfold fblk; exact_mod_cast card_pos.mpr hne
    have hy : fblk G L u r ≤ (U:ℝ)+1 := by linarith
    have he := power_linear (t:=4422) (by decide) (by positivity) hx hy hf hfm hb
    push_cast at he
    exact he
  · have hx : fblk G L u r = 0 := by unfold fblk; rw [not_nonempty_iff_eq_empty.mp hne];simp
    rw [hx]
    have hdiv : 0 ≤ (fct G L (turn G c r)+1)/((U:ℝ)+1) := by positivity
    nlinarith [mul_nonneg hf.le hdiv]

theorem Reg.loss_sum {u L K G d c U : ℕ} (h : Reg u L K d c (c+G)) (hk : K=10*G)
    (ho : Odd d) (hd : 10000 ≤ 10^d) (hu : U=10*10^d) :
    ((blk L u).card:ℝ) + en G U L/(5000*U) ≤ (v L:ℝ)+G := by
  have hg : 0<G := by have := h.pos; omega
  have hs := sum_le_sum (s:=range G) (fun r hr => h.loss hk (mem_range.mp hr) ho hd hu)
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_div,
    turn_sum c (fun s => fct G L s * ((U:ℝ) - fct G L s)),
    turn_sum c (fct G L),sum_fct hg] at hs
  unfold fblk at hs
  rw [sl_sum_real hg] at hs
  simpa [en] using hs

theorem Reg.sparse {u L q d c e K : ℕ} (h : Reg u L q d c e)
    (hd : 10000 ≤ 10^d) (hk : 1<K)
    (hsmall : ∀ s, (K:ℝ)^4422 * (2*fct q L s+1) ≤ (10^d:ℕ)) :
    K*(blk L u).card ≤ 2*v L+q := by
  have hf : ∀ r ∈ range q, K*(sl q r (blk L u)).card ≤
      (sl q (turn q c r) (vis L)).card+(sl q (turn q e r) (vis L)).card+1 := by
    intro r hr
    by_cases hne : (sl q r (blk L u)).Nonempty
    · have hh := h.integer (mem_range.mp hr) hd hne
      have hm := hsmall (turn q c r)
      have hm' := hsmall (turn q e r)
      unfold fct at hm hm'
      let y := (sl q (turn q c r) (vis L)).card+(sl q (turn q e r) (vis L)).card+1
      have hy : (K:ℝ)^4422 * y ≤ (10^d:ℕ) := by
        unfold y; push_cast at hm hm' ⊢
        linear_combination hm/2 + hm'/2
      have hx : 0<((sl q r (blk L u)).card:ℝ) := by exact_mod_cast card_pos.mpr hne
      have ht := power_tiny (t:=4422) (by decide) (by exact_mod_cast hk : (1:ℝ)<K)
        hy hx (by unfold y; positivity) hh
      exact_mod_cast ht
    · rw [not_nonempty_iff_eq_empty.mp hne,card_empty,mul_zero];omega
  have ht := sum_le_sum hf
  rw [← Finset.mul_sum,sl_sum h.pos,sum_add_distrib,sum_add_distrib,
    turn_sum c (fun s => (sl q s (vis L)).card),
    turn_sum e (fun s => (sl q s (vis L)).card),sl_sum h.pos] at ht
  simpa [v,two_mul] using ht
end
end PalWalk

/-! ## Compatible scales and the selected set of prefixes -/

open Finset
namespace PalWalk
noncomputable section
open scoped Classical

structure Stage (n d G K U L : ℕ) : Prop where
  hg : G=10^(n+1)
  hk : K=10*G
  hu : U=10*10^d
  hl : L=G*U
  hn : Even n
  ho : Odd d
  hd : 3*(n+2)+1≤d

def sample (G : ℕ) := (range G).filter (fun c => c%10≠0)
def code (n c : ℕ) := 10*rev (n+1) c

theorem miss_sample {G n : ℕ} (hg : G=10^(n+1)) :
    10*((range G) \ sample G).card ≤ G := by
  have hs : (range G) \ sample G ⊆ sl 10 0 (range G) := by
    intro x hx
    simp [sample] at hx
    exact mem_sl.mpr ⟨mem_range.mpr hx.1,hx.2 hx.1⟩
  have he : G=10*10^n := by rw [hg,pow_succ,mul_comm]
  have h : ((range G) \ sample G).card ≤ 10^n := by
    apply (card_le_card hs).trans
    apply sl_le _ (by decide)
    rw [← he]
  omega

variable {n d G K U L : ℕ}
namespace Stage
variable (s : Stage n d G K U L)

include s
theorem kg : K=10^(n+2) := by rw [s.hk,s.hg,pow_succ _ (n+1),mul_comm]

theorem lg : L=10^(n+2+d) := by
  rw [s.hl,s.hu,pow_add,← s.kg,s.hk];ring

theorem gpos : 0<G := by rw [s.hg]; positivity
theorem kpos : 1<K := by have := s.gpos; rw [s.hk];omega
theorem upos : 0<U := by rw [s.hu];positivity
theorem lpos : 0<L := by rw [s.lg];positivity
theorem big : 10000 ≤ 10^d := by
  exact (show 10000 = (10:ℕ)^4 from rfl).le.trans
    (Nat.pow_le_pow_right (by decide) (by have := s.hd;omega))
theorem udiv : L=K*10^d := by rw [s.lg,s.kg,pow_add]
theorem kl : K≤L := by rw [s.lg,s.kg];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem vlow : K*K ≤ 10*v L := by
  obtain ⟨b,hb⟩ := s.ho
  obtain ⟨a,ha⟩ := s.hn
  have hd := s.hd
  have hl : L = 10^(2*(a+b)+3) := by
    rw [s.lg]
    congr 1
    omega
  rw [s.kg,← pow_add,hl]
  have h1 : (10:ℕ)^(n+2+(n+2)) ≤ 10^(a+b+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,mul_comm] at h1
  exact h1.trans (Nat.mul_le_mul_left 10 (visit_lower _))

theorem nxt : Stage n (n+2+d) G K (K*U) (K*L) where
  hg := s.hg
  hk := s.hk
  hu := by rw [s.hu,pow_add,← s.kg];ring
  hl := by rw [s.hl];ring
  hn := s.hn
  ho := by exact (s.hn.add (by decide : Even 2)).add_odd s.ho
  hd := by have := s.hd;omega

theorem coarse {u : ℕ} (hu : u<K) : (blk L u).card ≤ v L+K := by
  rw [s.lg,s.kg]
  rw [s.kg] at hu
  exact rough_block (by omega) hu

theorem chosen {c : ℕ} (hc : c ∈ sample G) :
    code n c<K ∧ Reg (code n c) L K d c (c+G) := by
  obtain ⟨hc,hnz⟩ := mem_filter.mp hc
  rw [mem_range,s.hg] at hc
  let z := rev (n+1) c
  have hz : z<G := by rw [s.hg];exact rev_lt ..
  have hz' : G≤10*z := by
    unfold z
    rw [s.hg, rev_succ,pow_succ]
    have hh := Nat.mul_le_mul_left (10^n) (show 1≤c%10 by omega)
    rw [mul_one] at hh
    omega
  have hi : code n c+1 < K := by change 10*z+1<K;rw [s.hk];omega
  have hi' : K≤10*code n c := by change K≤10*(10*z);rw [s.hk];omega
  have he (i : ℕ) (hi : i<10) : rev (n+2) (code n c+i) = c+G*i := by
    rw [rev_succ]
    have hq : (code n c+i)/10=z := by change (10*z+i)/10=z;omega
    have hr : (code n c+i)%10=i := by change (10*z+i)%10=i;omega
    rw [hq,hr,s.hg]
    unfold z
    rw [rev_rev hc]
  have hs := he 0 (by decide)
  have hs' := he 1 (by decide)
  simp only [add_zero,mul_zero,mul_one] at hs hs'
  have hg := s.udiv
  rw [s.kg] at hi hi' hg
  have h := make_reg hi hi' hg
  rw [hs,hs',← s.kg] at h
  exact ⟨by rw [s.kg];omega,h⟩

theorem code_inj : Set.InjOn (code n) ↑(sample G) := by
  intro i hi j hj h
  have ha := mem_range.mp (mem_filter.mp hi).1
  have hb := mem_range.mp (mem_filter.mp hj).1
  rw [s.hg] at ha hb
  unfold code at h
  exact rev_inj ha hb (Nat.eq_of_mul_eq_mul_left (by decide : 0<10) h)

theorem sum_code (F : ℕ → ℝ) (hf : ∀ u<K, 0≤F u) :
    ∑ c ∈ sample G, F (code n c) ≤ ∑ u ∈ range K, F u := by
  rw [← sum_image s.code_inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (s.chosen hc).1
  · exact fun u hu _ => hf u (mem_range.mp hu)
end Stage
end
end PalWalk

/-! ## Mixing of residue classes by prefix reversal -/

open Finset
namespace PalWalk
noncomputable section
open scoped Classical

variable {n d G K U L : ℕ}
namespace Stage
variable (s : Stage n d G K U L)
include s

theorem drop_raw :
    (v (K*L):ℝ) + K*(en G U L/(5000*U))/20 ≤ (K+11:ℝ)*v L := by
  let E := en G U L / (5000*(U:ℝ))
  let F := fun u : ℕ => (v L:ℝ)+K-(blk L u).card
  have hF : ∀ u<K, 0≤F u := by
    intro u hu
    exact sub_nonneg.mpr (by exact_mod_cast s.coarse hu)
  have hs : ∀ c ∈ sample G, E ≤ F (code n c) := by
    intro c hc
    have h := (s.chosen hc).2.loss_sum s.hk s.ho s.big s.hu
    have hk : (K:ℝ)=10*G := by exact_mod_cast s.hk
    unfold F E
    linarith
  have hv : (K:ℝ)*K ≤ 10*v L := by exact_mod_cast s.vlow
  have ha : (v (K*L):ℝ) ≤ v L + ∑ u ∈ range K, ((blk L u).card:ℝ) := by
    exact_mod_cast decomp_all s.lpos
  have he : 0≤E := div_nonneg (en_nn s.gpos s.hl) (by positivity)
  have hk : K ≤ (sample G).card * 20 := by
    have hm := miss_sample s.hg
    have hh : sample G ⊆ range G := filter_subset _ _
    have h := card_sdiff_add_card_eq_card hh
    rw [card_range] at h
    rw [s.hk]
    omega
  have hsum := (sum_le_sum hs).trans (s.sum_code F hF)
  unfold F at hsum
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at hsum
  have hh : (K:ℝ) ≤ (sample G).card * (20:ℝ) := by exact_mod_cast hk
  change (v (K*L):ℝ) + K*E/20 ≤ _
  linarith [mul_le_mul_of_nonneg_right hh he]

theorem upper : (v (K*L):ℝ) ≤ (K+11:ℝ)*v L := by
  have h : (0:ℝ) ≤ K*(en G U L/(5000*U))/20 :=
    div_nonneg (mul_nonneg (by positivity) (div_nonneg (en_nn s.gpos s.hl) (by positivity))) (by norm_num)
  exact le_trans (le_add_of_nonneg_right h) s.drop_raw

theorem slice_gap {r : ℕ} (hr : r<G) :
    ((K:ℝ)*U-fct G (K*L) r) + (sl G r (bad K L)).card + G ≥
      ∑ c ∈ sample G, ((U:ℝ)-fct G L (turn G c r)) := by
  let F := fun u : ℕ => (U:ℝ)-fblk G L u r
  have hF : ∀ u<K, 0≤F u := by
    intro u hu
    apply sub_nonneg.mpr
    unfold fblk
    exact_mod_cast sl_le_blk (r:=r) (u:=u) s.hl s.gpos
  have hs : ∀ c ∈ sample G, ((U:ℝ)-fct G L (turn G c r))-1 ≤ F (code n c) := by
    intro c hc
    have hh := (s.chosen hc).2.loss s.hk hr s.ho s.big s.hu
    have hh' : 0≤fct G L (turn G c r)*(U-fct G L (turn G c r))/(5000*U) :=
      div_nonneg (mul_nonneg (fct0 ..) (sub_nonneg.mpr (fct_le s.gpos s.hl _))) (by positivity)
    unfold F
    linarith
  have ht := (sum_le_sum hs).trans (s.sum_code F hF)
  unfold F at ht
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib (s:=range K),sum_const,
      nsmul_eq_mul,card_range] at ht
  have ha : fct G (K*L) r ≤ ((sl G r (bad K L)).card:ℝ) +
        ∑ u ∈ range K, fblk G L u r := by
    unfold fct fblk
    exact_mod_cast decomp (K:=K) (r:=r) s.lpos (show G∣L from ⟨U,s.hl⟩)
  have hb : ((sample G).card:ℝ) ≤ G := by
    exact_mod_cast (show (sample G).card ≤ G by simpa using
      (card_le_card (show sample G ⊆ range G from filter_subset _ _)))
  linarith

omit s in
theorem turn_by_c {r : ℕ} (hr : r<G) (f : ℕ → ℝ) :
    ∑ c ∈ range G, f (turn G c r) = ∑ j ∈ range G, f j := by
  refine sum_bij (fun c _ => turn G c r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    exact mem_range.mpr (turn_lt (by omega) _ _)
  · intro c hc e he hh
    have h1 : r + turn G c r ≡ c [MOD G] := turn_mod hr
    rw [hh] at h1
    exact (h1.symm.trans (turn_mod hr)).eq_of_lt_of_lt (mem_range.mp hc) (mem_range.mp he)
  · intro j hj
    have hg : 0<G := by omega
    refine ⟨(r+j)%G,mem_range.mpr (Nat.mod_lt _ hg),?_⟩
    have h : r+j ≡ (r+j)%G [MOD G] := (Nat.mod_mod _ _).symm
    have hh := turn_of hr (Nat.mod_eq_of_lt hr) h
    rw [Nat.mod_eq_of_lt (mem_range.mp hj)] at hh
    exact hh.symm

theorem mix_aux {r : ℕ} (hr : r<G) :
    fct G (K*L) r * ((L:ℝ)-v L) ≤
      fct G (K*L) r * ((↑(K*U:ℕ):ℝ)-fct G (K*L) r) +
      ((K:ℝ)*U) * (((sl G r (bad K L)).card:ℝ) + G) +
      ∑ c ∈ range G \ sample G, fct G (K*L) r * (U-fct G L (turn G c r)) := by
  have hb := s.slice_gap hr
  have hh : ∑ c ∈ range G, ((U:ℝ)-fct G L (turn G c r)) = (L:ℝ) - v L := by
    rw [turn_by_c hr (fun x => (U:ℝ)-fct G L x)]
    exact sum_gap s.gpos s.hl
  have he := sum_sdiff (f:=fun c => (U:ℝ)-fct G L (turn G c r)) (show sample G ⊆ range G from filter_subset _ _)
  have hp : fct G (K*L) r ≤ (K:ℝ)*U := by
    simpa using fct_le s.gpos s.nxt.hl r
  rw [hh] at he
  rw [Nat.cast_mul, ← Finset.mul_sum]
  have hh1 := mul_le_mul_of_nonneg_left hb (fct0 G (K*L) r)
  have hh2 := mul_le_mul_of_nonneg_right hp (show 0≤((sl G r (bad K L)).card:ℝ)+G by positivity)
  linarith [congrArg (fun z => fct G (K*L) r*z) he]

theorem excluded {c : ℕ} (hcmp : (K:ℝ)*v L ≤ 2*v (K*L)) :
    (G:ℝ) * (∑ r ∈ range G, fct G (K*L) r * (U-fct G L (turn G c r))) ≤
      4*v (K*L)*((L:ℝ)-v L) := by
  have ha : (L:ℝ) = G*(U:ℝ) := by exact_mod_cast s.hl
  have hv : (v L:ℝ)≤L := by exact_mod_cast v_le L
  by_cases hh : (v L:ℝ) ≤ L/2
  · have hb : (∑ r ∈ range G, fct G (K*L) r * (U-fct G L (turn G c r))) ≤
        ∑ r ∈ range G, fct G (K*L) r * U :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (sub_le_self _ (fct0 ..)) (fct0 ..)
    rw [← sum_mul,sum_fct s.gpos] at hb
    refine (mul_le_mul_of_nonneg_left hb (show 0≤(G:ℝ) by positivity)).trans ?_
    rw [mul_left_comm,← ha]
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤(v (K*L):ℝ) by positivity)]
  · have hb : (∑ r ∈ range G, fct G (K*L) r * (U-fct G L (turn G c r))) ≤
        ∑ r ∈ range G, K*(U:ℝ) * (U-fct G L (turn G c r)) := by
      refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (fct_le s.gpos s.hl _))
      simpa using fct_le s.gpos s.nxt.hl r
    rw [← mul_sum, turn_sum c (fun j => (U:ℝ)-fct G L j),sum_gap s.gpos s.hl] at hb
    refine (mul_le_mul_of_nonneg_left hb (show 0≤(G:ℝ) by positivity)).trans ?_
    rw [← mul_assoc,mul_left_comm (G:ℝ),← ha]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hv)
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hh) (show 0≤(K:ℝ) by positivity)]

theorem mix (hcmp : (K:ℝ)*v L ≤ 2*v (K*L)) :
    (v (K*L):ℝ)*(L-(v L:ℝ))/2 ≤ en G (K*U) (K*L) + 11*(K:ℝ)*U*v L := by
  have hs := sum_le_sum (s:=range G) (fun r hr => s.mix_aux (mem_range.mp hr))
  rw [← sum_mul,sum_fct s.gpos,sum_add_distrib,sum_add_distrib,← mul_sum,
      sum_add_distrib,sl_sum_real s.gpos,sum_const,nsmul_eq_mul,card_range,
      sum_comm (s:=range G) (t:=range G \ sample G)] at hs
  let D := range G \ sample G
  let T := fun c => ∑ r ∈ range G, fct G (K*L) r * (U-fct G L (turn G c r))
  have hb : 5*(∑ c ∈ D, T c) ≤ 2*v (K*L)*((L:ℝ)-v L) := by
    have hh : (G:ℝ)*(∑ c ∈ D, T c) ≤ D.card*(4*v (K*L)*((L:ℝ)-v L)) := by
      rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun c _ => s.excluded hcmp
    have hq : 10*(D.card:ℝ) ≤ G := by exact_mod_cast miss_sample s.hg
    have h0 : 0 ≤ (v (K*L):ℝ)*((L:ℝ)-v L) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast v_le L))
    apply le_of_mul_le_mul_left _ (show 0<(G:ℝ) by exact_mod_cast s.gpos)
    linarith [mul_le_mul_of_nonneg_right hq h0]
  have htemp : ((bad K L).card:ℝ)+G*(G:ℝ) ≤ 11*v L := by
    have hw : (K:ℝ)*K ≤ 10*v L := by exact_mod_cast s.vlow
    have he : (K:ℝ)=10*G := by exact_mod_cast s.hk
    have hbb : ((bad K L).card:ℝ) ≤ v L := by exact_mod_cast bad_le K L
    nlinarith [congrArg (fun z : ℝ => z*z) he]
  have he := mul_le_mul_of_nonneg_left htemp (show 0≤(K:ℝ)*U by positivity)
  have h0 : 0 ≤ (v (K*L):ℝ)*((L:ℝ)-v L) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast v_le L))
  unfold D T at hb
  unfold en
  linarith
end Stage
end
end PalWalk

/-! ## A two-step bound on the number of visits -/

open Finset
namespace PalWalk
noncomputable section
open scoped Classical

theorem shrink_real {K U L A B C T : ℝ}
    (hk : 100 ≤ K) (hu : 0<U) (hl : 0<L) (he : K*U=10*L)
    (ha : 0≤A) (hb : 0≤B) (h0 : 1000000000*L ≤ K*(L-A))
    (hab : B ≤ (K+11)*A) (hbc : C ≤ (K+11)*B)
    (hmix : K*A≤2*B → B*(L-A)/2 ≤ T + 11*K*U*A)
    (hraw : C+K*(T/(5000*(K*U)))/20 ≤ (K+11)*B) :
    C ≤ (K*K-K)*A := by
  have hk0 : 0<K := by linarith
  by_cases hcmp : K*A≤2*B
  · have hH : 0≤L-A := nonneg_of_mul_nonneg_right (by linarith : 0≤K*(L-A)) hk0
    have hM := hmix hcmp
    have h1 := mul_le_mul_of_nonneg_right hcmp hH
    have h2 := mul_le_mul_of_nonneg_right h0 ha
    have h3 : 20000000*A*(K*U) ≤ T := by
      linarith [congrArg (fun z => z*A) he, mul_nonneg hl.le ha]
    have h4 : 4000*A ≤ T/(5000*(K*U)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hk0.le
    have h6 := mul_le_mul_of_nonneg_left hab (show 0≤K+11 by linarith)
    linarith [mul_le_mul_of_nonneg_right hk ha]
  · have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hcmp) (show 0≤K+11 by linarith)
    have h2 := mul_le_mul_of_nonneg_right hk (show 0≤K*A by positivity)
    linarith [show 0≤K*A by positivity]

variable {n d G K U L : ℕ}
namespace Stage
variable (s : Stage n d G K U L)
include s

theorem k100 : 100 ≤ K := by
  rw [s.kg]
  exact (show 100=(10:ℕ)^2 from rfl).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem square_bound : L ≤ 1000*v L*v L := by
  obtain ⟨b,hb⟩ := s.ho
  obtain ⟨a,ha⟩ := s.hn
  have hl : L = 10^(2*(a+b)+3) := by
    rw [s.lg]
    congr 1
    omega
  have hv : 10^(a+b)≤v L := by rw [hl];exact visit_lower _
  have hL : L=1000*10^(a+b)*10^(a+b) := by
    rw [hl,two_mul,pow_add,pow_add];ring
  rw [hL]
  rw [hL] at hv
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hv) hv

theorem upper_nat : v (K*L) ≤ (K+11)*v L := by exact_mod_cast s.upper

theorem shrink (h0 : 1000000000*L + K*v L ≤ K*L) :
    v (K*(K*L)) ≤ (K*K-K)*v L := by
  have hk := s.k100
  have he : K*U=10*L := by rw [s.hk,s.hl];ring
  have hs : 1000000000*(L:ℝ) + K*v L ≤ K*(L:ℝ) := by exact_mod_cast h0
  have hb := s.nxt.drop_raw
  rw [Nat.cast_mul] at hb
  have he' := shrink_real (A:=v L) (B:=v (K*L)) (C:=v (K*(K*L))) (K:=K) (U:=U) (L:=L)
    (by exact_mod_cast hk) (by exact_mod_cast s.upos) (by exact_mod_cast s.lpos)
    (by exact_mod_cast he) (by positivity) (by positivity) (by linarith)
    s.upper s.nxt.upper s.mix hb
  have hle : K ≤ K*K := by nlinarith
  rw [← Nat.cast_mul,← Nat.cast_sub hle] at he'
  exact_mod_cast he'

end Stage
end
end PalWalk

/-! ## Fast decay once the density is small -/

open OMA.S_oeis_a228730 Finset
namespace PalWalk
noncomputable section
open scoped Classical

theorem sl_coarse {K M q r : ℕ} (hq : 0<q) (hk : 0<K) (hd : q∣K) {T : Finset ℕ}
    (hf : ∀ i, (sl K i T).card ≤ M) : q*(sl q r T).card ≤ K*M := by
  obtain ⟨s,hs⟩ := hd
  let I := sl q r (range K)
  have hI : I.card ≤ s := sl_le (by rw [← hs]) hq
  have hh : sl q r T ⊆ I.biUnion (fun i => sl K i T) := by
    intro x hx
    obtain ⟨hx,hr⟩ := mem_sl.mp hx
    refine mem_biUnion.mpr ⟨x%K,mem_sl.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩,
      mem_sl.mpr ⟨hx,rfl⟩⟩
    rwa [Nat.mod_mod_of_dvd _ (show q∣K from ⟨s,hs⟩)]
  have h1 := (card_le_card hh).trans (card_biUnion_le.trans (sum_le_sum (fun i _ => hf i)))
  rw [sum_const,smul_eq_mul] at h1
  exact (Nat.mul_le_mul_left q h1).trans
    (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hI).trans_eq hs.symm))

variable {n d G K U L : ℕ}
namespace Stage
variable (s : Stage n d G K U L)
include s

theorem simple_visit : K ≤ v L := by
  have := s.vlow
  have := s.k100
  nlinarith

theorem fibre_next (r : ℕ) :
    (sl K r (vis (K*L))).card ≤ (2*n+8)*v L := by
  let T := range (n+3) ×ˢ vis L
  let special := fun z : ℕ × ℕ => (10^z.1-1)*L+(L-1-z.2)
  let ordinary := fun z : ℕ × ℕ =>
    let e := (r+z.2)%10^z.1
    (rev z.1 e-1)*L+(L+e-z.2)
  have hsub : sl K r (vis (K*L)) ⊆
      (bad K L ∪ (range K).image (fun u => u*L+r)) ∪
      (T.image special ∪ T.image ordinary) := by
    intro z hz
    obtain ⟨hvis,hr⟩ := mem_sl.mp hz
    by_cases hg : Good L z
    swap
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hvis,hg⟩))))
    let x := z%L
    let u := z/L
    have hl := s.lpos
    have hk := s.kpos
    have hx : x<L := Nat.mod_lt _ hl
    have hu : u<K := (Nat.div_lt_iff_lt_mul hl).mpr (mem_vis.mp hvis).1
    have hz' : u*L+x = z := Nat.div_add_mod' z L
    have hx' : x%K=r := by
      unfold x
      rwa [Nat.mod_mod_of_dvd _ (show K∣L from ⟨_,s.udiv⟩)]
    by_cases hs : x<K
    · rw [Nat.mod_eq_of_lt hs] at hx'
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr
        ⟨u,mem_range.mpr hu,by omega⟩))))
    refine mem_union.mpr (.inr ?_)
    have hw : x ∈ blk L u := mem_blk.mpr ⟨hx,by rwa [hz']⟩
    rw [s.kg] at hu
    rcases index_case (k:=n+2+d) (by omega) hu with ⟨ℓ,hℓ,he⟩|⟨ℓ,hℓ,hlt,_,hreg⟩
    · let y := L-1-x
      have hy : y ∈ vis L := by
        have hpal : IsPal (z+y) := by
          rw [show z+y = 10^(ℓ+(n+2+d))-1 by
                rw [pow_add,← he,← s.lg,add_mul,one_mul]
                unfold y
                omega]
          exact palNines
        exact hg.hit (by unfold y;omega) hpal
      refine mem_union.mpr (.inl (mem_image.mpr ⟨(ℓ,y),
        mem_product.mpr ⟨mem_range.mpr (by omega),hy⟩,?_⟩))
      change (10^ℓ-1)*L+(L-1-y)=z
      rw [← he,Nat.add_sub_cancel,show L-1-y=x by unfold y; omega]
      exact hz'
    · let e := rev ℓ (u+1)
      let y := L+e-x
      have hq : 10^ℓ ∣ K := by rw [s.kg];exact pow_dvd_pow _ hℓ
      have hqx : 10^ℓ ≤ x := (Nat.le_of_dvd (by omega : 0<K) hq).trans (by omega)
      rw [← s.lg] at hreg
      have hy : y ∈ vis L := hreg.simple hw hqx
      have he : (r+y)%10^ℓ=e := by
        have h1 : r%10^ℓ = x%10^ℓ := by rw [← hx',Nat.mod_mod_of_dvd _ hq]
        rw [← Nat.mod_add_mod, h1, Nat.mod_add_mod]
        have hqL : 10^ℓ∣L := hq.trans ⟨_,s.udiv⟩
        rw [show x+y=L+e by unfold y;omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hqL,
          zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (rev_lt _ _)]
      refine mem_union.mpr (.inr (mem_image.mpr ⟨(ℓ,y),
        mem_product.mpr ⟨mem_range.mpr (by omega),hy⟩,?_⟩))
      change (rev ℓ ((r+y)%10^ℓ)-1)*L+(L+(r+y)%10^ℓ-y)=z
      rw [he,show rev ℓ e = u+1 from rev_rev hlt,Nat.add_sub_cancel,
          show L+e-y=x by unfold y;omega]
      exact hz'
  have ha : (bad K L ∪ (range K).image (fun u => u*L+r)).card ≤ v L+K := by
    refine (card_union_le ..).trans (Nat.add_le_add (bad_le ..) ?_)
    simpa using (card_image_le (s:=range K) (f:=fun u => u*L+r))
  have hb : (T.image special ∪ T.image ordinary).card ≤ (n+3)*v L + (n+3)*v L := by
    have ht : T.card=(n+3)*v L := by simp [T,v]
    rw [← ht]
    exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have hh := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add ha hb))
  nlinarith [s.simple_visit]


theorem small_fibres (h : K^4422*(4*n+17)*v L ≤ L)
    {ℓ : ℕ} (hℓ : ℓ ≤ n+2) (r : ℕ) :
    (K:ℝ)^4422 * (2*fct (10^ℓ) (K*L) r + 1) ≤ (10^(n+2+(n+2+d)-ℓ):ℕ) := by
  have hk := s.kpos
  have hq : 10^ℓ∣K := by rw [s.kg]; exact pow_dvd_pow _ hℓ
  have hb := sl_coarse (r:=r) (by positivity : 0<10^ℓ)
    (by omega : 0<K) hq s.fibre_next
  have hu : 10^ℓ ≤ K := Nat.le_of_dvd (by omega) hq
  have hv := s.simple_visit
  have h1 : 10^ℓ * (2*(sl (10^ℓ) r (vis (K*L))).card+1) ≤ K*((4*n+17)*v L) := by
    have hh : K ≤ K*v L := by nlinarith
    nlinarith
  have h2 := Nat.mul_le_mul_left (K^4422) h1
  have h3 := Nat.mul_le_mul_left K h
  have h4 : K*L=10^ℓ * 10^(n+2+(n+2+d)-ℓ) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega : ℓ≤n+2+(n+2+d)),← s.nxt.lg]
  have res : K^4422 * (2*(sl (10^ℓ) r (vis (K*L))).card+1) ≤
      10^(n+2+(n+2+d)-ℓ) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<10^ℓ)
    rw [← h4,mul_left_comm]
    refine h2.trans ?_
    rw [mul_left_comm, ← mul_assoc (K^4422)]
    exact h3
  unfold fct
  exact_mod_cast res

theorem sparse_block {u : ℕ} (hu : u<K) (h : K^4422*(4*n+17)*v L ≤ L)
    (hh : u ∉ (range (n+3)).image (fun ℓ => 10^ℓ-1)) :
    K*(blk (K*L) u).card ≤ 2*v (K*L)+K := by
  have hn : u<10^(n+2) := by rwa [← s.kg]
  rcases index_case (k:=n+2+(n+2+d)) (by omega) hn with ⟨ℓ,hℓ,he⟩|⟨ℓ,hℓ,_,_,hr⟩
  · exact (hh (mem_image.mpr ⟨ℓ,mem_range.mpr (by omega),by simp [he.symm]⟩)).elim
  rw [← s.nxt.lg] at hr
  have hbig : 10000 ≤ 10^(n+2+(n+2+d)-ℓ) :=
    s.big.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (hr.sparse hbig s.kpos (s.small_fibres h hℓ)).trans
    (Nat.add_le_add_left (by rw [s.kg];exact Nat.pow_le_pow_right (by decide) hℓ) _)

theorem sparse_grow (h : K^4422*(4*n+17)*v L ≤ L) :
    v (K*(K*L)) ≤ (n+7)*v (K*L) := by
  let T := (range (n+3)).image (fun ℓ => 10^ℓ-1)
  let X := fun u => K*(blk (K*L) u).card
  have h1 : ∀ u ∈ range K, X u ≤ 2*v (K*L)+K + (if u ∈ T then K*v (K*L) else 0) := by
    intro u hu
    by_cases hh : u∈T
    · rw [if_pos hh]
      obtain ⟨ℓ,hℓ,he⟩ := mem_image.mp hh
      have he' : u+1=10^ℓ := by
        have h' : 0<(10:ℕ)^ℓ := by positivity
        omega
      have hw : (blk (K*L) u).card ≤ v (K*L) := by rw [s.nxt.lg]; exact boundary he'
      exact (Nat.mul_le_mul_left K hw).trans (Nat.le_add_left ..)
    · rw [if_neg hh,add_zero]
      exact s.sparse_block (mem_range.mp hu) h hh
  have h2 := sum_le_sum h1
  have ht : ((range K).filter (· ∈ T)).card ≤ n+3 :=
    (card_le_card (show (range K).filter (· ∈ T) ⊆ T from fun x hx => (mem_filter.mp hx).2)).trans
      (card_image_le.trans (by simp))
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_range,← sum_filter,sum_const,smul_eq_mul] at h2
  unfold X at h2
  rw [← mul_sum] at h2
  have h3 := Nat.mul_le_mul_right (K*v (K*L)) ht
  have hv := Nat.mul_le_mul_left K s.nxt.simple_visit
  have h4 := Nat.mul_le_mul_left K (decomp_all (K:=K) s.nxt.lpos)
  apply Nat.le_of_mul_le_mul_left _ (show 0<K by have := s.kpos;omega)
  nlinarith

end Stage
end
end PalWalk

/-! ## Iteration and the lower bound from first crossings -/

namespace PalWalk
noncomputable section

def seed (K L : ℕ) : Prop := 1000000000*L + K*v L ≤ K*L
def factor (n K : ℕ) := K^4422*(4*n+17)

theorem next_seed {K L A C : ℕ} (_hk : 1≤K)
    (hs : 1000000000*L + K*A ≤ K*L)
    (hc : C ≤ (K*K-K)*A) :
    1000000000*(K*(K*L)) + K*C ≤ K*(K*(K*L)) := by
  have h1 := Nat.mul_le_mul_left (K*K) hs
  have h2 := Nat.mul_le_mul_left K (hc.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  linarith

theorem next_ratio {K L A C i : ℕ} (hk : 1≤K)
    (hi : (K+i)*A ≤ K*L) (hc : C ≤ (K*K-K)*A) :
    (K+(i+1))*C ≤ K*(K*(K*L)) := by
  have he : K*K-K+K=K*K := Nat.sub_add_cancel (by nlinarith)
  have h1 : (K+(i+1))*(K*K-K) ≤ K*K*(K+i) := by
    nlinarith [congrArg (fun z => (K+(i+1))*z) he, Nat.zero_le (i*K)]
  have h2 := Nat.mul_le_mul_right A h1
  have h3 := Nat.mul_le_mul_left (K*K) hi
  have h4 := Nat.mul_le_mul_left (K+(i+1)) hc
  linarith

theorem growth_base (n : ℕ) : 2*(n+7)*(n+7) ≤ 10^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+2=n+2+1 by omega,pow_succ]
    nlinarith

variable {n d G K U L : ℕ}
namespace Stage
variable (s : Stage n d G K U L)
include s

theorem arbitrarily_thin (h : seed K L) (i : ℕ) :
    ∃ d' U' L', Stage n d' G K U' L' ∧ seed K L' ∧ (K+i)*v L' ≤ K*L' := by
  induction i with
  | zero =>
    exact ⟨d,U,L,s,h,by simpa using Nat.mul_le_mul_left K (v_le L)⟩
  | succ i ih =>
    obtain ⟨d',U',L',s',hs,hi⟩ := ih
    have hk : 1≤K := le_of_lt s.kpos
    have hc := s'.shrink hs
    exact ⟨_,_,_,s'.nxt.nxt,next_seed hk hs hc,next_ratio hk hi hc⟩

theorem growth : 2*(n+7)*(n+7) ≤ K := by rw [s.kg];exact growth_base n

theorem no_thin_aux (i : ℕ)
    (h : factor n K * v L ≤ L)
    (h' : factor n K * v (K*L) ≤ K*L) :
    2^i * (K*L) ≤ 1000*v (K*L)*v (K*L) := by
  induction i generalizing d U L with
  | zero => simpa using s.nxt.square_bound
  | succ i ih =>
    have h1 := s.sparse_grow h
    have h2 : n+7 ≤ K := by nlinarith [s.growth]
    have h3 : factor n K * v (K*(K*L)) ≤ K*(K*L) := by
      have h4 := Nat.mul_le_mul_left (factor n K) (h1.trans (Nat.mul_le_mul_right _ h2))
      rw [mul_left_comm (factor n K) K] at h4
      exact h4.trans (Nat.mul_le_mul_left K h')
    have hh := ih s.nxt h' h3
    have h5 := Nat.mul_le_mul h1 h1
    have h6 := Nat.mul_le_mul_right (v (K*L)*v (K*L)) s.growth
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (show 0<K by have := s.kpos;omega)
    linarith

theorem impossible (h : seed K L) : False := by
  let F := factor n K
  obtain ⟨d',U',L',t,_,ht⟩ := s.arbitrarily_thin h (K*(12*F))
  have hk := s.kpos
  have hF : 12*F*v L' ≤ L' := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<K by omega)
    linarith [Nat.zero_le (K*v L')]
  have h1 : F*v L' ≤ L' := by linarith [Nat.zero_le (F*v L')]
  have h2 : F*v (K*L') ≤ K*L' := by
    have hh := Nat.mul_le_mul_left F t.upper_nat
    have hh' := Nat.mul_le_mul_left K hF
    linarith [Nat.mul_le_mul_right (F*v L') (show K+11≤12*K by omega)]
  let i := 1000*v (K*L')*v (K*L')
  have h3 : 2^i * (K*L') ≤ i := t.no_thin_aux i h1 h2
  have h4 : 0<K*L' := t.nxt.lpos
  have h5 := Nat.mul_le_mul_left (2^i) (show 1≤K*L' from h4)
  have h6 := Nat.lt_two_pow_self (n:=i)
  omega
end Stage
end
end PalWalk

/-! ## Amplification of a single omission and the contradiction -/

open OMA.S_oeis_a228730 Finset
namespace PalWalk
noncomputable section
open scoped Classical

theorem holes_mono {X Y : ℕ} (h : X≤Y) : (holes X).card ≤ (holes Y).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hl,hn⟩ := mem_holes.mp hx
  exact mem_holes.mpr ⟨hl.trans_le h,hn⟩

theorem amp {U d : ℕ} (he : U=10^(d+1)) (hh : 20≤(holes U).card) :
    U*(holes U).card ≤ 20*(holes (U*U)).card := by
  have h := reflections he le_rfl
  have h1 : U=10*10^d := by rw [he,pow_succ,mul_comm]
  have hh' := Nat.mul_le_mul_left U hh
  rw [h1] at h hh' ⊢
  linarith

theorem amp_first {U m d : ℕ} (he : U=10^(d+1)) (hm : 20*(m+1)≤U)
    (hmiss : m ∉ Set.range a) :
    U ≤ 20*(holes (U*U)).card := by
  have h := reflections he (show m+1≤U by omega)
  have h1 : U=10*10^d := by rw [he,pow_succ,mul_comm]
  have h2 : 1≤(holes (m+1)).card :=
    card_pos.mpr ⟨m,mem_holes.mpr ⟨Nat.lt_succ_self _,hmiss⟩⟩
  have h3 := Nat.mul_le_mul_left (10^d) h2
  omega

theorem seed_from_miss {m J t : ℕ} (he : J=10^(t+1)) (hj : 100000000000000≤J)
    (hm : m+1≤J) (hmiss : m ∉ Set.range a) :
    seed (J^4) (10*J^16) := by
  have h2 : J^2=10^(2*t+1+1) := by rw [he,← pow_mul];congr 1;omega
  have h4 : J^4=10^(4*t+3+1) := by rw [he,← pow_mul];congr 1;omega
  have h8 : J^8=10^(8*t+7+1) := by rw [he,← pow_mul];congr 1;omega
  have hA := amp_first h2 (by nlinarith : 20*(m+1)≤J^2) hmiss
  rw [show J^2*J^2=J^4 by ring] at hA
  have hB := amp h4 (by nlinarith)
  rw [show J^4*J^4=J^8 by ring] at hB
  have hAB : J^6 ≤ 400*(holes (J^8)).card := by
    linarith [Nat.mul_le_mul_left (J^4) hA]
  have h6 : J≤J^6 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0<J) (show 1≤6 by decide))
  have hC := amp h8 (by omega)
  rw [show J^8*J^8=J^16 by ring] at hC
  have hABC : J^14 ≤ 8000*(holes (J^16)).card := by
    linarith [Nat.mul_le_mul_left (J^8) hAB]
  have hD := holes_mono (show J^16≤10*J^16 by omega)
  have hX : 80000000000000 ≤ J^2 := by nlinarith
  have hE : 1000000000*(10*J^16) ≤ J^4*(holes (10*J^16)).card := by
    linarith [Nat.mul_le_mul_left (J^16) hX,Nat.mul_le_mul_left (J^4) hABC,
      Nat.mul_le_mul_left (J^4) hD]
  unfold seed
  linarith [congrArg (fun z : ℕ => J^4*z) (holes_add (10*J^16))]

theorem initial {J t : ℕ} (he : J=10^(t+1)) :
    Stage (4*t+2) (12*t+13) (10^(4*t+3)) (J^4) (10*10^(12*t+13)) (10*J^16) where
  hg := rfl
  hk := by rw [he,← pow_mul, mul_comm 10,← pow_succ];congr 1;omega
  hu := rfl
  hl := by
    rw [he,← pow_mul,mul_left_comm (10^(4*t+3)) 10,← pow_add]
    rw [show (t+1)*16=4*t+3+(12*t+13) by omega]
  hn := ⟨2*t+1,by omega⟩
  ho := ⟨6*t+6,by omega⟩
  hd := by omega

theorem onto : Function.Surjective a := by
  intro m
  by_contra h
  let t := m+100000000000000
  let J := 10^(t+1)
  have ht : t+1 < J := (Nat.lt_two_pow_self (n:=t+1)).trans_le
    (Nat.pow_le_pow_left (by decide : 2≤10) _)
  exact (initial (t:=t) (J:=J) rfl).impossible
    (seed_from_miss (t:=t) (J:=J) rfl (by unfold t at ht;omega)
      (by unfold t at ht;omega) h)
end
end PalWalk

theorem oma_root_main_oeis_a228730 : type_of% @OMA.S_oeis_a228730.main := by
  exact ⟨PalWalk.inj, PalWalk.onto⟩

-- Tail (Claude Code): H2 holds with L := 0: every n occurs (the root's bijectivity, surjective half).
theorem OMA.solution : OMA.R_oeis_a228730_R1.H2 := by
  refine ⟨0, fun n => ?_⟩
  obtain ⟨i, hi⟩ := oma_root_main_oeis_a228730.2 n
  exact ⟨0, le_rfl, i, by omega⟩
