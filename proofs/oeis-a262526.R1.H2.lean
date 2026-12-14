import OMAReductions.R_oeis_a262526_R1

-- Step oeis-a262526.R1.H2 of reduction oeis-a262526.R1.
-- The body below is the ACCEPTED root proof proofs/oeis-a262526.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_oeis_a262526, which the reduction imports); and its final theorem is renamed (OMA.solution -> oma_root_main_oeis_a262526).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

/-!
# Three-palindrome counts at the 37 listed indices of A262526

For large integers a two-digit recursion gives a uniform lower bound.
The finite range is proved by exact integer polynomial arithmetic.
-/

namespace Pal262
open Finset OMA.S_oeis_a262526

/- The coefficients are packed in base 2^31. The top bit in each field tests
whether adding an offset reaches 2^30. The bound on every coefficient
prevents a carry from one field into the next. -/

def bitw : ℕ := 31
def B : ℕ := 2147483648
def H : ℕ := 1073741824
def dgt (i : ℕ) := 1 <<< (bitw * i)
def rep (i : ℕ) := (dgt i - 1) / (B - 1)
def block (k x : ℕ) :=
  let y := x + (x <<< (bitw * k))
  let z := y + (y <<< (bitw * (k*2)))
  z + (z <<< (bitw * (k*4))) + (y <<< (bitw * (k*8)))
def grow (k x : ℕ) := block k x - x
def padded : ℕ → ℕ → ℕ
 | 0, _ => 1
 | 1, t => block t 1
 | l+2, t => block ((10^(l+1)+1)*t) (padded l (10*t))
def whole : ℕ → ℕ → ℕ
 | 0, _ => 1
 | 1, t => block t 1
 | l+2, t => whole (l+1) t + grow ((10^(l+1)+1)*t) (padded l (10*t))
def capped (t : ℕ) := whole 7 t + (padded 4 (100*t) <<< (bitw*(10000001*t)))
def burn (f : ℕ → ℕ) := let a := f 1; a * (a * a + 3*f 2) + 2 * f 3
def scan (v lo hi req : ℕ) : Bool :=
  let mask := H * (rep hi - rep lo)
  ((v + (H-req)*rep hi) &&& mask) == mask


def pull (v i : ℕ) := (v >>> (bitw * i)) % B
def grain {α : Type} (s : Finset α) (f : α → ℕ) (i : ℕ) :=
  (s.filter (fun x ↦ f x = i)).card
def charge {α : Type} (s : Finset α) (f : α → ℕ) :=
  ∑ x ∈ s, dgt (f x)

theorem dgt_eq (i : ℕ) : dgt i = B^i := by
  simp [dgt, Nat.shiftLeft_eq, pow_mul, bitw, B]

theorem rep_eq (i : ℕ) : rep i = ∑ j ∈ range i, B^j := by
  rw [Nat.geomSum_eq (by decide : 2 ≤ B), rep, dgt_eq]

theorem rep_succ (i : ℕ) : rep (i+1) = rep i + B^i := by
  simp [rep_eq, sum_range_succ]

theorem rep_mod {i n : ℕ} (h : i ≤ n) : rep n % (B^i) = rep i % (B^i) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [rep_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow B h),
        Nat.add_zero, Nat.mod_mod, ih]

theorem rep_mono {i n : ℕ} (h : i ≤ n) : rep i ≤ rep n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [rep_succ]; omega

theorem scale_lt (i : ℕ) : H * rep i < B^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [rep_succ, mul_add, pow_succ]
    unfold B H at *
    omega

theorem pull_eq (v i : ℕ) : pull v i = v / B^i % B := by
  rw [pull, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem pull_mod (v i : ℕ) : pull v i = (v % B^(i+1)) / B^i := by
  rw [pull_eq, pow_succ, Nat.mod_mul_right_div_self]

theorem marker (v i : ℕ) :
    v.testBit (30 + bitw * i) = true ↔ H ≤ pull v i := by
  rw [Nat.testBit_add, show (2:ℕ)^(bitw*i) = B^i by rw [pow_mul]; rfl, pull_eq]
  have h : ((v / B^i) % B).testBit 30 = (v / B^i).testBit 30 := by
    rw [show B = 2 ^ 31 from rfl, Nat.testBit_mod_two_pow]
    rfl
  rw [← h, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  norm_num [B,H]
  omega

theorem bandBit {i lo hi : ℕ} (h : lo ≤ i) (g : i < hi) :
    (H * (rep hi - rep lo)).testBit (30 + bitw * i) = true := by
  rw [marker, pull_mod]
  have hl := rep_mono h
  have hm : H * (rep hi - rep lo) % B^(i+1)
          = H * (rep (i+1) - rep lo) % B^(i+1) := by
    suffices Nat.ModEq (B^(i+1)) (rep hi - rep lo) (rep (i+1) - rep lo) from
      this.mul_left H
    exact Nat.ModEq.sub (rep_mono (h.trans g.le)) (rep_mono (h.trans (Nat.le_succ i)))
      (show Nat.ModEq (B^(i+1)) (rep hi) (rep (i+1)) from rep_mod g) (Nat.ModEq.refl _)
  rw [hm, Nat.mod_eq_of_lt (lt_of_le_of_lt
    (Nat.mul_le_mul_left H (Nat.sub_le (rep (i+1)) (rep lo))) (scale_lt _))]
  rw [Nat.le_div_iff_mul_le (by unfold B; positivity), rep_succ]
  exact Nat.mul_le_mul_left _ (by omega)

def Encodes (v : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ n, Nat.ModEq (B^n) v (∑ i ∈ range n, B^i * a i)

theorem encode_charge {α : Type} (s : Finset α) (f : α → ℕ) (w : ℕ) :
    Encodes (w * charge s f) (fun i ↦ w * grain s f i) := by
  intro n
  suffices Nat.ModEq (B^n) (charge s f) (∑ i ∈ range n, B^i * grain s f i) by
    have g := this.mul_left w
    rw [Finset.mul_sum] at g
    simpa only [mul_left_comm w] using g
  have h : (∑ i ∈ range n, B^i * grain s f i) =
      ∑ x ∈ s, ∑ i ∈ range n, if f x = i then B^i else 0 := by
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [← sum_filter]
    simp [grain, mul_comm]
  rw [h]
  unfold charge
  apply Nat.ModEq.sum
  intro x _
  rw [dgt_eq, sum_ite_eq]
  by_cases h : f x ∈ range n
  · rw [if_pos h]
  · rw [if_neg h]
    simp only [mem_range, not_lt] at h
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B h)

theorem below {a : ℕ → ℕ} (ha : ∀ i, a i < B) (n : ℕ) :
    (∑ i ∈ range n, B^i * a i) < B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < B^n + B^n * a n := Nat.add_lt_add_right ih _
      _ = B^n * (a n+1) := by ring
      _ ≤ B^n * B := Nat.mul_le_mul_left _ (ha n)

theorem packed_pull {v n i c : ℕ} {a : ℕ → ℕ} (hv : Encodes v a)
    (ha : ∀ i, a i < H) (hc : c ≤ H) (h : i < n) :
    pull (v + c * rep n) i = a i + c := by
  have hh : ∀ j, a j + c < B := by
    intro j
    have := ha j
    unfold H B at *
    omega
  have q : Nat.ModEq (B^(i+1)) (v+c*rep n) (∑ j ∈ range (i+1), B^j * (a j+c)) := by
    have r : Nat.ModEq (B^(i+1)) (rep n) (rep (i+1)) := rep_mod h
    have t := (hv (i+1)).add (r.mul_left c)
    simp only [rep_eq, sum_mul, mul_add, sum_add_distrib, mul_comm c] at t ⊢
    exact t
  rw [pull_mod, show (v+c*rep n) % B^(i+1) = _ % B^(i+1) from q,
    Nat.mod_eq_of_lt (below (a := fun j ↦ a j+c) hh _), sum_range_succ,
    Nat.add_mul_div_left _ _ (show 0 < B^i by unfold B; positivity),
    Nat.div_eq_of_lt (below (a := fun j ↦ a j+c) hh _), zero_add]

theorem exact_pull {v : ℕ} {a : ℕ → ℕ} (hv : Encodes v a)
    (ha : ∀ i, a i < H) (i : ℕ) : pull v i = a i := by
  simpa using packed_pull hv ha (Nat.zero_le _) (lt_add_one i)

theorem scan_ok {v lo hi req : ℕ} {a : ℕ → ℕ} (hv : Encodes v a)
    (ha : ∀ i, a i < H) (hr : req ≤ H) (hs : scan v lo hi req = true)
    {i : ℕ} (hl : lo ≤ i) (hh : i < hi) : req ≤ a i := by
  simp only [scan, beq_iff_eq] at hs
  have h := congrArg (fun x : ℕ ↦ x.testBit (30+bitw*i)) hs
  simp only [Nat.testBit_and, bandBit hl hh, Bool.and_true] at h
  rw [marker, packed_pull hv ha (Nat.sub_le H req) hh] at h
  omega

/- A row contains all palindromes of a prescribed width, with zeros allowed
at both ends. In contrast, ps consists of ordinary palindromes of bounded
length. For the upper finite interval it suffices to enlarge ps 7 by the
eight-digit palindromes beginning with 10. -/

def wrap (l a x : ℕ) := a + 10 * (x + 10^l * a)
def shell (l : ℕ) (s t : Finset ℕ) := (s ×ˢ t).image (fun p ↦ wrap l p.1 p.2)
def row : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => range 10
  | l+2 => shell l (range 10) (row l)
def ps : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => range 10
  | l+2 => ps (l+1) ∪ shell l ((range 10).erase 0) (row l)
def heads := shell 6 {1} (shell 4 {0} (row 4))
def cap := ps 7 ∪ heads

theorem wrap_mod {l a x : ℕ} (h : a < 10) : wrap l a x % 10 = a := by
  rw [wrap, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem wrap_inj {l a b x y : ℕ} (ha : a < 10) (hb : b < 10)
    (h : wrap l a x = wrap l b y) : a = b ∧ x = y := by
  have e := congrArg (fun k ↦ k % 10) h
  simp only [wrap_mod ha, wrap_mod hb] at e
  subst b
  unfold wrap at h
  exact ⟨rfl, by omega⟩

theorem shell_inj {l : ℕ} {s t : Finset ℕ} (h : ∀ a ∈ s, a < 10) :
    Set.InjOn (fun p : ℕ × ℕ ↦ wrap l p.1 p.2) ↑(s ×ˢ t) := by
  intro ⟨a,u⟩ hau ⟨b,v⟩ hbv he
  exact Prod.ext (wrap_inj (h a (mem_product.mp hau).1) (h b (mem_product.mp hbv).1) he).1
    (wrap_inj (h a (mem_product.mp hau).1) (h b (mem_product.mp hbv).1) he).2

theorem shell_mem {a x l : ℕ} {s t : Finset ℕ} (ha : a ∈ s) (hx : x ∈ t) :
    wrap l a x ∈ shell l s t :=
  mem_image.mpr ⟨(a,x), mem_product.mpr ⟨ha,hx⟩,rfl⟩

theorem row_mem {l a x : ℕ} (ha : a < 10) (hx : x ∈ row l) :
    wrap l a x ∈ row (l+2) := by
  rw [row]
  exact shell_mem (mem_range.mpr ha) hx

theorem row_card (l : ℕ) : (row l).card = 10^((l+1)/2) := by
  match l with
  | 0 => simp [row]
  | 1 => simp [row]
  | l+2 =>
    rw [row, shell, card_image_of_injOn (shell_inj (fun _ h ↦ mem_range.mp h)),
      card_product, card_range, row_card l, show (l+2+1)/2 = (l+1)/2+1 by omega, pow_succ]
    exact mul_comm _ _

def reads (l n : ℕ) := ∃ ds : List ℕ, ds.length = l ∧ ds.reverse = ds ∧
  (∀ x ∈ ds, x < 10) ∧ Nat.ofDigits 10 ds = n

theorem wrap_val {l a : ℕ} {ds : List ℕ} (hl : ds.length = l) :
    Nat.ofDigits 10 (a :: (ds ++ [a])) = wrap l a (Nat.ofDigits 10 ds) := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, hl, Nat.ofDigits_singleton, wrap]

theorem row_reads (l : ℕ) (n : ℕ) (h : n ∈ row l) : reads l n := by
  match l with
  | 0 =>
    simp [row] at h
    subst n
    exact ⟨[],rfl,rfl,by simp, Nat.ofDigits_nil⟩
  | 1 =>
    simp [row] at h
    exact ⟨[n],rfl,rfl,by simpa using h, Nat.ofDigits_singleton⟩
  | l+2 =>
    rw [row, shell, mem_image] at h
    obtain ⟨⟨a,x⟩,ha,rfl⟩ := h
    obtain ⟨ha,hx⟩ := mem_product.mp ha
    have ha' := mem_range.mp ha
    obtain ⟨ds,hl,hr,hd,hv⟩ := row_reads l x hx
    refine ⟨a :: (ds ++ [a]), by simp [hl], by simp [hr], ?_, ?_⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | hb | rfl
      · exact ha'
      · exact hd _ hb
      · exact ha'
    · rw [wrap_val hl,hv]

theorem reads_row (l : ℕ) (ds : List ℕ) (hl : ds.length = l)
    (hr : ds.reverse = ds) (hd : ∀ x ∈ ds, x < 10) :
    Nat.ofDigits 10 ds ∈ row l := by
  match l with
  | 0 => simp only [List.length_eq_zero_iff] at hl; simp [row, hl]
  | 1 =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hl
    simpa [row] using hd a (by simp)
  | l+2 =>
    cases ds with
    | nil => simp at hl
    | cons a ds =>
      rcases List.eq_nil_or_concat' ds with rfl | ⟨t,b,rfl⟩
      · simp at hl
      have hlen : t.length = l := by simpa using hl
      have hr' : b = a ∧ t.reverse ++ [a] = t ++ [b] := by simpa using hr
      obtain ⟨rfl,hr'⟩ := hr'
      rw [wrap_val hlen]
      apply row_mem (hd b (by simp))
      exact reads_row l t hlen (List.append_inj_left hr' (by simp))
        (fun x hx ↦ hd x (by simp [hx]))

theorem wrapped_pal {l a x : ℕ} (ha : a < 10) (hne : 0 < a) (hx : x ∈ row l) :
    IsPal (wrap l a x) ∧ (Nat.digits 10 (wrap l a x)).length = l+2 := by
  obtain ⟨ds,hl,hr,hd,hv⟩ := row_reads l x hx
  have hh : Nat.digits 10 (wrap l a x) = a :: (ds ++ [a]) := by
    rw [← hv, ← wrap_val hl]
    refine Nat.digits_ofDigits 10 (by decide) _ ?_ ?_
    · intro b hb
      simp at hb
      rcases hb with rfl | hb | rfl
      · exact ha
      · exact hd _ hb
      · exact ha
    · intro h
      simpa only [← List.cons_append, List.getLast_append_singleton] using hne.ne'
  simp [IsPal, hh, hr, hl]

theorem pos_shell {l n : ℕ} (h : n ∈ shell l ((range 10).erase 0) (row l)) :
    IsPal n ∧ (Nat.digits 10 n).length = l+2 := by
  obtain ⟨⟨a,x⟩,ha,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hx⟩ := mem_product.mp ha
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  exact wrapped_pal (mem_range.mp ha) (Nat.pos_of_ne_zero hne) hx

theorem full_shell {l n : ℕ} (h : IsPal n) (hl : (Nat.digits 10 n).length = l+2) :
    n ∈ shell l ((range 10).erase 0) (row l) := by
  unfold IsPal at h
  have hd : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ hx ↦ Nat.digits_lt_base (by decide) hx
  have hv := Nat.ofDigits_digits 10 n
  have hn : n ≠ 0 := by rintro rfl; simp at hl
  have hlast : ∀ h, (Nat.digits 10 n).getLast h ≠ 0 := fun _ ↦ Nat.getLast_digit_ne_zero 10 hn
  generalize Nat.digits 10 n = ds at hl h hd hv hlast
  cases ds with
  | nil => simp at hl
  | cons a ds =>
    rcases List.eq_nil_or_concat' ds with rfl | ⟨t,b,rfl⟩
    · simp at hl
    have hlen : t.length = l := by simpa using hl
    have hr : b = a ∧ t.reverse ++ [a] = t ++ [b] := by simpa using h
    obtain ⟨rfl,hr⟩ := hr
    rw [← hv, wrap_val hlen]
    apply shell_mem
    · apply mem_erase.mpr
      exact ⟨by simpa using hlast (by simp), mem_range.mpr (hd b (by simp))⟩
    · exact reads_row l t hlen (List.append_inj_left hr (by simp))
        (fun x hx ↦ hd x (by simp [hx]))

theorem ps_spec (l n : ℕ) : n ∈ ps l ↔ IsPal n ∧ (Nat.digits 10 n).length ≤ l := by
  match l with
  | 0 =>
    simp [ps, IsPal, Nat.digits_eq_nil_iff_eq_zero]
    intro h
    simp [h]
  | 1 =>
    rw [ps, mem_range, Nat.digits_length_le_iff (by decide), pow_one]
    refine ⟨fun hn ↦ ⟨?_,hn⟩,And.right⟩
    interval_cases n <;> decide
  | l+2 =>
    rw [ps,mem_union,ps_spec (l+1)]
    constructor
    · rintro (⟨hn,h⟩|h)
      · exact ⟨hn,by omega⟩
      · exact ⟨(pos_shell h).1,(pos_shell h).2.le⟩
    · rintro ⟨hn,h⟩
      rcases Nat.lt_or_eq_of_le h with g|g
      · left; exact ⟨hn,by omega⟩
      · exact Or.inr (full_shell hn g)

theorem ps_disjoint (l : ℕ) :
    Disjoint (ps (l+1)) (shell l ((range 10).erase 0) (row l)) := by
  apply disjoint_left.mpr
  intro n h g
  have := ((ps_spec _ _).mp h).2
  have := (pos_shell g).2
  omega

theorem heads_spec {n : ℕ} (h : n ∈ heads) :
    IsPal n ∧ (Nat.digits 10 n).length = 8 := by
  obtain ⟨⟨a,x⟩,ha,rfl⟩ := mem_image.mp h
  obtain ⟨ha,hx⟩ := mem_product.mp ha
  obtain ⟨⟨b,y⟩,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,hy⟩ := mem_product.mp hb
  change a ∈ ({1} : Finset ℕ) at ha
  change b ∈ ({0} : Finset ℕ) at hb
  simp at ha hb
  subst a b
  exact wrapped_pal (l := 6) (a := 1) (x := wrap 4 0 y) (by decide) (by decide)
    (row_mem (a := 0) (by decide) hy)

theorem cap_disjoint : Disjoint (ps 7) heads := by
  apply disjoint_left.mpr
  intro n h g
  have := ((ps_spec _ _).mp h).2
  have := (heads_spec g).2
  omega

theorem cap_pal {n : ℕ} (h : n ∈ cap) : IsPal n := by
  rcases mem_union.mp h with g | g
  · exact ((ps_spec _ _).mp g).1
  · exact (heads_spec g).1

theorem shell_card {l : ℕ} {s t : Finset ℕ} (h : ∀ a ∈ s, a < 10) :
    (shell l s t).card = s.card * t.card := by
  rw [shell,card_image_of_injOn (shell_inj h),card_product]

theorem ps_card (l : ℕ) : (ps (l+2)).card = (ps (l+1)).card + 9 * 10^((l+1)/2) := by
  rw [ps,card_union_of_disjoint (ps_disjoint l),
    shell_card (fun _ h ↦ mem_range.mp (mem_erase.mp h).2),row_card]
  rfl

def psNum : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | l+2 => psNum (l+1) + 9 * 10^((l+1)/2)

theorem psCount (l : ℕ) : (ps l).card = psNum l := by
  match l with
  | 0 => simp [ps,psNum]
  | 1 => simp [ps,psNum]
  | l+2 => rw [ps_card,psCount (l+1),psNum]

theorem card7 : (ps 7).card = 10999 := psCount 7
theorem card6 : (ps 6).card = 1999 := psCount 6

theorem cap_card : cap.card = 11099 := by
  have x : heads.card = 100 := by
    rw [heads, shell_card (s := {1}) (by simp), shell_card (s := {0}) (by simp), row_card]
    norm_num
  exact (card_union_of_disjoint cap_disjoint).trans (congrArg₂ (· + ·) card7 x)

/- Evaluation of the generating functions by repeated shifts and addition. -/

def feval (s : Finset ℕ) (t : ℕ) := ∑ n ∈ s, dgt (n*t)

theorem dgt_add (a b : ℕ) : dgt (a+b) = dgt a * dgt b := by simp [dgt_eq, pow_add]
theorem dgt_mul (a b : ℕ) : dgt (a*b) = dgt a ^ b := by simp [dgt_eq, pow_mul]
theorem dgt_zero : dgt 0 = 1 := by simp [dgt_eq]
theorem sh_digit (x i : ℕ) : x <<< (bitw*i) = dgt i * x := by
  simp [dgt,Nat.shiftLeft_eq,mul_comm]

theorem block_eq (k x : ℕ) :
    block k x = ∑ a ∈ range 10, dgt (k*a) * x := by
  simp only [block, sh_digit, dgt_mul, sum_range_succ, sum_range_zero]
  ring

theorem grow_eq (k x : ℕ) :
    grow k x = ∑ a ∈ (range 10).erase 0, dgt (k*a) * x := by
  have h := sum_erase_add (range 10) (fun a ↦ dgt (k*a)*x) (a := 0) (by decide)
  simp only [mul_zero,dgt_zero,one_mul] at h
  rw [grow,block_eq, ← h,Nat.add_sub_cancel]

theorem feval_shell {l : ℕ} {ds xs : Finset ℕ} (t : ℕ) (h : ∀ a ∈ ds, a < 10) :
    feval (shell l ds xs) t =
    ∑ a ∈ ds, dgt (((10^(l+1)+1)*t)*a) * feval xs (10*t) := by
  rw [feval, shell, sum_image (shell_inj h), sum_product]
  refine sum_congr rfl ?_
  intro a _
  rw [feval,mul_sum]
  refine sum_congr rfl ?_
  intro x _
  dsimp
  rw [← dgt_add]
  congr 1
  unfold wrap
  ring

theorem feval_low (t : ℕ) : feval (range 10) t = block t 1 := by
  rw [block_eq,feval]
  simp [mul_comm]

theorem eval_row (l t : ℕ) : feval (row l) t = padded l t := by
  match l with
  | 0 => simp [row,padded,feval,dgt_zero]
  | 1 => rw [row, padded,feval_low]
  | l+2 =>
    rw [row,padded,feval_shell t (fun _ h ↦ mem_range.mp h),block_eq]
    simp_rw [eval_row l (10*t)]

theorem feval_union {s t : Finset ℕ} (h : Disjoint s t) (u : ℕ) :
    feval (s ∪ t) u = feval s u + feval t u := by
  rw [feval, sum_union h]
  rfl

theorem eval_ps (l t : ℕ) : feval (ps l) t = whole l t := by
  match l with
  | 0 => simp [ps,whole,feval,dgt_zero]
  | 1 => rw [ps,whole,feval_low]
  | l+2 =>
    rw [ps,whole,feval_union (ps_disjoint l), eval_ps (l+1) t,
      feval_shell t (fun _ h ↦ mem_range.mp (mem_erase.mp h).2),grow_eq]
    simp_rw [eval_row l (10*t)]

theorem eval_cap (t : ℕ) : feval cap t = capped t := by
  have hx : feval heads t = dgt (10000001*t) * padded 4 (100*t) := by
    rw [heads,feval_shell t (ds := {1}) (by simp),sum_singleton,
      feval_shell (10*t) (ds := {0}) (by simp),sum_singleton,eval_row]
    simp only [mul_one,mul_zero,dgt_zero,one_mul,← mul_assoc]
    rfl
  rw [cap,feval_union cap_disjoint,eval_ps,hx,capped,sh_digit]

/- For a finite set S put F(X) = sum of X^s over s in S. The polynomial
F(X)^3 + 3 F(X) F(X^2) + 2 F(X^3) counts each sorted triple six times.
Induction adjoining a largest element also handles repeated summands. -/

abbrev Triple := ℕ × ℕ × ℕ
def total (p : Triple) := p.1 + p.2.1 + p.2.2
def pairs (s : Finset ℕ) := (s ×ˢ s).filter (fun p ↦ p.1 ≤ p.2)
def trio (s : Finset ℕ) := (s ×ˢ s ×ˢ s).filter (fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2)
def answer (n : ℕ) :=
  ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t ↦
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsPal t.1 ∧ IsPal t.2.1 ∧ IsPal t.2.2)

theorem mem_answer {x y z n : ℕ} : (x,y,z) ∈ answer n ↔
    x ≤ y ∧ y ≤ z ∧ x+y+z = n ∧ IsPal x ∧ IsPal y ∧ IsPal z := by
  simp only [answer,mem_filter,mem_product,mem_range]
  grind

theorem trio_insert {a : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < a) :
    trio (insert a s) = trio s ∪
      (pairs (insert a s)).image (fun p ↦ (p.1,p.2,a)) := by
  ext ⟨x,y,z⟩
  simp [trio,pairs]
  grind

theorem pairs_insert {a : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < a) :
    pairs (insert a s) = pairs s ∪
      (insert a s).image (fun p ↦ (p,a)) := by
  ext ⟨x,y⟩
  simp [pairs]
  grind

theorem pair_charge {a : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < a) :
    charge (pairs (insert a s)) (fun p ↦ p.1+p.2) =
    charge (pairs s) (fun p ↦ p.1+p.2) + feval (insert a s) 1 * dgt a := by
  have hd : Disjoint (pairs s) ((insert a s).image (fun p ↦ (p,a))) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    simp [pairs] at h₁ h₂
    grind
  rw [charge,pairs_insert h,sum_union hd,sum_image]
  · simp [charge,dgt_add,feval,sum_mul]
  · intro x _ y _ he
    simpa using he

theorem trio_charge {a : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < a) :
    charge (trio (insert a s)) total =
    charge (trio s) total + charge (pairs (insert a s)) (fun p ↦ p.1+p.2) * dgt a := by
  have hd : Disjoint (trio s)
      ((pairs (insert a s)).image (fun p ↦ (p.1,p.2,a))) := by
    apply disjoint_left.mpr
    rintro ⟨x,y,z⟩ h₁ h₂
    simp [trio,pairs] at h₁ h₂
    grind
  rw [charge,trio_insert h,sum_union hd,sum_image]
  · simp [charge,total,dgt_add,sum_mul]
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ he
    simpa using he

theorem feval_insert {a t : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, x < a) :
    feval (insert a s) t = dgt a ^ t + feval s t := by
  rw [feval, sum_insert (show a ∉ s from fun hs ↦ (h a hs).false), dgt_mul, feval]

theorem pair_eval (s : Finset ℕ) :
    feval s 1 * feval s 1 + feval s 2 = 2 * charge (pairs s) (fun p ↦ p.1+p.2) := by
  induction s using Finset.induction_on_max with
  | empty => simp [feval,charge,pairs]
  | insert a s h ih =>
    rw [pair_charge h,feval_insert h, feval_insert h]
    nlinarith only [ih]

theorem burn_eval (s : Finset ℕ) : burn (feval s) = 6 * charge (trio s) total := by
  induction s using Finset.induction_on_max with
  | empty => simp [burn,feval,charge,trio]
  | insert a s h ih =>
    have hp := pair_eval s
    simp only [burn] at ih ⊢
    rw [trio_charge h,pair_charge h,feval_insert h, feval_insert h, feval_insert h]
    linear_combination ih + 3 * dgt a * hp

theorem tri_bound (s t u : Finset ℕ) (f : Triple → Prop) [DecidablePred f] (k : ℕ) :
    grain ((s ×ˢ t ×ˢ u).filter f) total k ≤ s.card * t.card := by
  rw [grain, ← card_product]
  apply Finset.card_le_card_of_injOn (fun p ↦ (p.1,p.2.1))
  · rintro ⟨a,b,c⟩ h
    simp at h
    exact mem_product.mpr ⟨h.1.1.1,h.1.1.2.1⟩
  · rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ g e
    have eq₁ : a+b+c = k := (mem_filter.mp h).2
    have eq₂ : x+y+z = k := (mem_filter.mp g).2
    simp only [Prod.mk.injEq] at e ⊢
    omega

theorem trio_bound {s : Finset ℕ} (h : s.card ≤ 11099) (k : ℕ) :
    6 * grain (trio s) total k < H := by
  have t : grain (trio s) total k ≤ s.card * s.card :=
    tri_bound s s s (fun p ↦ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2) k
  have := t.trans (Nat.mul_le_mul h h)
  unfold H
  omega

theorem trio_below {s : Finset ℕ} (h : ∀ x ∈ s, IsPal x) (k : ℕ) :
    grain (trio s) total k ≤ r k := by
  change _ ≤ (answer k).card
  apply Finset.card_le_card
  rintro ⟨x,y,z⟩ g
  obtain ⟨gt,eq⟩ := mem_filter.mp g
  obtain ⟨gp,o⟩ := mem_filter.mp gt
  obtain ⟨gx,gb⟩ := mem_product.mp gp
  obtain ⟨gy,gz⟩ := mem_product.mp gb
  exact mem_answer.mpr ⟨o.1,o.2,eq,h _ gx,h _ gy,h _ gz⟩

theorem trio_eq {k : ℕ} {s : Finset ℕ} (h : ∀ x ∈ s, IsPal x)
    (mem : ∀ x, x ≤ k → IsPal x → x ∈ s) : grain (trio s) total k = r k := by
  apply le_antisymm (trio_below h k)
  change (answer k).card ≤ _
  apply Finset.card_le_card
  rintro ⟨x,y,z⟩ g
  obtain ⟨o,p,e,hx,hy,hz⟩ := mem_answer.mp g
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem x (by omega) hx,
    mem_product.mpr ⟨mem y (by omega) hy,mem z (by omega) hz⟩⟩,o,p⟩,e⟩

theorem small_eq {k : ℕ} (hk : k < 1000000) : grain (trio (ps 6)) total k = r k := by
  apply trio_eq (fun x h ↦ ((ps_spec _ _).mp h).1)
  intro u hu hpal
  exact (ps_spec _ _).mpr ⟨hpal,(Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
    (show u < 1000000 by omega)⟩

/- The kernel checks a chain of strict inequalities up to 132802, then a
uniform lower bound of 87 up to 14999999. Only the infinite tail remains. -/

def check (v : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => (a == 132802) && (pull v a == 516)
  | a :: b :: xs =>
    (decide (a < b)) && decide (b < 1000000) &&
      scan v (a+1) (b+1) (pull v a+1) && check v (b::xs)

theorem encoded_burn {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ k, feval s k = f k) :
    Encodes (burn f) (fun i ↦ 6 * grain (trio s) total i) := by
  rw [← funext h, burn_eval]
  exact encode_charge _ _ _

set_option maxRecDepth 6000 in
theorem short_check : check (burn (whole 6)) aData = true := by decide +kernel

theorem long_check : scan (burn capped) 132803 15000000 522 = true := by decide +kernel

theorem bounded {k : ℕ} (hk : 132802 < k) (hl : k < 15000000) : 86 < r k := by
  have he := encoded_burn eval_cap
  have hb := trio_bound (s := cap) (cap_card.le.trans (by decide))
  have hs := scan_ok he hb (by decide : 522 ≤ H) long_check (show 132803 ≤ k from hk) hl
  have ht := trio_below (s := cap) (fun _ h ↦ cap_pal h) k
  exact lt_of_lt_of_le (show 86 < grain (trio cap) total k from by omega) ht

theorem chain_correct {v : ℕ} {g : ℕ → ℕ} (hv : Encodes v g) (hb : ∀ i, g i < H)
    (he : ∀ i, i < 1000000 → g i = 6 * r i)
    (tail : ∀ n : ℕ, 132802 < n → 86 < r n)
    (xs : List ℕ) (hc : check v xs = true) : ∀ a ∈ xs, ∀ k : ℕ, a < k → r a < r k := by
  induction xs with
  | nil => simp
  | cons a ys ih =>
    cases ys with
    | nil =>
      simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
      obtain ⟨rfl,hv'⟩ := hc
      rw [exact_pull hv hb,he _ (by decide)] at hv'
      intro b hm k hk
      obtain rfl := List.mem_singleton.mp hm
      have := tail k hk
      omega
    | cons b xs =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hab,hb'⟩,hs⟩,ht⟩ := hc
      have ih' := ih ht
      have hstep (n : ℕ) (h : a < n) (hn : n ≤ b) : r a < r n := by
        have ha : pull v a + 1 ≤ H := by rw [exact_pull hv hb]; exact hb a
        have j := scan_ok hv hb ha hs (show a+1 ≤ n from h) (show n < b+1 by omega)
        rw [exact_pull hv hb,he _ (by omega),he _ (by omega)] at j
        omega
      intro c hm k hk
      rcases List.mem_cons.mp hm with rfl|hm
      · by_cases h : k ≤ b
        · exact hstep k hk h
        · exact lt_trans (hstep b hab le_rfl) (ih' b (by simp) k (by omega))
      · exact ih' c hm k hk

theorem glue (tail : ∀ n : ℕ, 15000000 ≤ n → 86 < r n) :
    ∀ a ∈ aData, ∀ k : ℕ, a < k → r a < r k := by
  have he := encoded_burn (eval_ps 6)
  have hb := trio_bound (s := ps 6) (card6.le.trans (by decide))
  apply chain_correct he hb (fun i h ↦ congrArg (6 * ·) (small_eq h)) _ aData short_check
  intro n hn
  rcases lt_or_ge n 15000000 with h|h
  · exact bounded hn h
  · exact tail n h

/- The inner palindromes have widths (l+2+d, l+1, l), with d equal to 0
or 1. At the two smallest widths for each d each admitted interval has
at least eight representations. -/

def shapes (d l : ℕ) := row (l+2+d) ×ˢ row (l+1) ×ˢ row l
def inside (d l n : ℕ) := (shapes d l).filter (fun p ↦ total p = n)
def span (d l n : ℕ) := 10 * 10^l ≤ n ∧ n ≤ 100 * 10^d * 10^l
def powerSum (d l : ℕ) := padded (l+2+d) 1 * (padded (l+1) 1 * padded l 1)

theorem triple_eval (s t u : Finset ℕ) :
    feval s 1 * (feval t 1 * feval u 1) = charge (s ×ˢ t ×ˢ u) total := by
  unfold feval charge
  rw [sum_product,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_product,Finset.sum_mul_sum t u,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro b _
  rw [Finset.mul_sum]
  simp only [mul_one,total,dgt_add,mul_assoc]

theorem shapes_eval (d l : ℕ) :
    Encodes (powerSum d l) (fun n ↦ (inside d l n).card) := by
  have h := encode_charge (shapes d l) total 1
  rw [shapes,← triple_eval,eval_row,eval_row,eval_row,one_mul] at h
  simpa only [one_mul, grain, powerSum,inside,shapes] using h

theorem shapes_bound (d l : ℕ) (h : d ≤ 1) (g : l ≤ 3) (k : ℕ) :
    (inside d l k).card < H := by
  have q := tri_bound (row (l+2+d)) (row (l+1)) (row l) (fun _ ↦ True) k
  simp only [filter_true] at q
  rw [row_card,row_card] at q
  apply lt_of_le_of_lt q
  have hx : 10 ^ ((l+2+d+1)/2) ≤ 10^3 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hy : 10 ^ ((l+1+1)/2) ≤ 10^2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide)

theorem base_scan (d l : ℕ) (hd : d ≤ 1) (hl : d+1 ≤ l) (hg : l ≤ d+2) :
    scan (powerSum d l) (10 * 10^l) (100 * 10^d * 10^l + 1) 8 = true := by
  interval_cases d <;> interval_cases l <;> decide +kernel

theorem inside_initial {d l n : ℕ} (hd : d ≤ 1) (hl : d+1 ≤ l) (hg : l ≤ d+2)
    (hn : span d l n) : 8 ≤ (inside d l n).card := by
  exact scan_ok (shapes_eval d l) (shapes_bound d l hd (by omega)) (by decide)
    (base_scan d l hd hl hg) hn.1 (Nat.lt_succ_of_le hn.2)

/- Choose the leading digits a and b. The units digit of the target fixes
the third digit. Internal steps have eight choices. At the outermost
step two choices with no leading zero suffice. -/

def lastD (n a b : ℕ) := (n + 20 - a - b) % 10
def code (d a b : ℕ) := 10 * 10^d * a + b
def Valid (top : Bool) (d t n a b : ℕ) : Prop :=
  a < 10 ∧ b < 10 ∧ code d a b + 2 ≤ t ∧ t < code d a b + 10 * 10^d ∧
    (top = true → 0 < a ∧ 0 < b ∧ 0 < lastD n a b)

def Picks (top : Bool) (d t n k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ × ℕ, Function.Injective f ∧
    ∀ i, Valid top d t n (f i).1 (f i).2

theorem lastD_mod (n a b : ℕ) (ha : a < 10) (hb : b < 10) :
    (a + b + lastD n a b) % 10 = n % 10 := by
  unfold lastD
  omega

theorem p_picks {t n : ℕ} (h : 10 ≤ t) (g : t ≤ 100) : Picks false 0 t n 8 := by
  refine ⟨fun i ↦ ((t-2-i.val)/10,(t-2-i.val)%10), ?_, ?_⟩
  · intro i j he
    apply Fin.ext
    simp only [Prod.mk.injEq] at he
    omega
  · intro i
    simp only [Valid,code,pow_zero,mul_one]
    exact ⟨by omega, by omega, by omega, by omega, by simp⟩

def qChoice (t i : ℕ) :=
  if i+2 ≤ t%100 then (t/100,i) else (t/100-1,i+2)

theorem q_picks {t n : ℕ} (h : 10 ≤ t) (g : t ≤ 1000) : Picks false 1 t n 8 := by
  refine ⟨fun i ↦ qChoice t i.val,?_,?_⟩
  · intro i j he
    apply Fin.ext
    simp only [qChoice] at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  · intro i
    simp only [qChoice]
    split <;> simp only [Valid,code,pow_one] <;>
      exact ⟨by omega,by omega,by omega,by omega,by simp⟩

def bump (n a b i : ℕ) := if i < lastD n a b then i else i+1

theorem good2 (n a b : ℕ) (i : Fin 2) (ha : a < 10) (hb : b ≤ 7) :
    bump n a b i.val ≤ 2 ∧ 0 < lastD n a (b+bump n a b i.val) := by
  unfold bump lastD
  split <;> omega

theorem picks_top {d t n a b : ℕ} (ha : 1 ≤ a) (ha' : a < 10)
    (hb : 1 ≤ b) (hb' : b ≤ 7) (ht : code d a b + 4 ≤ t)
    (ht' : t < code d a b + 10 * 10^d) : Picks true d t n 2 := by
  refine ⟨fun i ↦ (a,b+bump n a b i.val),?_,?_⟩
  · intro i j he
    apply Fin.ext
    simp only [Prod.mk.injEq,bump] at he
    split_ifs at he <;> omega
  · intro i
    obtain ⟨hbump,hc⟩ := good2 n a b i ha' hb'
    simp only [Valid,code] at ht ht' ⊢
    exact ⟨ha',by omega,by omega,by omega,fun _ ↦ ⟨ha,by omega,hc⟩⟩

theorem p_top {t n : ℕ} (h : 15 ≤ t) (g : t ≤ 106) : Picks true 0 t n 2 := by
  by_cases ht : 101 ≤ t
  · exact picks_top (a := 9) (b := 7) (by decide) (by decide) (by decide) (by decide)
      (by simp [code]; omega) (by simp [code]; omega)
  by_cases h0 : (t-4)%10 = 0
  · exact picks_top (a := (t-4)/10-1) (b := 7) (by omega) (by omega)
      (by decide) (by decide) (by simp [code]; omega) (by simp [code]; omega)
  exact picks_top (a := (t-4)/10) (b := min ((t-4)%10) 7) (by omega) (by omega)
    (by omega) (by omega) (by simp [code]; omega) (by simp [code]; omega)

theorem q_top {t n : ℕ} (h : 106 ≤ t) (g : t ≤ 149) : Picks true 1 t n 2 := by
  exact picks_top (a := 1) (b := 1) (by decide) (by decide) (by decide) (by decide)
    (by simp [code]; omega) (by simp [code]; omega)

/- Remove or add matching first and last digits of all three summands.
The inequalities defining Valid preserve the interval for the inner sum.
At the top, the different digit lengths fix the sorted order uniquely. -/

def frame (d l n a b : ℕ) :=
  code d a b * (100*10^l) + lastD n a b * (10*10^l) + (a+b+lastD n a b)
def innerN (d l n a b : ℕ) := (n - frame d l n a b) / 10
def layer (d l n a b : ℕ) (x : Triple) :=
  (wrap (l+2+d) a x.1,wrap (l+1) b x.2.1, wrap l (lastD n a b) x.2.2)
def rev3 (x : Triple) := (x.2.2,x.2.1,x.1)
def results (top : Bool) (d l n : ℕ) :=
  if top then (answer n).image rev3 else inside d (l+2) n

theorem lastD_lt (n a b : ℕ) : lastD n a b < 10 := Nat.mod_lt _ (by decide)

theorem frame_ok {top : Bool} {d l n a b : ℕ} (hl : 1 ≤ l)
    (h : Valid top d (n / (100*10^l)) n a b) :
    span d l (innerN d l n a b) ∧ frame d l n a b + 10 * innerN d l n a b = n := by
  obtain ⟨ha,hb,ht,ht',_⟩ := h
  have hc := lastD_lt n a b
  have hw : 10 ≤ 10^l := Nat.le_self_pow (by omega) 10
  have hpos : 0 < 100*10^l := by positivity
  have le := (Nat.le_div_iff_mul_le hpos).mp ht
  have lt := (Nat.div_lt_iff_lt_mul hpos).mp ht'
  have lo : frame d l n a b + 100*10^l ≤ n := by
    unfold frame
    nlinarith only [le,hw,ha,hb,hc,Nat.mul_le_mul_right (10^l) (Nat.le_of_lt_succ hc)]
  have hi : n < frame d l n a b + 1000*10^d*10^l := by
    unfold frame
    nlinarith only [lt, Nat.zero_le (lastD n a b * (10*10^l)),Nat.zero_le (a+b+lastD n a b)]
  have hm : frame d l n a b % 10 = n % 10 := by
    unfold frame
    rw [Nat.add_mod, Nat.add_mod (code d a b * _), Nat.mul_mod (code d a b),
      Nat.mul_mod (lastD n a b),lastD_mod n a b ha hb]
    simp [Nat.mul_mod]
  unfold innerN span
  constructor
  · constructor
    · omega
    · have eq : 1000*10^d*10^l = 10 * (100*10^d*10^l) := by ring
      omega
  · omega

theorem layer_total (d l n a b : ℕ) (x : Triple) :
    total (layer d l n a b x) = frame d l n a b + 10 * total x := by
  simp only [total,layer,wrap,frame,code,pow_add]
  ring

theorem layer_injective {d l n a b a' b' : ℕ} {x y : Triple}
    (ha : a < 10) (hb : b < 10) (ha' : a' < 10) (hb' : b' < 10)
    (h : layer d l n a b x = layer d l n a' b' y) :
    (a,b) = (a',b') ∧ x = y := by
  simp only [layer,Prod.mk.injEq] at h
  obtain ⟨ea,ex⟩ := wrap_inj ha ha' h.1
  obtain ⟨eb,ey⟩ := wrap_inj hb hb' h.2.1
  have ez := (wrap_inj (lastD_lt n a b) (lastD_lt n a' b') h.2.2).2
  exact ⟨Prod.ext ea eb,Prod.ext ex (Prod.ext ey ez)⟩

theorem le_of_short {x y : ℕ}
    (h : (Nat.digits 10 x).length < (Nat.digits 10 y).length) : x ≤ y := by
  by_contra g
  exact h.not_ge (Nat.le_length_digits_le 10 y x (le_of_not_ge g))

theorem layer_mem {top : Bool} {d l n a b : ℕ} {x : Triple} (hl : 1 ≤ l)
    (h : Valid top d (n / (100*10^l)) n a b)
    (hx : x ∈ inside d l (innerN d l n a b)) :
    layer d l n a b x ∈ results top d l n := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂₃⟩ := mem_product.mp hx
  obtain ⟨h₂,h₃⟩ := mem_product.mp h₂₃
  have e : total (layer d l n a b x) = n := by
    rw [layer_total,he,(frame_ok hl h).2]
  obtain ⟨ha,hb,_,_,hp⟩ := h
  have hc := lastD_lt n a b
  cases top with
  | false =>
    change layer d l n a b x ∈ inside d (l+2) n
    apply mem_filter.mpr
    refine ⟨?_,e⟩
    unfold shapes
    rw [show l+2+2+d = l+2+d+2 by omega,show l+2+1 = l+1+2 by omega]
    exact mem_product.mpr ⟨row_mem ha h₁, mem_product.mpr ⟨row_mem hb h₂,row_mem hc h₃⟩⟩
  | true =>
    obtain ⟨pa,pb,pc⟩ := hp rfl
    obtain ⟨ma,la⟩ := wrapped_pal ha pa h₁
    obtain ⟨mb,lb⟩ := wrapped_pal hb pb h₂
    obtain ⟨mc,lc⟩ := wrapped_pal hc pc h₃
    change layer d l n a b x ∈ (answer n).image rev3
    refine mem_image.mpr ⟨rev3 (layer d l n a b x), ?_,rfl⟩
    apply mem_answer.mpr
    refine ⟨le_of_short ?_,le_of_short ?_,?_,mc,mb,ma⟩
    · simp only [layer,lb,lc]; omega
    · simp only [layer,la,lb]; omega
    · simp only [layer,total] at e ⊢
      omega

/- An injective disjoint union over all choices multiplies the lower
bounds. Two outer choices times 64 inner triples exceed 86. -/

theorem amplify {top : Bool} {d l n k M : ℕ} (hl : 1 ≤ l)
    (hp : Picks top d (n / (100*10^l)) n k)
    (h : ∀ m, span d l m → M ≤ (inside d l m).card) :
    k * M ≤ (results top d l n).card := by
  obtain ⟨f,hf,hv⟩ := hp
  let S := fun i : Fin k ↦ inside d l (innerN d l n (f i).1 (f i).2)
  let F := fun i : Fin k ↦ layer d l n (f i).1 (f i).2
  let T := fun i ↦ (S i).image (F i)
  have g : ∀ i j x y, F i x = F j y → i = j ∧ x = y := by
    intro i j x y e
    have eq := layer_injective (hv i).1 (hv i).2.1 (hv j).1 (hv j).2.1 e
    exact ⟨hf eq.1,eq.2⟩
  have hd : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint T := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i _ j _ ⟨x,hx⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,_,eq⟩ := mem_image.mp h₂
    exact (g i j u v eq.symm).1
  have ht : ∀ i, M ≤ (T i).card := by
    intro i
    rw [show T i = (S i).image (F i) from rfl,card_image_of_injOn
      (fun x _ y _ e ↦ (g i i x y e).2)]
    exact h _ (frame_ok hl (hv i)).1
  have hs : univ.biUnion T ⊆ results top d l n := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact layer_mem hl (hv i) hx
  calc
    _ = ∑ _i : Fin k, M := by simp
    _ ≤ ∑ i : Fin k, (T i).card := sum_le_sum (fun i _ ↦ ht i)
    _ = (univ.biUnion T).card := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hs

theorem inner_picks {d l n : ℕ} (hd : d ≤ 1) (hn : span d (l+2) n) :
    Picks false d (n / (100*10^l)) n 8 := by
  have hpos : 0 < 100*10^l := by positivity
  have p : 0 < 10^l := by positivity
  unfold span at hn
  rw [pow_add] at hn
  obtain ⟨h,g⟩ := hn
  have hlow : 10 ≤ n / (100*10^l) := by
    rw [Nat.le_div_iff_mul_le hpos]
    nlinarith only [h]
  interval_cases d
  · apply p_picks hlow
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hpos]
    nlinarith only [g,p]
  · apply q_picks hlow
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hpos]
    nlinarith only [g,p]

theorem inside_step {d l n : ℕ} (hd : d ≤ 1) (hl : 1 ≤ l) (hn : span d (l+2) n)
    (ih : ∀ m, span d l m → 8 ≤ (inside d l m).card) :
    64 ≤ (inside d (l+2) n).card :=
  amplify hl (inner_picks hd hn) ih

theorem inside8 {d : ℕ} (hd : d ≤ 1) (l : ℕ) (hl : d+1 ≤ l) (n : ℕ)
    (hn : span d l n) : 8 ≤ (inside d l n).card := by
  by_cases h : l ≤ d+2
  · exact inside_initial hd hl h hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
  exact le_trans (by decide : 8 ≤ 64)
    (inside_step hd (by omega) hn (inside8 hd j (by omega)))
termination_by l

theorem inside64 {d l : ℕ} (hd : d ≤ 1) (hl : d+3 ≤ l) (n : ℕ)
    (hn : span d l n) : 64 ≤ (inside d l n).card := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ l by omega)
  exact inside_step hd (by omega) hn (inside8 hd j (by omega))

theorem top_count {d l n : ℕ} (hd : d ≤ 1) (hl : d+3 ≤ l)
    (hp : Picks true d (n / (100*10^l)) n 2) : 86 < r n := by
  have hc : 2 * 64 ≤ ((answer n).image rev3).card :=
    amplify (by omega : 1 ≤ l) hp (inside64 hd hl)
  exact lt_of_lt_of_le (by decide : 86 < 2*64) (hc.trans card_image_le)

/- Select the widths from the leading digits of the target. Near a power
of ten we use a shorter first summand or a wider gap between lengths. -/

theorem scale_for {n : ℕ} (hn : 15000000 ≤ n) :
    ∃ l : ℕ, 4 ≤ l ∧ 1000*10^l ≤ n ∧ n < 10000*10^l := by
  have hn' : n ≠ 0 := by omega
  have hlog : 7 ≤ Nat.log 10 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 10) hn').mpr
      (le_trans (by decide : 10^7 ≤ 15000000) hn)
  have h₁ := Nat.pow_log_le_self 10 hn'
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 10) n
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ Nat.log 10 n by omega)
  refine ⟨l,by omega,?_,?_⟩
  · rw [hl,pow_add] at h₁
    nlinarith only [h₁]
  · rw [hl,show (l+3).succ = l+4 by omega,pow_add] at h₂
    nlinarith only [h₂]

theorem infinite_bound (n : ℕ) (hn : 15000000 ≤ n) : 86 < r n := by
  obtain ⟨l,hl,h₁,h₂⟩ := scale_for hn
  by_cases hx : 1500 * 10^l ≤ n
  · apply top_count (d := 0) (l := l) (by decide) (by omega)
    apply p_top
    · rw [Nat.le_div_iff_mul_le (by positivity)]
      nlinarith only [hx]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      nlinarith only [h₂,Nat.zero_le (10^l)]
  have hl' : 5 ≤ l := by
    by_contra h
    have e : l = 4 := by omega
    rw [e] at hx
    exact hx hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
  rw [pow_succ] at h₁ hx
  have pos : 0 < 100 * 10^j := by positivity
  by_cases hy : 10600 * 10^j ≤ n
  · apply top_count (d := 1) (l := j) (by decide) (by omega)
    apply q_top
    · rw [Nat.le_div_iff_mul_le pos]
      nlinarith only [hy]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pos]
      nlinarith only [lt_of_not_ge hx]
  · apply top_count (d := 0) (l := j) (by decide) (by omega)
    apply p_top
    · rw [Nat.le_div_iff_mul_le pos]
      nlinarith only [h₁,pos]
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul pos]
      nlinarith only [lt_of_not_ge hy,pos]

end Pal262

theorem oma_root_main_oeis_a262526 : type_of% @OMA.S_oeis_a262526.main :=
  Pal262.glue Pal262.infinite_bound

theorem OMA.solution : OMA.R_oeis_a262526_R1.H2 := by
  intro a ha ha4 k hk
  exact oma_root_main_oeis_a262526 a ha k (by omega)
