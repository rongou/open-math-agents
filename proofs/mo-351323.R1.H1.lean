import OMAReductions.R_mo_351323_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Global dimension bounded by Frobenius dimension

The coordinate equivalence, dimension formula, and relabeling lemmas below
are from @darad124's merged proof of mo-351323.R1.H2 (PR #173501).

If every projective has length at least two, the widths sum to at least
twice the period. After that many syzygies both endpoints lie on periodic
orbits modulo the period, where terminality pulls back. At a simple
projective we can cut the period. Every increase of the endpoint map
consumes a positive width within that interval.
-/

/-!
# Sharp Frobenius dimension for quasi-hereditary Nakayama algebras

This proves Question 2 of https://mathoverflow.net/questions/351323.
In each projective row the compatible matrix entries propagate along paths.
A free coefficient is determined by an integer column in the half-open
interval [max(f(i)-1,f(i-1)), f(f(i)-1)). We prove this by constructing a
linear equivalence, including the inverse which fills in each allowed column.

After rotating the labeling to a heredity vertex at zero, write k=f(0),
b=f(1)=f(k). For 1 ≤ i ≤ n put v=f(i)-1. If v ≤ n, then f(v) ≤ n+k
and v ≥ k, giving width at most n. Otherwise v-n ≤ k, so f(v) ≤ n+b.
The left endpoint is at least b for i>1 and at least b-1 for i=1.
The upper bound follows on summing over the n rows. On the oriented cycle
with the single length-n relation at zero the widths attain these bounds.
-/

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def lower (f : ℤ → ℤ) (i : ℤ) := max (f i - 1) (f (i-1))
def upper (f : ℤ → ℤ) (i : ℤ) := f (f i-1)
def width (f : ℤ → ℤ) (i : ℤ) := (upper f i - lower f i).toNat

private lemma end_value {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) {j t : ℤ}
    (h : Entry a.stop (r.val + 1) j t) :
    x.val r j t = x.val r j (a.stop (r.val+1)-1) := by
  obtain ⟨hit, hti, _, hjt⟩ := h
  suffices step : ∀ k : ℕ, t + k < a.stop (r.val+1) →
      x.val r j t = x.val r j (t+k) by
    let k := (a.stop (r.val+1)-1-t).toNat
    have hk : t + (k:ℤ) = a.stop (r.val+1)-1 := by dsimp [k]; omega
    exact hk ▸ step k (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hs : t + (k:ℤ) + 1 < a.stop (r.val+1) := by omega
    rw [Nat.cast_succ, ← add_assoc]
    apply (ih (by omega)).trans
    by_cases hy : t + (k:ℤ) ≤ j
    · exact x.property.2 r j _ hy (hjt.trans_le (a.mono (by omega))) (by omega) hs
    · have hzero (v : ℤ) (hv : j < v) : x.val r j v = 0 :=
        x.property.1 r j v (fun he => (not_lt_of_ge he.2.2.1) hv)
      rw [hzero _ (by omega), hzero _ (by omega)]

private lemma end_zero {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) (j : ℤ)
    (h : ¬ (lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1))) :
    x.val r j (a.stop (r.val+1)-1) = 0 := by
  let i : ℤ := r.val+1
  change x.val r j (a.stop i-1) = 0
  by_cases he : Entry a.stop i j (a.stop i-1)
  · obtain ⟨_,_,hj,hup⟩ := he
    have hc : j < a.stop (i-1) := by
      change ¬ (max (a.stop i-1) (a.stop (i-1)) ≤ j ∧ j < a.stop (a.stop i-1)) at h
      omega
    have hp := a.positive i
    have hc' := hc.trans_le (a.mono (show i-1 ≤ i by omega))
    have heq := end_value x r (j:=j) (t:=i)
      (show Entry a.stop i j i from ⟨le_rfl, hp, by omega, hc'⟩)
    have hstart := x.property.2 r j (i-1) (by omega) hc (by change i ≤ i-1+1; omega)
      (by change i-1+1 < a.stop i; omega)
    have hz := x.property.1 r j (i-1) (show ¬ Entry a.stop i j (i-1) from fun hh => by
      have := hh.1; omega)
    simpa [i] using heq.symm.trans ((by simpa using hstart.symm : x.val r j i = x.val r j (i-1)).trans hz)
  · exact x.property.1 _ _ _ he

abbrev Slot {n : ℕ} (a : Presentation n) (r : Fin n) :=
  Fin (width a.stop (r.val+1))

private def col {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) : ℤ :=
  lower a.stop (r.val+1) + k.val

private lemma col_ok {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) :
    lower a.stop (r.val+1) ≤ col a r k ∧ col a r k < upper a.stop (r.val+1) := by
  have hk := k.isLt
  unfold width at hk
  dsimp [col]
  omega

private def slotOf {n : ℕ} (a : Presentation n) (r : Fin n) (j : ℤ)
    (h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)) : Slot a r :=
  ⟨(j-lower a.stop (r.val+1)).toNat, by unfold width; omega⟩

private noncomputable def extend {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) (r : Fin n) (j t : ℤ) : K := by
  classical
  exact if h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) then
    if Entry a.stop (r.val+1) j t then v r (slotOf a r j h) else 0 else 0

private lemma extend_mem {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) : extend a v ∈ homSpace K a := by
  classical
  constructor
  · intro r j t h
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
      simp [extend, hb, h]
  · intro r j t htj hjt hi ht
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
    · have hlow := hb.1
      unfold lower at hlow
      have hp : (r.val : ℤ)+1 ≤ t := by
        by_contra! h
        have hh := a.mono (show t ≤ (r.val+1:ℤ)-1 by omega)
        omega
      have h₁ : Entry a.stop (r.val+1) j t := ⟨hp, by omega, htj, hjt⟩
      have h₂ : Entry a.stop (r.val+1) j (t+1) :=
        ⟨hi, ht, by omega, hjt.trans_le (a.mono (by omega))⟩
      simp [extend, hb, h₁, h₂]
    · simp [extend, hb]

noncomputable def coordinates (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    homSpace K a ≃ₗ[K] ((r : Fin n) → Slot a r → K) where
  toFun x r k := x.val r (col a r k) (a.stop (r.val+1)-1)
  invFun v := ⟨extend a v, extend_mem a v⟩
  left_inv x := by
    classical
    apply Subtype.ext
    funext r j t
    change extend a (fun s k => x.val s (col a s k) (a.stop (s.val+1)-1)) r j t = x.val r j t
    by_cases he : Entry a.stop (r.val+1) j t
    · rw [end_value x r he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
      · have hc : col a r (slotOf a r j hb) = j := by dsimp [col,slotOf]; omega
        simp [extend, hb, he, hc]
      · simp [extend, hb, end_zero x r j hb]
    · rw [x.property.1 _ _ _ he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
        simp [extend, hb, he]
  right_inv v := by
    classical
    funext r k
    have hb := col_ok a r k
    have hh := hb.1
    unfold lower at hh
    have hp := a.positive (r.val+1)
    have he : Entry a.stop (r.val+1) (col a r k) (a.stop (r.val+1)-1) :=
      ⟨by omega, by omega, by omega, hb.2⟩
    have hk : slotOf a r (col a r k) hb = k := by
      apply Fin.ext
      simp [slotOf, col]
    change extend a v r _ _ = _
    simp [extend,hb,he,hk]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    Module.finrank K (homSpace K a) = ∑ r : Fin n, width a.stop (r.val+1) := by
  rw [(coordinates K a).finrank_eq, Module.finrank_pi_fintype]
  simp [Slot]
end NakayamaCount

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def relabel {n : ℕ} (a : Presentation n) (s : ℤ) : Presentation n where
  stop t := a.stop (t+s)-s
  mono := fun _ _ h => sub_le_sub_right (a.mono (by omega)) _
  positive t := by have h := a.positive (t+s); omega
  periodic t := by
    rw [show t+(n:ℤ)+s = t+s+n by ring, a.periodic]
    ring

private lemma width_periodic {n : ℕ} (a : Presentation n) (t : ℤ) :
    width a.stop (t+n) = width a.stop t := by
  unfold width upper lower
  rw [a.periodic, show t+n-1 = t-1+n by ring, a.periodic,
    show a.stop t+n-1 = (a.stop t-1)+n by ring, a.periodic]
  omega

private lemma width_relabel {n : ℕ} (a : Presentation n) (s t : ℤ) :
    width (relabel a s).stop t = width a.stop (t+s) := by
  simp only [width,upper,lower,relabel]
  rw [show a.stop (t+s)-s-1+s = a.stop (t+s)-1 by ring,
    show t-1+s = t+s-1 by ring]
  omega

private lemma sum_translate {n : ℕ} (g : ℤ → ℕ) (h : ∀ t : ℤ, g (t+n)=g t) (s : ℤ) :
    ∑ r : Fin n, g ((r.val:ℤ)+s) = ∑ r : Fin n, g (r.val:ℤ) := by
  cases n with
  | zero => simp
  | succ k =>
    let S (z : ℤ) := ∑ r : Fin (k+1), g ((r.val:ℤ)+z)
    have step (z : ℤ) : S (z+1) = S z := by
      unfold S
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun r : Fin (k+1) => g ((r.val:ℤ)+z))]
      simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,Nat.cast_succ,Nat.cast_zero,zero_add]
      rw [show (k:ℤ)+(z+1)=z+(k+1:ℕ) by push_cast; ring, h]
      rw [add_comm (g z)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    have allz (z : ℤ) : S z = S 0 := by
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (step _).trans ih
      | pred i ih =>
        exact ((by simpa using step (-(i:ℤ)-1) : S (-(i:ℤ)) = S (-(i:ℤ)-1))).symm.trans ih
    simpa [S] using allz s

theorem dim_relabel (K : Type) [Field K] {n : ℕ} (a : Presentation n) (s : ℤ) :
    Module.finrank K (homSpace K (relabel a s)) = Module.finrank K (homSpace K a) := by
  rw [dimension,dimension]
  simp_rw [width_relabel]
  convert sum_translate (n:=n) (fun t => width a.stop (t+1))
    (fun t => by rw [show t+n+1=t+1+n by ring, width_periodic]) s using 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ring
end NakayamaCount


open OMA.S_mo_351323 Function
namespace NakayamaBound

def terminal (f : ℤ → ℤ) (p : ℤ × ℤ) : Prop := p.1 = p.2 ∨ p.2 = f p.1
def advance (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, f p.1)

lemma advance_terminal {f p} (h : terminal f p) : terminal f (advance f p) := by
  rcases h with h | h
  · exact Or.inr (congrArg f h)
  · exact Or.inl h

lemma syz_terminal {f p} (h : terminal f p) : terminal f (syzygy f p) := by
  unfold syzygy
  split
  · exact h
  · exact advance_terminal h

lemma terminal_iter {f p} (h : terminal f p) (k : ℕ) :
    terminal f ((syzygy f)^[k] p) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact syz_terminal ih

lemma global_mono {n : ℕ} {a : Presentation n} {d e : ℕ}
    (h : globalDimLE a d) (hle : d ≤ e) : globalDimLE a e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  intro i
  rw [Nat.add_comm, iterate_add_apply]
  exact terminal_iter (h i) k

lemma compare_walks (f : ℤ → ℤ) (p : ℤ × ℤ) (k : ℕ) :
    (syzygy f)^[k] p = (advance f)^[k] p ∨
    terminal f ((syzygy f)^[k] p) ∧ terminal f ((advance f)^[k] p) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [iterate_succ_apply']
    rcases ih with he | ⟨hs,ha⟩
    · rw [he]
      by_cases h : ((advance f)^[k] p).1 = ((advance f)^[k] p).2
      · exact Or.inr ⟨syz_terminal (Or.inl h), advance_terminal (Or.inl h)⟩
      · exact Or.inl (if_neg h)
    · exact Or.inr ⟨syz_terminal hs, advance_terminal ha⟩

lemma raw_iff (f : ℤ → ℤ) (p : ℤ × ℤ) (k : ℕ) :
    terminal f ((advance f)^[k] p) ↔ terminal f ((syzygy f)^[k] p) := by
  rcases compare_walks f p k with h | ⟨h₁,h₂⟩
  · rw [h]
  · exact ⟨fun _ => h₁, fun _ => h₂⟩

lemma two_steps (f : ℤ → ℤ) (p : ℤ × ℤ) (k : ℕ) :
    (advance f)^[2*k] p = (f^[k] p.1, f^[k] p.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, iterate_succ_apply',iterate_succ_apply', ih]
    simp [advance, iterate_succ_apply']

lemma stop_shift {n : ℕ} (a : Presentation n) (x q : ℤ) :
    a.stop (x + q*n) = a.stop x + q*n := by
  have h : Periodic (fun t => a.stop t - t) (n : ℤ) := by
    intro t
    simp only [a.periodic]
    omega
  have hh := h.int_mul q x
  dsimp at hh
  omega

lemma same_shift {n : ℕ} (a : Presentation n) {x y : ℤ}
    (h : (x : ZMod n) = (y : ZMod n)) : a.stop y - a.stop x = y - x := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp h)
  have hy : y = x + q*n := by rw [mul_comm] at hq; omega
  rw [hy,stop_shift]
  ring

def onResidues {n : ℕ} (a : Presentation n) (r : ZMod n) : ZMod n :=
  (a.stop r.val : ZMod n)

lemma on_cast {n : ℕ} [NeZero n] (a : Presentation n) (x : ℤ) :
    onResidues a (x : ZMod n) = (a.stop x : ZMod n) := by
  have he : (((x : ZMod n).val : ℤ) : ZMod n) = (x : ZMod n) := by simp
  have hh := same_shift a he
  have h : a.stop x = a.stop ((x : ZMod n).val : ℤ) + (x - (x : ZMod n).val) := by omega
  unfold onResidues
  conv_rhs => rw [h]
  push_cast
  simp

lemma eventual_period {α : Type*} [Fintype α] (g : α → α) (x : α) (n : ℕ)
    (hn : Fintype.card α ≤ n) : g^[n] x ∈ periodicPts g := by
  obtain ⟨i,j,hnj,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (n+1) => g^[t.val] x) (by simp; omega)
  have go (a b : Fin (n+1)) (hlt : a < b) (he : g^[a.val] x = g^[b.val] x) :
      g^[n] x ∈ periodicPts g := by
    have h₁ : IsPeriodicPt g (b.val-a.val) (g^[a.val] x) := by
      change g^[b.val-a.val] (g^[a.val] x) = g^[a.val] x
      rw [← iterate_add_apply, Nat.sub_add_cancel (show a.val ≤ b.val from hlt.le), ← he]
    have h₂ := h₁.apply_iterate (n-a.val)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : a.val ≤ n)] at h₂
    exact mk_mem_periodicPts (by omega) h₂
  rcases lt_or_gt_of_ne hnj with h | h
  · exact go i j h hij
  · exact go j i h hij.symm

lemma periodic_inj {α : Type*} [Fintype α] (g : α → α) {x y : α}
    (hx : x ∈ periodicPts g) (hy : y ∈ periodicPts g) (he : g x = g y) : x = y := by
  have hx' := isPeriodicPt_factorial_card_of_mem_periodicPts hx
  have hy' := isPeriodicPt_factorial_card_of_mem_periodicPts hy
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_ne_zero (Fintype.card α))
  change g^[(Fintype.card α).factorial] x = x at hx'
  change g^[(Fintype.card α).factorial] y = y at hy'
  rw [hk, iterate_succ_apply, he] at hx'
  rw [hk, iterate_succ_apply] at hy'
  exact hx'.symm.trans hy'

def stable {n : ℕ} (a : Presentation n) (x : ℤ) := (x : ZMod n) ∈ periodicPts (onResidues a)

lemma stable_next {n : ℕ} [NeZero n] {a : Presentation n} {x : ℤ}
    (hx : stable a x) : stable a (a.stop x) := by
  obtain ⟨k,hk,h⟩ := hx
  apply mk_mem_periodicPts hk
  rw [← on_cast]
  exact h.apply

lemma stable_inj {n : ℕ} [NeZero n] {a : Presentation n} {x y : ℤ}
    (hx : stable a x) (hy : stable a y) (h : a.stop x = a.stop y) : x = y := by
  have he : onResidues a (x : ZMod n) = onResidues a (y : ZMod n) := by simp only [on_cast, h]
  have hh := same_shift a (periodic_inj _ hx hy he)
  omega

lemma stable_after {n : ℕ} [NeZero n] (a : Presentation n) (x : ℤ) :
    stable a (a.stop^[n] x) := by
  have sc : Semiconj (fun t : ℤ => (t : ZMod n)) a.stop (onResidues a) := fun t => (on_cast a t).symm
  unfold stable
  have he : ((a.stop^[n] x : ℤ) : ZMod n) = (onResidues a)^[n] (x : ZMod n) := sc.iterate_right n x
  rw [he]
  exact eventual_period _ _ n (by simp)

lemma pull_terminal {n : ℕ} [NeZero n] {a : Presentation n} (k : ℕ) (p : ℤ × ℤ)
    (hu : stable a p.1) (hv : stable a p.2)
    (h : terminal a.stop ((advance a.stop)^[k] p)) : terminal a.stop p := by
  induction k generalizing p with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply] at h
    have h' := ih (advance a.stop p) hv (stable_next hu) h
    rcases h' with h' | h'
    · exact Or.inr h'
    · exact Or.inl (stable_inj hu hv h')

theorem finite_bound {n : ℕ} (hn : 0 < n) (a : Presentation n)
    (hf : ∃ d, globalDimLE a d) : globalDimLE a (2*n) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨d,hd⟩ := hf
  intro i
  apply (raw_iff _ _ _).mp
  have h := (raw_iff _ (i,i+1) (d + 2*n)).mpr
    (global_mono hd (show d ≤ d+2*n by omega) i)
  rw [iterate_add_apply, two_steps] at h
  rw [two_steps]
  exact pull_terminal d _ (stable_after a i) (stable_after a (i+1)) h

end NakayamaBound


open OMA.S_mo_351323 NakayamaCount Function
namespace NakayamaBound

def mass {n : ℕ} (a : Presentation n) (k : ℕ) :=
  ∑ r : Fin k, width a.stop ((r.val : ℤ) + 1)

lemma mass_succ {n : ℕ} (a : Presentation n) (k : ℕ) :
    mass a (k+1) = mass a k + width a.stop ((k : ℤ)+1) := by
  unfold mass
  rw [Fin.sum_univ_castSucc]
  rfl

lemma mass_mono {n : ℕ} (a : Presentation n) : Monotone (mass a) :=
  monotone_nat_of_le_succ fun k => by rw [mass_succ]; omega

lemma jump_width {n : ℕ} (a : Presentation n) (k : ℕ)
    (h : a.stop k < a.stop ((k : ℤ)+1)) : 0 < width a.stop ((k : ℤ)+1) := by
  have hh := a.positive (a.stop ((k : ℤ)+1)-1)
  simp only [width, upper, lower, add_sub_cancel_right]
  omega

lemma mass_strict {n : ℕ} (a : Presentation n) {u v : ℕ} (hu : u ≤ v)
    (h : a.stop u < a.stop v) : mass a u < mass a v := by
  induction v with
  | zero =>
    obtain rfl : u = 0 := by omega
    omega
  | succ v ih =>
    have huv : u ≤ v := by
      by_contra! hh
      obtain rfl : u = v+1 := by omega
      omega
    by_cases hh : a.stop u < a.stop v
    · exact (ih huv hh).trans_le (mass_mono a (by omega))
    · have hg := jump_width a v (by push_cast at h; omega)
      have hm := mass_mono a huv
      rw [mass_succ]
      omega

lemma budget {n : ℕ} (a : Presentation n) (hc : a.stop 0 = 1) (k : ℕ) (u v : ℤ)
    (hu : 0 ≤ u) (hun : u ≤ n) (huv : u ≤ v) (hv : v ≤ a.stop u)
    (hb : mass a n < mass a u.toNat + k) :
    terminal a.stop ((syzygy a.stop)^[k] (u,v)) := by
  induction k generalizing u v with
  | zero =>
    have hh := mass_mono a (show u.toNat ≤ n by omega)
    omega
  | succ k ih =>
    by_cases ht : terminal a.stop (u,v)
    · exact terminal_iter ht _
    have hne : u ≠ v := fun h => ht (Or.inl h)
    have hnp : v ≠ a.stop u := fun h => ht (Or.inr h)
    rw [iterate_succ_apply]
    simp only [syzygy, if_neg hne]
    have hfv := a.mono huv
    by_cases he : a.stop u = a.stop v
    · exact terminal_iter (p := (v,a.stop u)) (Or.inr he) k
    have hend : a.stop (n : ℤ) = 1+n := by simpa [hc] using a.periodic 0
    have htop := a.mono hun
    have hj := mass_strict a (u := u.toNat) (v := v.toNat) (by omega) (by
      rw [Int.toNat_of_nonneg hu, Int.toNat_of_nonneg (by omega : 0 ≤ v)]; omega)
    exact ih v (a.stop u) (by omega) (by omega) hv hfv (by omega)

lemma choose_cut {n : ℕ} (hn : 0 < n) (a : Presentation n) {b : ℤ}
    (hb : a.stop b = b+1) (i : ℤ) :
    ∃ s : ℤ, a.stop s = s+1 ∧ s < i ∧ i ≤ s+n := by
  let q := (i-b-1)/(n : ℤ)
  refine ⟨b+q*n, ?_, ?_⟩
  · rw [stop_shift,hb]; ring
  · have h := Int.emod_add_mul_ediv (i-b-1) (n : ℤ)
    have h₁ := Int.emod_nonneg (i-b-1) (show (n : ℤ) ≠ 0 by omega)
    have h₂ := Int.emod_lt_of_pos (i-b-1) (show (0:ℤ) < n by omega)
    dsimp [q]
    rw [mul_comm ((i-b-1)/(n : ℤ))]
    omega

lemma cut_bound (K : Type) [Field K] {n : ℕ} (hn : 0 < n) (a : Presentation n)
    {b : ℤ} (hb : a.stop b = b+1) : globalDimLE a (Module.finrank K (homSpace K a)) := by
  intro i
  obtain ⟨s,hs,hsi,hin⟩ := choose_cut hn a hb i
  let g := relabel a s
  have hg : g.stop 0 = 1 := by simp [g,relabel,hs]
  have hii : g.stop 0 < g.stop (i-s).toNat := by
    have hh := g.positive (i-s).toNat
    omega
  have pos := mass_strict g (Nat.zero_le _) hii
  have hmass : mass g n = Module.finrank K (homSpace K a) :=
    (dimension K g).symm.trans (dim_relabel K a s)
  let d := Module.finrank K (homSpace K a)
  have ht := budget g hg d (i-s) (i+1-s) (by omega) (by omega) (by omega)
    (by have h := g.positive (i-s); omega) (by dsimp [d]; omega)
  let shift (p : ℤ × ℤ) : ℤ × ℤ := (p.1-s,p.2-s)
  have sc : Semiconj shift (syzygy a.stop) (syzygy g.stop) := by
    rintro ⟨u,v⟩
    by_cases h : u=v
    · subst v; simp [shift,syzygy]
    · simp [shift,syzygy,h,g,relabel]
  have he := sc.iterate_right d (i,i+1)
  change shift ((syzygy a.stop)^[d] (i,i+1)) = (syzygy g.stop)^[d] (i-s,i+1-s) at he
  rw [← he] at ht
  change terminal a.stop ((syzygy a.stop)^[d] (i,i+1))
  simpa [terminal,shift,g,relabel] using ht

end NakayamaBound

namespace NakayamaCount
open OMA.S_mo_351323

theorem two_mul_le_sum_width {n : ℕ} (a : Presentation n)
    (hlen : ∀ i : ℤ, i + 2 ≤ a.stop i) :
    2 * n ≤ ∑ r : Fin n, width a.stop ((r.val : ℤ) + 1) := by
  let P (i : ℤ) : ℤ := a.stop i + if a.stop i = a.stop (i-1) then 1 else 0
  have row (i : ℤ) : 1 + P (i+1) - P i ≤ (width a.stop i : ℤ) := by
    have hi := hlen i
    have hlong := hlen (a.stop i - 1)
    have hnext := a.mono (show i+1 ≤ a.stop i-1 by omega)
    have hprev := a.mono (show i-1 ≤ i by omega)
    simp only [P, add_sub_cancel_right, width, upper, lower]
    split_ifs <;> omega
  have partialSum (m : ℕ) :
      (m : ℤ) + P ((m : ℤ)+1) - P 1 ≤
        ((∑ r : Fin m, width a.stop ((r.val : ℤ)+1) : ℕ) : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_succ]
      have h := row ((m : ℤ)+1)
      omega
  have hp : P ((n : ℤ)+1) = P 1 + n := by
    simp only [P, add_sub_cancel_right, sub_self]
    rw [add_comm (n : ℤ) 1, a.periodic, show (n : ℤ) = 0 + (n : ℤ) by simp]
    rw [a.periodic]
    split_ifs <;> omega
  have h := partialSum n
  omega
end NakayamaCount

open OMA.S_mo_351323 NakayamaCount NakayamaBound

theorem OMA.solution : OMA.R_mo_351323_R1.H1 := by
  intro K _ n hn a hf
  by_cases h : ∃ b : ℤ, a.stop b = b + 1
  · obtain ⟨b,hb⟩ := h
    exact cut_bound K hn a hb
  · have hl (i : ℤ) : i + 2 ≤ a.stop i := by
      have hp := a.positive i
      have he : a.stop i ≠ i + 1 := fun hh => h ⟨i,hh⟩
      omega
    apply global_mono (finite_bound hn a hf)
    rw [dimension]
    exact two_mul_le_sum_width a hl
