import OMAStatements.S_oeis_a073117
import Mathlib

/-!
For an orbit whose increments do not stabilize, the quotient of b(n) by n+a+1 is at least 2^k
at every sufficiently late sample n = 2(4k+9)2^k. Monotonicity then gives
n² ≤ 288 (⌊log₂ n⌋+1) b(n) at every sufficiently large index. In a block with a small fixed quotient,
a positive remainder doubles until the upper branch is reached, after which
its distance to the upper endpoint grows at least geometrically. Hence the
quotient must rise somewhere in each logarithmic block, unless the orbit
has already entered constant increments. Tiling the last half of a sample
window gives the stated lower bound.

The two remaining questions exclude persistent positive quadratic density and
upgrade a persistent logarithmic lower bound to positive quadratic density.
-/
namespace OMA.R_oeis_a073117_R2
open OMA.S_oeis_a073117

private lemma low (m q : ℤ) (s : ℕ → ℤ) (L i : ℕ) (h : ((∀ i ≤ L, 0 ≤ s i ∧ s i ≤ m+i) ∧
    ∀ i < L, s (i+1) = s i + (q+s i) % (m+i) - q))
    (hi : i < L) (hq : 0 ≤ q) (hlo : q + s i < m+i) :
    s (i+1) = 2*s i := by
  have hs := (h.1 i hi.le).1
  rw [h.2 i hi, Int.emod_eq_of_lt (by omega) hlo]
  ring

private lemma high (m q : ℤ) (s : ℕ → ℤ) (L i : ℕ) (h : ((∀ i ≤ L, 0 ≤ s i ∧ s i ≤ m+i) ∧
    ∀ i < L, s (i+1) = s i + (q+s i) % (m+i) - q))
    (hi : i < L) (hq : 0 ≤ q) (hm : 4*q+4 ≤ m) (hit : m+i ≤ q+s i) :
    (m + (i+1:ℕ) - s (i+1)) = 2*(m+i-s i)+1 := by
  have hs := h.1 i hi.le
  have hmod : (q+s i) % (m+i) = q+s i-(m+i) := by
    conv_lhs => rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [h.2 i hi, hmod]
  push_cast
  ring

private lemma staysHigh (m q : ℤ) (s : ℕ → ℤ) (L i : ℕ) (h : ((∀ i ≤ L, 0 ≤ s i ∧ s i ≤ m+i) ∧
    ∀ i < L, s (i+1) = s i + (q+s i) % (m+i) - q))
    (hi : i+1 < L) (hq : 0 ≤ q) (hm : 4*q+4 ≤ m) (hit : m+i ≤ q+s i) :
    m+(i+1:ℕ) ≤ q+s (i+1) := by
  have hhi := high m q s L i h (by omega) hq hm hit
  by_contra! hno
  have hlo := low m q s L (i+1) h hi hq hno
  have hh := (h.1 (i+1+1) (by omega)).2
  push_cast at *
  omega

/-- In a long constant-quotient window, an orbit with a positive starting
remainder must enter the upper branch before the middle of the window. -/
private lemma crosses (m q : ℤ) (s : ℕ → ℤ) (L k : ℕ) (h : ((∀ i ≤ L, 0 ≤ s i ∧ s i ≤ m+i) ∧
    ∀ i < L, s (i+1) = s i + (q+s i) % (m+i) - q))
    (hk : k ≤ L) (hq : 0 ≤ q) (hs : 0 < s 0) (hpow : m+k < (2:ℤ)^k) :
    ∃ i < k, m+i ≤ q+s i := by
  by_contra! hn
  have grow (j : ℕ) (hj : j ≤ k) : (2:ℤ)^j ≤ s j := by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      have he := low m q s L j h (by omega) hq (by have := hn j (by omega); omega)
      rw [pow_succ, he]
      have := ih (by omega)
      omega
  have := grow k le_rfl
  have := (h.1 k hk).2
  omega

/-- A nonzero remainder cannot sustain a small fixed quotient for two
consecutive logarithmic-length windows. -/
theorem flat (m q : ℤ) (s : ℕ → ℤ) (k : ℕ) (h : ((∀ i ≤ (2*k+1), 0 ≤ s i ∧ s i ≤ m+i) ∧
    ∀ i < (2*k+1), s (i+1) = s i + (q+s i) % (m+i) - q))
    (hq : 0 ≤ q) (hm : 4*q+4 ≤ m) (hpow : m+2*k+2 < (2:ℤ)^k) : s 0 = 0 := by
  have hzero := (h.1 0 (by omega)).1
  by_contra hz
  obtain ⟨i,hi,hit⟩ := crosses m q s (2*k+1) k h (by omega) hq (by omega) (by omega)
  have tower (j : ℕ) (hj : j ≤ k) :
      m + ((i+j:ℕ):ℤ) ≤ q+s (i+j) ∧
      (2:ℤ)^j ≤ m+(i+j:ℕ)-s (i+j)+1 := by
    induction j with
    | zero =>
      simp only [Nat.add_zero, pow_zero]
      exact ⟨hit,by have := (h.1 i (by omega)).2; omega⟩
    | succ j ih =>
      obtain ⟨hc,hd⟩ := ih (by omega)
      have hc' := staysHigh m q s (2*k+1) (i+j) h (by omega) hq hm hc
      have hd' := high m q s (2*k+1) (i+j) h (by omega) hq hm hc
      refine ⟨hc',?_⟩
      rw [pow_succ]
      rw [← Nat.add_assoc i j 1]
      push_cast at *
      omega
  obtain ⟨hc,hd⟩ := tower k le_rfl
  push_cast at *
  omega

private theorem nextB {a u : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    b a u (n+1) = b a u n + b a u n % ((n : ℤ) + a) := by
  obtain ⟨n,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  rfl

private theorem stabilized {a u : ℤ} {n : ℕ} {q : ℤ} (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hm : q < ((n : ℤ) + a))
    (he : b a u n = (((n : ℤ) + a) + 1)*q) :
    ∃ x : ℤ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → b a u (k+1) = b a u k + x := by
  have rule (k : ℕ) (hk : n ≤ k) (hv : b a u k = ((((k : ℕ) : ℤ) + a) + 1)*q) :
      b a u (k+1) = ((((k : ℕ) : ℤ) + a) + 2)*q := by
    have hmk : q < (((k : ℕ) : ℤ) + a) := by omega
    rw [nextB (by omega), hv]
    have hrem : (((((k : ℕ) : ℤ) + a) + 1)*q) % (((k : ℕ) : ℤ) + a) = q := by
      rw [add_mul, one_mul, Int.mul_comm ((((k : ℕ) : ℤ) + a))]
      simpa using (Int.emod_eq_of_lt hq hmk)
    rw [hrem]; ring
  have allK (k : ℕ) (hk : n ≤ k) : b a u k = ((((k : ℕ) : ℤ) + a) + 1)*q := by
    induction k,hk using Nat.le_induction with
    | base => exact he
    | succ k hk ih =>
      convert rule k hk ih using 1 <;> push_cast <;> ring
  refine ⟨q,n,fun k hk => ?_⟩
  rw [rule k hk (allK k hk),allK k hk]; ring

private theorem from_flat {a u : ℤ} {n k : ℕ} {q : ℤ} (hn : 1 ≤ n)
    (hq : 0 ≤ q) (hm : 4*q+4 ≤ ((n : ℤ) + a))
    (hpow : ((n : ℤ) + a) + 2*k+2 < (2:ℤ)^k)
    (hflat : ∀ j ≤ 2*k+1, (b a u (n+j) / (((((n+j) : ℕ) : ℤ) + a) + 1)) = q) :
    ∃ x : ℤ, ∃ N : ℕ, ∀ l : ℕ, N ≤ l → b a u (l+1) = b a u l + x := by
  let m := ((n : ℤ) + a)
  let s (i : ℕ) := b a u (n+i) - (m + i + 1)*q
  have hm' (i : ℕ) : ((((n+i) : ℕ) : ℤ) + a) = m+i := by simp [m]; ring
  have rem (i : ℕ) (hi : i ≤ 2*k+1) : b a u (n+i) % (m+i+1) = s i := by
    have hd := Int.emod_add_mul_ediv (b a u (n+i)) (m+i+1)
    have he := hflat i hi
    rw [hm' i] at he
    rw [he] at hd
    dsimp [s]; omega
  have bounds (i : ℕ) (hi : i ≤ 2*k+1) : 0 ≤ s i ∧ s i ≤ m+i := by
    rw [← rem i hi]
    have hpos : 0 < m+i+1 := by dsimp [m]; omega
    exact ⟨Int.emod_nonneg _ (by omega),by have := Int.emod_lt_of_pos (b a u (n+i)) hpos; omega⟩
  have step (i : ℕ) (hi : i < 2*k+1) :
      s (i+1) = s i + (q+s i) % (m+i) - q := by
    have he : b a u (n+i) = q*(m+i)+(q+s i) := by dsimp [s]; ring
    have he' : b a u (n+i) % ((((n+i) : ℕ) : ℤ) + a) = (q+s i) % (m+i) := by
      rw [hm' i, he, Int.mul_add_emod_self_right]
    change b a u (n+(i+1)) - (m+((i+1:ℕ):ℤ)+1)*q = _
    rw [← Nat.add_assoc, nextB (by omega), he']
    dsimp [s]; push_cast; ring
  have hz := flat m q s k ⟨bounds,step⟩ hq hm hpow
  simp [s,m] at hz
  exact stabilized hn hq (by omega) (sub_eq_zero.mp hz)

private lemma bMono (a u : ℤ) (ha : 0 ≤ a) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    b a u i ≤ b a u j := by
  induction j,hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [nextB (by omega)]
    have hm : 0 < ((j : ℤ) + a) := by omega
    have := Int.emod_nonneg (b a u j) hm.ne'
    omega

private lemma bNonneg (a u : ℤ) (ha : 0 ≤ a) {i : ℕ} (hi : 2 ≤ i)
    (hlate : -2*u+1 ≤ (i:ℤ)) : 0 ≤ b a u i := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  have hh := bMono a u ha (i:=1) (j:=j) (by omega) (by omega)
  change u ≤ b a u j at hh
  let m := ((j : ℤ) + a)
  have hm : 0 < m := by dsimp [m]; omega
  rw [nextB (by omega)]
  change 0 ≤ b a u j + b a u j % m
  by_cases hz : 0 ≤ b a u j
  · have := Int.emod_nonneg (b a u j) hm.ne'; omega
  · have hlow : 0 ≤ b a u j + m := by dsimp [m]; omega
    have hrem : b a u j % m = b a u j + m := by
      conv_lhs => rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt hlow (by omega)
    change 0 ≤ b a u j + b a u j % m
    rw [hrem]; dsimp [m]; omega

private lemma qStep (a u : ℤ) {i : ℕ} (hi : 1 ≤ i)
    (hq : 0 ≤ (b a u i / (((i : ℤ) + a) + 1))) (hsmall : 4*(b a u i / (((i : ℤ) + a) + 1))+4 ≤ ((i : ℤ) + a)) :
    (b a u i / (((i : ℤ) + a) + 1)) ≤ (b a u (i+1) / (((((i+1) : ℕ) : ℤ) + a) + 1)) := by
  let q := (b a u i / (((i : ℤ) + a) + 1))
  let m := ((i : ℤ) + a)
  let s := b a u i % (m+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hs : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs' : s ≤ m := by have := Int.emod_lt_of_pos (b a u i) (show 0 < m+1 from by omega); dsimp [s]; omega
  have hrep : b a u i = s+(m+1)*q := (Int.emod_add_mul_ediv _ _).symm
  have hrem : b a u i % m = (q+s)%m := by
    calc
      _ = (m*q+(q+s))%m := by congr 1; rw [hrep]; ring
      _ = _ := Int.mul_add_emod_self_left _ _ _
  have hn : ((((i+1) : ℕ) : ℤ) + a) = m+1 := by simp [m]; ring
  change q ≤ b a u (i+1)/(((((i+1) : ℕ) : ℤ) + a)+1)
  rw [hn,Int.le_ediv_iff_mul_le (by omega), nextB hi, hrem,hrep]
  change 0 ≤ q at hq
  change 4*q+4 ≤ m at hsmall
  by_cases hl : q+s < m
  · rw [Int.emod_eq_of_lt (by omega) hl]; nlinarith
  · have hr : (q+s)%m = q+s-m := by
      conv_lhs => rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hr]; nlinarith

private lemma tile {a u : ℤ} {j k B : ℕ}
    (hj : 1 ≤ j) (hpos : 0 ≤ (b a u j / (((j : ℤ) + a) + 1)))
    (hbound : ∀ i, j ≤ i → i ≤ j+B*(2*k+1) → 4*(b a u i / (((i : ℤ) + a) + 1))+4 ≤ ((i : ℤ) + a))
    (hpow : ((((j+B*(2*k+1)) : ℕ) : ℤ) + a) + 2*k+2 < (2:ℤ)^k)
    (hn : ¬ (∃ x : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b a u (n+1) = b a u n + x)) : (B : ℤ) ≤ (b a u (j+B*(2*k+1)) / (((((j+B*(2*k+1)) : ℕ) : ℤ) + a) + 1)) := by
  let E := j+B*(2*k+1)
  have inc (i : ℕ) (hi : j ≤ i) (hle : i ≤ E) : 0 ≤ (b a u i / (((i : ℤ) + a) + 1)) := by
    induction i,hi using Nat.le_induction with
    | base => exact hpos
    | succ i hi ih =>
      have h := ih (by omega)
      exact h.trans (qStep a u (by omega) h (hbound i hi (by omega)))
  have mono (l r : ℕ) (hl : j ≤ l) (hlr : l ≤ r) (hr : r ≤ E) :
      (b a u l / (((l : ℤ) + a) + 1)) ≤ (b a u r / (((r : ℤ) + a) + 1)) := by
    induction r,hlr using Nat.le_induction with
    | base => rfl
    | succ r hr' ih =>
      exact (ih (by omega)).trans (qStep a u (by omega) (inc r (by omega) (by omega))
        (hbound r (by omega) (by omega)))
  have count (d : ℕ) (hd : d ≤ B) : (d:ℤ) ≤ (b a u (j+d*(2*k+1)) / (((((j+d*(2*k+1)) : ℕ) : ℤ) + a) + 1)) := by
    induction d with
    | zero => simpa using hpos
    | succ d ih =>
      let l := j+d*(2*k+1)
      let r := l+(2*k+1)
      have hright : j+(d+1)*(2*k+1)=r := by dsimp [r,l]; ring
      have hr : r ≤ E := by rw [← hright]; dsimp [E]; gcongr
      have hl : j ≤ l := by dsimp [l]; omega
      have hlr : l ≤ r := by dsimp [r]; omega
      have hab := mono l r hl hlr hr
      have hneq : (b a u l / (((l : ℤ) + a) + 1)) ≠ (b a u r / (((r : ℤ) + a) + 1)) := by
        intro heq
        apply hn
        apply from_flat (q:=(b a u l / (((l : ℤ) + a) + 1))) (n:=l) (k:=k) (by omega)
          (inc l hl (by omega)) (hbound l hl (by omega))
        · apply lt_of_le_of_lt _ hpow
          gcongr
          exact hlr.trans hr
        · intro t ht
          exact le_antisymm ((mono (l+t) r (by omega) (by dsimp [r];omega) hr).trans heq.ge)
            (mono l (l+t) hl (by omega) (by dsimp [r] at hr; omega))
      have hprev := ih (by omega)
      change (d:ℤ) ≤ (b a u l / (((l : ℤ) + a) + 1)) at hprev
      rw [hright]; push_cast; omega
  exact count B le_rfl

private lemma smallSample {a u : ℤ} (ha : 0 ≤ a) {k : ℕ} (hk : 4 ≤ k)
    (ha' : a ≤ (k:ℤ)) (hu : -2*u+1 ≤ (k:ℤ))
    (hsmall : (b a u ((2 * (2*(2*k+4)+1) * 2^k : ℕ)) / ((((((2 * (2*(2*k+4)+1) * 2^k : ℕ)) : ℕ) : ℤ) + a) + 1)) < (2:ℤ)^k) : (∃ x : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b a u (n+1) = b a u n + x) := by
  let E := (2 * (2*(2*k+4)+1) * 2^k : ℕ)
  change b a u E / ((E:ℤ)+a+1) < (2:ℤ)^k at hsmall
  let t := 2*k+4
  let B := 2^k
  let j := B*(2*t+1)
  have he : E = j+B*(2*t+1) := by dsimp [E,j,B,t]; ring
  have hd : E = 2*j := by dsimp [E,j,B,t]; ring
  have hB : 1 ≤ B := by change 0 < (2:ℕ)^k; positivity
  have hkj : k ≤ j := by dsimp [j,t]; nlinarith
  have hj : 1 ≤ j := by omega
  have hb : 0 ≤ b a u j := bNonneg a u ha (by omega) (hu.trans (by exact_mod_cast hkj))
  have hm (i : ℕ) (hi : j ≤ i) : 0 < ((i : ℤ) + a)+1 := by omega
  have hq : 0 ≤ (b a u j / (((j : ℤ) + a) + 1)) := Int.ediv_nonneg hb (hm j le_rfl).le
  have hbig : 8*(B:ℤ)+4 ≤ j := by
    change 8*(B:ℤ)+4 ≤ ((B*(2*t+1):ℕ):ℤ)
    dsimp [t]; push_cast; nlinarith
  have small (i : ℕ) (hi : j ≤ i) (he' : i ≤ j+B*(2*t+1)) :
      4*(b a u i / (((i : ℤ) + a) + 1))+4 ≤ ((i : ℤ) + a) := by
    have hiE : i ≤ E := he ▸ he'
    have hbi := bMono a u ha (i:=i) (by omega) hiE
    have hlim := Int.lt_mul_of_ediv_lt (hm (E) (hi.trans hiE)) hsmall
    have hid : ((E:ℤ) + a)+1 ≤ 2*(((i : ℤ) + a)+1) := by rw [hd]; push_cast; omega
    have hz : (2:ℤ)^k = (B:ℤ) := by simp [B]
    rw [hz] at hlim
    have hbnd : (b a u i / (((i : ℤ) + a) + 1)) < 2*(B:ℤ) := by
      apply (Int.ediv_lt_iff_lt_mul (hm i hi)).mpr
      calc
        b a u i ≤ b a u (E) := hbi
        _ < (B:ℤ)*(((E:ℤ) + a)+1) := hlim
        _ ≤ (B:ℤ)*(2*(((i : ℤ) + a)+1)) := by gcongr
        _ = _ := by ring
    omega
  have hkpow : (k:ℤ)+1 ≤ (2:ℤ)^k := by
    exact_mod_cast (show k+1 ≤ (2:ℕ)^k from Nat.lt_pow_self (by decide))
  have hpow : ((((j+B*(2*t+1)) : ℕ) : ℤ) + a) + 2*t+2 < (2:ℤ)^t := by
    rw [← he]
    dsimp [E,t]
    push_cast
    have hsquare : (2:ℤ)^(2*k+4) = 16*((2:ℤ)^k)^2 := by
      rw [pow_add, Nat.mul_comm 2 k, pow_mul]; ring
    rw [hsquare]
    have hbpow : (2:ℤ)^k ≥ 5 := by omega
    nlinarith [mul_nonneg (show 0 ≤ (2:ℤ)^k-k-1 by omega) (show 0 ≤ (2:ℤ)^k by positivity)]
  by_contra hn
  have h := tile hj hq small hpow hn
  rw [← he] at h
  have h' : (B:ℤ) = (2:ℤ)^k := by simp [B]
  omega

/-- Every orbit which fails to stabilize eventually stays above n²/(288(log₂ n+1)). -/
theorem growth_gap {a u : ℤ} (ha : 0 ≤ a) (hn : ¬ (∃ x : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b a u (n+1) = b a u n + x)) :
    ∃ N : ℕ, ∀ n ≥ N, (n:ℤ)^2 ≤ 288*((n.log2:ℤ)+1)*b a u n := by
  let T := max 4 (max a.toNat (-2*u+1).toNat)
  let F (i : ℕ) := 2*(4*i+9)*2^i
  have hf (i : ℕ) : (2 * (2*(2*i+4)+1) * 2^i : ℕ) = F i := by dsimp [F]; ring
  have hp (i : ℕ) : 2^i ≤ F i := by dsimp [F]; nlinarith [Nat.two_pow_pos i]
  have hidx (i : ℕ) : i < F i := (Nat.lt_pow_self (by decide)).trans_le (hp i)
  refine ⟨F T,fun n hN => ?_⟩
  let k := Nat.findGreatest (fun i => F i ≤ n) n
  have ht : T ≤ k := Nat.le_findGreatest ((hidx T).le.trans hN) hN
  have hkn : F k ≤ n := Nat.findGreatest_spec (P:=fun i => F i ≤ n) ((hidx T).le.trans hN) hN
  have hk' : k+1 ≤ n := (hidx k).trans_le hkn
  have hnext : n < F (k+1) := by
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P:=fun i => F i ≤ n) (k:=k+1)
      (show k < k+1 by omega) hk')
  have hr : F (k+1) ≤ 4*F k := by dsimp [F]; rw [pow_succ]; nlinarith [Nat.two_pow_pos k]
  have hkl : k ≤ n.log2 := (Nat.le_log2 (by omega)).mpr ((hp k).trans hkn)
  have ht' : 4 ≤ k ∧ a.toNat ≤ k ∧ (-2*u+1).toNat ≤ k := by dsimp [T] at ht; omega
  have hq : (2:ℤ)^k ≤ (b a u (F k) / (((((F k) : ℕ) : ℤ) + a) + 1)) := by
    by_contra! h
    rw [← hf k] at h
    exact hn (smallSample ha ht'.1 (by omega) (by omega) h)
  have hpos : 0 < ((((F k) : ℕ) : ℤ) + a)+1 := by omega
  have hmul := (Int.le_ediv_iff_mul_le hpos).mp hq
  have hmono := bMono a u ha (i:=F k) (j:=n) (by have := hidx k; omega) hkn
  have hm : (2:ℤ)^k*(F k:ℤ) ≤ b a u n := by
    apply le_trans _ (hmul.trans hmono)
    gcongr; omega
  have hu : (F k:ℤ) ≤ 18*((k:ℤ)+1)*(2:ℤ)^k := by
    dsimp [F]; push_cast; nlinarith [mul_nonneg (show 0 ≤ (k:ℤ) by positivity)
      (show 0 ≤ (2:ℤ)^k by positivity)]
  have hn4 : (n:ℤ) ≤ 4*(F k:ℤ) := by exact_mod_cast hnext.le.trans hr
  have hklog : (k:ℤ) ≤ (n.log2:ℤ) := by exact_mod_cast hkl
  have hpositive : 0 ≤ b a u n := (by positivity : 0 ≤ (2:ℤ)^k*(F k:ℤ)).trans hm
  calc
    (n:ℤ)^2 ≤ (4*(F k:ℤ))^2 := by gcongr
    _ = 16*(F k:ℤ)*(F k:ℤ) := by ring
    _ ≤ 16*(18*((k:ℤ)+1)*(2:ℤ)^k)*(F k:ℤ) := by gcongr
    _ = 288*((k:ℤ)+1)*((2:ℤ)^k*(F k:ℤ)) := by ring
    _ ≤ 288*((k:ℤ)+1)*b a u n := by gcongr
    _ ≤ 288*((n.log2:ℤ)+1)*b a u n := by gcongr

/-- Every orbit has arbitrarily late indices of arbitrarily small quadratic density. -/
def H1 : Prop := ∀ a u : ℤ, 0 ≤ a → ∀ C N : ℕ, 0 < C →
  ∃ n ≥ N, (C:ℤ) * b a u n < (n:ℤ)^2

/-- A persistent lower bound of order n²/log n forces positive lower quadratic density. -/
def H2 : Prop := ∀ a u : ℤ, 0 ≤ a →
  (∃ N : ℕ, ∀ n ≥ N, (n:ℤ)^2 ≤ 288*((n.log2:ℤ)+1)*b a u n) →
  ∃ C N : ℕ, 0 < C ∧ ∀ n ≥ N, (n:ℤ)^2 ≤ (C:ℤ)*b a u n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073117.main := by
  intro dip boost a u ha
  change (∃ x : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b a u (n+1) = b a u n + x)
  by_contra hn
  obtain ⟨C,N,hC,hlower⟩ := boost a u ha (growth_gap ha hn)
  obtain ⟨n,hn,hlt⟩ := dip a u ha C N hC
  exact (not_lt_of_ge (hlower n hn)) hlt

end OMA.R_oeis_a073117_R2
