import OMAReductions.R_oeis_a272617_R1

/-!
An exact modulo-37 sieve for the remaining A272617 indices. Put d = digits(n)
and k = floor(d/3). For n = 1 modulo 3 the residue of the concatenation is
n(n+1)+16k, 11n+12k, or 27n+9k according as d is 0, 1, or 2 modulo 3.
All congruences here are modulo 37. This removes one residue class in each of
the last two cases and the roots of a quadratic in the first.

The block decomposition and the recurrence below are adapted from the merged
modulo-11 reduction oeis-a272617.R1.H2.R1 (PR #119548). The modulo-37
invariant, endpoint evaluation and sieve are proved here.
-/

namespace A272Decimal
open OMA.S_oeis_a272617
private def width (n : ℕ) : ℕ := (Nat.digits 10 n).length

private def block (n : ℕ) : List ℕ :=
  (List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1)

lemma block_succ (n : ℕ) : block (n + 1) = (n + 1) :: (block n ++ [n + 1]) := by
  simp [block, List.range_succ, List.reverse_append]

lemma fold_add_start (l : List ℕ) (x y : ℕ) :
    l.foldl (fun acc m => acc * 10 ^ width m + m) (x + y) =
      x * 10 ^ (l.map width).sum + l.foldl (fun acc m => acc * 10 ^ width m + m) y := by
  induction l generalizing x y with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, pow_add]
    rw [show (x + y) * 10 ^ width m + m = x * 10 ^ width m + (y * 10 ^ width m + m) by ring,
      ih, mul_assoc]

lemma sum_block (n : ℕ) : (block n |>.map width).sum = 2 *
    (((List.range n).map (· + 1)).map width).sum := by
  simp [block, List.map_reverse, two_mul]

lemma value_succ (n : ℕ) :
    a (n + 1) = (n + 1) * 10 ^ ((block n |>.map width).sum + width (n + 1)) +
      a n * 10 ^ width (n + 1) + (n + 1) := by
  change ((block (n + 1)).foldl (fun acc m => acc * 10 ^ width m + m) 0) = _
  rw [block_succ, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [zero_mul, zero_add]
  rw [show n + 1 = (n + 1) + 0 by omega, fold_add_start, pow_add]
  change ((n + 1 + 0) * 10 ^ (List.map width (block n)).sum + a n) *
    10 ^ width (n + 1 + 0) + (n + 1 + 0) = _
  simp only [Nat.add_zero]
  ring

private def endOf (k : ℕ) : ℕ := 10 ^ k - 1

lemma width_eq {n d : ℕ} (hd : 0 < d) (lo : endOf (d - 1) < n) (hi : n ≤ endOf d) :
    width n = d := by
  simp only [endOf] at lo hi
  have hp (k : ℕ) : 0 < 10 ^ k := by positivity
  have hlo : 10 ^ (d - 1) ≤ n := by have := hp (d - 1); omega
  have hhi : n < 10 ^ d := by have := hp d; omega
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hlo
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hhi
  dsimp only [width]
  omega

lemma width_bounds {n : ℕ} (hn : 0 < n) :
    0 < width n ∧ endOf (width n - 1) < n ∧ n ≤ endOf (width n) := by
  have wpos : 0 < width n := by
    change 0 < (Nat.digits 10 n).length
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hlo := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp
    (show width n - 1 < width n by omega)
  have hhi := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have ht : 0 < 10 ^ (width n - 1) := by positivity
  change n < 10 ^ width n at hhi
  exact ⟨wpos, by unfold endOf; omega, by unfold endOf; omega⟩

end A272Decimal

namespace A272Sieve

open OMA.S_oeis_a272617

private abbrev W (n : ℕ) := (Nat.digits 10 n).length
private abbrev L (n : ℕ) := (((List.range n).map (· + 1)).map W).sum
private abbrev F := ZMod 37
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private def sc (n : ℕ) : F := 10 ^ (2 * L n)
private def rad (d : ℕ) : F := 10 ^ d

lemma scale_step (i : ℕ) : sc (i+1) = rad (W (i+1))^2 * sc i := by
  have hl : L (i+1) = L i + W (i+1) := by simp [L,List.range_succ]
  simp only [sc,rad,hl,Nat.mul_add,pow_add, ← pow_mul]
  rw [Nat.mul_comm (W (i+1)) 2, mul_comm]

lemma a_step (i : ℕ) : (a (i+1) : F) = rad (W (i+1)) * (a i : F) +
    rad (W (i+1)) * ((i:F)+1) * sc i + ((i:F)+1) := by
  rw [A272Decimal.value_succ, A272Decimal.sum_block]
  push_cast
  change ((i:F)+1)*10^(2*L i + W (i+1)) + (a i:F)*10^W (i+1) + ((i:F)+1) = _
  rw [pow_add]
  unfold rad sc
  ring

/-- At fixed width, one step multiplies this expression by the radix. -/
private def moment (r s x v : F) := (r-1)^2*v - (r-1)*(s-1)*x +r+s

lemma moment_step (r s x v : F) :
    moment r (r^2*s) (x+1) (r*v+r*(x+1)*s+(x+1)) = r * moment r s x v := by
  unfold moment
  ring

lemma block_eq (b k d : ℕ) (same : ∀ j, b < j → j ≤ b+k → W j = d) :
    sc (b+k) = (rad d ^ k)^2 * sc b ∧
    moment (rad d) (sc (b+k)) (b+k : ℕ) (a (b+k)) =
      rad d ^ k * moment (rad d) (sc b) b (a b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihs,ihv⟩ := ih (fun j hj hle => same j hj (by omega))
    rw [← Nat.add_assoc, scale_step, a_step, same (b+k+1) (by omega) (by omega)]
    constructor
    · rw [ihs, pow_succ]; ring
    · push_cast at ihv ⊢
      rw [moment_step, ihv, pow_succ]
      ring

lemma rad_cube (d : ℕ) : rad d ^ 3 = 1 := by
  unfold rad
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  have e : (10:F)^3 = 1 := by decide
  simp [e]

lemma rad_period (d k : ℕ) (hk : 3 ∣ k) : rad d ^ k = 1 := by
  obtain ⟨t,rfl⟩ := hk
  rw [pow_mul,rad_cube,one_pow]

lemma quadratic (b k d : ℕ) (same : ∀ j, b < j → j ≤ b+k → W j = d)
    (hr : rad d = 1) (hs : sc b = 1) :
    sc (b+k) = 1 ∧ (a (b+k) : F) = (a b : F) +
      (b+k : ℕ)*((b+k : ℕ)+ (1:F)) - (b:F)*(b+1) := by
  induction k with
  | zero => simp [hs]
  | succ k ih =>
    obtain ⟨s,v⟩ := ih (fun j hj hle => same j hj (by omega))
    rw [← Nat.add_assoc,scale_step,a_step,same (b+k+1) (by omega) (by omega),hr,s,v]
    push_cast
    constructor <;> ring

private def E (d : ℕ) := 10^d-1
lemma e_step (d : ℕ) : E (d+1) = E d + 9*10^d := by
  unfold E; rw [pow_succ]; have : 0 < 10^d := by positivity
  omega

lemma e_three (d : ℕ) : E d % 3 = 0 := by
  induction d with
  | zero => decide
  | succ d ih => rw [e_step]; omega

lemma range_width {d j : ℕ} (lo : E d < j) (hi : j ≤ E (d+1)) : W j = d+1 := by
  exact A272Decimal.width_eq (d := d+1) (by omega) (by change E ((d+1)-1) < j; simpa using lo) hi

lemma e_cast (d : ℕ) : (E d : F) = rad d - 1 := by
  unfold E rad
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0<10))]
  push_cast; rfl

lemma rad_mod (d : ℕ) : rad d = (10:F)^(d%3) := by
  unfold rad
  conv_lhs => rw [← Nat.mod_add_div d 3, pow_add,pow_mul]
  have h : (10:F)^3=1 := by decide
  simp [h]

/-- Each group of three complete decimal widths adds 16 modulo 37. -/
lemma endpoint (d : ℕ) : sc (E d) = 1 ∧ (a (E d):F) = 16*(↑(d/3):F) := by
  induction d with
  | zero => change sc 0 = 1 ∧ (a 0:F) = 16*0; simp [sc,L,a,concatDigits]
  | succ d ih =>
    let k := 9*10^d
    have ek : E d + k = E (d+1) := (e_step d).symm
    have same : ∀ j, E d < j → j ≤ E d+k → W j = d+1 :=
      fun j lo hi => range_width lo (ek ▸ hi)
    have hk : 3 ∣ k := by dsimp [k]; omega
    obtain ⟨s,v⟩ := block_eq (E d) k (d+1) same
    rw [ek,rad_period _ _ hk,ih.1] at s v
    simp only [one_pow,one_mul] at s v
    refine ⟨s,?_⟩
    rw [s,ih.2] at v
    by_cases h : d%3=2
    · have h0 : (d+1)%3=0 := by omega
      have r0 : rad (d+1)=1 := by rw [rad_mod,h0,pow_zero]
      have r2 : rad d = 26 := by rw [rad_mod,h]; decide
      have q := (quadratic (E d) k (d+1) same r0 ih.1).2
      rw [ek,ih.2,e_cast,e_cast,r0,r2] at q
      rw [show (d+1)/3=d/3+1 by omega]
      push_cast
      linear_combination (norm := (ring_nf; decide)) q
    · have rne : rad (d+1) ≠ 1 := by
        rw [rad_mod]; rcases (show (d+1)%3=1 ∨ (d+1)%3=2 by omega) with a|a <;> rw [a] <;> decide
      rw [show (d+1)/3=d/3 by omega]
      apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr rne) : (rad (d+1)-1)^2≠0)
      unfold moment at v
      linear_combination v

lemma digit_formula (n d : ℕ) (lo : E d < n) (hi : n ≤ E (d+1)) (h3 : n%3=1) :
    (a n : F) = if (d+1)%3=0 then (n:F)*(n+1)+16*(↑((d+1)/3):F)
      else (rad (d+1)+1)*n + rad (d+1)*16*(↑(d/3):F) := by
  let k := n-E d
  have ek : E d+k=n := by dsimp [k]; omega
  have same : ∀ j, E d < j → j ≤ E d+k → W j = d+1 :=
    fun j hl hh => range_width hl ((ek ▸ hh).trans hi)
  obtain ⟨s0,v0⟩ := endpoint d
  by_cases h : (d+1)%3=0
  · rw [if_pos h]
    have r0 : rad (d+1)=1 := by rw [rad_mod,h,pow_zero]
    have r2 : rad d = 26 := by rw [rad_mod,show d%3=2 by omega]; decide
    have q := (quadratic (E d) k (d+1) same r0 s0).2
    rw [ek,v0,e_cast,r2] at q
    rw [show (d+1)/3=d/3+1 by omega]; push_cast
    linear_combination (norm := (ring_nf; decide)) q
  · rw [if_neg h]
    have rne : rad (d+1) ≠ 1 := by
      rw [rad_mod]; rcases (show (d+1)%3=1 ∨ (d+1)%3=2 by omega) with a|a <;> rw [a] <;> decide
    have hm := e_three d
    have hk : k%3=1 := by dsimp [k]; omega
    have hpow : rad (d+1)^k = rad (d+1) := by
      conv_lhs => rw [← Nat.mod_add_div k 3,pow_add,pow_mul,rad_cube,hk]
      simp
    obtain ⟨s,v⟩ := block_eq (E d) k (d+1) same
    rw [ek,hpow,s0] at s v
    rw [s,v0] at v
    unfold moment at v
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr rne) : (rad (d+1)-1)^2≠0)
    linear_combination v
/-- Exact test for all candidate indices, expressed purely in the index and its width. -/
private def hits (n : ℕ) : Prop :=
  let d := W n
  let k : F := (d/3 : ℕ)
  if d%3=0 then (n:F)*(n+1) = 21*k
  else (n:F) = (if d%3=1 then 9 else 12)*k

theorem dvd_iff (n : ℕ) (hn : 0<n) (h3 : n%3=1) : 37 ∣ a n ↔ hits n := by
  obtain ⟨hp,lo,hi⟩ := A272Decimal.width_bounds hn
  change 0<W n at hp
  change E (W n-1)<n at lo
  change n≤E (W n) at hi
  obtain ⟨t,ht⟩ : ∃ t, W n=t+1 := ⟨W n-1,by omega⟩
  rw [ht] at lo hi
  have eq := digit_formula n t (by simpa using lo) hi h3
  rw [← ZMod.natCast_eq_zero_iff,eq]
  unfold hits
  rw [ht]
  dsimp only
  have ch : (37:F)=0 := by decide
  by_cases z : (t+1)%3=0
  · simp only [if_pos z]
    constructor <;> intro he
    · linear_combination he - (↑((t+1)/3):F) * ch
    · linear_combination he + (↑((t+1)/3):F) * ch
  · simp only [if_neg z]
    rw [show (t+1)/3=t/3 by omega,rad_mod]
    by_cases o : (t+1)%3=1
    · rw [if_pos o,o,pow_one]
      constructor <;> intro he
      · linear_combination 27*he -
          ((8:F)*n+117*(↑(t/3):F))*ch
      · linear_combination 11*he +
          (7:F)*(↑(t/3):F)*ch
    · have e : (t+1)%3=2 := by omega
      rw [if_neg o,e]
      have r : (10:F)^2=26 := by decide
      rw [r]
      constructor <;> intro he
      · linear_combination 11*he -
          ((8:F)*n+124*(↑(t/3):F))*ch
      · linear_combination 27*he +
          (20:F)*(↑(t/3):F)*ch

theorem nonprime_of_hit (n : ℕ) (hn : 1000≤n) (h3 : n%3=1) (hit : hits n) : ¬ (a n).Prime := by
  intro p
  obtain ⟨i,rfl⟩ : ∃ i,n=i+1 := ⟨n-1,by omega⟩
  have dv := (dvd_iff (i+1) (by omega) h3).2 hit
  obtain ⟨x,d,_,_,eq⟩ := OMA.R_oeis_a272617_R1.a_succ i
  rcases p.eq_one_or_self_of_dvd 37 dv with he|he <;> omega

end A272Sieve
namespace OMA.R_oeis_a272617_R1_H2_R3

open OMA.S_oeis_a272617

/-- For width divisible by three, only indices outside the quadratic roots remain. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 →
  (Nat.digits 10 n).length%3=0 →
  (n : ZMod 37)*(n+1) ≠ 21 * (↑((Nat.digits 10 n).length/3) : ZMod 37) →
  ¬ (a n).Prime

/-- For the other widths, omit one explicit residue class modulo 37. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n%6=1 → n%5≠0 →
  (Nat.digits 10 n).length%3≠0 →
  (n : ZMod 37) ≠ (if (Nat.digits 10 n).length%3=1 then 9 else 12) *
    (↑((Nat.digits 10 n).length/3) : ZMod 37) → ¬ (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a272617_R1.H2 := by
  intro h1 h2 n hn h6 h5 p
  have nh : ¬ A272Sieve.hits n :=
    fun hit => A272Sieve.nonprime_of_hit n hn (by omega) hit p
  unfold A272Sieve.hits at nh
  by_cases z : (Nat.digits 10 n).length%3=0
  · exact h1 n hn h6 h5 z (by simpa only [A272Sieve.W,if_pos z] using nh) p
  · exact h2 n hn h6 h5 z (by simpa only [A272Sieve.W,if_neg z] using nh) p

end OMA.R_oeis_a272617_R1_H2_R3

