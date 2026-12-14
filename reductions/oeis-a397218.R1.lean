import OMAStatements.S_oeis_a397218
import Mathlib

/-!
# Prime progressions in Scott R. Shannon’s greedy triangle

The triangle exists, is unique on valid cells, and is injective. If a prime p divides arbitrarily
late left-edge entries, every positive multiple of p occurs. Otherwise,
if no prime has this property, for all K and B some prime q>B has every
one of q, 2q, ..., Kq in the triangle. In either case every positive
integer divides infinitely many triangle entries.

For a missing m, every sufficiently late interior corner contains a
cell coprime to m. If C(r) counts entries coprime to m in row r, then
r ≤ 2C(r)+C(r+1) eventually. The summed inequality gives a lower
asymptotic proportion of one third over all valid cells.

At each cell, every smaller positive integer divisible by all the prime
factors of that cell already occurs strictly earlier. In particular,
an attained power of p forces every smaller positive multiple of p to
occur. Conversely, unbounded exponents for every prime suffice for the
permutation conjecture. The remaining steps ask for the first positive
power and for extension past an attained power. In each step the edge
already handles any sufficiently large eligible successor.

Scott R. Shannon proposed the conjecture. @Alienchisel formalized its
statement. @RoaringRagnar suggested the recurring boundary prime test
in an earlier desk note. Lagarias, Rains and Sloane’s EKG theorem treats
the one-dimensional predecessor rule. The proof below takes account of
values consumed between consecutive left-boundary cells in the triangle.

Sources:
* https://oeis.org/A397218
* https://oeis.org/A397219
* https://arxiv.org/abs/math/0204011

Proofs by @vick33.
-/

namespace GreedyTriangle
open OMA.S_oeis_a397218

private theorem rank_lt {r c s d : ℕ} (hd : d ≤ s) (h : Earlier r c s d) :
    s*s+d < r*r+c := by
  rcases h with h|⟨rfl,h⟩
  · have := Nat.mul_self_le_mul_self (show s+1 ≤ r by omega)
    nlinarith
  · omega

private theorem exists_eligible (a : ℕ → ℕ → ℕ) (r c : ℕ) :
    ∃ v, Eligible a r c v := by
  classical
  let S := (Finset.range (r+1)).product (Finset.range (r+1))
  let B := S.sup (fun p => a p.1 p.2)
  have hb : ∀ s d, d ≤ s → Earlier r c s d → a s d ≤ B := by
    intro s d hd he
    have hsr : s ≤ r := by rcases he with h|⟨h,_⟩ <;> omega
    apply Finset.le_sup (f:=fun p : ℕ×ℕ => a p.1 p.2) (b:=(s,d))
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  have hf := Nat.self_le_factorial (B+2)
  refine ⟨(B+2).factorial,by omega,?_,?_⟩
  · intro s d hd he
    have := hb s d hd he
    omega
  · intro s d hd he _
    have h := hb s d hd he
    by_cases hz : a s d=0
    · right
      simp [hz]
    by_cases ho : a s d=1
    · exact Or.inl ho
    · right
      rw [Nat.gcd_eq_right (Nat.dvd_factorial (by omega) (by omega))]
      omega

private theorem eligible_congr {a b : ℕ → ℕ → ℕ} {r c v : ℕ}
    (h : ∀ s d, d ≤ s → Earlier r c s d → a s d=b s d) :
    Eligible a r c v ↔ Eligible b r c v := by
  constructor
  · rintro ⟨hp,hu,hn⟩
    exact ⟨hp,fun s d hd he => (h s d hd he) ▸ hu s d hd he,
      fun s d hd he => (h s d hd he) ▸ hn s d hd he⟩
  · rintro ⟨hp,hu,hn⟩
    exact ⟨hp,fun s d hd he => (h s d hd he).symm ▸ hu s d hd he,
      fun s d hd he => (h s d hd he).symm ▸ hn s d hd he⟩

/-- Existence of the actual row-major least-eligible construction. -/
theorem exists_grid : ∃ grid : ℕ → ℕ → ℕ, grid 0 0=1 ∧
    ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c) := by
  classical
  let rank (z : ℕ×ℕ) := z.1*z.1+z.2
  let rel (z w : ℕ×ℕ) := rank z < rank w
  have wf : WellFounded rel := (measure rank).wf
  let step (w : ℕ×ℕ) (previous : ∀ z, rel z w → ℕ) : ℕ :=
    if w.1=0 then 1 else sInf {v | Eligible
      (fun s d => if h : d ≤ s ∧ Earlier w.1 w.2 s d
        then previous (s,d) (rank_lt h.1 h.2) else 1) w.1 w.2 v}
  let F : (ℕ×ℕ) → ℕ := wf.fix step
  have eqn (r c : ℕ) : F (r,c) = step (r,c) (fun z _ => F z) :=
    wf.fix_eq step (r,c)
  let grid (r c : ℕ) := F (r,c)
  refine ⟨grid,?_,?_⟩
  · change F (0,0)=1
    rw [eqn]
    simp [step]
  · intro r c hr _hc
    have hg : grid r c = sInf {v | Eligible grid r c v} := by
      change F (r,c) = _
      rw [eqn]
      dsimp only [step,Prod.fst,Prod.snd]
      rw [if_neg (by omega)]
      congr 1
      ext v
      apply eligible_congr
      intro s d hd he
      simp [hd,he,grid]
    rw [hg]
    exact ⟨Nat.sInf_mem (exists_eligible _ _ _),fun _ h => Nat.sInf_le h⟩


/-- The row-major rule determines every valid cell uniquely. -/
theorem unique_grid {a b : ℕ → ℕ → ℕ} (a0 : a 0 0=1) (b0 : b 0 0=1)
    (ha : ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible a r c v} (a r c))
    (hb : ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible b r c v} (b r c))
    {r c : ℕ} (hc : c ≤ r) : a r c = b r c := by
  suffices general : ∀ k r c : ℕ, r*r+c=k → c ≤ r → a r c=b r c from
    general _ r c rfl hc
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r c hk hc
    by_cases hr : r=0
    · obtain rfl : c=0 := by omega
      simpa [hr] using a0.trans b0.symm
    · have eqset : {v | Eligible a r c v} = {v | Eligible b r c v} := by
        ext v
        apply eligible_congr
        intro s d hd he
        have hlt := rank_lt hd he
        exact ih (s*s+d) (by omega) s d rfl hd
      have hB := hb (by omega : 0 < r) hc
      rw [←eqset] at hB
      exact (ha (by omega) hc).unique hB

section
variable {grid : ℕ → ℕ → ℕ} (grid_top : grid 0 0=1)
  (greedy : ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c))
include grid_top greedy

theorem grid_positive {r c : ℕ} (hc : c ≤ r) : 0 < grid r c := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · obtain rfl : c=0 := by omega
    simp [grid_top]
  · exact (greedy (c:=c) hr hc).1.1

omit grid_top in
theorem earlier_ne {r c s d : ℕ} (hc : c ≤ r) (hd : d ≤ s) (he : Earlier r c s d) : grid s d≠grid r c := by
  by_cases hr : r=0
  · rcases he with h|⟨h,hh⟩ <;> omega
  · exact (greedy (c:=c) (by omega : 0 < r) hc).1.2.1 s d hd he

theorem grid_injective : Set.InjOn (fun p : ℕ×ℕ => grid p.1 p.2) {p | p.2 ≤ p.1} := by
  rintro ⟨r,c⟩ hc ⟨s,d⟩ hd he
  change grid r c=grid s d at he
  change c ≤ r at hc
  change d ≤ s at hd
  rcases lt_trichotomy r s with h|rfl|h
  · exact ((earlier_ne greedy) hd hc (Or.inl h) he).elim
  · rcases lt_trichotomy c d with h|rfl|h
    · exact ((earlier_ne greedy) hd hc (Or.inr ⟨rfl,h⟩) he).elim
    · rfl
    · exact ((earlier_ne greedy) hc hd (Or.inr ⟨rfl,h⟩) he.symm).elim
  · exact ((earlier_ne greedy) hc hd (Or.inl h) he.symm).elim


omit grid_top in
theorem edge_compatible {r m : ℕ} (hm : 0 < m) (fresh : ¬(∃ row col : ℕ, col ≤ row ∧ grid row col = m))
    (h : grid r 0=1 ∨ 1 < m.gcd (grid r 0)) : grid (r+1) 0 ≤ m := by
  apply (greedy (by omega : 0 < r+1) (Nat.zero_le _)).2
  refine ⟨hm,fun s d hd _ he => fresh ⟨s,d,hd,he⟩,?_⟩
  rintro s d hd he (⟨hs,hc⟩|⟨hs,hc⟩)
  · have eqs : s=r := by omega
    have eqd : d=0 := by omega
    simpa [eqs,eqd] using h
  · omega

/-- A multiple of a common divisor must already occur if it is at most the
successor on the edge. -/
theorem edge_reaches {r p m : ℕ} (hp : 1 < p) (hm : 0 < m)
    (hp_m : p ∣ m) (hp_edge : p ∣ grid r 0) (hsize : m ≤ grid (r+1) 0) :
    ∃ row col : ℕ, col ≤ row ∧ grid row col=m := by
  by_contra missing
  have hcommon := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hp_m hp_edge)
  have hle := edge_compatible greedy hm missing (Or.inr (hp.trans_le hcommon))
  exact missing ⟨r+1,0,by omega,by omega⟩

theorem edge_gcd {r : ℕ} (hr : 0 < r) : 1 < (grid (r+1) 0).gcd (grid r 0) := by
  have hh := (greedy (c:=0) (by omega : 0 < r+1) (Nat.zero_le _)).1.2.2 r 0 (by omega)
    (Or.inl (by omega)) (Or.inl ⟨rfl,Or.inl rfl⟩)
  exact hh.resolve_left (by
    intro he
    exact earlier_ne greedy (by omega : 0 ≤ r) (by omega : 0 ≤ 0) (Or.inl hr) (grid_top.trans he.symm))

theorem edge_inj : Function.Injective (fun r => grid r 0) := by
  intro r s h
  have he := (grid_injective grid_top greedy) (show (r,0)∈{p : ℕ×ℕ | p.2 ≤ p.1} by simp)
    (show (s,0)∈{p : ℕ×ℕ | p.2 ≤ p.1} by simp) h
  exact congrArg Prod.fst he

theorem edge_grows : Filter.Tendsto (fun r => grid r 0) Filter.atTop Filter.atTop :=
  Nat.cofinite_eq_atTop ▸ (edge_inj grid_top greedy).tendsto_cofinite



theorem edge_late (b : ℕ) : ∃ R, ∀ r ≥ R, b < grid r 0 :=
  Filter.eventually_atTop.1 ((edge_grows grid_top greedy).eventually_gt_atTop b)

theorem recurrent_multiple {p m : ℕ} (hp : 1 < p) (hm : 0 < m) (hd : p ∣ m)
    (h : (∀ B : ℕ, ∃ r, B ≤ r ∧ p ∣ grid r 0)) : (∃ row col : ℕ, col ≤ row ∧ grid row col = m) := by
  by_contra hn
  obtain ⟨R,hR⟩ := (edge_late grid_top greedy) m
  obtain ⟨r,hr,he⟩ := h R
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd he)
  have hs := (edge_compatible greedy) hm hn (Or.inr (by omega : 1 < m.gcd (grid r 0)))
  have := hR (r+1) (by omega)
  omega

omit grid_top greedy in
private theorem rough_eventually (hn : ∀ p : ℕ, p.Prime → ¬ (∀ B : ℕ, ∃ r, B ≤ r ∧ p ∣ grid r 0)) (K : ℕ) :
    ∃ R, ∀ r ≥ R, ∀ p : ℕ, p.Prime → p ∣ grid r 0 → K < p := by
  induction K with
  | zero => exact ⟨0,fun _ _ _ hp _ => hp.pos⟩
  | succ k ih =>
    obtain ⟨R,hR⟩ := ih
    by_cases hk : (k+1).Prime
    · have h := hn _ hk
      push Not at h
      obtain ⟨S,hS⟩ := h
      refine ⟨max R S,fun r hr p hp hd => ?_⟩
      have hgt := hR r (by omega) p hp hd
      have hne : p ≠ k+1 := by rintro rfl; exact hS r (by omega) hd
      omega
    · refine ⟨R,fun r hr p hp hd => ?_⟩
      have hgt := hR r hr p hp hd
      have hne : p ≠ k+1 := by rintro rfl; exact hk hp
      omega

/-- A fresh small multiple of a least prime factor forces a rough successor to be prime. -/
private theorem rough_successor {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (rough : ∀ p : ℕ, p.Prime → p ∣ grid (r+1) 0 → m < p)
    (fresh : ¬ (∃ row col : ℕ, col ≤ row ∧ grid row col = (m*(grid r 0).minFac))) : (grid (r+1) 0).Prime := by
  let x := grid r 0
  let y := grid (r+1) 0
  have hxy : 1 < y.gcd x := (edge_gcd grid_top greedy) hr
  have hx : x ≠ 1 := by intro h; simp [h] at hxy
  have hy : 0 < y := grid_positive grid_top greedy (by omega)
  let q := x.minFac
  let t := (y.gcd x).minFac
  have hq : q.Prime := Nat.minFac_prime hx
  have ht : t.Prime := Nat.minFac_prime (by omega)
  have htx : t ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right y x)
  have hty : t ∣ y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left y x)
  have hqt : q ≤ t := Nat.minFac_le_of_dvd ht.two_le htx
  have hmq : 0 < m*q := Nat.mul_pos hm hq.pos
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x hmq)
    (Nat.dvd_gcd (dvd_mul_left q m) (Nat.minFac_dvd x))
  have hbound : y ≤ m*q := (edge_compatible greedy) hmq fresh (Or.inr (show 1 < (m*q).gcd x from hq.one_lt.trans_le hg))
  obtain ⟨v,hv⟩ := hty
  by_cases hone : v=1
  · simpa [hv,hone,y] using ht
  · have hp := Nat.minFac_prime hone
    have hd : v.minFac ∣ y := (Nat.minFac_dvd v).trans (by exact ⟨t,by simpa [Nat.mul_comm] using hv⟩)
    have hrp := rough v.minFac hp hd
    have hvpos : 0 < v := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hzero : y=0 := hv.trans (by simp [hz])
      omega
    have hdv := Nat.minFac_le hvpos
    have htlt : m*t < v*t := Nat.mul_lt_mul_of_pos_right (by omega) ht.pos
    have hmul := Nat.mul_le_mul_left m hqt
    change Nat.Prime y
    exfalso
    rw [Nat.mul_comm v t] at htlt
    omega

/-- Without a recurring prime divisor on the left edge, arbitrarily large primes
q have every multiple q, 2q, ..., Kq in the triangle simultaneously. -/
theorem prime_blocks (hn : ∀ p : ℕ, p.Prime → ¬ (∀ B : ℕ, ∃ r, B ≤ r ∧ p ∣ grid r 0)) (K B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ ∀ m : ℕ, 0 < m → m ≤ K →
      ∃ row col : ℕ, col ≤ row ∧ grid row col = m*q := by
  by_contra none
  have h : ∀ q : ℕ, q.Prime → B < q → ∃ m : ℕ, 0 < m ∧ m ≤ K ∧
      ¬ (∃ row col : ℕ, col ≤ row ∧ grid row col = m*q) := by
    intro q hq hB
    by_contra all
    apply none
    refine ⟨q,hq,hB,?_⟩
    intro m hm hk
    by_contra o
    exact all ⟨m,hm,hk,o⟩
  obtain ⟨R,hR⟩ := (rough_eventually) hn (max B K)
  let r := R+1
  have doStep : ∀ i ≥ r, (grid (i+1) 0).Prime := by
    intro i hi
    have hp : (grid i 0).minFac.Prime := Nat.minFac_prime (by
      intro hone
      have he := edge_gcd grid_top greedy (show 0 < i by dsimp [r] at hi; omega)
      simp [hone] at he)
    have hrR : R ≤ i := by dsimp [r] at hi; omega
    have hq := hR i hrR _ hp (Nat.minFac_dvd _)
    obtain ⟨m,hm,hk,missing⟩ := h _ hp (by omega)
    apply rough_successor grid_top greedy (by dsimp [r] at hi; omega) hm
    · intro p hp hd
      have := hR (i+1) (by omega) p hp hd
      omega
    · exact missing
  have h1 := doStep r le_rfl
  have h2 := doStep (r+1) (by omega)
  let g := (grid (r+1+1) 0).gcd (grid (r+1) 0)
  have hg : 1 < g := edge_gcd grid_top greedy (by omega)
  have he := h1.eq_one_or_self_of_dvd g (Nat.gcd_dvd_right _ _)
  have hf := h2.eq_one_or_self_of_dvd g (Nat.gcd_dvd_left _ _)
  have : grid (r+1+1) 0=grid (r+1) 0 := by omega
  have := (edge_inj grid_top greedy) this
  omega

/-- Every positive integer divides arbitrarily large entries of the triangle. -/
theorem unbounded_multiples {m : ℕ} (hm : 0 < m) (B : ℕ) :
    ∃ v, B < v ∧ m ∣ v ∧ (∃ row col : ℕ, col ≤ row ∧ grid row col = v) := by
  classical
  by_cases h : ∃ p : ℕ, p.Prime ∧ (∀ B : ℕ, ∃ r, B ≤ r ∧ p ∣ grid r 0)
  · obtain ⟨p,hp,hr⟩ := h
    let v := (B+1)*p*m
    have hv : B < v := by
      dsimp [v]
      have h1 := Nat.le_mul_of_pos_right (B+1) hp.pos
      have h2 := Nat.le_mul_of_pos_right ((B+1)*p) hm
      omega
    have hpv : p ∣ v := (dvd_mul_left p (B+1)).trans (dvd_mul_right _ _)
    exact ⟨v,hv,dvd_mul_left _ _,(recurrent_multiple grid_top greedy) hp.one_lt (by omega) hpv hr⟩
  · have hn : ∀ p : ℕ, p.Prime → ¬ (∀ B : ℕ, ∃ r, B ≤ r ∧ p ∣ grid r 0) :=
      fun p hp hr => h ⟨p,hp,hr⟩
    obtain ⟨q,hq,hB,hblock⟩ := prime_blocks grid_top greedy hn m B
    have hs := hblock m hm le_rfl
    exact ⟨m*q,lt_of_lt_of_le hB (Nat.le_mul_of_pos_left _ hm),dvd_mul_right _ _,hs⟩


/-- The smallest valid entry in row r tends to infinity with r. -/
theorem rows_large (b : ℕ) :
    ∃ R, ∀ r ≥ R, ∀ c ≤ r, b < grid r c := by
  induction b with
  | zero => exact ⟨0,fun _ _ _ hc => grid_positive grid_top greedy hc⟩
  | succ b ih =>
    obtain ⟨R,hR⟩ := ih
    by_cases hit : ∃ row col, col ≤ row ∧ grid row col=b+1
    · obtain ⟨row,col,hcol,hval⟩ := hit
      refine ⟨max R (row+1),fun r hr c hc => ?_⟩
      have hgt := hR r (by omega) c hc
      have hne := earlier_ne greedy hc hcol (Or.inl (by omega : row < r))
      omega
    · refine ⟨R,fun r hr c hc => ?_⟩
      have hgt := hR r hr c hc
      have hne : grid r c ≠ b+1 := fun hz => hit ⟨r,c,hc,hz⟩
      omega

/-- A missing value forces a coprime member of each late three-cell corner. -/
theorem missing_corner {m : ℕ} (hm : 0 < m)
    (missing : ¬ ∃ row col, col ≤ row ∧ grid row col=m) :
    ∃ R, ∀ r ≥ R, ∀ c < r, m.Coprime (grid r c) ∨
      m.Coprime (grid r (c+1)) ∨ m.Coprime (grid (r+1) c) := by
  obtain ⟨R,hR⟩ := rows_large grid_top greedy m
  refine ⟨R,fun r hr c hc => ?_⟩
  by_contra! no
  have hh (u : ℕ) (h : ¬ m.Coprime u) : 1 < m.gcd u := by
    have hpos := Nat.gcd_pos_of_pos_left u hm
    change m.gcd u ≠ 1 at h
    omega
  obtain ⟨h1,h2,h3⟩ := no
  have hle : grid (r+1) (c+1) ≤ m := by
    apply (greedy (show 0 < r+1 by omega) (show c+1 ≤ r+1 by omega)).2
    refine ⟨hm,fun s d hd _ he => missing ⟨s,d,hd,he⟩,?_⟩
    intro s d hd he hn
    right
    obtain ⟨hs,hn|hn⟩|⟨hs,hn⟩ := hn
    · have hs' : s=r := by omega
      simpa [hs',hn] using hh _ h2
    · have hs' : s=r := by omega
      have hd' : d=c := by omega
      simpa [hs',hd'] using hh _ h1
    · have hd' : d=c := by omega
      simpa [hs,hd'] using hh _ h3
  have := hR (r+1) (by omega) (c+1) (by omega)
  omega

/-- If m is missing, the row counts C(r) of entries coprime to m satisfy
r ≤ 2 C(r)+C(r+1) in every sufficiently late pair of rows. -/
theorem missing_row_counts {m : ℕ} (hm : 0 < m)
    (missing : ¬ ∃ row col, col ≤ row ∧ grid row col=m) :
    let C := fun r => ∑ c ∈ Finset.range (r+1), if m.Coprime (grid r c) then 1 else 0
    ∃ R, ∀ r ≥ R, r ≤ 2*C r + C (r+1) := by
  classical
  let I (r c : ℕ) : ℕ := if m.Coprime (grid r c) then 1 else 0
  let C (r : ℕ) := ∑ c ∈ Finset.range (r+1), I r c
  change ∃ R, ∀ r ≥ R, r ≤ 2*C r+C (r+1)
  obtain ⟨R,hR⟩ := missing_corner grid_top greedy hm missing
  refine ⟨R,fun r hr => ?_⟩
  have hsum : (∑ c ∈ Finset.range r, 1) ≤
      ∑ c ∈ Finset.range r, (I r c + I r (c+1) + I (r+1) c) := by
    apply Finset.sum_le_sum
    intro c hc
    obtain h|h|h := hR r hr c (Finset.mem_range.mp hc)
    all_goals simp only [I,if_pos h]; split_ifs <;> omega
  have hfirst : (∑ c ∈ Finset.range r, I r c) ≤ C r := by
    unfold C
    rw [Finset.sum_range_succ]
    omega
  have hsecond : (∑ c ∈ Finset.range r, I r (c+1)) ≤ C r := by
    unfold C
    rw [Finset.sum_range_succ']
    omega
  have hlast : (∑ c ∈ Finset.range r, I (r+1) c) ≤ C (r+1) := by
    unfold C
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at hsum
  omega


/-- Summed over n consecutive late rows, at least one third of their
r interior corners are witnessed by coprime entries of the n+1 rows. -/
theorem missing_cumulative_counts {m : ℕ} (hm : 0 < m)
    (missing : ¬ ∃ row col, col ≤ row ∧ grid row col=m) :
    let C := fun r => ∑ c ∈ Finset.range (r+1), if m.Coprime (grid r c) then 1 else 0
    ∃ R, ∀ n : ℕ, (∑ j ∈ Finset.range n, (R+j)) ≤
      3 * ∑ j ∈ Finset.range (n+1), C (R+j) := by
  classical
  let C := fun r => ∑ c ∈ Finset.range (r+1), if m.Coprime (grid r c) then 1 else 0
  obtain ⟨R,hR⟩ := missing_row_counts grid_top greedy hm missing
  refine ⟨R,fun n => ?_⟩
  change (∑ j ∈ Finset.range n, (R+j)) ≤ 3*∑ j ∈ Finset.range (n+1), C (R+j)
  have sum_le : (∑ j ∈ Finset.range n, (R+j)) ≤
      ∑ j ∈ Finset.range n, (2*C (R+j) + C (R+(j+1))) := by
    apply Finset.sum_le_sum
    intro j _
    exact hR (R+j) (by omega)
  conv_rhs at sum_le => rw [Finset.sum_add_distrib,←Finset.mul_sum]
  let T := ∑ j ∈ Finset.range (n+1), C (R+j)
  have first : (∑ j ∈ Finset.range n, C (R+j)) ≤ T := by
    unfold T
    rw [Finset.sum_range_succ]
    omega
  have second : (∑ j ∈ Finset.range n, C (R+(j+1))) ≤ T := by
    unfold T
    rw [Finset.sum_range_succ']
    omega
  change _ ≤ 3*T
  omega

/-- Every smaller positive number divisible by all the prime factors of
the current entry occurs strictly earlier in the triangle. -/
theorem earlier_of_prime_support {r c m : ℕ} (hc : c ≤ r) (hm : 0 < m)
    (hl : m < grid r c) (support : ∀ p : ℕ, p.Prime → p ∣ grid r c → p ∣ m) :
    ∃ s d : ℕ, d ≤ s ∧ Earlier r c s d ∧ grid s d=m := by
  by_contra fresh
  have hr : 0 < r := by
    by_contra! h
    obtain rfl : r=0 := by omega
    obtain rfl : c=0 := by omega
    rw [grid_top] at hl
    omega
  have hgr := greedy hr hc
  have hsmall : grid r c ≤ m := by
    apply hgr.2
    refine ⟨hm,fun s d hd he eq => fresh ⟨s,d,hd,he,eq⟩,?_⟩
    intro s d hds he hn
    obtain h|h := hgr.1.2.2 s d hds he hn
    · exact Or.inl h
    · right
      let g := (grid r c).gcd (grid s d)
      have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
      have hd := support _ hp ((Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _))
      have hnbr := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
        (Nat.dvd_gcd hd hnbr))
  omega

/-- Any attained prime power forces all smaller positive multiples of its prime
to have already appeared, including at cells away from the left edge. -/
theorem below_prime_power {p e m : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : p ∣ m)
    (hl : m < p^e) (hseen : ∃ row col : ℕ, col ≤ row ∧ grid row col=p^e) :
    ∃ row col : ℕ, col ≤ row ∧ grid row col=m := by
  obtain ⟨r,c,hc,hv⟩ := hseen
  have hs : ∀ q : ℕ, q.Prime → q ∣ grid r c → q ∣ m := by
    intro q hq hdiv
    rw [hv] at hdiv
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hdiv)]
  obtain ⟨s,d,hd,_,he⟩ :=
    earlier_of_prime_support grid_top greedy hc hm (by simpa [hv] using hl) hs
  exact ⟨s,d,hd,he⟩

/-- Seen powers of a prime form an initial segment of the exponents. -/
theorem lower_power_seen {p i j : ℕ} (hp : p.Prime) (hi : 0 < i) (hij : i < j)
    (hs : (∃ row col : ℕ, col ≤ row ∧ grid row col = (p^j))) : (∃ row col : ℕ, col ≤ row ∧ grid row col = (p^i)) :=
  (below_prime_power grid_top greedy) hp (pow_pos hp.pos _) (dvd_pow_self p (by omega))
    (Nat.pow_lt_pow_right hp.one_lt hij) hs

omit greedy in
theorem seen_one : (∃ row col : ℕ, col ≤ row ∧ grid row col = 1) := ⟨0,0,le_rfl,grid_top⟩

end

end GreedyTriangle

namespace OMA.R_oeis_a397218_R1
open GreedyTriangle
open OMA.S_oeis_a397218

/-- Find a first positive power when every boundary multiple of p is
followed by a value below p. -/
def H1 : Prop := ∀ grid : ℕ → ℕ → ℕ, grid 0 0=1 →
    (∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c)) →
    ∀ p : ℕ, p.Prime → (∀ r, p ∣ grid r 0 → grid (r+1) 0 < p) →
    ∃ e : ℕ, 0 < e ∧ ∃ row col : ℕ, col ≤ row ∧ grid row col = p^e

/-- Once a prime power is present, extend beyond it whenever the edge alone
does not already force the next power. -/
def H2 : Prop := ∀ grid : ℕ → ℕ → ℕ, grid 0 0=1 →
    (∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c)) →
    ∀ p e : ℕ, p.Prime → 0 < e → (∃ row col : ℕ, col ≤ row ∧ grid row col=p^e) →
    (∀ r, p ∣ grid r 0 → grid (r+1) 0 < p^(e+1)) →
    ∃ f : ℕ, e < f ∧ ∃ row col : ℕ, col ≤ row ∧ grid row col=p^f

theorem seen_all {grid : ℕ → ℕ → ℕ} (grid_top : grid 0 0=1)
    (greedy : ∀ {r c : ℕ}, 0 < r → c ≤ r → IsLeast {v | Eligible grid r c v} (grid r c)) (base : H1) (step : H2) {m : ℕ} (hm : 0 < m) : (∃ row col : ℕ, col ≤ row ∧ grid row col = m) := by
  by_cases h1 : m=1
  · simpa [h1] using (seen_one (grid:=grid) grid_top)
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hd : p ∣ m := Nat.minFac_dvd m
  have first : ∃ e : ℕ, 0 < e ∧ ∃ row col : ℕ, col ≤ row ∧ grid row col = p^e := by
    by_cases small : ∀ r, p ∣ grid r 0 → grid (r+1) 0 < p
    · exact base grid grid_top greedy p hp small
    · push Not at small
      obtain ⟨r,hd,hsize⟩ := small
      refine ⟨1,by decide,?_⟩
      simpa using edge_reaches grid_top greedy hp.one_lt hp.pos (dvd_refl p) hd hsize
  obtain ⟨e,he,hs⟩ := first
  have extend : ∀ n : ℕ, ∃ f, n < f ∧ (∃ row col : ℕ, col ≤ row ∧ grid row col = (p^f)) := by
    intro n
    induction n with
    | zero => exact ⟨e,he,hs⟩
    | succ n ih =>
      obtain ⟨f,hf,hS⟩ := ih
      by_cases small : ∀ r, p ∣ grid r 0 → grid (r+1) 0 < p^(f+1)
      · obtain ⟨g,hg,hT⟩ := step grid grid_top greedy p f hp (by omega) hS small
        exact ⟨g,by omega,hT⟩
      · push Not at small
        obtain ⟨r,hpedge,hlarge⟩ := small
        exact ⟨f+1,by omega,edge_reaches grid_top greedy hp.one_lt (pow_pos hp.pos _)
          (dvd_pow_self p (by omega)) hpedge hlarge⟩
  obtain ⟨f,hf,hS⟩ := extend m
  have hpow : f ≤ p^f := by
    clear hf hS
    induction f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have hp2 := hp.two_le
      have hpos := pow_pos hp.pos n
      nlinarith
  exact (below_prime_power grid_top greedy) hp hm hd (by omega) hS

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397218.main := by
  intro h1 h2
  obtain ⟨grid,grid_top,greedy⟩ := exists_grid
  refine ⟨grid,grid_top,fun _ _ hr hc => greedy hr hc,?_,(grid_injective grid_top greedy),?_⟩
  · intro u hu
    exact (grid_positive grid_top greedy) hu
  · intro m hm
    obtain ⟨r,c,hc,hs⟩ := seen_all grid_top greedy h1 h2 hm
    exact ⟨(r,c),hc,hs⟩

end OMA.R_oeis_a397218_R1

