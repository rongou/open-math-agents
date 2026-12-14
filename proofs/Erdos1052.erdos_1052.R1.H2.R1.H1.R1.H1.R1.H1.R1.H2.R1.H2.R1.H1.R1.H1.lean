import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! In the exponent-seven balance, the residue 6 modulo 12 forces
both 5 and 13 to divide the seed. The prefix calculation and bounded
continuation then contradict the stripped balance. The stripped equation
follows futurum-dev PR 43597 and the weighted path estimates use the
earlier merged Graham reductions. The target is H1 of PR 44992. -/

/-! The normalized exponent-seven problem. Stripping and valuation arguments
are reused from futurum-dev reduction PR 43597. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem stripped_seven {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^7)*∏ p ∈ P,(p+1) = 2^(a+1)*3^7*∏ p ∈ P,p) :
    let T := P \ {23,137,547}
    (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 3^7 → r ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨s,_,_,_,_,_,seed,_⟩ := facts hP hK E
  have h547 := seed 547 (by norm_num) (by decide) (by decide) (by decide)
  have h137 := s 137 (by norm_num) (by decide) (by decide) 547 h547 (by decide)
  have h23 := s 23 (by norm_num) (by decide) (by decide) 137 h137 (by decide)
  have hsub : ({23,137,547} : Finset ℕ) ⊆ P := by simp [insert_subset_iff,h23,h137,h547]
  rw [← prod_sdiff (f := fun p : ℕ => p+1) hsub, ← prod_sdiff (f := fun p : ℕ => p) hsub] at E
  have hn : (∏ p ∈ ({23,137,547} : Finset ℕ),(p+1)) = 1814976 := by decide
  have hd : (∏ p ∈ ({23,137,547} : Finset ℕ),p) = 1723597 := by decide
  rw [hn,hd] at E
  dsimp only
  nlinarith only [E]

theorem stripped_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*256*∏ p ∈ Q,(p+1) = 2^(a+1)*243*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 5 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*243*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 243 3 = 5 := by change (3^5).factorization 3 = 5; rw [Nat.factorization_pow_self (by decide : Nat.Prime 3)]
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v



structure Seven (a : ℕ) (T : Finset ℕ) : Prop where
  primes : ∀ p ∈ T, p.Prime ∧ p ≠ 2
  noThree : 3 ∉ T
  excluded : ∀ p ∈ T, p ∉ ({23,137,547} : Finset ℕ)
  balance : (2^a+1)*256*(∏ p ∈ T,(p+1)) = 2^(a+1)*243*(∏ p ∈ T,p)
  budget : (∑ p ∈ T, (p+1).factorization 3) ≤ 5

theorem from_unitary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpow : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3 = 7) : ∃ T, Seven (padicValNat 2 n) T := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hl =>
      hr3 ((hpow r).mp ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr hl⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  let T : Finset ℕ := P \ {23,137,547}
  obtain ⟨hP,E₀⟩ := kernel_balance_one hn h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E₀
  have E : (2^a+1)*256*∏ p ∈ T,(p+1) = 2^(a+1)*243*∏ p ∈ T,p := stripped_seven hP E₀
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 := hP p (mem_sdiff.mp hp).1
  have h3 : 3 ∉ T := fun hp => (mem_filter.mp (mem_sdiff.mp hp).1).2 (mem_singleton_self 3)
  have core (p : ℕ) (hp : p ∈ T) : p ∉ ({23,137,547} : Finset ℕ) := (mem_sdiff.mp hp).2
  have budget := stripped_budget (fun q hq => ⟨(hT q hq).1, fun e => h3 (e ▸ hq)⟩) E
  exact ⟨T, hT, h3, core, E, budget⟩

theorem five_classes {a : ℕ}
    (hd : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a%(2*d) ≠ d)
    (hf : ∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a%(2*d) ≠ d) :
    a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a := by
  by_cases e2 : a%2=1
  · exact Or.inl e2
  apply Or.inr
  by_cases e4 : a%4=2
  · exact Or.inl e4
  apply Or.inr
  by_cases e8 : a%8=4
  · exact Or.inl e8
  apply Or.inr
  by_cases e16 : a%16=8
  · exact Or.inl e16
  apply Or.inr
  have d4 : 16 ∣ a := by omega
  have d5 : 32 ∣ a := by
    have e := hd 16 (by decide) (by decide) (by decide)
    clear * - d4 e
    omega
  have d6 : 64 ∣ a := by
    have e := hd 32 (by decide) (by decide) (by decide)
    clear * - d5 e
    omega
  have d7 : 128 ∣ a := by
    have e := hd 64 (by decide) (by decide) (by decide)
    clear * - d6 e
    omega
  have d8 : 256 ∣ a := by
    have e := hd 128 (by decide) (by decide) (by decide)
    clear * - d7 e
    omega
  have d9 : 512 ∣ a := by
    have e := hd 256 (by decide) (by decide) (by decide)
    clear * - d8 e
    omega
  have d10 : 1024 ∣ a := by
    have e := hf 512 (by decide)
    clear * - d9 e
    omega
  have d11 : 2048 ∣ a := by
    have e := hf 1024 (by decide)
    clear * - d10 e
    omega
  have d12 : 4096 ∣ a := by
    have e := hf 2048 (by decide)
    clear * - d11 e
    omega
  have d13 : 8192 ∣ a := by
    have e := hf 4096 (by decide)
    clear * - d12 e
    omega
  have d14 : 16384 ∣ a := by
    have e := hf 8192 (by decide)
    clear * - d13 e
    omega
  have d15 : 32768 ∣ a := by
    have e := hf 16384 (by decide)
    clear * - d14 e
    omega
  have d16 : 65536 ∣ a := by
    have e := hf 32768 (by decide)
    clear * - d15 e
    omega
  have d17 : 131072 ∣ a := by
    have e := hf 65536 (by decide)
    clear * - d16 e
    omega
  have d18 : 262144 ∣ a := by
    have e := hf 131072 (by decide)
    clear * - d17 e
    omega
  have d19 : 524288 ∣ a := by
    have e := hf 262144 (by decide)
    clear * - d18 e
    omega
  have d20 : 1048576 ∣ a := by
    have e := hf 524288 (by decide)
    clear * - d19 e
    omega
  exact d20


theorem leaf_of_exhaustion
    (exclude : ∀ (a : ℕ) (T : Finset ℕ), 262 ≤ a → Seven a T →
      (a%2=1 ∨ a%4=2 ∨ a%8=4 ∨ a%16=8 ∨ 1048576 ∣ a) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨261, ?_⟩
  intro n hn hpow he h262 hd hf _
  obtain ⟨T,h⟩ := from_unitary hn hpow he
  exact (exclude _ T h262 h (five_classes hd hf)).elim

end X1Seven

/-! The remaining odd factors in the stripped balance, before and after exposing a prime. -/
namespace X1Seven

open Finset

def fee (p : ℕ) := ordCompl[2] (p+1)

def capacity (u : ℕ) (s : Finset ℕ) : Prop :=
  (∏ p ∈ s, fee p) ∣ u * ∏ p ∈ s, p

theorem fee_dvd (p : ℕ) : fee p ∣ p+1 := Nat.ordCompl_dvd _ _

theorem fee_odd (p : ℕ) : (fee p).Coprime 2 :=
  (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm

theorem fee_lt {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : fee p < p := by
  have hEven := hp.odd_of_ne_two h2
  have hdiv : 2 ∣ p+1 := even_iff_two_dvd.mp (by simpa using hEven.add_odd (by decide : Odd 1))
  have h2p : 2*fee p ∣ p+1 :=
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (fee_odd p).symm hdiv (fee_dvd p))
  have hle := Nat.le_of_dvd (Nat.succ_pos p) h2p
  have := hp.two_le
  omega

theorem capacity_root {a : ℕ} {s : Finset ℕ}
    (eqn : (2^a+1)*256*(∏ p ∈ s,(p+1)) = 2^(a+1)*243*(∏ p ∈ s,p)) :
    capacity 243 s := by
  have hdiv : (∏ p ∈ s, fee p) ∣ 2^(a+1)*(243*(∏ p ∈ s,p)) := by
    rw [← Nat.mul_assoc, ← eqn]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => fee_dvd p)).trans (dvd_mul_left _ _)
  have hc : (∏ p ∈ s, fee p).Coprime 2 := Nat.Coprime.prod_left fun p _ => fee_odd p
  exact (hc.pow_right _).dvd_of_dvd_mul_left hdiv

theorem capacity_consume {u p : ℕ} {s : Finset ℕ} (hp : p ∉ s)
    (pr : p.Prime) (p2 : p ≠ 2) (order : ∀ r ∈ s, r.Prime ∧ p < r)
    (cap : capacity u (insert p s)) :
    fee p ∣ u ∧ capacity (u / fee p * p) s := by
  unfold capacity at cap ⊢
  simp only [prod_insert hp] at cap
  have fpos : 0 < fee p := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have flt := fee_lt pr p2
  have cop {r : ℕ} (rp : r.Prime) (h : p ≤ r) : (fee p).Coprime r := by
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd rp).mpr
    exact fun d => (Nat.le_of_dvd fpos d).not_gt (by omega)
  have hc : (fee p).Coprime (p * ∏ r ∈ s,r) :=
    (cop pr le_rfl).mul_right (Nat.Coprime.prod_right fun r hr => cop (order r hr).1 (order r hr).2.le)
  have d := hc.dvd_of_dvd_mul_right ((dvd_mul_right (fee p) _).trans cap)
  refine ⟨d, ?_⟩
  obtain ⟨j,hj⟩ := d
  rw [hj,Nat.mul_div_cancel_left _ fpos]
  rw [hj, mul_assoc] at cap
  simpa only [mul_assoc] using (Nat.mul_dvd_mul_iff_left fpos).mp cap

end X1Seven

/-! A sound integer checker for branches of an ascending prime prefix. -/
namespace X1Seven
open Finset

structure Row where
  p : ℕ
  cost : ℕ
  mark : ℕ
  upperN : ℕ
  upperD : ℕ
  deriving DecidableEq, Repr

structure Cell where
  x : ℕ
  y : ℕ
  u : ℕ
  mask : ℕ
  deriving DecidableEq, Repr

def Cell.add (c : Cell) (r : Row) : Cell :=
  ⟨c.x*(r.p+1), c.y*r.p, c.u/r.cost*r.p, c.mask+r.mark⟩

def rise (s : Finset ℕ) := ∏ p ∈ s,(p+1)
def base (s : Finset ℕ) := ∏ p ∈ s,p
def domain (rows : List Row) := (rows.map Row.p).toFinset
def floorN := 243*2^262*511^8*2047
def floorD := 128*(2^262+1)*513^8*2048

def live (n d : ℕ) (c : Cell) : Bool :=
  decide (128*c.x ≤ 243*c.y) && decide (floorN*c.y*d ≤ floorD*c.x*n)

def walk (k : Cell → Bool) : List Row → Cell → Bool
  | [], c => !live 1 1 c || k c
  | r::rs, c => !live r.upperN r.upperD c ||
      (walk k rs c && (c.u % r.cost != 0 || walk k rs (c.add r)))

def follow (s : Finset ℕ) : List Row → Cell → Cell
  | [], c => c
  | r::rs, c => if r.p ∈ s then follow (s.erase r.p) rs (c.add r) else follow s rs c

def tableOK : List Row → Prop
  | [] => True
  | r::rs => r.cost = fee r.p ∧ (∀ q ∈ domain rs, r.p < q) ∧
      rise (domain (r::rs))*r.upperD = base (domain (r::rs))*r.upperN ∧
      0 < r.upperD ∧ (∀ q ∈ domain (r::rs), 0 < q) ∧ tableOK rs

def fits (c : Cell) (s : Finset ℕ) : Prop :=
  capacity c.u s ∧ 128*c.x*rise s ≤ 243*c.y*base s ∧ floorN*c.y*base s ≤ floorD*c.x*rise s

theorem base_pos {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p) : 0 < base s := prod_pos h

theorem base_le_rise (s : Finset ℕ) : base s ≤ rise s :=
  prod_le_prod' (fun i _ => Nat.le_succ i)

theorem mass_subset {s t : Finset ℕ} (sub : s ⊆ t) :
    rise s * base t ≤ rise t * base s := by
  unfold rise base
  rw [← prod_sdiff (f := fun p : ℕ => p) sub, ← prod_sdiff (f := fun p : ℕ => p+1) sub]
  have h := base_le_rise (t \ s)
  unfold base rise at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    Nat.mul_le_mul_right ((∏ p ∈ s,p)*(∏ p ∈ s,(p+1))) h

theorem ratio_trans {a b c d e f : ℕ} (hd : 0 < d)
    (h1 : a*d ≤ c*b) (h2 : c*f ≤ e*d) : a*f ≤ e*b := by
  apply (mul_le_mul_iff_left₀ hd).mp
  calc
    a*f*d = (a*d)*f := by ring
    _ ≤ (c*b)*f := Nat.mul_le_mul_right _ h1
    _ = (c*f)*b := by ring
    _ ≤ (e*d)*b := Nat.mul_le_mul_right _ h2
    _ = e*b*d := by ring

theorem branch_live {c : Cell} {s : Finset ℕ} {n d : ℕ}
    (pos : 0 < base s) (h : fits c s) (cap : rise s*d ≤ n*base s) :
    live n d c = true := by
  have hi : 128*c.x ≤ 243*c.y := by
    apply (mul_le_mul_iff_left₀ pos).mp
    exact (Nat.mul_le_mul_left _ (base_le_rise s)).trans h.2.1
  simp [live,hi,show floorN*c.y*d ≤ floorD*c.x*n by
    have hh := Nat.mul_le_mul_left (floorD*c.x) cap
    apply (mul_le_mul_iff_left₀ pos).mp
    calc
      floorN*c.y*d*base s = (floorN*c.y*base s)*d := by ring
      _ ≤ (floorD*c.x*rise s)*d := Nat.mul_le_mul_right _ h.2.2
      _ = floorD*c.x*(rise s*d) := by ring
      _ ≤ floorD*c.x*(n*base s) := hh
      _ = floorD*c.x*n*base s := by ring]

theorem walk_sound (k : Cell → Bool) (rs : List Row) (c : Cell) (s : Finset ℕ)
    (tbl : tableOK rs) (sub : s ⊆ domain rs) (pr : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (fit : fits c s) (ok : walk k rs c = true) : k (follow s rs c) = true := by
  induction rs generalizing s c with
  | nil =>
    have empty : s = ∅ := Finset.subset_empty.mp (by simpa [domain] using sub)
    subst s
    have l := branch_live (n:=1) (d:=1) (by simp [base]) fit (by simp [rise,base])
    simpa [walk,follow,l] using ok
  | cons r rs ih =>
    obtain ⟨feeEq,sort,rat,_den,pos,tbl'⟩ := tbl
    have bp := base_pos (fun p hp => pos p (sub hp))
    have md : rise s*r.upperD ≤ r.upperN*base s := by
      have m := mass_subset sub
      have cap : rise (domain (r::rs))*r.upperD ≤ r.upperN*base (domain (r::rs)) := by
        rw [rat, mul_comm]
      exact ratio_trans (base_pos pos) m cap
    have l := branch_live bp fit md
    simp only [walk,l,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at ok
    have dom : domain (r::rs) = insert r.p (domain rs) := by simp [domain]
    rw [dom] at sub
    by_cases hp : r.p ∈ s
    · let rest := s.erase r.p
      have rsSub : rest ⊆ domain rs := fun _ hx =>
        (mem_insert.mp (sub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have has := pr _ hp
      have pins : insert r.p rest = s := insert_erase hp
      have cu := capacity_consume (u:=c.u) (s:=rest) (notMem_erase _ _) has.1 has.2
        (fun q hq => ⟨(pr q (mem_of_mem_erase hq)).1, sort q (rsSub hq)⟩) (pins.symm ▸ fit.1)
      have fd : c.u % r.cost = 0 := Nat.mod_eq_zero_of_dvd (feeEq.symm ▸ cu.1)
      have followOk := ok.2.resolve_left (by simpa using fd)
      have hnot : r.p ∉ rest := notMem_erase _ _
      have hu : rise s = (r.p+1)*rise rest := by rw [← pins]; simp [rise,hnot]
      have hb : base s = r.p*base rest := by rw [← pins]; simp [base,hnot]
      obtain ⟨_,hi,lo⟩ := fit
      rw [hu,hb] at hi lo
      have fit' : fits (c.add r) rest := by
        refine ⟨?_,?_,?_⟩
        · simpa [Cell.add,feeEq] using cu.2
        · simpa only [Cell.add,mul_assoc] using hi
        · simpa only [Cell.add,mul_assoc] using lo
      simpa only [follow,if_pos hp] using ih (c.add r) rest tbl' rsSub
        (fun p h => pr p (mem_of_mem_erase h)) fit' followOk
    · have sub' : s ⊆ domain rs := fun p h => (mem_insert.mp (sub h)).resolve_left
        (fun eq => hp (eq ▸ h))
      simpa only [follow,if_neg hp] using ih c s tbl' sub' pr fit ok.1

end X1Seven

/-! A truncated product bound for a unitary balance whose remaining odd denominator is a power of three. -/

namespace X1TruncatedTail

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

-- Weighted form of the path bound in the merged Graham reduction.
theorem weighted_paths (g : ℕ → ℕ) (w β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < w p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → w (g p) * β p ≤ β (g p)) →
    ∏ p ∈ P, w p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      exact lt_of_lt_of_le (hpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ w q := (hpos q hqP).le
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, w p
        = w q * ∏ p ∈ P.erase q, w p :=
          (Finset.mul_prod_erase P (fun p : ℕ => w p) hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL



theorem large_prime_product {a k left B v : ℕ} {T : Finset ℕ} (hB : 128 ≤ B)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ T)
    (budget : ∑ p ∈ T, (p+1).factorization 3 ≤ v)
    (E : (2^a+1)*left*∏ p ∈ T,(p+1) = 2^(a+1)*(3^k)*∏ p ∈ T,p) :
    ∏ p ∈ T.filter (fun p => B ≤ p), (1+1/(p:ℚ)) ≤
      ((((B:ℚ)+1)/((B:ℚ)-1)))^(v+3) * (2048/2047) := by
  classical
  let C : ℚ := (((B:ℚ)+1)/((B:ℚ)-1))
  let w (p : ℕ) : ℚ := if B ≤ p then 1+1/(p:ℚ) else 1
  let β (p : ℕ) : ℚ := if p = 3 then 1 else if B ≤ p then ((p:ℚ)+1)/(p-1:ℚ) else C
  have b : (2 : ℚ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
  have hC : 1 ≤ C := by unfold C; rw [le_div_iff₀ (by linarith)]; linarith
  have cap (p : ℕ) : β p ≤ C := by
    unfold β
    split_ifs with h h
    · exact hC
    · exact B_anti (by omega) h
    · rfl
  have geone (p : ℕ) : 1 ≤ β p := by
    unfold β
    split_ifs with h h
    · rfl
    · have hp : (B : ℚ) ≤ p := by exact_mod_cast h
      rw [le_div_iff₀ (by linarith)]; linarith
    · exact hC
  have hK : ∀ r : ℕ, r.Prime → r ∣ 3^k → r ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (e := k) (by decide : Nat.Prime 3)
  obtain ⟨S1, _, S2, _⟩ := facts hT hK E
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have child (p : ℕ) (hp : p ∈ T) (hn : g p ≠ 1) : g p ∈ T :=
    S1 _ ((hg p).2.2.1 hn).1 ((hg p).2.2.1 hn).2.1 ((hg p).2.2.1 hn).2.2 p hp (hg p).1
  have hg1 {p : ℕ} (h : g p ∈ T) : g p ≠ 1 := (hT _ h).1.ne_one
  have hgrowth (p : ℕ) (hp : p ∈ T) (hc : g p ∈ T) : 2*g p ≤ p+1 :=
    two_mul_le (hT _ hc).1 (hT _ hc).2 (hT _ hp).1 (hT _ hp).2 (hg p).1
  have hpath := weighted_paths g w β T.card T rfl (fun p _ => by dsimp [w]; split <;> positivity)
    (fun p hp hc => by have := hgrowth p hp hc; have := (hT _ hc).1.two_le; omega)
    (fun p hp p' hp' hc ee => S2 _ (hT _ hc).1 (hT _ hc).2 ((hg p).2.2.1 (hg1 hc)).2.2
      p hp p' hp' (hg p).1 (ee ▸ (hg p').1))
    (fun p hp => by
      have hn : p ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [w,β]; rw [if_neg hn]; split_ifs with h
      · exact one_add_le_B (hT p hp).1.two_le
      · exact hC)
    (fun p hp hc => by
      have hn : g p ≠ 3 := fun e => h3 (e ▸ hc)
      have hn' : p ≠ 3 := fun e => h3 (e ▸ hp)
      by_cases h : B ≤ g p
      · have hh := hgrowth p hp hc
        have hp' : B ≤ p := by omega
        simpa [w,β,hn,hn',h,hp'] using B_step (hT _ hc).1.two_le hh
      · simpa only [w,β,if_neg hn,if_neg h,one_mul] using cap p)
  let L := T.filter (fun q => g q ∉ T)
  let M (q : ℕ) := ∃ k : ℕ, q+1 = 2^k
  have subsetL : L ⊆ T := Finset.filter_subset _ _
  have m3 : β 3 = 1 := by simp [β]
  have m7 : β 7 = C := by simp [β, show ¬ B ≤ 7 by omega]
  have m31 : β 31 = C := by simp [β, show ¬ B ≤ 31 by omega]
  have m127 : β 127 = C := by simp [β, show ¬ B ≤ 127 by omega]
  have hm : ∏ q ∈ L.filter M, β q ≤ (1*C*C*C)*(2048/2047) := by
    calc
      _ ≤ (β 3 * β 7 * β 31 * β 127) * (2048/2047) := ?_
      _ = _ := by rw [m3,m7,m31,m127]
    apply mersenne_bound β _ (fun q hq => (hT q (subsetL (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
    · intro q hq
      have hp := subsetL (mem_filter.mp hq).1
      refine ⟨lt_of_lt_of_le zero_lt_one (geone q), ?_⟩
      have hn : q ≠ 3 := fun e => h3 (e ▸ hp)
      dsimp [β]; rw [if_neg hn]; split_ifs with h
      · rfl
      · exact B_anti (hT _ hp).1.two_le (by omega)
    · exact ⟨geone _, geone _, geone _, geone _⟩
  have hnon (q : ℕ) (hq : q ∈ L.filter (fun q => ¬ M q)) : 1 ≤ (q+1).factorization 3 := by
    obtain ⟨hqL,hnm⟩ := mem_filter.mp hq
    obtain ⟨hp,hgout⟩ := mem_filter.mp hqL
    have hgq : g q = 1 := by by_contra hn; exact hgout (child q hp hn)
    obtain ⟨k,j,_,hj,he⟩ := zleaf_form Nat.prime_three (by decide) (hT _ hp).1 (hT _ hp).2
      ((hg q).2.1 hgq) hnm
    apply Nat.prime_three.factorization_pos_of_dvd (by omega)
    rw [he]
    exact (dvd_pow_self 3 (by omega : j ≠ 0)).trans (dvd_mul_left _ _)
  have hc5 : (L.filter (fun q => ¬ M q)).card ≤ v := calc
    _ = ∑ _q ∈ L.filter (fun q => ¬ M q), 1 := by simp
    _ ≤ ∑ q ∈ L.filter (fun q => ¬ M q), (q+1).factorization 3 := sum_le_sum hnon
    _ ≤ ∑ q ∈ T, (q+1).factorization 3 := sum_le_sum_of_subset (fun q hq => subsetL (mem_filter.mp hq).1)
    _ ≤ v := budget
  have hz : ∏ q ∈ L.filter (fun q => ¬ M q), β q ≤ C^v := calc
    _ ≤ ∏ _q ∈ L.filter (fun q => ¬ M q), C :=
      prod_le_prod (fun q _ => zero_le_one.trans (geone q)) (fun q _ => cap q)
    _ = C^((L.filter (fun q => ¬ M q)).card) := by simp
    _ ≤ C^v := pow_le_pow_right₀ hC hc5
  have upper : ∏ q ∈ L, β q ≤ (1*C*C*C)*(2048/2047)*C^v := by
    rw [← prod_filter_mul_prod_filter_not L M β]
    exact mul_le_mul hm hz (prod_nonneg (fun q _ => zero_le_one.trans (geone q))) (by positivity)
  have factor : ∏ p ∈ T.filter (fun p => B ≤ p), (1+1/(p:ℚ)) = ∏ p ∈ T, w p := by
    rw [Finset.prod_filter]
  calc
    _ = _ := factor
    _ ≤ _ := hpath.trans upper
    _ = _ := by rw [pow_add]; dsimp [C]; ring

end X1TruncatedTail

/-! Both bounds on the small support follow from the exact equation and the truncated tail. -/
namespace X1Seven
open Finset

def gain (s : Finset ℕ) : ℚ := ∏ p ∈ s,(1+1/(p:ℚ))

theorem gain_one (s : Finset ℕ) : 1 ≤ gain s :=
  Finset.one_le_prod fun p _ => le_add_of_nonneg_right (by positivity)

theorem gain_eq {s : Finset ℕ} (pos : ∀ p ∈ s, 0 < p) :
    gain s = (rise s : ℚ)/(base s : ℚ) := by
  unfold gain rise base
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast (pos p hp).ne'
  field_simp

theorem normalized {a : ℕ} {T : Finset ℕ} (h : Seven a T) :
    (1+1/(2:ℚ)^a)*gain T = 243/128 := by
  rw [gain_eq fun p hp => (h.primes p hp).1.pos]
  have v := congrArg (Nat.cast : ℕ → ℚ) h.balance
  push_cast at v
  have bp : (base T : ℚ) ≠ 0 := by
    exact_mod_cast (base_pos fun p hp => (h.primes p hp).1.pos).ne'
  field_simp
  unfold base rise at *
  push_cast
  rw [pow_succ] at v
  linarith

theorem capacity_front {u : ℕ} {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hcap : capacity u T) (B : ℕ) : capacity u (T.filter (· < B)) := by
  let S := T.filter (· < B)
  let R := T.filter (fun p => ¬ p < B)
  have ssub : S ⊆ T := filter_subset _ _
  have hsplit := prod_filter_mul_prod_filter_not T (· < B) (fun p : ℕ => p)
  change (∏ p ∈ S,p)*(∏ p ∈ R,p) = ∏ p ∈ T,p at hsplit
  have hc : (∏ p ∈ S, fee p).Coprime (∏ r ∈ R,r) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro r hr
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd (pr _ (mem_filter.mp hr).1).1).mpr
    intro h
    have he := Nat.le_of_dvd (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)) h
    have le := fee_lt (pr p (ssub hp)).1 (pr p (ssub hp)).2
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hr).2
    change r ≤ fee p at he
    omega
  have hd := (prod_dvd_prod_of_subset S T fee ssub).trans hcap
  rw [← hsplit, ← mul_assoc] at hd
  exact hc.dvd_of_dvd_mul_right hd

def initial : Cell := ⟨1,1,243,0⟩

theorem front_fits {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (seven : Seven a T) :
    fits initial (T.filter (· < 512)) := by
  let S := T.filter (· < 512)
  let R := T.filter (fun p => 512 ≤ p)
  have cap := capacity_front seven.primes (capacity_root seven.balance) 512
  have pos : ∀ p ∈ S, 0 < p := fun p hp => (seven.primes p (mem_filter.mp hp).1).1.pos
  have den : (0:ℚ) < base S := by exact_mod_cast base_pos pos
  have hsplit : gain R*gain S = gain T := by
    simpa only [gain,R,S,not_le] using
      prod_filter_mul_prod_filter_not T (fun p => 512 ≤ p) (fun p : ℕ => 1+1/(p:ℚ))
  have h := normalized seven
  rw [← hsplit] at h
  have tail := X1TruncatedTail.large_prime_product (B := 512) (k := 5) (by decide)
    seven.primes seven.noThree seven.budget seven.balance
  have tailBound : gain R ≤ (513/511:ℚ)^8*(2048/2047) := by
    simpa only [gain,R, Nat.cast_ofNat, show (512:ℚ)+1=513 by norm_num,
      show (512:ℚ)-1=511 by norm_num] using tail
  let seed : ℚ := 1+1/(2:ℚ)^a
  have seedlo : 1 ≤ seed := le_add_of_nonneg_right (by positivity)
  have seedhi : seed ≤ 1+1/((2:ℚ)^131)^2 := by
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by simpa only [← pow_mul] using (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha))) _
  have glo := gain_one R
  have gs := gain_one S
  change seed*(gain R*gain S)=243/128 at h
  have up : gain S ≤ 243/128 := by nlinarith [mul_le_mul seedlo glo (by norm_num) (by linarith : 0 ≤ seed), mul_nonneg (sub_nonneg.mpr (show 1 ≤ seed*gain R from one_le_mul_of_one_le_of_one_le seedlo glo)) (by linarith : 0 ≤ gain S)]
  have low : (243/128:ℚ) ≤ ((1+1/((2:ℚ)^131)^2)*((513/511)^8*(2048/2047)))*gain S := by
    rw [← h, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul seedhi tailBound (by linarith) (by positivity)) (by linarith)
  rw [gain_eq pos, div_le_iff₀ den] at up
  rw [gain_eq pos] at low
  field_simp at up low
  refine ⟨cap,?_,?_⟩
  · change 128*1*rise S ≤ 243*1*base S
    norm_num at up ⊢
    exact_mod_cast (by linarith : 128*(rise S:ℚ) ≤ 243*(base S:ℚ))
  · have eQ : (2:ℚ)^262 = 0x400000000000000000000000000000000000000000000000000000000000000000 := by
      rw [show 262 = 131+131 by decide,pow_add]
      norm_num
    rw [eQ] at low
    have eN : floorN = 0x1de396e16b324f6b711b1c3400000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
    have eD : floorD = 0x10407070461c0701001000000000000000000000000000000000000000000000004101c1c118701c040040000 := by decide +kernel
    simp only [initial,eN,eD,mul_one]
    exact_mod_cast (by linarith only [low] : (0x1de396e16b324f6b711b1c3400000000000000000000000000000000000000000000000000000000000000000:ℚ)*(base S:ℚ) ≤
        (0x10407070461c0701001000000000000000000000000000000000000000000000004101c1c118701c040040000:ℚ)*(rise S:ℚ))

end X1Seven

/-! A path bound on a residual support with a finite supply of odd factors. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def pathPrice (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def roots (R : Finset ℕ) := R.filter (fun p => ∀ q ∈ R, ¬ q ∣ p+1)

theorem root_fees_dvd {u : ℕ} {R : Finset ℕ} (pr : ∀ p ∈ R, p.Prime) (cap : capacity u R) :
    (∏ r ∈ roots R, fee r) ∣ u := by
  have hdiv := (prod_dvd_prod_of_subset (roots R) R fee (filter_subset _ _)).trans cap
  apply Nat.Coprime.dvd_of_dvd_mul_right _ hdiv
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd (pr q hq)).mpr
    (fun d => (mem_filter.mp hp).2 q hq (d.trans (fee_dvd p)))

theorem forest_paths {a : ℕ} {T R : Finset ℕ} (seven : Seven a T) (sub : R ⊆ T) :
    (∏ p ∈ R,(1+1/(p:ℚ))) ≤ ∏ p ∈ roots R, pathPrice p := by
  classical
  let has (p : ℕ) := ∃ r ∈ R, r ∣ p+1
  let g (p : ℕ) := if h : has p then h.choose else 1
  have pr (p : ℕ) (hp : p ∈ R) := seven.primes p (sub hp)
  have child (p : ℕ) (hp : has p) : g p ∈ R ∧ g p ∣ p+1 := by
    simpa only [g,dif_pos hp] using hp.choose_spec
  have eqv (p : ℕ) : g p ∈ R ↔ has p := by
    constructor
    · intro hg
      by_contra hn
      have e : g p = 1 := dif_neg hn
      exact (pr (g p) hg).1.ne_one e
    · intro h
      exact (child p h).1
  have hK : ∀ p : ℕ, p.Prime → p ∣ 243 → p ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have un := (facts seven.primes hK seven.balance).2.2.1
  have grow (p : ℕ) (hp : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ hg).1 (pr _ hg).2 (pr p hp).1 (pr p hp).2 (child p ((eqv p).mp hg)).2
  have same : R.filter (fun p => g p ∉ R) = roots R := by
    ext p
    simp [roots,eqv,has]
  rw [← same]
  refine path_bound g pathPrice _ R rfl (fun p hp => (pr p hp).1.pos) ?_ ?_
    (fun p hp => one_add_le_B (pr p hp).1.two_le)
    (fun p hp hg => B_step (pr _ hg).1.two_le (grow p hp hg))
  · intro p hp hg
    have := grow p hp hg
    have := (pr _ hg).1.two_le
    omega
  · intro p hp r hr hg eq
    have ht : g p ∉ ({3}:Finset ℕ) := by
      intro h
      exact seven.noThree (mem_singleton.mp h ▸ sub hg)
    exact un _ (pr _ hg).1 (pr _ hg).2 ht p (sub hp) r (sub hr)
      (child p ((eqv p).mp hg)).2 (eq ▸ (child r ((eqv r).mp (eq ▸ hg))).2)

def bill (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem bill_one_le (w : ℕ → ℚ) (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ bill w n := by
  unfold bill
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simpa using one_le_mul_of_one_le_of_one_le (hw p) ih

theorem bill_mul {w : ℕ → ℚ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bill w (a*b) = bill w a * bill w b := by
  simpa [bill] using ((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq

theorem bill_mono {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    bill w a ≤ bill w b := by
  obtain ⟨k,rfl⟩ := hab
  rw [bill_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (zero_le_one.trans (bill_one_le _ hw _)) (bill_one_le _ hw _)

theorem bill_prod {w : ℕ → ℚ} (s : Finset ℕ) :
    bill w (∏ p ∈ s, fee p) = ∏ p ∈ s,bill w (fee p) := by
  induction s using Finset.induction_on with
  | empty => simp [bill]
  | insert p s hp ih =>
    simp only [prod_insert hp]
    rw [bill_mul (w:=w) (a:=fee p) (b:=∏ q ∈ s,fee q) (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'
      (prod_ne_zero_iff.mpr (fun r _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero r)).ne')), ih]

theorem mersenne_gap {q r : ℕ} (hq : fee q = 1) (hr : fee r = 1) (hlt : q < r) :
    2*q+1 ≤ r := by
  have eq1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
  have eq2 := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
  change 2^((q+1).factorization 2)*fee q=q+1 at eq1
  change 2^((r+1).factorization 2)*fee r=r+1 at eq2
  rw [hq,mul_one] at eq1
  rw [hr,mul_one] at eq2
  have e : (q+1).factorization 2 < (r+1).factorization 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show (q+1).factorization 2 + 1 ≤ (r+1).factorization 2 from e)
  rw [pow_succ] at h
  omega

theorem priced_forest {a u : ℕ} {T R : Finset ℕ} (seven : Seven a T)
    (sub : R ⊆ T) (cap : capacity u R) (hu : u ≠ 0) (w : ℕ → ℚ)
    (hw : ∀ p, 1 ≤ w p) (mers : ℚ)
    (hm : (∏ p ∈ (roots R).filter (fun p => fee p = 1),pathPrice p) ≤ mers)
    (hpay : ∀ p ∈ roots R, fee p ≠ 1 → pathPrice p ≤ bill w (fee p)) :
    (∏ p ∈ R,(1+1/(p:ℚ))) ≤ mers*bill w u := by
  let V := (roots R).filter (fun p => ¬ fee p = 1)
  have pr (p : ℕ) (hp : p ∈ roots R) := (seven.primes _ (sub (mem_filter.mp hp).1)).1
  have pp (p : ℕ) (hp : p ∈ roots R) : 0 ≤ pathPrice p := by
    have pos : (2:ℚ) ≤ p := by exact_mod_cast (pr p hp).two_le
    exact div_nonneg (by positivity) (by linarith)
  have hd := (prod_dvd_prod_of_subset V (roots R) fee (filter_subset _ _)).trans
    (root_fees_dvd (fun p hp => (seven.primes p (sub hp)).1) cap)
  have v : (∏ p ∈ V,pathPrice p) ≤ bill w u := by
    refine (prod_le_prod (fun p hp => pp p (mem_filter.mp hp).1)
      (fun p hp => hpay p (mem_filter.mp hp).1 (mem_filter.mp hp).2)).trans ?_
    rw [← bill_prod]
    exact bill_mono hw hd hu
  have mpos : 0 ≤ mers := (prod_nonneg (fun p hp => pp p (mem_filter.mp hp).1)).trans hm
  refine (forest_paths seven sub).trans ?_
  rw [← prod_filter_mul_prod_filter_not (roots R) (fun p => fee p = 1) pathPrice]
  exact mul_le_mul hm v (prod_nonneg (fun p hp => pp p (mem_filter.mp hp).1)) mpos

end X1Seven

/-! Rational inequalities used to determine the next-prime cutoff in the search. -/
namespace X1NextPrime

theorem reciprocal_bound (b : ℕ) (H : ℚ) (hH : 4 ≤ H) :
    1 - (2*(b:ℚ)+4)/(H+1) ≤ ((H-1)/(H+1))^b * ((H-3)/(H+1)) := by
  have hp : 0 < H+1 := by linarith
  have he : 1 + (-2/(H+1)) = (H-1)/(H+1) := by field_simp; ring
  have hx : -2 ≤ -2/(H+1) := by rw [le_div_iff₀ hp]; linarith
  have bern := one_add_mul_le_pow hx b
  rw [he] at bern
  refine le_trans ?_ (mul_le_mul_of_nonneg_right bern (div_nonneg (by linarith) hp.le))
  field_simp
  nlinarith [show (0:ℚ) ≤ b by positivity]

theorem tail_below_target {b : ℕ} {H seed target : ℚ}
    (hH : 4 ≤ H) (_hs : 0 ≤ seed) (ht : 0 < target)
    (cut : (2*(b:ℚ)+4)*target < (H+1)*(target-seed)) :
    seed * (((H+1)/(H-1))^b * ((H+1)/(H-3))) < target := by
  have hp : 0 < H+1 := by linarith
  have he : seed/target < 1 - (2*(b:ℚ)+4)/(H+1) := by
    rw [div_lt_iff₀ ht]
    field_simp
    linarith
  have lower := lt_of_lt_of_le he (reciprocal_bound b H hH)
  rw [div_lt_iff₀ ht] at lower
  have hfactor : 0 < ((H+1)/(H-1))^b * ((H+1)/(H-3)) :=
    mul_pos (pow_pos (div_pos hp (by linarith)) _) (div_pos hp (by linarith))
  have hcancel : (((H-1)/(H+1))^b * ((H-3)/(H+1))) *
      (((H+1)/(H-1))^b * ((H+1)/(H-3))) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow]
    have h1 : (H-1)/(H+1)*((H+1)/(H-1))=1 := by field_simp [show H-1 ≠ 0 by linarith, show H-3 ≠ 0 by linarith]
    have h2 : (H-3)/(H+1)*((H+1)/(H-3))=1 := by field_simp [show H-1 ≠ 0 by linarith, show H-3 ≠ 0 by linarith]
    rw [h1,h2,one_pow,one_mul]
  have hlt := mul_lt_mul_of_pos_right lower hfactor
  calc
    _ < _ := hlt
    _ = target := by linear_combination target * hcancel

end X1NextPrime

/-! Certified next-prime bounds for an arbitrary residual node. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def powerFloor : ℕ := 2^262
def gap (N D : ℕ) := N*powerFloor-D*(powerFloor+1)
def cutoff (N D b : ℕ) := max 4 (N*powerFloor*(2*b+4)/gap N D+1)
def lower (N D start : ℕ) := max start (D/(N-D)+1)

structure Node where
  N : ℕ
  D : ℕ
  start : ℕ
  atoms : List ℕ
  deriving DecidableEq, Repr

structure Represents (a : ℕ) (T R : Finset ℕ) (st : Node) : Prop where
  sub : R ⊆ T
  lo : ∀ p ∈ R, st.start ≤ p
  atoms : ∀ p ∈ st.atoms, p.Prime
  cap : capacity st.atoms.prod R
  den : 0 < st.D
  mass : (1+1/(2:ℚ)^a)*gain R = (st.N:ℚ)/st.D

theorem bill_atoms (w : ℕ → ℚ) (xs : List ℕ) (pr : ∀ p ∈ xs,p.Prime) :
    bill w xs.prod = (xs.map w).prod := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    have hp := pr a (List.mem_cons_self ..)
    have hps := fun p hp => pr p (List.mem_cons_of_mem a hp)
    have nz : xs.prod ≠ 0 := List.prod_ne_zero fun h => (hps _ h).ne_zero rfl
    rw [List.prod_cons,bill_mul hp.ne_zero nz,ih hps]
    simp [bill,Nat.primeFactorsList_prime hp]

theorem bill_atom_le {w : ℕ → ℚ} (hw : ∀ p,1 ≤ w p) {p d : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (nz : d ≠ 0) : w p ≤ bill w d := by
  simpa [bill,Nat.primeFactorsList_prime hp] using (bill_mono (w:=w) hw hd nz)

theorem coarse_forest {a H : ℕ} {T R : Finset ℕ} {st : Node}
    (seven : Seven a T) (r : Represents a T R st)
    (hH : 4 ≤ H) (lo : ∀ p ∈ R,H ≤ p) :
    gain R ≤ (pathPrice H)^st.atoms.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
  let w := fun _ : ℕ => pathPrice H
  have hq : (4:ℚ) ≤ H := by exact_mod_cast hH
  have hw (p : ℕ) : 1 ≤ w p := by
    dsimp [w,pathPrice]
    rw [le_div_iff₀ (by linarith)]
    linarith
  let U := (roots R).filter (fun p => fee p=1)
  have mem (p : ℕ) (hp : p ∈ U) : p ∈ R := (mem_filter.mp (mem_filter.mp hp).1).1
  have mers := tail_bound U.card U H rfl hH (fun p hp => lo p (mem p hp))
    (fun p hp q hq pq => mersenne_gap (mem_filter.mp hp).2 (mem_filter.mp hq).2 pq)
  have hu : st.atoms.prod ≠ 0 := List.prod_ne_zero fun h => (r.atoms 0 h).ne_zero rfl
  have priced := priced_forest seven r.sub r.cap hu w hw _ mers (by
    intro p hp hn
    have pos : 0 < fee p := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
    have q := Nat.minFac_prime hn
    exact (B_anti (by omega : 2 ≤ H) (lo p (mem_filter.mp hp).1)).trans
      (bill_atom_le hw q (Nat.minFac_dvd _) pos.ne'))
  rw [bill_atoms w st.atoms r.atoms] at priced
  simpa [w,List.map_const',mul_comm,gain] using priced

theorem node_bounds {a : ℕ} {T R : Finset ℕ} {st : Node}
    (r : Represents a T R st) :
    st.D < st.N ∧ ∀ p ∈ R, (1+1/(p:ℚ)) < (st.N:ℚ)/st.D := by
  have seed : (1:ℚ) < 1+1/(2:ℚ)^a := by linarith [show (0:ℚ)<1/(2:ℚ)^a by positivity]
  have gain1 := gain_one R
  have gpos : 0 < gain R := by linarith
  have gt := mul_lt_mul_of_pos_right seed gpos
  rw [one_mul,r.mass] at gt
  have den : (0:ℚ) < st.D := by exact_mod_cast r.den
  refine ⟨?_,?_⟩
  · have h := (lt_div_iff₀ den).mp (gain1.trans_lt gt)
    rw [one_mul] at h
    exact_mod_cast h
  · intro p hp
    have eq := mul_prod_erase R (fun p : ℕ => (1+1/(p:ℚ))) hp
    have h1 := gain_one (R.erase p)
    change (1+1/(p:ℚ))*gain (R.erase p) = gain R at eq
    exact (le_mul_of_one_le_right (by positivity) h1).trans_lt (eq ▸ gt)

theorem lower_mem {a : ℕ} {T R : Finset ℕ} {st : Node}
    (seven : Seven a T) (r : Represents a T R st) (p : ℕ) (hp : p ∈ R) :
    lower st.N st.D st.start ≤ p := by
  obtain ⟨gt,all⟩ := node_bounds r
  have ppos := (seven.primes p (r.sub hp)).1.pos
  have h := all p hp
  have dpos : (0:ℚ)<st.D := by exact_mod_cast r.den
  have ppos' : (0:ℚ)<p := by exact_mod_cast ppos
  field_simp at h
  have hn : st.D < (st.N-st.D)*p := by
    have e : ((st.N-st.D:ℕ):ℚ) = st.N-st.D := Nat.cast_sub gt.le
    exact_mod_cast (by rw [e]; nlinarith only [h] : (st.D:ℚ) < (st.N-st.D:ℕ)*(p:ℚ))
  exact max_le (r.lo p hp) ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gt)).mpr (by simpa [mul_comm] using hn))

theorem cutoff_test {N D b : ℕ} (dpos : 0 < D) (ng : 0 < gap N D) :
    (2*(b:ℚ)+4)*((N:ℚ)/D) <
      ((cutoff N D b:ℚ)+1)*((N:ℚ)/D-(powerFloor+1:ℕ)/(powerFloor:ℚ)) := by
  have sp : 0 < powerFloor := pow_pos (by decide : 0<2) _
  have ng' : D*(powerFloor+1) ≤ N*powerFloor := by unfold gap at ng; omega
  have cut := Nat.lt_mul_div_succ (N*powerFloor*(2*b+4)) ng
  have h : N*powerFloor*(2*b+4) < (cutoff N D b+1)*gap N D := by
    refine cut.trans_le ?_
    rw [mul_comm]
    apply Nat.mul_le_mul_right
    dsimp [cutoff]; omega
  have h' : (N:ℚ)*powerFloor*(2*b+4) < (cutoff N D b+1:ℕ)*(gap N D:ℚ) := by exact_mod_cast h
  unfold gap at h'
  rw [Nat.cast_sub ng'] at h'
  push_cast at h'
  have dp : (D:ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
  have sp' : (powerFloor:ℚ) ≠ 0 := by exact_mod_cast sp.ne'
  field_simp
  push_cast
  nlinarith only [h']

theorem must_extend {a : ℕ} {T R : Finset ℕ} {st : Node} (ha : 262 ≤ a)
    (seven : Seven a T) (r : Represents a T R st) (ng : 0 < gap st.N st.D) :
    ∃ p ∈ R, p < cutoff st.N st.D st.atoms.length := by
  let H := cutoff st.N st.D st.atoms.length
  have H4 : 4 ≤ H := le_max_left _ _
  by_contra! none
  have co := coarse_forest seven r H4 none
  have sp : (0:ℚ) < (powerFloor:ℚ) := by exact_mod_cast (pow_pos (by decide : 0<2) 262)
  have se : 1+1/(2:ℚ)^a ≤ (powerFloor+1:ℕ)/(powerFloor:ℚ) := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have h' : (powerFloor:ℚ) = (2:ℚ)^262 := by simp only [powerFloor,Nat.cast_pow,Nat.cast_ofNat]
    rw [← h'] at hp
    have z := one_div_le_one_div_of_le sp hp
    push_cast
    rw [add_div,div_self sp.ne']
    linarith
  have nn := (node_bounds r).1
  have pp : (0:ℚ) < (st.N:ℚ)/st.D := by exact div_pos (by exact_mod_cast (r.den.trans nn)) (by exact_mod_cast r.den)
  have cmp := X1NextPrime.tail_below_target (b:=st.atoms.length) (H:=(H:ℚ)) (by exact_mod_cast H4)
    (show 0 ≤ (powerFloor+1:ℕ)/(powerFloor:ℚ) by positivity) pp (cutoff_test (b:=st.atoms.length) r.den ng)
  have le := mul_le_mul se co (zero_le_one.trans (gain_one R)) (by positivity)
  exact (r.mass ▸ le).not_gt cmp

end X1Seven

/-! Enumerating bounded divisors together with unused prime factors. -/
namespace X1Seven

structure Pick where
  d : ℕ
  rest : List ℕ
  key : ℕ
  deriving DecidableEq, Repr

def Pick.skip (a : ℕ) (v : Pick) : Pick := ⟨v.d,a::v.rest,v.key⟩
def Pick.take (a : ℕ) (v : Pick) : Pick := ⟨a*v.d,v.rest,a⟩

def picks : List ℕ → ℕ → List Pick
  | [], B => if B=0 then [] else [⟨1,[],1⟩]
  | a::as, B => if B=0 then [] else
      (picks as B).map (Pick.skip a) ++
      (if a ≤ B then (picks as (B/a)).map (Pick.take a) else [])

theorem picks_complete (as : List ℕ) (B d : ℕ) (pr : ∀ p ∈ as, p.Prime)
    (dvd : d ∣ as.prod) (le : d ≤ B) : ∃ v ∈ picks as B, v.d=d := by
  have hprod : as.prod ≠ 0 := List.prod_ne_zero (fun h => (pr 0 h).ne_zero rfl)
  have pos := Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero hprod)
  induction as generalizing B d with
  | nil =>
    have e : d=1 := Nat.eq_one_of_dvd_one dvd
    subst d
    exact ⟨⟨1,[],1⟩,by simp [picks,show B≠0 by omega],rfl⟩
  | cons a as ih =>
    have ha := pr a (List.mem_cons_self ..)
    have ps : ∀ p ∈ as, p.Prime := fun p hp => pr p (List.mem_cons_of_mem a hp)
    have ps' : as.prod ≠ 0 := List.prod_ne_zero (fun h => (ps 0 h).ne_zero rfl)
    have nz : B ≠ 0 := by omega
    rw [List.prod_cons] at dvd
    by_cases ad : a ∣ d
    · obtain ⟨j,rfl⟩ := ad
      have jp : j ≠ 0 := right_ne_zero_of_mul (Nat.ne_of_gt pos)
      have ab : a ≤ B := (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero jp)).trans le
      have jl : j ≤ B/a := (Nat.le_div_iff_mul_le ha.pos).mpr (by simpa [mul_comm] using le)
      obtain ⟨v,hv,ev⟩ := ih (B/a) j ps ((Nat.mul_dvd_mul_iff_left ha.pos).mp dvd) jl ps' (Nat.pos_of_ne_zero jp)
      refine ⟨v.take a,?_,by simp [Pick.take,ev]⟩
      simp only [picks,if_neg nz,if_pos ab,List.mem_append,List.mem_map]
      exact Or.inr ⟨v,hv,rfl⟩
    · have cop := (ha.coprime_iff_not_dvd.mpr ad).symm
      obtain ⟨v,hv,ev⟩ := ih B d ps (cop.dvd_of_dvd_mul_left dvd) le ps' pos
      refine ⟨v.skip a,?_,ev⟩
      simp only [picks,if_neg nz,List.mem_append,List.mem_map]
      exact Or.inl ⟨v,hv,rfl⟩

theorem picks_account (as : List ℕ) (B : ℕ) (v : Pick) (h : v ∈ picks as B)
    (pr : ∀ p ∈ as, p.Prime) :
    v.d*v.rest.prod=as.prod ∧ (∀ p ∈ v.rest, p ∈ as) ∧
      (v.d=1 ∨ v.key.Prime ∧ v.key ∣ v.d ∧ v.key ∈ as) := by
  induction as generalizing B v with
  | nil =>
    by_cases z : B=0
    · simp [picks,z] at h
    · simp only [picks,if_neg z,List.mem_singleton] at h
      subst v
      simp
  | cons a as ih =>
    by_cases z : B=0
    · simp [picks,z] at h
    · simp only [picks,if_neg z,List.mem_append,List.mem_map] at h
      have ps : ∀ p ∈ as, p.Prime := fun p hp => pr p (List.mem_cons_of_mem a hp)
      rcases h with ⟨w,hw,rfl⟩ | hh
      · obtain ⟨eq,sub,key⟩ := ih _ _ hw ps
        refine ⟨?_,?_,?_⟩
        · simp only [Pick.skip,List.prod_cons]
          rw [mul_left_comm,eq]
        · intro p hp
          simp only [Pick.skip,List.mem_cons] at hp ⊢
          exact hp.imp_right (sub p)
        · rcases key with e | ⟨key,hd,hm⟩
          · exact Or.inl e
          · exact Or.inr ⟨key,hd,List.mem_cons_of_mem _ hm⟩
      · split_ifs at hh with ab
        · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hh
          obtain ⟨eq,sub,_⟩ := ih _ _ hw ps
          refine ⟨?_,fun p hp => List.mem_cons_of_mem a (sub p hp),
            Or.inr ⟨pr a (by simp),dvd_mul_right _ _,by simp [Pick.take]⟩⟩
          simp only [Pick.take,List.prod_cons,mul_assoc,eq]
        · simp at hh

end X1Seven

/-! Untrusted hints for composite successors. Each rejection checks a proper divisor. -/

namespace X1Seven

def dispWord0 : Array ℕ := #[0x10013000000020007000500010002,0x90005002500000010000100100002,0x2400090019001f001200010010,0x18001d00020003000b000b0002000a,0x3000400f100100011005f00050000,0x300110006000e0008000600020010,0x5000a00020000002e000800250004,0x12000100060000001500380000002b,0x190003008d000000060028002f0001,0x1001b000000090021004200180045,0x130002000b001400170003000f0002,0x740000001e00260035000c000e,0x5000e000100150011000e003f0001,0x24000600030011000d001c00150007,0x4002d001b0008001b000600330000,0x60007000900d400000001000a0004,0x2001700040009005c000300090010,0x60009000100040022001500070024,0x30000000000090011003100020000,0xf000f000300260005000400070003,0x200000004001a0000000500020036,0x80039000200040041004600020011,0x500030000000e005f002e00110001,0x60008002f00010035000200020010,0x170004005f00190004000200000000,0x15000a000000020018001a00a5000c,0x100005006f000b004f0011000d0010,0x1b000c000300100008000000010008,0x600000006004f0000000600600007,0x800000000000a0006002f00130001,0x4000000430003000a002d00000017,0x10000000600070009000a00230000,0x110000000000050013000200020030,0xe00040010001200020000,0x30001c000400520004000700040000,0x18001e0001000000010001001a,0x2c00170003000b0003000a00020005,0x200010040000e0037002e001b0027,0x2d002a00140021003f002500080060,0x450003000f00040013004c00000032,0x2c0004001c00040008000200170002,0x20005001100030001000800130005,0x230008005900060015002e000c002e,0x2a0003000500070010000600000003,0x6000000010000001800020001000a,0x10001000200070015000800230005,0x8000800070001002f000000080017,0x2000030002000e003e0011,0x20005001c00010002002b00050008,0xb00460001000900020015000d0000,0x2b0000000f00090024000300000001,0x20001000600290042000200000002,0x3d0029000c0011003a000200250016,0x10025002600000026001200000000,0x13000000060019001f00c000020012,0x32001b000000050034008b004b0002,0x380000000300220006000100060075,0x7000000180000008f001000000065,0x700250004000f0015002800000000,0x3004a000c00200000001d00050004,0x8007d000100010004000500030007,0x750009000500090036003700140013,0x34000000050000005a0000]

def dispWord (i : ℕ) : ℕ := (#[dispWord0][i/64]?.getD #[])[i%64]?.getD 0

def factWord0 : Array ℕ := #[0xd9340002b3d0000000400000a70000217c0000fa3000000040000001,0x4000003b00006e9c0001145000183d400ca18f00000274000023b,0xd400000010000010c0004faf00000d5400000830000636400000ef,0x146c0000001000000040000049000054440003f3b0000011c0000001,0x4c09c000044f000003040013a8f0000227c0000001000000ec0088861,0x40000313000000040000001000000040000001000000f400004fd,0x7335400030550000627400144770000179c0000001000001fc0707e1f,0x584000003b0012301400b7aab000000040000377000000040000001,0x9a40000001000002d40000071000002240000001000000040000001,0x7b1c000000100000004000000100119d0400000010000013c00000ad,0x4000017f000003a400000010000229400000610000145c0000001,0x1ac00002650000000402de023000012c4000089f00080c54000a6e7,0x142400000350000037c000009d000000040000071000001fc0001aad,0x2fa40000679000043240000001000000040000001000002d400001c9,0x4000058f00729efc00000010005d7ac00000bf00000004000009d,0x8ec00002510000000400003d100000004000003500000c4c00009ef,0x400000e300000db40000001000001b4000036d000000040000161,0x179c0000139000001240001163000002cc00005cb000002b40000989,0x4000008b00000004000003d00027cec0000001000002540000001,0x400000350000031c000005900000004000003d000000040000347,0x13c0000751000007040001475000179a400000a3000000040000001,0x1158040039bbd000000040009c5f0000000400000010000000400056f3,0xf1c000050b0000013c00000010000014c0000001000000040000053,0x28c00000010000149c0001fbb00006cbc000004300003c940008909,0xeb4000003b00000004000028100000314000007100001c7c0000001,0x77c00003df0000038c0000001000ba9c4000009d000001840000001,0x400030670000000400001cd0000012400000e90000043400000e3,0x69a400000010001759c000004f0000000400009e3000000040000001,0x400000010000000400007570000011c00000010000865c00000c5,0xd40000001000005840000049000002740001af30001c9fc004a741,0x400001c90000483400000010001ee6c0000001000000040000001,0x41c000000100001b34000000100000004000014b000000040000053,0x400007450000046c00010c90000110c000009d000000040000001,0x1b400000f100340a3c00000350000000400001c900000a040000035,0x4000000100000004000004f000000d4000003d000033940000335,0x175400000010000011c000094f0000022400000010000449c000004f,0x1f240019dff000001640000239000000ec0000047000003bc0000269,0x2540000d85000005bc0000607000013f4000003d00000124000003b,0x4000000100020da40000001000000040000001000010940000001,0x40000001000007f400000010003801400028310000041c0000049,0x3ec00000d3000005d4000004f000000040000001000000ec0000001,0x54dc000c6a9000000d400000430000013c00000d300000a940077b09,0x40000001000809d4002e9270003a684000003b0000000400000e9,0x4adec0000089000000040000001000000ec0000001000004640000001,0x1fc00000e500005be40004a410000013c000003b0000012400120df,0xf400000010000424400000670000149c0000001000000040000001,0xec00000010000000400020a1000000d40000001000002d40000047,0x400000650012fe7400000890000010c00000010000a00c00000b5,0x4000009500000004000038f00000184000000100000004000003b,0x164000008b000000d400001a5000079240000001000014a4004d8d3,0x27400000010001225c0000001000047ec0001c4f000000d40000001,0x4000000100000004000016f00000004000183500002dbc000022d,0x73400002ef000004e40000001000000d400000ad000002240000001,0x45400000490000056c00047c3000089d400001510000037c0000001,0xa06c0000001000017ec00000c5000002fc000000101cfee8c0004289,0x4000288100000004000000100000494000015b0000025c0002975,0x4000000100000004000000100000004000000100000184000028d,0x40000511000000040000001000036140000001000117dc0000001,0x40000001000000040012a010000077c000000100000314000009d,0x704000000100000164000003b0000013c00000490000058400016d3,0x4000003b000000040000083000000040000001000000040000001,0x400000df0000000400000010000000400000010000010c0000001,0x4000004300000004001f8cd00002084000d55900000fc40000443,0x16304000169300000004000005300000004000022d0001bbec0000001]

def factWord1 : Array ℕ := #[0xd1c0000001000000f40000083000001240000e710000013c0001367,0x6e59400000710000025400001330000000400000350000011c0000001,0x1ae7c0000047000000f4000003b000001fc000009d0000019c0000001,0xe374000003b000000040000001000004cc000000100000d6c0000001,0x6dc0000043000003a40000035000000040000035000000040000001,0xae9400001af0000000400000fb00008f540000001000001840000a3d,0x400000490000000400000010000043c00000ef000003ec0000001,0x754c00013690000000400000a7000007dc0000001000000040002383,0x4000821500002f74000007f0000022c000000100001bdc00000df,0x400000010000000400082450002066c00019a30000cb44000061f,0x31c00000010002480c00000530000056c00000010000031c000006b,0x40000815000000040000089000000040000001000002d40000001,0x40000ffb0000029c0006803000000040000c5f000000040000151,0x14c0000001000000040001a21000000040000001000000040000001,0x4000201b00000004000000100000004000077900000724000024b,0x4000000100007eec00006a3000000040000067000003a400000e3,0x25c0000001000000ec00000010000000400000df000003040000065,0x1940000ac1000000040000001000001fc000003b000000040000035,0xea40000cbb0000019c00004450000000400000010000000400000a7,0x7ac000003b0000000400000590000034c0000001000002d40000001,0x1c496c00000010000000400000f100000004000003b0002719c0000001,0xf40000001000102c40000001000000040000001000000040005147,0x4000000100006dac0003d910000000400000470000000400001cf,0x1640000001000013840000647000006bc000007f0000f6440001003,0x400000350000000400000010000144400003d1000002b40000001,0x40000001000000040000269000006340000001000012c40000001,0xf235400016070000011c000003b000d43e4000285b000378640000001,0x40000001000004dc00000010000063400000010016ff640000001,0xf4000000100000194000010f0001734400000010000028c0000503,0x400000010000545c000000100000004000000100000ea4000006b,0x40000ffd00000004000003500001fdc00005ab000000040000265,0x46c00002770000031c0000509001891fc0000001000000040000001,0x10c00000010000000400000bf00000004000486d000000f40000001,0x79c000004f000002b4000000100000724000128f0000014c0000859,0x1ac00000010000194c0000175000000040002653000000040000001,0x454000025100000004000006100007c3c000006b00000a1c0000001,0x194000009d00000004000000100000dc400007bb000000040000047,0xec0361d530000000400000e900001dcc00013bb0000038c0002ecd,0x400009f700000ddc000000100002ee40000049000000040000001,0x9feec00587db0001136c000007100007114000624100001a8c0000047,0x19c00016bd0000000400000470000016400004b1000043c4000015d,0x40000b2d000006140000001000002cc00000010000025c001a2db,0x16400000010000000400002ab0000040400000010000013c0001a7b,0x188c00003ad00000004000000100000004000543b000001640000001,0x16040000001000000040001fb5000000040000001000000ec000016f,0x40023b8d000001840000001000000040000647000001fc00036cd,0x400000010000029c000011500000cac00000b3000000f4000003b,0x25c000000100000004000007f00001154000003b0000013c0000d79,0xdc40000001000000d40000001000aca9c0074a73000073e40000001,0x857c0000043000000040000001000009a4000006d000000f40018809,0x4000035900000004000009d00000b3c0000001000006940000001,0x1240000a57000000ec0023719000000040000043000045a40000409,0x59a40000001000028f4000029500000004000000100000cf4000004f,0xd4000004900001c24000004700001dcc000025f000017240000001,0x40000199000001c40000001000000040000089000000040000035,0x400000430000000400000e3000000ec000016f00000164000151f,0x400000010000000400000c50001b24400016bd0000d1b40000119,0x400001cd0000000400000010002962c00000a7000000040000ce3,0x7280c000007f0000014c000000100001354006033700000004000004f,0x400000df0000000400006cd000002b4000042d000002fc0000001,0x4540000001000000040015db70000000400004cd000000ec0000001,0x1616c0000001000090640000001000000f40000655000000040000001,0x1c4000098f0000012400001250000424c0000059000000040000001,0x4000000100575dd400009a9000000040002fcf0000fe440000001]

def factWord2 : Array ℕ := #[0xec0000599000002540000001000000040000001000000040000061,0x4000051b000001c400012fd000008240000001000002540000305,0x40000001000000040000d81000009a40000001000000040000a49,0x4000000100000004000016700017f1400007cf0000014c0000049,0x254000000100000a840006be1000000040000001000000040000001,0x631c00000c100002a4c0003b7100006d1c0000001000004640000001,0xec00000010000000400001a5000000040002c5700000d540000f0b,0xd8d400000650000109400000010000046c00003cb000000040000001,0x4000004700000004001f5cd000003ec0000089000000040000001,0x4000094d00000004000003b0000000400000010000028c000003d,0x40004f6d0000011c00000010000011c00000650000020c0000065,0x14c0004115000012c40000001000001c40000059000003040000001,0x400000e30000000400000010000034c00008ad0000000400000c7,0xb284c000000100000b5c00321070000022400000010000217c0000001,0x4000008b0000000400003d10001795c00033ad0000000400000bf,0x4007da4f0004b36400004c10000000400000010000000400003c7,0x46400000b50005218c00000010000013c0000035000290840000061,0x40003ad5000000d4000041b00000004000000100000004000003d,0x32e64000000100002014000004700000004000210d000001240000001,0xd54000000100008774000016f000009ac00000010000011c00001bb,0x4000016f000004e4000058100000004000007100042a3c0000001,0x1fc00054a9000003040000001000000ec0000001000052f40000259,0x400003a90000014c0000001000020fc00000f100000004000013d,0xeb40089c870000069400000c50000000400006c50000019c0000001,0x4001e71500004634000037700000464000021d000007f400004a9,0x1b400001a300000004000232f0000000400000010000011c000399b,0x10c00000010000000400000010000018400000e3000865940000065,0x4000107b0000025c000000100034084000000100002cfc00000c5,0x4000032b00000be40000209000002fc00000010000000400039cd,0x40000001000002cc0000043000000f40000001000000040000001,0x400000010002861c0000001000000040000067000000ec0000065,0x400000010000000400000010056de140000e5d000002540000001,0x1888400001a3000000040000001000020cc0000185000000040000047,0x1b4000003d00000004000003d000003940000001000024740000977,0x32cc0000061000000f400000490000000400000590000046400001c1,0x4000016f0000025c0006fbf000004f400000010000e0d40000001,0x48a3400000010000000400000430000019c000000100002aa40000047,0x400004cd00000434000003b00001fb400000ad00002c54000062f,0x14c00000010000069400000010000668c00002a500001a0c0000001,0x4000016100000004000000100000464000003d0000000400000e9,0x2f59c000013d0000068c0000869000000040000035000005740000071,0x4000f2bf0000000400000830000010c0000c5f000000040000001,0x82c000000100022424000030500056aac000000100000cac0000001,0x40000ce500001024000000100000cec000008b000000040000001,0x1c400000010000301c0006d270000056c001f523000000040000001,0x4000166f00000004000026b0000000400000010000000400003c7,0x40000eb70000000400000010000106c00000010000012400001fd,0x4000009d00000004000229f0000000400003010002c6e40000001,0x131cc0000001000000ec00000010000011c0000e17000000d40004e17,0x527c000368b000000040000001000004340000001000000040000001,0xf40000049000008e400000010000000400001bb0000068c0000001,0x10c00000c1002f00d4002672b00000be400001e70000041c0000001,0x1fc00001a30001247c000023b000003bc00021850000b80c0000001,0xa9400064c1000005d400000010000012400001cd0000000400004fd,0x400000010000000400349970000019c00000010000052c000003b,0x40000089000020fc00000df0000000400016bd0000181c0000001,0x70400004930000046c000181d000004e40000001000000040000001,0x4000000100002294000008b0000022c0000101000000d40000001,0x1c400000470000010c00000e30000013c0000049000000040000053,0x400001fd0000056c0000001000182fc0005c4b000032e40000089,0x241400007d300000004000047f0000000400000b5000001240081775,0x400000010001e1b400000e5000000040000061000000f4000b4e5,0x400001eb0000045400001190000066400001a5000001b40010489,0x40004429000055940000239000000040000133000000f40000001]

def factWord3 : Array ℕ := #[0x4000041b0000000400001bb003965240000071000003bc0000001,0x400001e700000004000044f00000184000009500000434000dbaf,0x400000df0000073c0000001000000f4001068d0004256c0000001,0x40000053000551bc000003b000908740000241000000f400030df,0xbbc000c7e1000001ac0000001000000d40000001000002cc0000001,0x43c00000010000bf3c000224b000000040000b15000000040000001,0x4000004f00000004000357b0000016400002e30000014c0000043,0x4000017b000000040000049000000040000001000002740000001,0x400000010000000400000010000131c000015100007eec0000001,0x709c000006b000000040000097000001640000001000087c40000359,0x4922c00003710000022c00009230000173c0029f710000019c0000001,0x13c00000010000000400000010000940400000650000000400007cf,0x448340002d4900000004000368f000000d400000010000000400001f3,0x14c00003a10000034c0000089000001c4000000100008cbc0000035,0x2b400000010000000400000010000022400001250000010c0000001,0x40000047000002b400000430000049400001f7000030440000001,0x40000043000000040021c6d000004340000001000000040001625,0x4000004700000994000003d0000014c000010f00002ad40000067,0x4bcc4000357d000000f4000156b00000184001b3dd000000040000377,0x1e4940007d59000001ac000005900000004000004f000023a40000001,0x4000000100000004000000100000004000000100003a3c0000001,0x3c086c00000010000000400013c3000000ec00007cf000004340000001,0x5d49c0000001000000d40000e3b000000040000001000000f40000001,0x77c0000001000000040001039000012040000089000000040000001,0x66d4000004f0000011c0000001000050ec00002c50000019c0000001,0x4000007f00000bd4000000100000004000003d000003040048293,0x19340014c110000019c0000035000000ec0000001000000040000001,0x7240000923000000040000001000002540000035000010b40000001,0x40000a99000000040000001000000040000001000003ec0000001,0x13c000007f0000000400000010000041c00000970000565c000047f,0x400000010000000400000350000000400006d900000dc4000011b,0x1840063ce30000046c000011b0000072400000010000188c0000971,0x400022ed0000392c00110e3000006dc0000001000004e40000001,0x40000aed0000022c0000053000000ec0000001000003a40000139,0x1fc00002d7000021640000c730000014c000004f00000004000871f,0x2b404dfb33000005bc000003b00000004000014b0000037c00083ed,0x22c000004900000004000000100029a4c00000530000f4640000761,0x25400005fb0000000400001070000022400000a30000469c0000001,0x3c940000295000001ac00006bb000000040008843000000040000083,0x494000003b0001a7dc0000001000b083c0085bef00002a2c000008b,0x2554000004f000000040000115000000040000001000002540000001,0x4000000100007e440000001000000040000001000034f40002fe7,0x3bc00000530000010c00002cf0000010c00001cd000000040000329,0x400000010000232c00000010000619c00000010000074c0000001,0xbe40037867000000040001945000000040000001000000040000001,0xd6c00000b30000019400000b30000073c000004f00051e740000ec3,0xb8c00000010000019c0000043000000040000455000007dc0000001,0x400000530000000400003d10000000400000c100004db40001a03,0x400004070000010c0000101000016b40001d7b000000040000001,0x1c400000c700000004000295d000000040000001000068140000047,0x2fc00001a50000000400000a70000027400002c5000000040000001,0xe5c0000001000000040000001000001ac0000001000000040000097,0x400004a3000000ec00000010000000400000f1000000d40000049,0x403e1c770000000400000010000000400000010000010c0000001,0x40000397000000040001a5100000004000000100000004000008b,0x230c0000001000002cc000006100000004000010f00000a9400001af,0x40000097000000ec0000061000000040000bb9000001c4000166f,0xe5040025f6d00003724000015d000000ec00002dd000000d40000089,0x254000003d00000004000000100002924000009d00002aac0000001,0x4000000100000124000006b00006dac00000f10000155c0000001,0x10c00334cf000002d400002cf000031b40000001000002b40000175,0x37c00005290002770c000fd55000000d4000003d000000040000001,0x400008e1000042bc00004e1000000f40000259000000f40000001,0x400002b3000323e4000000100000164000016700001cdc000006b]

def factWord4 : Array ℕ := #[0x4000004900003eec00003970000000400000670000012400000d3,0x11c000031d000000040000001000001240000001000000d40000af1,0x40000047000000040000133000000ec0000001000000040000001,0x3683c00003cb00000004000007100007154000008300000cd40000001,0x348d400003c70000000400001850000010c0000001000000040001915,0x400026650000000400000350000d3c400000ad00001f340000001,0x169c00000010000000400000010000188c0000001000013ac0002a6b,0x47d40000b3f0000589400000010002a44c0000233000012040000001,0x1f0c0000001000008b400000010000000400000010000000400001f3,0x88c00000010000010c0001d0900000004001e0f1000000040002335,0x13c000000100000004000000100000a1c0001073000000040000001,0x4000743900003964000007f000047bc00001a30000082c0000043,0x109400dc8bf000000d400000e30000000400002e3000000040000377,0x4000006500000ee400000010000000400000010000014c0000001,0x4000d387003eaeec0000001000000d4000016f000011140000001,0x4000008900000004000000100000004000003b0000014c0000001,0x14c0000001000085cc000006b0000000400000b5000000040000001,0x18400001a5000000040000001000003040000001000002740054e53,0x400000010000000400000010000088c000006b00009994000007f,0x2b9c4000000100005114000000100000004000006100000004000010f,0x19c00000010000112400000010000000400011a5000000040000047,0x4000004f0000031c0000001000000040000053000000040000095,0x560c0000001000006c4000004f00000004000a76500046b9400000e9,0x400000010000000400000010000ccac0000f5b00000d7c0000001,0x400000010000025400000010000000400001190000014c0001393,0x1b40000059000000d40005d13000173b40000001000000040000001,0xf40000b5700010f3c0000001000002240000067000000ec008ba45,0x40001727000000040000001000002fc00000b50001ec5c0000001,0x2104000007100000bbc0036c2b000000040000647000000040000001,0x7a84000003500000004000011b000004cc0000c25000000040000d79,0x10c000007f00000124000000100000004000016f00000194000003b,0x56c0000001000007f40000c5b0000010c0000001000000040000001,0xd4000003b000003940000001000001c400000010000020c0000061,0x6ec00000010000039400008150000ea1c000004f000008740000001,0x40000035000003c40000001000005d40015d1b000000040000001,0xdb40000047000004f400000010000022c0000001000002cc0056da9,0x1240000001003a379c000007100056a4400d941100000db40000071,0x2cc00000010000011c0000059000000040000001000003ec0000001,0x8ec0000001000000040000001000001c4000000100000634000175d,0x40000001000076dc000011b00001c24000004f0000000400002ab,0x268c0000b890000029c0000001000002240000001000000f400013f9,0x25a7400173ff000000040000b03000000d4000005300000c4c0011135,0x4000004f000000040000101000076dc000040f00000004000003d,0x40000001000017540000001000004640000407000000040000f59,0xd4000000100000004000003d0000000400000010000034c0000065,0x400014e7000002240001f9d000000040000001000006640008d9b,0x6d54000010f000000040000001000001fc000000100000004000144d,0x13c0002773000000040000065000000040000001000000040000125,0x400000b50000cab400000010000000400000010000371c0000001,0x3b6c00000010000000400001c9000097e4000b813000000040000683,0xcf40001e89000000f40000001000000040000001000000040004db1,0x194000092f00000be4000f8d1000000040000001000001840000001,0x73c0000001000000040000083000000040000053000000f40006965,0x40042ab10000022400005950000000400003a90003590c0000a8b,0x400000a300001ed400000490002a1f400004090000000400039e5,0xd34c00000010000028c000003d00026edc000003b0000000400001df,0x10fc0000001000014bc000501d000000f40000b93000000040000001,0xb32c0000001000a1d5c00000010b89b3140020b5b000000040000001,0x673c00000010000000400000c1000003ec0000001000005ec00000a7,0x4000023b00000004000004f0000227c0000001000000d400001c9,0x40000841000000040000283000096340000001000025340000905,0x5a4c000006b0000ed64000008b000001ac000004900004f7c0000067,0x2cc00017f30000037c000000100000b7400000610000010c0000251,0x2fc0002c87000000f4000003b0004d884000000100000004000006b]

def factWord5 : Array ℕ := #[0x4000007f00025c5400000650000025400005d10000010c00001e7,0x31dfc000028100000d6c000004f000274540000059000000040000001,0x23d2c0001169000000040000001000000040000001000001640000001,0x40000001000000040000001000000040000001000694cc0000527,0x40003a1300001b34000004900000004000003b000000040000aab,0x1ac0000071000cd81400000010010ed4c0000001000030940000061,0x110c000004f000000040000059000000040000277000000040000065,0x400361b70000000400000010000000400000010001394c0000001,0xd4000000100005af40001a93000803840000001000000040000071,0x116bc00007510000000400010250000110c00000010000022c0000035,0x4000000100000004000000100003c2c0000001000000040000355,0x4000000100065a5c00025f70000000400000ad000000040000001,0x400000010000029c0006fe30024f094000006d000000040000001,0x400006a300050f24000004700002f74000023b00000194000003d,0x19c00013eb000000040000053000031b400004d5000003c40000001,0x3c400072d9000022fc00001df0000092c0000001000000040000371,0x25c00000010000261400000ad00002c0c000000100003c5c0000001,0x304000006b0000000400000010000000400000530000128c0000001,0x12400000650004c994000038f0000000400002510000000400000df,0x4000003d000000040000001000004cc00000010000000400005ad,0x22c00005ad0000043c00000010000000400000010000000400002c5,0xb32c000026b0000000400000010000000400001a500000004002116d,0x400001af0001b694000049d000007040000001000273c40000001,0x61fc0024209000004040000001000030940000043000000040000001,0x400036d10000216400000010000000400000010000022c0000115,0x400001190000000400000e90000236c00000010000029c0000167,0xcf4000000100000644000000100000004000d9eb000000040000001,0xec0000001000002fc00000ad0000000400000a7000007ac0000001,0x1f340000be100000004000004f000034f40000001000353740000001,0x400000010012afdc0000001000000040000035000000040000049,0x3d1fc000004f00000004000030100000004000000100000cac0000001,0x2d4000017f0000019c00000bf000002b40000185000000040000935,0x6bc000142f000000f4000066500000004000006d000000040000001,0x8740000001000007dc000000100000464000000100000aac0000001,0x2a4c000000100000a4c000007f0000029c000064d000000040000347,0x40000001000004dc0000001000000040000199000006640000001,0x274000000100000004000014b000000040000001000000040004a7d,0x400009ad0000000400006bb000000f400000590000163c0000001,0xf40000b230000000400004550000052c00029ab000003040000001,0xf400000010000000400000e9000002b400000010001b85c000003d,0x3a0c40000001000030c4000003d00b85cac000030500007c3c00000b5,0x4000000100001384000006d0000000400000430000025c0000097,0x400000670000000400001b700000004000000100000584000009d,0x46a4400000b5000000d4000022d0000338c00001250000000400000c1,0x31c0000059000000040000001000012740000001000000040000001,0x4004dbc700000ee400000010000000400035a100001b7c0000001,0x400000830000025400000470000f50c000121d000002cc0000001,0x375400000430000192400000a3000000f4000009d000046ac000003d,0x400083530000000400000010000041c00009fd000001c40019117,0x400000bf00000004000022d0000000400000530000466c0000097,0x29c00000010000278c0001345000000d4000004900000004000013d,0xec000006d000009640006d61000081dc0000047000000040000001,0xec0000001000000040000001000020a400000830000309400001fd,0xcde4000000100006944000000100000164004d3a1000000040000035,0x4000004f0000014c00000490000027400000010000011c000006b,0x40000053000000040000cf10001010c00000010000018400000e5,0x4000006b00000004000271700000004000000100002f2c0000065,0x1fc4c00000010000013c0000851000000040000001000012040000001,0x3040000095000000ec00029ed00000b1400000010000073c000092f,0x25c00000010000e4bc000000100000eb40001591000000040002f51,0x400000a70000016400014b7000000040000035000000d40000001,0x1d54053883b000002fc00000010000014c000f319000033c40000755,0x43c00000470000013c00001cf000017cc0000061000025c40009e17,0x11c00001330000000400000a700012f8c000000100000004000025f]

def factWord6 : Array ℕ := #[0x1940000001000000d40000001000032ec0000067000000040003419,0x400001cf000005ec000010f000000f400000b3000002240055481,0x400000970000253c00042c5000001b40000167000000040003ae5,0x10fc00000010000041c0000001000001c400008f50000102400001f7,0x400000010000056c000010d000000040002f81000000040000001,0x4000000100000a94000e801000000040001b47000000040000565,0x11c00000590000016400004cf000005bc00000f1000048ac0018311,0x4001da9d0000019c00000470003ec6c00000e90000110c0002353,0x19c00000bf0000144400000010000000400000950000392c0000067,0x4000006d00038bcc00000710000000400000e300000004000065b,0x20d0400000010000000400000010000aa74000000100004dec00000b5,0x400000590000000400000010000029c00007c30000056c00003b3,0x25240000469000000d4000008300000cdc0000755000000040000049,0x400000012722b1c400000010000000400000650000000400000a7,0x38c000000100002cb400000010000000400001e70000df7c00014d5,0x40000119000000d4000000100057ba4000042700002f740000001,0x464000000100000004000000100000fc40000001000000040000001,0x173c000000100000ca400000bf001b0acc0000001000000040000199,0x40000287000000040000061000013f4000000100001db40000065,0x746ac40000001000015940000001000009dc0000001000020a40000001,0x40000001000fef3c00000610000000400021dd00005b9400136c7,0x2b184000224b000006c400000010000451c001c91f00000b140000ed1,0x1324c00000c50000063400001af00002c8c00003a1000001c40000001,0x1fc00000d30000000400002e700003a1c0000755000020cc00365c3,0x4000003500008e3c0000001000000040000095000003ec0000001,0x2540000ddb00000004000003500002e6400037f7000000040000071,0x4f4000000100003b4400005c90000000400000010000000400000ad,0x400000fb00000004000005900001ae400016bd0000196c00000ef,0x400000010000cfc4000000100000004000368b0000011c0000001,0x2470400000010000037c000003b00008ca400010910005bb1400018c1,0x1b400759b900000004000000100000004000003d00000d540000001,0x184000003d000002540000c73000005fc0000097000000040000047,0x3be40000043000000ec00007270000010c000cfcd000000040000223,0x11c00000e5000187340000001000000040001381000000040000373,0x40000001000000d40000b1b000022fc000021d000004dc00001a5,0xf400005fb0000000400000010000142c0000001000000040000001,0x40005bc90000000400009f5000000040000001000006140023d91,0x40000047000000040000761000000040000001000000040000035,0x4000000100000004000085f00000164000000100001ed40000001,0x494c0000001000525ec0000053000000040000b11000563840027851,0x4000000100000274000004f0000031c0000065000000040001693,0x25ac00000530000000400000430000022c00000350000d0dc0000557,0x1240001723000002cc0000001000007dc0000611000000040000035,0x400002590000000400000430000169c0000001000000f40000047,0x400001150013ae6c000003b0000000400000010000019c0000001,0x28c0000d4f000000040000239000000040000001000000040000001,0x400002bd00000634000023900000004000007f000002fc0000001,0xa34002719f0000041c00000010000000400000010000019c000127d,0x1fc000000100000004000006d00000004000006100000004008e4e7,0x40000239000001840000001000000040000001000000f4000c9cb,0x4000006b0000040400000010000451c0000001000001240000001,0x6f5c0000355000027dc000000100001b4c00003b9000089cc0000089,0x400000010006af8400000010012c544000a1b7000002740000d03,0x34fc00000830000000400000f10000000400240cd000000040000001,0x3140001855000003c4000006d000000040000059000000040000001,0x10c000179b00000004000366b0000010c00000f10000128c000006d,0x40000001004bf83c00008ef000000f400000470000000400001b7,0x400000ad0000025400000010002133400000010000ee240000277,0x45400000b500000004000005900000004008ef4f0000011c0000043,0x400000ad000002240061f0900000164000071f000017ec0000191,0xf4000007f00000004000000100001424000031d00000004000024b,0x10c00000fb000001ac000007f000027bc00000590000e3840000001,0x4000006d0000014c0929ae5003c56bc00000710000000400000c7,0x1ac0000ed500000004000008900001c4c000000100000004000008b]

def factWord7 : Array ℕ := #[0xf40001733000002540000137000002fc0000115000000040018ead,0x400000010000020c0000001000009ac0000065000000040000001,0xee4000017b000000040000001000009dc00000bf0000020c000003b,0x184000000100020b1c00005770000013c00000010000000400053e9,0xa17400000010000010c000007f00000724003bb43000009dc0000001,0x274000000100000004000008b0000061400000430000043c0000101,0x16040000ad9000000040000001000001ac000031d00002cfc00001d3,0x40000053000000040000001000000040000001000146840000001,0x4f5400183f500000fd40000047000000040000001000009a40000ef9,0x40000001000000d400000df00003e8c000000100000a0c0000001,0x19c0000047000000f400000010000074c0009e51000000040000001,0x40000001000001fc0000001000000040000001000000040000065,0x131c000004f000007f40000001000000ec00000010000109c0000049,0x40000001000576bc00003a900000ee400000490000027400335e1,0x400005a70000ba1400173d5000052840000001000003ec0001e01,0x400000530000000400000010000000400216230000000400004c7,0x12740000001000018f40000001000000040033c01000000040000001,0x2540009f2300000004000000100000004000019100000004000003d,0x128c00006a30000013c0000053000000040006fd30000020c00000df,0x13c00001b700000004000e329000000040000001000001fc0000151,0x2d4000006d00000004000026b000000040000001000000040000001,0x20540000265000000040000001000000040000001000000d40000001,0x194000000100013eec00035bd00000ddc002782f00000004000006d,0x1285b400000010000000400000010000000400000010000056c0000035,0x4000051b00001424000015d0000000400000c1000001640000001,0x2efe40000d6900000004000000100000004000127d0003a45c000ff9d,0x1840000001000001fc00000010000000400000010000379c0000001,0x400000b30000000400000010000013c00224a1000000d40000001,0x5d40000053000000040000035000000040000053000005840000445,0x400017230000019400000c70000353c0000b29000002cc0000001,0x4000006d000000040001a030000000400000010000010c000003d,0x6943c00001070000000400000710000013c0000001000000040000067,0xec00001670000236c000008b00000004000000100000d1c0000067,0x40000001000000040000001001055240000001000000040004253,0x143d74000033b000000040003e0500009ebc001b679000000040000001,0x68c00000010000b204000003b00012c4c000000100000004001a951,0x40000001000003040000061000000040000277000000040000af3,0x400000010000000400000010000000400000010000167c000004f,0x2624000122b00000004000040700000bd400000010000010c0000001,0xf40000001000001c400000df0003f67c000035f000000040000001,0xb8fc00000010000a444000045d0000000400000530000237400000ef,0x11c00000710000025400000a70000185c000033b000007dc0000001,0x15740002e3f000000040000047000000040000001000000040000001,0x400000010000000400000590000ddfc0000281000000040000001,0x37c000045500001db40000001000001c400001fd0000000400000d3,0x4000000100005284000000100002bc400000c1000000040000565,0x99a9c00000350008f35c00000590000407c000000100002cb40000a67,0x400002810000000400000010000046400000a7000005ec000101f,0xa9400004bd00000f7c00000fb00000004000025f000000f40000001,0x394000000100000004000003b00000004000715f00001b340000f6b,0x4001c051000000040000001000000040002231000000040000001,0xea40000001000001b4000003b00000004000004f000017240000aab,0x4000015d00001de40000001000000f400000010000106c00000b5,0x34d540000035000000ec00000010000000400055510000013c0000001,0x224000003b0000000400000010000046c000044300000004000008b,0x8240000001000000f400000010000000400000010000010c0000001,0x4000015b00000164000008900000124000010d0000110c0000001,0x623c00006bb0001775c00015d70031231400000c100002a4c00000c7,0x400000010000118c000220f0000013c0000059000000040000001,0xec00000470000022c00032170000191c000040f0000131c0000001,0x400000010000014c000cd93000000f400000890000c52c000009d,0x40001a2f00006dcc000003b000008ec0001237000000040000001,0xacc0037dfb00000004000000100000004000142f000002740000115,0x2cc000004900000acc00000010000022c0000001000000040000001]

def factWord8 : Array ℕ := #[0x164000041b0000115400001eb000003140012afd000000040000059,0x79c000004900000004001a5690000000400000010000118c00038a7,0x40011d6500000004000c1030000000400000010002348c00000e5,0x400000970000013c00000c1000001b400000010000088c0004e4f,0x400000010000025c00000010000010c0000133000000040000001,0x40000001000139e400053b90000025c00000b5000000040000049,0x7ac000997d000000040000083000004cc0000043000000040000119,0xd400000010000011c000004900000004000067900000004000003d,0x4000005900000e840008021000000ec00000470000000400020e7,0x400001d300002b9400199bb000001640000049000002540000047,0x40000001002af7b400002410000000400062090000000400076df,0x10b40000035000008cc000007f0000010c0000595000003a4000006b,0x4000000100006344000005300001f840000001000000040000001,0x1c4018656b00000af40000047000000d400000010000013c0000137,0x79c000000100002144000003b000003bc002f35d00000004000e95f,0x400004e10000124c00000f100007324000003500000004000177b,0xf4003626f00000fc4000022d0000012400006df0000000400002ef,0x4000085900003e9c00000010037aad400005290003076c0000001,0x4000000100001bc40000001000000040000fb50000000400000d3,0xa5a840000c41000000040000001000007ac0007b8b000002540000001,0x4000033d000009ac0000001000003ec0000eed000000040000001,0x400035710000019400004fd000050840000001000000040000001,0x4001248700003ac400000e900000464000023300000004000474b,0x30440000001000000ec0003e0f000007ac00ae737000042bc0000047,0xd400000010000046400002950000421c000008b0000043c0000623,0x3ec000375d0000019c0000059000000040000059000000040000463,0x400025070017338c000958f000000f400000a3000000040000001,0x400000010000000400002ab000003940000199000014440000047,0xec000023b00007bdc000008300000004000007f000000040000b29,0x2545c01136210000d7bc0006fe9000006940000095000000040000001,0x4000003b0000014c0000001000000040000059000000040000001,0x400043690000249400001a30000000400001190000eaa40000001,0x4000015100000194000000100001d4400000f10000013c0000067,0x27400074390000131c00000010000000400006f1000001b40015a5b,0x4000040900002cb4000000100000454000079d0000000400000b5,0x1ac001437b000001840000065000059d400000010000cfac0000251,0x1240000001000001ac0000001000001c40000047000001c4000a625,0x4000000100000004000539f000006bc000004f00002bc40000233,0xf7c0000001000000040000301000000040000071000040f40001a51,0x400000010000013c00002c5000000d40000869000000040000067,0x14c00000530000034c000025f0000000400000610000095c0000047,0x4000024b000001840000001000000040000043000000040000065,0x3940000bb7000002240000001000006ec000003d0000000400004c1,0xd40000107000002740019ad5000001fc0000347000000040000035,0xa9400000b300000004000014b0000000400000e3000000040000001,0x400000d30000000400000010000000400000c70000257c0000455,0x40000035000000040000001000000040002fc30000000400001b1,0xa14400000b3000007ac000003d0000155c00000c1000008740000001,0x87400000470000000400006b9000000040008fb7000000040000001,0x75a4000003d0000013c000003d0000000400001b1000000040000001,0xbf0c0000001000000040000337000000040000001000001c40000001,0x400000490000e4bc00000c7000000ec0004fff000000040000001,0x253400000a70000583c000003d00000b140000001000015740000239,0x4afc00000010000018400018d9000711bc0000001000036dc0000c41,0x400000b30000000400000fb00015a240000001000000040000001,0x161cc000035b0000052c00000530000000400012cd0000000400000a3,0x400034810011dcd40000001000000040001e070000030400004ff,0x3fa540003533002df79c005cb8b000002d40000001000008ec0000001,0x40000001000000040007dcb0000371c00000470000758c0000001,0x175400000010083b234000022300000004000006d0000142c0000001,0x4e040000001000002b400000010000056c000006b000000040e3a72b,0x4cc000060d000005440000001000002540000001000000040000257,0x39400000430000046c000006b000062e4000de7d000000040000001,0x400000010000014c0000001000000040000061000000040000001]

def factWord9 : Array ℕ := #[0x4000006b0000020c000258d0000000400006c5000016cc0000001,0x40000001000d9fac00000bf0001d41c000006d000000040000001,0x4003f625000000040000053000381c4000000100000d1c0000647,0x252400005ab0000018400000b50000000400034130000000400003cb,0x40000001000000f400000010000000400000010000b1640000089,0x5ec000003d000000040000977000002d4000011b0002255c0000067,0x7f40000043000000ec0004c2d00001b640000001000000040000001,0x14c0000001000022fc00000010000011c0000001026e8a540000001,0x13ac0001f4900000004000015100000004000006100025b940000e57,0x3ec00000010000000400000350000000400065fb0000019c0000e6b,0x5fad4000000100000004000006100002e240000001000000040000001,0x400000010000031400000010000000400000d300000ddc0000001,0x22c00000890000043c0000001000003bc000a8550000019c0000001,0x34ac00002ef0000000400023f30000011c00001c10000000400001c1,0x400000010000072400000010004e8fc00000010000010c000023b,0x9040000001000043cc000003b0000000400003cb0000028c0000649,0x16fac00000010000000400000010000000400000470000000400059ff,0x4cc00000010000000400000df000001b40000001000003ec000036d,0x1454000003b00000004000003d0000000400000950000000400000a7,0xd400002570000164c000000100001d840000001000002240000001,0x400004630000030400000010000000400000010000088c00000b5,0x400002e700000004000000100000434000006500001b140000611,0x704000028d000001fc0000001000000040000251000000040003a4b,0x4000c5d7000000ec00000010000000400000470000000400000fb,0x31c00000010000046c0000001000000040000095000001b40000035,0x4000000100000004000037700007e64000006b00005f2c000006d,0x400000010000041c0009a4f000000040000fef000000040000001,0x8d30400000010002f73400069df0000010c00000010000011c0000001,0x21c400002090000034c0000001000002b40000223000029bc0000043,0x4000007100000d6c00000a700000004000000100002e2400006a3,0x40003445000000d400000010000025c00000350000072400000fb,0x40000a310000013c000003b00028abc00000350002e9fc0000097,0x4000015b00000004002358b00000004000139f000003ec0000001,0x28c0004d6b000002740000035000caba400001fd00003e840000c2f,0x4000005300001f840000001000033ec0000001000000ec0000001,0x394000000100000b1400003a9000000040000047024373b40000001,0x40008a79000000f400000c100000004004fa030000029c000003d,0xf400005cb000029ec00004a3000000040000001000000040000001,0x149cc00009ef0000040400027a70000a36c00000010000361c0001b55,0x400000010000000400000350000172c00000010000020c000125f,0x2cfc0000071000003c40000001000004040002b3f000000040002b97,0x32740000095000001fc0000001000000ec0000233000000040000359,0x11c00000010000652400000010000000400000f100008eb40000001,0x5d400122350000460c000022d00000004000015d002115dc0000001,0x28c00067e50031415c0000065000002cc0000577000000040000001,0x4000079d00000004000003b000000040005f95000047140000001,0x40000b6f000000d400000c7000001c40000001000000040000001,0x40000001000013340000001000023a40000001000004e40000001,0x4bd0000131c0000061000001fc000000100029eac000015b]

def factWord (i : ℕ) : ℕ := (#[factWord0,factWord1,factWord2,factWord3,factWord4,factWord5,factWord6,factWord7,factWord8,factWord9][i/64]?.getD #[])[i%64]?.getD 0

def hintFactor (p : ℕ) : ℕ :=
  let h := p%503
  let t := (dispWord (h/8) >>> (16*(h%8))) % 65536
  let i := (p/503 + t*(1+p/2514497%65521))%4999
  (factWord (i/8) >>> (30*(i%8)))%1073741824

def passesHint (p : ℕ) : Bool :=
  let d := hintFactor p
  !(1 < d && d < p && p%d == 0)

theorem passesHint_prime {p : ℕ} (hp : p.Prime) : passesHint p = true := by
  simp only [passesHint,Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,
    beq_eq_false_iff_ne]
  intro ⟨h1,h2⟩ eq
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eq) with h | h <;> omega


end X1Seven

/-! One-sided compositeness tests for candidate successors. -/
namespace X1Seven

def binaryPow (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1%q
  | f+1, x, e =>
    if e=0 then 1%q else
      let r := binaryPow q f (x*x%q) (e/2)
      if e%2=0 then r else r*x%q

theorem binaryPow_eq (q f x e : ℕ) (lt : e < 2^f) :
    binaryPow q f x e = x^e % q := by
  induction f generalizing x e with
  | zero =>
    have : e=0 := by simpa using lt
    simp [this,binaryPow]
  | succ f ih =>
    by_cases h : e=0
    · simp [h,binaryPow]
    rw [pow_succ] at lt
    have hh : e/2 < 2^f := by omega
    simp only [binaryPow,if_neg h,ih _ _ hh,← Nat.pow_mod,← sq,← pow_mul]
    split_ifs with even
    · rw [show 2*(e/2)=e by omega]
    · have ep : e=2*(e/2)+1 := by omega
      conv_rhs => rw [ep,pow_succ]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

def fermatPass (b p : ℕ) : Bool :=
  if p ≤ b then true else binaryPow p ((p-1).log2+1) b (p-1) == 1

theorem fermatPass_prime (hp : p.Prime) (hb : 0 < b) : fermatPass b p = true := by
  unfold fermatPass
  split_ifs with h
  · rfl
  have hb' : b < p := by omega
  have cp : b.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun d => (Nat.le_of_dvd hb d).not_gt hb')).symm
  rw [binaryPow_eq _ _ _ _ Nat.lt_log2_self]
  have he := Nat.pow_totient_mod_eq_one hp.one_lt cp
  simpa [Nat.totient_prime hp,he] using congrArg (fun n : ℕ => n == 1) he

def smallTests : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47]

def plausible (p : ℕ) : Bool :=
  smallTests.all (fun b => b == p || p % b != 0) && passesHint p

theorem plausible_prime {p : ℕ} (hp : p.Prime) : plausible p = true := by
  have ht : ∀ b ∈ smallTests, b.Prime := by decide
  simp only [plausible, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,passesHint_prime hp⟩
  intro b hm
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  by_cases h : p%b=0
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (ht b hm) hp).mp (Nat.dvd_of_mod_eq_zero h))
  · exact Or.inr h

end X1Seven

/-! Complete generation of the smallest permissible prime and of all path roots in a window. -/
namespace X1Seven

structure Candidate where
  p : ℕ
  take : Pick
  deriving DecidableEq, Repr

def exponents (lo H d : ℕ) :=
  let j := (lo/d).log2+1
  List.range' j ((H/d).log2+1-j)

def candidates (lo H : ℕ) (atoms : List ℕ) : List Candidate :=
  (picks atoms (H/2)).flatMap fun v =>
    (exponents lo H v.d).filterMap fun j =>
      let p := 2^j*v.d-1
      if lo ≤ p ∧ p < H ∧ p ∉ ({23,137,547}:Finset ℕ) ∧ plausible p = true
      then some ⟨p,v⟩ else none

theorem exponent_mem {lo H d j : ℕ} (jpos : 0 < j) (dpos : 0 < d)
    (lower : lo < 2^j*d) (upper : 2^j*d ≤ H) : j ∈ exponents lo H d := by
  have hb : (lo/d).log2 < j := by
    by_cases eq : lo/d = 0
    · simpa [eq] using jpos
    · exact (Nat.log2_lt eq).mpr ((Nat.div_lt_iff_lt_mul dpos).mpr lower)
  have hd := (Nat.le_div_iff_mul_le dpos).mpr upper
  have he : j ≤ (H/d).log2 := (Nat.le_log2 (by have := Nat.two_pow_pos j; omega)).mpr hd
  simp only [exponents,List.mem_range'_1]
  omega

theorem candidate_complete {atoms : List ℕ} {p lo H : ℕ}
    (atpr : ∀ r ∈ atoms,r.Prime) (hp : p.Prime) (not2 : p ≠ 2)
    (notCore : p ∉ ({23,137,547}:Finset ℕ)) (lower : lo ≤ p) (upper : p < H)
    (hd : fee p ∣ atoms.prod) :
    ∃ v ∈ candidates lo H atoms, v.p=p ∧ v.take.d=fee p ∧
      v.take.d*v.take.rest.prod=atoms.prod ∧ (∀ r ∈ v.take.rest,r.Prime) ∧
      (v.take.d=1 ∨ v.take.key.Prime ∧ v.take.key ∣ v.take.d ∧ v.take.key ∈ atoms) := by
  let j := (p+1).factorization 2
  have jp : 0<j := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) <|
    even_iff_two_dvd.mp (by simpa using (hp.odd_of_ne_two not2).add_odd (by decide : Odd 1))
  have eq : 2^j*fee p=p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have powle : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0<2) jp
  have le : fee p ≤ H/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr <| by
    have h := Nat.mul_le_mul_right (fee p) powle
    rw [eq] at h
    omega
  obtain ⟨pick,mem,val⟩ := picks_complete _ _ _ atpr hd le
  obtain ⟨product,sub,tag⟩ := picks_account _ _ _ mem atpr
  have ej := exponent_mem (d:=pick.d) (j:=j) (lo:=lo) (H:=H) jp
    (val ▸ Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)) (by rw [val,eq]; omega)
    (by rw [val,eq]; omega)
  refine ⟨⟨p,pick⟩,?_,rfl,val,product,fun r h => atpr r (sub r h),tag⟩
  apply List.mem_flatMap.mpr
  refine ⟨pick,mem,List.mem_filterMap.mpr ⟨j,ej,?_⟩⟩
  simp only [val,eq,Nat.add_sub_cancel]
  simp [lower,upper,notCore,plausible_prime hp]

end X1Seven

/-! A finite, fail-open search of continuations of a prime prefix. -/
namespace X1Seven
open Finset

def options (s : Node) : List Candidate :=
  candidates (lower s.N s.D s.start) (cutoff s.N s.D s.atoms.length) s.atoms

def extend (s : Node) (v : Candidate) : Node :=
  ⟨s.N*v.p,s.D*(v.p+1),v.p+1,v.p::v.take.rest⟩

theorem true_child {a : ℕ} {T R : Finset ℕ} {s : Node} (ha : 262 ≤ a)
    (seven : Seven a T) (r : Represents a T R s) (ng : 0 < gap s.N s.D) :
    ∃ v ∈ options s, Represents a T (R.erase v.p) (extend s v) := by
  obtain ⟨t,ht,hCut⟩ := must_extend ha seven r ng
  let p := R.min' ⟨t,ht⟩
  let small := R.erase p
  have mem : p ∈ R := min'_mem _ _
  have le (q : ℕ) (hq : q ∈ R) : p ≤ q := min'_le _ _ hq
  have lt (q : ℕ) (hq : q ∈ small) : p < q :=
    lt_of_le_of_ne (le q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
  have notmem : p ∉ small := notMem_erase _ _
  have eq : insert p small = R := insert_erase mem
  have pr (q : ℕ) (hq : q ∈ R) := seven.primes q (r.sub hq)
  obtain ⟨hd,cap⟩ := capacity_consume notmem (pr p mem).1 (pr p mem).2
    (fun q hq => ⟨(pr q (mem_of_mem_erase hq)).1,lt q hq⟩) (eq.symm ▸ r.cap)
  obtain ⟨v,hv,eqp,eqd,parts,apr,_⟩ := candidate_complete r.atoms (pr p mem).1 (pr p mem).2
    (seven.excluded _ (r.sub mem)) (lower_mem seven r _ mem) ((le t ht).trans_lt hCut) hd
  refine ⟨v,hv,?_⟩
  have dp : fee p > 0 := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have quot : s.atoms.prod / fee p = v.take.rest.prod := by
    rw [← parts,eqd,Nat.mul_div_cancel_left _ dp]
  have ppos := (pr p mem).1.pos
  have denom := r.den
  refine ⟨fun q h => r.sub (mem_of_mem_erase h),?_,?_,?_,?_,?_⟩
  · intro q h
    rw [eqp] at h
    change v.p+1 ≤ q
    rw [eqp]; exact lt q h
  · intro q h
    rcases List.mem_cons.mp h with e | h
    · exact e ▸ eqp ▸ (pr p mem).1
    · exact apr _ h
  · change capacity (v.p*v.take.rest.prod) (R.erase v.p)
    rwa [eqp,mul_comm,← quot]
  · change 0 < s.D*(v.p+1)
    positivity
  · change (1+1/(2:ℚ)^a)*gain (R.erase v.p) = (↑(s.N*v.p):ℚ)/↑(s.D*(v.p+1))
    rw [eqp]
    have gainEq := Finset.mul_prod_erase R (fun p : ℕ => 1+1/(p:ℚ)) mem
    change (1+1/(p:ℚ))*gain small = gain R at gainEq
    have e := r.mass
    rw [← gainEq] at e
    change (1+1/(2:ℚ)^a)*gain small = _
    push_cast
    have pd : (p:ℚ) ≠ 0 := by exact_mod_cast ppos.ne'
    have sd : (s.D:ℚ) ≠ 0 := by exact_mod_cast denom.ne'
    have p1 : (p:ℚ)+1 ≠ 0 := by positivity
    field_simp at e ⊢
    linear_combination e

def closes (prune : Node → List Candidate → Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, st =>
    if st.N ≤ st.D then true else
    if gap st.N st.D = 0 then false else
    let opts := options st
    prune st opts || opts.all (fun v => closes prune fuel (extend st v))

theorem closes_sound {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (seven : Seven a T)
    (prune : Node → List Candidate → Bool)
    (valid : ∀ s R, Represents a T R s → prune s (options s) = false)
    (fuel : ℕ) (s : Node) (R : Finset ℕ) (r : Represents a T R s) :
    closes prune fuel s = false := by
  induction fuel generalizing s R with
  | zero => rfl
  | succ fuel ih =>
    simp only [closes,if_neg (not_le.mpr (node_bounds r).1)]
    split_ifs with h
    · rfl
    rw [valid s R r,Bool.false_or]
    obtain ⟨v,hv,child⟩ := true_child ha seven r (Nat.pos_of_ne_zero h)
    apply Bool.eq_false_iff.mpr
    intro yes
    have ok := List.all_eq_true.mp yes v hv
    rw [ih _ _ child] at ok
    contradiction

end X1Seven

/-! Checking a large subtree by referring to separate proofs for its largest children. -/
namespace X1Seven

def plain (fuel : ℕ) (s : Node) := closes (fun _ _ => false) fuel s

def memo (fuel : ℕ) (saved : List Node) (s : Node) : Bool :=
  if s.N ≤ s.D then true else
    if gap s.N s.D = 0 then false else
      (options s).all (fun v => decide (extend s v ∈ saved) || plain fuel (extend s v))

theorem memo_sound {fuel : ℕ} {saved : List Node} {s : Node}
    (ok : memo fuel saved s = true) (prior : saved.all (plain fuel) = true) :
    plain (fuel+1) s = true := by
  by_cases d : s.N ≤ s.D
  · simp [plain,closes,d]
  by_cases g : gap s.N s.D=0
  · simp [memo,d,g] at ok
  simp only [memo,if_neg d,if_neg g] at ok
  simp only [plain,closes,if_neg d,if_neg g,Bool.false_or]
  apply List.all_eq_true.mpr
  intro v hv
  have hop := List.all_eq_true.mp ok v hv
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hop
  rcases hop with found | done
  · exact List.all_eq_true.mp prior _ found
  · exact done

end X1Seven

/-! Concrete tables for the stripped exponent-seven support below 512. -/
namespace X1Seven


instance tableDec (rs : List Row) : Decidable (tableOK rs) := by
  induction rs with
  | nil => exact isTrue trivial
  | cons r rs ih =>
    letI : Decidable (tableOK rs) := ih
    unfold tableOK
    infer_instance


def rs79 : List Row := []

def rs78 : List Row := ⟨509,255,0x40000000000000000000,510,509⟩ :: rs79

def rs77 : List Row := ⟨503,63,0x20000000000000000000,257040,256027⟩ :: rs78

def rs76 : List Row := ⟨491,123,0x10000000000000000000,126463680,125709257⟩ :: rs77

def rs75 : List Row := ⟨487,61,0x8000000000000000000,61714275840,61220408159⟩ :: rs76

def rs74 : List Row := ⟨479,15,0x4000000000000000000,29622852403200,29324575508161⟩ :: rs75

def rs73 : List Row := ⟨467,117,0x2000000000000000000,0x3140c672550000,0x30a7251f445213⟩ :: rs74

def rs72 : List Row := ⟨463,29,0x1000000000000000000,0x594567af3a100000,0x57fe4c238c90705d⟩ :: rs73

def rs71 : List Row := ⟨461,231,0x800000000000000000,0xa11b411e3ac8e00000,0x9e74ef1c04201a5779⟩ :: rs72

def rs70 : List Row := ⟨443,111,0x400000000000000000,0x1176b44f06df464800000,0x1123459c57b238d955e63⟩ :: rs71

def rs69 : List Row := ⟨439,55,0x200000000000000000,0x1e0405e7d3cfc0cbc000000,0x1d637c5f1a629f7cb24dbc5⟩ :: rs70

def rs68 : List Row := ⟨433,217,0x100000000000000000,0x32e2d203051634d96b8000000,0x31b5455cdba0cfc1e9957b835⟩ :: rs69

def rs67 : List Row := ⟨431,27,0x80000000000000000,0x55dec2651895792ee5680000000,0x53b02fc755c3bdc77842aaf213b⟩ :: rs68

def rs66 : List Row := ⟨421,211,0x40000000000000000,0x8d8d3472a68665c34e29700000000,0x89a0be92d00ae71908c5a3201a607⟩ :: rs67

def rs65 : List Row := ⟨419,105,0x20000000000000000,0xe83baa0c19347ef46c3bfbc00000000,0xe14217ea4a81d83df95b79fd8b2bd75⟩ :: rs66

def rs64 : List Row := ⟨409,205,0x10000000000000000,0x173ef8e57605e135375581131800000000,0x167e298355109727b036325e613590afed⟩ :: rs65

def rs63 : List Row := ⟨401,201,0x8000000000000000,0x2480e2d853553ba590e444affbb000000000,0x233b9f06b83efcc52b04e4e5d644e7a3923d⟩ :: rs64

def rs62 : List Row := ⟨389,195,0x4000000000000000,0x379c59958ef3d8de3abbc0a4196e2000000000,0x358998a535f7b6179a5e6fd13e96b3fb8d36b1⟩ :: rs63

def rs61 : List Row := ⟨383,3,0x2000000000000000,0x536a8660566dc54d5819a0f62625300000000000,0x5018db5f2bbd996d4ff3494a0ca377455844d2cf⟩ :: rs62

def rs60 : List Row := ⟨379,95,0x1000000000000000,0x7bd21f77004af0decec60aed609f33400000000000,0x7694ccc5e5c1b224d55d2d80a0b60193a9ade41875⟩ :: rs61

def rs59 : List Row := ⟨373,187,0x800000000000000,0xb4e4f9f7da6d7be5821553f6cb2894df800000000000,0xacc6ce5c57c3388faae0c34c6a29304c263a5d57a279⟩ :: rs60

def rs58 : List Row := ⟨359,45,0x400000000000000,0xfe61ff848b29f63abeedfe130db1115a4c000000000000,0xf24acb637f12c45178a131e028dfc2bac99bd8e5e4d7af⟩ :: rs59

def rs57 : List Row := ⟨353,177,0x200000000000000,0x15fc383554870067d3c05195658eed9fedd18000000000000,0x14e1922743238e0b4575645c6185c8b838fffe615008d684f⟩ :: rs58

def rs56 : List Row := ⟨347,87,72057594037927936,0x1de2dc687ee7848d23d96ee7160e4b056748ca0000000000000,0x1c4dc11b3801318947261f0938305711b542fdcde77bfac6315⟩ :: rs57

def rs55 : List Row := ⟨331,83,0x80000000000000,0x26c235d784943fe70a7dfbd3b09a894b01f265f80000000000000,0x249888ae31698b0c7efe4a20eba68093e55d9e293a4d4d3e41c27⟩ :: rs56

def rs54 : List Row := ⟨317,159,0x40000000000000,0x30253ee1b6b02760ff087ed0f55ff68b2c6b1aaa100000000000000,0x2d50e13fb32fb12e7940e1cac3cd2d372304ecd90d31b8a6176dc4b⟩ :: rs55

def rs53 : List Row := ⟨313,157,9007199254740992,0x3b0daf20da14104cf8d06b8c4cf7b466b47b5eb497a00000000000000,0x3767e366e2154fa1d2405410e965dc4869d105956121cac312a5357b3⟩ :: rs54

def rs52 : List Row := ⟨311,39,4503599627370496,0x47f8ad7009c873ddcf3e0312fdcde3dd2bf65b6c18cb000000000000000,0x434f3541fca7e3bd966c26208b8abe9bf88cedc879000d52fba6b3f8a75⟩ :: rs53

def rs51 : List Row := ⟨307,77,0x8000000000000,0x569730aacbc52b66dd569bb2d95bb62618e465fe0dd43c000000000000000,0x50b7fcde21fd561c5b63b1b9075762950b110127691b0ffa83c8e9d330a4f⟩ :: rs52

def rs50 : List Row := ⟨283,71,0x4000000000000,0x600fb9fd7a0ebc261d8c14ba6921be12439d6125d7577290000000000000000,0x593b64898f930e31590735778b1d99fac33bcc469130eaa9efaf1a7c76c6555⟩ :: rs51

def rs49 : List Row := ⟨281,141,562949953421312,0x69d152e138743b41fc8c4ed557cf2b601e7b5d03af365432a0000000000000000,0x61f2315afe986a942ab8e9b037b37e04404ca339755eb194881734129e5fb3a4d⟩ :: rs50

def rs48 : List Row := ⟨277,139,281474976710656,0x72e95000934e3859a8405d9bad5af91a6119f7020044ff6ef9c0000000000000000,0x69fb0f67757aeb52523a14dbac45375a9992ec9d2bff7625b7411b58255d8d61551⟩ :: rs49

def rs47 : List Row := ⟨271,17,0x800000000000,0x7a17e5009c831bdf42c463756830a8ac072b967220494f65e95c00000000000000000,0x7030c54e855d1f1c250b7c148b5d4598e892887a61936e11ecfdebf24f8e08aa090bf⟩ :: rs48

def rs46 : List Row := ⟨269,135,70368744177664,0x80c53386a5124765786b20e5d3e351e56f8ff8ac5e0d51bd7c1f0800000000000000000,0x75e33f538222d9b092ed116196710221ac61f9689887eaa8d606d0ed9d983f1aab818b3⟩ :: rs47

def rs45 : List Row := ⟨263,33,35184372088832,0x84cb5d22da3ad9a0a42e79ed02826c749b0c7871c0fdbc4b6800004000000000000000000,0x791c760ecab1cda466f18cdb418e19309818a73a74b3a21373e100a41ce768d4663215fe5⟩ :: rs46

def rs44 : List Row := ⟨257,129,17592186044416,0x85d4f3dd1fef4f53e576d6e0dc87714d84429162a47fb7c3fed000408000000000000000000,0x79959284d97c7f720b587e681ccfa749c8b0bfe1af2855b58754e1a4c104503d3a9848144e5⟩ :: rs45

def rs43 : List Row := ⟨251,63,8796093022208,0x83bda00dab6f921695e0fb85591553884e31871d19edb8e4eed4c03f7e0000000000000000000,0x7735a6a8413d10f4d11fc3f0143f990557c54c2246bc8c08fbb0393c893f3aac08734eabe8c87⟩ :: rs44

def rs42 : List Row := ⟨239,15,4398046511104,0x7b81c60cd0b898f52c82ebcd0383fe4fc94e6eab484edd569fe7743b86200000000000000000000,0x6f4b169714e802d48f3ca7ed22e75fdbfcf13214000a06bc62f9856f842207c69be3a6727e53209⟩ :: rs43

def rs41 : List Row := ⟨233,117,2199023255552,0x70e49f07b6c8bbd01aafab896536a674ee01b128901816512e29903e6899400000000000000000000,0x654b578f82072a93765e34d6d4c4963f393786943409202176151a727f42f913c3e2327e34f9a8a31⟩ :: rs42

def rs40 : List Row := ⟨227,57,1099511627776,0x648b9da2decac74557c474c65e24ac4023f981c8205573e04d1d047795287d000000000000000000000,0x59d1cea4404c5ac0c1f588da7eaa513a0fbc3c556a24177dabb4b67386d862dc86b192c5e8f96088973⟩ :: rs41

def rs39 : List Row := ⟨223,7,549755813888,0x57fa29ee82f16e5caccbe62d926016b81f7a518f1c4ac564437963e8a2836d60000000000000000000000,0x4e3dc3011402830de8f4e23654565cc193b4f88e6775707678926aeea2767e1e1954aeda65f13b16fbb2d⟩ :: rs40

def rs38 : List Row := ⟨211,53,274877906944,0x5864e7668ad7e2254dc45f61f5580d1ee907a33c12b851da6d0b8ed8c066ee80000000000000000000000,0x4e3dc3011402830de8f4e23654565cc193b4f88e6775707678926aeea2767e1e1954aeda65f13b16fbb2d⟩ :: rs39

def rs37 : List Row := ⟨197,99,137438953472,0x445e0af94f62f8e8da25e1c5c3c21a25e83be840767a8f4ef056f07ba4cf9c7700000000000000000000000,0x3c35870fd465eed9b4447213cee67560f6aa4345959d5f8b2ac8ac49a3052f0d297e2a8e1072a278afb09a1⟩ :: rs38

def rs36 : List Row := ⟨191,3,68719476736,0x3346883afb8a3aaea39c695452d1939c6e2cee3058dbeb7b3441345cbb9bb5594000000000000000000000000,0x2cebefc4cf780d346d7f111cc75df19358090830eaa06a48d4ebb88af0a0de1ad1f521bffe4587380b14c2f1f⟩ :: rs37

def rs35 : List Row := ⟨181,91,34359738368,0x247424d9eed445b8285132e1f2e0fef13653f1565f2c596997265b39ed60b2ed738000000000000000000000000,0x1fc2d08626afe156116ad71958f56bcd2d3e62ca95e36b257e8aa97a3c21bd08f67250dcbec7289a9fd5add50eb⟩ :: rs36

def rs34 : List Row := ⟨179,45,17179869184,0x19a1a9e93bed41057c5917c6dec633419a3305b0baeb2ede3e46f824bae7fdcef5360000000000000000000000000,0x163537cdcd0cfa8f2e2db466b9339a6076a29f13a6ce03eb377af480780b972d4451ee8a596541641dc2688bf9451⟩ :: rs35

def rs33 : List Row := ⟨173,87,8589934592,0x116be17c86bb4231ba848e292b6ab6d696ceadde1f0bd9db0e543ca8f709ae82aaaab40000000000000000000000000,0xf01f6b61391c552c234e2e96b27df53302be58047b938a5f47e173ad11fd529972b5e337e696d30a81c60a69773abd⟩ :: rs34

def rs32 : List Row := ⟨167,21,4294967296,0xb6ecbf9b86ae370a266fd4b047e07fcd2f7a219c45fc6f7c16747cee21e5a85c00006200000000000000000000000000,0x9ca47f0c6c417b8fcb0800644e702af446ca2b6aec9d3f4427e41275e6bc40e219d4a739776c63abdaa830caccc7514b⟩ :: rs33

def rs31 : List Row := ⟨163,41,2147483648,0x752faabfa2479b42809fa440ee0bd1df726a3d881cd5b76b7e62a0088db71fdaf0003ec800000000000000000000000000,0x63bcbce4e8edb1ac8e46183fddf16b598912b9a514a81f48656637c111e9dd4ff6726679970a03766c3917112062e8c2c1⟩ :: rs32

def rs30 : List Row := ⟨157,79,1073741824,0x75eebf672c481004f6d819120e8b146ebae394580ff951dcb01b821264391b2a997a8a3000000000000000000000000000,0x63bcbce4e8edb1ac8e46183fddf16b598912b9a514a81f48656637c111e9dd4ff6726679970a03766c3917112062e8c2c1⟩ :: rs31

def rs29 : List Row := ⟨151,19,536870912,0x4605c1a5424ac982f2904ee2b8a29421bef72014497c089b0890553aeb81e8214b20c20c8000000000000000000000000000,0x3ad4536b056433ccc7eb584dabe96651cfda0b805f2f2a73b3cf4ae2e190f18a2a5d7a71b816e80ad9d5ac9b1a1a574adfd7⟩ :: rs30

def rs28 : List Row := ⟨139,35,268435456,0x4686b7fd024f0236897d165c108647d851d5e90ee866d341e7796dc9282312516afa51420000000000000000000000000000,0x3ad4536b056433ccc7eb584dabe96651cfda0b805f2f2a73b3cf4ae2e190f18a2a5d7a71b816e80ad9d5ac9b1a1a574adfd7⟩ :: rs29

def rs27 : List Row := ⟨131,33,134217728,0x245d76de7530bd241ee47f8778853d0b8a324c2bafd504edfb5a9c9bb8b21571fb2911e6080000000000000000000000000000,0x1e1aa6afc3c24681ca4d6e2fbef86f5bdd5c93e2b0b522b935031352196d2b99b3add5a83133b8bd8d7857535e5b7aab508b05⟩ :: rs28

def rs26 : List Row := ⟨127,1,67108864,0x122ebb6f3a985e920f723fc3bc429e85c5192615d7ea8276fdad4e4ddc590ab8fd9488f304000000000000000000000000000000,0xeef38b1321d60fa635c69a9afbd3f3e92d0ed5d75a9dc39e14c8695ba9d28a140233cfe7068a8a6092eb3525bcf61dafcf4f77b⟩ :: rs27

def rs25 : List Row := ⟨113,57,33554432,0x818cf778817da1d0ae0e06529d5aa9791c532f5ba266e18fcf72cdeac1fa6c660ec24fc37c8000000000000000000000000000000,0x6979806371ef7ce85dbcaa3e69288ea9ece38c640effa358c72c768175f5eef2d4f8dec4f9e32714a0d9d275a868a31a9a8213d4b⟩ :: rs26

def rs24 : List Row := ⟨109,55,16777216,0x37aa9255c7a3fb87aaca06b77f9cf4d20a2bbe595fc834ebcb23547adf599a93da577e45ff7f0000000000000000000000000000000,0x2ce8bbaa5782f82eefe9547c92c644be59dce2c69a62d88ccccdee751f39b6bd64adf6d9de65b7a3c87cbe9c18b48d7253c962718ef⟩ :: rs25

def rs23 : List Row := ⟨107,27,8388608,0x177bf5bc30392e1d3c0d3ad569d637489c4a744db468765379b2e7a3d639cd36601ce94587c9940000000000000000000000000000000,0x12c546703293bdbb9e4686501158debb8f8f52c902875082d99a12aaf40d1f612914b62d0ff483c174cc23ab3e53771ec9052c2576be5⟩ :: rs24

def rs22 : List Row := ⟨103,13,4194304,0x98a5bd473973abbe0655fe6b2ff06757f7e3f3f914a7011e970ae1a8f077b5e170bbec43f29e4200000000000000000000000000000000,0x78d5f57245971567cae600a36fac19d76c2aa4ee0047164a58cfd82c83147a01787554c216b6102d5fe2259e61394ed62e114c312c6923⟩ :: rs23

def rs21 : List Row := ⟨101,51,2097152,0x3cd2096a60e4166db686435eb519c92d0cc4d3353e3a8a72302e55e94fcfb277d2eae02312ab0e4c00000000000000000000000000000000,0x2fac69d615749b71f30cbe407b0ee631fdacd311e61c0bcb550a00498fb7142294864a7092f5d461e6d438d77c5b9c1a802cd30f66857acf⟩ :: rs22

def rs20 : List Row := ⟨89,45,1048576,0x1561d74f66102fe2922b33af4bab10b9d67d3240b7e094ac24f04a34060f04be202692cc54902306b800000000000000000000000000000000,0x1092f0cb6d758a0a9d7f6e246ac82e076131156138ffc019b0907a1992f6a60005a2afe1231776d6093fc7c2ea3bd945368f95605aa467b1f7⟩ :: rs21

def rs19 : List Row := ⟨83,21,524288,0x15a3ca7b89387a7c6eeaf3894faa0ac23edb3c1c7c67e9bda3d76d0662a96a953c4c0cdb2125ebee2000000000000000000000000000000000,0x1092f0cb6d758a0a9d7f6e246ac82e076131156138ffc019b0907a1992f6a60005a2afe1231776d6093fc7c2ea3bd945368f95605aa467b1f7⟩ :: rs20

def rs18 : List Row := ⟨79,5,262144,0x15e9ea35cf021ad242f468096dd6522fa41b945da81b74cd00a64dfffc36e712438a951eb6a18a760000000000000000000000000000000000,0x1092f0cb6d758a0a9d7f6e246ac82e076131156138ffc019b0907a1992f6a60005a2afe1231776d6093fc7c2ea3bd945368f95605aa467b1f7⟩ :: rs19

def rs17 : List Row := ⟨73,37,131072,0x6559db38dd69bc0c75aa612b9bff3c1c56ff8e31297efc34230128bfee7decb47860f1ae0cab2061c0000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs18

def rs16 : List Row := ⟨71,9,65536,0x66c74a7a913523a7ad6845b1a1ccbec2991ffff82a149acc4ec3e13603e10ce2479864dbc4bbf59200000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs17

def rs15 : List Row := ⟨67,17,32768,0x684fff2c2863c87c544b42e9c69a4efafec0f4819983b7dad1d9e864ac0e706b6368ff331bbaf19800000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs16

def rs14 : List Row := ⟨61,31,16384,0x6a05c467a2c1bf2ea13782f6006a7a3e0f852ae00d57b6ac0bd94887e56f334fc5907d1691b16b1000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs15

def rs13 : List Row := ⟨59,15,8192,0x6bd1cc129cd662f703682e66a54de8c9f5bfd4d27e61e0d1ac978ad84d1ea4feaee10a0e460f8b4000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs14

def rs12 : List Row := ⟨53,27,4096,0x6dda95f5fb91fa9168e7bb5a178482eac06c81e4f4b1020ac32b4eac149ccebfdda67e2b862cd18000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs13

def rs11 : List Row := ⟨47,3,2048,0x7030f04ceb22b3a4d812ca3b53eed1f53174434bdea9e167964ce8db50f74afa6a895aba1133380000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs12

def rs10 : List Row := ⟨43,11,1024,0x72ccde132c23823d83cbc8fb381e0c6c02f9f1833730ced528adf439b80ee783376ec7ffe1f8e00000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs11

def rs9 : List Row := ⟨41,21,512,0x7599ab4bd5ccf5ce9ffc7677fb0c0cb992a89ffd0cd456ffd241ce7990d7129f647df895bbc6c00000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs10

def rs8 : List Row := ⟨37,19,256,0x78c755fadb943ab888a26bd52b587bc581dd9d64c1116e1b7dfe655a41ba4a7a2fdb52549756800000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs9

def rs7 : List Row := ⟨31,1,128,0x7cacbbd9a8db135321afeb2ea05b56794c3f9a3674b727562f7a3712d87e3c5d18a054fc7b30000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs8

def rs6 : List Row := ⟨29,15,64,0x80f94f91b78186bfede21f6e06fd624883d7dd52d1041709b58741ccdff558ed8c3bedfc5c20000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs7

def rs5 : List Row := ⟨19,5,32,0x87c310637dcbb6434b3eddb72fc759fb7d4f03eb62c0efd4534b01e521a3f1d1a116a9ab5380000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs6

def rs4 : List Row := ⟨17,9,16,0x8fbf7ac3b25f39746dca17ef2387c8afee176d8fd1f9766858314d4cf6715a657d634a3cef00000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs5

def rs3 : List Row := ⟨13,7,8,0x9ace357049f065424ed9a39f12923a9614193ae9a70ca6e6865c7aa1a6f039f724924ff2da00000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs4

def rs2 : List Row := ⟨11,3,4,0xa8e0f47a7f34cb8e27790f9642ce115de761578a87b0b612c11f116a8791b3993f2b3ff1a800000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs3

def rs1 : List Row := ⟨7,1,2,0xc10117676cce9f7de3f811d04c59386b5193d1c2e437ab8325da5d0c08a6841cda7a9238c000000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs2

def rs0 : List Row := ⟨5,3,1,0xe79ae8e282918c30ab29aef9f537dd4d9517c8837842cdd093d2d60e70c7d1bc395fe2aa8000000000000000000000000000000000000000000,0x4b9e6aa0236845d06e95668627315201ab6ff18b940edc7535932d14ae85556019b64273301b0e308a32ff694cb10f4bc8ef19879d8e191bf6f⟩ :: rs1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rs_valid : tableOK rs0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem rs_covers : ∀ p : Fin 512, 3 < p.val → p.val.Prime →
    p.val ∉ ({23,137,547}:Finset ℕ) →
    (∀ q ∈ (p.val+1).primeFactors, q ≠ 2 → q ≠ 3 → q ∈ domain rs0 ∧ ¬ q*q ∣ p.val+1) →
    p.val ∈ domain rs0 := by decide +kernel

end X1Seven

/-! Integer quantities tracked by an actual branch of the prefix checker. -/
namespace X1Seven
open Finset

def fees (s : Finset ℕ) := ∏ p ∈ s, fee p

theorem fees_pos (s : Finset ℕ) : 0 < fees s := prod_pos fun p _ =>
  Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)

theorem follow_account (rs : List Row) (c : Cell) (s : Finset ℕ)
    (tbl : tableOK rs) (sub : s ⊆ domain rs) (pr : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (cap : capacity c.u s) :
    let v := follow s rs c
    v.u * fees s = c.u * base s ∧ v.x = c.x * rise s ∧ v.y = c.y * base s := by
  induction rs generalizing s c with
  | nil =>
    have e : s=∅ := subset_empty.mp (by simpa [domain] using sub)
    simp [e,follow,fees,rise,base]
  | cons r rs ih =>
    obtain ⟨cost,order,_,_,_,tbl⟩ := tbl
    rw [show domain (r::rs) = insert r.p (domain rs) by simp [domain]] at sub
    by_cases hp : r.p ∈ s
    · let t := s.erase r.p
      have nmem : r.p ∉ t := notMem_erase _ _
      have eq : insert r.p t = s := insert_erase hp
      have sub' : t ⊆ domain rs := fun _ hx =>
        (mem_insert.mp (sub (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have pr' : ∀ p ∈ t, p.Prime ∧ p ≠ 2 := fun p h => pr p (mem_of_mem_erase h)
      have d := capacity_consume (s:=t) nmem (pr _ hp).1 (pr _ hp).2
        (fun q hq => ⟨(pr' q hq).1,order q (sub' hq)⟩) (eq.symm ▸ cap)
      have c' : capacity (c.add r).u t := by simpa [Cell.add,cost] using d.2
      obtain ⟨eu,ex,ey⟩ := ih (c.add r) t tbl sub' pr' c'
      have hfee : fees s = fee r.p * fees t := by rw [← eq]; simp [fees,nmem]
      have hr : rise s = (r.p+1)*rise t := by rw [← eq]; simp [rise,nmem]
      have hb : base s = r.p*base t := by rw [← eq]; simp [base,nmem]
      simp only [follow,if_pos hp,hfee,hr,hb]
      refine ⟨?_,?_,?_⟩
      · change (follow t rs (c.add r)).u * (fee r.p * fees t) = _
        calc
          _ = ((follow t rs (c.add r)).u * fees t) * fee r.p := by ring
          _ = (c.u/fee r.p * fee r.p) * (r.p * base t) := by rw [eu]; simp only [Cell.add,cost]; ring
          _ = _ := by rw [Nat.div_mul_cancel d.1]
      · simpa only [Cell.add,mul_assoc] using ex
      · simpa only [Cell.add,mul_assoc] using ey
    · have sub' : s ⊆ domain rs := fun p h => (mem_insert.mp (sub h)).resolve_left
        (fun eq => hp (eq ▸ h))
      simpa only [follow,if_neg hp] using ih c s tbl sub' pr cap

theorem ordCompl_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p ∈ s,f p) = ∏ p ∈ s,ordCompl[2] (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => simp only [prod_insert hp,Nat.ordCompl_mul,ih]

theorem odd_balance {a : ℕ} {T : Finset ℕ} (ha : 0 < a) (seven : Seven a T) :
    (2^a+1)*fees T = 243*base T := by
  have seedOdd : ¬ 2 ∣ 2^a+1 := by
    have d := dvd_pow_self 2 (show a ≠ 0 by omega)
    omega
  have hSeed := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr seedOdd)
  have hT (p : ℕ) (hp : p ∈ T) : ordCompl[2] p = p := by
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr (fun h => (seven.primes _ hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (seven.primes _ hp).1).mp h).symm)
  have h := congrArg (fun n : ℕ => ordCompl[2] n) seven.balance
  change ordCompl[2] ((2^a+1)*256*(∏ p ∈ T,(p+1))) = ordCompl[2] (2^(a+1)*243*(∏ p ∈ T,p)) at h
  simp only [Nat.ordCompl_mul,ordCompl_prod,Nat.ordCompl_self_pow Nat.prime_two,hSeed,
    show ordCompl[2] 256 = 1 from Nat.ordCompl_self_pow (k:=8) Nat.prime_two,
    show ordCompl[2] 243 = 243 from (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide)),one_mul,mul_one] at h
  rw [prod_congr rfl hT] at h
  exact h

theorem remaining_odd_balance {a : ℕ} {T : Finset ℕ} (seven : Seven a T)
    (ha : 0 < a) (B u : ℕ)
    (hu : u*fees (T.filter (· < B)) = 243*base (T.filter (· < B))) :
    (2^a+1)*fees (T.filter (fun p => ¬ p<B)) = u*base (T.filter (fun p => ¬ p<B)) := by
  let S := T.filter (· < B)
  let R := T.filter (fun p => ¬ p<B)
  have fe : fees S*fees R=fees T := prod_filter_mul_prod_filter_not T (· < B) fee
  have be : base S*base R=base T := prod_filter_mul_prod_filter_not T (· < B) id
  have h := odd_balance ha seven
  change u*fees S = 243*base S at hu
  rw [← fe,← be,← mul_assoc 243,← hu] at h
  change (2^a+1)*fees R = u*base R
  apply (Nat.mul_right_inj (fees_pos S).ne').mp
  simpa only [mul_comm,mul_left_comm,mul_assoc] using h

end X1Seven

/-! Specialized initial resources when the seed contains five. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def pool := (rs0.map Row.p).reverse ++ List.replicate 5 3

set_option maxHeartbeats 0 in
theorem pool_primes : ∀ p ∈ pool,p.Prime := by decide +kernel

def collect : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p::ps, u => if u%p=0 then p::collect ps (u/p) else collect ps u

theorem collect_prime {ps : List ℕ} (pr : ∀ p ∈ ps,p.Prime) (u : ℕ) :
    ∀ p ∈ collect ps u,p.Prime := by
  induction ps generalizing u with
  | nil => simp [collect]
  | cons q qs ih =>
    have pr' := fun p hp => pr p (List.mem_cons_of_mem q hp)
    simp only [collect]
    split_ifs with h
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact pr p (List.mem_cons_self ..)
      · exact ih pr' _ p hp
    · exact ih pr' u

theorem start_mass {a : ℕ} {T : Finset ℕ} (seven : Seven a T) :
    let S := T.filter (· < 512)
    let R := T.filter (fun p => ¬ p<512)
    (1+1/(2:ℚ)^a)*gain R = (243*(base S:ℚ))/(128*(rise S:ℚ)) := by
  let S := T.filter (· < 512)
  let R := T.filter (fun p => ¬ p<512)
  have eq : gain S*gain R=gain T := prod_filter_mul_prod_filter_not T (· < 512) _
  have pos (p : ℕ) (hp : p ∈ S) := (seven.primes p (mem_filter.mp hp).1).1.pos
  have bp : (base S:ℚ) ≠ 0 := by exact_mod_cast (base_pos pos).ne'
  have xp : 0 < rise S := prod_pos (fun p _ => Nat.succ_pos p)
  have xq : (rise S:ℚ) ≠ 0 := by exact_mod_cast xp.ne'
  have h := normalized seven
  rw [← eq,gain_eq pos] at h
  change (1+1/(2:ℚ)^a)*gain R = (243*(base S:ℚ))/(128*(rise S:ℚ))
  field_simp at h ⊢
  linarith only [h]

theorem small_in_table {a : ℕ} {T : Finset ℕ} (seven : Seven a T) :
    T.filter (· < 512) ⊆ domain rs0 := by
  have hK : ∀ r : ℕ, r.Prime → r ∣ 243 → r ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  obtain ⟨s1,_,_,_,_,s6,_⟩ := facts seven.primes hK seven.balance
  have all (p : ℕ) : p ∈ T → p < 512 → p ∈ domain rs0 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp lt
      have pp := seven.primes p hp
      have not3 : p≠3 := fun eq => seven.noThree (eq ▸ hp)
      apply rs_covers ⟨p,lt⟩ (by change 3 < p; have := pp.1.two_le; have := pp.2; omega) pp.1 (seven.excluded p hp)
      intro q hq q2 q3
      have qp := Nat.prime_of_mem_primeFactors hq
      have qd := Nat.dvd_of_mem_primeFactors hq
      have qn : q ∉ ({3}:Finset ℕ) := by simpa using q3
      have hqp := two_mul_le qp q2 pp.1 pp.2 qd
      have hl : q < p := by have := qp.two_le; omega
      exact ⟨ih q hl (s1 q qp q2 qn p hp qd) (hl.trans lt),s6 q qp q2 qn p hp⟩
  intro p h
  exact all p (mem_filter.mp h).1 (mem_filter.mp h).2

def seedCell : Cell := ⟨6,5,81,1⟩
def seedNode (v : Cell) : Node := ⟨243*v.y,128*v.x,512,collect pool v.u⟩

def seedTest (saved : List Node) (v : Cell) : Bool :=
  let n := seedNode v
  n.atoms.prod == v.u && (decide (n ∈ saved) || plain 90 n)

theorem seed5_dvd {a : ℕ} (ha : a%4=2) : 5 ∣ 2^a+1 := by
  have e : a=2*(2*(a/4)+1) := by omega
  have h : Odd (2*(a/4)+1) := ⟨_,rfl⟩
  have hh : (2^2+1:ℕ) ∣ (2^2)^(2*(a/4)+1)+1 := by
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (2^2) 1
  rw [← pow_mul,← e] at hh
  exact hh

end X1Seven

/-! Both 5 and 13 divide the seed in the residue class 6 modulo 12. -/
namespace X1Seven
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def doubleNode (v : Cell) : Node := ⟨243*v.y,128*v.x,512,collect pool (v.u/13)⟩

def doubleTest (saved : List Node) (v : Cell) : Bool :=
  v.u % 13 != 0 ||
    let n := doubleNode v
    n.atoms.prod == v.u / 13 && (decide (n ∈ saved) || plain 90 n)

theorem double_dvd {a : ℕ} (ha : a%12=6) : 65∣2^a+1 := by
  have e : a=6*(2*(a/12)+1) := by omega
  have h : Odd (2*(a/12)+1) := ⟨_,rfl⟩
  have hh : (2^6+1:ℕ) ∣ (2^6)^(2*(a/12)+1)+1 := by
    simpa only [one_pow] using h.nat_add_dvd_pow_add_pow (2^6) 1
  rw [← pow_mul,← e] at hh
  exact hh

theorem double_exclusion {a : ℕ} {T : Finset ℕ} (ha : 262 ≤ a) (h4 : a%4=2)
    (h12 : a%12=6) (seven : Seven a T) (saved : List Node) (already : saved.all (plain 90)=true)
    (checked : walk (doubleTest saved) rs1 seedCell = true) : False := by
  let S := T.filter (· < 512)
  let S0 := S.erase 5
  let R := T.filter (fun p => ¬ p<512)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 243 → q ∈ ({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=5) Nat.prime_three
  have hd5 := seed5_dvd h4
  have fiveT := (facts seven.primes hK seven.balance).2.1 5 (by decide) (by decide) (by decide) hd5
  have fiveS : 5 ∈ S := mem_filter.mpr ⟨fiveT,by decide⟩
  have nz : 5 ∉ S0 := notMem_erase _ _
  have eq : insert 5 S0=S := insert_erase fiveS
  have up : rise S = 6*rise S0 := by rw [← eq]; simp [rise,nz]
  have dn : base S = 5*base S0 := by rw [← eq]; simp [base,nz]
  have fees5 : fees S = 3*fees S0 := by
    rw [← eq]; simp only [fees,prod_insert nz,show fee 5=3 by decide +kernel]
  let P := T.erase 5
  have prP (p : ℕ) (hp : p ∈ P) := seven.primes p (mem_of_mem_erase hp)
  have eP : insert 5 P=T := insert_erase fiveT
  have nP : 5 ∉ P := notMem_erase _ _
  obtain ⟨j,ej⟩ := hd5
  have capP : capacity 81 P := by
    have h := odd_balance (by omega : 0<a) seven
    rw [← eP,ej] at h
    simp only [fees,base,prod_insert nP,show fee 5=3 by decide +kernel] at h
    change fees P ∣ 81*base P
    have e : j*fees P = 81*base P := by unfold fees base; nlinarith only [h]
    rw [← e]; exact dvd_mul_left _ _
  have eq0 : P.filter (· < 512)=S0 := by ext p; simp [P,S0,S,and_assoc,and_left_comm,and_comm]
  have cap0 := capacity_front prP capP 512
  rw [eq0] at cap0
  have fit : fits seedCell S0 := by
    have fitS : fits initial S := front_fits ha seven
    obtain ⟨_,lo,hi⟩ := fitS
    simp only [initial] at lo hi
    simp only [up,dn] at lo hi
    refine ⟨cap0,?_,?_⟩
    · simpa only [seedCell,Nat.mul_one,Nat.mul_assoc] using lo
    · simpa only [seedCell,Nat.mul_one,Nat.mul_assoc] using hi
  have dom : domain rs0 = insert 5 (domain rs1) := by simp [rs0,domain]
  have sub0 : S0 ⊆ domain rs1 := by
    intro p hp
    have h := small_in_table seven (mem_of_mem_erase hp)
    rw [dom] at h
    exact (mem_insert.mp h).resolve_left (ne_of_mem_erase hp)
  have tbl : tableOK rs1 := rs_valid.2.2.2.2.2
  have pr0 (p : ℕ) (hp : p ∈ S0) := seven.primes p (mem_filter.mp (mem_of_mem_erase hp)).1
  let v := follow S0 rs1 seedCell
  have ok : doubleTest saved v = true := walk_sound _ _ _ _ tbl sub0 pr0 fit checked
  obtain ⟨acc,hx,hy⟩ := follow_account rs1 seedCell S0 tbl sub0 pr0 cap0
  change v.u * fees S0 = 81*base S0 at acc
  change v.x = 6*rise S0 at hx
  change v.y = 5*base S0 at hy
  have hu : (5*v.u)*fees S = 243*base S := by rw [fees5,dn]; nlinarith only [acc]
  have bel := remaining_odd_balance seven (by omega) 512 _ hu
  change (2^a+1)*fees R=(5*v.u)*base R at bel
  rw [ej] at bel
  obtain ⟨k,ek⟩ := double_dvd h12
  have jk : j=13*k := by omega
  have balance : 13*(k*fees R)=v.u*base R := by rw [jk] at bel; nlinarith only [bel]
  have hdU : 13 ∣ v.u := by
    have h : 13 ∣ v.u*base R := balance ▸ dvd_mul_right 13 _
    apply ((show Nat.Prime 13 by decide).dvd_mul.mp h).resolve_right
    intro bad
    obtain ⟨p,hm,dv⟩ := (Prime.dvd_finsetProd_iff (show Nat.Prime 13 by decide).prime _).mp bad
    have e := (Nat.prime_dvd_prime_iff_eq (show Nat.Prime 13 by decide)
      (seven.primes p (mem_filter.mp hm).1).1).mp dv
    have := (mem_filter.mp hm).2
    omega
  have cap : capacity (v.u/13) R := by
    obtain ⟨b,eb⟩ := hdU
    change fees R ∣ v.u/13*base R
    rw [eb,Nat.mul_div_cancel_left _ (by decide : 0<13)]
    rw [eb] at balance
    have z : k*fees R=b*base R := by nlinarith only [balance]
    rw [← z]; exact dvd_mul_left _ _
  simp only [doubleTest,Nat.mod_eq_zero_of_dvd hdU,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have rep : Represents a T R (doubleNode v) := by
    refine ⟨filter_subset _ _,fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2,
      collect_prime pool_primes _,ok.1 ▸ cap,?_,?_⟩
    · change 0 < 128*v.x
      rw [hx]; exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (prod_pos fun p _ => Nat.succ_pos p))
    · change _ = (↑(243*v.y):ℚ)/↑(128*v.x)
      rw [hx,hy,← dn,← up]
      push_cast
      exact start_mass seven
  have no := closes_sound ha seven (fun _ _ => false) (fun _ _ _ => rfl) 90 _ _ rep
  have yes : plain 90 (doubleNode v)=true := ok.2.elim (fun h => List.all_eq_true.mp already _ h) id
  exact Bool.noConfusion (no.symm.trans yes)

end X1Seven

/-! Checkpoints for the largest seed-five subtrees. -/

namespace X1Seven

def doubleJob654_1 : Node := ⟨0x25bda0ec45852b99,0x259d964000000000,512,[271,127,61,47,43]⟩

def doubleJobs : List Node := [doubleJob654_1]

end X1Seven

/-! Seed-five continuation at checkpoint 654. -/

namespace X1Seven

def doubleJob654_854 : Node := ⟨0x3dcc367957ad122091af7c31e2c75025,0x3dcc3509aed500000000000000000000,131072,[131071,69247,8191,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_854 : plain 85 doubleJob654_854 = true := by decide +kernel

def doubleJob654_2065 : Node := ⟨0x7b94af138411bfa25816c09fa4a754c5,0x7b948d500d0f12b00000000000000000,262112,[262111,69247,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_2065 : plain 85 doubleJob654_2065 = true := by decide +kernel

def doubleJob654_26 : Node := ⟨0x3a7c6539f48d09a1ef441086575b,0x3a7c2c8432000000000000000000,131072,[131071,8191,751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_26 : plain 86 doubleJob654_26 = true := by decide +kernel

def doubleJob654_853 : Node := ⟨0x1ee62aafc12e69a77dab7ceeafdb,0x1ee61a84d76a8000000000000000,69248,[69247,8191,751,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_853 : plain 86 doubleJob654_853 = true := by
  apply memo_sound (saved:=[doubleJob654_854,doubleJob654_2065])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_854,doubleDone654_2065, Bool.and_self]

def doubleJob654_25 : Node := ⟨0x1d3e413c1ae4924340c3a8a5,0x1d3e16421900000000000000,8192,[8191,751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_25 : plain 87 doubleJob654_25 = true := by
  apply memo_sound (saved:=[doubleJob654_26,doubleJob654_853])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_26,doubleDone654_853, Bool.and_self]

def doubleJob654_24 : Node := ⟨0xe9f959aba481b627b75b,0xe9f0b210c80000000000,752,[751,541,127,61,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_24 : plain 88 doubleJob654_24 = true := by
  apply memo_sound (saved:=[doubleJob654_25])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_25, Bool.and_self]

def doubleJob654_18 : Node := ⟨0x4fc1bd134eea6d2255,0x4fa3a41b8000000000,542,[541,127,61,47,43]⟩

set_option maxHeartbeats 0 in
theorem doubleDone654_18 : plain 89 doubleJob654_18 = true := by
  apply memo_sound (saved:=[doubleJob654_24])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_24, Bool.and_self]

set_option maxHeartbeats 0 in
theorem doubleDone654_1 : plain 90 doubleJob654_1 = true := by
  apply memo_sound (saved:=[doubleJob654_18])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, doubleDone654_18, Bool.and_self]

end X1Seven

/-! Small prefix subtrees and light continuations for the seed-five input. -/

namespace X1Seven

theorem double_walk_join {r : Row} {rs : List Row} {c : Cell}
    (h0 : walk (doubleTest doubleJobs) rs c = true)
    (h1 : c.u % r.cost ≠ 0 ∨ walk (doubleTest doubleJobs) rs (c.add r) = true) :
    walk (doubleTest doubleJobs) (r::rs) c = true := by
  simp only [walk,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  exact Or.inr ⟨h0,h1⟩

set_option maxHeartbeats 0 in
theorem db1 : walk (doubleTest doubleJobs) rs2 ⟨6,5,81,1⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db4 : walk (doubleTest doubleJobs) rs4 ⟨48,35,567,3⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db5 : walk (doubleTest doubleJobs) rs4 ⟨672,455,1053,11⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db3 : walk (doubleTest doubleJobs) rs3 ⟨48,35,567,3⟩ = true := double_walk_join db4 (Or.inr db5)

set_option maxHeartbeats 0 in
theorem db8 : walk (doubleTest doubleJobs) rs5 ⟨576,385,2079,7⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db12 : walk (doubleTest doubleJobs) rs8 ⟨10368,6545,3927,23⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db15 : walk (doubleTest doubleJobs) rs10 ⟨331776,202895,121737,151⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db16 : walk (doubleTest doubleJobs) rs10 ⟨13934592,8318695,237677,663⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db14 : walk (doubleTest doubleJobs) rs9 ⟨331776,202895,121737,151⟩ = true := double_walk_join db15 (Or.inr db16)

set_option maxHeartbeats 0 in
theorem db13 : walk (doubleTest doubleJobs) rs8 ⟨331776,202895,121737,151⟩ = true := double_walk_join db14 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db11 : walk (doubleTest doubleJobs) rs7 ⟨10368,6545,3927,23⟩ = true := double_walk_join db12 (Or.inr db13)

set_option maxHeartbeats 0 in
theorem db10 : walk (doubleTest doubleJobs) rs6 ⟨10368,6545,3927,23⟩ = true := double_walk_join db11 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db9 : walk (doubleTest doubleJobs) rs5 ⟨10368,6545,3927,23⟩ = true := double_walk_join db10 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db7 : walk (doubleTest doubleJobs) rs4 ⟨576,385,2079,7⟩ = true := double_walk_join db8 (Or.inr db9)

set_option maxHeartbeats 0 in
theorem db21 : walk (doubleTest doubleJobs) rs8 ⟨8064,5005,3861,15⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db26 : walk (doubleTest doubleJobs) rs12 ⟨258048,155155,119691,143⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db27 : walk (doubleTest doubleJobs) rs12 ⟨12386304,7292285,1875159,2191⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db25 : walk (doubleTest doubleJobs) rs11 ⟨258048,155155,119691,143⟩ = true := double_walk_join db26 (Or.inr db27)

set_option maxHeartbeats 0 in
theorem db29 : walk (doubleTest doubleJobs) rs12 ⟨11354112,6671665,467883,1167⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db30 : walk (doubleTest doubleJobs) rs12 ⟨544997376,313568255,7330167,3215⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db28 : walk (doubleTest doubleJobs) rs11 ⟨11354112,6671665,467883,1167⟩ = true := double_walk_join db29 (Or.inr db30)

set_option maxHeartbeats 0 in
theorem db24 : walk (doubleTest doubleJobs) rs10 ⟨258048,155155,119691,143⟩ = true := double_walk_join db25 (Or.inr db28)

set_option maxHeartbeats 0 in
theorem db23 : walk (doubleTest doubleJobs) rs9 ⟨258048,155155,119691,143⟩ = true := double_walk_join db24 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db22 : walk (doubleTest doubleJobs) rs8 ⟨258048,155155,119691,143⟩ = true := double_walk_join db23 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db20 : walk (doubleTest doubleJobs) rs7 ⟨8064,5005,3861,15⟩ = true := double_walk_join db21 (Or.inr db22)

set_option maxHeartbeats 0 in
theorem db19 : walk (doubleTest doubleJobs) rs6 ⟨8064,5005,3861,15⟩ = true := double_walk_join db20 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db18 : walk (doubleTest doubleJobs) rs5 ⟨8064,5005,3861,15⟩ = true := double_walk_join db19 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db34 : walk (doubleTest doubleJobs) rs8 ⟨145152,85085,7293,31⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db42 : walk (doubleTest doubleJobs) rs15 ⟨4644864,2637635,226083,159⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db43 : walk (doubleTest doubleJobs) rs15 ⟨287981568,160895735,444873,16543⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db41 : walk (doubleTest doubleJobs) rs14 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db42 (Or.inr db43)

set_option maxHeartbeats 0 in
theorem db40 : walk (doubleTest doubleJobs) rs13 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db41 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db39 : walk (doubleTest doubleJobs) rs12 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db40 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db44 : walk (doubleTest doubleJobs) rs12 ⟨222953472,123968845,3541967,2207⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db38 : walk (doubleTest doubleJobs) rs11 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db39 (Or.inr db44)

set_option maxHeartbeats 0 in
theorem db49 : walk (doubleTest doubleJobs) rs15 ⟨204374016,113418305,883779,1183⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db50 : walk (doubleTest doubleJobs) rs15 ⟨12671188992,6918516605,1739049,17567⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db48 : walk (doubleTest doubleJobs) rs14 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db49 (Or.inr db50)

set_option maxHeartbeats 0 in
theorem db47 : walk (doubleTest doubleJobs) rs13 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db48 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db46 : walk (doubleTest doubleJobs) rs12 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db47 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db51 : walk (doubleTest doubleJobs) rs12 ⟨9809952768,5330660335,13845871,3231⟩ = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem db45 : walk (doubleTest doubleJobs) rs11 ⟨204374016,113418305,883779,1183⟩ = true := double_walk_join db46 (Or.inr db51)

set_option maxHeartbeats 0 in
theorem db37 : walk (doubleTest doubleJobs) rs10 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db38 (Or.inr db45)

set_option maxHeartbeats 0 in
theorem db36 : walk (doubleTest doubleJobs) rs9 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db37 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db35 : walk (doubleTest doubleJobs) rs8 ⟨4644864,2637635,226083,159⟩ = true := double_walk_join db36 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db33 : walk (doubleTest doubleJobs) rs7 ⟨145152,85085,7293,31⟩ = true := double_walk_join db34 (Or.inr db35)

set_option maxHeartbeats 0 in
theorem db32 : walk (doubleTest doubleJobs) rs6 ⟨145152,85085,7293,31⟩ = true := double_walk_join db33 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db31 : walk (doubleTest doubleJobs) rs5 ⟨145152,85085,7293,31⟩ = true := double_walk_join db32 (Or.inl (by decide))

set_option maxHeartbeats 0 in
theorem db17 : walk (doubleTest doubleJobs) rs4 ⟨8064,5005,3861,15⟩ = true := double_walk_join db18 (Or.inr db31)

set_option maxHeartbeats 0 in
theorem db6 : walk (doubleTest doubleJobs) rs3 ⟨576,385,2079,7⟩ = true := double_walk_join db7 (Or.inr db17)

set_option maxHeartbeats 0 in
theorem db2 : walk (doubleTest doubleJobs) rs2 ⟨48,35,567,3⟩ = true := double_walk_join db3 (Or.inr db6)

set_option maxHeartbeats 0 in
theorem db0 : walk (doubleTest doubleJobs) rs1 ⟨6,5,81,1⟩ = true := double_walk_join db1 (Or.inr db2)

end X1Seven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  refine ⟨261,?_⟩
  intro n hn hp he large h4 _ h12 _
  obtain ⟨T,hT⟩ := X1Seven.from_unitary hn hp he
  have done : X1Seven.doubleJobs.all (X1Seven.plain 90)=true := by
    simp only [X1Seven.doubleJobs,List.all_cons,List.all_nil,X1Seven.doubleDone654_1,Bool.and_self]
  exact (X1Seven.double_exclusion large h4 h12 hT X1Seven.doubleJobs done X1Seven.db0).elim
