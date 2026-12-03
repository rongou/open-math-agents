import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1

Under sum_{q in Q} (q+1).factorization 5 = 2 and exists q0 in Q with 25 | q0 + 1,
every prime y notin {79, 157, 313} with 5 | y + 1 and not (25 | y + 1) is excluded from Q
(otherwise {q0, y} contributes at least 2 + 1 = 3 to the 5-adic valuation sum).
Re-attaching {79, 157, 313} restores the exact 5^4 kernel balance equation on P = Q union {79, 157, 313},
and the certified frontier checker from the sibling step R1.H2.R2.H1 derives False, proving 19 in Q.
-/

-- Credit: @7fff-zip
namespace OMA.P_Erdos1052_z5_e4_25supplier_H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le
  B_step B_anti B_nonneg one_add_le_B two_pow_of_no_odd_prime five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup mod_of_dvd_two_mod_four kill_v5)

-- Section 1. Zero-allocation kernel-primitive checker.

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def smallPrimes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499]

def mersennes : List ℕ :=
  [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def memL (v : ℕ) : List ℕ → Bool
  | [] => false
  | a :: t => Nat.beq a v || memL v t

def hasFactor (v : ℕ) : List ℕ → Bool
  | [] => false
  | f :: t => (Nat.blt 1 f && Nat.blt f v && Nat.beq (v % f) 0) || hasFactor v t

def filterO (y1 : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: t => if Nat.beq (y1 % c) 0 then filterO y1 t else c :: filterO y1 t

def v5 (n : ℕ) : ℕ :=
  if Nat.beq (n % 125) 0 then 3
  else if Nat.beq (n % 25) 0 then 2
  else if Nat.beq (n % 5) 0 then 1
  else 0

def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  Nat.ble N' v ||
  (Nat.blt 7 v && Nat.blt 1 (Nat.gcd v 105)) ||
  (Nat.blt 47 v && Nat.blt 1 (Nat.gcd v 307444891294245705)) ||
  (Nat.blt 499 v && Nat.blt 1 (Nat.gcd v 62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445)) ||
  hasFactor v F || memL v X || memL v Y

def findMersenne (X Y : List ℕ) (N : ℕ) : List ℕ → ℕ
  | [] => if Nat.ble 2305843009213693952 N then N else 2305843009213693952
  | m :: t => if Nat.ble N m && !(memL m X) && !(memL m Y) then m else findMersenne X Y N t

def nextMersenne (X Y : List ℕ) (N : ℕ) : ℕ :=
  findMersenne X Y N mersennes

def openNum (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) + 1) * openNum N t

def openDen (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | c :: t =>
      let b := 2 * c - 1
      ((if Nat.ble N b then b else N) - 1) * openDen N t

structure Frame where
  X : List ℕ
  Y : List ℕ
  O : List ℕ
  sp : ℕ
  xp : ℕ
  ll : ℕ
  N : ℕ

def Frame.setN (f : Frame) (N' : ℕ) : Frame :=
  { f with N := N' }

def Frame.incl (f : Frame) (y : ℕ) : Frame :=
  {
    X := y :: f.X
    Y := f.Y
    O := y :: filterO (y + 1) f.O
    sp := f.sp * (y + 1)
    xp := f.xp * y
    ll := f.ll - v5 (y + 1)
    N := f.N
  }

def Frame.excl (f : Frame) (y : ℕ) : Frame :=
  { f with Y := y :: f.Y }

def checkJ (f : Frame) (F : List ℕ) (N' d : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
      let w := 5 ^ j * d
      (Nat.blt f.N w || candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / w) + 1) * w - 1)) &&
      checkJ f F N' d j

def checkSubProds (f : Frame) (F : List ℕ) (N' : ℕ) : List ℕ → ℕ → Bool
  | [], d => checkJ f F N' d (f.ll + 1)
  | c :: t, d =>
      checkSubProds f F N' t d &&
      (Nat.blt f.N (c * d) || checkSubProds f F N' t (c * d))

def winOk (f : Frame) (F : List ℕ) (N' : ℕ) : Bool :=
  Nat.blt N' (2 * f.N) && checkSubProds f F N' f.O 1

def upOk (f : Frame) : Bool :=
  Nat.ble (1250 * f.xp) (626 * f.sp)

def lowOk (f : Frame) : Bool :=
  Nat.ble 5 f.N &&
    let M := nextMersenne f.X f.Y f.N
    let mz := if Nat.ble 9 f.N then f.N else 9
    Nat.blt (213016761692507478128072504252286900372082 * f.sp * (M + 1) * openNum f.N f.O * (mz + 1) ^ f.ll)
      (425352958651173079329218259289710264320000 * f.xp * (M - 3) * openDen f.N f.O * (mz - 1) ^ f.ll)

inductive T where
  | u : T
  | l : T
  | e : T → T
  | d : List ℕ → T → T
  | s : ℕ → T → T → T
  | b : ℕ → List ℕ → T → T → T

def chk : T → Frame → Bool
  | T.u, f => upOk f
  | T.l, f => lowOk f
  | T.e t, f =>
      let N' := 2 * f.N - 1
      winOk f [] N' && chk t (f.setN N')
  | T.d F t, f =>
      let N' := 2 * f.N - 1
      winOk f F N' && chk t (f.setN N')
  | T.s p t1 t2, f =>
      (Nat.beq p f.N || winOk f [] p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)
  | T.b p F t1 t2, f =>
      (Nat.beq p f.N || winOk f F p) &&
        let f' := f.setN p
        !(memL p f'.X) && Nat.ble (v5 (p + 1)) f'.ll &&
        chk t1 (f'.incl p) && chk t2 (f'.excl p)

-- Section 2. Context and frame invariant.

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hm : 128 ≤ m

def Frame.Holds (P : Finset ℕ) (f : Frame) : Prop :=
  (∀ x ∈ f.X, x ∈ P) ∧
  f.X.Nodup ∧
  (∀ y ∈ f.Y, y ∉ P) ∧
  (∀ p ∈ P, p < f.N → p ∈ f.X) ∧
  (∀ c ∈ f.O, c ∈ f.X) ∧
  f.O.Nodup ∧
  (∀ c ∈ f.X, (∀ x ∈ f.X, ¬ c ∣ x + 1) → (∃ p ∈ P, c ∣ p + 1) → c ∈ f.O) ∧
  f.sp = succProd f.X ∧
  f.xp = f.X.prod ∧
  (∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ f.X) → ¬ 5 ^ (f.ll + 1) ∣ ∏ q ∈ T, (q + 1))

-- Section 3. Elementary lemmas.

private theorem memL_eq_true (v : ℕ) : ∀ l : List ℕ, memL v l = true ↔ v ∈ l
  | [] => by simp [memL]
  | a :: t => by
    simp only [memL, Bool.or_eq_true, Nat.beq_eq, List.mem_cons, memL_eq_true v t]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

private theorem mem_filterO (y1 : ℕ) : ∀ (l : List ℕ) (c : ℕ), c ∈ filterO y1 l ↔ c ∈ l ∧ ¬ c ∣ y1
  | [], _ => by simp [filterO]
  | a :: t, c => by
    unfold filterO
    by_cases hd : a ∣ y1
    · have hbeq : Nat.beq (y1 % a) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      rw [hbeq, if_pos rfl, mem_filterO y1 t c]
      constructor
      · intro h; exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro ⟨hm, hnd⟩
        rcases List.mem_cons.mp hm with rfl | ht
        · exact absurd hd hnd
        · exact ⟨ht, hnd⟩
    · have hbeq : Nat.beq (y1 % a) 0 = false := by
        cases h : Nat.beq (y1 % a) 0
        · rfl
        · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) hd
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_filterO y1 t c]
      constructor
      · rintro (rfl | ⟨ht, hnd⟩)
        · exact ⟨Or.inl rfl, hd⟩
        · exact ⟨Or.inr ht, hnd⟩
      · rintro ⟨rfl | ht, hnd⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht, hnd⟩

private theorem nodup_filterO (y1 : ℕ) : ∀ l : List ℕ, l.Nodup → (filterO y1 l).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hn => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    unfold filterO
    split_ifs
    · exact nodup_filterO y1 t ht
    · exact List.nodup_cons.mpr ⟨fun h => ha ((mem_filterO y1 t a).mp h).1, nodup_filterO y1 t ht⟩

private theorem v5_dvd (n : ℕ) : 5 ^ v5 n ∣ n := by
  unfold v5
  split_ifs with h1 h2 h3
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h1)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h2)
  · exact Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h3)
  · simp

private theorem incl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∈ P) (hyX : y ∉ f.X) (hyll : v5 (y + 1) ≤ f.ll) : (f.incl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.incl]
  refine ⟨?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact hXP x hx
  · intro p hp hpN
    exact List.mem_cons_of_mem _ (hcl p hp hpN)
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hOX c ((mem_filterO (y + 1) f.O c).mp hc).1)
  · refine List.nodup_cons.mpr ⟨fun hyO => hyX (hOX y ((mem_filterO (y + 1) f.O y).mp hyO).1), nodup_filterO _ _ hOn⟩
  · intro c hc hno hex
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ((mem_filterO (y + 1) f.O c).mpr ⟨?_, hno y List.mem_cons_self⟩)
      exact hOcov c hc (fun x hx => hno x (List.mem_cons_of_mem _ hx)) hex
  · simp [succProd, hsp, mul_comm]
  · simp [hxp, mul_comm]
  · intro T hTP hTX hdvd
    have hyT : y ∉ T := fun h => hTX y h List.mem_cons_self
    have hTsub : insert y T ⊆ P := Finset.insert_subset hyP hTP
    have hTX' : ∀ q ∈ insert y T, q ∉ f.X := fun q hq => by
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hyX
      · exact fun h => hTX q hq (List.mem_cons_of_mem _ h)
    have hmul := Nat.mul_dvd_mul (v5_dvd (y + 1)) hdvd
    rw [← pow_add, show v5 (y + 1) + (f.ll - v5 (y + 1) + 1) = f.ll + 1 by omega,
      ← Finset.prod_insert (f := fun q => q + 1) hyT] at hmul
    exact hled (insert y T) hTsub hTX' hmul

private theorem excl_holds {P : Finset ℕ} {f : Frame} (h : f.Holds P) (y : ℕ)
    (hyP : y ∉ P) : (f.excl y).Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.excl]
  refine ⟨hXP, hXn, ?_, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hyP
  · exact hY x hx

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w)
    (h1 : N < t) (h2 : t < 2 * N) : 2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. Window extension.

private theorem not_prime_of_hasFactor {v : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, hasFactor v L = true → False
  | [], h => by simp [hasFactor] at h
  | f :: t, h => by
    simp only [hasFactor, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    rcases h with ⟨⟨hf1, hfv⟩, hmod⟩ | ht
    · rcases (Nat.dvd_prime hv).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact not_prime_of_hasFactor hv t ht

private theorem le_of_prime_dvd_prod {v B : ℕ} (hv : v.Prime) :
    ∀ L : List ℕ, (∀ x ∈ L, 0 < x ∧ x ≤ B) → v ∣ L.prod → v ≤ B
  | [], _, h => by
      rw [List.prod_nil, Nat.dvd_one] at h
      exact absurd h hv.ne_one
  | x :: t, hL, h => by
      rw [List.prod_cons] at h
      rcases hv.dvd_mul.mp h with hx | ht
      · exact (Nat.le_of_dvd (hL x List.mem_cons_self).1 hx).trans (hL x List.mem_cons_self).2
      · exact le_of_prime_dvd_prod hv t (fun y hy => hL y (List.mem_cons_of_mem _ hy)) ht

private theorem not_prime_of_gcd {v P B : ℕ} (hv : v.Prime) (hB : B < v)
    (L : List ℕ) (hP : P = L.prod) (hL : ∀ x ∈ L, 0 < x ∧ x ≤ B) (hg : 1 < Nat.gcd v P) : False := by
  rcases (Nat.dvd_prime hv).mp (Nat.gcd_dvd_left v P) with h1 | hEq
  · omega
  · have hle := le_of_prime_dvd_prod hv L hL (hP ▸ hEq ▸ Nat.gcd_dvd_right v P)
    omega

private theorem hM7 : (105 : ℕ) = ([3, 5, 7] : List ℕ).prod := by decide +kernel
private theorem hL7 : ∀ x ∈ ([3, 5, 7] : List ℕ), 0 < x ∧ x ≤ 7 := by decide
private theorem hM47 : (307444891294245705 : ℕ) = ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ).prod := by decide +kernel
private theorem hL47 : ∀ x ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47] : List ℕ), 0 < x ∧ x ≤ 47 := by decide
private theorem hM499 : (62423262560583236445063884922828353479917350883776658339787671187864303340718122976851763739386728349367658265960803748319242442708370014514271302946930727872656968737135830828274115079532598206619134320445 : ℕ) = smallPrimes.prod := by decide +kernel
private theorem hL499 : ∀ x ∈ smallPrimes, 0 < x ∧ x ≤ 499 := by decide

private theorem checkJ_spec (f : Frame) (F : List ℕ) (N' d : ℕ) :
    ∀ (k j : ℕ), checkJ f F N' d k = true → j < k →
      f.N < 5 ^ j * d ∨ candOk f.X f.Y F N' (2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1) = true
  | 0, _, _, hj => by omega
  | k + 1, j, hchk, hj => by
    simp only [checkJ, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    by_cases hjk : j = k
    · subst hjk; exact hchk.1
    · exact checkJ_spec f F N' d k j hchk.2 (by omega)

private theorem checkSubProds_spec (f : Frame) (F : List ℕ) (N' : ℕ) :
    ∀ (l : List ℕ) (acc d : ℕ), (∀ c ∈ l, c.Prime) →
      checkSubProds f F N' l acc = true → d ∣ l.prod →
      f.N < d * acc ∨ checkJ f F N' (d * acc) (f.ll + 1) = true
  | [], acc, d, _, hchk, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd, one_mul]
    exact Or.inr hchk
  | c :: t, acc, d, hl, hchk, hd => by
    simp only [checkSubProds, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at hchk
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ t.prod := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
      have hd'pos : 0 < d' := Nat.pos_of_dvd_of_pos hd' (List.prod_pos fun x hx => (ht x hx).pos)
      rcases hchk.2 with hgt | hsub
      · left
        have h1 : c * acc ≤ d' * (c * acc) := Nat.le_mul_of_pos_left _ hd'pos
        have h2 : d' * (c * acc) = c * d' * acc := by ring
        omega
      · have hres := checkSubProds_spec f F N' t (c * acc) d' ht hsub hd'
        rwa [show d' * (c * acc) = c * d' * acc by ring] at hres
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact checkSubProds_spec f F N' t acc d ht hchk.1 (Nat.Coprime.dvd_of_dvd_mul_right hcop hd)

private theorem extend_holds {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (F : List ℕ) (N' : ℕ) (hchk : winOk f F N' = true) : (f.setN N').Holds P := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  dsimp only [Frame.Holds, Frame.setN]
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_, hOX, hOn, hOcov, hsp, hxp, hled⟩
  by_cases hpN : p < f.N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, Nat.blt_eq] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ f.O := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ f.X := hcl c hcP (by omega)
    refine hOcov c hcX (fun x hx hcx => ?_) ⟨p, hp, hcp⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ f.O.prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hchkJ := checkSubProds_spec f F N' f.O 1 d
    (fun c hc => (C.hP c (hXP c (hOX c hc))).1) hall hdD
  rw [mul_one] at hchkJ
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < f.ll + 1 := by
    by_contra hj
    have h1 : 5 ^ (f.ll + 1) ∣ ∏ q ∈ ({p} : Finset ℕ), (q + 1) := by
      rw [Finset.prod_singleton]
      exact (pow_dvd_pow 5 (by omega)).trans hjdvd
    exact hled {p} (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX) h1
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ f.N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  rcases hchkJ with hNd | hchkJ
  · have hd_le : d ≤ 5 ^ j * d := Nat.le_mul_of_pos_left d (by positivity)
    omega
  rcases checkJ_spec f F N' d (f.ll + 1) j hchkJ hjL with hlt | h1
  · omega
  · have hv : 2 ^ (Nat.log2 (f.N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, memL_eq_true] at h1
    rcases h1 with (((((h1 | ⟨hb, hg⟩) | ⟨hb, hg⟩) | ⟨hb, hg⟩) | h1) | h1) | h1
    · omega
    · exact not_prime_of_gcd hpp hb [3, 5, 7] hM7 hL7 hg
    · exact not_prime_of_gcd hpp hb [3,5,7,11,13,17,19,23,29,31,37,41,43,47] hM47 hL47 hg
    · exact not_prime_of_gcd hpp hb smallPrimes hM499 hL499 hg
    · exact not_prime_of_hasFactor hpp F h1
    · exact hpX h1
    · exact hY p h1 hp

-- Section 5. Mersenne-tight lower bound and upper contradiction.

private theorem not_prime_of_dvd {a b : ℕ} (ha : 1 < a) (hab : a < b) (hd : a ∣ b) : ¬ b.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem not_prime_mersenne_even {k : ℕ} (hk : 4 ≤ k) (he : k % 2 = 0) : ¬ (2 ^ k - 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
  have h4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3 : 3 ∣ 2 ^ (2 * t) - 1 := by
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    have hmod := h4 t
    have hpos : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hlt : 3 < 2 ^ (2 * t) - 1 := by
    have : 2 ^ 4 ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact not_prime_of_dvd (by norm_num) hlt h3

private theorem mersenne_mem_of_lt_62 {k : ℕ} (hk : k < 62) (hp : (2 ^ k - 1).Prime) :
    2 ^ k - 1 ∈ mersennes := by
  by_cases he : k % 2 = 0 ∧ 4 ≤ k
  · exact absurd hp (not_prime_mersenne_even he.2 he.1)
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 ∨ k = 27 ∨ k = 29 ∨ k = 31 ∨ k = 33 ∨ k = 35 ∨ k = 37 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 45 ∨ k = 47 ∨ k = 49 ∨ k = 51 ∨ k = 53 ∨ k = 55 ∨ k = 57 ∨ k = 59 ∨ k = 61 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hp
  · norm_num at hp
  · decide
  · decide
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 47) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 233) (by norm_num) (by norm_num) (by norm_num))
  · decide
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 31) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 223) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 13367) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 431) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 2351) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 127) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 6361) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 23) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 7) (by norm_num) (by norm_num) (by norm_num))
  · exact absurd hp (not_prime_of_dvd (a := 179951) (by norm_num) (by norm_num) (by norm_num))
  · decide

private theorem findMersenne_ge (X Y : List ℕ) (N : ℕ) : ∀ l : List ℕ, N ≤ findMersenne X Y N l
  | [] => by
    unfold findMersenne
    split_ifs with h
    · exact le_rfl
    · have : ¬ 2305843009213693952 ≤ N := fun hle => h (Nat.ble_eq.mpr hle)
      omega
  | m :: t => by
    unfold findMersenne
    split_ifs with h
    · simp only [Bool.and_eq_true, Nat.ble_eq] at h
      exact h.1.1
    · exact findMersenne_ge X Y N t

private theorem nextMersenne_ge (X Y : List ℕ) (N : ℕ) : N ≤ nextMersenne X Y N :=
  findMersenne_ge X Y N mersennes

private theorem findMersenne_le_mem (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqX : q ∉ X) (hqY : q ∉ Y) :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → q ∈ l → findMersenne X Y N l ≤ q
  | [], _, hq => by simp at hq
  | m :: t, hs, hq => by
    unfold findMersenne
    split_ifs with h
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact le_rfl
      · exact (List.pairwise_cons.mp hs).1 q hqt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exfalso
        apply h
        simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
        refine ⟨⟨hqN, ?_⟩, ?_⟩
        · cases hm : memL q X
          · rfl
          · exact absurd ((memL_eq_true q X).mp hm) hqX
        · cases hm : memL q Y
          · rfl
          · exact absurd ((memL_eq_true q Y).mp hm) hqY
      · exact findMersenne_le_mem X Y N q hqN hqX hqY t (List.pairwise_cons.mp hs).2 hqt

private theorem findMersenne_le_big (X Y : List ℕ) (N q : ℕ) (hqN : N ≤ q) (hqbig : 2305843009213693952 ≤ q) :
    ∀ l : List ℕ, (∀ m ∈ l, m ≤ 2305843009213693951) → findMersenne X Y N l ≤ q
  | [], _ => by
    unfold findMersenne
    split_ifs <;> omega
  | m :: t, hle => by
    unfold findMersenne
    split_ifs
    · exact (hle m List.mem_cons_self).trans (by omega)
    · exact findMersenne_le_big X Y N q hqN hqbig t (fun x hx => hle x (List.mem_cons_of_mem _ hx))

private theorem nextMersenne_le {X Y : List ℕ} {N q : ℕ} (hq : q.Prime) (hqN : N ≤ q)
    (hqX : q ∉ X) (hqY : q ∉ Y) (hpow : ∃ k, q + 1 = 2 ^ k) : nextMersenne X Y N ≤ q := by
  obtain ⟨k, hk⟩ := hpow
  have hqeq : q = 2 ^ k - 1 := by omega
  by_cases hk62 : k < 62
  · have hmem : q ∈ mersennes := hqeq ▸ mersenne_mem_of_lt_62 hk62 (hqeq ▸ hq)
    have hsort : mersennes.Pairwise (· ≤ ·) := by decide
    exact findMersenne_le_mem X Y N q hqN hqX hqY mersennes hsort hmem
  · have hbig : 2305843009213693952 ≤ q := by
      have h1 : 2 ^ 62 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h1
      omega
    have hle : ∀ m ∈ mersennes, m ≤ 2305843009213693951 := by decide
    exact findMersenne_le_big X Y N q hqN hbig mersennes hle

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : upOk f = true) : False := by
  obtain ⟨hXP, hXn, -, -, -, -, -, hsp, hxp, -⟩ := h
  simp only [upOk, Nat.ble_eq] at hchk
  rw [hsp, hxp] at hchk
  have hF : f.X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ f.X.toFinset, p ≤ ∏ p ∈ P \ f.X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ f.X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd f.X := by
    unfold succProd
    exact List.prod_pos fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ f.X.toFinset, p) * f.X.prod)
        = 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, p) * (1250 * f.X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * (626 * succProd f.X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ f.X.toFinset, (p + 1)) * succProd f.X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

private theorem if_ble_eq_max (a b : ℕ) : (if Nat.ble a b then b else a) = max a b := by
  split_ifs with h
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm
  · have : ¬ a ≤ b := fun hab => h (Nat.ble_eq.mpr hab)
    exact (max_eq_left (by omega)).symm

private theorem openDen_pos (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, 0 < openDen N O
  | [] => by simp [openDen]
  | c :: t => by
    rw [openDen, if_ble_eq_max]
    exact Nat.mul_pos (by omega) (openDen_pos N hN t)

private theorem open_prod_eq (N : ℕ) (hN : 5 ≤ N) : ∀ O : List ℕ, O.Nodup →
    ∏ c ∈ O.toFinset, (((max N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max N (2 * c - 1) : ℕ) : ℚ) - 1) =
      (openNum N O : ℚ) / (openDen N O : ℚ)
  | [], _ => by simp [openNum, openDen]
  | c :: t, hn => by
    obtain ⟨hc, ht⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hc), open_prod_eq N hN t ht]
    rw [openNum, openDen, if_ble_eq_max]
    have h1 : 1 ≤ max N (2 * c - 1) := by omega
    have hsub : ((max N (2 * c - 1) - 1 : ℕ) : ℚ) = ((max N (2 * c - 1) : ℕ) : ℚ) - 1 :=
      Nat.cast_sub h1
    have hpos1 : (0 : ℚ) < ((max N (2 * c - 1) : ℕ) : ℚ) - 1 := by
      have : (5 : ℚ) ≤ (max N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 5 ≤ max N (2 * c - 1))
      linarith
    have hpos2 : (0 : ℚ) < (openDen N t : ℚ) := by exact_mod_cast openDen_pos N hN t
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hsub]
    field_simp

private theorem one_le_finset_prod {α : Type*} {s : Finset α} {f : α → ℚ}
    (h1 : ∀ x ∈ s, (1 : ℚ) ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1a := h1 a (Finset.mem_insert_self a t)
    have h1t := ih fun x hx => h1 x (Finset.mem_insert_of_mem hx)
    nlinarith

private theorem prod_le_prod_of_subset_one_le {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℚ} (hst : s ⊆ t) (h1 : ∀ x ∈ t, (1 : ℚ) ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hs0 : (0 : ℚ) ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (h1 x (hst hx))
  have hdiff : (1 : ℚ) ≤ ∏ x ∈ t \ s, f x := one_le_finset_prod fun x hx => h1 x (Finset.sdiff_subset hx)
  rw [← Finset.prod_sdiff hst]
  calc ∏ x ∈ s, f x = 1 * ∏ x ∈ s, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ t \ s, f x) * ∏ x ∈ s, f x := mul_le_mul_of_nonneg_right hdiff hs0

private theorem final_ineq {S Pi M ON OD mz ll : ℕ}
    (hM : 5 ≤ M) (hPi : 0 < Pi) (hOD : 0 < OD) (hmz : 5 ≤ mz)
    (h : 213016761692507478128072504252286900372082 * S * (M + 1) * ON * (mz + 1) ^ ll <
      425352958651173079329218259289710264320000 * Pi * (M - 3) * OD * (mz - 1) ^ ll) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) < 2 := by
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  have hM3 : ((M - 3 : ℕ) : ℚ) = (M : ℚ) - 3 := Nat.cast_sub (by omega)
  have hmz1 : ((mz - 1 : ℕ) : ℚ) = (mz : ℚ) - 1 := Nat.cast_sub (by omega)
  push_cast at hq
  rw [hM3, hmz1] at hq
  have hMpos : (0 : ℚ) < (M : ℚ) - 3 := by
    have : (5 : ℚ) ≤ M := by exact_mod_cast hM
    linarith
  have hmzpos : (0 : ℚ) < (mz : ℚ) - 1 := by
    have : (5 : ℚ) ≤ mz := by exact_mod_cast hmz
    linarith
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hODq : (0 : ℚ) < OD := by exact_mod_cast hOD
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((ON : ℚ) / OD) * (((mz : ℚ) + 1) / ((mz : ℚ) - 1)) ^ ll *
      (((M : ℚ) + 1) / ((M : ℚ) - 3)) =
      (213016761692507478128072504252286900372082 * S * (M + 1) * ON * ((mz : ℚ) + 1) ^ ll) /
        ((425352958651173079329218259289710264320000 / 2 : ℚ) * Pi * ((M : ℚ) - 3) * OD * ((mz : ℚ) - 1) ^ ll) := by
    rw [div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {f : Frame}
    (h : f.Holds P) (hchk : lowOk f = true) : False := by
  obtain ⟨hXP, hXn, hY, hcl, hOX, hOn, hOcov, hsp, hxp, hled⟩ := h
  simp only [lowOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  rw [hsp, hxp] at hnum
  have hmz_eq : (if 9 ≤ f.N then f.N else 9) = max f.N 9 := by split_ifs <;> omega
  rw [hmz_eq] at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hn5 : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ f.X), q ∉ f.X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ f.X), f.N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hn5 hcN, C.s1 _ hc hc2 (hn5 hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ f.X), g q ∈ P.filter (fun p => p ∉ f.X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ f.X)).card
    (P.filter (fun p => p ∉ f.X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ f.X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ f.X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ f.X) := fun q hq => by
    rw [← hRdef] at hq; exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ f.O := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ f.X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine hOcov (g q) hcX (fun x hx hcx => ?_) ⟨q, hqP, (hg q).1⟩
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := by
    have hstep1 : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ q ∈ R.filter (fun q => g q ≠ 1),
          (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1) fun q hq => ?_
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, -, -, -, h2c⟩ := hgp q (hRP q hqR) h1
      have hqN := hQN q (hRQ q hqR)
      exact B_anti (by omega) (max_le hqN (by omega))
    have hinj : Set.InjOn g ((R.filter (fun q => g q ≠ 1) : Finset ℕ) : Set ℕ) := by
      intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
    have hstep2 : ∏ q ∈ R.filter (fun q => g q ≠ 1),
        (((max f.N (2 * g q - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * g q - 1) : ℕ) : ℚ) - 1) =
        ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) :=
      (Finset.prod_image (f := fun c => (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1))
        (fun a ha b hb he => hinj ha hb he)).symm
    have hsub : (R.filter (fun q => g q ≠ 1)).image g ⊆ f.O.toFinset := by
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp hq
      exact List.mem_toFinset.mpr (hA q hqR h1)
    have hstep3 : ∏ c ∈ (R.filter (fun q => g q ≠ 1)).image g,
        (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) ≤
        ∏ c ∈ f.O.toFinset,
          (((max f.N (2 * c - 1) : ℕ) : ℚ) + 1) / (((max f.N (2 * c - 1) : ℕ) : ℚ) - 1) := by
      refine prod_le_prod_of_subset_one_le hsub fun c _ => ?_
      have hc2 : (2 : ℚ) ≤ (max f.N (2 * c - 1) : ℕ) := by exact_mod_cast (by omega : 2 ≤ max f.N (2 * c - 1))
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [← open_prod_eq f.N hN5 f.O hOn]
    exact (hstep1.trans_eq hstep2).trans hstep3
  set Bset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)
  have hBsub : Bset ⊆ P := fun q hq => hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ Bset, q ∉ f.X := fun q hq => hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hcardB : Bset.card ≤ f.ll := by
    by_contra hgt
    have hpow : 5 ^ Bset.card ∣ ∏ q ∈ Bset, (q + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
    exact hled Bset hBsub hBX ((pow_dvd_pow 5 (by omega : f.ll + 1 ≤ Bset.card)).trans hpow)
  have hmz5 : 5 ≤ max f.N 9 := by omega
  have hBmz : (1 : ℚ) ≤ ((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ) := by
    have : (5 : ℚ) ≤ (max f.N 9 : ℕ) := by exact_mod_cast hmz5
    rw [le_div_iff₀ (by linarith)]; linarith
  have hprodB : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll := by
    have h1 : ∏ q ∈ Bset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ∏ _q ∈ Bset, (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) := by
      refine Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) fun q hq => ?_
      have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hq5 := (Finset.mem_filter.mp hq).2
      have hqN := hQN q (hRQ q hqR)
      have hq2 := two_mul_le (by norm_num) (by norm_num) (C.hP q (hRP q hqR)).1 (C.hP q (hRP q hqR)).2 hq5
      exact B_anti (by omega) (max_le hqN (by omega))
    rw [Finset.prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ hBmz hcardB)
  set Cset := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1)
  have hpowC : ∀ q ∈ Cset, ∃ k, q + 1 = 2 ^ k := fun q hq => by
    obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq1
    refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
    have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
    rw [Finset.mem_singleton] at this
    exact hzq (this ▸ hcd)
  have hM5 : 5 ≤ nextMersenne f.X f.Y f.N := hN5.trans (nextMersenne_ge f.X f.Y f.N)
  have hprodC : ∏ q ∈ Cset, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3) := by
    refine tail_bound _ _ (nextMersenne f.X f.Y f.N) rfl (by omega) (fun q hq => ?_) (fun q hq q' hq' hlt => ?_)
    · have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hqP := hRP q hqR
      exact nextMersenne_le (C.hP q hqP).1 (hQN q (hRQ q hqR)) (hQX q (hRQ q hqR))
        (fun hqY => hY q hqY hqP) (hpowC q hq)
    · obtain ⟨k, hk⟩ := hpowC q hq
      obtain ⟨k', hk'⟩ := hpowC q' hq'
      have hkk : k < k' := by
        by_contra hge
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
        omega
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
      rw [pow_succ] at this
      omega
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
      (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
      (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    have hAB0 : (0 : ℚ) ≤ (openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hB0 : (0 : ℚ) ≤ (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll :=
      pow_nonneg (le_trans zero_le_one hBmz) _
    refine mul_le_mul (mul_le_mul hprodA hprodB ?_ hAB0) hprodC ?_ (mul_nonneg hAB0 hB0)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ f.X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ f.X) = f.X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ f.X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list f.X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hfin := final_ineq hM5 (List.prod_pos hXpos) (openDen_pos f.N hN5 f.O) hmz5 hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd f.X : ℚ) / (f.X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ)) *
        ((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
        (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
        (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)) ≤
        (succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3))) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd f.X : ℚ) / (f.X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ f.X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd f.X : ℚ) / (f.X.prod : ℚ) *
          (((openNum f.N f.O : ℚ) / (openDen f.N f.O : ℚ)) *
           (((max f.N 9 : ℕ) + 1 : ℚ) / ((max f.N 9 : ℕ) - 1 : ℚ)) ^ f.ll *
           (((nextMersenne f.X f.Y f.N : ℚ) + 1) / ((nextMersenne f.X f.Y f.N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Recursive tree soundness (no stack copying).

private theorem setN_self (f : Frame) : f.setN f.N = f := rfl

private theorem chk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (f : Frame), chk t f = true → f.Holds P → False
  | T.u, f, h, hf => up_kill C hf h
  | T.l, f, h, hf => low_kill C hf h
  | T.e t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf [] (2 * f.N - 1) h.1)
  | T.d F t, f, h, hf => by
    simp only [chk, Bool.and_eq_true] at h
    exact chk_sound C t (f.setN (2 * f.N - 1)) h.2 (extend_holds C hf F (2 * f.N - 1) h.1)
  | T.s p t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf [] p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)
  | T.b p F t1 t2, f, h, hf => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨hwin, ⟨⟨hpX, hpll⟩, ht1⟩, ht2⟩ := h
    have hpX' : p ∉ (f.setN p).X := fun hm => by
      have := (memL_eq_true p (f.setN p).X).mpr hm
      rw [hpX] at this; exact Bool.false_ne_true this
    have hf' : (f.setN p).Holds P := by
      rcases hwin with heq | hwin
      · rw [heq, setN_self]; exact hf
      · exact extend_holds C hf F p hwin
    by_cases hpP : p ∈ P
    · exact chk_sound C t1 ((f.setN p).incl p) ht1 (incl_holds hf' p hpP hpX' hpll)
    · exact chk_sound C t2 ((f.setN p).excl p) ht2 (excl_holds hf' p hpP)


-- Section 7. Certified search tree for H1.

def p0 := 4194271
def p1 := 1048573
def p2 := 524287
def p3 := 2147483647
def p4 := 16777183
def p5 := 131071
def p6 := 9241
def p7 := 2096893
def p8 := 33554167
def p9 := 1048447
def p10 := 1613407
def p11 := 699007
def p12 := 2647
def p13 := 7995391
def p14 := 3405823
def p15 := 1531
def p16 := 2147477503
def p17 := 16381
def p18 := 31981567
def p19 := 1447
def p20 := 11184127
def p21 := 262111
def p22 := 5197
def p23 := 25814527
def p24 := 22368253
def p25 := 15990781
def p26 := 3995647
def p27 := 31231
def p28 := 1471
def p29 := 832569343
def p30 := 567943
def p31 := 54493183
def p32 := 1685503
def p33 := 25471
def p34 := 67108351
def p35 := 4579327
def p36 := 21407
def p37 := 8191
def p38 := 1132447
def p39 := 524221
def p40 := 8588877823
def p41 := 22368223
def p42 := 4543543
def p43 := 1994623
def p44 := 499711
def p45 := 2288287
def p46 := 15583
def p47 := 9087103
def p48 := 7928863
def p49 := 1134871
def p50 := 1069
def p51 := 536866807
def p52 := 13631383
def p53 := 8941
def p54 := 2731
def p55 := 17479327
def p56 := 249727
def p57 := 63963007
def p58 := 26407
def p59 := 33548287
def p60 := 6758431
def p61 := 20983
def p62 := 52813
def p63 := 4261412863
def p64 := 1320421
def p65 := 1689607
def p66 := 283111
def p67 := 660607
def p68 := 33292033
def p69 := 571903
def p70 := 36612607
def p71 := 2664967
def p72 := 851863
def p73 := 12703
def p74 := 34141
def p75 := 6367
def p76 := 2131
def p77 := 16374560767
def p78 := 109051903
def p79 := 5503
def p80 := 1283
def p81 := 2017
def p82 := 104328703
def p83 := 255721471
def p84 := 12984703
def p85 := 15493
def p86 := 1381
def p87 := 2343206911
def p88 := 255852511
def p89 := 90166183
def p90 := 10659871
def p91 := 15607
def p92 := 1013
def p93 := 1023410041
def p94 := 2181217
def p95 := 1249
def p96 := 213137752063
def p97 := 8186956801
def p98 := 206499967
def p99 := 327553
def p100 := 532610821
def p101 := 108161023
def p102 := 1321213
def p103 := 335743
def p104 := 203767
def p105 := 499423
def p106 := 139845631
def p107 := 436206367
def p108 := 5366191681
def p109 := 127926013
def p110 := 511705021
def p111 := 511703623
def p112 := 63463423
def p113 := 80545741
def p114 := 13520383
def p115 := 167863
def p116 := 137422045183
def p117 := 297587101687
def p118 := 3489634303
def p119 := 4091543551
def p120 := 559280767
def p121 := 5591041
def p122 := 1664933041
def p123 := 1022757121
def p124 := 413032447
def p125 := 127860223
def p126 := 36315871
def p127 := 811561
def p128 := 2727528871
def p129 := 144953257
def p130 := 511442941
def p131 := 167781223
def p132 := 139809217
def p133 := 27046681
def p134 := 69910111
def p135 := 73203583
def p136 := 9059551
def p137 := 8762023
def p138 := 2795521
def p139 := 206132053
def p140 := 108973063
def p141 := 21319741
def p142 := 45083263
def p143 := 73225213
def p144 := 98417887
def p145 := 18174181
def p146 := 10738303
def p147 := 66572383
def p148 := 8724871
def p149 := 6819012675583
def p150 := 8796067856383
def p151 := 549686607871
def p152 := 17043546271
def p153 := 2046820351
def p154 := 3329866081
def p155 := 2885156863
def p156 := 280383391
def p157 := 834629623
def p158 := 396770533
def p159 := 145263361
def p160 := 34896391
def p161 := 73269247
def p162 := 27257983
def p163 := 42967423
def p164 := 37198387711
def p165 := 92341796863
def p166 := 4689231871
def p167 := 5499830143
open T in
set_option maxRecDepth 200000 in
private def tree_H1 : T :=
  (s 3 (e (s 7 (s 11 (s 13 (e (s 31 (s 43 (s 61 (s 103 (s 127 u (s 199 (e (s 397 u (s 487 u (s 823 (e (s 1951 u
  (e (s p79 (s p75 u (s p37 u (e (s p33 u (s p27 u (e (e (s p5 (e (s p99 (s p44 (s p2 (e l)
  l) (s p2 (e l) l)) (s p44 (s p2 (e l) l) (s p2 (e l) l)))) (e (s p99 l (s p44 l
  l))))))))))) (s p75 (s p37 u (e (s p61 (e (e (s p5 u (s p115 u (e (s p2 (e (s p1 (s p32
  (e (e l)) (e l)) (s p32 (e l) (e l)))) (e (s p32 l l)))))))) (s p27 (e (e (s p5 (e (s p66 (s
  p2 (e (s p1 (e l) (e l))) (e l)) (s p2 (e l) (e l)))) (e (s p66 (s p2 l l) (s p2 l
  l)))))) (e (e (s p5 (e (s p66 l l)) (e l)))))))) (s p37 (e (s p17 (s p61 u (s p33 u (s p27 u
  (e (e (s p5 (e (s p66 (s p44 (s p2 (e l) (e l)) (s p2 (e l) (e l))) (s p99 (s p103 (s
  p2 (e l) (e l)) (s p44 (s p2 (e l) (e l)) (s p2 (e l) (e l)))) (s p103 (s p2 (e l) (e l))
  (s p44 (s p2 (e l) (e l)) (s p2 (e l) (e l))))))) (e (s p66 (s p44 l l) (s p99 (s p103 l
  (s p44 l l)) (s p103 (s p2 l l) (s p44 (s p2 l l) (s p2 l l)))))))))))) (s p61 (s p33
  (e (e (s p5 u (s p115 u (s p104 u (s p21 u (e (s p2 u (b p9 [743] (s p32 u (s p7
  u (e (e (d [521] (d [643] l)))))) (s p32 (e (e (d [521] l))) (e (e l)))))))))))) (e (e (s p5 (s p115
  (s p21 (s p99 (s p39 (s p2 l l) (s p2 l l)) (s p39 (s p2 l l) (s p2 l l))) (s
  p99 (s p2 l l) (s p2 l l))) (s p21 (s p99 (s p39 l l) (s p39 l l)) (s p99 l (s
  p2 l l)))) (s p115 (s p21 (s p99 l l) (s p99 l l)) (s p21 l l)))))) (s p33 (s p27 (e (e
  (s p5 (s p104 (s p21 (s p66 u (s p39 u (s p2 u (e (s p38 u (s p32 (e (s p0 u
  (e (d [509] (d [761] (d [1213] (s p34 (s p89 u (s p82 u (s p129 u (s p156 (b
  p51 [p22] u (e (e (s p3 u (e (d [761] (d [1693] (e (d [1571] l))))))))) (b p51 [p22] (e
  (e (s p3 (d [23827] (d [p6] (e l))) (d [23827] (e l))))) (e (e (s p3 (d [23827] (d
  [p6,761] l)) (d [23827] l))))))))) (s p89 (s p82 u (e (e (s 721329463 (d [p53] (s p3 l
  l)) (d [p53] (s p3 l l)))))) (s p82 (s p129 (e (d [p22] (s p157 (d [p53] (s
  p3 (e (b p97 [p6] (e (e l)) (e (e l)))) (e (s p97 (e l) (e l))))) (d [p53] (s
  p3 (e (b p97 [p6] l l)) (e (s p97 l l))))))) (e (d [p22] (s p157 (d [p53] (s
  p3 l l)) (d [p53] (s p3 l l)))))) (s p129 (e (d [p22] (d [p53] l))) (s p156 (d
  [p22] (d [p53] l)) (d [p22] (d [p53] l))))))))))))) (e (s p0 (e (d [509] (d [643,761] l))) (e (d
  [509] (d [643,761] l))))))))))) (s p66 (s p2 u (s p9 u (e (e (s p0 (e (s p136 (d [p15] (s
  p8 l l)) (d [p15] l))) (e (s p136 (d [p15] l) (d [p15] l)))))))) (s p2 (s p9 (s p1
  (s p38 u (s p32 (s p7 u (e (s p0 u (e (d [509] (e (d [1213] (s p34 (b p82 [2137]
  u (s p129 u (s p156 (s p51 u (e (e (s p16 (s p3 u (e (s p40 u (d
  [761,1693] (e (d [1571] (e (s p116 (e (d [1511] l)) (e (d [1511] l)))))))))) (s p3 (e (b
  p40 [p6] u (d [761,1693] (e (d [1571] (e (s p116 (e (e l)) (e (e l))))))))) (e (s p40
  (d [761,1693] (e l)) (d [761,1693] (e l))))))))) (s p51 (e (e (s p16 (s p3 (d [23827] (b
  p40 [p6] (e l) (e l))) (d [23827] (s p40 l l))) (s p3 (d [23827] (b p40
  [p6,677] (e l) (e l))) (d [23827] (b p40 [677] l l)))))) (e (e (s p16 (s p3 (d [23827]
  (b p40 [p6] l l)) (d [23827] l)) (s p3 (d [23827] (b p40 [p6,677] l l)) (d [23827]
  l))))))))) (b p82 [2137] (s p129 (e (e (s p157 (d [p53] (s p16 (s p3 (e (b
  p97 [p6] (s p40 (e (e (d [937] (e l)))) (e (e (d [937] l)))) (s p40 (e (e (d [1571]
  l))) (e (e (d [1571] l)))))) (e (s p97 (s p40 (e l) (e l)) (s p40 (e l) (e l))))) (s
  p3 (e (b p97 [p6] (s p40 (e (e l)) (e l)) (s p40 (e (e l)) (e l)))) (e (s
  p97 l (s p40 (e l) (e l))))))) (d [p53] (s p16 (s p3 (e (b p97 [p6] l
  (s p40 (e l) (e l)))) (e (s p97 l l))) (s p3 (e (b p97 [p6] l l)) (e (s
  p97 l l)))))))) (e (e (s p157 (d [p53] (s p16 (s p3 l l) (s p3 l l))) (d
  [p53] (s p16 l l)))))) (s p129 (e (e (d [p53] (s p16 l l)))) (s p156 (e (d [p53]
  l)) (e (d [p53] l))))))))))))) (s p7 (e (s p0 u (e (d [509] (d [643] (d [1213] (s p34 (s
  p82 (e l) (e l)) (s p82 (e l) (e l))))))))) (e (s p0 (e (d [509] (d [643] (s p8 (e l)
  (e l))))) (e (d [509] (d [643] l)))))))) (s p38 (s p7 (e (s p0 u (e (e (s p4 (e (s
  36238303 (s p34 (s p82 (e l) (e l)) (s p82 l l)) (s p34 (s p82 l l) (s p82 l
  l)))) (e (s 36238303 (s p34 (s p82 l l) (s p82 l l)) (s p34 l l)))))))) (e (s p0 (e
  (e (s p4 (s p8 l l) (s p8 l l)))) (e (e (s p4 (e l) (e l))))))) (s p32 (s p7
  (e (s p0 (e (d [509] (s p4 (s p8 (e (s p82 l l)) (e (s p82 l l))) (s p8 (e
  l) (e l))))) (e (d [509] (s p4 (e l) (e l)))))) (e (s p0 (e (d [509] (s p4 (s p8 l l)
  (s p8 l l)))) (e (d [509] l))))) (s p7 (e (s p0 (e (d [509] l)) (e (d [509] l)))) (e (s
  p0 (e (d [509] l)) (e (d [509] l)))))))) (s p1 (s p38 (e (s p0 (e (d [p15] (e l))) (e (d
  [p15] (e l))))) (s p32 (e (s p0 (e (d [509,p15] (e l))) (e (d [509,p15] l)))) (e (s p0 (e (d
  [509,p15] l)) (e (d [509,p15] l)))))) (s p38 (e (s p0 (e (d [p15] l)) (e l))) (s p32 (e (s
  p0 (e l) (e l))) (e (s p0 (e l) (e l))))))) (s p9 (s p38 (s p7 (e (s p0 (e l) (e
  l))) (e l)) (s p32 (s p7 (e (s p0 (e l) (e l))) (e l)) (s p7 (e l) (e l)))) (s p38 (e
  (s p0 l l)) (s p32 (e l) (e l))))))) (s p21 (s p66 (s p39 (s p2 u (d [743] (e (s p0
  u (e (s p136 u (d [521,p19] (e (s p34 (e (e l)) (e l)))))))))) (s p2 (d [743] (s p1 u (e (s
  p0 u (e (s p136 u (b p4 [521] (d [761] (s p34 (e (e (d [p22] (s p51 (s 579811327 (e
  (s p3 (d [587] (d [p6] (e l))) (d [587] (e l)))) (e (s p3 (d [2129,587] (d [p6] l)) (d
  [2129,587] l)))) (s 579811327 (e (s p3 (d [587] (d [p6,761] l)) (d [587] l))) (e (s p3 (d
  [2129,587] l) (d [2129,587] l)))))))) (e (e (d [p22] (s 579811327 (d [p53] l) (d [p53] l))))))) (d [761] (s
  p34 (e (e l)) (e (e l))))))))))) (d [743] (e (s p0 (e l) (e l)))))) (s p39 (s p2 (d [743] (s
  p1 (s p38 u (s p32 (e (s p0 u (e (s p137 (d [p19] (e (s p34 (e (e (e l))) (e (e (e
  l)))))) (d [509,521,p19] (e (b p34 [1213] (e l) (e l)))))))) (e (s p0 (e (s p137 (d [p19] (b
  p8 [643] l l)) (d [509,521,p19] (b p8 [643] l l)))) (e (s p137 (d [p19] (d [643] l)) (d
  [509,521,p19] (d [643] l)))))))) (s p38 (e (s p0 (e (d [521,p19] (s p4 (s p8 l l) (s
  p8 l l)))) (e (d [521,p19] l)))) (s p32 (e (s p0 (e (s p137 (b p4 [p19] l l) (b
  p4 [509,521,p19] l l))) (e (s p137 (b p4 [p19] l l) (b p4 [509,521,p19] l l))))) (e (s
  p0 (e (s p137 l (b p4 [509,521,p19] l l))) (e l))))))) (d [743] (s p38 (e (s p0 l l))
  (s p32 (e (s p0 l l)) (e l))))) (s p2 (d [743] (s p1 (s p38 (e (s p0 (e l) (e l)))
  (s p32 (e (s p0 (e l) (e l))) (e (s p0 (e l) (e l))))) (s p38 (e (s p0 (e l) (e l))) (s
  p32 (e (s p0 (e l) (e l))) (e (s p0 l l)))))) (d [743] (s p38 (e l) (s p32 (e l) (e
  l))))))) (s p66 (s p2 (b p9 [743] (s p1 (s p7 (e (s p0 (e (s p136 (d [521] l) (d
  [521] l))) (e l))) (e (s p0 (e l) (e l)))) (s p7 (e (s p0 (e l) (e l))) (e l))) (s p1 (e
  (s p0 l l)) (e (s p0 l l)))) (b p9 [743] (e l) (e l))) (s p2 (b p9 [743] (s p1 (s
  p38 (s p7 (e l) (e l)) (s p32 (s p7 (e l) (e l)) (s p7 (e l) (e l)))) (s p38 (s
  p7 (e l) (e l)) (s p32 (s p7 (e l) (e l)) (s p7 (e l) (e l))))) (s p1 (s p38 (e l)
  (s p32 (e l) (e l))) (s p38 (e l) (s p32 (e l) (e l))))) (b p9 [743] (s p38 l (s p32
  l l)) (s p38 l (s p32 l l))))))) (s p104 (s p21 (s p66 (s p39 (s p2 (e (s p1 u (e
  (e (e (s p136 (b p4 [p19] l l) (b p4 [p19] l l))))))) (e (e (e l)))) (s p2 (e (s p1
  (e (e (e l))) (e (e l)))) (e (e l)))) (s p39 (s p2 (e (s p1 (s p38 (e (e l)) (s p32 (e (e
  l)) (e (e l)))) (s p38 (e (e l)) (s p32 (e l) (e l))))) (e (s p38 (e l) (s p32 l l)))) (s
  p2 (e (s p1 (s p38 (e l) (s p32 (e l) (e l))) (s p38 (e l) (s p32 (e l) (e l))))) (e
  (s p38 l (s p32 l l)))))) (s p66 (s p2 (s p9 (s p1 (s p7 (e l) (e l)) (s p7
  l l)) (s p1 (e l) (e l))) (s p9 l l)) (s p2 (s p9 (s p1 (s p38 l (s p32 l l))
  (s p38 l (s p32 l l))) (s p1 (s p38 l (s p32 l l)) (s p38 l (s p32 l l)))) (s
  p9 l l)))) (s p21 (s p66 (s p39 (s p2 (d [743] (s p1 (e l) (e l))) (d [743] l)) (s
  p2 (d [743] (s p1 (e l) (e l))) (d [743] l))) (s p39 (s p2 (d [743] (s p1 (s p38 l (s
  p32 l l)) (s p38 l (s p32 l l)))) (d [743] l)) (s p2 (d [743] (s p1 (s p38 l l) (s
  p38 l l))) (d [743] l)))) (s p66 (s p2 (b p9 [743] l l) (b p9 [743] l l)) (s p2 (b
  p9 [743] l l) (b p9 [743] l l)))))))) (e (e (s p5 (s p104 (s p21 (s p66 (s p44 l l)
  (s p103 (s p39 l l) (s p44 l l))) (s p66 (s p44 l l) (s p103 l (s p44 l l)))) (s p21 (s
  p66 (s p44 l l) (s p103 l (s p44 l l))) (s p66 (s p44 l l) (s p103 l (s p44 l l))))) (s
  p104 (s p21 l l) (s p21 l l)))))) (s p27 (e (e (s p5 (s p21 (s p66 l (s p99 l l)) (s
  p66 l (s p99 l l))) (s p21 l l)))) (e (e (s p5 (s p21 l l) l)))))))) (e (s p61 (s p33 (e
  (e l)) (e l)) (s p33 (s p27 (e (e l)) (e l)) (s p27 (e l) (e l))))))))))) (e (s 1951 (e (s p79 (s p75
  (s p37 (s 13183 (s p91 (s p17 (e (e l)) (e (e l))) (s p17 (e (e l)) (e l))) (s p91 (s p17 (e (e l))
  (e l)) (s p17 (e l) (e l)))) (s 13183 (s p91 l l) (s p91 l l))) (s p37 (s 13183 (s p91 (s p17 (s
  p33 l l) (s p33 l l)) (s p17 (s p33 l l) (s p33 l l))) (s p91 (s p17 (s p33 l l) (s p33 l
  l)) (s p17 (s p33 l l) (s p33 l l)))) (s 13183 l l))) (s p75 (s p37 (s 13183 (s p91 (s p17 (e l)
  (e l)) (s p17 (e l) (e l))) (s p91 (s p17 (e l) (e l)) (s p17 (e l) (e l)))) (s 13183 l l)) (s p37 (s
  13183 l l) (s 13183 l l))))) (e (s p79 (s p75 (s p37 (s 13183 l l) l) (s p37 l l)) (s p75 (s p37 l l) (s
  p37 l l)))))))))) (e (s 487 (s 823 (e (e (s p79 l l))) (e (e l))) (s 823 (e (s 1951 (e l) (s 3049 l l))) (e
  (s 1951 l l))))))) (s 127 (s 199 (e (s 397 (s 487 u (e (s 1117 u (s 1663 (s 1951 u (e (s p79 u (s p37 (s
  p73 u (s p85 u (s p17 u (s p61 u (s p27 u (s p74 u (e (s p5 u (s p21 (s p103 u (s p44
  u (s p39 u (s p2 u (s p11 u (s p64 u (s p10 (b p45 [991] u (b p14 [599] u (e (s
  p13 u (s p84 u (e (s p18 u (b p160 [761] u (s p70 u (s p31 u (b p89 [6607] u
  (d [9283] (e (d [p22] (s 1375207423 (s p3 (e (b p108 [p6] l l)) (e l)) (s p153 (s
  p3 (b p87 [p80] (d [p6] (e l)) (d [p6] (s p108 l l))) (b p87 [p80] (e l) (e
  l))) (s p3 (b p87 [p80,12823] (d [p6] l) (d [p6] l)) (b p87 [p80,12823] l (e
  l))))))))))))))))))) (s p65 (d [991] (e (s p13 u (e (e (s p18 (d [761] (s p89 u (s p106
  u (d [937] (d [p22] (s 581224807 u (s p29 u (s 1341547957 u (s p3 u (d [1879] (e (s 8948993761
  (e (e (e (e l)))) (e (s 23082543103 (d [1873] (d [153701] l)) (b p164 [1873,123941] (e l) (e
  l)))))))))))))))) (d [761] (b p89 [6607] (e (s p139 (e (s 721329463 l l)) (e (s 721329463 l l)))) (s
  p106 (s p139 (e l) (e l)) (s p139 (d [937] l) (d [937] l))))))))))) (b p45 [991] (e (b
  p13 [p81] (e (s p25 u (s p23 (d [761] (d [619] (e (s p88 (e l) (e l))))) (d [761] (d
  [619] (e l)))))) (e (s p23 (s p18 (d [761] (e l)) (d [761] l)) (s p18 (d [761] (e l)) (b
  p112 [761] l l)))))) (s p71 (s p14 u (e (e (d [907] (d [761] l))))) (s p14 (e (s p13 (s
  p20 (s p25 (s p24 (d [761] (e (e (d [937] (d [p22] (s p29 (e (s p3 l l)) (e
  l))))))) (d [761] (e (e (d [937] l))))) (s p24 (d [761] (d [619] (e l))) (d [761] (d [619] l)))) (s
  p25 (s p23 (d [761] (s p89 l (e l))) (d [761,p54] (s p89 l l))) (s p23 (d [761] (b
  p89 [619] l l)) (d [761,p54] (b p89 [619] l l))))) (s p90 (e (s p141 (d [761] (e l)) (d
  [761] l))) (s p20 (e (s p24 (s p18 (d [761] l) (d [761] l)) (s p18 (d [761] l) (d [761]
  l)))) (e (s p23 (s p18 l l) (s p18 (d [761,p54] l) (b p112 [761,p54] l l)))))))) (s
  p60 (s p13 (d [2113] (s p25 (e (d [761] l)) (e l))) (d [2113] (e l))) (s p13 (s p20 (s
  p25 (b p24 [907] (d [761] l) (d [761] l)) (b p24 [907] (d [761] l) (d [761] l))) (s p25 (b
  p23 [907] l (b p70 [761] l l)) (b p23 [907] l l))) (s p90 (d [907] l) (s p20 (s
  p84 (s p24 l l) (b p24 [907] l l)) (s p84 (s p23 l l) (b p23 [907] l
  l))))))))))))))))) (s p103 (s p2 u (s p9 (s p64 u (s p10 u (s p65 u (s p7 (s
  p14 u (s p60 u (e (b p23 [907] u (e (s p31 (e (e (s 341114887 (e (b p29 [10531] (e l)
  (s p122 l l))) (s p124 (e (e l)) (s p100 (s p29 (e l) (e l)) (s p29 (e l) (s
  p122 l l))))))) (e (e (s 341114887 l (s p124 l l)))))))))) (s p14 (e (e (s p23 (e l) (e
  l)))) (s p60 (e (d [2113] l)) (e (b p23 [907] l l)))))))) (s p64 (e (e (e (d [p76,p15] l)))) (s
  p10 (e (b p14 [599] (e (e (d [p15] l))) (e (e l)))) (s p65 (e (e (e l))) (e (s p14 (e (e l))
  (s p60 l (e l))))))))) (s p44 (s p2 (s p11 u (s p9 u (s p1 u (s p64 u (s p10 u
  (s p65 u (s p45 (e (d [p81] (b p4 [p15] (s p23 u (d [887] (s p57 (e (s p109 (e
  (s p124 (e (e (s p3 l l))) (e (s p29 (e (s p3 l l)) (e l))))) (e (s p124 (e l)
  (e l))))) (e (e (b p158 [9013] l l)))))) (s p23 (e (s p57 (e (s p109 (e (e l)) (e (e l))))
  (e (e l)))) (d [887] (s p57 (e (s p109 (e l) (e l))) (e (e l)))))))) (s p14 (e (s p20 (b
  p4 [p15] (s p24 (e (s p57 (e (s p109 (e (e (s p29 l l))) (e (e l)))) (e (e (b
  p158 [9013] l l))))) (e (s p57 (e (s p109 (e l) (e l))) (e (e l))))) (s p24 (e (s p57
  (e (s p109 (e l) (e l))) (e l))) (e (s p57 (e l) (e l))))) (b p4 [p15] (s p23 (s
  p142 (s p57 (e l) (e l)) (s p57 (e l) (e l))) (b p142 [887,p54] (s p57 (e l) (e l)) (s
  p57 (e l) (e l)))) (s p23 (s p142 (s p57 l l) (s p57 l l)) (b p142 [887,p54] (s
  p57 l l) (s p57 l l)))))) (s p60 (e (b p4 [2113,p15] (e (s p142 l l)) (e l))) (s
  p20 (b p4 [p15] (b p24 [907] (e l) (e l)) (b p24 [907] (e l) (e l))) (b p4 [p15]
  (b p23 [907] l (b p70 [887] l l)) (b p23 [907] l (b p70 [887] l l))))))))))))) (s p11
  (s p9 (s p64 u (s p7 u (s p14 u (e (e (b p41 [907] (e (s p31 u (s p57 u (e (e
  (b p158 [9013] (e (e (s p3 l l))) (e (s p29 (e (s p3 l l)) (e l))))))))) (e (s
  p31 (s p57 (e (s p109 (e (e (b p29 [p92] (e l) (e l)))) (e (e (b p29 [p92] l
  l))))) (e (e (b p158 [9013] l l)))) (s p57 (e (s p109 (e (e l)) (e (e l)))) (e (e l)))))))))))
  (s p64 (e (e (e (d [p76,p15] (s p41 (e l) (e l)))))) (e (s p14 (e (e (b p41 [p15] l l)))
  (e (e l)))))) (s p9 (s p64 (s p7 (e (e (b p20 [p76] (e (s p24 (e (s p57 (e l) (e
  l))) (e (s p57 l l)))) (e (e l))))) (e (e (b p20 [p76] l (e l))))) (s p10 (s p7 (s p45
  u (b p14 [599] (e (e (e (e (s p57 (e (s p109 (d [9283] l) (d [9283] l))) (e l)))))) (e (e (e
  l))))) (s p45 (d [599] (d [p81] (e (e l)))) (b p14 [599] (e (e (e l))) (e (e l))))) (s p65 (s
  p7 (e (e (e (e l)))) (e (e (e l)))) (s p7 (s p45 (e (d [p81] (e l))) (s p14 (e (s p20
  (e l) (e l))) (s p60 (e l) (s p20 l (d [907] l))))) (s p45 (e (d [p81] (e l))) (s p14 (e (s
  p20 l l)) (s p60 l (s p20 l l)))))))) (s p64 (e (e (e l))) (s p10 (s p45 (d [599] (d
  [p81] l)) (b p14 [599] (e l) (e l))) (s p65 (e (e l)) (s p45 (e (d [p81] l)) (s p14 (e l) (s
  p60 l l))))))))) (s p2 (s p11 (s p9 (s p1 u (s p64 u (b p7 [991] u (s p14 u
  (e (s p13 (e (s p25 u (s p4 u (b p41 [907] u (e (s p31 (d [619] (e (s p88 u (e
  (b p29 [p92] (e (s p3 (e (b p40 [p6,599] l l)) (e (b p40 [599] l l)))) (e (s
  p3 (e (b p40 [p6] l l)) (e l)))))))) (d [619] (e (s p88 (e (s p110 (b p29
  [p92] (s p93 l l) (s p93 l l)) (b p29 [p92] l l))) (e (b p29 [p92] l l)))))))))))
  (s p84 (s p4 (s p41 u (e (e (e (e (d [p92] (s p29 (e l) (e l)))))))) (s p41 (e (e
  (e (e (e l))))) (e (e (e l))))) (s p4 (b p41 [907] (s p18 (s p31 u (e (e (e (s p29
  (e l) (e l)))))) (s p31 (e (e (e (s p29 l l)))) (s p113 (e (e l)) (e (e l))))) (s p18 (s
  p31 (e (e (e l))) (e (e (e l)))) (s p31 (e (e l)) (s p113 (e l) (e l))))) (b p41 [907] (s
  p18 (s p31 (e (e (e l))) (e (e l))) (s p31 (e (e l)) (s p113 l (e l)))) (s p18 (s
  p31 (e (e l)) (e l)) (s p31 (e l) (s p113 l (e l))))))))))))) (s p1 (s p64 u (d [991]
  (s p14 u (e (s p13 (e (s p25 u (b p41 [p15,907] u (e (s p31 (d [619] (e (s p88 u
  (e (b p29 [p92] (e (s p16 (s p3 (d [33601] (d [p6,599] (s p77 l l))) (d
  [33601] (d [599] l))) (s p3 (d [33601] (d [p6,599] l)) (d [33601] (d [599] l))))) (e (s p16
  (s p3 (d [33601] (d [p6] l)) (d [33601] l)) (s p3 (d [33601] (d [p6] l)) (d [33601]
  l))))))))) (b p140 [619] (e (s p88 (e (s p110 (b p29 [p92] (s p93 (e (s
  p16 (s p3 (e l) (e l)) (s p3 (e l) (e l)))) (e (s p16 (s p3 (d [3833] l)
  l) (s p3 (d [3833] l) l)))) (s p93 (e (s p16 (s p3 l l) (s p3 l l))) (e
  (s p16 l l)))) (b p29 [p92] (e (s p16 l l)) (e l)))) (e (b p29 [p92] (e l) (e
  l))))) (e (s p88 (e (s p110 (b p29 [p92] l l) (b p29 [p92] l l))) (e (b p29
  [p92] l l)))))))))) (s p84 (b p41 [p15] (e (e (e (e (e l))))) (e (e (e l)))) (b p41
  [p15,907] (s p18 (s p31 (e (e (e l))) (s p140 (e l) (e l))) (s p31 (d [5821] (e l)) (b
  p113 [5821] l (s p140 l (e l))))) (s p18 (s p31 (e (e l)) (s p140 l l)) (s p31 (d
  [5821] l) (b p113 [5821] l (s p140 l l))))))))))) (s p64 (d [991] (e (s p13 (d [p76] (s
  p25 (b p4 [p15] (s p41 (e (e (e (e l)))) (e (e (e l)))) (s p41 (e (e (e l))) (e (e l))))
  (b p4 [p15] (s p41 (e (d [619] l)) (e (d [619] l))) (s p41 (e (d [619] l)) (e (d [619]
  l)))))) (d [p76] (b p4 [p15] (s p41 (s p18 (e l) (d [5821] l)) (s p18 (e l) (d [5821]
  l))) (s p41 (s p18 l l) (s p18 l l))))))) (d [991] (s p14 (e (s p13 (e (s p25 (b
  p4 [p15] (s p41 l l) (s p41 l l)) (b p4 [p15] (s p41 l l) (s p41 l l)))) (e
  l))) (e (s p13 (e l) (s p84 l l)))))))) (s p9 (s p1 (s p64 u (s p10 (b p7
  [991] u (s p45 u (b p14 [599] u (e (s p13 u (s p84 u (e (s p18 u (s p160 u (s
  p70 u (s p31 u (d [6607,2137] (d [9283] (e (s p111 (e (e (s p3 (b p87 [p80] (d
  [p6] (s p40 (e l) (e l))) (d [p6] (s p108 (s p40 l l) (s p40 l l)))) (b
  p87 [p80] (e (s p40 l l)) (e (s p108 l l)))))) (e (s 1375207423 (s p16 (s
  p3 (e (b p108 [p6] l (s p40 l l))) (e l)) (s p3 (e (b p108 [p6] l l))
  (e l))) (s p153 (s p16 (s p3 (b p87 [p80] (d [p6] (s p40 l l)) (d [p6]
  (s p108 l (s p40 l l)))) (b p87 [p80] (e l) (e l))) (s p3 (b p87 [p80] (d
  [p6] (s p40 l l)) (d [p6] (s p108 l l))) (b p87 [p80] (e l) (e l)))) (s p16 (s
  p3 (b p87 [p80,12823] (d [p6] (s p40 l l)) (d [p6] (s p108 l l))) (b
  p87 [p80,12823] (e l) (e l))) (s p3 (b p87 [p80,12823] (d [p6] l) (d [p6] l)) (b
  p87 [p80,12823] (e l) (e l)))))))))))))))))))))) (s p65 (b p7 [991] u (e (s p13 u (e (e
  (s p18 (e (d [2137] (s p106 u (e (e (s 581224807 u (s p29 u (s 1341547957 u (s p16 (s
  p3 u (d [1879] (s p40 u (e (d [1873] (b p164 [123941] (e (s p116 (s p96
  (b p117 [1511] l l) (b p117 [1511] l l)) (s p96 (b p117 [1511] l l) (b
  p117 [1511] l l)))) (e (b p165 [153701] (s p116 (s p96 l l) (s p96 l
  l)) (s p116 (b p96 [769] l l) (b p96 [769] l l)))))))))) (s p3 (d [1879] (b
  p40 [p6,677] u (e (d [1873] (b p164 [123941] (e (s p116 (s p96 (s
  p117 (e l) (e l)) (s p117 (d [2557] l) (d [2557] l))) (s p96 (s p117 l l) (s
  p117 l l)))) (e (b p165 [153701] (s p116 (s p96 (e l) (d [2557] l)) (s
  p96 (e l) (d [2557] l))) (s p116 (b p96 [1657,769] l l) (b p96 [1657,769] l
  l))))))))) (d [1879] (b p40 [677] (e (d [1873] l)) (e (d [1873] l)))))))))))))) (e (d [6607,2137] (s
  p106 (s p139 (e (e l)) (e (s p111 l l))) (s p139 (e l) (e l))))))))))) (b p7 [991] (s
  p45 u (s p71 u (s p14 u (s p60 u (s p13 (s p20 u (s p25 u (b p23 [907] u (s
  p70 u (b p31 [p54] (d [619] (s p106 u (s p88 u (s p124 (e (e (s p16 (s
  p3 u (d [p36] (e (b p77 [5647] (e l) (e l))))) (s p3 (d [p36] (d [p6,677] (b
  p77 [5647] (e (d [2389] l)) (e l)))) (d [p36] (d [677] (b p77 [5647] l l))))))) (s p100
  (s p29 (e (s p16 u (s p3 u (e (d [677,599] (s p77 (s p152 (d [2389] (e (b
  p165 [3583] l l))) (d [2389] (e l))) (s p152 (e (d [8117] l)) (e (d [8117] l))))))))) (e (s
  p16 (s p3 (d [1879] (d [p6] (s p77 (s p152 (d [2389] l) (d [2389] l)) (s
  p152 (e l) (e l))))) (d [1879] (e (s p77 l l)))) (s p3 (d [1879] (d [p6,677] (s
  p77 l l))) (d [1879] (d [677] l)))))) (s p29 (e (s p16 (s p3 (s p63 (d
  [p36,p6,599] (b p77 [5647] (e l) (e l))) (d [p36,p6,599,2267] (b p77 [5647] l l))) (s
  p63 (d [p36,599] (b p77 [5647] l l)) (d [p36,599,2267] l))) (s p3 (s p63 (d
  [p36,p6,677,599] (b p77 [5647] l l)) (d [p36,p6,677,599,2267] (b p77 [5647] l l))) (s
  p63 (d [p36,677,599] l) (d [p36,677,599,2267] l))))) (s 1110024703 (s p16 (s p3 (d
  [p36] (d [p6] l)) (d [p36] (e l))) (s p3 (d [p36] (d [p6] l)) (d [p36] l))) (s p122
  (s p16 (s p3 (s p154 (s p63 (d [p6] (s p77 l l)) (d [p6] (s
  p77 l l))) (s p63 (d [p6] (s p77 l l)) (d [p6] l))) (s p154 (s p63 (e
  l) (e l)) (s p63 (e l) (e l)))) (s p3 (s p154 (s p63 (d [p6,677] l) (d
  [p6,677] l)) (s p63 (d [p6,677] l) (d [p6,677] l))) (s p154 (s p63 (d [677] l) (d
  [677] l)) (s p63 (d [677] l) (d [677] l))))) (s p16 (s p3 (b p63 [1879] (d
  [p36,p6] l) (d [p36,p6,6761,2267] l)) (b p63 [1879] (d [p36] l) (d [p36,6761,2267] l))) (s
  p3 (b p63 [1879] (d [p36,p6,677] l) (d [p36,p6,677,6761,2267] l)) (b p63 [1879]
  l l))))))))))) (d [619,4993] (s p106 (s p88 (e (s p110 (s p100 (s p93 (e (s
  p16 (s p3 l l) (s p3 l l))) (e l)) (s p93 (e (s p16 l l)) (e l))) (s
  p100 (e (e l)) (e (e l))))) (e (s p100 (e l) (e l)))) (s 227112583 (s p88 (e (s p110 (s
  p100 (s p93 (e l) (e l)) (s p93 (e l) (e l))) (s p100 (e l) (e l)))) (e (s p100 l
  (e l)))) (s p88 (s p124 (s p110 (e (s p93 (e l) (e l))) (e l)) (s p110 (s
  p100 (s p29 (s p93 (e l) (e l)) (s p93 l l)) (s p29 (s p93 (e l) (e l))
  (s p93 l l))) (s p100 (s p29 l l) (s p29 (e l) (s 1110024703 l l))))) (s p124 (e
  l) (s p100 (s p29 l l) (s p29 l l)))))))))))) (s p90 (d [907] (s p141 (e (s p31
  u (e (e (e (s p29 (e (s p16 (s p3 (s 2728926847 l l) l) (s p3 (s 2728926847 l l)
  l))) (s p122 (s p16 l l) (s p16 (s p3 l l) (s p3 l l))))))))) (e (s
  p31 (d [1423] (e (d [1741] l))) (d [1423] (e l)))))) (s p20 (s p84 u (b p24 [907] (s
  p18 u (s p31 u (s p113 (e (e (e (e (s p16 u (s p3 u (d [743,p36] (e (e (e (s
  41239419391 l l))))))))))) (e (e (s p111 (s p29 (e l) (s p122 l l)) (s p29 (d [2423] l)
  (b p122 [2423] l l)))))))) (s p18 (s p31 (e (e (e (s p29 (e (s p16 (s p3
  l l) (s p3 l l))) (s p122 (s p16 l l) (s p16 l l)))))) (e (e (e (s p29 l
  l))))) (s p31 (e (e (e l))) (s p113 (e (e l)) (e (e l))))))) (s p84 (s p23 (e (e (e (e
  l)))) (d [p54] (e (s p106 (e l) (e l))))) (b p23 [907] (s p18 (s p70 (e (s p143 (e (e
  (e l))) (e (e l)))) (s p31 (e (e l)) (e (e l)))) (s p160 (e (d [523] l)) (s p70 (e (s p143
  (e (e l)) (e l))) (s p31 (d [6607] (e l)) (d [6607] (e l)))))) (s p18 (s p70 (e (s p143 (e
  (e l)) (e l))) (b p31 [p54] (e (s p106 l (e l))) (d [4993] (s p106 l l)))) (s p160 (e (d
  [523] l)) (s p70 (s p112 (s p143 (e l) (e l)) (s p143 (s p144 l (e l)) (s p144 l (e
  l)))) (b p31 [p54] (s p112 (e l) (b p144 [6607] l (s p106 l l))) (s p112 (e l) (b
  p113 [4993] l (b p144 [6607] l l)))))))))))))))) (s p45 (e (b p13 [p81] (e (s p25 u (s
  p23 (e (d [619] (e (s p88 (e (s p110 (e l) (e l))) (e l))))) (e (d [619] (e l)))))) (e (s
  p23 (s p18 (e (e l)) (e (e l))) (s p18 (e (e l)) (s p112 l (s p144 l l))))))) (s
  p71 (s p14 u (e (e (d [907] (e l))))) (s p14 (e (s p13 (s p20 (s p25 (s p24 (e
  (e (e (e (e (s p29 (e (s p16 (s p3 l l) (s p3 l l))) (e (s p16 l l))))))))
  (e (e (e (e l))))) (s p24 (e (d [619] (e l))) (e (d [619] (e l))))) (s p25 (s p23 (e (d [2137]
  (e l))) (d [p54] (d [2137] l))) (s p23 (e (d [619,2137] l)) (d [p54] (d [619,2137] l))))) (s p90
  (e (s p141 (e (e l)) (e (e l)))) (s p20 (e (s p24 (s p18 (e (e l)) (e l)) (s p18 (e l)
  (e l)))) (e (s p23 (s p18 (e l) (e l)) (s p18 (d [p54] l) (b p112 [p54] l l)))))))) (s
  p60 (s p13 (d [2113] (s p25 (e (e l)) (e (e l)))) (d [2113] (e l))) (s p13 (s p20 (s
  p25 (b p24 [907] (e l) (e l)) (b p24 [907] (e l) (e l))) (s p25 (b p23 [907] (s
  p70 l l) (s p70 l l)) (b p23 [907] l (s p70 l l)))) (s p90 (d [907] l) (s p20 (s
  p84 (s p24 l l) (b p24 [907] (s p18 l l) (s p18 l l))) (s p84 (s p23 l l)
  (b p23 [907] l l))))))))))))) (s p64 (b p7 [991] (s p71 u (e (s p13 (b p20 [p76]
  (s p25 (s p4 (s p24 u (e (e (e (e (e (e (s p3 l l)))))))) (s p24 (e (e (e (e (e
  l))))) (e (e (e l))))) (s p4 (s p24 (e (d [619] (e (s p88 (e (s p110 (e l) (e l))) (e
  l))))) (e (d [619] (e l)))) (s p24 (e (d [619] (e l))) (e (d [619] l))))) (s p25 (s p4 (e (d
  [p54] (e l))) (e (d [p54] (e l)))) (s p4 (e (d [p54,619] (e l))) (e (d [p54,619] l))))) (b p90
  [p76] (s p4 (s p141 (e (e l)) (e l)) (s p141 (e l) (e l))) (s p20 (s p4 (s p24
  (s p18 (e (e l)) (e (e l))) (s p18 (e l) (e l))) (s p24 (s p18 (e l) (e l)) (s p18 (e
  l) (e l)))) (s p4 (s p18 (d [p54] l) (b p112 [p54] l l)) (s p18 (d [p54] l) (b p112
  [p54] l l)))))))) (s p71 (e (d [p76] (s p4 (e l) (e l)))) (e (s p13 (b p20 [p76] (s
  p25 l l) (s p25 (s p4 (e l) (e l)) (s p4 (e l) (e l)))) (b p90 [p76] l (s p20
  (s p4 l l) (s p4 l l))))))) (s p10 (b p7 [991] (s p45 (d [599] (b p13 [p81] u (e
  (s p4 u (s p18 (e (e (e (e (e l))))) (e (e (e l)))))))) (b p14 [599] (e (s p13 (e (s
  p25 u (s p4 (e (d [619] (e (b p88 [9283] u (e (e (e (s p3 (d [p80,p36] (b
  4686412447 [p6] (e l) (e l))) (d [p80,p36] (s 4686412447 l (e l))))))))))) (e (d [619] (e (b p88
  [9283] l l))))))) (e (s p4 (s p18 (e (e l)) (e (d [6607] l))) (s p18 (e (e l)) (e (d [6607]
  l))))))) (e (s p13 (e (s p25 (s p4 (e (s p70 (e l) (s p31 l l))) (e (s p70 l (s
  p31 l l)))) (s p4 (e (s p70 l (s p31 l l))) (e (s p70 l l))))) (s p84 (s
  p4 (e l) (e l)) (s p4 (s p18 l l) (s p18 l l))))))) (s p45 (d [599] (b p13
  [p81] (e (s p25 (s p4 (e (e l)) (e l)) (s p4 (e l) (e l)))) (e (s p4 (s p18 l l)
  (s p18 l l))))) (b p14 [599] (e (s p13 (e (s p25 (s p4 (e l) (e l)) (s p4 (e l)
  (e l)))) (e (s p4 (s p18 l l) (s p18 l l))))) (e (s p13 (e l) (s p84 l l)))))) (s
  p65 (b p7 [991] (e (s p13 (e (s p25 (s p4 (e (e l)) (e (e l))) (s p4 (e (d [619]
  l)) (e l)))) (e (s p4 (s p18 l l) (s p18 l l))))) (e (s p13 (e l) (e l)))) (b p7
  [991] (s p45 (e (b p13 [p81] (e (s p25 (s p4 (s p23 l (e l)) (s p23 l l)) (s
  p4 (s p23 l l) (s p23 l l)))) (e (s p4 (s p23 l l) (s p23 l l))))) (s p71
  (s p14 (e (e (s p4 (e l) (e l)))) (e (e (s p4 l l)))) (s p14 (e (s p13 (s p20 (s
  p25 (s p4 (s p24 (e l) (e l)) (s p24 l l)) (s p4 (s p24 l l) (s p24 l
  l))) (s p25 (s p4 (s p23 l l) (s p23 l l)) (s p4 (s p23 l l) (s p23 l
  l)))) (s p90 (s p4 l l) (s p20 (s p4 l l) (s p4 (s p23 l l) (s p23 l
  l)))))) (s p60 (s p13 (d [2113] l) (d [2113] l)) (s p13 (s p20 (s p25 l l) (s p25 l
  l)) (s p90 l (s p20 l (s p84 l l)))))))) (s p45 (e (b p13 [p81] (e l) (e l))) (s
  p71 (s p14 (e (e l)) (e (e l))) (s p14 (e (s p13 (s p20 l (s p25 l l)) (s p90 l
  (s p20 l l)))) (s p60 (s p13 l l) (s p13 (s p20 l l) (s p90 l l))))))))))) (s
  p1 (s p64 (d [991] (s p71 (e (d [p76] (d [p15] l))) (e (s p13 (b p20 [p76] (s
  p25 l l) (s p25 (d [p15] l) (d [p15] l))) (b p90 [p76] l (s p20 (d [p15] l) (d [p15]
  l))))))) (s p10 (b p45 [991] (d [599] (b p13 [p81] (e (s p25 (d [p15] l) (d [p15] l))) (e
  (d [p15] l)))) (b p14 [599] (e (s p13 (e (s p25 (d [p15] l) (d [p15] l))) (e (d [p15] l))))
  (e (s p13 (e l) (s p84 l l))))) (s p65 (d [991] (e (s p13 (e l) (e l)))) (b p45 [991] (e
  (b p13 [p81] (e l) (e l))) (s p71 (s p14 (e (e l)) (e (e l))) (s p14 (e (s p13 (s
  p20 l (s p25 l l)) (s p90 l (s p20 l l)))) (s p60 (s p13 l l) (s p13 (s
  p20 l l) (s p90 l l))))))))) (s p64 (d [991] (s p71 (e (d [p76] l)) (e (s p13 l l))))
  (s p10 (b p45 [991] (d [599] (b p13 [p81] l l)) (b p14 [599] (e (s p13 l l)) (e l))) (s
  p65 (d [991] (e l)) (b p45 [991] (e (b p13 [p81] l l)) (s p71 (s p14 (e l) (e l)) (s
  p14 (e l) (s p60 l l)))))))))) (s p11 (s p9 (s p64 (b p7 [991] (e (s p13 (d
  [p76] l) (d [p76] l))) (e (s p13 l l))) (b p7 [991] (s p14 (e (s p13 l l)) (e l)) (s
  p14 (e l) (e l)))) (s p64 (d [991] (e l)) (d [991] (s p14 l l)))) (s p9 (s p64 (b p7
  [991] (s p71 l (e l)) (s p71 l (e l))) (s p10 (b p7 [991] (s p45 (d [599] l) (b p14
  [599] (e l) (e l))) (s p45 (d [599] l) (b p14 [599] (e l) (e l)))) (s p65 (b p7 [991] (e l)
  (e l)) (b p7 [991] (s p45 (e l) (s p71 l (s p14 (e l) (s p60 l l)))) (s p45 (e l) (s
  p71 l (s p14 (e l) (s p60 l l)))))))) (s p64 (d [991] (s p71 l (e l))) (s p10 (b
  p45 [991] l (b p14 [599] l l)) (s p65 (d [991] l) (b p45 [991] l (s p71 l (s p14 l
  l)))))))))))))))))))) (s p73 (s p85 u (s p61 (e (e (s p5 u (s p115 u (e (s p2 u (e (s p65
  u (e (s p14 u (s p60 u (e (s 21318727 (d [3617] (s p31 (e l) (e l))) (d [3617] (s p31 (s
  85274911 l l) (s 85274911 l l)))))))))))))))) (s p27 (e (e (s p5 (e (e (s p2 (s p11 (s p1 (e
  (s p14 l l)) (e (s p14 l l))) (s p1 (b p65 [643] (e l) (s p45 l (s p14 l l))) (b
  p65 [643] (e l) (s p45 l l)))) (s p11 (e (e l)) (d [643] (s p65 l l)))))) (e (e (s p2 (s
  p11 l (s p1 l l)) (s p11 l l))))))) (e (e (s p5 (e (s p103 l (s p44 l l))) (e l))))))) (s
  p85 (e (s p74 (e (s 68281 (s p5 (e (e (s p2 (e (s p1 (s 1983103 l l) (s 1983103 l l))) (e
  l)))) (e (e (s p2 l l)))) (s p5 (e (s 273127 (s p2 l l) (s p2 l l))) (e l)))) (e (s p5 (e
  l) (e l))))) (s p61 (e (e (s p5 (s p115 l l) l))) (s p27 (s p74 (e (s 68281 (s p5 (e (e l)) (e
  l)) (s p5 (e l) (e l)))) (e (s p5 (e l) l))) (s p74 (e (s 68281 (s p5 (e l) l) (s p5 l l)))
  (e (s p5 l l))))))))))) (s 1951 (s 3301 u (s p79 (s p37 u (s 10321 u (s p73 u (s p91 u (e (e (e (s
  p5 (s p56 (e (s p2 (s 572311 l (s p67 l (b p1 [887] l l))) (s 572311 l l))) (e (s p2 (s
  572311 l l) l))) (s p56 (e l) (e l)))))))))) (s p37 (s 10321 u (s p73 (s p91 u (s p17 u (e (e (s
  71551 (s p5 u (s p56 u (s p21 u (e (s p2 u (b p9 [967] u (e (b p26 [839] (e (d [p12]
  (d [p15] (d [887] l)))) (s p48 (e (d [p15] l)) (e (d [p15] l))))))))))) (s p5 (s p56 (s p21 u
  (d [503] (s p2 (s p30 u (s p11 u (b p72 [887] u (s p9 u (s p1 u (d [643] (b p0
  [p50] (s p35 (e (b p4 [p15] (b p8 [887] (d [2143] l) (d [2143] l)) (b p8 [887] l l)))
  (s p47 (b p4 [p15] (s p8 l l) (s p8 l l)) (s p20 (b p4 [557,p15] (s
  p24 (s p8 l l) (s p8 l l)) (s p24 (s p8 l l) (s p8 l l))) (b p4
  [557,p15] (s p55 (s p133 l l) (s p133 l l)) (s p55 (s p133 l l) (s p133 l l))))))
  (s p35 (e (b p4 [p15] (b p68 [887] l l) (b p68 [887] l l))) (s p47 (b p4 [p15]
  l l) (s p20 (s p52 (b p4 [p15] l l) (b p4 [557,p15] (s p24 l l) (s p24 l
  l))) (s p52 (b p4 [p15] l l) (b p4 [557,p15] (s p55 l (s p133 l l)) (s p55 l
  (s p133 l l)))))))))))))) (s p30 (s p9 (e (s p7 u (e (s p0 u (s p42 u (e (e (e (s
  p34 (s p125 (e l) (e l)) (s p125 l l)))))))))) (e (e (s p0 (s p42 (e (d [p15] l)) (e
  (d [p15] l))) (s p42 (e (d [p15] l)) (e (d [p15] l))))))) (s p11 (s p72 (e (e (s p0 u (d
  [953] (e (s p41 (e (s p34 l l)) (e (s p34 l l)))))))) (s p9 (e (s p7 u (e (s p0
  (e (e (s p145 (s p8 (e (s p125 l l)) (e (s p125 l l))) (s p41 (b p8 [4007] (e
  (s 109038487 l (s p78 (s p125 l l) (s p125 l l)))) (e (s 109038487 l l))) (b p8 [4007]
  (e (s 72696727 l (s 109038487 l l))) (e (s 72696727 l l))))))) (e (s p52 (s p41 (e l) (e l)) (s
  p145 (e l) (s p41 (d [4007] l) (d [4007] l))))))))) (e (e (s p0 (e (d [p15] l)) (e (s p52
  l l))))))) (b p72 [887] (d [643] (e (s p0 (d [953] (s p20 l l)) (d [953] l)))) (s p9 (d
  [643] (s p7 (d [p50] (s p0 (s p35 (e (e l)) (s p47 l (s p20 l (s p55 l l)))) (s
  p35 (e (e l)) (s p47 l (s p20 l l))))) (d [p50] (s p0 (s p35 (e l) (s p47 l l)) (s
  p35 (e l) (s p47 l l)))))) (d [643] (d [p50] (s p0 (s p35 l (s p47 l l)) (s p35 l (s
  p47 l l)))))))))))) (s p21 (d [503] (s p39 (s p2 u (s p30 u (s p11 u (d [887,967,643] (s
  p94 (s p0 (e (d [p19] (e l))) (e (d [p19] l))) (b p26 [p50] (s p0 (s p35 (d [p12] (d
  [p19] (s p8 l l))) (b p47 [p12] (d [p19] (s p8 l l)) (s p20 (d [p19] (s p24 (s
  p8 l l) (s p8 l l))) (b p55 [p19] (s p8 l l) (s p8 l l))))) (s p35 (d [p12]
  (d [p19] (s p68 l l))) (b p47 [p12] (d [p19] l) (s p20 (s p52 l (b p24 [p19] l l))
  (s p52 (b p55 [p19] l l) (b p55 [p19] l l)))))) (s p0 (s p35 (s p48 (e (d [p19]
  l)) (e (d [p19] l))) (s p48 (e (b p55 [p19] l l)) (s p148 (d [p19] l) (s p47 (d [p19] l)
  (s p146 (d [p19] l) (s p20 (d [p19] l) (b p55 [p19] l l))))))) (s p35 (s p48 (e l) (e
  l)) (s p48 (s p52 l l) (s p148 (d [p19] l) (s p47 (d [p19] l) (s p146 (s p52 l l)
  (s p20 l (s p52 l l)))))))))))))) (s p2 (s p30 u (s p11 u (b p1 [887,967] (d [643] (s
  p94 u (b p26 [p50] u (s p0 u (s p35 u (s p48 (s p52 u (s p55 u (d [761] (b
  p34 [1213] u (s p161 u (s p89 u (s p78 u (e (s p107 (d [p22] (d [p53] (s p3
  (s p128 (d [p6] (d [p28] (e l))) (d [p6] (d [p28] l))) (s p128 (e (d [p28] l)) (e (d [p28]
  l)))))) (d [p22,587] (d [p53,1889,829] (s p16 (s p3 (s p128 (s p118 (d
  [p6,p28] l) (d [p6,p28] l)) (s p118 (d [p6,p28] l) (b p166 [p6] l (d [p28] l)))) (s
  p128 (s p118 l l) (s p118 l (s p166 l l)))) (s p3 (s p128 (s p118
  l (d [p6,p28] l)) (s p118 (d [p6,677,p28] l) (b p166 [p6] l l))) (s p128 (s
  p118 l l) (s p118 l l))))))))))))))) (s p148 (e (s p68 u (d [761] (s p34 (e (s
  p98 u (s 279195871 u (b p51 [p22] u (e (e (s p16 (s p3 u (s p63 (d [p28]
  (d [761] (e (e (s 71474143231 (d [28627] (d [1511] (b p151 [109229] u (d [18583] (e (s 2199006445567
  (d [13367] (b p149 [4421] (e l) (e l))) (d [13367] (s p149 l (e l))))))))) (d [28627] (d
  [1511] (b p151 [109229] (d [18583] l) (d [18583] l))))))))) (d [p28] (d [761] (e (e l)))))) (s
  p3 (s p63 (d [p6,p28] (d [761] (e (e (s 71474143231 (d [28627] (e (b p151 [109229] u
  (d [18583] (d [24169] (s 2199006445567 (d [13367] (b p149 [4421] (s p150 (e l) (e l)) (s
  p150 (e l) (e l)))) (d [13367] (s p149 (s p150 l l) (s p150 l l)))))))))
  (d [28627] (e (b p151 [109229] (d [18583] l) (d [18583] l))))))))) (d [p6,p28] (d [761] (e (e
  l))))) (s p63 (d [p28] (d [761] (e l))) (d [p28] (d [761] l))))))))))) (e (s p98 (s 279195871
  (d [p22] (d [p53] (s p16 l l))) (d [p22] (d [p53] (s p16 l l)))) (s 279195871 (d [p22] (d
  [p53] (s p16 l l))) (d [p22] (d [p53] l))))))))) (s p47 (e (d [761] (b p34 [3109] (e (s
  p83 (e (s p130 u (b p51 [p22] u (e (e (s p16 (s p3 (e (d [p6,p28,761] (e
  (e l)))) (e (d [p28,761] (e l)))) (s p3 (e (d [p6,p28,761] (e l))) (e (d [p28,761] (e l))))))))))
  (e (b p51 [p22] (s p123 (e (b p16 [19603] (s p3 (e (d [p6,p28] l)) (e (d [p28]
  l))) (s p3 (e (d [p6,p28] l)) (e l)))) (d [7417] (s p16 (s p3 (s p119 (d
  [p6,p28] l) (d [p6,p28] l)) (s p119 l l)) (s p3 (s p119 (d [p6,p28] l) (d
  [p6,p28] l)) (s p119 l l))))) (s p123 (e (b p16 [19603] (s p3 (e l) (e l)) (s
  p3 (e l) (e l)))) (d [7417] (s p16 (s p3 (s p119 l l) (s p119 l l)) (s
  p3 (s p119 l l) (s p119 l l))))))))) (e (s p83 (e (s p130 (d [p22] l) (d
  [p22] l))) (e (b p123 [p22] l l))))))) (s p146 (s p52 u (e (s p68 (d [761] (s p78
  u (e (s p107 (d [p22] (e (s p3 (e l) l))) (b 865592857 [p22] (e (b p16 [13729] (s
  p3 l l) (s p3 l l))) (e (s p16 (s p3 l l) (s p3 l l)))))))) (d [761] (s
  p34 (s p78 (s p98 (e (b p51 [p22] (d [547] (e (s p16 (s p3 (e l) l) (s
  p3 (e l) l)))) (d [547] (e l)))) (e (b p51 [p22] (d [547] (e l)) (d [547] (e l))))) (s
  p131 (e (b p51 [p22] (e l) (e l))) (s p98 (e (s p107 (b p51 [p22] (e l) (e l))
  (b p51 [p22] (e l) (e l)))) (e (s p107 (b p51 [p22] (e l) (e l)) (b p51 [p22] (s
  865599487 l l) (s 865599487 l l))))))) (s p78 (s p98 (e (d [p22] l)) (e (d [p22] l))) (s
  p131 (e (d [p22] l)) (s p98 (e l) (e l))))))))) (s p20 (s p52 u (s p24 u (d [761]
  (b p34 [3109] (s p78 (e (s p83 (e (s p130 (b p51 [p22] (d [547] (e l)) (d [547]
  (e l))) (b p51 [p22] (d [547] (e l)) (d [547] (e l))))) (e (b p51 [p22] (b p123 [547] l (d
  [7417] l)) (b p123 [547] l l))))) (e (s p83 (s p107 (s p130 (b p51 [p22] (e l) (e
  l)) (b p51 [p22] (e l) (e l))) (s p130 (b p51 [p22] (e l) (e l)) (b p51 [p22] (e l)
  (e l)))) (s p107 (b p51 [p22] l l) (b p51 [p22] (s p123 l l) (s p123 l l))))))
  (s p78 (e (s p83 (e (s p130 (d [p22,547] l) (d [p22,547] l))) (e l))) (e (s p83 (s
  p107 l l) (s p107 l l)))))))) (s p52 (s p55 u (d [2819,761] (d [p54,3109] (s p89 (e
  (s p98 (s p83 l l) (s p83 (e l) (e l)))) (e (s p98 (s p83 l l) (s p83 l
  l))))))) (s p55 (s p68 (d [761,1259,3109] (s p78 (e (s p83 (e l) (e l))) (e (s p83
  (s p107 l l) (s p107 l l))))) (d [761,1259,3109] (s p34 (s p78 (e (s p83 (e l) (e
  l))) (e (s p83 l l))) (s p78 (e (s p83 l l)) (e l))))) (b p68 [2819] (d [761,3109] (s
  p161 (e l) (s p89 (s p78 (e l) (e l)) (s p78 (e l) (e l))))) (d [761,p54,1213,3109] (s
  p34 (s p161 (e l) (s p89 (s p78 (s p98 l l) (s p131 l l)) (s p78 (s
  p98 l l) (b p131 [1759] l l)))) (s p161 (e l) (s p89 (s p78 (s p98 l l) (s
  p131 l l)) (s p78 (s p98 l l) (b p131 [1759] l l))))))))))))))))))) (d [643] (s p94
  (s p0 (e (e (s p4 (b p8 [761] (e l) (e l)) (b p8 [761] l l)))) (e (e (s p4 (s
  p68 l l) (s p68 l l))))) (b p26 [p50] (s p0 (s p35 (d [p12] (s p4 (b p8
  [761] (e l) (e l)) (b p8 [761] (e l) (e l)))) (b p47 [p12] (s p4 (b p8 [761] l l) (b
  p8 [761] l l)) (s p20 (b p4 [557] (s p24 (b p8 [761] (e l) (e l)) (b p8
  [761] l l)) (s p24 (b p8 [761] l l) (b p8 [761] l l))) (b p4 [557] (s p55 (b
  p8 [761] l l) (b p8 [761] l l)) (s p55 (b p8 [761] l l) (b p8 [761] l l)))))) (s
  p35 (d [p12] (s p4 (s p68 l l) (s p68 l l))) (b p47 [p12] (s p4 l l) (s
  p20 (s p52 (s p4 l l) (b p4 [557] (s p24 l l) (s p24 l l))) (s p52 (s
  p4 (s p55 l (d [761] l)) (s p55 l (d [761] l))) (b p4 [557] (s p55 l (s p68 l
  l)) (s p55 l (s p68 l l)))))))) (s p0 (s p35 (s p48 (e (s p4 (b p8 [761] l
  l) (b p8 [761] l l))) (e (s p4 (b p8 [761] l l) (b p8 [761] l l)))) (s p48 (d
  [557] (s p4 (s p55 l (b p8 [761] l l)) (s p55 l (b p8 [761] l l)))) (s p148 (s
  p4 l l) (s p47 (s p4 l l) (s p146 (b p4 [557] (b p8 [761] l l) (b p8
  [761] l l)) (s p20 (b p4 [557] (s p24 l l) (s p24 l l)) (b p4 [557] (s p55 l
  (b p8 [2819,761] l l)) (s p55 l (b p8 [2819,761] l l))))))))) (s p35 (s p48 (e (s
  p4 l l)) (e (s p4 l l))) (s p48 (s p52 l (b p4 [557] l l)) (s p148 (s p4 l
  l) (s p47 (s p4 l l) (s p146 (s p52 l l) (s p20 (s p52 l l) (s p52 l (b
  p4 [557] l l))))))))))))))) (s p30 (d [967] (e (s p26 (s p0 (s p42 (d [p12] (e (b
  p8 [761] l l))) (d [p12] (e l))) (s p42 (d [p12] (e l)) (d [p12] (e l)))) (s p0 (s p42
  (e (e l)) (e (e l))) (s p42 (e (e l)) (e l)))))) (s p11 (d [967] (e (s p26 (s p0 (d [p12] (e
  l)) (d [p12] (s p52 l l))) (s p0 (e (e l)) (e l))))) (d [887,967,643] (s p94 (s p0 l l) (b
  p26 [p50] (s p0 (s p35 l (b p47 [p12] l l)) (s p35 l (b p47 [p12] l l))) (s
  p0 (s p35 l (s p48 l l)) (s p35 l (s p48 l l))))))))))) (d [503] (s p2 (s p30 (b
  p9 [967] (s p1 (s p7 (s p26 (s p0 (s p42 (d [p12] (e (s p8 (e (e (e (e (e
  l))))) (e (e (e (e l))))))) (d [p12] (e (s p8 (e l) (e l))))) (s p42 (d [p12] (e (e (s p34 l
  l)))) (d [p12] (e (e l))))) (s p0 (s p42 (e (e (s p8 (d [3109] l) (d [3109] l)))) (e (e (s
  p8 l l)))) (s p42 (e (e (e l))) (e (e l))))) (s p26 (s p0 (s p42 (d [p12] (e (s
  p8 l l))) (d [p12] (e l))) (s p42 (d [p12] (e l)) (d [p12] (e l)))) (s p0 (s p42 (e (e
  l)) (e (e l))) (s p42 (e (e l)) (e (e l)))))) (s p7 (s p26 (s p0 (s p42 (d [p12] (s
  p4 l l)) (d [p12] (s p4 l l))) (s p42 (d [p12] (s p4 l l)) (d [p12] l))) (s p0
  (s p42 (e (s p4 l l)) (e l)) (s p42 (e l) (e l)))) (s p26 (s p0 (s p42 (d [p12] l)
  (d [p12] l)) (s p42 (d [p12] l) (d [p12] l))) (s p0 (s p42 (e l) (e l)) (s p42 (e l) (e
  l)))))) (s p1 (e (s p26 (s p0 (s p42 (d [p12] l) (d [p12] l)) (s p42 (d [p12] l) (d
  [p12] l))) (s p0 (s p42 (e l) (e l)) (s p42 (e l) (e l))))) (e (s p26 l l)))) (s p11 (s
  p72 (b p1 [967] (e (s p26 (s p0 (d [953,p12] (e l)) (d [953,p12] (e l))) (s p0 (d
  [953] (e l)) (d [953] (e l))))) (e (s p26 (s p0 (d [953,p12] l) (d [953,p12] l)) (s p0 (d
  [953] l) (d [953] l))))) (b p9 [967] (s p1 (s p7 (s p26 (s p0 (d [p12] (e (s p145
  (s p8 l l) (s p41 (s p8 l l) (s p8 l l))))) (d [p12] (s p52 (s p41 l l) (s
  p145 l l)))) (s p0 (e (e l)) (e (s p52 l l)))) (s p26 (s p0 (d [p12] (e l)) (d [p12]
  (s p52 l l))) (s p0 (e (e l)) (e (s p52 l l))))) (s p7 (s p26 (s p0 (d [p12] (d
  [557] l)) (d [p12] l)) (s p0 (e l) (e l))) (s p26 (s p0 (d [p12] l) (d [p12] l)) (s p0
  (e l) (e l))))) (s p1 (e (s p26 (s p0 (d [p12] l) (d [p12] l)) (s p0 (e l) (e l)))) (e (s
  p26 (s p0 l l) (s p0 l l)))))) (b p72 [887] (b p1 [967] (d [643] (s p26 (s p0
  (d [953,p12] l) (d [953,p12] l)) (s p0 (b p48 [953] l l) (b p48 [953] l l)))) (d [643] (s
  p26 l l))) (b p9 [967] (s p1 (b p7 [643] (s p94 (s p0 (e l) (e l)) (b p26
  [p50] (s p0 (s p35 (d [p12] l) (b p47 [p12] l l)) (s p35 (d [p12] l) (b p47 [p12] l
  l))) (s p0 (s p35 (s p48 l l) (s p48 l l)) (s p35 (s p48 l l) (s p48 l l))))) (s
  p94 (s p0 (e l) (e l)) (b p26 [p50] (s p0 (s p35 (d [p12] l) (b p47 [p12] l l))
  (s p35 (d [p12] l) (b p47 [p12] l l))) (s p0 (s p35 (s p48 l l) (s p48 l l)) (s
  p35 (s p48 l l) (s p48 l l)))))) (b p7 [643] (s p94 (s p0 l l) (b p26 [p50] (s
  p0 (s p35 l (b p47 [p12] l l)) (s p35 l (b p47 [p12] l l))) (s p0 (s p35 l (s
  p48 l l)) (s p35 l (s p48 l l))))) (s p94 (s p0 l l) (b p26 [p50] (s p0 l l) (s
  p0 l l))))) (s p1 (d [643] (s p94 (s p0 l l) (b p26 [p50] (s p0 l l) (s p0 l
  l)))) (d [643] (s p94 (s p0 l l) (b p26 [p50] l l)))))))) (s p30 (b p9 [967] (e (s
  p7 (s p26 l l) (s p26 l l))) (e l)) (s p11 (s p72 (d [967] (e l)) (b p9 [967] (e (s
  p7 (s p26 l l) (s p26 l l))) (e (s p26 l l)))) (b p72 [887] (d [967,643] (e l)) (b p9
  [967] (d [643] (s p7 (s p94 l (b p26 [p50] l l)) (s p94 l (b p26 [p50] l l)))) (d [643]
  l))))))))) (s p56 (s p21 (d [503] (s p39 (s p2 (s p30 (s p1 (e (e (s p42 u (e (d
  [p19] (e (e (s p125 l l)))))))) (e (e (s p42 (e (b p4 [p19] l l)) (e (b p4 [p19] l
  l)))))) (s p11 (s p1 (e (e (e (d [p19] (s p145 (e l) (s p41 (e l) (e l))))))) (e (e (e (d
  [557,p19] l))))) (b p1 [887] (d [643] (d [p50] (s p35 (e l) (s p47 l l)))) (d [643] (d [p50]
  (s p35 l (s p47 l l))))))) (s p30 (e (e (e l))) (s p11 (e (e (e l))) (d [887,643] (e l))))) (s
  p2 (s p30 (s p1 (e (e (s p42 (e l) (e l)))) (e (e l))) (s p11 (s p1 (e (e (e l))) (e
  (e l))) (b p1 [887] (d [643] (d [p50] l)) (d [643] (d [p50] l))))) (s p30 (e (e l)) (s p11 (e (e
  l)) (d [887,643] (e l))))))) (d [503] (s p2 (s p30 (s p9 (s p1 (s p7 l l) (s p7 l
  l)) (s p1 (e l) (e l))) (s p11 (s p72 (s p1 (e l) (e l)) (s p9 (s p1 (s p7 (e
  l) (e l)) (s p7 l l)) (s p1 (e l) (e l)))) (b p72 [887] (s p1 (d [643] l) (d [643] l)) (s
  p9 (s p1 (b p7 [643] (d [p50] l) (d [p50] l)) (b p7 [643] l l)) (s p1 (d [643] l)
  (d [643] l)))))) (s p30 (s p9 l l) (s p11 (s p72 l (s p9 (e l) (e l))) (b p72 [887] (d
  [643] l) (s p9 (d [643] l) (d [643] l)))))))) (s p21 (d [503] (s p39 (s p2 (s p30 (b p1
  [967] (e (s p26 l l)) (e l)) (s p11 (b p1 [967] (e (s p26 l l)) (e (s p26 l l))) (b
  p1 [887,967] (d [643] (s p94 l (b p26 [p50] l l))) (d [643] l)))) (s p30 (d [967] (e l)) (s
  p11 (d [967] l) (d [887,967,643] l)))) (s p2 (s p30 (b p1 [967] (e l) (e l)) (s p11 (b
  p1 [967] (e l) (e l)) (b p1 [887,967] (d [643] l) (d [643] l)))) (s p30 (d [967] l) (s p11 (d
  [967] l) (d [887,967,643] l)))))) (d [503] (s p2 (s p30 (b p9 [967] l l) (s p11 (s p72 l (b
  p9 [967] l l)) (b p72 [887] (b p1 [967] l l) (b p9 [967] (s p1 (b p7 [643] l l) (b
  p7 [643] l l)) (s p1 (d [643] l) (d [643] l)))))) (s p30 l (s p11 l (b p72 [887] l
  l))))))))))))) (s p91 (s p17 u (e (s p74 u (e (s 71551 (s p5 (s p21 (s p105 (s p39 u (s
  p2 u (e (s p10 (d [839] (b p0 [599] (e (e l)) (e (e l)))) (d [839] (s p0 (e (e l)) (e
  l))))))) (s p39 (s p2 u (e (s p10 (d [839] (b p0 [599] (e (d [p19] l)) (e (d [p19] l)))) (d
  [839] (s p0 (e l) (e l)))))) (s p2 (e (s p1 (s p10 (d [839] (b p0 [599] u (e (e (d
  [761] (e l)))))) (d [839] (s p0 (e (d [1753] (s p23 l l))) (e (d [1753] (s p23 l l)))))) (s
  p10 (d [839] (b p0 [599] (e (e l)) (e (e l)))) (d [839] (s p0 (e (d [1753] l)) (e l)))))) (e (s
  p10 (d [839] (b p0 [599] l l)) (d [839] (s p0 l l))))))) (s p105 (s p2 (s p9 (s
  p1 (s p10 (s p7 (d [839,599] (s p0 (e (e (e (s p8 (s 63926143 l l) (s 63926143 l
  l))))) (e (e (e l))))) (d [839,599] (s p0 (e (e l)) (e (e l))))) (s p7 (d [839] (s p0 (e (e l))
  (e (e l)))) (d [839] (s p0 (e (e l)) (e (e l)))))) (s p10 (s p7 (d [839,599] (s p0 (e (e
  l)) (e l))) (d [839,599] (s p0 (e l) (e l)))) (s p7 (d [839] (s p0 (e l) (e l))) (d [839] (s
  p0 (e l) (e l)))))) (s p1 (s p10 (d [839] (b p0 [599] (e l) (e l))) (d [839] (s p0 (e
  l) (e l)))) (s p10 (d [839] (b p0 [599] l l)) (d [839] (s p0 l l))))) (s p9 (s p10 (s
  p7 (d [839,599] l) (d [839,599] l)) (s p7 (d [839] l) (d [839] l))) (s p10 (d [839] l) (d [839]
  l)))) (s p2 (s p9 (s p1 (s p10 (s p7 (d [839,599] (s p0 (e l) (e l))) (d [839,599]
  l)) (s p7 (d [839] (s p0 (e l) (e l))) (d [839] l))) (s p10 (s p7 (d [839,599] l) (d
  [839,599] l)) (s p7 (d [839] l) (d [839] l)))) (s p1 (s p10 (d [839] l) (d [839] l)) (s p10
  (d [839] l) (d [839] l)))) (s p9 (s p10 l (s p7 l l)) (s p10 l l))))) (s p21 (s p105 (s
  p39 (s p2 (e (s p1 (s p10 (d [839] l) (d [839] l)) (s p10 (d [839] l) (d [839] l)))) (e (s
  p10 l l))) (s p2 (e (s p1 (s p10 l (d [839] l)) (s p10 l (d [839] l)))) (e (s p10 l
  l)))) (s p39 (s p2 (e (s p1 (s p10 l (d [839] l)) (s p10 l l))) (e (s p10 l l))) (s
  p2 (e (s p1 (s p10 l l) (s p10 l l))) (e l)))) (s p105 (s p2 (s p9 (s p1 (s
  p10 l l) (s p10 l l)) (s p1 (s p10 l l) (s p10 l l))) (s p9 l l)) (s p2 (s
  p9 l l) (s p9 l l))))) (s p5 (s p21 (b 405781 [503] (s p39 (s p2 (s p11 (s p127
  (s p1 (e l) (e l)) (s p1 (e l) (e l))) (s p127 (s p1 (s p10 l l) (s p10 l l)) (s
  p1 (s p10 l l) (s p10 l l)))) (s p11 l (s p127 (s p10 l l) (s p10 l l)))) (s p2
  (s p11 (s p127 (s p1 l l) (s p1 l l)) (s p127 (s p1 (s p10 l l) (s p10 l l)) (s
  p1 (s p10 l l) (s p10 l l)))) (s p11 l (s p127 l l)))) (s p105 (s p39 (s p2 (s
  p30 (s p1 (e l) (e l)) (s p67 (s p11 (s p1 (s p102 (e l) (e l)) (s p102 (e l) (e l)))
  (s p1 (s p102 (e l) (e l)) (s p102 (e l) (e l)))) (s p11 (s p1 (e l) (e l)) (b p1
  [887] (s p10 l l) (s p10 l l))))) (s p30 (e l) (s p67 (s p11 l (s p102 l l)) (s p11 (e
  l) (d [887] l))))) (s p2 (s p30 (s p1 l l) (s p67 (s p11 (s p1 l l) (s p1 (s
  p102 l l) (s p102 l l))) (s p11 (s p1 (e l) (e l)) (b p1 [887] (s p10 l l) (s p10 l
  l))))) (s p30 (e l) (s p67 (s p11 l (s p102 l l)) (s p11 (e l) (d [887] l)))))) (s p39 (s
  p2 (s p30 (s p1 l l) (s p67 (s p11 (s p1 l l) (s p1 (s p102 l l) (s p102 l
  l))) (s p11 (s p1 (e l) (e l)) (b p1 [887] (s p10 l l) (s p10 l l))))) (s p30 (e l) (s
  p67 (s p11 l (s p102 l l)) (s p11 (e l) (d [887] l))))) (s p2 (s p30 (s p1 l l) (s
  p67 (s p11 (s p1 l l) (s p1 l l)) (s p11 (s p1 l l) (b p1 [887] l l)))) (s p30
  l (s p67 (s p11 l l) (s p11 l (d [887] l)))))))) (b 405781 [503] (s p2 (s p11 l (s p127 l
  l)) (s p11 l l)) (s p105 (s p2 (s p30 (s p9 l l) (s p67 (s p11 l (s p9 l l)) (s
  p11 (s p72 l l) (b p72 [887] l (s p9 l l))))) (s p30 l (s p67 l (s p11 l l)))) (s
  p2 (s p30 l (s p67 (s p11 l l) (s p11 l (b p72 [887] l l)))) (s p30 l (s p67 l
  l)))))) (s p21 (b 405781 [503] (s p39 (s p2 l l) (s p2 l l)) (s p105 (s p39 (s p2 (s
  p30 l (s p67 l l)) l) (s p2 (s p30 l (s p67 l l)) l)) (s p39 (s p2 (s p30 l l) l) (s
  p2 (s p30 l l) l)))) (b 405781 [503] (s p2 l l) (s p105 (s p2 l l) (s p2 l l)))))))))) (s
  p17 (e (s p74 (e (s 68281 u (s p5 u (s p56 u (s 273127 u (s p2 (d [887,967] (s p1 u (d
  [509] (b p26 [p50] (e (d [p12,2833,557] (s p4 (s 17480191 (s p162 l l) (s p162 l l)) (s
  17480191 (s p162 l l) (s p162 l l))))) (s p48 (d [557] l) (d [2833,557] l)))))) (d [887,967] (d
  [509] (b p26 [p50] l l))))))))) (e (s 71551 (s p5 (s p56 (e (s p2 (e (s p1 (s p10 (d
  [839] (b p0 [599] l l)) (d [839] (s p0 l l))) (s p10 (d [839] l) (d [839] l)))) (e (s p10 l
  (d [839] l))))) (e (s p2 (d [967] (s p1 (s p10 l (d [839] l)) (s p10 l (d [839] l)))) (d
  [967] (s p10 l l))))) (s p56 (e (s p2 (e l) (e l))) (e (s p2 (d [967] l) (d [967] l))))) (s
  p5 (s p56 (d [503] (s p2 (s p30 (s p1 l l) (s p67 (s p11 l (s p1 l l)) (s p11
  (s p1 l l) (b p1 [887] l l)))) (s p30 l (s p67 l (s p11 l l))))) (d [503] (s p2 (s
  p30 l (s p67 l (s p11 l l))) (s p30 l (s p67 l l))))) (s p56 (d [503] (s p2 l l)) (d
  [503] l))))))) (e (s p74 (e (s 68281 (s p5 (s p56 (s p21 (e l) (e l)) (s p21 (e l) (e l))) (s
  p56 l l)) (s p5 (s p56 l l) (s p56 l l)))) (e (s 71551 (s p5 (s p56 l l) (s p56 l l))
  (s p5 (s p56 l l) (s p56 l l)))))))))) (s 10321 (s p91 (s 20641 (e (s 41281 u (e (s p5 u (e (s
  p105 (s p2 (s p11 (s p1 u (e (e (e (s 10568191 (s p4 (s p41 l l) (s p41 l l)) (s
  p4 l l)))))) (s p1 (e (e (e (s 10568191 l l)))) (e (e (e l))))) (s p11 (e (e l)) (e (e l)))) (s
  p2 (s p11 (s p1 (e (e (e l))) (e (e l))) (s p1 (e (e l)) (e (e l)))) (s p11 (e l) (e
  l))))))))) (e (e (s 82567 (s p5 (s 165133 (e (s p105 l l)) (e (s p105 l l))) (s 165133 (e l) (e l)))
  (s p5 (e l) (e l)))))) (s 20641 (e (s 41281 (e (s 82561 (s p5 (s p56 (e (s p2 (s p11 l l)
  l)) (e (s p2 l l))) (s p56 (e l) (e l))) (s p5 (s p56 (s 330247 (s p2 l l) (s p2 l l))
  (s 330247 l l)) (s p56 l l)))) (e (s p5 (s p56 l l) l)))) (e (e (s 82567 (s p5 l l) (s p5 l
  l)))))) (s p73 (s p91 (e (e (s 71551 (s p5 (e l) (e l)) (s p5 (e l) (e l))))) (e (e (s 71551 (s
  p5 l l) (s p5 l l))))) (s p91 (e (s p74 (e (s 68281 (s p5 l l) (s p5 l l))) (e (s 71551 l
  (s p5 l l))))) (e (s p74 (e l) (e l))))))))) (s 3301 (s p79 (s p37 (s p73 (s p17 u (s p58 (s
  p27 u (s p62 u (e (s p5 u (s p21 (s p44 u (s p39 u (s p2 u (e (d [991] (e (s p13 (s
  p114 (s p25 (e l) (e l)) (s p25 (e l) (e l))) (s p114 (e l) (e l))))))))) (s p44 (s
  p2 (s p9 u (s p1 u (e (e (e (s p114 (b p4 [p15] (e (s p57 l l)) (e l)) (b
  p4 [p15] (e l) (e l)))))))) (s p9 (e (s p7 (e (e (s p114 l l))) (e (e l)))) (e (e l))))
  (s p2 (s p9 (s p1 (b p7 [991] (e (s p13 u (s p114 (e (s p18 (e (s 108163063 u
  (s p132 u (e (e (d [22453] (s p16 (s p3 (b p155 [3697] (d [p36,p6] (d [p28] (e
  l))) (d [p36,p6] (d [p28,4643] (d [557] l)))) (b p155 [3697] (d [p36] (d [p28] l)) (d [p36] (d
  [p28,4643] l)))) (s p3 (b p155 [3697] (d [p36,p6] (d [p28] l)) (d [p36,p6] (d
  [p28,4643,59393] l))) (b p155 [3697] (d [p36] (d [p28] l)) (d [p36] (d [p28,4643,59393]
  l))))))))))) (s p163 (e (s 108163063 (e (e (e (e (s p16 (s p3 u (d [p36] (s p167 (d
  [p28] (e (e (d [47279] l)))) (d [p28] (e (e l)))))) (s p3 (d [p36] (b p167 [p6] (d [p28]
  (e (e (d [47279] l)))) (d [p28] (e (e l))))) (d [p36] (s p167 (d [p28] (e l)) (d [p28] (e
  l)))))))))) (e (e (e (e l)))))) (e (s 108163063 (s p132 (e (s p111 (e l) (d [2423] l))) (e (s
  p111 l (d [22453,1321,2423] l)))) (s p132 (e (s p111 l l)) (e (s p111 l l)))))))) (e (s
  p18 (e (e (s p132 l (e l)))) (s p163 (e (e l)) (s 51546463 (e (s p132 l l)) (e (s p132
  l l))))))))) (e (s p13 (s p114 (s p25 (e (e l)) (e l)) (s p25 (e l) (e l))) (s p114 (e
  l) (e l))))) (b p7 [991] (e (s p13 (s p114 l l) (s p114 l l))) (e (s p13 l l)))) (s
  p1 (d [991] (e (s p13 l l))) (d [991] (e (s p13 l l))))) (s p9 (d [991] (s p7 (e l) (e
  l))) (d [991] (e l)))))))))) (s p27 (e (e (s p5 (s p21 u (e (s p2 (s p9 u (s p1 u (d
  [701] (s p0 (e (d [p15] (s p4 (s p8 (e l) (e l)) (s p8 l l)))) (e (d [p15] (s
  p4 (e l) (e l)))))))) (s p9 (d [701] (s p7 (e (s p0 (e (e l)) (e (e l)))) (e (s p0
  (e (e l)) (e l))))) (d [701] (e (s p0 (e l) (e l)))))))) (s p21 (e (s p39 (s p2 (e (s p1
  (d [701] (e (e l))) (d [701] (e (e l))))) (e (d [701] (e l)))) (s p2 (e (s p1 (d [701] (e l)) (d
  [701] (e l)))) (e (d [701] l))))) (e (s p2 (s p9 (s p1 (b p7 [701] l l) (b p7 [701] l
  l)) (s p1 (d [701] l) (d [701] l))) (s p9 l l))))))) (e (e (s p5 (s p21 (s p44 (s p39 l
  l) (s p39 l l)) (s p44 l l)) (s p21 (s p44 l l) (s p44 l l)))))))) (s p17 (s p58 (s p27 u
  (s p62 (e (s p5 u (e (s p44 (s p2 u (e (e (e (s 4369381 (e (e l)) (e (e l))))))) (s p2 (e (s
  p1 (d [991] (e (s 4369381 (s p13 u (e (s 25772743 (s p59 u (e (e (d [p86] (e (s p120 (e (b
  p16 [7247] l l)) (e l))))))) (s 31975711 (e (s p101 (e (e (s p120 (e (s p16 l l)) (e
  (s p16 l l))))) (e (e (s p120 l l))))) (s p18 (s p59 u (e (s p101 (d [p86] (e (s
  p120 (e (b p16 [7247] (s p3 l l) (s p3 l l))) (e (b p16 [7247] l l))))) (d
  [p86] (e (s p120 (e l) (e l))))))) (s p59 (e (s p101 (e (e (s p111 (s p120 (d [1483]
  (s p3 l l)) (d [1483] (s p3 l l))) (b p120 [5651] (d [1483] (s p153 l l)) (d [1483]
  (s p153 l l)))))) (e (e (s p111 l (b p120 [5651] (d [1483] l) (d [1483] l))))))) (e (s
  p101 (d [p86] (e l)) (d [p86] l))))))))) (s p13 (e (s p25 (d [3083] (s p59 (e (s p134
  (s p101 (e (e l)) (e (e l))) (s p101 (e (d [2609] l)) (e l)))) (e (s p134 (s p101 (d [p86]
  l) (d [p86] l)) (s p101 (d [p86] l) (d [p86] l)))))) (d [3083] (s p59 (d [619] (s p134 (s
  p101 l l) (s p101 l l))) (d [619] (s p134 l (s p101 l l))))))) (e (b 25772743 [3083] (s
  p59 (e l) (e l)) (s 31975711 (e l) (s p18 (s p59 (e l) (e l)) (s p59 (s p163 l (s
  p134 l l)) (s p163 l (s p134 l l))))))))))) (d [991] (e (s 4369381 (s p13 (e l) (e l)) (s
  p13 (e l) (e l))))))) (e (d [991] (e l)))))))) (e (s p5 (e (s p44 (s p2 (e (s p1 (e l) (e
  l))) (e l)) (s p2 (e (s p1 (d [991] l) (d [991] l))) (e l)))) (e (s p44 (s p2 (e l) l) (s
  p2 (e l) l))))))) (s p27 (e (e (s p5 (e (e (s p2 (e l) (e l)))) (e (e l))))) (e (e (s p5 (e
  (s p44 l l)) (e l)))))) (s p58 (s p27 (s p62 (e (s p5 (s p21 (e (s p39 (s p2 (e l) (e
  l)) (s p2 (e l) (e l)))) (e (s p2 (s p9 l l) l))) (s p21 (e l) (e l)))) (e (s p5 (s p21
  (e l) (e l)) (s p21 l l)))) (s p62 (e (s p5 (s p21 l l) (s p21 l l))) (e (s p5 (s p21 l
  l) (s p21 l l))))) (s p27 (e (e (s p5 (s p21 l l) l))) (e (e l)))))) (s p73 (e (s p58 (s p27
  (s p62 (e (s p5 (e l) l)) (e (s p5 l l))) (s p62 (e l) (e l))) (s p27 (e (e l)) (e l)))) (e (s
  p58 (s p27 (s p62 (e l) (e l)) (s p62 l l)) (s p27 (e l) (e l)))))) (s p37 (s p73 (s p17 (s
  p61 (s p58 (e (s p62 (e (s p5 (s p115 (e l) (e l)) (s p115 l l))) (e (s p5 (s p115 l l)
  l)))) (e (e l))) (s p58 (s p27 (s p62 (e (s p5 (e l) (e l))) (e (s p5 (e l) l))) (s p62 (e (s
  p5 l l)) (e (s p5 l l)))) (s p27 (e (e l)) (e (e l))))) (s p61 (s p58 (e (s p62 (e l) (e l)))
  (e (e l))) (s p58 (s p27 (s p62 (e l) (e l)) (s p62 (e l) (e l))) (s p27 (e l) (e l))))) (s p17 (s
  p61 (s p58 (e (s p62 (e l) (e l))) (e l)) (s p58 (s p27 (s p74 (s p62 (s 68281 (s p5 l l) (s
  p5 l l)) (s 68281 (s p5 l l) (s p5 l l))) (s p62 (e l) (e l))) (s p74 (s p62 l l) (s p62
  (e l) (e l)))) (s p27 (s p74 (e l) (e l)) (s p74 (e l) (e l))))) (s p61 (s p58 (e l) (e l)) (s p58
  (s p27 (s p74 l (s p62 l l)) (s p74 l (s p62 l l))) (s p27 (s p74 l (e l)) (s p74 l (e
  l))))))) (s p73 (s p61 l (s p58 l l)) (s p61 l l)))) (s p79 (s 6343 (s p37 (s p73 (s p17 (e (e
  (e l))) (e (e l))) (s p17 (e (e l)) (e (e l)))) (s p73 (e (e l)) (e l))) (s p37 (s 10321 (s p85 (s
  p17 (s 20641 (e (s 41281 (e l) (e l))) (e (e l))) (s 20641 (e (s 41281 (e l) (e l))) (e l))) (s p17 (s
  20641 (s p27 (s 41281 (e l) (e l)) (s 41281 (e l) (e l))) (s p27 (e l) (e l))) (s 20641 (s p27 (s 41281
  (e l) (e l)) (s 41281 l l)) (s p27 (e l) (e l))))) (s p73 (s p85 (s p17 (e (e l)) (e (e l))) (s p17
  (s p27 (e l) (e l)) (s p27 (e l) (e l)))) (s p85 (s p17 (e (e l)) (e l)) (s p17 (s p27 (e l) (e
  l)) (s p27 l l))))) (s 10321 (s p85 l (s 20641 l l)) (s p73 (s p85 (e l) (e l)) (s p85 (e l) (e
  l)))))) (s 6343 (s p37 (s p73 (s p17 (e (e l)) (e l)) (s p17 (e l) (e l))) (s p73 (e l) (e l))) (s
  p37 (s 10321 (s p85 l (s p17 (s 20641 (s p61 l (s p27 l l)) (s p61 l (s p27 l l))) (s 20641 (s
  p61 l l) (s p61 l l)))) (s p73 (s p85 (s p17 (e l) (e l)) (s p17 (s p61 l (s p27 l l)) (s
  p61 l (s p27 l l)))) (s p85 (s p17 (e l) (e l)) (s p17 (s p61 l (s p27 l l)) (s p61 l l)))))
  (s 10321 (s p85 l l) (s p73 (s p85 l l) (s p85 l l)))))))))))) (s 487 (e (s 1117 (e (e (s p75 (s p37
  (s p46 u (s p17 u (e (e (e (s p5 (s p21 (e (s p39 (s p2 (s p69 (s p1 (e (s p0 u
  (e (d [p19] (s 24805831 (s p68 (e (s p135 (e l) (e l))) (e (s p34 (s p135 (e l) (s
  p159 l l)) (s p135 (e l) (s p159 l l))))) (s p68 (e (s p135 (e l) (e l))) (e (s
  p34 (s p135 (e l) (s p159 l l)) (s p135 (e l) (s p159 l l)))))))))) (e (s p0 (e (d
  [p19] l)) (e (d [p19] l))))) (s p1 (s p49 (e (b p0 [569] (e (d [p19] l)) (e (d [p19] l))))
  (e (s p0 (e (d [p19] l)) (e l)))) (s p49 (e (b p0 [569] (e l) (e l))) (e (s p0 (e l) (e
  l)))))) (s p69 (e (e (s p0 l l))) (s p49 (e (b p0 [569] l l)) (e (s p0 l l))))) (s
  p2 (s p69 (s p1 (e (s p0 (e l) (e l))) (e (s p0 (e l) (e l)))) (s p1 (s p49 (e
  (b p0 [569] l l)) (e (s p0 l l))) (s p49 (e (b p0 [569] l l)) (e (s p0 l l))))) (s
  p69 (e (e (s p0 l l))) (s p49 (e l) (e l)))))) (e (s p2 (s p69 (s p9 (s p1 (s
  p7 (e l) (e l)) (s p7 (e l) (e l))) (s p1 (e (s p0 l l)) (e l))) (s p9 (s p1 (s
  p49 (s p7 l l) (s p7 (e l) (e l))) (s p49 (s p7 l l) (s p7 l l))) (s p1 (s
  p49 (e l) (e l)) (s p49 (e l) (e l))))) (s p69 (s p9 (e l) (e l)) (s p9 (s p49 l (s
  p7 l l)) (s p49 l (e l))))))) (s p21 (e (s p39 (s p2 (s p69 (s p1 (e l) (e l)) (s
  p1 (s p49 l (e l)) (s p49 l (e l)))) (s p69 (e l) (s p49 l l))) (s p2 (s p69 (s
  p1 (e l) (e l)) (s p1 l l)) (s p69 (e l) (s p49 l l))))) (e (s p2 (s p69 (s p9 l
  l) (s p9 l l)) (s p69 l l)))))))))) (s p46 (e (e (e (s p5 (e l) l)))) (e (e (e l))))) (s p37 (s
  p46 (s p17 (s p33 (e (e (s p5 (s p104 u (e (s p2 (s p69 u (b p1 [743] (s p49 u (s
  p43 u (d [p95] (s p0 u (e (d [521] (s p68 (s p59 (e (e l)) (e (e l))) (s p59 (e (s
  p34 (e l) (e l))) (s p147 l (s p34 (d [p86] l) (d [p86] l))))))))))) (s p49 (s p43 u
  (d [569] (s p0 (e (d [521] (s p4 u (s p59 (s p8 u (s p126 u (e (e (e (e (d
  [7523,1483] (s p3 l l)))))))) (s p8 (s p126 u (e (d [p86] (e (e (b 834480901 [7523] (s
  1073733343 (e (s p3 (d [18097] l) l)) (e (s p3 l l))) (s 1073733343 (d [7247] (s p3 (b
  3337923607 [18097,6983] l l) l)) (d [7247] (s p3 l l))))))))) (s p126 (e (d [p86] (e (e (s
  834480901 (s 1162107871 (s p3 l l) (s p3 l l)) (s 1162107871 (b p3 [7247] l l) (b
  p3 [7247] l l))))))) (e (d [p86] (e (e l)))))))))) (e (d [521] (s p4 (s p59 (s p126 (s
  p34 (e l) (e l)) (s p34 l l)) (s p126 (s p34 l l) (s p34 l l))) (s p59 (s
  p126 (s p34 l l) (s p34 l l)) (s p126 (s p34 l l) (s p34 l l))))))))) (s p43
  (e (s p0 (e (d [521] (s p4 (s p59 (s p8 (e l) (e l)) (s p8 (s p147 l l) (s
  p147 l l))) (s p59 (s p8 (e l) (e l)) (s p8 (s p147 l l) (s p147 l l)))))) (e (d
  [521] (s p4 (s p68 l l) (s p68 l l)))))) (d [p95] (s p0 (e (d [521] l)) (e (d [521]
  l)))))))) (s p69 (d [743] (s p43 (e (s p0 (e (d [521] (s p59 l l))) (e (d [521] l)))) (d
  [p95] (s p0 (e (d [521] l)) (e (d [521] l)))))) (b p49 [743] (s p43 (d [569] (s p0 (e l) (e
  l))) (d [569] (s p0 (e l) (e l)))) (s p43 (e (s p0 (e l) (e l))) (d [p95] l))))))) (s p104 (e
  (s p2 (s p69 (s p1 (s p43 (e (e (e (e l)))) (d [p95] (e (e l)))) (s p43 (e (e l)) (d
  [p95] (e l)))) (s p1 (s p49 (s p43 (d [569] (e l)) (d [569] (e l))) (s p43 (e (e l)) (d
  [p95] (e l)))) (s p49 (s p43 (d [569] (e l)) (d [569] l)) (s p43 (e l) (d [p95] l))))) (s p69
  (e (s p43 (e l) (d [p95] l))) (s p49 (s p43 l l) (s p43 l l))))) (e (s p2 (s p69 (b
  p1 [743] (s p43 l l) (s p43 l l)) (b p1 [743] (s p49 (s p43 l l) (s p43 l l)) (s
  p49 (s p43 l l) (s p43 l l)))) (s p69 (d [743] l) (b p49 [743] l l)))))))) (e (e (s p5
  (s 202183 (e l) (e l)) (s 202183 l (e l)))))) (s p33 (e (e (s p5 (s p104 (s p21 l l) (s p21 l
  l)) (s p104 l l)))) (e (e (s p5 l l))))) (s p17 (s p33 (e (e (s p5 (s p104 l l) (s p104 l
  l)))) (e (e (s p5 l l)))) (s p33 (e (e l)) (e (e l))))) (s p46 (s p33 (e l) (e l)) (s p33 (e l) (e
  l))))))) (s 1663 (e (s p79 (s p75 (s p37 (s p46 (s p17 (e (e (e (s p5 u (e (e (s p2 (e (s
  p1 (s 1397761 (s p43 (s p138 (s p14 (s p121 (e (e (s p59 u (e (e (b 255311743 [p86]
  (e (d [10333] (e (b p16 [7247] (s p3 (e (d [p6] l)) (e l)) (s p3 (e (d [p6] l)) (e
  l)))))) (e (d [10333] (e (b p16 [7247] (s p3 l l) (s p3 l l))))))))))) (e (e (s
  p59 (e (s 89456671 l l)) (e l))))) (s p121 (e (e (s p59 (s p31 l l) (s p31 l l)))) (e
  (e (s p59 l l))))) (s p14 (e (e (e l))) (e (e (e l))))) (s p138 (s p14 (s p121 (e (e (s
  p59 l l))) (e (e l))) (s p121 (e (e l)) (e (e l)))) (s p14 (e (e l)) (e (e l))))) (s p65 (s
  p43 (e (e (e l))) (e (e (e l)))) (s p43 (s p14 (e (e l)) (s p60 (e l) (e l))) (s p14 (d
  [p95] (e l)) (b p60 [p95] l (e l)))))) (s 1397761 (s p43 (s p138 (s p14 (s p121 (e (s
  p4 l l)) (e l)) (s p121 (e l) (e l))) (s p14 (e (e l)) (e l))) (s p138 (s p14 (s p121
  (e l) (e l)) (s p121 (e l) (e l))) (s p14 (e l) (e l)))) (s p65 (s p43 (e (e l)) (e (e l))) (s
  p43 (s p14 (e l) (s p60 l l)) (s p14 (d [p95] l) (b p60 [p95] l l))))))) (e (s 1397761
  (s p43 (s p138 l l) (s p138 l l)) (s p65 (s p43 (e l) (e l)) (s p43 (s p14 l l) (s
  p14 l l)))))))))))) (e (e (e (s p5 (s p21 (e l) (e l)) (s p21 l l)))))) (s p17 (e (e (e (s
  p5 (e l) (e l))))) (e (e (e l))))) (s p46 (e (e (e l))) (e (e l)))) (s p37 (s p46 (s p17 (s p33
  (e (e (s p5 l l))) (e (e l))) (s p33 (e (e l)) (e (e l)))) (s p17 (s p33 (e (e l)) (e (e l))) (s
  p33 (e (e l)) (e l)))) (s p46 (s p33 (e l) (e l)) (s p33 (e l) (e l))))) (s p75 (s p37 (s p46 (s
  p17 (e (e (e l))) (e (e l))) (s p17 (e (e l)) (e (e l)))) (s p46 (e l) (e l))) (s p37 (s p46 (s p17
  (s p33 (e l) (e l)) (s p33 (e l) (e l))) (s p17 (s p33 (e l) (e l)) (s p33 (e l) (e l)))) (s p46
  (s p33 l l) (s p33 l l)))))) (s 3301 (s p79 (s p75 (s p37 (s p46 (s p17 (s p58 (e l) (e l)) (s
  p58 (e l) (e l))) (s p17 (s p58 (e l) (e l)) (s p58 l l))) (s p46 l l)) (s p37 (s p46 (s p17 (s
  p33 l l) (s p33 l l)) (s p17 (s p33 l l) (s p33 l l))) (s p46 l l))) (s p75 (s p37 (s p46 (s
  p17 (s p58 l l) (s p58 l l)) (s p17 (s p58 l l) (s p58 l l))) (s p46 l l)) (s p37 (s p46 l l)
  (s p46 l l)))) (s p79 (s p75 (s p37 (s p46 (s p17 (e l) (e l)) (s p17 (e l) (e l))) (s p46 l l))
  (s p37 (s p46 l l) (s p46 l l))) (s p75 (s p37 (s p46 l l) (s p46 l l)) (s p37 (s p46 l l) (s
  p46 l l)))))))) (e (s 1117 (s 1951 (e (s p75 l l)) (e (s p75 l l))) (s 1663 (s 1951 (e (s p79 (s p75 l
  l) (s p75 l l))) (e (s p79 l l))) (s 1951 (s 3301 (s p79 l l) (s p79 l l)) (s 3301 l (s p79 l l)))))))))
  (e (s 487 (e (s 1117 (e l) (s 1663 (e l) (s 3301 l l)))) (e (s 1117 (s 1951 l l) (s 1663 l l)))))) (s 199 (e
  (s 397 (s 487 (e (s 1117 l (s 1663 l l))) (e (s 1117 l l))) (s 487 (e l) (e l)))) (e (s 487 (e l) (e l))))))
  (s 103 (s 127 (s 199 (e (s 397 (e (s 823 (s 991 (e (e l)) (e l)) (s 991 (e l) (e l)))) (e (s 823 (s 991 (e l)
  (e l)) (s 991 (e l) (e l)))))) (e (e (s 823 (s 991 l l) (s 991 l l))))) (s 199 (e (s 397 (e l) (e l))) (e (e
  l)))) (s 127 (s 199 (e (s 397 (e l) (e l))) (e (e l))) (s 199 (e l) (e l))))) (s 61 (s 103 (s 127 (s 199 (e (s
  397 (s 487 (s 823 (e l) (e l)) (s 823 l l)) (s 487 (s 823 l l) (s 823 l l)))) (e (s 487 (s 823 l l) (s 823 l
  l)))) (s 199 (e l) (e l))) (s 127 (s 199 (e l) (e l)) (s 199 (e l) (e l)))) (s 103 (s 127 (s 199 (e l) (e l))
  (s 199 l (e l))) (s 127 (s 199 (e l) (e l)) (s 199 l l))))) (s 43 (e (s 103 (s 127 (s 199 l (e l)) (s 199 l
  l)) (s 127 (s 199 l l) l))) (e (s 103 (s 127 l l) (s 127 l l)))))) (e (s 31 (s 43 (s 61 (e (s 127 (s 199 l l)
  l)) (e (s 127 l l))) (s 61 (e (s 127 l l)) (e l))) (s 43 (e l) (e l))))) (s 13 (s 23 (s 31 (e (s 61 (s 103 (s
  127 (s 199 l l) l) (s 127 (s 199 l l) l)) (s 103 (s 127 l l) (s 127 l l)))) (e (s 103 l l))) (s 31 (s 47 (s 61
  (s 103 (s 127 l l) (s 127 l l)) (s 103 (s 127 l l) (s 127 l l))) (s 61 (s 103 l l) (s 103 l l))) (s 47 (e l)
  (e l)))) (s 23 (s 31 (e (s 61 (e l) (e l))) (e l)) (s 31 (s 41 l (s 47 (s 61 l l) (s 61 l l))) (s 41 l l)))))
  (s 11 (e (s 31 l l)) (e (s 23 (s 31 l l) (s 31 l l)))))) (e (s 7 (e (s 13 (e l) (e l))) l)))

set_option maxHeartbeats 400000000 in
private theorem ok_H1 : chk tree_H1 (Frame.mk [313, 157, 79] [5, 19, 29, 59, 109, 139, 439, 619, 859, 1039, 1279, 2539, 5119] [] 3968960 3882139 2 3) = true := by
  decide +kernel

-- Section 8. Step proof.

private theorem led_of_sub {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    {R : ℕ} (hR : R ∣ 2 ^ m + 1) {r k : ℕ} (hRk : 5 ^ r ∣ R)
    {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hXn : X.Nodup) (hXk : 5 ^ k ∣ succProd X)
    (hrk : r + k ≤ 4) :
    ∀ T : Finset ℕ, T ⊆ P → (∀ q ∈ T, q ∉ X) → ¬ 5 ^ (4 - r - k + 1) ∣ ∏ q ∈ T, (q + 1) := by
  intro T hTP hTX hTd
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  have hsub : T ∪ X.toFinset ⊆ P := Finset.union_subset hTP fun x hx => hXP x (List.mem_toFinset.mp hx)
  have hprod : ∏ q ∈ T ∪ X.toFinset, (q + 1) = (∏ q ∈ T, (q + 1)) * succProd X := by
    rw [Finset.prod_union hdisj, succProd_eq hXn]
  have h5all : 5 ^ (4 + 1) ∣ R * (1 + 5 ^ 4) * ∏ q ∈ T ∪ X.toFinset, (q + 1) := by
    rw [hprod]
    have h1 := Nat.mul_dvd_mul hRk (Nat.mul_dvd_mul hTd hXk)
    rw [← pow_add, ← pow_add, show r + (4 - r - k + 1 + k) = 4 + 1 by omega] at h1
    have h2 : R * ((∏ q ∈ T, (q + 1)) * succProd X) ∣ R * (1 + 5 ^ 4) * ((∏ q ∈ T, (q + 1)) * succProd X) :=
      ⟨1 + 5 ^ 4, by ring⟩
    exact h1.trans h2
  exact kill_v5 hP h5 E hR hsub h5all

private theorem not_mem_of_v5_one {Q : Finset ℕ}
    (hcount : (∑ q ∈ Q, (q + 1).factorization 5) = 2)
    (h25 : ∃ q ∈ Q, 25 ∣ q + 1)
    {y : ℕ} (hyF : y ∉ ({79, 157, 313} : Finset ℕ))
    (h5 : 5 ∣ y + 1) (hn25 : ¬ 25 ∣ y + 1) :
    y ∉ Q ∪ ({79, 157, 313} : Finset ℕ) := by
  intro hyP
  rcases Finset.mem_union.mp hyP with hyQ | hyF'
  · obtain ⟨q0, hq0Q, hq025⟩ := h25
    have hne : q0 ≠ y := by
      rintro rfl
      exact hn25 hq025
    have hp5 : Nat.Prime 5 := by decide
    have hv_q0 : 2 ≤ (q0 + 1).factorization 5 :=
      (hp5.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hq025)
    have hv_y : 1 ≤ (y + 1).factorization 5 :=
      hp5.factorization_pos_of_dvd (by omega) h5
    have hsub : ({q0, y} : Finset ℕ) ⊆ Q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => (q + 1).factorization 5) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at hle
    omega
  · exact hyF hyF'

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro a Q ha4 ha128 _ hQ bal hcount h25
  exfalso
  let F : Finset ℕ := {79, 157, 313}
  let P : Finset ℕ := Q ∪ F
  have hdisj : Disjoint Q F := Finset.disjoint_left.mpr fun q hq hF => (hQ q hq).2.2.2 hF
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpQ | hpF
    · exact ⟨(hQ p hpQ).1, (hQ p hpQ).2.1⟩
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hpF
      rcases hpF with rfl | rfl | rfl <;> norm_num
  have h5P : 5 ∉ P := by
    intro hp
    rcases Finset.mem_union.mp hp with hpQ | hpF
    · exact (hQ 5 hpQ).2.2.1 rfl
    · revert hpF; decide
  have E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p := by
    have hp1 : ∏ p ∈ P, (p + 1) = (∏ q ∈ Q, (q + 1)) * 3968960 := by
      rw [Finset.prod_union hdisj, show (∏ p ∈ F, (p + 1)) = 3968960 by decide]
    have hp0 : ∏ p ∈ P, p = (∏ q ∈ Q, q) * 3882139 := by
      rw [Finset.prod_union hdisj, show (∏ p ∈ F, p) = 3882139 by decide]
    rw [hp1, hp0, show 1 + 5 ^ 4 = 626 by norm_num, show 5 ^ 4 = 625 by norm_num]
    calc (2 ^ a + 1) * 626 * ((∏ q ∈ Q, (q + 1)) * 3968960)
        = ((2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1)) * 19410695 := by ring
      _ = (2 ^ (a + 1) * 125 * ∏ q ∈ Q, q) * 19410695 := by rw [bal]
      _ = 2 ^ (a + 1) * 625 * ((∏ q ∈ Q, q) * 3882139) := by ring
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, _, S3, _, -, S6, _, S8⟩ := facts hP (hK5 4) E
  have h313d : 313 ∣ 1 + 5 ^ 4 := by norm_num
  have h313lock : ∀ p ∈ P, ¬ 313 ∣ p + 1 := S8 313 (by norm_num) (by norm_num) (hn5 (by norm_num)) h313d
  have C : Ctx P a :=
    {
      hP := hP
      E := by
        have e1 : (1 + 5 ^ 4 : ℕ) = 626 := by norm_num
        have e2 : (5 ^ 4 : ℕ) = 625 := by norm_num
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hm := ha128
    }
  have h5d : 5 ∣ 2 ^ a + 1 := five_dvd_two_pow_add_one ha4
  have hX0 : ∀ x ∈ ([313, 157, 79] : List ℕ), x ∈ P := by
    intro x hx
    apply Finset.mem_union_right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hbase : (Frame.mk [313, 157, 79] [5, 19, 29, 59, 109, 139, 439, 619, 859, 1039, 1279, 2539, 5119] [] 3968960 3882139 2 3).Holds P := by
    refine ⟨hX0, by decide, ?_, ?_, by decide, by decide, ?_, by decide, by decide, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h5P
      all_goals exact not_mem_of_v5_one hcount h25 (by decide) (by norm_num) (by norm_num)
    · intro p hp hp3
      change p < 3 at hp3
      have hpp := (hP p hp).1
      have hp2 := (hP p hp).2
      have hge2 := hpp.two_le
      omega
    · intro c hc hno hex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · obtain ⟨p, hp, hd⟩ := hex; exact absurd hd (h313lock p hp)
      · exact absurd (by norm_num : 157 ∣ 313 + 1) (hno 313 (by simp))
      · exact absurd (by norm_num : 79 ∣ 157 + 1) (hno 157 (by simp))
    · exact led_of_sub hP h5P E h5d (r := 1) (k := 1) (by norm_num) hX0 (by decide) (by decide) (by omega)
  exact chk_sound C tree_H1 _ ok_H1 hbase

end OMA.P_Erdos1052_z5_e4_25supplier_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  exact OMA.P_Erdos1052_z5_e4_25supplier_H1.step_proof
