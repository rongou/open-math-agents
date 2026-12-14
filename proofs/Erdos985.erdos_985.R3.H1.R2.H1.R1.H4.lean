import OMAReductions.R_Erdos985_erdos_985_R3_H1_R2_H1_R1

/-! # Finite verification of the exceptional prime-index families

The sieve counts at most 669 primes below 5000 and 1229 below 10000.
For every prime modulus in the two exceptional families, scan primes
below 6578 until their modular-power incidences prove the required
inequality, allowing a prime to contribute to each subgroup it meets.
The 113 batches cover every integer from 2792 through 10000. -/
-- Credit: @Aranduil
open Finset
namespace FinitePrimeCounts

def base : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

/-- Every prime passes this inexpensive sieve. -/
def possible (q : ℕ) : Bool := if q ≤ 97 then decide q.Prime else Nat.gcd q base.prod == 1

private lemma possible_prime {q : ℕ} (h : q.Prime) : possible q = true := by
  by_cases small : q≤97
  · simp [possible, small, h]
  · have hc : q.Coprime base.prod := h.coprime_iff_not_dvd.mpr (by
      intro hd
      have he : (∏ x ∈ base.toFinset, x) = base.prod := by decide +kernel
      obtain ⟨r,hr,div⟩ := (h.prime.dvd_finsetProd_iff _).mp (he ▸ hd)
      have hsmall : base.all (fun r => decide (0<r ∧ r≤97)) = true := by decide
      have hr' := of_decide_eq_true (List.all_eq_true.mp hsmall r (List.mem_toFinset.mp hr))
      have le := Nat.le_of_dvd hr'.1 div
      omega)
    simpa only [possible, if_neg small, beq_iff_eq] using hc.gcd_eq_one

def tally (o : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally o n + (possible (o+n)).toNat

def blocks : ℕ → ℕ
  | 0 => 0
  | n+1 => blocks n + tally (100*n) 100

private lemma add_tally (o n : ℕ) : ((range (o+n)).filter Nat.Prime).card ≤
    ((range o).filter Nat.Prime).card + tally o n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Nat.add_succ, Finset.range_add_one, Finset.filter_insert, tally]
    by_cases h : (o+n).Prime
    · simp [h, possible_prime h, Finset.card_insert_of_notMem] at *
      omega
    · simp [h]
      omega

private lemma le_blocks (n : ℕ) : ((range (100*n)).filter Nat.Prime).card ≤ blocks n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [Nat.mul_succ, blocks]
    exact (add_tally _ _).trans (Nat.add_le_add_right ih _)

def cap (p : ℕ) := if p≤5000 then 669 else 1229

private theorem block5 : blocks 50 = 669 := by decide +kernel

private theorem block10 : blocks 100 = 1229 := by decide +kernel

theorem upper {p : ℕ} (hi : p≤10000) : ((range p).filter Nat.Prime).card ≤ cap p := by
  have grow {b : ℕ} (hle : p≤100*b) := Finset.card_le_card (Finset.filter_subset_filter Nat.Prime
    (Finset.range_subset_range.mpr hle))
  by_cases lo : p≤5000
  · simpa only [cap,if_pos lo,block5] using (grow (b:=50) lo).trans (le_blocks 50)
  · simpa only [cap,if_neg lo,block10] using (grow (b:=100) hi).trans (le_blocks 100)

private lemma possible_sound {q : ℕ} (bound : q≤10000) (ck : possible q=true) : q.Prime := by
  by_cases small : q≤97
  · simpa only [possible,if_pos small, decide_eq_true_eq] using ck
  have rel : q.Coprime base.prod := by simpa only [possible, if_neg small, beq_iff_eq] using ck
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro m hm ms hd
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  have sup : q.sqrt < 101 := Nat.sqrt_lt.mpr (by omega)
  have rl := Nat.le_of_dvd (show 0 < m by omega) rd
  have tab : ∀ i : Fin 101, i.val.Prime → i.val∈base := by decide +kernel
  have mb : r∈base := tab ⟨r,by omega⟩ rp
  exact rp.not_dvd_one (rel.gcd_eq_one ▸ Nat.dvd_gcd (rd.trans hd) (List.dvd_prod mb))

/-- The scan uses each potential prime witness below 6578 at most once. -/
def pool : List ℕ := (List.range 6578).filter possible

def hit (p d q : ℕ) := decide (q<p) && (q^((p-1)/d)%p == 1)

def hits (p d : ℕ) := (((range p).filter Nat.Prime).filter (fun q : ℕ => (q : ZMod p)^((p-1)/d)=1)).card

private lemma witnesses {p : ℕ} (hp : p.Prime) (d : ℕ) : pool.countP (hit p d) ≤ hits p d := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have nodup : pool.Nodup := List.nodup_range.filter _
  rw [List.countP_eq_length_filter, ←List.toFinset_card_of_nodup (nodup.filter _)]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨mem,ck⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
  obtain ⟨inRange,pass⟩ := List.mem_filter.mp (show q∈(List.range 6578).filter possible from mem)
  have qprime := possible_sound (q:=q) (by have := List.mem_range.mp inRange; omega) pass
  have cond : q<p ∧ q^((p-1)/d)%p=1 := by simpa only [hit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using ck
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr cond.1,
    qprime⟩,?_⟩
  apply ZMod.val_injective p
  rw [←Nat.cast_pow, ZMod.val_natCast, ZMod.val_one'' hp.ne_one]
  exact cond.2

/-- Stop the scan once the required number of incidences has been witnessed. -/
def covers (p a b c den : ℕ) : ℕ → List ℕ → Bool
  | n, [] => n == 0
  | n, q::qs =>
    if n=0 then true else
      covers p a b c den (n-den*((hit p a q).toNat+(hit p b q).toNat+(hit p c q).toNat)) qs

private lemma covers_sound (p a b c den n : ℕ) (qs : List ℕ) (ok : covers p a b c den n qs=true) :
    n ≤ den*(qs.countP (hit p a) + qs.countP (hit p b) + qs.countP (hit p c)) := by
  induction qs generalizing n with
  | nil => simpa [covers] using ok
  | cons q qs ih =>
    by_cases zero : n=0
    · simp [zero]
    have hn := ih _ (by simpa only [covers, if_neg zero] using ok)
    let w := (hit p a q).toNat+(hit p b q).toNat+(hit p c q).toNat
    have le : n ≤ den*w + den*(qs.countP (hit p a)+qs.countP (hit p b)+qs.countP (hit p c)) := by
      dsimp [w]; omega
    apply le.trans
    apply le_of_eq
    rw [←Nat.mul_add]
    apply congrArg (fun z => den*z)
    simp only [List.countP_cons, w]
    cases hit p a q <;> cases hit p b q <;> cases hit p c q <;> simp <;> omega

theorem sufficient {p : ℕ} (hp : p.Prime) (hi : p≤10000) (a b c den : ℕ)
    (ck : covers p a b c den (cap p) pool=true) :
    ((range p).filter Nat.Prime).card ≤ den*(hits p a + hits p b + hits p c) := by
  exact (upper hi).trans ((covers_sound _ _ _ _ _ _ _ ck).trans
    (Nat.mul_le_mul_left den (Nat.add_le_add (Nat.add_le_add (witnesses hp a) (witnesses hp b)) (witnesses hp c))))
def covered (p : ℕ) : Bool :=
  if possible p then
    let F := (p-1).primeFactors
    let r := F.sup id
    if F={2,5,7} then covers p 10 14 35 35 (cap p) pool
    else if 3<r ∧ F={2,3,r} then covers p 6 (2*r) (3*r) r (cap p) pool
    else true
  else true

def batch (i : ℕ) : Bool :=
  (List.range' (2792+64*i) (min 64 (10001-(2792+64*i)))).all covered
private lemma at_prime {p : ℕ} (lo : 2791<p) (hi : p≤10000)
    (ck : ∀ i < 113, batch i=true) : covered p=true := by
  let i := (p-2792)/64
  have hh : i<113 := by dsimp [i]; omega
  apply List.all_eq_true.mp (ck i hh) p
  apply List.mem_range'_1.mpr
  dsimp [i]
  omega

theorem finite_result (p : ℕ) (hp : p.Prime) (hi : p≤10000)
    (verified : covered p=true) :
    (∀ r : ℕ, 3<r → (p-1).primeFactors={2,3,r} →
      ((range p).filter Nat.Prime).card ≤ r*(hits p 6 + hits p (2*r) + hits p (3*r))) ∧
    ((p-1).primeFactors={2,5,7} → ((range p).filter Nat.Prime).card ≤ 35*(hits p 10 + hits p 14 + hits p 35)) := by
  have good := possible_prime hp
  constructor
  · intro r hr eq
    have ne : ({2,3,r} : Finset ℕ) ≠ {2,5,7} := by
      intro he
      have h : 3 ∈ ({2,3,r} : Finset ℕ) := by simp
      rw [he] at h
      exact (by decide : 3 ∉ ({2,5,7} : Finset ℕ)) h
    have su : ({2,3,r} : Finset ℕ).sup id = r := by
      simp [Finset.sup_insert, Nat.max_eq_right (show 2≤r by omega), Nat.max_eq_right (show 3≤r by omega)]
    apply sufficient hp hi
    simpa only [covered,good,if_true,eq,ne,if_false,su,hr, and_self] using verified
  · intro eq
    apply sufficient hp hi
    simpa only [covered,good,if_true,eq] using verified

private theorem segment0 (i : ℕ) (hi : i < 16) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment1 (i : ℕ) (lo : 16 ≤ i) (hi : i < 32) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment2 (i : ℕ) (lo : 32 ≤ i) (hi : i < 48) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment3 (i : ℕ) (lo : 48 ≤ i) (hi : i < 64) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment4 (i : ℕ) (lo : 64 ≤ i) (hi : i < 80) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment5 (i : ℕ) (lo : 80 ≤ i) (hi : i < 96) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment6 (i : ℕ) (lo : 96 ≤ i) (hi : i < 112) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem segment7 (i : ℕ) (lo : 112 ≤ i) (hi : i < 113) : batch i = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

private theorem checked (i : ℕ) (hi : i<113) : batch i=true := by
  by_cases h0 : i<16
  · exact segment0 i h0
  by_cases h1 : i<32
  · exact segment1 i (by omega) h1
  by_cases h2 : i<48
  · exact segment2 i (by omega) h2
  by_cases h3 : i<64
  · exact segment3 i (by omega) h3
  by_cases h4 : i<80
  · exact segment4 i (by omega) h4
  by_cases h5 : i<96
  · exact segment5 i (by omega) h5
  by_cases h6 : i<112
  · exact segment6 i (by omega) h6
  exact segment7 i (by omega) hi

end FinitePrimeCounts

theorem OMA.solution : OMA.R_Erdos985_erdos_985_R3_H1_R2_H1_R1.H4 := by
  intro p hp lo hi
  exact FinitePrimeCounts.finite_result p hp hi (FinitePrimeCounts.at_prime lo hi FinitePrimeCounts.checked)
