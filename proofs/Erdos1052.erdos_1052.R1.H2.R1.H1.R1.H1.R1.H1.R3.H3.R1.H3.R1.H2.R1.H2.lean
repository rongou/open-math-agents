import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1

/-!
For the second numerical hypothesis, the successor of the reserved prime contributes
at least two factors of three. The valuation ledger gives at most four. Separate
kernel-checked finite searches exclude the cases of two, three and four factors.
Each branch uses the remaining successor labels and the product bound of its prefix.

The prime-successor argument adapts the component search of NonEstSpes in PR 44930.
The reduction descends from the component partition by drdedge and the odd-prime
seed reduction by MacChan1203 in PR 56537.
-/

section

/- The merged Search243 prefix language with its two-special-root pruning leaf disabled. -/

open Finset

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

inductive Cert where
  | cap | over | under
  | jump (M : ℕ) (factors : List ℕ) (next : Cert)
  | split (yes no : Cert)

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => false
  | .over => decide (243*X.prod ≤ 128*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547

  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

theorem sound {Q : Finset ℕ} (R : Rules Q) (t : Cert) (X : List ℕ) (N : ℕ)
    (hN : 4≤N) (h : Prefix Q X N) (valid : check X N t = true) : False := by
  induction t generalizing X N with
  | cap => simp [check] at valid
  | «over» => exact (Nat.not_le.mpr (R.excess X N h)) (of_decide_eq_true valid)
  | «under» => exact R.deficit X N hN h (of_decide_eq_true valid)
  | jump M fs t ih =>
    obtain ⟨⟨hm,table⟩,go⟩ := (show (_ ∧ _) ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    obtain ⟨hl,hu⟩ := of_decide_eq_true hm
    apply ih X M (hN.trans hl) ⟨h.1,?_⟩ go
    intro p
    rw [h.2]
    constructor
    · exact fun ⟨hq,hp⟩ => ⟨hq,hp.trans_le hl⟩
    rintro ⟨hq,hp⟩
    refine ⟨hq,?_⟩
    by_contra! hn
    have hr := R.scan X N hN h p hq hn (hp.trans_le hu)
    have ht := List.all_eq_true.mp table p hr
    simp only [screen,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
    obtain ⟨h23,h137,h547⟩ := R.clean p hq
    rcases ht with hbad | ⟨d,_,hd,hp',hm⟩
    · omega
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (R.prime p hq)).mp hdvd with rfl|rfl <;> omega
  | split a b ia ib =>
    obtain ⟨ha,hb⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    by_cases hn : N ∈ Q
    · apply ia (N::X) (N+1) (by omega) ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2,h.1⟩,?_⟩ ha
      intro q
      simp only [List.mem_cons,h.2]
      constructor
      · rintro (rfl | ⟨hq,lt⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        by_cases he : q=N
        · exact Or.inl he
        · exact Or.inr ⟨hq,by omega⟩
    · apply ib X (N+1) (by omega) ⟨h.1,?_⟩ hb
      intro q
      rw [h.2]
      constructor
      · rintro ⟨hq,lt⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        have : q≠N := fun e => hn (e ▸ hq)
        exact ⟨hq,by omega⟩
end Search243


namespace Search243
open Finset
theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _


end Search243

end

section

/- A uniform upper bound for the unseen factors, adapted from the merged Search243 proof of the seven-three component step. -/

open Finset

namespace OMA.ShiftTreeTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end OMA.ShiftTreeTail

namespace OMA.ShiftTreeTail

/-- A unit-cost ordinary label in the global ledger can appear in at most one
successor; if it appears, it belongs to the finite support. -/
theorem ordinary_label {Q : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (ledger : (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0) :
    (∀ p ∈ Q, r ∣ p+1 → r ∈ Q) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q := by
  classical
  have positive {p : ℕ} (dv : r ∣ p+1) : 1 ≤ (p+1).factorization r :=
    pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  constructor
  · intro p hp dv
    by_contra miss
    rw [if_neg miss] at ledger
    have lower := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization r)
      (fun _ _ => Nat.zero_le _) hp
    have := positive dv
    omega
  · intro p hp q hq dp dq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ Q :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (s+1).factorization r)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at pair
    have lp := positive dp
    have lq := positive dq
    split at ledger <;> omega


end OMA.ShiftTreeTail

end

section

/- Search semantics for the residual ordinary-prime and ternary budgets. -/
namespace Search243
open Finset



theorem ledger_avail {X : List ℕ} {c : ℕ} (cx : c ∈ X.toFinset)
    (unused : ∀ r ∈ X.toFinset, ¬ c ∣ r+1) : c ∈ (avail X).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp cx, List.all_eq_true.mpr ?_⟩
  intro r hr
  exact bne_iff_ne.mpr fun h => unused r (List.mem_toFinset.mpr hr) (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem ledger_frontier_child {Q : Finset ℕ} {X : List ℕ} (hX : X.toFinset ⊆ Q)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ p ∈ Q, (p+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨closed, one⟩ := OMA.ShiftTreeTail.ordinary_label hc (ledger c hc hc5)
  have cq := closed p hpQ hd
  have unique (r : ℕ) (hr : r ∈ Q) (dv : c ∣ r+1) : r = p := one r hr p hpQ dv hd
  refine ⟨?_,fun r hr dv => unique r (mem_sdiff.mp hr).1 dv⟩
  by_cases cx : c ∈ X.toFinset
  · exact Or.inr (ledger_avail cx fun r hr dv => hpX (unique r (hX hr) dv ▸ hr))
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem ledger_shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => hl.not_gt ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := ledger_frontier_child hX ledger hc hc5 pn hd
  have nc : c < N := by
    have hodd := (pr p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · obtain ⟨cq,miss⟩ := mem_sdiff.mp outside
      exact False.elim (miss (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := ledger c hc hc5
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c :=
    Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have cap : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by split at hbal <;> omega
  exact ⟨ch, le_antisymm (hs.trans cap) hv⟩


end Search243

end

section

/- Factor a suffix root without an upper bound on its size. -/

namespace Search243
open Finset


end Search243

end

section

/- Lower bounds for the least suffix root having each ordinary, ternary, or Mersenne label. -/

namespace Search243.RootFloor

open Finset

/-- Keep the largest selected factor with each truncated subset product. -/
def tagged (cap : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | r :: rs =>
    let ps := tagged cap rs
    ps ++ ((ps.map fun s => (r * s.1, max r s.2)).filter fun s => s.1 ≤ cap)

theorem tagged_mem {cap : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r) (size : ∏ r ∈ F,r ≤ cap) :
    ((∏ r ∈ F,r), F.sup id) ∈ tagged cap O := by
  classical
  induction O generalizing F with
  | nil =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by simpa using sub r hr
    simp [h, tagged]
  | cons r rs ih =>
    by_cases hr : r ∈ F
    · let G := F.erase r
      have hprod := Finset.mul_prod_erase F (fun t : ℕ => t) hr
      have hsup : max r (G.sup id) = F.sup id := by
        rw [← Finset.insert_erase hr]; simp [G]
      have ss : ∀ t ∈ G, t ∈ rs := fun t ht =>
        (List.mem_cons.mp (sub _ (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
      have sg : ∏ t ∈ G,t ≤ cap := (Nat.le_mul_of_pos_left _ (pos r hr)).trans
        (show r * (∏ t ∈ G,t) ≤ cap from hprod ▸ size)
      have mem := ih G ss (fun t ht => pos t (mem_of_mem_erase ht)) sg
      apply List.mem_append_right
      apply List.mem_filter.mpr ⟨?_, by simpa using size⟩
      exact List.mem_map.mpr ⟨_,mem,Prod.ext hprod hsup⟩
    · apply List.mem_append_left
      apply ih F _ pos size
      intro t ht
      exact (List.mem_cons.mp (sub t ht)).resolve_left (fun e => hr (e ▸ ht))

/-- Examine at most `fuel` successive powers of two in one shape. -/
def series (reject : ℕ → Bool) (N cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max N (s-1))
  | f+1, s =>
    if cap ≤ s-1 then cap else
    if N ≤ s-1 ∧ reject (s-1) = false then s-1 else series reject N cap f (2*s)

theorem series_lo (reject : ℕ → Bool) {N cap : ℕ} (h : N ≤ cap) (fuel s : ℕ) :
    N ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => simp [series,h]
  | succ f ih =>
    simp only [series]
    split
    · exact h
    · split
      · rename_i a; exact a.1
      · exact ih _

theorem series_sound {reject : ℕ → Bool} {N cap p : ℕ} (hp : N ≤ p) (ok : reject p = false)
    (fuel s d : ℕ) (he : p+1 = 2^d*s) : series reject N cap fuel s ≤ p := by
  have hs : s-1 ≤ p := by
    have t := Nat.le_mul_of_pos_left s (by positivity : 0 < 2^d)
    omega
  induction fuel generalizing s d with
  | zero => exact (min_le_right _ _).trans (max_le hp hs)
  | succ f ih =>
    simp only [series]
    split
    · omega
    split
    · exact hs
    · rename_i hn
      cases d with
      | zero => simp only [pow_zero, one_mul] at he; exact (hn (by simpa [←he] using And.intro hp ok)).elim
      | succ d =>
        have e : p+1 = 2^d*(2*s) := by rw [he,pow_succ]; ring
        have big := Nat.le_mul_of_pos_left (2*s) (by positivity : 0 < 2^d)
        exact ih (2*s) d e (by omega)

def baseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  let l := ((N+1)/v).log2
  series reject N cap fuel (2^l*v)

theorem baseFloor_sound {reject : ℕ → Bool} {N cap p a u : ℕ} (fuel : ℕ)
    (hp : N ≤ p) (ok : reject p = false) (ha : 0 < a) (he : p+1 = 2^a*u) :
    baseFloor reject N cap fuel u ≤ p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hu : 0 < 2*u := by
    by_contra! h
    have hu : u=0 := by omega
    simp [hu] at he
  have eq : p+1 = 2^d*(2*u) := by rw [he,pow_succ]; ring
  let l := ((N+1)/(2*u)).log2
  have divle : (N+1)/(2*u) ≤ 2^d := by
    have := Nat.div_le_div_right (c:=2*u) (show N+1 ≤ p+1 by omega)
    simpa [eq,Nat.mul_div_cancel _ hu] using this
  have hh : l ≤ d := by
    by_cases h : (N+1)/(2*u) = 0
    · simp [l,h]
    have hl := (Nat.log2_lt h).mpr (show (N+1)/(2*u) < 2^(d+1) by
      rw [pow_succ]
      have p2 : 0<2^d := by positivity
      omega)
    change ((N+1)/(2*u)).log2 ≤ d
    omega
  apply series_sound hp ok fuel _ (d-l)
  change p+1 = 2^(d-l)*(2^l*(2*u))
  calc p+1 = 2^d*(2*u) := eq
       _ = 2^(d-l)*(2^l*(2*u)) := by
         have e : (2:ℕ)^d = 2^(d-l)*2^l := by rw [← pow_add, Nat.sub_add_cancel hh]
         exact (congrArg (· * (2*u)) e).trans (mul_assoc ..)

def label (t j : ℕ) : ℕ := if t=0 ∧ j≠0 then 3 else t

/-- Each row gives a valid lower bound for its own shape, classified by its largest ordinary label. -/
def table (reject : ℕ → Bool) (N cap fuel : ℕ) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (tagged cap O).flatMap fun zu => (List.range (k+1)).map fun j =>
    (label zu.2 j, baseFloor reject N cap fuel (3^j*zu.1))

def lookup (cap tag : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cap
  | s :: ss => if s.1 = tag then min s.2 (lookup cap tag ss) else lookup cap tag ss

theorem lookup_le_cap (cap tag : ℕ) (rows : List (ℕ × ℕ)) : lookup cap tag rows ≤ cap := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [lookup]; split <;> [exact (min_le_right _ _).trans ih; exact ih]

theorem lookup_le_of_mem {cap tag b : ℕ} {rows : List (ℕ × ℕ)} (h : (tag,b) ∈ rows) : lookup cap tag rows ≤ b := by
  induction rows with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with h|h
    · subst s; simp [lookup]
    · simp only [lookup]; split <;> [exact (min_le_right _ _).trans (ih h); exact ih h]

theorem root_floor {reject : ℕ → Bool} {N cap fuel p a j k : ℕ} {O : List ℕ} (F : Finset ℕ)
    (hp : N ≤ p) (ok : reject p = false) (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r)
    (ha : 0 < a) (hj : j ≤ k) (he : p+1 = 2^a*(3^j*(∏ r ∈ F,r))) :
    lookup cap (label (F.sup id) j) (table reject N cap fuel O k) ≤ p := by
  by_cases hcap : cap ≤ p
  · exact (lookup_le_cap ..).trans hcap
  have size : ∏ r ∈ F,r ≤ cap := by
    have h : (∏ r ∈ F,r) ≤ 2^a*(3^j*(∏ r ∈ F,r)) :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  have hm : (label (F.sup id) j, baseFloor reject N cap fuel (3^j*(∏ r ∈ F,r))) ∈
      table reject N cap fuel O k := by
    unfold table
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem O F sub pos size, ?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (show j < k+1 by omega), rfl⟩
  exact (lookup_le_of_mem hm).trans (baseFloor_sound fuel hp ok ha he)

theorem floor_lo {reject : ℕ → Bool} {N cap fuel k tag : ℕ} (O : List ℕ) (hc : N ≤ cap) :
    N ≤ lookup cap tag (table reject N cap fuel O k) := by
  have all : ∀ r ∈ table reject N cap fuel O k, N ≤ r.2 := by
    intro r hr
    obtain ⟨zu,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact series_lo _ hc _ _
  generalize table reject N cap fuel O k = rows at *
  induction rows with
  | nil => exact hc
  | cons r rs ih =>
    have it := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) it; exact it]

theorem label_eq {F : Finset ℕ} (pos : ∀ r ∈ F, 0 < r) (j : ℕ) :
    label (F.sup id) j = if h : F.Nonempty then F.max' h else if j=0 then 0 else 3 := by
  classical
  by_cases h : F.Nonempty
  · have he : F.sup id = F.max' h := (Finset.sup'_eq_sup h id).symm
    have hn : F.max' h ≠ 0 := (pos _ (F.max'_mem h)).ne'
    simp [h,he,hn,label]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    by_cases hj : j=0 <;> simp [he,hj,label]


end Search243.RootFloor

end

section

namespace OMA.TailGap

theorem integer_prefix {A B : ℕ} {total : ℚ} (hB : 0 < B)
    (weight_le : (A : ℚ) / B ≤ total) (upper : total < 243 / 128) :
    128 * A < 243 * B := by
  have pos : 0 < (B : ℚ) := by exact_mod_cast hB
  have cross := (div_lt_div_iff₀ pos (by norm_num : (0 : ℚ) < 128)).mp (weight_le.trans_lt upper)
  exact_mod_cast (show 128 * (A : ℚ) < 243 * B by linarith)

end OMA.TailGap

end

section

/- Soundness hypotheses for the residual 243/128 search after erasing one large terminal. -/

namespace Search243
open Finset




end Search243

end

section

/- Integer comparison for a product of separately bounded height-one chain tails. -/

namespace Search243
open Finset

def tailNumer (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·+1)).prod * (u+1)^k * (m+1)

def tailDenom (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·-1)).prod * (u-1)^k * (m-3)


private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]


end Search243

end

section

/- A necessary lower bound on every prime beyond a processed Search243 prefix. -/

open Finset

namespace Search243

/-- Any next prime must leave the new prefix below the strict abundance threshold. -/
def metricFloor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128*num X/(243*X.prod-128*num X)+1)


end Search243

end

section

/- The checker skips a gap only after inspecting every candidate supplied by the scan rule.
Fuel exhaustion leaves the branch unverified. -/

namespace Search243

def firstAllowed (reject : ℕ → Bool) (N : ℕ) : ℕ → List ℕ → ℕ
  | stop, [] => stop
  | stop, p :: ps =>
    if N ≤ p ∧ p < stop ∧ reject p = false then firstAllowed reject N p ps
    else firstAllowed reject N stop ps

theorem firstAllowed_le_stop (reject : ℕ → Bool) (N stop : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      exact (ih p).trans hp.2.1.le
    · exact ih stop

theorem firstAllowed_bounds (reject : ℕ → Bool) {N stop : ℕ} (h : N ≤ stop)
    (ps : List ℕ) : N ≤ firstAllowed reject N stop ps ∧ firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact ⟨h, le_rfl⟩
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      have b := ih hp.1
      exact ⟨b.1, b.2.trans hp.2.1.le⟩
    · exact ih h

theorem firstAllowed_le {reject : ℕ → Bool} {N stop p : ℕ} {ps : List ℕ}
    (hp : p ∈ ps) (hn : N ≤ p) (hr : reject p = false) : firstAllowed reject N stop ps ≤ p := by
  induction ps generalizing stop with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq
    · simp only [firstAllowed]
      by_cases lt : p < stop
      · rw [if_pos ⟨hn, lt, hr⟩]
        exact (firstAllowed_bounds reject hn qs).2
      · rw [if_neg (fun e => lt e.2.1)]
        exact (firstAllowed_le_stop reject N stop qs).trans (by omega)
    · simp only [firstAllowed]
      split <;> exact ih hq

def nextAllowed (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (raw N (budget X) (avail X))


theorem prefix_include {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∈ Q) : Prefix Q (N::X) (N+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2, h.1⟩, ?_⟩
  intro q
  simp only [List.mem_cons, h.2]
  constructor
  · rintro (rfl | ⟨hq, lt⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    by_cases he : q=N
    · exact Or.inl he
    · exact Or.inr ⟨hq, by omega⟩

theorem prefix_exclude {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∉ Q) : Prefix Q X (N+1) := by
  refine ⟨h.1, ?_⟩
  intro q
  rw [h.2]
  constructor
  · rintro ⟨hq, lt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    have : q ≠ N := fun e => hn (e ▸ hq)
    exact ⟨hq, by omega⟩

def autoCheck (reject : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    if 243*X.prod ≤ 128*num X then true else
    if goodUpper X N then true else
    let M := nextAllowed reject X N
    if M=N then autoCheck reject f (N::X) (N+1) && autoCheck reject f X (N+1)
    else autoCheck reject f X M






end Search243

end

section

/- A finite search checker for successor products with a marked set of unavailable labels. -/

namespace Search243.LockCheck
open Finset

def valCost (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
  if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def rem (X : List ℕ) : ℕ := 4 - (X.map valCost).sum
def free (X Z : List ℕ) : List ℕ := (avail X).filter fun r => !Z.contains r

def upper (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let m := want - Z.length
  let k := rem X - m
  let F := free X Z
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 F k
  let lo r := RootFloor.lookup cap r rows
  let v := F.map lo
  decide (128*(H+1)*num X*tailNumer v (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom v (lo 3) (lo 0) k*N^m)

def jumpOK (reject : ℕ → Bool) (X Z : List ℕ) (N M : ℕ) : Bool :=
  decide (N ≤ M ∧ M ≤ 2*N-1) &&
    (raw N (rem X) (free X Z)).all (fun q => decide (q<N ∨ M≤q) || reject q)

inductive Tree where
  | budget | excess | under
  | jump (M : ℕ) (after : Tree)
  | split (yes no : Tree)
  | mark (marked ordinary absent : Tree)

def check (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Tree → Bool
  | .budget => decide (rem X < want-Z.length)
  | .excess => decide (243*X.prod ≤ 128*num X)
  | .under => upper reject H want X Z (metricFloor X N)
  | .jump M t => jumpOK reject X Z (metricFloor X N) M && check reject H want X Z M t
  | .split y n =>
    let L := metricFloor X N
    decide (want ≤ Z.length ∨ L%3 ≠ 2) &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)
  | .mark m y n =>
    let L := metricFloor X N
    check reject H want (L::X) (L::Z) (L+1) m &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)

structure Model (Q D : Finset ℕ) (reject : ℕ → Bool) (H want : ℕ) : Prop where
  sub : D ⊆ Q
  count : D.card = want
  charge : ∀ d ∈ D, d % 3 = 2
  accepted : ∀ p ∈ Q, reject p = false
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  budget : ∀ X Z N, Prefix Q X N → Prefix D Z N → want - Z.length ≤ rem X
  metric : ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N)
  scan : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    ∀ p ∈ Q, N ≤ p → p < 2*N-1 → p ∈ raw N (rem X) (free X Z)
  upper_false : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    upper reject H want X Z N = false

theorem advance_sub {Q D : Finset ℕ} {X Z : List ℕ} {N L : ℕ} (sub : D ⊆ Q)
    (hl : N ≤ L) (px : Prefix Q X N) (pz : Prefix D Z N) (qx : Prefix Q X L) :
    Prefix D Z L := by
  refine ⟨pz.1,?_⟩
  intro r
  rw [pz.2]
  constructor
  · exact fun ⟨d,h⟩ => ⟨d,h.trans_le hl⟩
  · exact fun ⟨d,h⟩ => ⟨d,((px.2 r).mp ((qx.2 r).mpr ⟨sub d,h⟩)).2⟩

theorem no_mark {D : Finset ℕ} {Z : List ℕ} {N want : ℕ} (count : D.card = want)
    (c : ∀ d ∈ D, d%3=2) (pref : Prefix D Z N)
    (guard : want ≤ Z.length ∨ N%3 ≠ 2) : N ∉ D := by
  intro mem
  rcases guard with full | bad
  · have sub : Z.toFinset ⊆ D := fun q h => ((pref.2 q).mp (List.mem_toFinset.mp h)).1
    have nz : N ∉ Z.toFinset := fun h => (Nat.lt_irrefl N) ((pref.2 N).mp (List.mem_toFinset.mp h)).2
    have ss : Z.toFinset ⊂ D := Finset.ssubset_iff_of_subset sub |>.mpr ⟨N,mem,nz⟩
    have lt := Finset.card_lt_card ss
    rw [List.toFinset_card_of_nodup pref.1,count] at lt
    omega
  · exact bad (c N mem)

theorem jump_prefix {Q D : Finset ℕ} {reject H w X Z N M}
    (model : Model Q D reject H w) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (ok : jumpOK reject X Z N M = true) : N ≤ M ∧ Prefix Q X M := by
  obtain ⟨⟨hNM,hM⟩,tab⟩ := (show (_ ∧ _) ∧ _ by simpa only [jumpOK,Bool.and_eq_true,decide_eq_true_eq] using ok)
  refine ⟨hNM,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lt⟩ => ⟨pq,lt.trans_le hNM⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! above
  have hit := model.scan _ _ _ n4 px pz p pq above (lt.trans_le hM)
  have h := List.all_eq_true.mp tab p hit
  simp [not_lt_of_ge above,not_le_of_gt lt,model.accepted p pq] at h

theorem sound {Q D : Finset ℕ} {reject H w} (model : Model Q D reject H w)
    (t : Tree) (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (yes : check reject H w X Z N t = true) : False := by
  induction t generalizing X Z N
  all_goals
    have nL : N ≤ metricFloor X N := Nat.le_max_left ..
    have l4 := n4.trans nL
    have qL := model.metric X N px
    have dL := advance_sub model.sub nL px pz qL
  case budget => exact (Nat.not_lt_of_ge (model.budget X Z N px pz)) (of_decide_eq_true yes)
  case excess => exact (Nat.not_le.mpr (model.excess X N px)) (of_decide_eq_true yes)
  case under =>
    change upper reject H w X Z (metricFloor X N) = true at yes
    rw [model.upper_false _ _ _ l4 qL dL] at yes
    contradiction
  case jump M t ih =>
    obtain ⟨pass,ok⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    obtain ⟨hM,qM⟩ := jump_prefix model l4 qL dL pass
    exact ih _ _ _ (l4.trans hM) qM (advance_sub model.sub hM qL dL qM) ok
  case split y n hy hn =>
    obtain ⟨guard,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using yes)
    let L := metricFloor X N
    have absent := no_mark model.count model.charge dL guard
    by_cases mem : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mem) (prefix_exclude dL absent) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mem) (prefix_exclude dL absent) pn
  case mark m y n hm hy hn =>
    obtain ⟨pm,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    let L := metricFloor X N
    by_cases md : L ∈ D
    · exact hm _ _ _ (by omega) (prefix_include qL (model.sub md)) (prefix_include dL md) pm
    by_cases mq : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mq) (prefix_exclude dL md) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mq) (prefix_exclude dL md) pn

end Search243.LockCheck

end

section

/- Distinct open labels supply separate lower bounds on the first prime in each chain. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ordinary (p : ℕ) := (p+1).primeFactors.filter (fun t => 5 ≤ t)

def top (p : ℕ) : ℕ := if h : (ordinary p).Nonempty then (ordinary p).max' h else 0

theorem top_mem {p : ℕ} (ht : top p ≠ 0) : top p ∈ ordinary p := by
  by_cases h : (ordinary p).Nonempty
  · simpa [top,h] using (Finset.max'_mem (ordinary p) h)
  · simp [top,h] at ht

theorem le_top {p q : ℕ} (hq : q ∈ ordinary p) : q ≤ top p := by
  rw [top, dif_pos ⟨q,hq⟩]
  exact Finset.le_max' _ q hq

def B (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

private theorem one_le_B {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B (hlo _ (outside hq))))
        (fun r hr _ => one_le_B (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply tail_bound _ _ _ rfl h0 (fun q hq => by
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq)))
    intro p hp q hq hpq
    have ep := pure hp
    have eq := pure hq
    have ex : (p+1).primeFactorsList.length < (q+1).primeFactorsList.length := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ex)
    rw [pow_succ] at e
    omega
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B h3)) k
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

end

section

/- Candidate screening and successor floors for a prime support with reserved labels. -/

namespace Search243.MarkedShape
open Finset OMA.HeteroTail

theorem scan {Q D : Finset ℕ} {X F : List ℕ} {N k : ℕ}
    (pr : ∀ p ∈ Q, p.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ p ∈ Q, ¬r ∣ p+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ Q \ X.toFinset, (q+1).factorization 3) ≤ k)
    {p : ℕ} (hp : p ∈ Q) (lo : N ≤ p) (hi : p < 2*N-1) : p ∈ raw N k F := by
  have ps : p ∈ Q \ X.toFinset := mem_sdiff.mpr
    ⟨hp,fun hx => lo.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hx)).2⟩
  apply shape (pr p hp) lo n4 hi
  · exact (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) ps).trans ternary
  · intro r rp r5 dv
    obtain ⟨hr,one⟩ := ledger_shape_factors pr pref.2 ledger hp lo hi n4 r rp r5 dv
    exact ⟨free r hr (fun rd => reserved r rd p hp dv),one⟩

private theorem successor_form {p : ℕ}
    (simple : ∀ r ∈ ordinary p, (p+1).factorization r = 1) :
    p+1 = 2^(p+1).factorization 2 *
      (3^(p+1).factorization 3 * (∏ r ∈ ordinary p, r)) := by
  let n := p+1
  let S := ordinary p
  have cover : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro c hc
    by_cases two : c = 2
    · simp [two]
    by_cases three : c = 3
    · simp [three]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have five : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,five⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [S,ordinary]), Finset.prod_insert (by simp [S,ordinary])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [show n.factorization r = 1 from simple r hr]

theorem floor {Q D : Finset ℕ} {X F : List ℕ} {N k cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ r ∈ Q, r.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ q ∈ Q, ¬r ∣ q+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ (Q \ X.toFinset) \ D, (q+1).factorization 3) ≤ k)
    (hp : p ∈ (Q \ X.toFinset) \ D) (ok : reject p = false)
    (head : top p ∉ (Q \ X.toFinset) \ D) :
    RootFloor.lookup cap (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p)
      (RootFloor.table reject N cap fuel F k) ≤ p := by
  classical
  have ps := (mem_sdiff.mp hp).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp ps
  have ge : N ≤ p := by
    by_contra! lt
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  have front {r : ℕ} (hr : r ∈ ordinary p) :
      (r ∈ Q \ X.toFinset ∨ r ∈ (avail X).toFinset) ∧ r ∉ D ∧ (p+1).factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have rp := Nat.prime_of_mem_primeFactors rf
    have div := Nat.dvd_of_mem_primeFactors rf
    have one : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r rp r5).trans (by split <;> omega)
    have low := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
    have high := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
      (fun _ _ => Nat.zero_le _) pq).trans one
    exact ⟨(ledger_frontier_child sub ledger rp r5 ps div).1,fun rd => reserved r rd p pq div,le_antisymm high low⟩
  have ordinary_free {r : ℕ} (hr : r ∈ ordinary p) : r ∈ F := by
    have nz : top p ≠ 0 := by
      have lower := le_top hr
      have five := (Finset.mem_filter.mp hr).2
      omega
    obtain ⟨whereTop,unmarked,_⟩ := front (top_mem nz)
    have a : top p ∈ (avail X).toFinset := whereTop.resolve_left (fun h => head (mem_sdiff.mpr ⟨h,unmarked⟩))
    have lt := (le_top hr).trans_lt ((pref.2 _).mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1).2
    obtain ⟨w,rm,_⟩ := front hr
    apply free r _ rm
    apply List.mem_toFinset.mp
    apply w.resolve_left
    intro rs
    obtain ⟨rq,rx⟩ := mem_sdiff.mp rs
    exact rx (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨rq,lt⟩))
  have even : 2 ∣ p+1 := by
    obtain ⟨i,hi⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨i+1,by omega⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have hj := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) hp).trans ternary
  have pos (r) (hr : r ∈ ordinary p) : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have bound := RootFloor.root_floor (cap:=cap) (fuel:=fuel) (ordinary p) ge ok
    (fun _ hr => ordinary_free hr) pos ha hj (successor_form fun _ hr => (front hr).2.2)
  rw [RootFloor.label_eq pos] at bound
  by_cases ne : (ordinary p).Nonempty
  · have ht : top p = (ordinary p).max' ne := by simp [top,ne]
    have nz := (pos _ ((ordinary p).max'_mem ne)).ne'
    simpa [ne,ht,nz] using bound
  · have ht : top p = 0 := by simp [top,ne]
    by_cases dv : 3 ∣ p+1
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,hv.ne'] using bound
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using bound

end Search243.MarkedShape

end

section

/- Remaining ternary valuation and the number of charged reserved primes outside a prefix. -/

namespace Search243.MarkedWeights
open Finset

/-- The amount a prefix prime spends from a total ternary budget of four. -/
def valCost4 (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
    if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def remaining (X : List ℕ) : ℕ := 4 - (X.map valCost4).sum

theorem prefix_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    (X.map valCost4).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 4 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  norm_num at d1 d2 d3 d4
  unfold valCost4
  split_ifs <;> omega

theorem suffix_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ remaining X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [remaining, prefix_sum hn hX ternary]
  omega

theorem pending_le {Q D : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) (sub : D ⊆ Q)
    (charged : ∀ p ∈ D, 3 ∣ p+1) : (D \ X.toFinset).card ≤ remaining X := by
  have incl : D \ X.toFinset ⊆ Q \ X.toFinset := fun p hp =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  calc
    _ = ∑ _ ∈ D \ X.toFinset, 1 := by simp
    _ ≤ ∑ q ∈ D \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum fun q hq => Nat.prime_three.factorization_pos_of_dvd
        (Nat.succ_ne_zero q) (charged _ (mem_sdiff.mp hq).1)
    _ ≤ ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg incl (by simp)
    _ ≤ _ := suffix_le hn hX ternary

theorem pending_eq {D : Finset ℕ} {Z X : List ℕ} (hn : Z.Nodup)
    (marks : Z.toFinset = D ∩ X.toFinset) :
    (D \ X.toFinset).card = D.card - Z.length := by
  have dif : D \ X.toFinset = D \ Z.toFinset := by
    ext x
    simp only [marks, mem_sdiff, mem_inter]
    tauto
  rw [dif, card_sdiff_of_subset (marks ▸ inter_subset_left), List.toFinset_card_of_nodup hn]


end Search243.MarkedWeights

end

section

/- An upper weight bound for suffixes containing reserved ternary-charged primes. -/

namespace OMA.MarkedTail
open Finset OMA.HeteroTail

/-- Reserved primes consume one ternary unit each and cannot serve as a
successor label. Their individual weights are bounded directly at the suffix
threshold. The ordinary chain analysis then uses the remaining ternary units. -/
theorem bound (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (budget : (∑ p∈V, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V) (charge : ∀ r∈D, 3∣r+1)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^(k-D.card) * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have spent : D.card ≤ ∑ r∈D, (r+1).factorization 3 := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero r) (charge r hr)
  have total : (∑p∈V\D,(p+1).factorization 3)+(∑p∈D,(p+1).factorization 3) =
      ∑p∈V,(p+1).factorization 3 := sum_sdiff sub
  have rest := OMA.HeteroTail.bound (V\D) O N (k-D.card) lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    (by omega) (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

end OMA.MarkedTail

end

section

/- Exact integer inequalities for the product bounds of ordinary and reserved suffix primes. -/

namespace Search243.MarkedArithmetic
open Finset OMA.HeteroTail

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

/-- Clears all denominators in the locked suffix weight estimate. -/
theorem deficit_false {Q : Finset ℕ} {X : List ℕ} {H N k m : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N)
    (F : List ℕ) (hnF : F.Nodup) (lo : ℕ → ℕ) (lc : ∀ r, 4 ≤ lo r)
    (hN : 4 ≤ N)
    (lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^m *
      ((∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3))) :
    ¬ 128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
      243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  simp only [B] at tail
  rw [tailFraction F lo k hnF lc] at tail
  let v := F.map lo
  let A := tailNumer v (lo 3) (lo 0) k
  let D := tailDenom v (lo 3) (lo 0) k
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3
    have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤
      ((((N:ℚ)+1)/N)^m * ((A:ℚ)/D))*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  apply not_lt.mpr
  change 243*H*X.prod*D*N^m ≤ 128*(H+1)*num X*A*(N+1)^m
  exact_mod_cast (show 243*(H:ℚ)*X.prod*D*(N:ℚ)^m ≤
      128*((H:ℚ)+1)*num X*A*((N:ℚ)+1)^m by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using cross)

end Search243.MarkedArithmetic

end

section

/- Strict excess and metric propagation for the marked-prefix checker. -/

namespace Search243.LockCheck
open Finset

/-- Bounding the whole support's weight also bounds every processed prefix. -/
theorem excess_of_upper {Q : Finset ℕ} (prime : ∀ p∈Q, p.Prime)
    (upper : (∏p∈Q,(((p:ℚ)+1)/p)) < 243/128) :
    ∀ X N, Prefix Q X N → 128*num X < 243*X.prod := by
  classical
  intro X N h
  have sub : X.toFinset ⊆ Q := fun p hp => ((h.2 p).mp (List.mem_toFinset.mp hp)).1
  have pos : 0<X.prod := List.prod_pos fun p hp => (prime p ((h.2 p).mp hp).1).pos
  have pn : (∏p∈X.toFinset,(p+1)) = num X := List.prod_toFinset _ h.1
  have pd : (∏p∈X.toFinset,p) = X.prod := by simpa using List.prod_toFinset id h.1
  have numQ := congrArg (Nat.cast : ℕ → ℚ) pn
  have denQ := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at numQ denQ
  apply OMA.TailGap.integer_prefix pos _ upper
  rw [← numQ,← denQ,← prod_div_distrib]
  apply prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
  exact fun p hp _ => (one_le_div (by exact_mod_cast (prime p hp).pos)).mpr (by linarith)

/-- The metric-floor argument of `Search243.prefix_metric`, using only its
strict prefix-excess hypothesis. -/
theorem metric_of_excess {Q : Finset ℕ}
    (excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod) :
    ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N) := by
  intro X N h
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243.LockCheck

end

section

/- Cancel a set of forced prime factors and keep the successor contributions
from distinct donor primes, including donors assigned to the same root. -/

namespace OMA.CompositeLocks



end OMA.CompositeLocks

end

section

/- Valuation bounds after reserving one copy of each donor prime. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_ledger {Q D : Finset ℕ} {N : ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (hd : (∏ d ∈ D, d)*(∏ s ∈ Q, (s+1)) ∣ 2^N*3^4*(∏ s ∈ Q, s)) :
    ((∑ s ∈ Q, (s+1).factorization 3) ≤ 4) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ s ∈ Q, (s+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0 := by
  classical
  have qpos : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (pr p hp).1.pos
  have dpos : 0 < ∏ p ∈ D, p := prod_pos fun p hp => (pr p (sub hp)).1.pos
  have spos : 0 < ∏ p ∈ Q, (p+1) := prod_pos fun p _ => Nat.succ_pos p
  have raw := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero dpos.ne' spos.ne')
    (Nat.mul_ne_zero (by positivity) qpos.ne')).mpr hd
  have count (T : Finset ℕ) (ts : T ⊆ Q) (r : ℕ) : (∏ p ∈ T, p).factorization r =
      if r ∈ T then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (pr p (ts hp)).1.ne_zero)]
    calc
      _ = ∑ p ∈ T, (if p = r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(pr p (ts hp)).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have bound (r : ℕ) :
      (if r ∈ D then 1 else 0) + (∑ s ∈ Q, (s+1).factorization r) ≤
        ((if 2=r then N else 0) + (if 3=r then 4 else 0)) + (if r ∈ Q then 1 else 0) := by
    have h := raw r
    rw [Nat.factorization_mul dpos.ne' spos.ne', Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p), count D sub,
      Nat.factorization_mul (by positivity) qpos.ne', Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, count Q Finset.Subset.rfl] at h
    exact h
  have h3 : 3 ∉ Q := fun hp => (Nat.lt_irrefl 3) (pr 3 hp).2
  constructor
  · have d3 : 3 ∉ D := fun h => h3 (sub h)
    simpa [h3,d3] using bound 3
  · intro r _ hr
    have n2 : 2 ≠ r := by omega
    have n3 : 3 ≠ r := by omega
    have h := bound r
    by_cases hd : r ∈ D
    · have hq := sub hd
      simp [hd,hq,n2,n3] at h ⊢
      omega
    · simpa [hd,n2,n3] using h

end OMA.CompositeLocks

end

section

/- The weight retained after removing up to three large primes from a stripped balance. -/

namespace OMA.CompositeLocks
open Finset


end OMA.CompositeLocks

end

section

/- Remove at most three binary seed primes. Their charged children stay in the
support, while their occurrences in the deleted successors reserve those
children against any later use. The three parents may coincide. -/

namespace OMA.CompositeLocks
open Finset

/-- Conditions on the support and its three reserved prime divisors. -/
structure LockedResidual (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  card : D.card = 3
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)


end OMA.CompositeLocks

end

section

/- The finite search model for an arbitrary number of reserved prime labels. -/

namespace Search243.LockCheck.Family
open Finset OMA.CompositeLocks OMA.HeteroTail

/-- The arithmetic hypotheses of the reservation search for an arbitrary marked set. -/
structure Support (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)

private theorem ordinary_ledger {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r ∈ D <;> simp [hq,hd]

private theorem charged_dvd {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (d : ℕ) (hd : d ∈ D) : 3 ∣ d+1 := by have := res.charged d hd; omega

private theorem prefix_marks {Q D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (sub : D ⊆ Q) (px : Prefix Q X N) (pz : Prefix D Z N) :
    Z.toFinset = D ∩ X.toFinset := by
  ext r
  simp only [List.mem_toFinset,mem_inter,px.2,pz.2]
  constructor
  · exact fun ⟨hd,lt⟩ => ⟨hd,sub hd,lt⟩
  · exact fun ⟨hd,_,lt⟩ => ⟨hd,lt⟩

private theorem free_mem {D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (pz : Prefix D Z N) {r : ℕ} (ha : r ∈ avail X) (unmarked : r ∉ D) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => unmarked ((pz.2 r).mp h).1
  simp [free,ha,nz]

private theorem suffix_bound {Q D : Finset ℕ} {H : ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false)
    (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix D Z N) :
    upper reject H D.card X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := D \ X.toFinset
  let F := free X Z
  let m := D.card-Z.length
  let k := rem X-m
  let lo r := RootFloor.lookup (16*N) r (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have sc : S.card = m := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
  have total : (∑ p ∈ V, (p+1).factorization 3) ≤ rem X :=
    MarkedWeights.suffix_le px.1 incl res.ternary
  have spent : S.card ≤ ∑ p ∈ S, (p+1).factorization 3 := calc
    S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero p) (charged_dvd res p (mem_sdiff.mp hp).1)
  have sum_partition := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
  have diff : V \ S = V \ D := by
    ext p
    simp only [V,S,mem_sdiff]
    tauto
  have rest : (∑ p ∈ V \ D, (p+1).factorization 3) ≤ k := by
    rw [← diff]
    dsimp only [k]
    omega
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := OMA.MarkedTail.bound V S F.toFinset N (rem X) lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower total (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child incl (ordinary_ledger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (free_mem pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun cd => res.unused c cd p (mem_sdiff.mp hp).1 dv)
    sv (fun p hp => charged_dvd res p (mem_sdiff.mp hp).1)
    (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
        rest hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  have h := MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail
  exact decide_eq_false h

/-- The checker's reservation target equals the cardinality of the marked set. -/
theorem model_of_support {H : ℕ} {Q D : Finset ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false) :
    Model Q D reject H D.card := by
  classical
  have prime (p : ℕ) (hp : p ∈ Q) := (res.allowed p hp).1
  have excess := excess_of_upper prime res.upper
  refine ⟨res.marked,rfl,res.charged,accepted,excess,?_,metric_of_excess excess,?_,suffix_bound res accepted⟩
  · intro X Z N px pz
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    have hm := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
    rw [← hm]
    exact MarkedWeights.pending_le px.1 incl res.ternary res.marked (charged_dvd res)
  · intro X Z N n4 px pz p hp low hi
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    exact MarkedShape.scan prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
      (MarkedWeights.suffix_le px.1 incl res.ternary) hp low hi


end Search243.LockCheck.Family

end

section

/- Arithmetic interface for ruling out a support with one reserved prime. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_labels_unused {D Q : Finset ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (charged : ∀ d ∈ D, d%3 = 2)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0) :
    ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1 := by
  intro d hd p hp dvd
  obtain ⟨prime, large⟩ := pr d (sub hd)
  have mod := charged d hd
  have cap := ledger d prime (by omega)
  have zero : (∑ s ∈ Q, (s+1).factorization d) ≤ 0 := by simpa [hd] using cap
  have pos := prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) dvd
  have le := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization d)
    (fun _ _ => Nat.zero_le _) hp
  exact (Nat.not_lt_zero _) (pos.trans_le (le.trans zero))

end OMA.CompositeLocks

end

section

/- Relate the two separate children to checker certificates with an exact charge. -/

namespace OMA.CompositeOneNumerical
open Finset Search243.LockCheck.Family

def ExactGap (j : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (d : ℕ), (d+1).factorization 3=j → ¬Support (2^90) Q {d}

theorem support_of_divides {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀ p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) (hd : d∈Q) (ch : d%3=2)
    (divides : d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ ∏ p∈Q, (((p:ℚ)+1)/p))
    (hi : (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ)) : Support (2^90) Q {d} := by
  have sub : ({d}:Finset ℕ) ⊆ Q := singleton_subset_iff.mpr hd
  have prime (p : ℕ) (hp : p∈Q) := And.intro (allowed p hp).1 (allowed p hp).2.1
  have charge : ∀ r∈({d}:Finset ℕ),r%3=2 := by simpa using ch
  obtain ⟨budget,ledger⟩ := CompositeLocks.locked_ledger (N:=N) sub prime (by simpa using divides)
  exact ⟨allowed,sub,charge,CompositeLocks.locked_labels_unused sub prime charge ledger,
    budget,ledger,by exact_mod_cast lo,hi⟩


theorem second_child (g2 : ExactGap 2) (g3 : ExactGap 3) (g4 : ExactGap 4) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1.H2 := by
  intro Q d N allowed hd ch val div lo hi
  have model := support_of_divides allowed hd ch div lo hi
  have cap : (d+1).factorization 3 ≤ 4 :=
    (Finset.single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) hd).trans model.ternary
  rcases (show (d+1).factorization 3=2 ∨ (d+1).factorization 3=3 ∨ (d+1).factorization 3=4 by omega) with h|h|h
  · exact g2 Q d h model
  · exact g3 Q d h model
  · exact g4 Q d h model

end OMA.CompositeOneNumerical

end

section

/- Exact ternary charges for a single reserved prime in a successor-product search. -/

namespace Search243.OneLock
open Finset OMA.HeteroTail LockCheck

private theorem weighted_tail (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (ordinaryBudget : (∑ p∈V\D, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have rest := OMA.HeteroTail.bound (V\D) O N k lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    ordinaryBudget (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

def reserve (j : ℕ) : List ℕ → ℕ
  | [] => j
  | _::_ => 0

def markCount : List ℕ → ℕ
  | [] => 1
  | _::_ => 0

def under (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let F := free X Z
  let k := rem X - reserve j Z
  let m := markCount Z
  let rows := RootFloor.table reject N (16*N) 7 F k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m)

theorem ordinaryLedger {H d : ℕ} {Q : Finset ℕ} (res : Family.Support H Q {d})
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r=d <;> simp [hq,hd]

private theorem available {d N : ℕ} {X Z : List ℕ} (pz : Prefix {d} Z N)
    {r : ℕ} (hr : r ∈ avail X) (nd : r ∉ ({d}:Finset ℕ)) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => nd ((pz.2 r).mp h).1
  simp [free,hr,nz]

theorem chargeData {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    let V := Q \ X.toFinset
    let S := ({d} : Finset ℕ) \ X.toFinset
    S.card = markCount Z ∧ reserve j Z ≤ rem X ∧
      (∑ p ∈ V \ {d}, (p+1).factorization 3) ≤ rem X - reserve j Z := by
  classical
  dsimp only
  have memd : d ∈ Q := res.marked (mem_singleton_self d)
  have sub : X.toFinset ⊆ Q := fun p hp => ((px.2 p).mp (List.mem_toFinset.mp hp)).1
  have total := MarkedWeights.suffix_le px.1 sub res.ternary
  change (∑ p ∈ Q \ X.toFinset, (p+1).factorization 3) ≤ rem X at total
  have iffX : d ∈ X.toFinset ↔ d ∈ Z := by simp [px.2,pz.2,memd]
  cases Z with
  | nil =>
    have out : d ∉ X.toFinset := fun h => List.not_mem_nil (iffX.mp h)
    have sv : ({d} : Finset ℕ) ⊆ Q \ X.toFinset := by
      simpa only [singleton_subset_iff] using mem_sdiff.mpr ⟨memd,out⟩
    have part := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
    simp only [sum_singleton,cd] at part
    have eq : ({d}:Finset ℕ) \ X.toFinset = {d} := by ext r; by_cases hr : r=d <;> simp_all
    rw [eq,card_singleton]
    exact ⟨rfl,by change j ≤ rem X; omega,by change _ ≤ rem X-j; omega⟩
  | cons z zs =>
    have zmem := ((pz.2 z).mp (by simp)).1
    have eqz : z=d := Finset.mem_singleton.mp zmem
    have dx : d ∈ X.toFinset := iffX.mpr (by simp [eqz])
    have ee : ({d}:Finset ℕ) \ X.toFinset = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr dx)
    have subV : (Q \ X.toFinset) \ {d} ⊆ Q \ X.toFinset := sdiff_subset
    refine ⟨by simp [ee,markCount],Nat.zero_le _,?_⟩
    simpa only [reserve,Nat.sub_zero] using
      (sum_le_sum_of_subset_of_nonneg subV (f:=fun p:ℕ => (p+1).factorization 3) (by simp)).trans total

theorem under_false {H d j : ℕ} {Q : Finset ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p ∈ Q, reject p = false)
    {X Z : List ℕ} {N : ℕ} (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    under reject H j X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := ({d}:Finset ℕ) \ X.toFinset
  let F := free X Z
  let k := rem X-reserve j Z
  let lo t := RootFloor.lookup (16*N) t (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have sub : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  obtain ⟨sc,_,ordinary⟩ := chargeData res cd px pz
  have diff : V \ S = V \ {d} := by ext p; simp only [V,S,mem_sdiff]; tauto
  have budget : (∑ p ∈ V \ S, (p+1).factorization 3) ≤ k := diff ▸ ordinary
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := weighted_tail V S F.toFinset N k lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower budget (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child sub (ordinaryLedger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (available pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun dc => res.unused c dc p (mem_sdiff.mp hp).1 dv)
    sv (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinaryLedger res) res.unused (fun _ => available pz)
        ordinary hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  change S.card = markCount Z at sc
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  exact decide_eq_false (MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail)

end Search243.OneLock

end

section

/- Conservative jumps and complete case splits for a single prime of fixed ternary charge. -/

namespace Search243.OneLock
open Finset LockCheck

def ordinary (j : ℕ) (X Z : List ℕ) (p : ℕ) : Bool :=
  decide (valCost p ≤ rem X - reserve j Z)

def marked (j : ℕ) (Z : List ℕ) (p : ℕ) : Bool :=
  Z.isEmpty && (valCost p == j)

def next (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed (fun p => reject p || !(ordinary j X Z p || marked j Z p))
    N (2*N-1) (raw N (rem X) (free X Z))

theorem valCost_eq {Q : Finset ℕ} {H d p : ℕ} (res : Family.Support H Q {d}) (hp : p ∈ Q) :
    valCost p = (p+1).factorization 3 := by
  have e := MarkedWeights.prefix_sum (X:=[p]) (by simp) (Q:=Q) (by simpa using hp) res.ternary
  change MarkedWeights.valCost4 p = _
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton] using e

theorem mark_ok {Q : Finset ℕ} {H d j N : ℕ} {Z : List ℕ} (res : Family.Support H Q {d})
    (cost : (d+1).factorization 3 = j) (pz : Prefix {d} Z N) (nd : N ≤ d) :
    marked j Z d = true := by
  have cv := valCost_eq res (res.marked (mem_singleton_self d))
  cases Z with
  | nil => simp [marked,cv,cost]
  | cons r rs =>
    have hh := (pz.2 r).mp (by simp)
    have er := mem_singleton.mp hh.1
    omega

theorem ordinary_ok {Q : Finset ℕ} {H d j p N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) (pq : p ∈ Q)
    (np : N ≤ p) (pd : p ≠ d) : ordinary j X Z p = true := by
  have outside : p ∉ X.toFinset := fun hx => np.not_gt ((px.2 _).mp (List.mem_toFinset.mp hx)).2
  have ps : p ∈ (Q \ X.toFinset) \ ({d}:Finset ℕ) :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pq,outside⟩, by simpa using pd⟩
  have h := (Finset.single_le_sum (f:=fun r:ℕ => (r+1).factorization 3)
    (fun _ _ => Nat.zero_le _) ps).trans (chargeData res cost px pz).2.2
  simpa [ordinary,valCost_eq res pq] using h

theorem next_prefix {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (accepted : ∀ p∈Q,reject p=false) (n4 : 4≤N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    N ≤ next reject j X Z N ∧ Prefix Q X (next reject j X Z N) := by
  classical
  let discard := fun p => reject p || !(ordinary j X Z p || marked j Z p)
  have bb := firstAllowed_bounds discard (N:=N) (stop:=2*N-1) (by omega) (raw N (rem X) (free X Z))
  change N ≤ next reject j X Z N ∧ next reject j X Z N ≤ 2*N-1 at bb
  refine ⟨bb.1,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lo⟩ => ⟨pq,lo.trans_le bb.1⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! np
  have hit := (Family.model_of_support res accepted).scan X Z N n4 px pz p pq np (lt.trans_le bb.2)
  have eligible : discard p = false := by
    by_cases pd : p=d
    · subst p
      simp [discard,accepted d pq,mark_ok res cost pz np]
    · simp [discard,accepted p pq,ordinary_ok res cost px pz pq np pd]
  exact lt.not_ge (firstAllowed_le hit np eligible)

/-- Every representation of a search state may implement the same four tests and
three transitions. The semantic proof need not store lists in the evaluator. -/
structure Ops (A : Type) where
  dead : A → Bool
  floor : A → ℕ → ℕ
  cut : A → ℕ → Bool
  jump : A → ℕ → ℕ
  ordinary : A → ℕ → Bool
  mark : A → ℕ → Bool
  take : A → ℕ → Bool → A

def run {A : Type} (ops : Ops A) : ℕ → A → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, n =>
    if ops.dead s then true else
    let L := ops.floor s n
    if ops.cut s L then true else
    let M := ops.jump s L
    if L<M then run ops fuel s M else
    (!ops.mark s L || run ops fuel (ops.take s L true) (L+1)) &&
      ((!ops.ordinary s L || run ops fuel (ops.take s L false) (L+1)) &&
        run ops fuel s (L+1))

structure Valid {A : Type} (ops : Ops A) (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop) : Prop where
  dead : ∀ s n, holds s n → ops.dead s = false
  floor : ∀ s n, holds s n → holds s (ops.floor s n)
  cut : ∀ s n, holds s n → ops.cut s n = false
  jump : ∀ s n, holds s n → holds s (ops.jump s n)
  marked : ∀ s n, holds s n → n=d → ops.mark s n=true ∧ holds (ops.take s n true) (n+1)
  ordinary : ∀ s n, holds s n → n≠d → n∈Q → ops.ordinary s n=true ∧ holds (ops.take s n false) (n+1)
  absent : ∀ s n, holds s n → n∉Q → holds s (n+1)

theorem run_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ} {holds : A → ℕ → Prop}
    (rules : Valid ops d Q holds) (fuel : ℕ) (s : A) (n : ℕ)
    (h : holds s n) (check : run ops fuel s n = true) : False := by
  induction fuel generalizing s n with
  | zero => simp [run] at check
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    simp only [run,rules.dead s n h,rules.cut s _ hl,Bool.false_eq_true,if_false] at check
    split at check
    · exact ih _ _ (rules.jump _ _ hl) check
    · obtain ⟨locked,ord,excluded⟩ := (show _ ∧ _ ∧ _ by simpa only [Bool.and_eq_true] using check)
      by_cases eq : L=d
      · obtain ⟨v,w⟩ := rules.marked s L hl eq
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using locked)
      by_cases mem : L∈Q
      · obtain ⟨v,w⟩ := rules.ordinary s L hl eq mem
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using ord)
      · exact ih _ _ (rules.absent _ _ hl mem) excluded

end Search243.OneLock

end

section

/- An interface between a compressed search state and the prime-set and marked-set prefixes. -/

namespace Search243.OneLock
open Finset LockCheck

def baseOps (reject : ℕ → Bool) (H j : ℕ) : Ops (List ℕ × List ℕ) where
  dead := fun ⟨X,Z⟩ => decide (243*X.prod ≤ 128*num X ∨ rem X < reserve j Z)
  floor := fun ⟨X,_⟩ N => metricFloor X N
  cut := fun ⟨X,Z⟩ N => under reject H j X Z N
  jump := fun ⟨X,Z⟩ N => next reject j X Z N
  ordinary := fun ⟨X,Z⟩ p => OneLock.ordinary j X Z p
  mark := fun ⟨_,Z⟩ p => OneLock.marked j Z p
  take := fun ⟨X,Z⟩ p b => (p::X, if b then p::Z else Z)

structure Agrees {A : Type} (ops : Ops A) (pack : List ℕ → List ℕ → A)
    (reject : ℕ → Bool) (H j : ℕ) : Prop where
  dead : ∀ X Z, ops.dead (pack X Z) = (baseOps reject H j).dead (X,Z)
  floor : ∀ X Z N, ops.floor (pack X Z) N = metricFloor X N
  cut : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → ops.cut (pack X Z) N = true → under reject H j X Z N = true
  jump : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → N ≤ ops.jump (pack X Z) N ∧ ops.jump (pack X Z) N ≤ next reject j X Z N
  ordinary : ∀ X Z p, ops.ordinary (pack X Z) p = OneLock.ordinary j X Z p
  mark : ∀ X Z p, ops.mark (pack X Z) p = OneLock.marked j Z p
  take : ∀ {Q D : Finset ℕ} X Z p b, (∀ q∈Q,q.Prime) → 4 ≤ p →
    Prefix Q X p → Prefix D Z p → p∈Q →
    ops.take (pack X Z) p b = pack (p::X) (if b then p::Z else Z)

theorem base_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (baseOps reject H j) (fun X Z => (X,Z)) reject H j := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ _ h => h,?_,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun {_ _} _ _ _ _ _ _ _ _ _ => rfl⟩
  intro X Z N n4 _ _
  exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩

def Represents {A : Type} (pack : List ℕ → List ℕ → A) (Q : Finset ℕ) (d : ℕ)
    (s : A) (N : ℕ) : Prop :=
  4 ≤ N ∧ ∃ X Z, s = pack X Z ∧ Prefix Q X N ∧ Prefix {d} Z N ∧ X.Pairwise (· > ·)

theorem validOfAgrees {A : Type} {ops : Ops A} {pack} {Q : Finset ℕ} {H d j : ℕ}
    {reject : ℕ → Bool} (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (agreement : Agrees ops pack reject H j) :
    Valid ops d Q (Represents pack Q d) := by
  let model := Family.model_of_support res accepted
  have allowed {X N} (px : Prefix Q X N) (p) (hp : p∈X) :
      p.Prime ∧ 3<p := ⟨(res.allowed p ((px.2 p).mp hp).1).1,(res.allowed p ((px.2 p).mp hp).1).2.1⟩
  have prime (p) (hp : p∈Q) := (res.allowed p hp).1
  constructor
  · rintro _ N ⟨_,X,Z,rfl,px,pz,_⟩
    rw [agreement.dead]
    change decide (_ ∨ _) = false
    have exc := model.excess _ _ px
    have budget := (chargeData res cd px pz).2.1
    exact decide_eq_false (by omega)
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    rw [agreement.floor]
    have le : N ≤ metricFloor X N := Nat.le_max_left ..
    have xp := model.metric X N px
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    have h := agreement.cut X Z N n4 (allowed px) sorted ok
    rw [under_false res cd accepted n4 px pz] at h
    contradiction
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    obtain ⟨le,up⟩ := agreement.jump X Z N n4 (allowed px) sorted
    obtain ⟨_,big⟩ := next_prefix res cd accepted n4 px pz
    have xp : Prefix Q X (ops.jump (pack X Z) N) := by
      refine ⟨px.1,fun p => ?_⟩
      constructor
      · exact fun hp => ⟨((px.2 _).mp hp).1,((px.2 _).mp hp).2.trans_le le⟩
      · exact fun ⟨hp,lt⟩ => (big.2 p).mpr ⟨hp,lt.trans_le up⟩
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ eq
    subst N
    have dQ : d∈Q := res.marked (mem_singleton_self d)
    refine ⟨(agreement.mark ..).trans (mark_ok res cd pz le_rfl),by omega,d::X,d::Z,?_,
      prefix_include px dQ,prefix_include pz (mem_singleton_self d),?_⟩
    · exact agreement.take X Z d true prime n4 px pz dQ
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nd nq
    have dm : N ∉ ({d}:Finset ℕ) := by simpa using nd
    refine ⟨(agreement.ordinary ..).trans (ordinary_ok res cd px pz nq le_rfl nd),
      by omega,N::X,Z,?_,prefix_include px nq,prefix_exclude pz dm,?_⟩
    · exact agreement.take X Z N false prime n4 px pz nq
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nq
    exact ⟨by omega,X,Z,rfl,prefix_exclude px nq,prefix_exclude pz (fun md => nq (res.marked md)),sorted⟩

theorem closeRoot {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (fuel : ℕ) (ok : run ops fuel (pack [] []) 5 = true) : False := by
  have init (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro ps lt
    have pr := res.allowed p (sub ps)
    have ne : p≠4 := fun hp => (by decide : ¬Nat.Prime 4) (hp ▸ pr.1)
    omega
  exact run_sound (validOfAgrees res cd accepted agreement) fuel _ 5
    ⟨by decide,[],[],rfl,init Q (fun _ h => h),init {d} res.marked,List.Pairwise.nil⟩ ok

end Search243.OneLock

end

section

/- Explicit proper-divisor checks for the three-marked-vertex certificate. -/

namespace HighChargeScreen

private def bad (p m : Nat) : Bool := decide (1 < p.gcd m ∧ p.gcd m < p)

private theorem bad_false {p : Nat} (hp : p.Prime) (m : Nat) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with e | e <;> simp [bad,e]

def reject (p : Nat) : Bool :=
  p == 23 || p == 137 || p == 547 || bad p 1785 || bad p 3

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp [reject, h23, h137, h547, bad_false hp]

end HighChargeScreen

end

section

/- The two highest possible ternary valuations of the reserved prime. -/

namespace Search243.OneLock
open Finset LockCheck

theorem high_three : run (baseOps HighChargeScreen.reject (2^90) 3) 12 ([],[]) 5 = true := by
  decide +kernel

theorem high_four : run (baseOps HighChargeScreen.reject (2^90) 4) 4 ([],[]) 5 = true := by
  decide +kernel

theorem high_gap {Q : Finset ℕ} {d : ℕ} (res : Family.Support (2^90) Q {d})
    (large : 3 ≤ (d+1).factorization 3) : False := by
  have accepted (p) (hp : p∈Q) : HighChargeScreen.reject p=false := by
    obtain ⟨prime,_,exc⟩ := res.allowed p hp
    simp only [mem_insert,mem_singleton,not_or] at exc
    exact HighChargeScreen.reject_false prime exc.1 exc.2.1 exc.2.2
  have cap := (single_le_sum (f:=fun p:ℕ => (p+1).factorization 3) (by simp)
    (res.marked (mem_singleton_self d))).trans res.ternary
  rcases (show (d+1).factorization 3=3 ∨ (d+1).factorization 3=4 by omega) with e | e
  · exact closeRoot (base_agrees _ _ _) res e accepted _ high_three
  · exact closeRoot (base_agrees _ _ _) res e accepted _ high_four

end Search243.OneLock

end

section

/- An untrusted compact search tape. The cursor may use any encoding and
may omit bits when an inexpensive rule already predicts the next instruction. -/

namespace Search243.OneLock

inductive Step where
  | upper | advance | split

def branches {A : Type} (ops : Ops A) (call : A → ℕ → ℕ → ℕ) (s : A) (N i : ℕ) : ℕ :=
  let a := if ops.mark s N then call (ops.take s N true) (N+1) i else i
  if a=0 then 0 else
  let b := if ops.ordinary s N then call (ops.take s N false) (N+1) a else a
  if b=0 then 0 else call s (N+1) b

def tape {A : Type} (ops : Ops A) (select : A → ℕ → ℕ → Step × ℕ) :
    ℕ → A → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, s, n, i =>
    let L := ops.floor s n
    let (step,k) := select s L i
    match step with
    | .upper => if ops.dead s || ops.cut s L then k else 0
    | .advance =>
      let M := ops.jump s L
      if L<M then tape ops select f s M k else branches ops (tape ops select f) s L k
    | .split => branches ops (tape ops select f) s L k

private theorem branches_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds)
    {call : A → ℕ → ℕ → ℕ} (ih : ∀ s n i, holds s n → call s n i ≠ 0 → False)
    (s : A) (n i : ℕ) (h : holds s n) (ok : branches ops call s n i ≠ 0) : False := by
  let a := if ops.mark s n then call (ops.take s n true) (n+1) i else i
  let b := if ops.ordinary s n then call (ops.take s n false) (n+1) a else a
  change (if a=0 then 0 else if b=0 then 0 else call s (n+1) b) ≠ 0 at ok
  by_cases az : a=0
  · exact ok (if_pos az)
  rw [if_neg az] at ok
  by_cases bz : b=0
  · exact ok (if_pos bz)
  rw [if_neg bz] at ok
  by_cases pd : n=d
  · obtain ⟨test,hp⟩ := rules.marked s n h pd
    exact ih _ _ _ hp (by simpa [a,test] using az)
  by_cases pq : n∈Q
  · obtain ⟨test,hp⟩ := rules.ordinary s n h pd pq
    exact ih _ _ _ hp (by simpa [b,test] using bz)
  · exact ih _ _ _ (rules.absent s n h pq) ok

theorem tape_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds) (select : A → ℕ → ℕ → Step × ℕ)
    (fuel : ℕ) (s : A) (n i : ℕ) (h : holds s n)
    (ok : tape ops select fuel s n i ≠ 0) : False := by
  induction fuel generalizing s n i with
  | zero => exact ok rfl
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    generalize hz : select s L i = z
    rcases z with ⟨step,k⟩
    simp only [tape, ← show L = ops.floor s n from rfl,hz] at ok
    cases step with
    | upper =>
      simp [rules.dead s n h,rules.cut s L hl] at ok
    | advance =>
      by_cases more : L < ops.jump s L
      · exact ih _ _ _ (rules.jump s L hl) (by simpa only [more,if_true] using ok)
      · exact branches_sound rules ih _ _ _ hl (by simpa only [more,if_false] using ok)
    | split => exact branches_sound rules ih _ _ _ hl ok

end Search243.OneLock

end

section

/- Cached prefix arithmetic and free labels for a search with one reserved prime. -/

namespace Search243.OneCache
open Finset

structure State where
  num : ℕ
  den : ℕ
  free : List ℕ
  remaining : ℕ
  pending : Bool
  deriving DecidableEq, Repr

def fromPrefix (X Z : List ℕ) : State :=
  ⟨128*num X,243*X.prod,LockCheck.free X Z,LockCheck.rem X,Z.isEmpty⟩

def insert (s : State) (p : ℕ) (marked : Bool) : State :=
  let free := s.free.filter (fun r => (p+1)%r != 0)
  ⟨(p+1)*s.num,p*s.den,if marked then free else p::free,
   s.remaining-LockCheck.valCost p,if marked then false else s.pending⟩

def metric (s : State) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def excess (s : State) : Bool := decide (s.den ≤ s.num)

def reservedCost (s : State) (j : ℕ) : ℕ := if s.pending then j else 0


def under (reject : ℕ → Bool) (H j : ℕ) (s : State) (N : ℕ) : Bool :=
  let k := s.remaining-reservedCost s j
  let m := if s.pending then 1 else 0
  let rows := RootFloor.table reject N (16*N) 7 s.free k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (s.num*(H+1)*tailNumer (s.free.map lo) (lo 3) (lo 0) k*(N+1)^m <
    s.den*H*tailDenom (s.free.map lo) (lo 3) (lo 0) k*N^m)

theorem metric_eq (X Z : List ℕ) (N : ℕ) : metric (fromPrefix X Z) N = metricFloor X N := rfl




theorem under_eq (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) :
    under reject H j (fromPrefix X Z) N = OneLock.under reject H j X Z N := by
  cases Z <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [under,OneLock.under,fromPrefix,reservedCost,OneLock.reserve,OneLock.markCount,
      List.isEmpty_nil,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;>
    rw [Nat.mul_right_comm 128 (num X) (H+1), Nat.mul_right_comm 243 X.prod H] <;>
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

private theorem avail_insert {Q : Finset ℕ} {X : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    avail (p::X) = p :: (avail X).filter (fun r => (p+1)%r != 0) := by
  have po := (prime p hp).odd_of_ne_two (by omega)
  have earlier : X.all (fun q => (q+1)%p != 0) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have ⟨qQ,lt⟩ := (px.2 q).mp hq
    have notPrev : q ≠ p-1 := by
      by_cases h2 : q=2
      · omega
      obtain ⟨a,ha⟩ := (prime q qQ).odd_of_ne_two h2
      obtain ⟨b,hb⟩ := po
      omega
    rw [Nat.mod_eq_of_lt (show q+1<p by omega)]
    simp
  have one : (p+1)%p=1 := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  simp [avail,List.all_cons,earlier,one,List.filter_filter]

private theorem marked_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    LockCheck.free (p::X) (p::Z) = (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  let keep := fun r : ℕ => (p+1)%r != 0
  calc
    LockCheck.free (p::X) (p::Z) = ((avail X).filter keep).filter (fun r => !(p::Z).contains r) := by
      simp [LockCheck.free,avail_insert prime p4 px hp,keep]
    _ = ((avail X).filter keep).filter (fun r => !Z.contains r) := by
      apply List.filter_congr
      intro r hr
      have rx : r ∈ X := (List.mem_filter.mp (List.mem_filter.mp hr).1).1
      have ne : r ≠ p := ne_of_lt ((px.2 r).mp rx).2
      simp [ne]
    _ = _ := by simp [LockCheck.free,keep,List.filter_filter,Bool.and_comm]

private theorem ordinary_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) (no : p ∉ Z) :
    LockCheck.free (p::X) Z = p :: (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  simp [LockCheck.free,avail_insert prime p4 px hp,no,List.filter_filter,Bool.and_comm]

private theorem rem_insert (X : List ℕ) (p : ℕ) :
    LockCheck.rem (p::X) = LockCheck.rem X-LockCheck.valCost p := by
  simp only [LockCheck.rem,List.map_cons,List.sum_cons]
  omega

theorem insert_marked {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p true = fromPrefix (p::X) (p::Z) := by
  simp only [insert,fromPrefix,marked_free prime p4 px hp,rem_insert,num,List.map_cons,
    List.prod_cons,List.isEmpty_cons,if_true]
  congr 1 <;> ac_rfl

theorem insert_ordinary {Q D : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (pz : Prefix D Z p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p false = fromPrefix (p::X) Z := by
  have no : p ∉ Z := fun h => (Nat.lt_irrefl p) ((pz.2 p).mp h).2
  simp only [insert,fromPrefix,ordinary_free prime p4 px hp no,rem_insert,num,List.map_cons,
    List.prod_cons,Bool.false_eq_true,↓reduceIte]
  congr 1 <;> ac_rfl

end Search243.OneCache

end

section

/- Evaluate the first doubling above the bound with a quotient and one binary shift. -/

namespace Search243

def fastDouble (N b : ℕ) : ℕ :=
  if N < b then b else b <<< ((N / b).log2 + 1)

theorem firstDouble_fast (N b : ℕ) :
    firstDouble (N+1) (2*N).log2 b = fastDouble N b := by
  by_cases hb : N < b
  · rw [fastDouble, if_pos hb]
    cases (2*N).log2 <;> simp [firstDouble, show N+1 ≤ b by omega]
  rw [fastDouble, if_neg hb, Nat.shiftLeft_eq, Nat.mul_comm b]
  by_cases b0 : b = 0
  · subst b
    have zero (f : ℕ) : firstDouble (N+1) f 0 = 0 := by
      induction f with
      | zero => rfl
      | succ f ih => simpa [firstDouble] using ih
    simp [zero]
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  have bn : b ≤ N := Nat.le_of_not_gt hb
  have n0 : N ≠ 0 := by omega
  have dv : 0 < N / b := Nat.div_pos bn bp
  have bound := Nat.log2_self_le dv.ne'
  have lower : 2^(N/b).log2 * b ≤ N := (Nat.le_div_iff_mul_le bp).mp bound
  have upper : N < 2^((N/b).log2+1)*b := (Nat.div_lt_iff_lt_mul bp).mp Nat.lt_log2_self
  apply firstDouble_eq
  · rw [Nat.log2_two_mul n0]
    exact Nat.add_le_add_right ((Nat.le_log2 n0).mpr (bound.trans (Nat.div_le_self _ _))) 1
  · omega
  · calc
      2 ^ ((N/b).log2 + 1) * b = 2 * (2 ^ (N/b).log2 * b) := by rw [pow_succ]; ac_rfl
      _ < 2 * (N + 1) := by omega

def fastRaw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => (List.range (k+1)).map fun j =>
    fastDouble N (2*(3^j*z)) - 1

theorem raw_eq_fastRaw (N k : ℕ) (O : List ℕ) : raw N k O = fastRaw N k O := by
  simp only [raw, fastRaw, firstDouble_fast]


end Search243

end

section

/- Carry the prefix products, remaining factors and ternary budget through the search.
The correctness proof identifies the carried values with the original scan rules. -/

namespace Search243

structure Cache where
  avail : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ


def cacheInsert (s : Cache) (p : ℕ) : Cache :=
  ⟨p :: s.avail.filter (fun q => (p+1)%q != 0), s.budget - cost (p+1),
   (p+1)*s.num, p*s.den⟩



def upperTest (s : Cache) (N : ℕ) : Bool :=
  let m := s.avail.length+s.budget
  decide (s.num*(2^64+1)*(N+1)^(m+1) < s.den*2^64*(N-1)^m*(N-3))


def cacheNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (fastRaw N s.budget s.avail)


def cacheCheck (reject : ℕ → Bool) : ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, N =>
    if s.den ≤ s.num then true else
    if upperTest s N then true else
    let M := cacheNext reject s N
    if 2*N-1 ≤ M then cacheCheck reject f s M else
    if N<M && upperTest s M then true else
    cacheCheck reject f (cacheInsert s M) (M+1) && cacheCheck reject f s (M+1)



end Search243

end

section

/- A common soundness theorem for a fast scanner and a sharper upper-bound test.
The context predicate can express additional information about the surviving support. -/

namespace Search243

def stateCheck (next floor : Cache → ℕ → ℕ) (upper : Cache → ℕ → Bool) :
    ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, N =>
    if s.den ≤ s.num then true else
    let L := floor s N
    if upper s L then true else
    let M := next s L
    if 2*L-1 ≤ M then stateCheck next floor upper fuel s M else
    if L<M && upper s M then true else
    stateCheck next floor upper fuel (cacheInsert s M) (M+1) &&
      stateCheck next floor upper fuel s (M+1)



end Search243

end

section

/- A decidable heterogeneous deficit rule for the residual prime ledger. -/

namespace Search243
open Finset OMA.HeteroTail



end Search243

end

section

/- Semantic interface for a cached checker using the label-dependent tail estimate. -/

namespace Search243










end Search243

end

section

/- A certificate may use a different cutoff for the label floors at each leaf. -/

namespace Search243









end Search243

end

section

/- Scan candidates in subset order and then increasing powers of three. -/

namespace Search243

def scanCandidate (reject : ℕ → Bool) (N stop p : ℕ) : ℕ :=
  if N ≤ p ∧ p < stop ∧ reject p = false then p else stop

theorem firstAllowed_cons_scan (reject : ℕ → Bool) (N stop p : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop (p :: ps) = firstAllowed reject N (scanCandidate reject N stop p) ps := by
  simp only [firstAllowed, scanCandidate]
  split <;> rfl

theorem firstAllowed_skip {reject : ℕ → Bool} {N stop : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, ¬ (N ≤ p ∧ p < stop)) : firstAllowed reject N stop ps = stop := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [firstAllowed, if_neg (fun hp => h p (by simp) ⟨hp.1, hp.2.1⟩)]
    exact ih (fun v hv => h v (by simp [hv]))

theorem fastDouble_ge (N b : ℕ) : b ≤ fastDouble N b := by
  rw [fastDouble]
  split
  · exact le_rfl
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

def scanThrees (reject : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, base, stop =>
    if stop ≤ N ∨ stop < base then stop else
      scanThrees reject N count (3*base) (scanCandidate reject N stop (fastDouble N base - 1))

theorem scanThrees_eq (reject : ℕ → Bool) (N count base stop : ℕ) :
    scanThrees reject N count base stop = firstAllowed reject N stop
      ((List.range count).map fun j => fastDouble N (3^j*base) - 1) := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [scanThrees]
    split
    · rename_i h
      symm
      apply firstAllowed_skip
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hb : base ≤ 3^j*base := Nat.le_mul_of_pos_left _ (by positivity)
      have hg := fastDouble_ge N (3^j*base)
      omega
    · rw [ih, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, pow_zero, one_mul, firstAllowed_cons_scan]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [pow_succ, Nat.mul_assoc]

theorem firstAllowed_append_scan (reject : ℕ → Bool) (N stop : ℕ) (xs ys : List ℕ) :
    firstAllowed reject N stop (xs ++ ys) = firstAllowed reject N (firstAllowed reject N stop xs) ys := by
  induction xs generalizing stop with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append, firstAllowed_cons_scan, ih]

theorem threes_fold_eq (reject : ℕ → Bool) (N k : ℕ) (zs : List ℕ) (stop : ℕ) :
    zs.foldl (fun m z => scanThrees reject N (k+1) (2*z) m) stop = firstAllowed reject N stop
      (zs.flatMap fun z => (List.range (k+1)).map fun j => fastDouble N (2*(3^j*z)) - 1) := by
  induction zs generalizing stop with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, List.flatMap_cons, firstAllowed_append_scan, ih, scanThrees_eq]
    simp only [Nat.mul_left_comm (3^_) 2]



def subsetScan (f : ℕ → ℕ → ℕ) (N : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, s => f a s
  | q :: qs, a, s =>
      let after := subsetScan f N qs a s
      if a*q ≤ N then subsetScan f N qs (a*q) after else after

theorem scanProdBounds {N : ℕ} (hn : 0<N) {O : List ℕ} (hp : ∀ q ∈ O, 0<q) :
    ∀ z ∈ products N O, 0<z ∧ z≤N := by
  induction O with
  | nil => simp [products]; omega
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail := ih (fun u hu => hp u (List.mem_cons_of_mem q hu))
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact tail z hm
    · obtain ⟨hm,hz⟩ := List.mem_filter.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.mul_pos hq (tail w hw).1, of_decide_eq_true hz⟩

theorem scanFoldCong (D : List ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ s z, z ∈ D → f s z = g s z) (s : ℕ) : D.foldl f s = D.foldl g s := by
  induction D generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [h s z (List.mem_cons_self ..)]
    exact ih (fun a u hu => h a u (List.mem_cons_of_mem z hu)) _

theorem subsetScan_spec (f : ℕ → ℕ → ℕ) (N : ℕ) (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (a s : ℕ) (ha : 0<a) (ac : a≤N) :
    subsetScan f N O a s = (products N O).foldl (fun t z => if a*z≤N then f (a*z) t else t) s := by
  induction O generalizing a s with
  | nil => simp [subsetScan, products, ac]
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail : ∀ z ∈ qs, 0<z := fun z hz => hp z (List.mem_cons_of_mem q hz)
    simp only [subsetScan, products, List.foldl_append, List.foldl_filter, List.foldl_map,
      decide_eq_true_eq]
    rw [← ih tail a s ha ac]
    have norm (t z : ℕ) :
        (if q*z≤N then if a*(q*z)≤N then f (a*(q*z)) t else t else t) =
        (if (a*q)*z≤N then f ((a*q)*z) t else t) := by
      by_cases h : a*(q*z)≤N
      · have h' := (Nat.le_mul_of_pos_left (q*z) ha).trans h
        simp [Nat.mul_assoc,h,h']
      · simp [Nat.mul_assoc,h]
    simp only [norm]
    split
    · rename_i cap
      exact ih tail _ _ (Nat.mul_pos ha hq) cap
    · rename_i cap
      have keep (t z : ℕ) (hz : z ∈ products N qs) :
          (if a*q*z≤N then f (a*q*z) t else t) = t := by
        have pos := (scanProdBounds hn tail z hz).1
        have large := Nat.le_mul_of_pos_right (a*q) pos
        rw [if_neg (by omega)]
      rw [scanFoldCong (products N qs) keep]
      simp

theorem subsetScan_eq (f : ℕ → ℕ → ℕ) {N : ℕ} (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (s : ℕ) :
    subsetScan f N O 1 s = (products N O).foldl (fun t z => f z t) s := by
  rw [subsetScan_spec f N hn O hp 1 s (by decide) hn]
  apply scanFoldCong
  intro t z hz
  simp [(scanProdBounds hn hp z hz).2]



end Search243

end

section

/- Bounds for scanning one power-of-two series with a decreasing cap. -/

namespace Search243.RootFloor

theorem series_ge_of_start (reject : ℕ → Bool) (N : ℕ) {lower cap : ℕ}
    (hc : lower ≤ cap) (fuel s : ℕ) (hs : lower ≤ s-1) :
    lower ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [series]
    split
    · exact hc
    split
    · exact hs
    · exact ih (2*s) (by omega)

theorem series_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel s : ℕ) : series reject N c fuel s = min c (series reject N cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp only [series, ← min_assoc, min_eq_left hc]
  | succ f ih =>
    by_cases early : c ≤ s-1
    · rw [min_eq_left (series_ge_of_start reject N hc (f+1) s early)]
      simp [series, early]
    · have later : ¬ cap ≤ s-1 := fun h => early (hc.trans h)
      simp only [series, if_neg early, if_neg later]
      split
      · exact (min_eq_right (by omega)).symm
      · exact ih _

theorem baseFloor_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel u : ℕ) : baseFloor reject N c fuel u = min c (baseFloor reject N cap fuel u) :=
  series_cap_min reject N hc fuel _

def shiftBaseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  series reject N cap fuel (v <<< ((N+1)/v).log2)

theorem shiftBaseFloor_eq (reject : ℕ → Bool) (N cap fuel u : ℕ) :
    shiftBaseFloor reject N cap fuel u = baseFloor reject N cap fuel u := by
  simp only [shiftBaseFloor, baseFloor, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2*u)]

end Search243.RootFloor

end

section

/- A new largest ordinary label contributes exactly its own rows to the floor table. -/

namespace Search243.RootFloor

def groupRows (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, baseFloor reject N cap fuel (3^j*(r*zu.1)))

theorem tagged_lt_largest {r cap : ℕ} (hr : 0 < r) (rs : List ℕ)
    (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ tagged cap rs, u.2 < r := by
  induction rs with
  | nil => simpa [tagged] using hr
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    have htail := ih (fun v hv => hs v (List.mem_cons_of_mem q hv))
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact htail u h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact max_lt hq (htail v hv)

theorem table_cons_group (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : table reject N cap fuel (r :: rs) k =
      table reject N cap fuel rs k ++ groupRows reject N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) :
    ∀ s ∈ groupRows reject N cap fuel r rs k, s.1 = r := by
  intro s hs
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ table reject N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem group_lookup_append (cap t : ℕ) (xs ys : List (ℕ × ℕ)) :
    lookup cap t (xs ++ ys) = min (lookup cap t xs) (lookup cap t ys) := by
  induction xs with
  | nil => simp [lookup, min_eq_right (lookup_le_cap cap t ys)]
  | cons x xs ih =>
    by_cases h : x.1 = t <;> simp [lookup, h, ih, min_assoc]

theorem group_lookup_missing (cap t : ℕ) (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≠ t) :
    lookup cap t xs = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (h x (List.mem_cons_self ..))]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem lookup_cons_other (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject N cap fuel (r :: rs) k) = lookup cap t (table reject N cap fuel rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap t (groupRows reject N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject N cap fuel (r :: rs) k) = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap r (table reject N cap fuel rs k)
      (fun u hu => (table_lt_largest reject N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.RootFloor

end

section

/- Compute the floor for subsets with a prescribed largest ordinary prime. -/

namespace Search243

open RootFloor

def floorStream (reject : ℕ → Bool) (N fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | j+1, base, stop =>
    floorStream reject N fuel j (3*base) (shiftBaseFloor reject N stop fuel base)

theorem floorStream_eq (reject : ℕ → Bool) (N cap fuel count base stop : ℕ) (hc : stop ≤ cap) :
    floorStream reject N fuel count base stop =
      (List.range count).foldl (fun acc j => min acc (baseFloor reject N cap fuel (3^j * base))) stop := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N hc]
    rw [ih _ _ ((min_le_left ..).trans hc), List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map, pow_zero, one_mul, pow_succ, Nat.mul_assoc]

theorem floorStream_le (reject : ℕ → Bool) (N fuel count base stop : ℕ) :
    floorStream reject N fuel count base stop ≤ stop := by
  induction count generalizing base stop with
  | zero => exact le_rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N (le_refl stop)]
    exact (ih _ _).trans (min_le_left ..)

theorem floor_lookup_min (c s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup (min c s) t rows = min c (lookup s t rows) := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [lookup, ih]; split <;> simp [min_left_comm]

theorem floor_lookup_fold (s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup s t rows = rows.foldl (fun c p => if p.1=t then min p.2 c else c) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.foldl_cons]
    split
    · rw [← ih, floor_lookup_min]
    · exact ih _

theorem tagged_products (cap : ℕ) (rs : List ℕ) :
    (tagged cap rs).map Prod.fst = products cap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tagged, products, List.map_append, ← ih]
    congr 1
    generalize tagged cap rs = D
    induction D with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem group_scan_fold (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) :
    lookup cap r (groupRows reject N cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject N fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (baseFloor reject N cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject N fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject N cap fuel (k+1) (r*z.1) s hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject N fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject N cap fuel k r rs = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [group_scan_fold, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject N fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

end Search243

end

section

/- Evaluate each ordinary floor only on subsets whose largest label is the requested one. -/

namespace Search243

def groupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject N cap fuel k r rs :: groupedFloors reject N cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (O : List ℕ)
    (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    groupedFloors reject N cap fuel k O =
      O.map (fun t => RootFloor.lookup cap t (RootFloor.table reject N cap fuel O k)) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [RootFloor.lookup_cons_self reject N cap fuel r rs k hr hhead]
      apply ordinaryFloor_eq
      · omega
      · intro q hq; exact lt_trans (by decide) (ht q hq)
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem floor_small_label (reject : ℕ → Bool) (N cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (O : List ℕ) (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    RootFloor.lookup cap tag (RootFloor.table reject N cap fuel O k) =
      RootFloor.lookup cap tag (RootFloor.table reject N cap fuel [] k) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))





end Search243

end

section

/- Prune all supersets of a product whose first double already exceeds the current floor. -/

namespace Search243

open RootFloor

theorem floorStream_of_large (reject : ℕ → Bool) (N fuel count a stop : ℕ)
    (hs : stop ≤ 2*a-1) : floorStream reject N fuel count a stop = stop := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq]
    have big : stop ≤ baseFloor reject N stop fuel a := by
      unfold baseFloor
      apply series_ge_of_start reject N le_rfl
      have hmul := Nat.le_mul_of_pos_left (2*a) (Nat.two_pow_pos (((N+1)/(2*a)).log2))
      omega
    have bounded := baseFloor_cap_min reject N (le_refl stop) fuel a
    have hcut : baseFloor reject N stop fuel a = stop := by omega
    rw [hcut]
    exact ih (3*a) (by omega)

theorem floorSubset_le (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ) (a stop : ℕ) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop ≤ stop := by
  induction rs generalizing a stop with
  | nil => exact floorStream_le ..
  | cons r rs ih =>
    simp only [subsetScan]
    split
    · exact (ih _ _).trans (ih _ _)
    · exact ih _ _

theorem floorSubset_of_large (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ 2*a-1) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop = stop := by
  induction rs generalizing a with
  | nil => exact floorStream_of_large _ _ _ _ _ _ hs
  | cons q qs ih =>
    have hq := pos q (List.mem_cons_self ..)
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [subsetScan, ih tail a hs]
    split
    · apply ih tail
      have h := Nat.le_mul_of_pos_right a hq
      omega
    · rfl

def floorSubsetTight (reject : ℕ → Bool) (N fuel t : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, stop => floorStream reject N fuel t a stop
  | q::qs, a, stop =>
    let after := floorSubsetTight reject N fuel t qs a stop
    let next := a*q
    if 2*next ≤ after then floorSubsetTight reject N fuel t qs next after else after

theorem floorSubsetTight_eq (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ cap) :
    floorSubsetTight reject N fuel t rs a stop =
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop := by
  induction rs generalizing a stop with
  | nil => rfl
  | cons q qs ih =>
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [floorSubsetTight, subsetScan, ih tail a stop hs]
    generalize he : subsetScan (fun u s => floorStream reject N fuel t u s) cap qs a stop = d
    have hd : d ≤ cap := he ▸ (floorSubset_le reject N cap fuel t qs a stop).trans hs
    by_cases h : 2*(a*q) ≤ d
    · rw [if_pos h, if_pos (show a*q ≤ cap by omega)]
      exact ih tail _ _ hd
    · rw [if_neg h]
      split
      · exact (floorSubset_of_large _ _ _ _ _ _ tail _ _ (by omega)).symm
      · rfl

def tightOrdinary (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if 2*r ≤ cap then floorSubsetTight reject N fuel (k+1) rs r cap else cap

theorem tightOrdinary_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) : tightOrdinary reject N cap fuel k r rs = ordinaryFloor reject N cap fuel k r rs := by
  rw [tightOrdinary, ordinaryFloor]
  by_cases h : 2*r ≤ cap
  · rw [if_pos h, if_pos (show r ≤ cap by omega)]
    exact floorSubsetTight_eq _ _ _ _ _ _ pos _ _ le_rfl
  · rw [if_neg h]
    split
    · exact (floorSubset_of_large _ _ _ _ _ _ pos _ _ (by omega)).symm
    · rfl

def tightGroupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => tightOrdinary reject N cap fuel k r rs :: tightGroupedFloors reject N cap fuel k rs

theorem tightGroupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) :
    tightGroupedFloors reject N cap fuel k rs = groupedFloors reject N cap fuel k rs := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    have ht : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [tightGroupedFloors, groupedFloors, ih ht, tightOrdinary_eq _ _ _ _ _ _ _ ht]



end Search243

end

section

/- Cached singleton-mark operations, with grouped successor floors and a streamed candidate scan. -/

namespace Search243.OneLock
open Finset LockCheck

def cacheOrdinary (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  decide (valCost p ≤ s.remaining-OneCache.reservedCost s j)

def cacheMark (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  s.pending && (valCost p == j)

def discard (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  reject p || !(cacheOrdinary j s p || cacheMark j s p)

def basicJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  firstAllowed (discard reject j s) N (2*N-1) (raw N s.remaining s.free)

def cachedOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State where
  dead := fun s => decide (s.den ≤ s.num ∨ s.remaining < OneCache.reservedCost s j)
  floor := OneCache.metric
  cut := OneCache.under reject H j
  jump := basicJump reject j
  ordinary := cacheOrdinary j
  mark := cacheMark j
  take := OneCache.insert

theorem basicJump_eq (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) :
    basicJump reject j (OneCache.fromPrefix X Z) N = next reject j X Z N := by cases Z <;> rfl

theorem cached_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (cachedOps reject H j) OneCache.fromPrefix reject H j := by
  constructor
  · intro X Z; cases Z <;> rfl
  · exact OneCache.metric_eq
  · intro X Z N _ _ _ h
    exact OneCache.under_eq reject H j X Z N ▸ h
  · intro X Z N n4 _ _
    change N ≤ basicJump .. ∧ _
    rw [show (cachedOps reject H j).jump = basicJump reject j from rfl, basicJump_eq]
    exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩
  · intro X Z p; cases Z <;> rfl
  · intro X Z p; rfl
  · intro Q D X Z p b prime p4 px pz hp
    cases b
    · exact OneCache.insert_ordinary prime p4 px pz hp
    · exact OneCache.insert_marked prime p4 px hp

def fastCut (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ) : Bool :=
  let k := s.remaining-OneCache.reservedCost s j
  let m := if s.pending then 1 else 0
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 [] k
  let values := tightGroupedFloors reject N cap 7 k s.free
  let lo3 := RootFloor.lookup cap 3 rows
  let lo0 := RootFloor.lookup cap 0 rows
  decide (s.num*(H+1)*tailNumer values lo3 lo0 k*(N+1)^m < s.den*H*tailDenom values lo3 lo0 k*N^m)

theorem fastCut_eq (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ)
    (hs : s.free.Pairwise (· > ·)) (hp : ∀ q ∈ s.free, 3 < q) :
    fastCut reject H j s N = OneCache.under reject H j s N := by
  have pos : ∀ q ∈ s.free, 0 < q := fun q h => (by decide : 0 < 3).trans (hp q h)
  simp only [fastCut,OneCache.under,
    tightGroupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free pos,
    groupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 3 (by decide) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 0 (by decide) s.free hs hp]

def fastJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  subsetScan (fun z stop => scanThrees (discard reject j s) N (s.remaining+1) (2*z) stop)
    N s.free 1 (2*N-1)

theorem fastJump_eq (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ)
    (n0 : 0<N) (pos : ∀ r ∈ s.free, 0<r) :
    fastJump reject j s N = basicJump reject j s N := by
  rw [fastJump,subsetScan_eq _ n0 s.free pos,threes_fold_eq]
  unfold basicJump
  rw [raw_eq_fastRaw]
  rfl

def fastOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State :=
  { cachedOps reject H j with cut := fastCut reject H j, jump := fastJump reject j }

theorem fast_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (fastOps reject H j) OneCache.fromPrefix reject H j := by
  have prior := cached_agrees reject H j
  have member {X Z : List ℕ} {q : ℕ} (hq : q∈(OneCache.fromPrefix X Z).free) : q∈X :=
    (List.mem_filter.mp (List.mem_filter.mp hq).1).1
  refine ⟨prior.dead,prior.floor,?_,?_,prior.ordinary,prior.mark,prior.take⟩
  · intro X Z N n4 prime sorted h
    have hs : (OneCache.fromPrefix X Z).free.Pairwise (· > ·) := (sorted.filter _).filter _
    have hp (q) (hq : q∈(OneCache.fromPrefix X Z).free) := (prime q (member hq)).2
    change fastCut reject H j (OneCache.fromPrefix X Z) N = true at h
    rw [fastCut_eq reject H j _ N hs hp,OneCache.under_eq] at h
    exact h
  · intro X Z N n4 prime sorted
    have pos (q) (hq : q∈(OneCache.fromPrefix X Z).free) : 0<q := (prime q (member hq)).1.pos
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ _
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ fastJump reject j (OneCache.fromPrefix X Z) N ≤ _
    rw [fastJump_eq reject j _ N (by omega) pos]
    exact prior.jump X Z N n4 prime sorted

end Search243.OneLock

end

section

/- Reusable joins for independently kernel-evaluated search subtrees. -/

namespace Search243.OneLock
open Finset LockCheck

def Block {A : Type} (ops : Ops A) (s : A) (N : ℕ) : Prop :=
  ∀ (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop), Valid ops d Q holds → holds s N → False

/-- Two bits encode an instruction. Zero at the end of a subtree signals failure. -/
def twoBits {A : Type} (_ : A) (_ : ℕ) (bits : ℕ) : Step × ℕ :=
  (if bits%4=0 then .upper else if bits%4=1 then .advance else .split, bits/4)

theorem blockTape {A : Type} {ops : Ops A} (s : A) (N f bits : ℕ)
    (verified : tape ops twoBits f s N bits ≠ 0) : Block ops s N :=
  fun _ _ _ rules h => tape_sound rules twoBits f s N bits h verified

theorem blockJump {A : Type} {ops : Ops A} {s : A} {N M : ℕ}
    (step : ops.jump s (ops.floor s N) = M) (child : Block ops s M) : Block ops s N := by
  intro d Q holds rules h
  apply child d Q holds rules
  rw [← step]
  exact rules.jump s _ (rules.floor s N h)

theorem blockSplit {A : Type} {ops : Ops A} {s : A} {N L : ℕ}
    (floor : ops.floor s N = L)
    (marked : ops.mark s L=true → Block ops (ops.take s L true) (L+1))
    (ordinary : ops.ordinary s L=true → Block ops (ops.take s L false) (L+1))
    (absent : Block ops s (L+1)) : Block ops s N := by
  intro d Q holds rules h
  have hl := rules.floor s N h
  rw [floor] at hl
  by_cases md : L=d
  · obtain ⟨test,p⟩ := rules.marked s L hl md
    exact marked test d Q holds rules p
  by_cases pq : L∈Q
  · obtain ⟨test,p⟩ := rules.ordinary s L hl md pq
    exact ordinary test d Q holds rules p
  · exact absent d Q holds rules (rules.absent s L hl pq)

theorem closeBlock {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (block : Block ops (pack [] []) 5) : False := by
  have start (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hs lt
    have pr := res.allowed p (sub hs)
    have ne : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pr.1)
    omega
  exact block _ _ _ (validOfAgrees res cd accepted agreement)
    ⟨by decide,[],[],rfl,start Q (fun _ h => h),start {d} res.marked,List.Pairwise.nil⟩

end Search243.OneLock

end

section

namespace DoubleChargeScreen

private def bank0 (i : ℕ) : ℕ :=
  if i < 128 then
    if i < 64 then
     if i < 32 then
      if i < 16 then
       if i < 8 then
        if i < 4 then
         if i < 2 then
          if i < 1 then
           9455373534727
          else
           919733087395119727
         else
          if i < 3 then
           247874141205180069181
          else
           1530437458415041
        else
         if i < 6 then
          if i < 5 then
           303812243794887767
          else
           588056849560071128295961
         else
          if i < 7 then
           76010268452122393756615901
          else
           1206523984381024452175051
       else
        if i < 12 then
         if i < 10 then
          if i < 9 then
           2971577474854390374052328930713
          else
           83750097262484235100367
         else
          if i < 11 then
           324913571199295972590172537
          else
           17530809775947599069269
        else
         if i < 14 then
          if i < 13 then
           56805747809630169431585822314434830354693633153
          else
           10210884345630485861496253
         else
          if i < 15 then
           38230863482351701955658691
          else
           787980949138095119610909
      else
       if i < 24 then
        if i < 20 then
         if i < 18 then
          if i < 17 then
           3521560819744835810095633702270613
          else
           2076369199928582137627489577
         else
          if i < 19 then
           29846984490439784744833571
          else
           24915027870531713167685959
        else
         if i < 22 then
          if i < 21 then
           10348996442063
          else
           1863019560657669
         else
          if i < 23 then
           956619115016837566585487477
          else
           1215053230032729301
       else
        if i < 28 then
         if i < 26 then
          if i < 25 then
           436331721932960721118740647
          else
           208761280407449738240195529259
         else
          if i < 27 then
           425365631489166123925997203711
          else
           179158193742060679
        else
         if i < 30 then
          if i < 29 then
           299969050248973689
          else
           5418229402119861736536629
         else
          if i < 31 then
           30514672165507033
          else
           585321325490120122507
     else
      if i < 48 then
       if i < 40 then
        if i < 36 then
         if i < 34 then
          if i < 33 then
           127399703
          else
           40707386849139
         else
          if i < 35 then
           190647464165
          else
           1362971929887286675257147756395
        else
         if i < 38 then
          if i < 37 then
           219438433833256522133
          else
           630416759828353155929830585997
         else
          if i < 39 then
           31704041111
          else
           12459
       else
        if i < 44 then
         if i < 42 then
          if i < 41 then
           62078123250035
          else
           838182566214407014967141749063
         else
          if i < 43 then
           607242602430518074922715692224864064130772163
          else
           316272110767158743
        else
         if i < 46 then
          if i < 45 then
           3173328491870828349104837
          else
           19373227787329343
         else
          if i < 47 then
           108110753711979721827
          else
           16913946553600102877513
      else
       if i < 56 then
        if i < 52 then
         if i < 50 then
          if i < 49 then
           63305097689137
          else
           3267546534108491
         else
          if i < 51 then
           122998749994384524484320751763
          else
           19717006868450034097011
        else
         if i < 54 then
          if i < 53 then
           2415593321644009633531
          else
           3196298814497897
         else
          if i < 55 then
           104807
          else
           22129772477811421945
       else
        if i < 60 then
         if i < 58 then
          if i < 57 then
           257543758327798360477
          else
           840285436556519284629
         else
          if i < 59 then
           355383636974590931
          else
           421993147678383742012824257
        else
         if i < 62 then
          if i < 61 then
           30669318769137253
          else
           1099072673046327336424697519
         else
          if i < 63 then
           4329863261568977
          else
           164121550843
    else
     if i < 96 then
      if i < 80 then
       if i < 72 then
        if i < 68 then
         if i < 66 then
          if i < 65 then
           6338535978529396963
          else
           39415692579972235
         else
          if i < 67 then
           923847105163933
          else
           14902883812037711527925348791353710779
        else
         if i < 70 then
          if i < 69 then
           88780793
          else
           91424140030180322923507284477
         else
          if i < 71 then
           71204279579
          else
           16503230984511497235197
       else
        if i < 76 then
         if i < 74 then
          if i < 73 then
           22768778450358997307
          else
           37861008338947898623
         else
          if i < 75 then
           929594625170240146099909
          else
           1302671
        else
         if i < 78 then
          if i < 77 then
           107703700905144298713527861853
          else
           1028751804039617
         else
          if i < 79 then
           140531513833424407
          else
           184728762534865351889
      else
       if i < 88 then
        if i < 84 then
         if i < 82 then
          if i < 81 then
           2943849503012325030419
          else
           102942604528273
         else
          if i < 83 then
           702276371566681727170501
          else
           1099136303
        else
         if i < 86 then
          if i < 85 then
           227604133
          else
           26423952680945
         else
          if i < 87 then
           28500138632313940260471039493
          else
           746478262709457
       else
        if i < 92 then
         if i < 90 then
          if i < 89 then
           124344095254889
          else
           609258692460168929921
         else
          if i < 91 then
           17384928533443
          else
           628371546597855105104110902243167
        else
         if i < 94 then
          if i < 93 then
           35337662831
          else
           2707639100109841620706234611472533
         else
          if i < 95 then
           1705128641483918378482697269
          else
           108340469016619973216243535735
     else
      if i < 112 then
       if i < 104 then
        if i < 100 then
         if i < 98 then
          if i < 97 then
           299940108653224251000912146896723
          else
           516908859179
         else
          if i < 99 then
           45359878005621327745529
          else
           1561688909029
        else
         if i < 102 then
          if i < 101 then
           21183349191321790038338821374482909
          else
           280329656672658004598109524029801
         else
          if i < 103 then
           111172763357851613398424956131
          else
           8089051626613065618424044032635
       else
        if i < 108 then
         if i < 106 then
          if i < 105 then
           63930811861189916843
          else
           405492187087047786962288579
         else
          if i < 107 then
           273736422320891324732656427475211
          else
           15813921869
        else
         if i < 110 then
          if i < 109 then
           158324304768721243
          else
           2234789785675273
         else
          if i < 111 then
           651465190536443675323306831
          else
           2011307030468166940647
      else
       if i < 120 then
        if i < 116 then
         if i < 114 then
          if i < 113 then
           10823464720908239
          else
           174075847172641246101
         else
          if i < 115 then
           89
          else
           328582078347695455
        else
         if i < 118 then
          if i < 117 then
           53891953681325099
          else
           1113763711
         else
          if i < 119 then
           17336459475748393389067145971
          else
           3125100485447
       else
        if i < 124 then
         if i < 122 then
          if i < 121 then
           4685106323046143263473956494764949
          else
           18142574137609851279249961950737
         else
          if i < 123 then
           116001512429042492779130778949315
          else
           7217437767434837766264771147
        else
         if i < 126 then
          if i < 125 then
           3947666945575229
          else
           147505814441
         else
          if i < 127 then
           4952531523097439
          else
           5147179715982851381911
   else
    if i < 192 then
     if i < 160 then
      if i < 144 then
       if i < 136 then
        if i < 132 then
         if i < 130 then
          if i < 129 then
           1767615367411864942729027
          else
           420003880186345782809485189677801
         else
          if i < 131 then
           2267905652181282251
          else
           24736715855078318827
        else
         if i < 134 then
          if i < 133 then
           49346417151047023595343803
          else
           4602087072891747635178509
         else
          if i < 135 then
           55644341908992840743
          else
           2647
       else
        if i < 140 then
         if i < 138 then
          if i < 137 then
           236656461779994923
          else
           407574558191753
         else
          if i < 139 then
           18429124956154348801791338853
          else
           121962758757942941
        else
         if i < 142 then
          if i < 141 then
           1533104934377297
          else
           800224097086043355810599
         else
          if i < 143 then
           68751254735583275764577249446427956604477
          else
           1463305721398555893236651012624769216827
      else
       if i < 152 then
        if i < 148 then
         if i < 146 then
          if i < 145 then
           33419279951547382945497199
          else
           962112463508402875715
         else
          if i < 147 then
           4251918395243904331
          else
           80365222320948391
        else
         if i < 150 then
          if i < 149 then
           1569691952317
          else
           248483999740763
         else
          if i < 151 then
           10608626605993885972369553
          else
           5757422582245488083804078627130834235
       else
        if i < 156 then
         if i < 154 then
          if i < 153 then
           4587901943502623026397287
          else
           4547839115307993
         else
          if i < 155 then
           18982199246257668331530351761
          else
           3240471426918602785
        else
         if i < 158 then
          if i < 157 then
           384480432735805389395
          else
           200587558307115430721500002030529
         else
          if i < 159 then
           721430004431
          else
           27318006553
     else
      if i < 176 then
       if i < 168 then
        if i < 164 then
         if i < 162 then
          if i < 161 then
           52421123903399227
          else
           8072211032519
         else
          if i < 163 then
           7302750315449552085436662851641613
          else
           1466521746231044003
        else
         if i < 166 then
          if i < 165 then
           426315300415038891939136576896366537885
          else
           6443126566054891
         else
          if i < 167 then
           479204994981
          else
           27397955456099425988040876948599
       else
        if i < 172 then
         if i < 170 then
          if i < 169 then
           9588102601931890633
          else
           48940806859003063097
         else
          if i < 171 then
           2953117729938468551755
          else
           467453786449267139152670964882649419626036064929
        else
         if i < 174 then
          if i < 173 then
           67629643482685258716879
          else
           10198770882331641321923
         else
          if i < 175 then
           2519956839390698087201
          else
           2352964223405844973
      else
       if i < 184 then
        if i < 180 then
         if i < 178 then
          if i < 177 then
           72453529702299748035397735
          else
           128157051043
         else
          if i < 179 then
           2753606850280827838178889
          else
           595682141
        else
         if i < 182 then
          if i < 181 then
           23755891160759807337623519557
          else
           3172335747517278701526419768956851241
         else
          if i < 183 then
           57257426052137
          else
           830334188819797114042613993
       else
        if i < 188 then
         if i < 186 then
          if i < 185 then
           155860091856083
          else
           73434845140479630896870095006585
         else
          if i < 187 then
           110498908466038054100791
          else
           35300245600607280733
        else
         if i < 190 then
          if i < 189 then
           593
          else
           1699730728244963391531189499
         else
          if i < 191 then
           1534305074494302893
          else
           353098056543367519
    else
     if i < 224 then
      if i < 208 then
       if i < 200 then
        if i < 196 then
         if i < 194 then
          if i < 193 then
           5629142107313502946187
          else
           98205546057749263172304924963493407
         else
          if i < 195 then
           1671106393229201618207041879811
          else
           73
        else
         if i < 198 then
          if i < 197 then
           3411088040855366184427
          else
           183098427
         else
          if i < 199 then
           564390899542841097210586069993
          else
           2426088053628824477873693
       else
        if i < 204 then
         if i < 202 then
          if i < 201 then
           2925969157148255926993
          else
           1023090514113839178487
         else
          if i < 203 then
           2822592715712121108327743
          else
           1073421626183483155966157
        else
         if i < 206 then
          if i < 205 then
           51786441972942953724183089
          else
           82354171776602485
         else
          if i < 207 then
           3466184675820037
          else
           53760615970016084987555871766147
      else
       if i < 216 then
        if i < 212 then
         if i < 210 then
          if i < 209 then
           8277904609503430230401
          else
           159106638269095836737
         else
          if i < 211 then
           372372377049030173401
          else
           204736399519
        else
         if i < 214 then
          if i < 213 then
           45518241045047
          else
           545490933236819831
         else
          if i < 215 then
           40152428342244421864676261
          else
           9743590565279
       else
        if i < 220 then
         if i < 218 then
          if i < 217 then
           815040084007959
          else
           970686118992713081
         else
          if i < 219 then
           24173441692676157012857821199059
          else
           10625179113484707
        else
         if i < 222 then
          if i < 221 then
           43214897749632290972093
          else
           879061167207762703558068313012907
         else
          if i < 223 then
           33919597
          else
           75012153863865833
     else
      if i < 240 then
       if i < 232 then
        if i < 228 then
         if i < 226 then
          if i < 225 then
           383141926299531775371240869064307484381
          else
           1014397872545
         else
          if i < 227 then
           243118861825854973800795077
          else
           198413994010072729253899
        else
         if i < 230 then
          if i < 229 then
           30071300444621
          else
           2442907577642261
         else
          if i < 231 then
           33163341462243535375537
          else
           7891107787382441999919558944176659
       else
        if i < 236 then
         if i < 234 then
          if i < 233 then
           27431740821940606489629007
          else
           74654634004970359027
         else
          if i < 235 then
           21341649175480384965469
          else
           1695059
        else
         if i < 238 then
          if i < 237 then
           36505545277607615867888897
          else
           891741038030636934449
         else
          if i < 239 then
           5871460267
          else
           1123736917
      else
       if i < 248 then
        if i < 244 then
         if i < 242 then
          if i < 241 then
           70816817328341135747317
          else
           267217606283
         else
          if i < 243 then
           1178419887443
          else
           31055456120877999814569
        else
         if i < 246 then
          if i < 245 then
           3121249381497035
          else
           3137398788571
         else
          if i < 247 then
           150165052690336403
          else
           17545721894228445629231
       else
        if i < 252 then
         if i < 250 then
          if i < 249 then
           98906703399457428937090507442009
          else
           32978817862748872440739
         else
          if i < 251 then
           760981399560401
          else
           851566438381195143174881
        else
         if i < 254 then
          if i < 253 then
           428944533102248601
          else
           13216363725515560186124767703957
         else
          if i < 255 then
           63352870115412457747145531641366363
          else
           if i < 256 then
            250484598959657159307741
           else
            1

private def witnessed (p d : ℕ) : Bool := decide (1 < d ∧ d < p ∧ p % d = 0)

private theorem witnessed_false {p : ℕ} (hp : p.Prime) (d : ℕ) : witnessed p d = false := by
  simp only [witnessed, decide_eq_false_iff_not]
  rintro ⟨hd, hu, dv⟩
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero dv) with h | h <;> omega

private def bad (p m : ℕ) : Bool :=
  let g := Nat.gcd p m
  decide (1 < g ∧ g < p)

private theorem bad_false {p : ℕ} (hp : p.Prime) (m : ℕ) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with h | h <;> simp [bad, h]

private def smallBlock (i : ℕ) : ℕ :=
  if i < 16 then
    if i < 8 then
     if i < 4 then
      if i < 2 then
       if i < 1 then
        294240295513978742184425713079719238212634892697423839232
       else
        7738470224632942734419630829167352078871647372722581509
      else
       if i < 3 then
        4862772553868067502982641461785008279856846211306516483
       else
        311097793688119071090131293771360587498208573156545790144
     else
      if i < 6 then
       if i < 5 then
        1078948696772207990119114320162666612965277912897945612736
       else
        4602368048124015378416612123705949788747168323390428227
      else
       if i < 7 then
        301902745723652529574356841890539081576864562796554354885
       else
        686631709032680880764668634362181486481955370812510057152
    else
     if i < 12 then
      if i < 10 then
       if i < 9 then
        494996077694492443225864273232634244473930821076224094531
       else
        305087462836940692459628443254524932628135047182408249536
      else
       if i < 11 then
        1863592803380879890272822732628713250200541728558995746816
       else
        1279801410868022230366547106341162833008670782345670558147
     else
      if i < 14 then
       if i < 13 then
        294240266284215346754470004726081661558669452116581679296
       else
        519590443366981111278334316397491301839803035558378221895
      else
       if i < 15 then
        691275233870210667810085338584680378636241179877147744067
       else
        294240295513829258957271467881401397132573620057113907423
   else
    if i < 24 then
     if i < 20 then
      if i < 18 then
       if i < 17 then
        7742995034348841756388287095689774025079614091424707397
       else
        5341678074058894752052969002615045056361952704497188867
      else
       if i < 19 then
        294407982822406530477109520435081763426526504487784075456
       else
        79125982780005788727534423479956466635177987271570880
     else
      if i < 22 then
       if i < 21 then
        1672266562637802949753962768697289813436605951683509112835
       else
        302453485578061025793483215903292153057210292195372642501
      else
       if i < 23 then
        19996189678600197972030319556650725881748305459765589056
       else
        495000193283101277813678510932366344556441123158789747011
    else
     if i < 28 then
      if i < 26 then
       if i < 25 then
        294360209439680832974190330751791349903631274027987857629
       else
        16929316201001577484757565626821238582878728899774132672
      else
       if i < 27 then
        1083474366490261806480693080859881556033155029892476960771
       else
        294240267471261713561098450013453666627164092777211625671
     else
      if i < 30 then
       if i < 29 then
        516538921511612846430147808624311353792925251742795051339
       else
        1868231810168647652980690172486532033779479815836045935299
      else
       if i < 31 then
        304967764300131607472839648238855056641412018775865446609
       else
        2263572613746437524553850285827414888653049051178479661061

private def screen (p : ℕ) : Bool :=
  if p < 2048 then witnessed p (((smallBlock (p/64)) >>> (6*((p/2)%32)))%64)
  else bad p 307444891294245705 || bad p (bank0 ((p/1)%257))

def reject (p : Nat) : Bool := p == 23 || p == 137 || p == 547 || screen p

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp only [reject, beq_eq_false_iff_ne.mpr h23, beq_eq_false_iff_ne.mpr h137,
    beq_eq_false_iff_ne.mpr h547, Bool.false_or, screen]
  split
  · exact witnessed_false hp _
  · simp [bad_false hp]

end DoubleChargeScreen

end

section

/- Kernel certificate for all successor supports with one reserved prime
whose successor contains exactly two factors of three. -/

namespace Search243.OneLock.Double
open Finset
abbrev o := fastOps DoubleChargeScreen.reject (2^90) 2
abbrev s := OneCache.fromPrefix
abbrev D (X Z : List ℕ) (N : ℕ) : Prop := Block o (s X Z) N

private theorem skip {b : Bool} {P : Prop} (no : b=false) (yes : b=true) : P := by
  rw [no] at yes
  contradiction

theorem bt {A : Type} {ops : Ops A} {s : A} {N : ℕ} (f bits : ℕ)
    (verified : tape ops twoBits f s N bits ≠ 0 := by decide +kernel) : Block ops s N := blockTape s N f bits verified
theorem bj {A : Type} {ops : Ops A} {s : A} {N M : ℕ} (child : Block ops s M)
    (step : ops.jump s (ops.floor s N) = M := by decide +kernel) : Block ops s N := blockJump step child
theorem bm {A : Type} {ops : Ops A} {s : A} {N L : ℕ}
    (ordinary : Block ops (ops.take s L false) (L+1)) (absent : Block ops s (L+1))
    (floor : ops.floor s N = L := by decide +kernel) (no : ops.mark s L = false := by decide +kernel) : Block ops s N :=
  blockSplit floor (skip no) (fun _ => ordinary) absent
theorem bo {A : Type} {ops : Ops A} {s : A} {N L : ℕ}
    (marked : Block ops (ops.take s L true) (L+1)) (absent : Block ops s (L+1))
    (floor : ops.floor s N = L := by decide +kernel) (no : ops.ordinary s L = false := by decide +kernel) : Block ops s N :=
  blockSplit floor (fun _ => marked) (skip no) absent


/-- A verified exclusion at a concrete prefix state and lower cutoff. -/
private structure Checked (state : OneCache.State) (cutoff : ℕ) : Type where
  exclusion : Block o state cutoff


private abbrev t0 : OneCache.State := ⟨523197480960,523652314185,[43,31,19,13],0,false⟩

private abbrev t1 : OneCache.State := ⟨11890851840,12177960795,[31,19,13,11],0,false⟩

private abbrev t2 : OneCache.State := ⟨371589120,392837445,[19,13,11],0,false⟩

private abbrev t3 : OneCache.State := ⟨18579456,20675655,[13,11,5],0,false⟩

private abbrev t4 : OneCache.State := ⟨5512425401713950720,5513624514174972195,[1117,61,37],0,false⟩

private abbrev t5 : OneCache.State := ⟨166091758721414875620311040,166098353531678624996744805,[6361,1663,61],0,false⟩

private abbrev t6 : OneCache.State := ⟨3503573915079785899062963732480,3503622189167911352268999126855,[16381,3181,1663,61],0,false⟩

private abbrev t7 : OneCache.State := ⟨213867288187021480836464640,213883290957079015461143955,[8191,3181,1663,61],0,false⟩

private abbrev t8 : OneCache.State := ⟨26106846702517270609920,26111987664153218833005,[3181,1663,61],0,false⟩

private abbrev t9 : OneCache.State := ⟨8204540132783554560,8208735512151279105,[1663,61,43,37],0,false⟩

private abbrev t10 : OneCache.State := ⟨4930613060567040,4936100728894335,[61,43,37,13],0,false⟩

private abbrev t11 : OneCache.State := ⟨3922302689681080320,3923087718743358165,[73,61,13],0,false⟩

private abbrev t12 : OneCache.State := ⟨5564196838849904640,5567434964374468185,[73,43,13],0,false⟩

private abbrev t13 : OneCache.State := ⟨5665548329539338240,5668937880771450285,[1117,73,61],2,true⟩

private abbrev t14 : OneCache.State := ⟨5837845863711375360,5841492838646319855,[73,61,43,13],0,false⟩

private abbrev t15 : OneCache.State := ⟨1147416058010371283742099033870607319040,1147417703122164515544177619513026252795,[15607,8191,1663,73],0,false⟩

private abbrev t16 : OneCache.State := ⟨397965785740267841860015044016329257008496640,397965819453145555478627522027938847482522215,[262111,131071,15607,5503,1663,73],2,true⟩

private abbrev t17 : OneCache.State := ⟨447766167913845492684885684977962450566512640,447766395842778856712452057139080288312654215,[131071,15607,8191,5503,1663,73],0,false⟩

private abbrev t18 : OneCache.State := ⟨727182751211645560873989154412452690714951680,727184068834760432708281229260226069984936295,[131071,15607,8191,5503,73],0,false⟩

private abbrev t19 : OneCache.State := ⟨758277623983440386754883993647033416448737280,758279062873165615917693621914987554991067495,[499423,131071,8191,5503,1663,73],2,true⟩

private abbrev t20 : OneCache.State := ⟨469459543216935479114483026643774775371559044382720,469459682601081819797887994531858033203806006859905,[524287,131071,15607,5503,1663,73],0,false⟩

private abbrev t21 : OneCache.State := ⟨535542665342332452306889195575562385675967245844480,535542936399399089887029801419945932138181971403385,[524287,131071,15607,8191,5503,1663],0,false⟩

private abbrev t22 : OneCache.State := ⟨875134348567386494359093200319945762329701606052562206720,875134423010710933480533840467930546454989301504177878805,[1048573,1048447,131071,15607,5503,1663,73],2,true⟩

private abbrev t23 : OneCache.State := ⟨834594743496774185092414269588932933993882745569280,834595610425512514131618724178412515347037642113785,[1048447,524287,131071,15607,5503,1663,73],2,true⟩

private abbrev t24 : OneCache.State := ⟨796028742957947542550907884405266578784911360,796030329072916908657870854872408920381323655,[524287,131071,15607,8191,5503,1663,73],2,true⟩

private abbrev t25 : OneCache.State := ⟨1518304334560294232465568322001011998720,1518310255781503086397089485095775635065,[131071,15607,8191,5503,1663,73],2,true⟩

private abbrev t26 : OneCache.State := ⟨1731815881607835608906038867282404311040,1731824264483387293341960229877499559545,[149503,15607,8191,5503,1663],2,true⟩

private abbrev t27 : OneCache.State := ⟨11583742786867479190563723159797760,11583876340162988658033352038939015,[15607,8191,5503,1663,73],2,true⟩

private abbrev t28 : OneCache.State := ⟨896398299265203185250586487134743429120,896399189511368781055840548262826204115,[16381,5503,1951,1663,73],0,false⟩

private abbrev t29 : OneCache.State := ⟨1204316367396585236434076523120725852160,1204321739914408722312370960802388866985,[16381,1951,1663,73],0,false⟩

private abbrev t30 : OneCache.State := ⟨238249122370390999124806546084609211781611520,238249179160917650933404746526813238486768685,[149503,131071,16381,5503,1951,1663],2,true⟩

private abbrev t31 : OneCache.State := ⟨386922158693320538617727818494829217961738240,386923245371218790884984731025268214449689815,[242797,131071,16381,5503,1951],2,true⟩

private abbrev t32 : OneCache.State := ⟨190603325285586841251803045241356799668677414748160,190603484416372827483925907942784205916441264636595,[249727,131071,16381,5503,73],0,false⟩

private abbrev t33 : OneCache.State := ⟨3933804158364379087382638817453383717007569073544387639556177920,3933804182614909360313312008775913749230588564656949308648825345,[1048573,131071,16381,5503,1663,73],0,false⟩

private abbrev t34 : OneCache.State := ⟨4129390121761575713473188454525889195295039909735089898541547520,4129390158095591265037782033429247871633018221262853488199392895,[249727,131071,16381,5503,1663,73],0,false⟩

private abbrev t35 : OneCache.State := ⟨4129401936075281373190862302284093514562831360706771608131338240,4129401972410026824198441922890114880640713928279259764501389305,[1048573,249727,131071,16381,5503,1663,73],0,false⟩

private abbrev t36 : OneCache.State := ⟨7339814791107767380017308525793808144754095108478475012239523840,7339815025784846801797796693364574477051623227990110753226586105,[33548287,1048573,249727,131071,5503,1663,73],2,true⟩

private abbrev t37 : OneCache.State := ⟨218783587141846623589773300079986440582425401513140551680,218783600658502975183138164203870512883463266782894481415,[1048573,249727,131071,16381,5503,1663,73],2,true⟩

private abbrev t38 : OneCache.State := ⟨208648685874193546273103567397233233498470686392320,208648897748180598950324073005761652153415419606355,[524287,249727,131071,16381,5503,1663,73],2,true⟩

private abbrev t39 : OneCache.State := ⟨397965785740267841860015044016329257008496640,397966948919543301570178305023320532749077165,[249727,131071,16381,5503,1663,73],2,true⟩

private abbrev t40 : OneCache.State := ⟨1593596976471472329334375977128432762880,1593608015631242523115955843874793405395,[131071,16381,5503,1951,1663,73],2,true⟩

private abbrev t41 : OneCache.State := ⟨12158180057307985911059387032535040,12158357040315878593403238274483245,[16381,5503,1951,1663,73],2,true⟩

private abbrev t42 : OneCache.State := ⟨742167016073006098831607070720,742223126812519296343522268145,[8191,5503,1951,1663,73],2,true⟩

private abbrev t43 : OneCache.State := ⟨90596559579224377298780160,90614470371446623897390095,[5503,1951,1663,73],2,true⟩

private abbrev t44 : OneCache.State := ⟨783536284274662489219701865464704532480,783540031167482738392389297137808026205,[12553,8191,1951,1663],0,false⟩

private abbrev t45 : OneCache.State := ⟨43669223157843443992621221596769877050490516831658311680,43669258468331759615490688130528371721399965281332428515,[262111,249727,131071,12553],0,false⟩

private abbrev t46 : OneCache.State := ⟨47797586987729266671468651925698825931971670413504675840,47797634256116789174060679501472437330045561162278949705,[524221,249727,131071,12553,1663],2,true⟩

private abbrev t47 : OneCache.State := ⟨50125617041862050853964755667975733395059774953376388365680640,50125618820889440565600336642608380010294463575943410658708855,[1048573,262111,249727,131071,12553,1663],2,true⟩

private abbrev t48 : OneCache.State := ⟨47803604744979420483403894878163804743451368194687631360,47803652030797512968196145278019155566941418075750005635,[524287,262111,249727,131071,12553,1663],2,true⟩

private abbrev t49 : OneCache.State := ⟨91178140153845635382468976742103204237845169438720,91178404253390820234329947677549043876619901076605,[262111,249727,131071,12553,1663],2,true⟩

private abbrev t50 : OneCache.State := ⟨347859465243276291747302591037812859532738560,347861799975547841312764239873752127444555555,[249727,131071,12553,8191,1663],2,true⟩

private abbrev t51 : OneCache.State := ⟨1392953394266066647501692205270585835520,1392968321309060859709860126753423247965,[131071,12553,8191,1951,1663],2,true⟩

private abbrev t52 : OneCache.State := ⟨10627391008499653987897431986012160,10627585974846158644626653697258915,[12553,8191,1951,1663],2,true⟩

private abbrev t53 : OneCache.State := ⟨846534252708272581479801815040,846617220970776598791257364555,[8191,6277,1951,1663],2,true⟩

private abbrev t54 : OneCache.State := ⟨103336700770052805356421120,103359445851639189206599605,[6277,1951,1663],2,true⟩

private abbrev t55 : OneCache.State := ⟨16460130737504429015040,16466376589396079210865,[1951,1663,73,43],2,true⟩

private abbrev t56 : OneCache.State := ⟨8432444025360875520,8439967498409061615,[1663,73,61,43],2,true⟩

private abbrev t57 : OneCache.State := ⟨5067574534471680,5075145819849105,[73,61,43,13],2,true⟩

private abbrev t58 : OneCache.State := ⟨68480736952320,69522545477385,[61,43,37,13],2,true⟩

private abbrev t59 : OneCache.State := ⟨79526017105920,80919684080235,[43,37,31,13],0,false⟩

private abbrev t60 : OneCache.State := ⟨4857087758607864299520,4857205996084231704915,[127,103,73,43],0,false⟩

private abbrev t61 : OneCache.State := ⟨109520748386095677686415360,109522062391958116864969005,[5503,103,73,31],0,false⟩

private abbrev t62 : OneCache.State := ⟨10999141380228492386127273000960,10999170541681912926839814706395,[18541,103,31],0,false⟩

private abbrev t63 : OneCache.State := ⟨3070180222878841722695177055051448320,3070181379629458682905212136396049895,[210943,131071,18541,5503,31],2,true⟩

private abbrev t64 : OneCache.State := ⟨3696139297446372559361184027440578560,3696143657472780144316054703165847015,[253951,131071,18541,5503,103],2,true⟩

private abbrev t65 : OneCache.State := ⟨14554479970413198397182081761280,14554554451342109872833951050265,[131071,18541,5503,103,31],2,true⟩

private abbrev t66 : OneCache.State := ⟨111041869891458117654282240,111043285328883657504970215,[18541,5503,103,31],2,true⟩

private abbrev t67 : OneCache.State := ⟨125905742239133613718241280,125908148830652129428131645,[5503,127,103,31],0,false⟩

private abbrev t68 : OneCache.State := ⟨8197576298568079151869282222080,8197652890178958199082645871315,[52321,5503,73,31],2,true⟩

private abbrev t69 : OneCache.State := ⟨156675515052331316690288640,156679973436649876705006515,[26161,5503,73,31],2,true⟩

private abbrev t70 : OneCache.State := ⟨5988667343946614046720,5989066680809215118115,[5503,127,103,73,31],2,true⟩

private abbrev t71 : OneCache.State := ⟨85754160594080044846940160,85754968768931733908742105,[12553,127,103,31],2,true⟩

private abbrev t72 : OneCache.State := ⟨90057579518269182034575360,90058771073116151367716655,[13183,6277,127,31],2,true⟩

private abbrev t73 : OneCache.State := ⟨6830823689189106647040,6831432228864154696785,[6277,127,103,31],2,true⟩

private abbrev t74 : OneCache.State := ⟨5902180104280933652345640714240,5902184733759602978714706046365,[9343,7873,103,43],0,false⟩

private abbrev t75 : OneCache.State := ⟨10492764629832770937503361269760,10492835124697938638804172639645,[131071,9343,7873,103,43],2,true⟩

private abbrev t76 : OneCache.State := ⟨80053441084539573192622080,80054589685727114608144995,[9343,7873,103,43],2,true⟩

private abbrev t77 : OneCache.State := ⟨8567363129766649528320,8568403048884417703965,[7873,103,73,43],2,true⟩

private abbrev t78 : OneCache.State := ⟨1559403944573602339638924738916515840,1559404157280922440502028245439613405,[63487,9343,8191,127,103,43],0,false⟩

private abbrev t79 : OneCache.State := ⟨2079078354813584564640666015435325440,2079080400546073816518993824756102805,[63487,9343,8191,103],0,false⟩

private abbrev t80 : OneCache.State := ⟨1937841479979563776402356451378766052065280,1937841846813864535103004891059408547948195,[699007,524287,63487,9343,8191,103],2,true⟩

private abbrev t81 : OneCache.State := ⟨2772273679241959714913643980296028160,2772278170052466620653305175855761885,[524287,63487,9343,8191,127,103,43],2,true⟩

private abbrev t82 : OneCache.State := ⟨5287692411884231023623741112320,5287711062933978184950809720355,[63487,9343,8191,127,103,43],2,true⟩

private abbrev t83 : OneCache.State := ⟨1295311341057105169216203613777428480,1295312603101443511743894576613337565,[210943,9343,8191,127,43,31],0,false⟩

private abbrev t84 : OneCache.State := ⟨6140546026704268285498538065920,6140581119550985392944513809955,[9343,8191,127,103,43,31],0,false⟩

private abbrev t85 : OneCache.State := ⟨8186894983357424098414920990720,8186969526883003664468469814005,[9343,8191,103,31],0,false⟩

private abbrev t86 : OneCache.State := ⟨1547221101256621071360495639393730560,1547228208223636982865890663008078665,[131071,9343,8191,103,43],0,false⟩

private abbrev t87 : OneCache.State := ⟨229936518648455119452798007094798864673857863680,229936616901167906026429233132856044820604049045,[253951,210943,131071,9343,8191],0,false⟩

private abbrev t88 : OneCache.State := ⟨297018295628058689089083738731872807599294382080,297018593153760082602931994723711168415425625495,[507901,210943,131071,9343,8191,127,43],2,true⟩

private abbrev t89 : OneCache.State := ⟨3595193092937845228378788067936368421783277488142174524538880,3595193164983531723251766634094932436876756460956940599611485,[11184127,1048447,524287,253951,210943,131071,9343],2,true⟩

private abbrev t90 : OneCache.State := ⟨4132614304542112200878816057914553415935182279984293378785280,4132614435409562085407099234444094409489195189673652379802685,[12855967,1048447,524287,253951,210943,131071,127],2,true⟩

private abbrev t91 : OneCache.State := ⟨135713736080431492410074135503739144934107222718642930356177936056320,135713737452261272752792178817904180784952111262813208906609258737155,[16777183,1048447,253951,210943,131071,9343],0,false⟩

private abbrev t92 : OneCache.State := ⟨136782348175553000224326687751800083083194681165246417996777762324480,136782349600650013416429072383761810925534022092794557492626863168515,[16777183,1048447,253951,210943,131071,9343,127],0,false⟩

private abbrev t93 : OneCache.State := ⟨163819942718907138707758814580464008708543420858924050415006651514880,163819945491750308623201201377463404925795087169684565502948736916915,[16777183,1048447,253951,131071,9343,127,43],0,false⟩

private abbrev t94 : OneCache.State := ⟨10650172997992751816185359032709994361739087429259423110896986664666954465280,10650173025926354627287667734943452842786757937545382697066111502901652795165,[32505727,16777183,1048447,131071,9343,127,43],0,false⟩

private abbrev t95 : OneCache.State := ⟨3414752112404254882239541551353302007606765165393912001561047858196262838892358533120,3414752114920299728778120760618482275546652331250302438054321196512924221421349372835,[290257567,67108351,32505727,16777183,1048447,9343,127],2,true⟩

private abbrev t96 : OneCache.State := ⟨11764558409048114405201457318602290527035509252919503554722293608538271907840,11764558458247876544690119174803398925846616537133388284944596109402805755005,[67108351,32505727,16777183,1048447,210943,9343,127,43],2,true⟩

private abbrev t97 : OneCache.State := ⟨175306918713308805515019312627469834560018837192120342259668269137920,175306922058744619498847754056770057214587444372361172828469531450755,[32505727,16777183,1048447,210943,131071,9343,127,43],2,true⟩

private abbrev t98 : OneCache.State := ⟨5393108522698178164630532582671885846088998135716890951024640,5393108791529093304046014847068950564144818061517626504045565,[16777183,1048447,253951,210943,131071,9343,127,43],2,true⟩

private abbrev t99 : OneCache.State := ⟨321454930857179498337178192876223199679338209303592960,321454966041026869889063905845751969454277160922523555,[1048447,524287,253951,210943,131071,9343,127,43],2,true⟩

private abbrev t100 : OneCache.State := ⟨3595625154737486382254588992060941106762546553430587411005440,3595625227203928104754245750918096565809403005144754170078615,[11184127,1048573,253951,210943,131071,9343,8191],2,true⟩

private abbrev t101 : OneCache.State := ⟨4133110952351419201452340668408633459705028598511562276208640,4133111083708294977792466634516334547422343587822437087279415,[12855967,1048573,253951,210943,131071,8191,127],2,true⟩

private abbrev t102 : OneCache.State := ⟨321493562550203858741118573755677787911810965810708480,321493597775126132308247729207482762473048008587952745,[1048573,253951,210943,131071,9343,8191,127,43],2,true⟩

private abbrev t103 : OneCache.State := ⟨306600738288574634447467297258636765656797675520,306601064279860469712883823260262053736886233565,[524287,253951,210943,131071,9343,8191,127,43],2,true⟩

private abbrev t104 : OneCache.State := ⟨584794498994015950102743715779565364183040,584796236183350854995229374865793074664995,[253951,210943,131071,9343,8191,127,43],2,true⟩

private abbrev t105 : OneCache.State := ⟨204363066867349813741088159300509711430508871680,204363095413683407455234737565671415225304927295,[338581,262111,210943,131071,9343],2,true⟩

private abbrev t106 : OneCache.State := ⟨237324851845954622409005604348979019725752238080,237324982349280061966652593317947284176763816245,[262111,210943,131071,9343,31],0,false⟩

private abbrev t107 : OneCache.State := ⟨316412613899545321543911717234914443016829665280,316412989036173115265152531776484312353098887095,[524221,210943,131071,9343,127,43,31],2,true⟩

private abbrev t108 : OneCache.State := ⟨1553508831009077026757232545865414698104769372259174989168640,1553508859841618249324620699869684071422016030298078507729015,[1048573,262111,210943,131071,9343,43,31],0,false⟩

private abbrev t109 : OneCache.State := ⟨1565544080664909066499926872498345656738047509120573232906240,1565544112291505971078367552854549152463793246572951285974165,[1048573,210943,131071,9343,127,43,31],0,false⟩

private abbrev t110 : OneCache.State := ⟨331823811850897153093309253733966325703836141753466880,331823888885793265887699282736837084140535326023511945,[1048573,262111,210943,131071,9343,127,43,31],2,true⟩

private abbrev t111 : OneCache.State := ⟨316452450519369308311391712682143869391989637120,316452825779219249291846426273456482419951043965,[524287,262111,210943,131071,9343,127,43,31],2,true⟩

private abbrev t112 : OneCache.State := ⟨603585148848284355757506776203429926666240,603587015850515555968098438972273740184195,[262111,210943,131071,9343,127,43,31],2,true⟩

private abbrev t113 : OneCache.State := ⟨652754015966953350554136784312542198497280,652756222646263190180439156717564814959435,[210943,131071,9343,8191,43],0,false⟩

private abbrev t114 : OneCache.State := ⟨679116192380147554958024960260140422922240,679118581179314844192376049596362689820195,[210943,131071,9343,8191,127,43,31],0,false⟩

private abbrev t115 : OneCache.State := ⟨2302775717434853634162139757826539520,2302791625878027080008463738539297245,[210943,131071,9343,8191,127,43,31],2,true⟩

private abbrev t116 : OneCache.State := ⟨214296683725495235482714290869704222233895895040,214296791984221665453550115020754479992237456765,[262111,253951,131071,9343,127,103,43],0,false⟩

private abbrev t117 : OneCache.State := ⟨285711472125226924065210630478382509184400752640,285711858618593748152313149645572646468350918965,[262111,253951,131071,9343,103],0,false⟩

private abbrev t118 : OneCache.State := ⟨10447811158304909751718607730441659043914498053885278258462720,10447811169117643658589934364158251737400549105405830972196645,[54001663,524221,507901,131071,9343,127,43],2,true⟩

private abbrev t119 : OneCache.State := ⟨11661961087834484224818719370991031530463155542569211962327040,11661961122387341642919573520951658230663600792482563152756005,[524221,507901,131071,9343,43],0,false⟩

private abbrev t120 : OneCache.State := ⟨3130459958770797940390327022950738931157680660725942642921814957752320,3130459960348860690993890582851034760177009626518694327639699784439515,[67108351,524221,507901,9343,43],0,false⟩

private abbrev t121 : OneCache.State := ⟨3155109249784741231259542196359799867623489169865516994440884366868480,3155109251477462654354141786822023789317183881023816598696968899227355,[67108351,524221,507901,9343,127,43],0,false⟩

private abbrev t122 : OneCache.State := ⟨3974944137100706219479220973650163182740865603297400927597246850007040,3974944142606972615867912143708252210514435892784258735954489230552795,[306151423,67108351,524221,507901,127,103,43],2,true⟩

private abbrev t123 : OneCache.State := ⟨12983588595363535593024780357220102895032967748983590968360960,12983588655758012321464571940625120695631834096633477793616165,[67108351,524221,507901,9343,127,103,43],2,true⟩

private abbrev t124 : OneCache.State := ⟨193472022608505355533462963853144581691306735545876480,193472026391439901741358120103787391462380503085725915,[524221,507901,131071,9343,127,103,43],2,true⟩

private abbrev t125 : OneCache.State := ⟨10449126546702283620124766625166048996066255051629662180474880,10449126560025603783196668805678210771118520030341987259037815,[54001663,524287,507901,262111,131071,9343,127,43],2,true⟩

private abbrev t126 : OneCache.State := ⟨11663429338750693533010359621645306643070048363293656125276160,11663429376108725495432984261559880353476734561736949850671735,[524287,507901,262111,131071,9343,43],0,false⟩

private abbrev t127 : OneCache.State := ⟨2671001831206142378703817205867193444951883656075344531804647241809920,2671001831286761629786113621453971277682630883861556388912422136930185,[205695487,67108351,524287,507901,262111,127,103],2,true⟩

private abbrev t128 : OneCache.State := ⟨3130854086368035127429531332543840229404332664883738218487954569953280,3130854088698131370355468231931228358476527735551621726247585046925705,[67108351,524287,507901,262111,9343,43],0,false⟩

private abbrev t129 : OneCache.State := ⟨3155506480748885797724252051697728735147673866969436944617780983889920,3155506483199575107947544899932582606247629120982054769040228707490185,[67108351,524287,507901,262111,9343,127,43],0,false⟩

private abbrev t130 : OneCache.State := ⟨3975444585981235168303355841290706522719082650902838372918544731996160,3975444592442847295044532847956049884865318350314429715515729616361865,[306151423,67108351,524287,507901,262111,127,103,43],2,true⟩

private abbrev t131 : OneCache.State := ⟨12985223240317951839098275242027639638609300249091241767075840,12985223303838268604240761108453348214113374708418159844763255,[67108351,524287,507901,262111,9343,127,103,43],2,true⟩

private abbrev t132 : OneCache.State := ⟨193496380902304855274918317797874691344071454013521920,193496384732181373436530441769510149550737354705946505,[524287,507901,262111,131071,9343,127,103,43],2,true⟩

private abbrev t133 : OneCache.State := ⟨369065057568177900838696132274388678253310115840,369065768810177199580631298829668005406842730615,[507901,262111,131071,9343,127,103,43],2,true⟩

private abbrev t134 : OneCache.State := ⟨2567514762159240298573430284236673027922544757350204608348160,2567514770640345176617815706559255288863851097262743353032535,[12855967,524287,524221,253951,131071,127,103],2,true⟩

private abbrev t135 : OneCache.State := ⟨3009550196109961205735435547397995055662050401998085753405440,3009550240434891487649571053101346470186506300330696889625655,[524287,524221,253951,131071,9343,43],0,false⟩

private abbrev t136 : OneCache.State := ⟨180939912703096598644412611299418965888541873964913920520194485125120,180939913239658603825031892592774112800986484938799677990894133981545,[54001663,16777183,524221,253951,131071,9343,127,43],2,true⟩

private abbrev t137 : OneCache.State := ⟨201967109589491613525941029995347537119729845646383409330646773923840,201967110577788536964807772173462798960671344442074090825269389664105,[16777183,524221,253951,131071,9343,43],0,false⟩

private abbrev t138 : OneCache.State := ⟨45266659025897451197399060675986381202691072228454843533499689938815958384640,45266659098990953637852890977481923556408825854121299908053562234040181279895,[67108351,16777183,524221,253951,9343,103],0,false⟩

private abbrev t139 : OneCache.State := ⟨46251793009510048833912885377924405028077721766235083457293044958263068590080,46251793089087790335158511037196648166783685534562696927004400208045342242455,[205695487,67108351,16777183,524221,253951,127,103],2,true⟩

private abbrev t140 : OneCache.State := ⟨54214719531016714806187247088681363533455586506172661441284512368581903646720,54214719663007143361048171276800289294024297842274524391042335249299866993815,[67108351,16777183,524221,253951,9343,43],0,false⟩

private abbrev t141 : OneCache.State := ⟨54641607086379051143243839585442634112459173801496855625861555773058926510080,54641607221179291365443314338787223833614104982052098324227996954057508322455,[67108351,16777183,524221,253951,9343,127,43],0,false⟩

private abbrev t142 : OneCache.State := ⟨65781869885813516463506505549163485927512134244462644033692202433461427896320,65781870093939952302956613893928057416222621766283968557550662570872969864215,[67108351,16777183,524221,9343,127,103,43],0,false⟩

private abbrev t143 : OneCache.State := ⟨68839877967642863380707550329933998181324981233466170727133834356484567203840,68839878195897379036976271067137995920596773518861331881919821852749630700695,[306151423,67108351,16777183,524221,253951,127,103,43],2,true⟩

private abbrev t144 : OneCache.State := ⟨224855651717115199113715539438202966455334799401312504517809573724160,224855653197134997595540397233881208909477365123536701254920581743465,[67108351,16777183,524221,253951,9343,127,103,43],2,true⟩

private abbrev t145 : OneCache.State := ⟨3350635874907421346209120728194949064690707937535293736878080,3350635946890350466151975589951259701038956613962049242648215,[16777183,524221,253951,131071,9343,127,103,43],2,true⟩

private abbrev t146 : OneCache.State := ⟨3769472548969161715065314273264180948854600855159134392156160,3769472654914772250906094608360747314356620442716577716164535,[524287,524221,253951,131071,9343,127,103,43],0,false⟩

private abbrev t147 : OneCache.State := ⟨4044083076022760370206991516816055856045880227684927731138560,4044083204236024197551028354132893992027275052809946605901635,[524287,524221,253951,131071,9343],0,false⟩

private abbrev t148 : OneCache.State := ⟨5025656638164207062004804991771409219163812321783211161026560,5025656845971432549840584045755942170296318661737743115166135,[524287,524221,253951,131071,9343,103],0,false⟩

private abbrev t149 : OneCache.State := ⟨5065228737677311054619016054698743150023369899120086839459840,5065228948693363973176981881512713876380865931640973966563255,[524287,524221,253951,131071,9343,127,103],0,false⟩

private abbrev t150 : OneCache.State := ⟨216126685395179145830615889394657272485535665896936708896435984138240,216126689779762546717121265710863359477463260599873715887823930752055,[33292033,32505727,524287,524221,9343,103,43],2,true⟩

private abbrev t151 : OneCache.State := ⟨6491843826519555573883406745128797852529396849016095228559360,6491844153217153987475660189056743980683404362835808671937335,[32505727,524287,524221,131071,9343,127,103,43],2,true⟩

private abbrev t152 : OneCache.State := ⟨199713842019460557040390135090307709845150886914949120,199713858213881941095354064502441184615972575012268105,[524287,524221,253951,131071,9343,127,103,43],2,true⟩

private abbrev t153 : OneCache.State := ⟨215950343335984083772433571365960167701214179234938880,215950391815723115599487052055731754576836023919685065,[566911,524221,253951,131071,9343,127],2,true⟩

private abbrev t154 : OneCache.State := ⟨716472014928713784489607132539677068094596840246895475425280,716472148335667724262851132272546668051060400938587061486615,[699007,524221,253951,131071,103],0,false⟩

private abbrev t155 : OneCache.State := ⟨266268869938543481933000617121135352408293211289681920,266269018473681350098782076545208836257349775488616905,[699007,524221,253951,131071,9343,103],2,true⟩

private abbrev t156 : OneCache.State := ⟨380923923529549707489757795506110591593076490240,380924680974126654094711607387635368826563647415,[524221,253951,131071,9343,127,103,43],2,true⟩

private abbrev t157 : OneCache.State := ⟨1011148057388768970481534144107103618626546793539986585026560,1011148068651530414806436107872620264656648940261802815455485,[566911,524287,262111,253951,131071,9343],0,false⟩

private abbrev t158 : OneCache.State := ⟨1018981562462427809815934870378848719633607616424548719656960,1018981575485651884970123447530088531601538434472656115555335,[566911,524287,253951,131071,9343,127],0,false⟩

private abbrev t159 : OneCache.State := ⟨28525832448108660714055370913532302425730646902618790252393455943680,28525833593480426319306329668057794710411525727079399467500662646505,[16252861,566911,524287,262111,131071,9343,127],2,true⟩

private abbrev t160 : OneCache.State := ⟨1755126724641399201817831894070859792308003778203419819376640,1755126903102193904156709988971036835324656116057314430210205,[8126431,566911,524287,262111,131071,9343,127],2,true⟩

private abbrev t161 : OneCache.State := ⟨215977531669667475445291598338712462284555359375851520,215977580207374418629372474702736888472277204600311555,[566911,524287,262111,253951,131071,9343,127],2,true⟩

private abbrev t162 : OneCache.State := ⟨716562219370696942597768014896288615657450446908684364677120,716562352966520273225600331893946779988757231066456694229405,[699007,524287,262111,253951,131071,103],0,false⟩

private abbrev t163 : OneCache.State := ⟨5269742729766566270592254360611763022120160358627578160695297966080,5269743297339712596695005571786279795626475997058139431951216459545,[4194271,699007,524287,253951,9343,103],0,false⟩

private abbrev t164 : OneCache.State := ⟨8482059969920213614719050355344779417408007345669093227905039728640,8482061564337943132263061739346228579889078579653094492825492390755,[4194271,699007,524287,262111,253951,9343],0,false⟩

private abbrev t165 : OneCache.State := ⟨8598945995981397113967023379989830088633139391339663414530901278720,8598947627762741037776553787576927032654673695576258533683261249035,[7698631,4194271,699007,524287,262111,253951],2,true⟩

private abbrev t166 : OneCache.State := ⟨147523570289823187291152727974513160769818589751297779281017711324970352640,147523590216659584677492309541584890857379085363999366355852443286154502135,[16252861,4194271,699007,524287,262111,9343,103],2,true⟩

private abbrev t167 : OneCache.State := ⟨9076774926768170879144407180379256328505009748516770725120148766720,9076776711291604885902384173567034804357158125206347753534128132035,[8126431,4194271,699007,524287,262111,9343,103],2,true⟩

private abbrev t168 : OneCache.State := ⟨1116944672245847978441757364164156708442894710558923119656960,1116945029286731762799977526858596941801038872440601261923485,[4194271,699007,524287,262111,253951,9343,103],2,true⟩

private abbrev t169 : OneCache.State := ⟨266302393417939508558757601835111482622704180977991680,266302542035727248620791915176343384059122281903244035,[699007,524287,262111,253951,131071,9343,103],2,true⟩

private abbrev t170 : OneCache.State := ⟨380971882178658196413714294879474172860259368960,380972639810083802623996490988421266252158107005,[524287,262111,253951,131071,9343,127,103,43],2,true⟩

private abbrev t171 : OneCache.State := ⟨726646198613468544795445050963352533073920,726649029653765595225509102816627660522115,[262111,253951,131071,9343,127,103,43],2,true⟩

private abbrev t172 : OneCache.State := ⟨415248879324664575037165615314462954313576611840,415249855769418941233002647615537772709033182615,[507901,131071,9343,8191,127,103,43],0,false⟩

private abbrev t173 : OneCache.State := ⟨243004386749805329471835840592061293177202074472939520,243004544473665726247303111609428213681408802705275555,[566911,524287,253951,131071,9343,8191,127],0,false⟩

private abbrev t174 : OneCache.State := ⟨299626768128400746047797589856230914888394790854983680,299627062482300851997842000131892990894162439876112035,[699007,524287,253951,131071,9343,8191,103],0,false⟩

private abbrev t175 : OneCache.State := ⟨344415956523578761112767332926521338312287466899374080,344416358953975121390358113123295793181594516153824485,[803497,524287,253951,131071,8191,127,103],0,false⟩

private abbrev t176 : OneCache.State := ⟨988145554595651091641776542763909054312043620496732126259424788480,988145582893649081397090568960191840341759712376430528159407977915,[2096893,1048573,253951,131071,9343,127,103,43],0,false⟩

private abbrev t177 : OneCache.State := ⟨471242492274598092055095080039290996260203720596621539409920,471242730503487341222032106054143840597378937492962458341655,[1048573,1048447,253951,131071,9343,127,103,43],0,false⟩

private abbrev t178 : OneCache.State := ⟨449412718868289784083045240525981949066259244074926080,449413374656306562558860571513994581776737468438499235,[1048447,524287,253951,131071,9343,127,103,43],0,false⟩

private abbrev t179 : OneCache.State := ⟨428645692364609197674129036944113536452221992960,428646726688432092951632816455189992223486231005,[524287,253951,131071,9343,8191,127,103,43],0,false⟩

private abbrev t180 : OneCache.State := ⟨817576775292604823444612573517062256721920,817580307519416069732098672015880600174115,[253951,131071,9343,8191,127,103,43],0,false⟩

private abbrev t181 : OneCache.State := ⟨1090035832488504624226325503900555904286720,1090041465709541942735379856799495810814315,[253951,131071,9343,8191,103],0,false⟩

private abbrev t182 : OneCache.State := ⟨418505906979029766335057125882938350854788167415889920,418506773713829921660200866327604596495217921009430505,[566911,524287,507901,131071,9343,8191,127],2,true⟩

private abbrev t183 : OneCache.State := ⟨435366857030185924368566215045218055524160771530424320,435367788426234294499533650110107474343682278405662705,[524287,507901,131071,9343,127,103,43],0,false⟩

private abbrev t184 : OneCache.State := ⟨516021846469289129364584999875079325811243662736097280,516023087174853040512412048750262221375723514468830185,[699007,524287,507901,131071,9343,8191,103],2,true⟩

private abbrev t185 : OneCache.State := ⟨738220229910514800066072205003489696557469532160,738223060963413872124902967710283618584253826455,[524287,507901,131071,9343,8191,127,103,43],2,true⟩

private abbrev t186 : OneCache.State := ⟨1408043346234349823124069604880313294520320,1408051431684199440621077706886273393359465,[507901,131071,9343,8191,127,103,43],2,true⟩

private abbrev t187 : OneCache.State := ⟨2772273679241959714913643980296028160,2772295056879587637396023451196735965,[253951,131071,9343,8191,127,103,43],2,true⟩

private abbrev t188 : OneCache.State := ⟨811090434585150924512884466065539009085440,811093927146360348726362514074406978253995,[262111,131071,9343,103,43],0,false⟩

private abbrev t189 : OneCache.State := ⟨285711472125226924065210630478382509184400752640,285711897676361800941632249897980604881460401215,[338581,262111,131071,9343,103],0,false⟩

private abbrev t190 : OneCache.State := ⟨344883725370718894604993311868430232657676206080,344884413821277913203186018796253679789673698045,[408703,262111,131071,9343,127,43],0,false⟩

private abbrev t191 : OneCache.State := ⟨843847198389834439117291026925183586795520,843850947561622775470662116001726632272515,[262111,131071,9343,127,103,43,31],0,false⟩

private abbrev t192 : OneCache.State := ⟨968802463532263604279278667800504927518720,968807191581059373647074032158788939312065,[338581,262111,131071,9343,103],2,true⟩

private abbrev t193 : OneCache.State := ⟨1125060925392306121098517162607037980344320,1125066877541705872992479453302301020544715,[262111,131071,9343,103,31],0,false⟩

private abbrev t194 : OneCache.State := ⟨1169446225893550939280169378894145482915840,1169452525749388504339227830756579713166595,[408703,262111,131071,9343,127,43],2,true⟩

private abbrev t195 : OneCache.State := ⟨2861352533602682966841942772505640960,2861374948922294439578930985964330365,[262111,131071,9343,127,103,43,31],2,true⟩

private abbrev t196 : OneCache.State := ⟨10916526269696476951997401006080,10916653436606225757709256711715,[131071,9343,8191,127,103,43,31],2,true⟩

private abbrev t197 : OneCache.State := ⟨11804360208561867304691281428480,11804504491639164901968327570615,[9343,8191,103,43],0,false⟩

private abbrev t198 : OneCache.State := ⟨1169446225893550939280169378894145482915840,1169454160434072189528229483832792063793795,[262111,253951,210943,9343,127,43],2,true⟩

private abbrev t199 : OneCache.State := ⟨4461627952530028916189145780788920320,4461675246113563297718254799809210845,[253951,210943,9343,8191,127,43],2,true⟩

private abbrev t200 : OneCache.State := ⟨17568784465292767594620817244160,17569039878218881980060148610595,[210943,9343,8191,127,43,31],2,true⟩

private abbrev t201 : OneCache.State := ⟨21150769647536924094494964449280,21151094116010312253633705786915,[253951,9343,8191,127,103,43],2,true⟩

private abbrev t202 : OneCache.State := ⟨83286485822269263854960640,83288091466504610155635165,[9343,8191,127,103,43,31],2,true⟩

private abbrev t203 : OneCache.State := ⟨519769588703396141160166503858831360,519772437237175167118430215507533885,[74167,10663,8191,103],0,false⟩

private abbrev t204 : OneCache.State := ⟨597810713444538135388939211589550080,597815041914095935937862562506763965,[85303,8191,127,103,73],0,false⟩

private abbrev t205 : OneCache.State := ⟨7008003299312319884049273323520,7008136195844178234503623114155,[10663,8191,127,103,73],0,false⟩

private abbrev t206 : OneCache.State := ⟨7049826235668892973635070853120,7049960492589894707751979810755,[74167,10663,8191,103],2,true⟩

private abbrev t207 : OneCache.State := ⟨158889054049443963365667498470193946951680,158890084565696219785049435516638923200835,[149503,131071,85303,8191,127,103],2,true⟩

private abbrev t208 : OneCache.State := ⟨1062774601679178907358114153936977920,1062788603343720325244640144456224445,[131071,85303,8191,127,103,73],2,true⟩

private abbrev t209 : OneCache.State := ⟨8108326734002524622788346511360,8108495421136027994328571113795,[85303,8191,127,103,73],2,true⟩

private abbrev t210 : OneCache.State := ⟨95052128083120658149539840,95055219876628348291719765,[10663,8191,127,103,73],2,true⟩

private abbrev t211 : OneCache.State := ⟨2470610315431795442993552424960,2470617446728781246458009843395,[13183,8191,127,43,31],0,false⟩

private abbrev t212 : OneCache.State := ⟨2819626327457691203347949813760,2819651067847769036116017227445,[13183,8191,127,73],0,false⟩

private abbrev t213 : OneCache.State := ⟨2910582015440197371197883678720,2910611344866656763117800969955,[13183,8191,127,73,31],0,false⟩

private abbrev t214 : OneCache.State := ⟨1537635653345929302644923637000714395282485718988881920,1537635654936180131571417103335754237190096038613969595,[1048447,524287,131071,13183,127,31],0,false⟩

private abbrev t215 : OneCache.State := ⟨1727807071134947856084583440298668282720883514938490880,1727807099217824024554052240554302386730447420223101285,[8126401,1048447,524287,25111,13183,127],2,true⟩

private abbrev t216 : OneCache.State := ⟨2847769961253746721876578651825575632936588405972664320,2847770145357741032435291251831009287357759163473048195,[13393927,1048447,524287,131071,25111,31],2,true⟩

private abbrev t217 : OneCache.State := ⟨212616490192701254021716306958315412247743037440,212616519812131351203817315999333824005294277285,[1048447,524287,131071,25111,13183,127,31],2,true⟩

private abbrev t218 : OneCache.State := ⟨202791640780182950438854675633236376289280,202791862451923035884329218357564878344155,[524287,131071,25111,13183,8191,127,31],2,true⟩

private abbrev t219 : OneCache.State := ⟨386794358787885571363171912447426560,386795519347080961161213645117206565,[131071,25111,13183,8191,127,31],2,true⟩

private abbrev t220 : OneCache.State := ⟨2951006765654644556908965396480,2951038134652829086229704855515,[25111,13183,8191,127,31],2,true⟩

private abbrev t221 : OneCache.State := ⟨6639765222722950253045172142080,6639982702641053570190934412865,[13183,8191,127,31],0,false⟩

private abbrev t222 : OneCache.State := ⟨7460716690740764321003360747520,7460975590566053131992563902755,[63487,13183,8191,127,73,43],2,true⟩

private abbrev t223 : OneCache.State := ⟨117513808762927865439191040,117519737750500939278790365,[13183,8191,127,73,43,31],2,true⟩

private abbrev t224 : OneCache.State := ⟨132203034858293848619089920,132210819280716030527477805,[8191,127,73,43,31],0,false⟩

private abbrev t225 : OneCache.State := ⟨2670390921021052118115507240960,2670419168637738776700378721785,[16381,103,73,43,31],0,false⟩

private abbrev t226 : OneCache.State := ⟨104656830269051732195210898847166323752960,104656862382638173251336897571919723326155,[131071,18541,16381,103,43,31],0,false⟩

private abbrev t227 : OneCache.State := ⟨118435198365386240639123857148761646039040,118435281427259464809320175188310279045885,[131071,16381,103,43,31],0,false⟩

private abbrev t228 : OneCache.State := ⟨145038740906719696570880381952691871416320,145038922340541279648236735992676796330315,[408703,131071,18541,16381,43],2,true⟩

private abbrev t229 : OneCache.State := ⟨163168583520059658642240429696778355343360,163168831992620106803087858613244475478555,[131071,18541,16381,43],0,false⟩

private abbrev t230 : OneCache.State := ⟨105477711931535387737335824155101786544778772480,105477714716152378690786749423891843148888546485,[566911,524287,131071,18541,16381,31],2,true⟩

private abbrev t231 : OneCache.State := ⟨1181178198944844987472106448377893560843565696750132207288320,1181178226485703902141764469789604557205571324980892714249055,[2373247,1048573,131071,16381,31],0,false⟩

private abbrev t232 : OneCache.State := ⟨1264000834253814700725274645944844026274883679801651725598720,1264000896191224500100811528397573135186520192436492150541855,[2729983,2373247,1048573,131071,16381,103],2,true⟩

private abbrev t233 : OneCache.State := ⟨1422000938535541538315933976687949529559244139776858191298560,1422001066090986871591916686357390114719407262659481844392735,[2373247,1048573,131071,16381,103],0,false⟩

private abbrev t234 : OneCache.State := ⟨1941975962894806670090520361949510635876257487754152913141760,1941976306397828622105826618709207153045239195280995657755135,[4194271,2373247,1048573,16381,103,43,31],2,true⟩

private abbrev t235 : OneCache.State := ⟨13499037845506633396734701449490984628711549907972037487698934497280,13499038410045701730616303159060037849490789273797753146455310602915,[4746493,1048573,131071,16381,103],0,false⟩

private abbrev t236 : OneCache.State := ⟨2197658438943497820538256544847635188209739594399256957419520,2197658888632410440342302942493921062201072969230380898746205,[4746493,1048573,131071,16381,103,43,31],2,true⟩

private abbrev t237 : OneCache.State := ⟨463006682183417448866101283357281224459514663749550080,463006874471828029735280962701076576369347425400265185,[2373247,1048573,131071,16381,103,43,31],2,true⟩

private abbrev t238 : OneCache.State := ⟨497705338399040044475801285149252653259821854584995840,497705559718690849347650906032791596157320045061004065,[1048573,131071,18541,16381,31],0,false⟩

private abbrev t239 : OneCache.State := ⟨195094099808961157395308574307144143578553384960,195094263037866698972033236616785600643063037855,[1048573,131071,18541,16381,103,43,31],2,true⟩

private abbrev t240 : OneCache.State := ⟨186056587144980857235930486839406797783040,186056920250537348350599563994863114578635,[524287,131071,18541,16381,103,43,31],2,true⟩

private abbrev t241 : OneCache.State := ⟨354874777116739000770436261824430080,354876089337590572244971864636855605,[131071,18541,16381,103,43,31],2,true⟩

private abbrev t242 : OneCache.State := ⟨73665466584004747327743287754536106876091760640,73665516666706734748157869446355371956741773215,[507901,210943,18541,16381,43],2,true⟩

private abbrev t243 : OneCache.State := ⟨145038740906719696570880381952691871416320,145039125078916432037262910382841089024715,[253951,210943,18541,16381,43],2,true⟩

private abbrev t244 : OneCache.State := ⟨571126594422251829364920858873692160,571130356166805533497654706549062965,[210943,18541,16381,43,31],2,true⟩

private abbrev t245 : OneCache.State := ⟨2707479683813011175311555952640,2707510351928272251260552407755,[18541,16381,103,43,31],2,true⟩

private abbrev t246 : OneCache.State := ⟨3069898224165933931061921710080,3069952544554666282198942520265,[16381,127,103,43,31],0,false⟩

private abbrev t247 : OneCache.State := ⟨3503573915079785899062963732480,3503656538148699429615146643615,[16381,127,103,73],0,false⟩

private abbrev t248 : OneCache.State := ⟨3616592428469456411935962562560,3616682427388356552881187718185,[16381,127,103,73,31],0,false⟩

private abbrev t249 : OneCache.State := ⟨184155178622351276585806910592122880,184156196267428352392265616753182205,[50221,16381,127,103,31],2,true⟩

private abbrev t250 : OneCache.State := ⟨115695886538164583451438428997626568577080236137512960,115695887881818794622686846075693679233971824748956465,[524287,131071,63487,16381,127,103],0,false⟩

private abbrev t251 : OneCache.State := ⟨121487361564187954937976524065525760035062389648916480,121487363775918492914192684151135439820208673466368785,[524287,131071,63487,25111,16381,127],0,false⟩

private abbrev t252 : OneCache.State := ⟨241076483103935473080047164942527680069576929459568640,241076503240717036155501779685078429300211573473651345,[524287,131071,63487,25111,16381],0,false⟩

private abbrev t253 : OneCache.State := ⟨268398750726484165699867254385544364176707267571220480,268398774958563318973141493635790194901559302006932785,[16777183,131071,63487,25111,16381,127,103],2,true⟩

private abbrev t254 : OneCache.State := ⟨15997842708674123482216518242009169368155422720,15997845106569041952581759025683286336064838895,[524287,131071,63487,25111,16381,127,103],2,true⟩

private abbrev t255 : OneCache.State := ⟨30513463418339011158402477726000155197440,30513526191893069926551219133190955213585,[131071,63487,25111,16381,127,103],2,true⟩

private abbrev t256 : OneCache.State := ⟨232799250933372582690448591049195520,232801505992119308821564031198289135,[63487,25111,16381,127,103],2,true⟩

private abbrev t257 : OneCache.State := ⟨3666822878864865528768406487040,3666916155939315274332761529105,[25111,16381,127,103,31],2,true⟩

private abbrev t258 : OneCache.State := ⟨94736563860199262647125177236536256943441838080,94736565519469066096903126139323152426747897735,[131071,52321,16381,31],0,false⟩

private abbrev t259 : OneCache.State := ⟨109882979024814852168253726466054685974247505920,109882985137941515695473077072653990817271719655,[4194271,52321,16381,73,43,31],2,true⟩

private abbrev t260 : OneCache.State := ⟨160922382447461761208815369552472546040914903040,160922403568905217694174421112733404779383902215,[131071,52321,16381,73],0,false⟩

private abbrev t261 : OneCache.State := ⟨168420557973687578039333648420508901232785489920,168420581299996023539616920761137180645042011655,[6428671,131071,52321,16381,31],2,true⟩

private abbrev t262 : OneCache.State := ⟨26198343604042573340082313799881048719360,26198351307758014609803009169568201677305,[131071,52321,16381,73,43,31],2,true⟩

private abbrev t263 : OneCache.State := ⟨29882485673361060216031389177989321195520,29882522568407553602317669659024153743865,[149503,52321,16381,43,31],2,true⟩

private abbrev t264 : OneCache.State := ⟨45173913889026290248453701608913544151040,45174071945834437884182990084660989513185,[52321,16381,31],0,false⟩

private abbrev t265 : OneCache.State := ⟨50759290732832485846409482987269531893760,50759493045421607893234079099274548787705,[253951,52321,16381,73,43],2,true⟩

private abbrev t266 : OneCache.State := ⟨199877499420490824433001051329658880,199879083151559190132088785235240455,[52321,16381,73,43,31],2,true⟩

private abbrev t267 : OneCache.State := ⟨215845695352940876918187863656366080,215847710807252265852203674520294355,[26161,16381,31],0,false⟩

private abbrev t268 : OneCache.State := ⟨242533211329997352196062282535403520,242535948319853181397831094746463385,[63487,26161,16381,73,43],2,true⟩

private abbrev t269 : OneCache.State := ⟨281651471221932409001878779718533120,281655265830450572635624507731858585,[26161,16381,73,43,31],0,false⟩

private abbrev t270 : OneCache.State := ⟨3820142567571782891193017303040,3820245850644276488065762986855,[26161,16381,73,43,31],2,true⟩

private abbrev t271 : OneCache.State := ⟨146018751149445107071057920,146028280671391632126668055,[16381,127,103,73,43,31],2,true⟩

private abbrev t272 : OneCache.State := ⟨205581119927088276535297080997969920,205583563954731840559023340062599535,[50221,8191,103,31],0,false⟩

private abbrev t273 : OneCache.State := ⟨4093447491678712049207460495360,4093577665811748881125890365835,[25111,8191,103,31],0,false⟩

private abbrev t274 : OneCache.State := ⟨163007625504886590044897280,163019300936312726738317485,[8191,103,73,43,31],0,false⟩

private abbrev t275 : OneCache.State := ⟨165271620303565570462187520,165283581706139567258442855,[18541,8191,103,43,31],2,true⟩

private abbrev t276 : OneCache.State := ⟨187394593100105843673661440,187409348913660111238565565,[8191,127,103,43,31],0,false⟩

private abbrev t277 : OneCache.State := ⟨213867288187021480836464640,213885387836438522044755915,[8191,127,103,73],0,false⟩

private abbrev t278 : OneCache.State := ⟨220766232967247980218286080,220785204040556532133641885,[8191,127,103,73,31],0,false⟩

private abbrev t279 : OneCache.State := ⟨2016890027582325862677837739920052791772446720,2016893263365293259624792312198959685474803055,[131071,52321,50221,8191,31],2,true⟩

private abbrev t280 : OneCache.State := ⟨15387649746569258595869733733520910581760,15387791833168994358971796295129812738705,[52321,50221,8191,31],2,true⟩

private abbrev t281 : OneCache.State := ⟨294095213229029062265772213094318080,294103549878041214024422245276845105,[50221,26161,8191,31],2,true⟩

private abbrev t282 : OneCache.State := ⟨19452254133849490058830346367603352535040,19452514687330000296052297472947699594635,[63487,52321,25111,8191],2,true⟩

private abbrev t283 : OneCache.State := ⟨197087558577564247226472308814420832446881314112242974720,197087597944270301657744690820574090377337518820230852885,[262111,253951,131071,52321,25111],0,false⟩

private abbrev t284 : OneCache.State := ⟨751921158045279297500581082950879137341599446466560,751924176948965520934812696989344553938360155889035,[253951,131071,52321,25111,8191],0,false⟩

private abbrev t285 : OneCache.State := ⟨2960879056062875257925045217012975433710305280,2960902603057146933600626486957501856414663285,[131071,52321,25111,8191,31],0,false⟩

private abbrev t286 : OneCache.State := ⟨22589714478018762648964273201087764234240,22590066475857717829272886351347756989835,[52321,25111,8191,31],0,false⟩

private abbrev t287 : OneCache.State := ⟨306392611735280526380266292332462080,306401541848409915353573132656255605,[52321,25111,8191,31],2,true⟩

private abbrev t288 : OneCache.State := ⟨5855904050595935292616228208640,5856186652556524442452803514005,[26161,25111,8191,31],2,true⟩

private abbrev t289 : OneCache.State := ⟨223832430647348646610206720,223851789020164536617591205,[25111,8191,127,103,31],2,true⟩

private abbrev t290 : OneCache.State := ⟨8913365349129844162560,8914491219790710709155,[8191,127,103,73,43,31],2,true⟩

private abbrev t291 : OneCache.State := ⟨10166807351351228497920,10168244593639923105315,[9343,127,103,43,31],2,true⟩

private abbrev t292 : OneCache.State := ⟨1088057293594951680,1088327581466330205,[127,103,73,43,31],2,true⟩

private abbrev t293 : OneCache.State := ⟨8500447606210560,8569508515482915,[103,73,43,31],2,true⟩

private abbrev t294 : OneCache.State := ⟨81735073136640,83199111800805,[73,43,31,13],2,true⟩

private abbrev t295 : OneCache.State := ⟨1104528015360,1139713860285,[43,37,31,13],2,true⟩

private abbrev t296 : OneCache.State := ⟨1683422461790225694720,1683964424034086999805,[1951,103,73,11],0,false⟩

private abbrev t297 : OneCache.State := ⟨862409048048271360,863128869315267555,[103,73,61,11],0,false⟩

private abbrev t298 : OneCache.State := ⟨861912300436595555696640,861912838056889434410595,[1663,487,127,73,11],0,false⟩

private abbrev t299 : OneCache.State := ⟨517976142089300213760,518287936293980417565,[487,127,73,13,11],0,false⟩

private abbrev t300 : OneCache.State := ⟨1061426520674795520,1064246275757659995,[127,73,61,13,11],0,false⟩

private abbrev t301 : OneCache.State := ⟨8292394692771840,8379891935099685,[73,61,13,11],0,false⟩

private abbrev t302 : OneCache.State := ⟨112059387740160,114793040206845,[61,37,13,11],0,false⟩

private abbrev t303 : OneCache.State := ⟨62430985833872983777049833541468160,62431059047453004490094667527267895,[15607,8191,823,127,73],0,false⟩

private abbrev t304 : OneCache.State := ⟨65526935541421528718325882436976640,65527210755194955247788860688420285,[16381,1951,823,127,73],0,false⟩

private abbrev t305 : OneCache.State := ⟨9721190179195350191357994102310809108480,9721225972481446986990102852758181434835,[131071,18541,8191,1951,823],0,false⟩

private abbrev t306 : OneCache.State := ⟨74166795190394212275375321215139840,74167634125637608525074981138147885,[18541,8191,1951,823],0,false⟩

private abbrev t307 : OneCache.State := ⟨3999935022672538683819184619520,4000196004834561702447277985985,[8191,1951,823,127,73],0,false⟩

private abbrev t308 : OneCache.State := ⟨488273318197331382302146560,488364791214083958301462335,[1951,823,127,73],0,false⟩

private abbrev t309 : OneCache.State := ⟨250140019568305011425280,250315115947762151871585,[823,127,73,61],0,false⟩

private abbrev t310 : OneCache.State := ⟨303567984912991518720,304149594104206745895,[127,103,73,61],0,false⟩

private abbrev t311 : OneCache.State := ⟨1533171640974704640,1543906569056887035,[127,103,73,61,11],2,true⟩

private abbrev t312 : OneCache.State := ⟨11977903445114880,12156744638243205,[103,73,61,11],2,true⟩

private abbrev t313 : OneCache.State := ⟨115172148510720,118026646973235,[73,61,13,11],2,true⟩

private abbrev t314 : OneCache.State := ⟨1556380385280,1616803383195,[61,37,13,11],2,true⟩

private abbrev t315 : OneCache.State := ⟨25102909440,26504973495,[37,31,13,11],2,true⟩

private abbrev t316 : OneCache.State := ⟨2807738173212193910706807106437120,2807795858968080241588479385998765,[5503,4831,823,487,127],0,false⟩

private abbrev t317 : OneCache.State := ⟨1319605164656304937676635559611081182024994652160,1319607673668137631516229087153982823786618144915,[154591,131071,15583,8191,823,127,43],0,false⟩

private abbrev t318 : OneCache.State := ⟨8536050796006940447608126938076234100244480,8536122243003393674380973582899281483311565,[131071,15583,8191,4831,823,127,43],0,false⟩

private abbrev t319 : OneCache.State := ⟨2638888160082957457155596159368741689933283983360,2638903242920472283986162631421272378524114934515,[262111,154591,15583,823,127,43],0,false⟩

private abbrev t320 : OneCache.State := ⟨10067788426638068677342495419396066147041280,10067884380741259557920738280428033842624365,[154591,15583,8191,823,127,43],0,false⟩

private abbrev t321 : OneCache.State := ⟨65124899261527560788025870804414627840,65125941230351440626690675915338110515,[15583,8191,4831,823,127,43],0,false⟩

private abbrev t322 : OneCache.State := ⟨4178959141525125820586875693301760,4179294181502370572206293776252205,[8191,4831,823,487,127,43],0,false⟩

private abbrev t323 : OneCache.State := ⟨510126848330703835520858849280,510230030704721105140555948755,[4831,823,487,127,43],0,false⟩

private abbrev t324 : OneCache.State := ⟨105572609339963542119383040,105615820886922191086846605,[823,487,151,127,43],0,false⟩

private abbrev t325 : OneCache.State := ⟨128122098713547988008960,128330280543040329388635,[487,151,127,103,43],0,false⟩

private abbrev t326 : OneCache.State := ⟨262545284249073745920,263511869698234762605,[151,127,103,61,43],0,false⟩

private abbrev t327 : OneCache.State := ⟨1727271606901800960,1745111719855859355,[127,103,61,43,19],0,false⟩

private abbrev t328 : OneCache.State := ⟨13494309428920320,13741037164219365,[103,61,43,19],0,false⟩

private abbrev t329 : OneCache.State := ⟨129752975278080,133408127807955,[61,43,19,13],0,false⟩

private abbrev t330 : OneCache.State := ⟨1802124656640,1878987715605,[61,43,19,13],2,true⟩

private abbrev t331 : OneCache.State := ⟨29066526720,30803077305,[43,31,19,13],2,true⟩

private abbrev t332 : OneCache.State := ⟨660602880,716350635,[31,19,13,11],2,true⟩

private abbrev t333 : OneCache.State := ⟨20643840,23108085,[19,13,11],2,true⟩

private abbrev t334 : OneCache.State := ⟨1032192,1216215,[13,11,5],2,true⟩

private abbrev t335 : OneCache.State := ⟨73728,93555,[11,7,5],2,true⟩

private abbrev t336 : OneCache.State := ⟨6144,8505,[7,5],3,true⟩

private abbrev t337 : OneCache.State := ⟨768,1215,[5],3,true⟩

private abbrev t338 : OneCache.State := ⟨128,243,[],4,true⟩

private def p0 : Checked t0 44 :=
  ⟨bt 22 0x109026424099999424190265664642502640999642426509099009966425090996666599⟩

private def p1 : Checked t1 44 :=
  ⟨bt 39 0x4066419040999966424026665090909990099990902405666665902424099999026402566402590199900996664999025909424026426599409926664242651002666659909599946642409259025901995909026409666424244990966659990659999⟩

private def p2 : Checked t1 43 :=
  ⟨bm (L:=43) p0.exclusion p1.exclusion⟩

private def p3 : Checked t1 32 :=
  ⟨bj p2.exclusion⟩

private def p4 : Checked t2 32 :=
  ⟨bt 13 0x4099424099964242641926499⟩

private def p5 : Checked t2 31 :=
  ⟨bm (L:=31) p3.exclusion p4.exclusion⟩

private def p6 : Checked t2 20 :=
  ⟨bj p5.exclusion⟩

private def p7 : Checked t3 20 :=
  ⟨bt 42 0x424099090990909999090909990909900096666409090099402664424095990099590966665966664099090256665999999⟩

private def p8 : Checked t3 19 :=
  ⟨bm (L:=19) p6.exclusion p7.exclusion⟩

private def p9 : Checked t3 18 :=
  ⟨bj p8.exclusion⟩

private def p10 : Checked t4 1118 :=
  ⟨bt 22 0x10065902642409099666419944919999⟩

private def p11 : Checked t5 6362 :=
  ⟨bt 11 0x11095026599⟩

private def p12 : Checked t6 16382 :=
  ⟨bt 19 0x4250640099666404159966659⟩

private def p13 : Checked t7 16382 :=
  ⟨bt 46 0x4164250240999909002666640259902409990909026664099066424190090199999664246666640906664099425990902599096665990242509090641094646666665991450425906664242650646666666402566416666665900659059090266599999⟩

private def p14 : Checked t7 16381 :=
  ⟨bm (L:=16381) p12.exclusion p13.exclusion⟩

private def p15 : Checked t7 8192 :=
  ⟨bj p14.exclusion⟩

private def p16 : Checked t8 8192 :=
  ⟨bt 2 0x4⟩

private def p17 : Checked t8 8191 :=
  ⟨bm (L:=8191) p15.exclusion p16.exclusion⟩

private def p18 : Checked t8 6362 :=
  ⟨bj p17.exclusion⟩

private def p19 : Checked t8 6361 :=
  ⟨bm (L:=6361) p11.exclusion p18.exclusion⟩

private def p20 : Checked t8 3182 :=
  ⟨bj p19.exclusion⟩

private def p21 : Checked t9 3182 :=
  ⟨bt 10 0x4240999026499⟩

private def p22 : Checked t9 3181 :=
  ⟨bm (L:=3181) p20.exclusion p21.exclusion⟩

private def p23 : Checked t9 1664 :=
  ⟨bj p22.exclusion⟩

private def p24 : Checked t10 1664 :=
  ⟨bt 30 0x1026426426409902666424090901999999009990909599900199900966425666424640199099940259045096666590906659901991910659999999⟩

private def p25 : Checked t10 1663 :=
  ⟨bm (L:=1663) p23.exclusion p24.exclusion⟩

private def p26 : Checked t10 1118 :=
  ⟨bj p25.exclusion⟩

private def p27 : Checked t10 1117 :=
  ⟨bm (L:=1117) p10.exclusion p26.exclusion⟩

private def p28 : Checked t10 72 :=
  ⟨bj p27.exclusion⟩

private def p29 : Checked t11 774 :=
  ⟨bt 31 0x4096442564065900999002666526664026590909941024266659096664519909499990250900996666590959⟩

private def p30 : Checked t12 1098 :=
  ⟨bt 13 0x424264099900999026665⟩

private def p31 : Checked t13 1118 :=
  ⟨bt 32 0x102426640266651095910264242666424264240999900999090910640909266666664241916641999990264026665240941999025999999⟩

private def p32 : Checked t14 1152 :=
  ⟨bt 22 0x102642640999026401999990099900999902466665090990924099940906659909099026651099666409066651999092424909026640999909099099664419002659996659⟩

private def p33 : Checked t15 99054 :=
  ⟨bt 10 0x40909906599⟩

private def p34 : Checked t16 262112 :=
  ⟨bt 17 0x1090664241199990264249991046664249990259190964240999599⟩

private def p35 : Checked t17 294912 :=
  ⟨bt 12 0x101964264199⟩

private def p36 : Checked t18 478944 :=
  ⟨bt 18 0x1025102650096599999⟩

private def p37 : Checked t19 499424 :=
  ⟨bt 25 0x4509066419909911099459916442596499905919919⟩

private def p38 : Checked t20 589752 :=
  ⟨bt 28 0x109099441990990642502659065099991190909026664424999902642499264240966499999096442642426659⟩

private def p39 : Checked t21 672768 :=
  ⟨bt 8 0x416459⟩

private def p40 : Checked t22 1048574 :=
  ⟨bt 18 0x10640999090666424199902591906564099090266656640964642564099599⟩

private def p41 : Checked t23 1048574 :=
  ⟨bt 33 0x41906644259909909250426641099990996450464664642426599904266410966651164465090996591425964426424266590644199964244990990990991249119924991264499191999905999⟩

private def p42 : Checked t23 1048573 :=
  ⟨bm (L:=1048573) p40.exclusion p41.exclusion⟩

private def p43 : Checked t23 1048448 :=
  ⟨bj p42.exclusion⟩

private def p44 : Checked t24 1048448 :=
  ⟨bt 14 0x449424264096642659⟩

private def p45 : Checked t24 1048447 :=
  ⟨bm (L:=1048447) p43.exclusion p44.exclusion⟩

private def p46 : Checked t24 672768 :=
  ⟨bj p45.exclusion⟩

private def p47 : Checked t24 672767 :=
  ⟨bo (L:=672767) p39.exclusion p46.exclusion⟩

private def p48 : Checked t24 589752 :=
  ⟨bj p47.exclusion⟩

private def p49 : Checked t24 589751 :=
  ⟨bo (L:=589751) p38.exclusion p48.exclusion⟩

private def p50 : Checked t24 524288 :=
  ⟨bj p49.exclusion⟩

private def p51 : Checked t25 524288 :=
  ⟨bt 13 0x409900666649⟩

private def p52 : Checked t25 524287 :=
  ⟨bm (L:=524287) p50.exclusion p51.exclusion⟩

private def p53 : Checked t25 499424 :=
  ⟨bj p52.exclusion⟩

private def p54 : Checked t25 499423 :=
  ⟨bm (L:=499423) p37.exclusion p53.exclusion⟩

private def p55 : Checked t25 478944 :=
  ⟨bj p54.exclusion⟩

private def p56 : Checked t25 478943 :=
  ⟨bo (L:=478943) p36.exclusion p55.exclusion⟩

private def p57 : Checked t25 294912 :=
  ⟨bj p56.exclusion⟩

private def p58 : Checked t25 294911 :=
  ⟨bo (L:=294911) p35.exclusion p57.exclusion⟩

private def p59 : Checked t25 262112 :=
  ⟨bj p58.exclusion⟩

private def p60 : Checked t25 262111 :=
  ⟨bm (L:=262111) p34.exclusion p59.exclusion⟩

private def p61 : Checked t25 131072 :=
  ⟨bj p60.exclusion⟩

private def p62 : Checked t26 149504 :=
  ⟨bt 27 0x1124190642426444992666449990199190641996644926409024666664242659⟩

private def p63 : Checked t27 149504 :=
  ⟨bt 27 0x10909909099909009999906409099990242664442492590199999909019990264999019904642426666402591026596642459999904990244266426664091099909990649119144666666409092664099025999026499904664646464999⟩

private def p64 : Checked t27 149503 :=
  ⟨bm (L:=149503) p62.exclusion p63.exclusion⟩

private def p65 : Checked t27 131072 :=
  ⟨bj p64.exclusion⟩

private def p66 : Checked t27 131071 :=
  ⟨bm (L:=131071) p61.exclusion p65.exclusion⟩

private def p67 : Checked t27 99054 :=
  ⟨bj p66.exclusion⟩

private def p68 : Checked t27 99053 :=
  ⟨bo (L:=99053) p33.exclusion p67.exclusion⟩

private def p69 : Checked t27 15608 :=
  ⟨bj p68.exclusion⟩

private def p70 : Checked t28 73728 :=
  ⟨bt 7 0x424265⟩

private def p71 : Checked t29 99054 :=
  ⟨bt 12 0x40665091990599⟩

private def p72 : Checked t30 149504 :=
  ⟨bt 23 0x114099064025999900256425499964424249666664106466424259999⟩

private def p73 : Checked t31 242798 :=
  ⟨bt 13 0x11090599642416659⟩

private def p74 : Checked t32 478944 :=
  ⟨bt 3 0x11⟩

private def p75 : Checked t33 17980344 :=
  ⟨bt 14 0x424941900999959⟩

private def p76 : Checked t34 18874314 :=
  ⟨bt 21 0x419090990902666409910264666424264266659026426402664250266642409665990999⟩

private def p77 : Checked t35 18874368 :=
  ⟨bt 29 0x10940995642426424099990902664066424666640990902646664240991990264642466664241990990999964099066402664251000966666664190259966402664250999090259964259911999⟩

private def p78 : Checked t36 33548288 :=
  ⟨bt 25 0x1064464909244926426442426565909026509665999111919664090066644099666402664166644259999090266465424099902642446666599⟩

private def p79 : Checked t37 33548288 :=
  ⟨bt 22 0x441909990924241990099599990264240902665966640990902409996599910990499095990590265590906641910666642409990199091999944496459164599999⟩

private def p80 : Checked t37 33548287 :=
  ⟨bm (L:=33548287) p78.exclusion p79.exclusion⟩

private def p81 : Checked t37 18874368 :=
  ⟨bj p80.exclusion⟩

private def p82 : Checked t37 18874367 :=
  ⟨bo (L:=18874367) p77.exclusion p81.exclusion⟩

private def p83 : Checked t37 18874314 :=
  ⟨bj p82.exclusion⟩

private def p84 : Checked t37 18874313 :=
  ⟨bo (L:=18874313) p76.exclusion p83.exclusion⟩

private def p85 : Checked t37 17980344 :=
  ⟨bj p84.exclusion⟩

private def p86 : Checked t37 17980343 :=
  ⟨bo (L:=17980343) p75.exclusion p85.exclusion⟩

private def p87 : Checked t37 1048574 :=
  ⟨bj p86.exclusion⟩

private def p88 : Checked t38 1048574 :=
  ⟨bt 12 0x42419905990665⟩

private def p89 : Checked t38 1048573 :=
  ⟨bm (L:=1048573) p87.exclusion p88.exclusion⟩

private def p90 : Checked t38 524288 :=
  ⟨bj p89.exclusion⟩

private def p91 : Checked t39 524288 :=
  ⟨bt 6 0x4459⟩

private def p92 : Checked t39 524287 :=
  ⟨bm (L:=524287) p90.exclusion p91.exclusion⟩

private def p93 : Checked t39 478944 :=
  ⟨bj p92.exclusion⟩

private def p94 : Checked t39 478943 :=
  ⟨bo (L:=478943) p74.exclusion p93.exclusion⟩

private def p95 : Checked t39 249728 :=
  ⟨bj p94.exclusion⟩

private def p96 : Checked t40 249728 :=
  ⟨bt 23 0x40909990266409194240265664164664064199590265665999⟩

private def p97 : Checked t40 249727 :=
  ⟨bm (L:=249727) p95.exclusion p96.exclusion⟩

private def p98 : Checked t40 242798 :=
  ⟨bj p97.exclusion⟩

private def p99 : Checked t40 242797 :=
  ⟨bm (L:=242797) p73.exclusion p98.exclusion⟩

private def p100 : Checked t40 149504 :=
  ⟨bj p99.exclusion⟩

private def p101 : Checked t40 149503 :=
  ⟨bm (L:=149503) p72.exclusion p100.exclusion⟩

private def p102 : Checked t40 131072 :=
  ⟨bj p101.exclusion⟩

private def p103 : Checked t41 131072 :=
  ⟨bt 19 0x10242642664242642419990640666406649999064264066644424265992419999⟩

private def p104 : Checked t41 131071 :=
  ⟨bm (L:=131071) p102.exclusion p103.exclusion⟩

private def p105 : Checked t41 99054 :=
  ⟨bj p104.exclusion⟩

private def p106 : Checked t41 99053 :=
  ⟨bo (L:=99053) p71.exclusion p105.exclusion⟩

private def p107 : Checked t41 73728 :=
  ⟨bj p106.exclusion⟩

private def p108 : Checked t41 73727 :=
  ⟨bo (L:=73727) p70.exclusion p107.exclusion⟩

private def p109 : Checked t41 16382 :=
  ⟨bj p108.exclusion⟩

private def p110 : Checked t42 16382 :=
  ⟨bt 13 0x109099099425900266659⟩

private def p111 : Checked t42 16381 :=
  ⟨bm (L:=16381) p109.exclusion p110.exclusion⟩

private def p112 : Checked t42 15608 :=
  ⟨bj p111.exclusion⟩

private def p113 : Checked t42 15607 :=
  ⟨bm (L:=15607) p69.exclusion p112.exclusion⟩

private def p114 : Checked t42 8192 :=
  ⟨bj p113.exclusion⟩

private def p115 : Checked t43 8192 :=
  ⟨bt 21 0x109106409099664502641424666659999⟩

private def p116 : Checked t43 8191 :=
  ⟨bm (L:=8191) p114.exclusion p115.exclusion⟩

private def p117 : Checked t43 5504 :=
  ⟨bj p116.exclusion⟩

private def p118 : Checked t44 73728 :=
  ⟨bt 22 0x4019906424066664099092641926666506506499909499⟩

private def p119 : Checked t45 478944 :=
  ⟨bt 5 0x449⟩

private def p120 : Checked t46 524222 :=
  ⟨bt 21 0x4419944190664409666409990651999092419640990594999110999999⟩

private def p121 : Checked t47 1048574 :=
  ⟨bt 24 0x44641909664190959090990906664242642426665166644566409059900996425996642492499⟩

private def p122 : Checked t48 1048574 :=
  ⟨bt 36 0x4241166651025964119199066440966640999049902599090990964241990099090999664026659909166640964256644199642599642464099902664099640990651999110999906442591166649999⟩

private def p123 : Checked t48 1048573 :=
  ⟨bm (L:=1048573) p121.exclusion p122.exclusion⟩

private def p124 : Checked t48 524288 :=
  ⟨bj p123.exclusion⟩

private def p125 : Checked t49 524288 :=
  ⟨bt 5 0x425⟩

private def p126 : Checked t49 524287 :=
  ⟨bm (L:=524287) p124.exclusion p125.exclusion⟩

private def p127 : Checked t49 524222 :=
  ⟨bj p126.exclusion⟩

private def p128 : Checked t49 524221 :=
  ⟨bm (L:=524221) p120.exclusion p127.exclusion⟩

private def p129 : Checked t49 478944 :=
  ⟨bj p128.exclusion⟩

private def p130 : Checked t49 478943 :=
  ⟨bo (L:=478943) p119.exclusion p129.exclusion⟩

private def p131 : Checked t49 262112 :=
  ⟨bj p130.exclusion⟩

private def p132 : Checked t50 262112 :=
  ⟨bt 21 0x44190910666640999900990902599102599266664019991105996419199009964259999⟩

private def p133 : Checked t50 262111 :=
  ⟨bm (L:=262111) p131.exclusion p132.exclusion⟩

private def p134 : Checked t50 249728 :=
  ⟨bj p133.exclusion⟩

private def p135 : Checked t51 249728 :=
  ⟨bt 33 0x106426400999990199106440996666401999106500996419664259999109409909025999642409599064665100666409942542419964241996665900265664250265966666425090199965999⟩

private def p136 : Checked t51 249727 :=
  ⟨bm (L:=249727) p134.exclusion p135.exclusion⟩

private def p137 : Checked t51 131072 :=
  ⟨bj p136.exclusion⟩

private def p138 : Checked t52 131072 :=
  ⟨bt 15 0x1024264099991099090990909990901999999⟩

private def p139 : Checked t52 131071 :=
  ⟨bm (L:=131071) p137.exclusion p138.exclusion⟩

private def p140 : Checked t52 73728 :=
  ⟨bj p139.exclusion⟩

private def p141 : Checked t52 73727 :=
  ⟨bo (L:=73727) p118.exclusion p140.exclusion⟩

private def p142 : Checked t52 12554 :=
  ⟨bj p141.exclusion⟩

private def p143 : Checked t53 12554 :=
  ⟨bt 19 0x1109026650950265999064409909099090266666659⟩

private def p144 : Checked t53 12553 :=
  ⟨bm (L:=12553) p142.exclusion p143.exclusion⟩

private def p145 : Checked t53 8192 :=
  ⟨bj p144.exclusion⟩

private def p146 : Checked t54 8192 :=
  ⟨bt 7 0x424199⟩

private def p147 : Checked t54 8191 :=
  ⟨bm (L:=8191) p145.exclusion p146.exclusion⟩

private def p148 : Checked t54 6278 :=
  ⟨bj p147.exclusion⟩

private def p149 : Checked t55 6278 :=
  ⟨bt 35 0x41906440992499904664459024902665909099424409909964416659910166590264191019906599990644419999109590196666409259096424964259999999999⟩

private def p150 : Checked t55 6277 :=
  ⟨bm (L:=6277) p148.exclusion p149.exclusion⟩

private def p151 : Checked t55 5504 :=
  ⟨bj p150.exclusion⟩

private def p152 : Checked t55 5503 :=
  ⟨bm (L:=5503) p117.exclusion p151.exclusion⟩

private def p153 : Checked t55 5271 :=
  ⟨bj p152.exclusion⟩

private def p154 : Checked t55 1952 :=
  ⟨bj p153.exclusion⟩

private def p155 : Checked t56 1952 :=
  ⟨bt 11 0x10909909909099026665⟩

private def p156 : Checked t56 1951 :=
  ⟨bm (L:=1951) p154.exclusion p155.exclusion⟩

private def p157 : Checked t56 1664 :=
  ⟨bj p156.exclusion⟩

private def p158 : Checked t57 1664 :=
  ⟨bt 30 0x4249424919090999090990999640994090266642424199009964026424264240999999666640990900659026504599199966425666599⟩

private def p159 : Checked t57 1663 :=
  ⟨bm (L:=1663) p157.exclusion p158.exclusion⟩

private def p160 : Checked t57 1152 :=
  ⟨bj p159.exclusion⟩

private def p161 : Checked t57 1151 :=
  ⟨bo (L:=1151) p32.exclusion p160.exclusion⟩

private def p162 : Checked t57 1118 :=
  ⟨bj p161.exclusion⟩

private def p163 : Checked t57 1117 :=
  ⟨bm (L:=1117) p31.exclusion p162.exclusion⟩

private def p164 : Checked t57 1098 :=
  ⟨bj p163.exclusion⟩

private def p165 : Checked t57 1097 :=
  ⟨bo (L:=1097) p30.exclusion p164.exclusion⟩

private def p166 : Checked t57 774 :=
  ⟨bj p165.exclusion⟩

private def p167 : Checked t57 773 :=
  ⟨bo (L:=773) p29.exclusion p166.exclusion⟩

private def p168 : Checked t57 74 :=
  ⟨bj p167.exclusion⟩

private def p169 : Checked t58 74 :=
  ⟨bt 21 0x111092642640264240266665999092410966426659⟩

private def p170 : Checked t58 73 :=
  ⟨bm (L:=73) p168.exclusion p169.exclusion⟩

private def p171 : Checked t58 72 :=
  ⟨bj p170.exclusion⟩

private def p172 : Checked t58 71 :=
  ⟨bo (L:=71) p28.exclusion p171.exclusion⟩

private def p173 : Checked t58 62 :=
  ⟨bj p172.exclusion⟩

private def p174 : Checked t59 72 :=
  ⟨bt 9 0x42464242659⟩

private def p175 : Checked t60 4464 :=
  ⟨bt 21 0x102642464099410666599909094090264096666666425096424025096599999⟩

private def p176 : Checked t61 18288 :=
  ⟨bt 28 0x4242402666642502642666425016649990640244991249966646499044990641999909900999002665002599999902640999424426642409599166464999902645999⟩

private def p177 : Checked t62 99054 :=
  ⟨bt 15 0x104096424259999099⟩

private def p178 : Checked t63 210944 :=
  ⟨bt 20 0x424412666426442644642509650999099990959⟩

private def p179 : Checked t64 253952 :=
  ⟨bt 27 0x42419909019999012649910266640926490924490990906664246409990649990949991019999911190906666419109599009964196666665⟩

private def p180 : Checked t65 253952 :=
  ⟨bt 35 0x104902650240999966640240966651999140964065991114025909424199990650919926599964242644509409964099499999999902426509099126641940996666409099959⟩

private def p181 : Checked t65 253951 :=
  ⟨bm (L:=253951) p179.exclusion p180.exclusion⟩

private def p182 : Checked t65 210944 :=
  ⟨bj p181.exclusion⟩

private def p183 : Checked t65 210943 :=
  ⟨bm (L:=210943) p178.exclusion p182.exclusion⟩

private def p184 : Checked t65 131072 :=
  ⟨bj p183.exclusion⟩

private def p185 : Checked t66 131072 :=
  ⟨bt 22 0x4099026642426642419909019999026406509096666664242640999040665991424491266664900990999999⟩

private def p186 : Checked t66 131071 :=
  ⟨bm (L:=131071) p184.exclusion p185.exclusion⟩

private def p187 : Checked t66 99054 :=
  ⟨bj p186.exclusion⟩

private def p188 : Checked t66 99053 :=
  ⟨bo (L:=99053) p177.exclusion p187.exclusion⟩

private def p189 : Checked t66 18542 :=
  ⟨bj p188.exclusion⟩

private def p190 : Checked t67 21024 :=
  ⟨bt 30 0x109009999026424099990651094066509090599941999991199999400666425999⟩

private def p191 : Checked t68 52322 :=
  ⟨bt 24 0x42419901901999912419096426664424264242664249249990924999914425910991166599911909416664109991999⟩

private def p192 : Checked t69 52322 :=
  ⟨bt 38 0x4190640909909026666664024266640902666406650942666664099094099059999094102499064099642419941919909025090996599906424099966666646641966644641909990190259991990999⟩

private def p193 : Checked t69 52321 :=
  ⟨bm (L:=52321) p191.exclusion p192.exclusion⟩

private def p194 : Checked t69 26162 :=
  ⟨bj p193.exclusion⟩

private def p195 : Checked t70 26162 :=
  ⟨bt 27 0x10909909099909099909066424199902640999994241990090999990642511109266419025664999990266659⟩

private def p196 : Checked t70 26161 :=
  ⟨bm (L:=26161) p194.exclusion p195.exclusion⟩

private def p197 : Checked t70 21024 :=
  ⟨bj p196.exclusion⟩

private def p198 : Checked t70 21023 :=
  ⟨bo (L:=21023) p190.exclusion p197.exclusion⟩

private def p199 : Checked t70 18542 :=
  ⟨bj p198.exclusion⟩

private def p200 : Checked t70 18541 :=
  ⟨bm (L:=18541) p189.exclusion p199.exclusion⟩

private def p201 : Checked t70 18288 :=
  ⟨bj p200.exclusion⟩

private def p202 : Checked t70 18287 :=
  ⟨bo (L:=18287) p176.exclusion p201.exclusion⟩

private def p203 : Checked t70 5504 :=
  ⟨bj p202.exclusion⟩

private def p204 : Checked t71 12554 :=
  ⟨bt 31 0x42426419906410926666426406644464190946425909119095996666644194250240999664599926641242449999096426445910994190646464991999990990909641904096666659⟩

private def p205 : Checked t72 13184 :=
  ⟨bt 32 0x419026649090664240666664259019911099444591990999991092409909266444664425094259666442566424642564259990940265900909999999990259909599⟩

private def p206 : Checked t73 13184 :=
  ⟨bt 26 0x4250964242642426640990902642402666666442406665905999990265102599659040999942599⟩

private def p207 : Checked t73 13183 :=
  ⟨bm (L:=13183) p205.exclusion p206.exclusion⟩

private def p208 : Checked t73 12554 :=
  ⟨bj p207.exclusion⟩

private def p209 : Checked t73 12553 :=
  ⟨bm (L:=12553) p204.exclusion p208.exclusion⟩

private def p210 : Checked t73 6278 :=
  ⟨bj p209.exclusion⟩

private def p211 : Checked t74 73728 :=
  ⟨bt 8 0x40965⟩

private def p212 : Checked t75 131072 :=
  ⟨bt 31 0x424909099090666419990906649065124240659901999102566409424265965999006659664244099665999141964192642426426424251999025964196424925126425091499906459999049904666464425266641910966459999⟩

private def p213 : Checked t76 131072 :=
  ⟨bt 14 0x10264099902644240999999⟩

private def p214 : Checked t76 131071 :=
  ⟨bm (L:=131071) p212.exclusion p213.exclusion⟩

private def p215 : Checked t76 73728 :=
  ⟨bj p214.exclusion⟩

private def p216 : Checked t76 73727 :=
  ⟨bo (L:=73727) p211.exclusion p215.exclusion⟩

private def p217 : Checked t76 9344 :=
  ⟨bj p216.exclusion⟩

private def p218 : Checked t77 9344 :=
  ⟨bt 25 0x1124240909999025909402659999909645909090999409666424264099099909066410996641909466425999094026599941906664066599⟩

private def p219 : Checked t77 9343 :=
  ⟨bm (L:=9343) p217.exclusion p218.exclusion⟩

private def p220 : Checked t77 7874 :=
  ⟨bj p219.exclusion⟩

private def p221 : Checked t78 294912 :=
  ⟨bt 17 0x450265909409942590999919⟩

private def p222 : Checked t79 393192 :=
  ⟨bt 7 0x44199⟩

private def p223 : Checked t80 699008 :=
  ⟨bt 23 0x4242641910666651109026650266664664199042599199⟩

private def p224 : Checked t81 699008 :=
  ⟨bt 29 0x449250924264264642412664259926446464264640266509499919111924906599099091909909099642490664249992644919119059909166642509099426664459199909099099059924196645999124259094999⟩

private def p225 : Checked t81 699007 :=
  ⟨bm (L:=699007) p223.exclusion p224.exclusion⟩

private def p226 : Checked t81 524288 :=
  ⟨bj p225.exclusion⟩

private def p227 : Checked t82 524288 :=
  ⟨bt 15 0x4190199910499990909664444999199⟩

private def p228 : Checked t82 524287 :=
  ⟨bm (L:=524287) p226.exclusion p227.exclusion⟩

private def p229 : Checked t82 393192 :=
  ⟨bj p228.exclusion⟩

private def p230 : Checked t82 393191 :=
  ⟨bo (L:=393191) p222.exclusion p229.exclusion⟩

private def p231 : Checked t82 294912 :=
  ⟨bj p230.exclusion⟩

private def p232 : Checked t82 294911 :=
  ⟨bo (L:=294911) p221.exclusion p231.exclusion⟩

private def p233 : Checked t82 63488 :=
  ⟨bj p232.exclusion⟩

private def p234 : Checked t83 210944 :=
  ⟨bt 17 0x1094099250902666409590959906425641964249999⟩

private def p235 : Checked t84 210944 :=
  ⟨bt 35 0x109249090909099990909110250909966666664190642496664242425666640266409990256425641999902642509259664251909646641250902641900966666406642425026509666664254259999096406640649990942506409966466659026599⟩

private def p236 : Checked t84 210943 :=
  ⟨bm (L:=210943) p234.exclusion p235.exclusion⟩

private def p237 : Checked t84 73728 :=
  ⟨bj p236.exclusion⟩

private def p238 : Checked t85 98298 :=
  ⟨bt 23 0x10906641900966642499900266640249642599926409109999491991424906466509009901999665999⟩

private def p239 : Checked t86 141732 :=
  ⟨bt 27 0x109066424242512440966599990025996416502599991994259⟩

private def p240 : Checked t87 393192 :=
  ⟨bt 13 0x410265064259999⟩

private def p241 : Checked t88 507902 :=
  ⟨bt 29 0x4126419944264449092664425902650590265999990909026409596666424902649944259442590659990966424245990966425009966642599⟩

private def p242 : Checked t89 11184128 :=
  ⟨bt 23 0x110659114259909511124259659990966442599⟩

private def p243 : Checked t90 12855968 :=
  ⟨bt 23 0x412425424499666409419642599919065911924642419909911419999164459141991099666646499⟩

private def p244 : Checked t91 25164288 :=
  ⟨bt 5 0x425⟩

private def p245 : Checked t92 25362432 :=
  ⟨bt 5 0x425⟩

private def p246 : Checked t93 30375792 :=
  ⟨bt 18 0x11425444099664249424649199999⟩

private def p247 : Checked t94 60751584 :=
  ⟨bt 11 0x40990994199⟩

private def p248 : Checked t95 290257568 :=
  ⟨bt 22 0x4099190264066664466409964191166445912406659991910991964599⟩

private def p249 : Checked t96 290257568 :=
  ⟨bt 35 0x1092524259096409964259092442649906650964249094259265909240964991059919096664425924242466510999099909191446666644099642441999999095096642526425910665906491065919909099099110966459914664501996664425999⟩

private def p250 : Checked t96 290257567 :=
  ⟨bm (L:=290257567) p248.exclusion p249.exclusion⟩

private def p251 : Checked t96 67108352 :=
  ⟨bj p250.exclusion⟩

private def p252 : Checked t97 67108352 :=
  ⟨bt 21 0x424924099265109642591909590642424999090259990909910909666466425999⟩

private def p253 : Checked t97 67108351 :=
  ⟨bm (L:=67108351) p251.exclusion p252.exclusion⟩

private def p254 : Checked t97 60751584 :=
  ⟨bj p253.exclusion⟩

private def p255 : Checked t97 60751583 :=
  ⟨bo (L:=60751583) p247.exclusion p254.exclusion⟩

private def p256 : Checked t97 32505728 :=
  ⟨bj p255.exclusion⟩

private def p257 : Checked t98 32505728 :=
  ⟨bt 23 0x1091119664166424902649944250901666599095991091265999⟩

private def p258 : Checked t98 32505727 :=
  ⟨bm (L:=32505727) p256.exclusion p257.exclusion⟩

private def p259 : Checked t98 30375792 :=
  ⟨bj p258.exclusion⟩

private def p260 : Checked t98 30375791 :=
  ⟨bo (L:=30375791) p246.exclusion p259.exclusion⟩

private def p261 : Checked t98 25362432 :=
  ⟨bj p260.exclusion⟩

private def p262 : Checked t98 25362431 :=
  ⟨bo (L:=25362431) p245.exclusion p261.exclusion⟩

private def p263 : Checked t98 25164288 :=
  ⟨bj p262.exclusion⟩

private def p264 : Checked t98 25164287 :=
  ⟨bo (L:=25164287) p244.exclusion p263.exclusion⟩

private def p265 : Checked t98 16777184 :=
  ⟨bj p264.exclusion⟩

private def p266 : Checked t99 16777184 :=
  ⟨bt 22 0x446446640992409990924425999909094599909094259990259902651199116424264240959990965999⟩

private def p267 : Checked t99 16777183 :=
  ⟨bm (L:=16777183) p265.exclusion p266.exclusion⟩

private def p268 : Checked t99 12855968 :=
  ⟨bj p267.exclusion⟩

private def p269 : Checked t99 12855967 :=
  ⟨bm (L:=12855967) p243.exclusion p268.exclusion⟩

private def p270 : Checked t99 11184128 :=
  ⟨bj p269.exclusion⟩

private def p271 : Checked t99 11184127 :=
  ⟨bm (L:=11184127) p242.exclusion p270.exclusion⟩

private def p272 : Checked t99 1048448 :=
  ⟨bj p271.exclusion⟩

private def p273 : Checked t100 11184128 :=
  ⟨bt 23 0x114491646425090996424199642426599090665190924641991999090994999094242659199⟩

private def p274 : Checked t101 12855968 :=
  ⟨bt 23 0x41640590999909066516642491191664464591250911999990646445991199902590964992499⟩

private def p275 : Checked t102 12855968 :=
  ⟨bt 27 0x109099026492424266424924425999909099090059966459990909425999025990264199119109066599910964249099019910909959990659640995091999990264199119025999116449099026409599909659109199999⟩

private def p276 : Checked t102 12855967 :=
  ⟨bm (L:=12855967) p274.exclusion p275.exclusion⟩

private def p277 : Checked t102 11184128 :=
  ⟨bj p276.exclusion⟩

private def p278 : Checked t102 11184127 :=
  ⟨bm (L:=11184127) p273.exclusion p277.exclusion⟩

private def p279 : Checked t102 1048574 :=
  ⟨bj p278.exclusion⟩

private def p280 : Checked t103 1048574 :=
  ⟨bt 19 0x4490264099990264190264099090266666665⟩

private def p281 : Checked t103 1048573 :=
  ⟨bm (L:=1048573) p279.exclusion p280.exclusion⟩

private def p282 : Checked t103 1048448 :=
  ⟨bj p281.exclusion⟩

private def p283 : Checked t103 1048447 :=
  ⟨bm (L:=1048447) p272.exclusion p282.exclusion⟩

private def p284 : Checked t103 524288 :=
  ⟨bj p283.exclusion⟩

private def p285 : Checked t104 524288 :=
  ⟨bt 33 0x101266441026665110990909912666419644914525909025909999914499919090959666664511090990466409999991024265909666411990259912426445910950926664196641942419999910196645996664502594999⟩

private def p286 : Checked t104 524287 :=
  ⟨bm (L:=524287) p284.exclusion p285.exclusion⟩

private def p287 : Checked t104 507902 :=
  ⟨bj p286.exclusion⟩

private def p288 : Checked t104 507901 :=
  ⟨bm (L:=507901) p241.exclusion p287.exclusion⟩

private def p289 : Checked t104 393192 :=
  ⟨bj p288.exclusion⟩

private def p290 : Checked t104 393191 :=
  ⟨bo (L:=393191) p240.exclusion p289.exclusion⟩

private def p291 : Checked t104 253952 :=
  ⟨bj p290.exclusion⟩

private def p292 : Checked t105 338582 :=
  ⟨bt 18 0x11064199024426666464190259999⟩

private def p293 : Checked t106 393192 :=
  ⟨bt 5 0x425⟩

private def p294 : Checked t107 524222 :=
  ⟨bt 15 0x4249242642416665094096599⟩

private def p295 : Checked t108 4681728 :=
  ⟨bt 20 0x4099250096591090996519991026424191999642441966409642519996644242659090994664641999⟩

private def p296 : Checked t109 4717998 :=
  ⟨bt 25 0x4099250566425090994242659642406665664250964240999424099966425424199664242650991990902664164526659026444666590999⟩

private def p297 : Checked t110 4717998 :=
  ⟨bt 30 0x10924924264264242642642664904990259902599912492425909642492426425025659909425090996509999065909664490956644159916664259⟩

private def p298 : Checked t110 4717997 :=
  ⟨bo (L:=4717997) p296.exclusion p297.exclusion⟩

private def p299 : Checked t110 4681728 :=
  ⟨bj p298.exclusion⟩

private def p300 : Checked t110 4681727 :=
  ⟨bo (L:=4681727) p295.exclusion p299.exclusion⟩

private def p301 : Checked t110 1048574 :=
  ⟨bj p300.exclusion⟩

private def p302 : Checked t111 1048574 :=
  ⟨bt 17 0x42492411919990900996665064199442496409925094251999999⟩

private def p303 : Checked t111 1048573 :=
  ⟨bm (L:=1048573) p301.exclusion p302.exclusion⟩

private def p304 : Checked t111 524288 :=
  ⟨bj p303.exclusion⟩

private def p305 : Checked t112 524288 :=
  ⟨bt 9 0x4446644599⟩

private def p306 : Checked t112 524287 :=
  ⟨bm (L:=524287) p304.exclusion p305.exclusion⟩

private def p307 : Checked t112 524222 :=
  ⟨bj p306.exclusion⟩

private def p308 : Checked t112 524221 :=
  ⟨bm (L:=524221) p294.exclusion p307.exclusion⟩

private def p309 : Checked t112 393192 :=
  ⟨bj p308.exclusion⟩

private def p310 : Checked t112 393191 :=
  ⟨bo (L:=393191) p293.exclusion p309.exclusion⟩

private def p311 : Checked t112 338582 :=
  ⟨bj p310.exclusion⟩

private def p312 : Checked t112 338581 :=
  ⟨bm (L:=338581) p292.exclusion p311.exclusion⟩

private def p313 : Checked t112 262112 :=
  ⟨bj p312.exclusion⟩

private def p314 : Checked t113 283464 :=
  ⟨bt 18 0x1006664025964026594244566599199⟩

private def p315 : Checked t114 294912 :=
  ⟨bt 29 0x10264066640259990940990964419090265666664099090996425419025666642490919902649094259199906419466409099659916664099092419066659909066505999906499⟩

private def p316 : Checked t115 294912 :=
  ⟨bt 30 0x4249099110919990911906406599999091099046644091999999909066419999024242519999906491441990905999642419909040966666440242666590950659904199949991064199190644242659905914246666502590999999902650199199999⟩

private def p317 : Checked t115 294911 :=
  ⟨bo (L:=294911) p315.exclusion p316.exclusion⟩

private def p318 : Checked t115 283464 :=
  ⟨bj p317.exclusion⟩

private def p319 : Checked t115 283463 :=
  ⟨bo (L:=283463) p314.exclusion p318.exclusion⟩

private def p320 : Checked t115 262112 :=
  ⟨bj p319.exclusion⟩

private def p321 : Checked t115 262111 :=
  ⟨bm (L:=262111) p313.exclusion p320.exclusion⟩

private def p322 : Checked t115 253952 :=
  ⟨bj p321.exclusion⟩

private def p323 : Checked t115 253951 :=
  ⟨bm (L:=253951) p291.exclusion p322.exclusion⟩

private def p324 : Checked t115 210944 :=
  ⟨bj p323.exclusion⟩

private def p325 : Checked t116 294912 :=
  ⟨bt 36 0x42424266444241999990096664190902666419424099964242442409990909909064666659994599026441964025964250965999090566599909424910965991424265090996402664066650999999064646665⟩

private def p326 : Checked t117 393192 :=
  ⟨bt 3 0x11⟩

private def p327 : Checked t118 54001664 :=
  ⟨bt 30 0x4190991909909249242642642426491264266446464249446666464599065106590902599666449919⟩

private def p328 : Checked t119 60277248 :=
  ⟨bt 3 0x11⟩

private def p329 : Checked t120 241108992 :=
  ⟨bt 9 0x102511999⟩

private def p330 : Checked t121 243007488 :=
  ⟨bt 15 0x10909250964499919⟩

private def p331 : Checked t122 306151424 :=
  ⟨bt 25 0x449092642492444265902509999990645166641912419249666424649909902659⟩

private def p332 : Checked t123 306151424 :=
  ⟨bt 41 0x424264909924909649090909992590909909964242646590264264126419990990909990909990909990909964259064264242426642499901999642441999092642466590905990919926642509646642419909942509666442652641964242659⟩

private def p333 : Checked t123 306151423 :=
  ⟨bm (L:=306151423) p331.exclusion p332.exclusion⟩

private def p334 : Checked t123 243007488 :=
  ⟨bj p333.exclusion⟩

private def p335 : Checked t123 243007487 :=
  ⟨bo (L:=243007487) p330.exclusion p334.exclusion⟩

private def p336 : Checked t123 241108992 :=
  ⟨bj p335.exclusion⟩

private def p337 : Checked t123 241108991 :=
  ⟨bo (L:=241108991) p329.exclusion p336.exclusion⟩

private def p338 : Checked t123 67108352 :=
  ⟨bj p337.exclusion⟩

private def p339 : Checked t124 67108352 :=
  ⟨bt 18 0x1092449909099119910959266419642494909099256409910666599⟩

private def p340 : Checked t124 67108351 :=
  ⟨bm (L:=67108351) p338.exclusion p339.exclusion⟩

private def p341 : Checked t124 60277248 :=
  ⟨bj p340.exclusion⟩

private def p342 : Checked t124 60277247 :=
  ⟨bo (L:=60277247) p328.exclusion p341.exclusion⟩

private def p343 : Checked t124 54001664 :=
  ⟨bj p342.exclusion⟩

private def p344 : Checked t124 54001663 :=
  ⟨bm (L:=54001663) p327.exclusion p343.exclusion⟩

private def p345 : Checked t124 524222 :=
  ⟨bj p344.exclusion⟩

private def p346 : Checked t125 54001664 :=
  ⟨bt 34 0x10924924249249242464990466642641999090649991109642590596424599990964259240659109244996659⟩

private def p347 : Checked t126 60277248 :=
  ⟨bt 3 0x11⟩

private def p348 : Checked t127 205695488 :=
  ⟨bt 6 0x4465⟩

private def p349 : Checked t128 241108992 :=
  ⟨bt 5 0x419⟩

private def p350 : Checked t129 243007488 :=
  ⟨bt 9 0x1090941999⟩

private def p351 : Checked t130 306151424 :=
  ⟨bt 27 0x4126424924191999091124926664099099910666419199090925990909664199⟩

private def p352 : Checked t131 306151424 :=
  ⟨bt 41 0x424909924912649249242496424964249641909909909099099909909909099099909909642590964244099990266590902664419996424199102599906666425096425911190949999902650259199909509664259⟩

private def p353 : Checked t131 306151423 :=
  ⟨bm (L:=306151423) p351.exclusion p352.exclusion⟩

private def p354 : Checked t131 243007488 :=
  ⟨bj p353.exclusion⟩

private def p355 : Checked t131 243007487 :=
  ⟨bo (L:=243007487) p350.exclusion p354.exclusion⟩

private def p356 : Checked t131 241108992 :=
  ⟨bj p355.exclusion⟩

private def p357 : Checked t131 241108991 :=
  ⟨bo (L:=241108991) p349.exclusion p356.exclusion⟩

private def p358 : Checked t131 205695488 :=
  ⟨bj p357.exclusion⟩

private def p359 : Checked t131 205695487 :=
  ⟨bm (L:=205695487) p348.exclusion p358.exclusion⟩

private def p360 : Checked t131 67108352 :=
  ⟨bj p359.exclusion⟩

private def p361 : Checked t132 67108352 :=
  ⟨bt 30 0x424909099119990924912645905991190964259990924919109249264166641940996642509664449644599199906590925242426495909026659909252424264959090266599⟩

private def p362 : Checked t132 67108351 :=
  ⟨bm (L:=67108351) p360.exclusion p361.exclusion⟩

private def p363 : Checked t132 60277248 :=
  ⟨bj p362.exclusion⟩

private def p364 : Checked t132 60277247 :=
  ⟨bo (L:=60277247) p347.exclusion p363.exclusion⟩

private def p365 : Checked t132 54001664 :=
  ⟨bj p364.exclusion⟩

private def p366 : Checked t132 54001663 :=
  ⟨bm (L:=54001663) p346.exclusion p365.exclusion⟩

private def p367 : Checked t132 524288 :=
  ⟨bj p366.exclusion⟩

private def p368 : Checked t133 524288 :=
  ⟨bt 30 0x11412499642490664242651066424106641666665902659091902640990926659990596644659⟩

private def p369 : Checked t133 524287 :=
  ⟨bm (L:=524287) p367.exclusion p368.exclusion⟩

private def p370 : Checked t133 524222 :=
  ⟨bj p369.exclusion⟩

private def p371 : Checked t133 524221 :=
  ⟨bm (L:=524221) p345.exclusion p370.exclusion⟩

private def p372 : Checked t133 507902 :=
  ⟨bj p371.exclusion⟩

private def p373 : Checked t134 12855968 :=
  ⟨bt 18 0x109242649090996425909092642659026416642425999⟩

private def p374 : Checked t135 15069312 :=
  ⟨bt 4 0x45⟩

private def p375 : Checked t136 54001664 :=
  ⟨bt 28 0x109099099099096419099640990259906659090642664066640656664196441945116666642490259099166641419999091199424166599⟩

private def p376 : Checked t137 60277248 :=
  ⟨bt 10 0x102590650999⟩

private def p377 : Checked t138 201314304 :=
  ⟨bt 9 0x10902665⟩

private def p378 : Checked t139 205695488 :=
  ⟨bt 14 0x1064199090666509264199⟩

private def p379 : Checked t140 241108992 :=
  ⟨bt 11 0x114026599⟩

private def p380 : Checked t141 243007488 :=
  ⟨bt 18 0x109099424099425091999919919⟩

private def p381 : Checked t142 292551552 :=
  ⟨bt 23 0x4242642426642642426650264242509666419199026419166419990919909192664199⟩

private def p382 : Checked t143 306151424 :=
  ⟨bt 33 0x4242642642426642426419964240999090666406665902659026424911192599906441919111926666641910646425906459999909191991990641996441992641991199⟩

private def p383 : Checked t144 306151424 :=
  ⟨bt 38 0x4249249246459092496464242649099249242424266496424264265909099090999099090999642426465990242659911909419990952664250906642659904265991065990942426599⟩

private def p384 : Checked t144 306151423 :=
  ⟨bm (L:=306151423) p382.exclusion p383.exclusion⟩

private def p385 : Checked t144 292551552 :=
  ⟨bj p384.exclusion⟩

private def p386 : Checked t144 292551551 :=
  ⟨bo (L:=292551551) p381.exclusion p385.exclusion⟩

private def p387 : Checked t144 243007488 :=
  ⟨bj p386.exclusion⟩

private def p388 : Checked t144 243007487 :=
  ⟨bo (L:=243007487) p380.exclusion p387.exclusion⟩

private def p389 : Checked t144 241108992 :=
  ⟨bj p388.exclusion⟩

private def p390 : Checked t144 241108991 :=
  ⟨bo (L:=241108991) p379.exclusion p389.exclusion⟩

private def p391 : Checked t144 205695488 :=
  ⟨bj p390.exclusion⟩

private def p392 : Checked t144 205695487 :=
  ⟨bm (L:=205695487) p378.exclusion p391.exclusion⟩

private def p393 : Checked t144 201314304 :=
  ⟨bj p392.exclusion⟩

private def p394 : Checked t144 201314303 :=
  ⟨bo (L:=201314303) p377.exclusion p393.exclusion⟩

private def p395 : Checked t144 67108352 :=
  ⟨bj p394.exclusion⟩

private def p396 : Checked t145 67108352 :=
  ⟨bt 12 0x1092426425909095909599⟩

private def p397 : Checked t145 67108351 :=
  ⟨bm (L:=67108351) p395.exclusion p396.exclusion⟩

private def p398 : Checked t145 60277248 :=
  ⟨bj p397.exclusion⟩

private def p399 : Checked t145 60277247 :=
  ⟨bo (L:=60277247) p376.exclusion p398.exclusion⟩

private def p400 : Checked t145 54001664 :=
  ⟨bj p399.exclusion⟩

private def p401 : Checked t145 54001663 :=
  ⟨bm (L:=54001663) p375.exclusion p400.exclusion⟩

private def p402 : Checked t145 16777184 :=
  ⟨bj p401.exclusion⟩

private def p403 : Checked t146 18874368 :=
  ⟨bt 19 0x106424642591090996425909164666642464599⟩

private def p404 : Checked t147 20249388 :=
  ⟨bt 8 0x4194259⟩

private def p405 : Checked t148 25164288 :=
  ⟨bt 14 0x40990066599142599⟩

private def p406 : Checked t149 25362432 :=
  ⟨bt 18 0x4099040966599116642506426599⟩

private def p407 : Checked t150 33292034 :=
  ⟨bt 21 0x109099064640265999096415915990564566424265025990999⟩

private def p408 : Checked t151 33292034 :=
  ⟨bt 27 0x1124919049924640926664166446464491909909099096642426509091990909996425909190901999999095091199642590646442666666440964264250909909966425090990996599094642426409990996419999⟩

private def p409 : Checked t151 33292033 :=
  ⟨bm (L:=33292033) p407.exclusion p408.exclusion⟩

private def p410 : Checked t151 32505728 :=
  ⟨bj p409.exclusion⟩

private def p411 : Checked t152 32505728 :=
  ⟨bt 15 0x42490991066644924644646644164259999⟩

private def p412 : Checked t152 32505727 :=
  ⟨bm (L:=32505727) p410.exclusion p411.exclusion⟩

private def p413 : Checked t152 25362432 :=
  ⟨bj p412.exclusion⟩

private def p414 : Checked t152 25362431 :=
  ⟨bo (L:=25362431) p406.exclusion p413.exclusion⟩

private def p415 : Checked t152 25164288 :=
  ⟨bj p414.exclusion⟩

private def p416 : Checked t152 25164287 :=
  ⟨bo (L:=25164287) p405.exclusion p415.exclusion⟩

private def p417 : Checked t152 20249388 :=
  ⟨bj p416.exclusion⟩

private def p418 : Checked t152 20249387 :=
  ⟨bo (L:=20249387) p404.exclusion p417.exclusion⟩

private def p419 : Checked t152 18874368 :=
  ⟨bj p418.exclusion⟩

private def p420 : Checked t152 18874367 :=
  ⟨bo (L:=18874367) p403.exclusion p419.exclusion⟩

private def p421 : Checked t152 16777184 :=
  ⟨bj p420.exclusion⟩

private def p422 : Checked t152 16777183 :=
  ⟨bm (L:=16777183) p402.exclusion p421.exclusion⟩

private def p423 : Checked t152 15069312 :=
  ⟨bj p422.exclusion⟩

private def p424 : Checked t152 15069311 :=
  ⟨bo (L:=15069311) p374.exclusion p423.exclusion⟩

private def p425 : Checked t152 12855968 :=
  ⟨bj p424.exclusion⟩

private def p426 : Checked t152 12855967 :=
  ⟨bm (L:=12855967) p373.exclusion p425.exclusion⟩

private def p427 : Checked t152 524288 :=
  ⟨bj p426.exclusion⟩

private def p428 : Checked t153 566912 :=
  ⟨bt 23 0x1102659119090099599026542566641099090199966506445991999902659⟩

private def p429 : Checked t154 2690784 :=
  ⟨bt 17 0x1026509090666510259902656642599⟩

private def p430 : Checked t155 2690784 :=
  ⟨bt 29 0x4126409026666419910994099644199090199990910999026419025966664026642419909505646459999059999109909026665026424999104999102596425025965991642566640994099110264240265666599919999⟩

private def p431 : Checked t155 2690783 :=
  ⟨bo (L:=2690783) p429.exclusion p430.exclusion⟩

private def p432 : Checked t155 699008 :=
  ⟨bj p431.exclusion⟩

private def p433 : Checked t156 699008 :=
  ⟨bt 16 0x4492501264199009666659⟩

private def p434 : Checked t156 699007 :=
  ⟨bm (L:=699007) p432.exclusion p433.exclusion⟩

private def p435 : Checked t156 566912 :=
  ⟨bj p434.exclusion⟩

private def p436 : Checked t156 566911 :=
  ⟨bm (L:=566911) p428.exclusion p435.exclusion⟩

private def p437 : Checked t156 524288 :=
  ⟨bj p436.exclusion⟩

private def p438 : Checked t156 524287 :=
  ⟨bm (L:=524287) p427.exclusion p437.exclusion⟩

private def p439 : Checked t156 524222 :=
  ⟨bj p438.exclusion⟩

private def p440 : Checked t157 4681728 :=
  ⟨bt 7 0x10265⟩

private def p441 : Checked t158 4717998 :=
  ⟨bt 7 0x10265⟩

private def p442 : Checked t159 16252862 :=
  ⟨bt 22 0x1114240666590901999664099640996419116659⟩

private def p443 : Checked t160 16252862 :=
  ⟨bt 30 0x110990991099099906409599026545425999911902650902664099091065999966440996442642419910964640990266424099964242659999664240999424259264425902659990906641912419666599⟩

private def p444 : Checked t160 16252861 :=
  ⟨bm (L:=16252861) p442.exclusion p443.exclusion⟩

private def p445 : Checked t160 8126432 :=
  ⟨bj p444.exclusion⟩

private def p446 : Checked t161 8126432 :=
  ⟨bt 11 0x1109026665⟩

private def p447 : Checked t161 8126431 :=
  ⟨bm (L:=8126431) p445.exclusion p446.exclusion⟩

private def p448 : Checked t161 4717998 :=
  ⟨bj p447.exclusion⟩

private def p449 : Checked t161 4717997 :=
  ⟨bo (L:=4717997) p441.exclusion p448.exclusion⟩

private def p450 : Checked t161 4681728 :=
  ⟨bj p449.exclusion⟩

private def p451 : Checked t161 4681727 :=
  ⟨bo (L:=4681727) p440.exclusion p450.exclusion⟩

private def p452 : Checked t161 566912 :=
  ⟨bj p451.exclusion⟩

private def p453 : Checked t162 2690784 :=
  ⟨bt 23 0x1026424409999942419909066650259025659026564664642599⟩

private def p454 : Checked t163 4717998 :=
  ⟨bt 21 0x4191099909119911909026640990264249999666424646409951999⟩

private def p455 : Checked t164 7593984 :=
  ⟨bt 22 0x409909090666650199110644199966640959096644999⟩

private def p456 : Checked t165 7698632 :=
  ⟨bt 25 0x11026642409999026419112666424199025026590942466659026509199999944264264119199065906599102596409659094196599164425096425101924999999909599⟩

private def p457 : Checked t166 16252862 :=
  ⟨bt 27 0x10492642490990641991199991099119025966642426411991066664464259142419966419124490990666644499126649146666444199999⟩

private def p458 : Checked t167 16252862 :=
  ⟨bt 26 0x1090249099990909109999904266424099909046664242542419901990919996666642406664245109066566641909425026596659999⟩

private def p459 : Checked t167 16252861 :=
  ⟨bm (L:=16252861) p457.exclusion p458.exclusion⟩

private def p460 : Checked t167 8126432 :=
  ⟨bj p459.exclusion⟩

private def p461 : Checked t168 8126432 :=
  ⟨bt 11 0x42426419026665⟩

private def p462 : Checked t168 8126431 :=
  ⟨bm (L:=8126431) p460.exclusion p461.exclusion⟩

private def p463 : Checked t168 7698632 :=
  ⟨bj p462.exclusion⟩

private def p464 : Checked t168 7698631 :=
  ⟨bm (L:=7698631) p456.exclusion p463.exclusion⟩

private def p465 : Checked t168 7593984 :=
  ⟨bj p464.exclusion⟩

private def p466 : Checked t168 7593983 :=
  ⟨bo (L:=7593983) p455.exclusion p465.exclusion⟩

private def p467 : Checked t168 4717998 :=
  ⟨bj p466.exclusion⟩

private def p468 : Checked t168 4717997 :=
  ⟨bo (L:=4717997) p454.exclusion p467.exclusion⟩

private def p469 : Checked t168 4194272 :=
  ⟨bj p468.exclusion⟩

private def p470 : Checked t169 4194272 :=
  ⟨bt 29 0x10199106409099999900999909424199090099666640665009964190250265909019994999964259999⟩

private def p471 : Checked t169 4194271 :=
  ⟨bm (L:=4194271) p469.exclusion p470.exclusion⟩

private def p472 : Checked t169 2690784 :=
  ⟨bj p471.exclusion⟩

private def p473 : Checked t169 2690783 :=
  ⟨bo (L:=2690783) p453.exclusion p472.exclusion⟩

private def p474 : Checked t169 699008 :=
  ⟨bj p473.exclusion⟩

private def p475 : Checked t170 699008 :=
  ⟨bt 30 0x44925109924902641990266409900666664499102666641900902666645091066652666641996446464026426640266642510266419091026512649999999094409990642466666659⟩

private def p476 : Checked t170 699007 :=
  ⟨bm (L:=699007) p474.exclusion p475.exclusion⟩

private def p477 : Checked t170 566912 :=
  ⟨bj p476.exclusion⟩

private def p478 : Checked t170 566911 :=
  ⟨bm (L:=566911) p452.exclusion p477.exclusion⟩

private def p479 : Checked t170 524288 :=
  ⟨bj p478.exclusion⟩

private def p480 : Checked t171 524288 :=
  ⟨bt 9 0x10646459⟩

private def p481 : Checked t171 524287 :=
  ⟨bm (L:=524287) p479.exclusion p480.exclusion⟩

private def p482 : Checked t171 524222 :=
  ⟨bj p481.exclusion⟩

private def p483 : Checked t171 524221 :=
  ⟨bm (L:=524221) p439.exclusion p482.exclusion⟩

private def p484 : Checked t171 507902 :=
  ⟨bj p483.exclusion⟩

private def p485 : Checked t171 507901 :=
  ⟨bm (L:=507901) p372.exclusion p484.exclusion⟩

private def p486 : Checked t171 393192 :=
  ⟨bj p485.exclusion⟩

private def p487 : Checked t171 393191 :=
  ⟨bo (L:=393191) p326.exclusion p486.exclusion⟩

private def p488 : Checked t171 294912 :=
  ⟨bj p487.exclusion⟩

private def p489 : Checked t171 294911 :=
  ⟨bo (L:=294911) p325.exclusion p488.exclusion⟩

private def p490 : Checked t171 262112 :=
  ⟨bj p489.exclusion⟩

private def p491 : Checked t172 507902 :=
  ⟨bt 24 0x4109099664516640996425909240999026409999096440999090902599990909066642411966459990902599065990642509190959094199999999⟩

private def p492 : Checked t173 566912 :=
  ⟨bt 11 0x10026665⟩

private def p493 : Checked t174 699008 :=
  ⟨bt 16 0x424241999409590966424250590966642599⟩

private def p494 : Checked t175 803498 :=
  ⟨bt 32 0x425102640999409642591999026426419109099424265909109991099999926599102665090991099902426591409909092664409664164199994425919999090665909599090910994196664259159999⟩

private def p495 : Checked t176 2096894 :=
  ⟨bt 15 0x4092426409965909099059659⟩

private def p496 : Checked t177 4193787 :=
  ⟨bt 39 0x109090999110906666640259990642409999094099641909106409990264242499990909264249064916664490649199064919066666599942559901991025964425090996590909942416659666424026566599909424902650909965990966419191999⟩

private def p497 : Checked t177 2096894 :=
  ⟨bj p496.exclusion⟩

private def p498 : Checked t177 2096893 :=
  ⟨bm (L:=2096893) p495.exclusion p497.exclusion⟩

private def p499 : Checked t177 1048574 :=
  ⟨bj p498.exclusion⟩

private def p500 : Checked t178 1048574 :=
  ⟨bt 17 0x10265124099009999066659⟩

private def p501 : Checked t178 1048573 :=
  ⟨bm (L:=1048573) p499.exclusion p500.exclusion⟩

private def p502 : Checked t178 1048448 :=
  ⟨bj p501.exclusion⟩

private def p503 : Checked t179 1048448 :=
  ⟨bt 9 0x1042659⟩

private def p504 : Checked t179 1048447 :=
  ⟨bm (L:=1048447) p502.exclusion p503.exclusion⟩

private def p505 : Checked t179 803498 :=
  ⟨bj p504.exclusion⟩

private def p506 : Checked t179 803497 :=
  ⟨bm (L:=803497) p494.exclusion p505.exclusion⟩

private def p507 : Checked t179 699008 :=
  ⟨bj p506.exclusion⟩

private def p508 : Checked t179 699007 :=
  ⟨bm (L:=699007) p493.exclusion p507.exclusion⟩

private def p509 : Checked t179 566912 :=
  ⟨bj p508.exclusion⟩

private def p510 : Checked t179 566911 :=
  ⟨bm (L:=566911) p492.exclusion p509.exclusion⟩

private def p511 : Checked t179 524288 :=
  ⟨bj p510.exclusion⟩

private def p512 : Checked t180 524288 :=
  ⟨bt 11 0x10199026640999⟩

private def p513 : Checked t180 524287 :=
  ⟨bm (L:=524287) p511.exclusion p512.exclusion⟩

private def p514 : Checked t180 507902 :=
  ⟨bj p513.exclusion⟩

private def p515 : Checked t180 507901 :=
  ⟨bm (L:=507901) p491.exclusion p514.exclusion⟩

private def p516 : Checked t180 294912 :=
  ⟨bj p515.exclusion⟩

private def p517 : Checked t181 393192 :=
  ⟨bt 17 0x4091009966664450924259906409906425999999⟩

private def p518 : Checked t182 566912 :=
  ⟨bt 24 0x11119644264109664509424249199999911919664026599⟩

private def p519 : Checked t183 589752 :=
  ⟨bt 12 0x1019645902659⟩

private def p520 : Checked t184 699008 :=
  ⟨bt 43 0x44246591240926416664249090990994419909009902590940996664096425026599066650664666642402640964250265999426499996409966409659144924640990909990266409964242659909066506499906419966419066506599999⟩

private def p521 : Checked t185 699008 :=
  ⟨bt 19 0x4190910642649999059064119944649242599999⟩

private def p522 : Checked t185 699007 :=
  ⟨bm (L:=699007) p520.exclusion p521.exclusion⟩

private def p523 : Checked t185 589752 :=
  ⟨bj p522.exclusion⟩

private def p524 : Checked t185 589751 :=
  ⟨bo (L:=589751) p519.exclusion p523.exclusion⟩

private def p525 : Checked t185 566912 :=
  ⟨bj p524.exclusion⟩

private def p526 : Checked t185 566911 :=
  ⟨bm (L:=566911) p518.exclusion p525.exclusion⟩

private def p527 : Checked t185 524288 :=
  ⟨bj p526.exclusion⟩

private def p528 : Checked t186 524288 :=
  ⟨bt 11 0x106464249906499⟩

private def p529 : Checked t186 524287 :=
  ⟨bm (L:=524287) p527.exclusion p528.exclusion⟩

private def p530 : Checked t186 507902 :=
  ⟨bj p529.exclusion⟩

private def p531 : Checked t187 507902 :=
  ⟨bt 17 0x42426490199019990910999902642664244266419999⟩

private def p532 : Checked t187 507901 :=
  ⟨bm (L:=507901) p530.exclusion p531.exclusion⟩

private def p533 : Checked t187 393192 :=
  ⟨bj p532.exclusion⟩

private def p534 : Checked t187 393191 :=
  ⟨bo (L:=393191) p517.exclusion p533.exclusion⟩

private def p535 : Checked t187 294912 :=
  ⟨bj p534.exclusion⟩

private def p536 : Checked t187 294911 :=
  ⟨bo (L:=294911) p516.exclusion p535.exclusion⟩

private def p537 : Checked t187 262112 :=
  ⟨bj p536.exclusion⟩

private def p538 : Checked t187 262111 :=
  ⟨bm (L:=262111) p490.exclusion p537.exclusion⟩

private def p539 : Checked t187 253952 :=
  ⟨bj p538.exclusion⟩

private def p540 : Checked t188 283464 :=
  ⟨bt 17 0x42419126425990645909090266409966599⟩

private def p541 : Checked t189 338582 :=
  ⟨bt 6 0x1095⟩

private def p542 : Checked t190 408704 :=
  ⟨bt 27 0x105909642490990900965990919190642599025909424199990650999990909246666409666424265025999⟩

private def p543 : Checked t191 408704 :=
  ⟨bt 29 0x109249142496441919090990266599910994194096644099009959902650909964409664096666666642599119095916409900266664264099902642642409902666642409990264099090959999902640999664099409909066659064424265999999⟩

private def p544 : Checked t191 408703 :=
  ⟨bm (L:=408703) p542.exclusion p543.exclusion⟩

private def p545 : Checked t191 338582 :=
  ⟨bj p544.exclusion⟩

private def p546 : Checked t191 338581 :=
  ⟨bm (L:=338581) p541.exclusion p545.exclusion⟩

private def p547 : Checked t191 294912 :=
  ⟨bj p546.exclusion⟩

private def p548 : Checked t192 338582 :=
  ⟨bt 33 0x4109259910249910426649990640909909266665140996409964409599064909642426424199909099909099664191166592644496449666409099599999⟩

private def p549 : Checked t193 393192 :=
  ⟨bt 18 0x409904249064599666419199⟩

private def p550 : Checked t194 408704 :=
  ⟨bt 32 0x11242445991119666419191449490919091994459664194599910994199042599094099026654250096599266642449966641902599104642402599966590256664259999⟩

private def p551 : Checked t195 408704 :=
  ⟨bt 20 0x1092446426426642492412641199911250659991141999999090264266424902590964090266599999⟩

private def p552 : Checked t195 408703 :=
  ⟨bm (L:=408703) p550.exclusion p551.exclusion⟩

private def p553 : Checked t195 393192 :=
  ⟨bj p552.exclusion⟩

private def p554 : Checked t195 393191 :=
  ⟨bo (L:=393191) p549.exclusion p553.exclusion⟩

private def p555 : Checked t195 338582 :=
  ⟨bj p554.exclusion⟩

private def p556 : Checked t195 338581 :=
  ⟨bm (L:=338581) p548.exclusion p555.exclusion⟩

private def p557 : Checked t195 294912 :=
  ⟨bj p556.exclusion⟩

private def p558 : Checked t195 294911 :=
  ⟨bo (L:=294911) p547.exclusion p557.exclusion⟩

private def p559 : Checked t195 283464 :=
  ⟨bj p558.exclusion⟩

private def p560 : Checked t195 283463 :=
  ⟨bo (L:=283463) p540.exclusion p559.exclusion⟩

private def p561 : Checked t195 262112 :=
  ⟨bj p560.exclusion⟩

private def p562 : Checked t196 262112 :=
  ⟨bt 38 0x42424909926409990924191909266642402666641266424902640999026640999909009990909102509026642409666509099424199641926666666642424194096666666409090909026666666642424099999⟩

private def p563 : Checked t196 262111 :=
  ⟨bm (L:=262111) p561.exclusion p562.exclusion⟩

private def p564 : Checked t196 253952 :=
  ⟨bj p563.exclusion⟩

private def p565 : Checked t196 253951 :=
  ⟨bm (L:=253951) p539.exclusion p564.exclusion⟩

private def p566 : Checked t196 210944 :=
  ⟨bj p565.exclusion⟩

private def p567 : Checked t196 210943 :=
  ⟨bm (L:=210943) p324.exclusion p566.exclusion⟩

private def p568 : Checked t196 141732 :=
  ⟨bj p567.exclusion⟩

private def p569 : Checked t196 141731 :=
  ⟨bo (L:=141731) p239.exclusion p568.exclusion⟩

private def p570 : Checked t196 131072 :=
  ⟨bj p569.exclusion⟩

private def p571 : Checked t197 141732 :=
  ⟨bt 14 0x40994099090919999019944249909999⟩

private def p572 : Checked t198 262112 :=
  ⟨bt 29 0x42409909990924191166445105926666664249064459911199990646449442642426642590905909099666416509664196666640990196641926642490099591059199906459990099906459990999⟩

private def p573 : Checked t199 262112 :=
  ⟨bt 20 0x41242664249009990266424999909009999909009990266642490099909092664241999999⟩

private def p574 : Checked t199 262111 :=
  ⟨bm (L:=262111) p572.exclusion p573.exclusion⟩

private def p575 : Checked t199 253952 :=
  ⟨bj p574.exclusion⟩

private def p576 : Checked t200 253952 :=
  ⟨bt 20 0x41924264099099909902644249990909990902666409264242426426664099016666641900999999⟩

private def p577 : Checked t200 253951 :=
  ⟨bm (L:=253951) p575.exclusion p576.exclusion⟩

private def p578 : Checked t200 210944 :=
  ⟨bj p577.exclusion⟩

private def p579 : Checked t201 253952 :=
  ⟨bt 21 0x40990909249990990249909092666424249909092664242499092424646666409909066664242499092419099099990924242642664249064199191999999⟩

private def p580 : Checked t202 253952 :=
  ⟨bt 22 0x109242649240990992642640990266424266424099990266409990264242499902640999902666424099999⟩

private def p581 : Checked t202 253951 :=
  ⟨bm (L:=253951) p579.exclusion p580.exclusion⟩

private def p582 : Checked t202 210944 :=
  ⟨bj p581.exclusion⟩

private def p583 : Checked t202 210943 :=
  ⟨bm (L:=210943) p578.exclusion p582.exclusion⟩

private def p584 : Checked t202 141732 :=
  ⟨bj p583.exclusion⟩

private def p585 : Checked t202 141731 :=
  ⟨bo (L:=141731) p571.exclusion p584.exclusion⟩

private def p586 : Checked t202 131072 :=
  ⟨bj p585.exclusion⟩

private def p587 : Checked t202 131071 :=
  ⟨bm (L:=131071) p570.exclusion p586.exclusion⟩

private def p588 : Checked t202 98298 :=
  ⟨bj p587.exclusion⟩

private def p589 : Checked t202 98297 :=
  ⟨bo (L:=98297) p238.exclusion p588.exclusion⟩

private def p590 : Checked t202 73728 :=
  ⟨bj p589.exclusion⟩

private def p591 : Checked t202 73727 :=
  ⟨bo (L:=73727) p237.exclusion p590.exclusion⟩

private def p592 : Checked t202 63488 :=
  ⟨bj p591.exclusion⟩

private def p593 : Checked t202 63487 :=
  ⟨bm (L:=63487) p233.exclusion p592.exclusion⟩

private def p594 : Checked t202 9344 :=
  ⟨bj p593.exclusion⟩

private def p595 : Checked t203 74168 :=
  ⟨bt 14 0x1006665249⟩

private def p596 : Checked t204 85304 :=
  ⟨bt 21 0x400666651064990999101991016599999064664259⟩

private def p597 : Checked t205 85304 :=
  ⟨bt 29 0x106402666402666409099906500966466664250099902440999999900999406501664099409909099966664259990066650402644246665665900265665999009640664402656640909966666500265665999⟩

private def p598 : Checked t205 85303 :=
  ⟨bm (L:=85303) p596.exclusion p597.exclusion⟩

private def p599 : Checked t205 74168 :=
  ⟨bj p598.exclusion⟩

private def p600 : Checked t205 74167 :=
  ⟨bm (L:=74167) p595.exclusion p599.exclusion⟩

private def p601 : Checked t205 73728 :=
  ⟨bj p600.exclusion⟩

private def p602 : Checked t206 74168 :=
  ⟨bt 27 0x41099910909909066666424264190266409904240999109996666640199199101990259999109099099644264265999904990241910992666641119991910992664090999244649999⟩

private def p603 : Checked t207 149504 :=
  ⟨bt 31 0x10049990999064250942426599124242499966644124259090996424265991090266409902591999664490990902599066406599999049166410266599091966644241991191911096409966440964092426665990659991990651999⟩

private def p604 : Checked t208 149504 :=
  ⟨bt 44 0x109099064026499900666406406591999999064009999901991102659064166441964244242640264242459990909909990599999909642599999919990464990244096666640491991040994242659666664464109665090909909996459991999⟩

private def p605 : Checked t208 149503 :=
  ⟨bm (L:=149503) p603.exclusion p604.exclusion⟩

private def p606 : Checked t208 131072 :=
  ⟨bj p605.exclusion⟩

private def p607 : Checked t209 131072 :=
  ⟨bt 19 0x10426640902666640264099999119090990906666424026664099044999906499999⟩

private def p608 : Checked t209 131071 :=
  ⟨bm (L:=131071) p606.exclusion p607.exclusion⟩

private def p609 : Checked t209 85304 :=
  ⟨bj p608.exclusion⟩

private def p610 : Checked t210 85304 :=
  ⟨bt 21 0x1101999019904266640902666442642419906402599999999⟩

private def p611 : Checked t210 85303 :=
  ⟨bm (L:=85303) p609.exclusion p610.exclusion⟩

private def p612 : Checked t210 74168 :=
  ⟨bj p611.exclusion⟩

private def p613 : Checked t210 74167 :=
  ⟨bm (L:=74167) p602.exclusion p612.exclusion⟩

private def p614 : Checked t210 73728 :=
  ⟨bj p613.exclusion⟩

private def p615 : Checked t210 73727 :=
  ⟨bo (L:=73727) p601.exclusion p614.exclusion⟩

private def p616 : Checked t210 61487 :=
  ⟨bj p615.exclusion⟩

private def p617 : Checked t210 10664 :=
  ⟨bj p616.exclusion⟩

private def p618 : Checked t211 21024 :=
  ⟨bt 16 0x10099900999909066509490950926664250964999⟩

private def p619 : Checked t212 23994 :=
  ⟨bt 17 0x109409904259999009991099664250946599⟩

private def p620 : Checked t213 24768 :=
  ⟨bt 29 0x1026500266642424999900666406409910966666409090990909999424240909966666409942599109666644099064242592666640266464099092424990996425025909664242642642426642426659999⟩

private def p621 : Checked t214 7231968 :=
  ⟨bt 14 0x1092424259265099⟩

private def p622 : Checked t215 8126402 :=
  ⟨bt 11 0x1090566424959⟩

private def p623 : Checked t216 13393928 :=
  ⟨bt 26 0x424119990099640265094242664099266666440964009665996591190265102659092666640990640994406599090966666591242590909909641919990659110966419409964196424259092649990265999⟩

private def p624 : Checked t217 13393928 :=
  ⟨bt 31 0x1090992424266426490990924249911991912664099026642646419066466419059990641991166642509096419009966442651092641924466659996425902426566664242599⟩

private def p625 : Checked t217 13393927 :=
  ⟨bm (L:=13393927) p623.exclusion p624.exclusion⟩

private def p626 : Checked t217 8126402 :=
  ⟨bj p625.exclusion⟩

private def p627 : Checked t217 8126401 :=
  ⟨bm (L:=8126401) p622.exclusion p626.exclusion⟩

private def p628 : Checked t217 7231968 :=
  ⟨bj p627.exclusion⟩

private def p629 : Checked t217 7231967 :=
  ⟨bo (L:=7231967) p621.exclusion p628.exclusion⟩

private def p630 : Checked t217 1048448 :=
  ⟨bj p629.exclusion⟩

private def p631 : Checked t218 1048448 :=
  ⟨bt 30 0x424909199090666514641199119064199266590425996642426590924264242646449990909919126642590906644412665664099019642409990264242666506464919999640990644099941924999966419640990906664464994999⟩

private def p632 : Checked t218 1048447 :=
  ⟨bm (L:=1048447) p630.exclusion p631.exclusion⟩

private def p633 : Checked t218 524288 :=
  ⟨bj p632.exclusion⟩

private def p634 : Checked t219 524288 :=
  ⟨bt 17 0x424910664242419999090906666642509099659⟩

private def p635 : Checked t219 524287 :=
  ⟨bm (L:=524287) p633.exclusion p634.exclusion⟩

private def p636 : Checked t219 131072 :=
  ⟨bj p635.exclusion⟩

private def p637 : Checked t220 131072 :=
  ⟨bt 34 0x424019999099026442490646666402590909999065990264999006642664490641909124666644259999110265109409902642426665666640266502650942409995999990266644446650650264242665666419642599902419999⟩

private def p638 : Checked t220 131071 :=
  ⟨bm (L:=131071) p636.exclusion p637.exclusion⟩

private def p639 : Checked t220 25112 :=
  ⟨bj p638.exclusion⟩

private def p640 : Checked t221 56502 :=
  ⟨bt 20 0x41944250641090996666659⟩

private def p641 : Checked t222 63488 :=
  ⟨bt 28 0x10644092409999991009902666664241909424099999991109909066424066666664409099990942409999102640266665064099099425095911999906496666442419990644241665905900996641902599666664250199066640902665902599999⟩

private def p642 : Checked t223 63488 :=
  ⟨bt 22 0x42490649904999026641990264240990240999999901026424266666640266409902642419906405999999999⟩

private def p643 : Checked t223 63487 :=
  ⟨bm (L:=63487) p641.exclusion p642.exclusion⟩

private def p644 : Checked t223 56502 :=
  ⟨bj p643.exclusion⟩

private def p645 : Checked t223 56501 :=
  ⟨bo (L:=56501) p640.exclusion p644.exclusion⟩

private def p646 : Checked t223 50223 :=
  ⟨bj p645.exclusion⟩

private def p647 : Checked t223 25112 :=
  ⟨bj p646.exclusion⟩

private def p648 : Checked t223 25111 :=
  ⟨bm (L:=25111) p639.exclusion p647.exclusion⟩

private def p649 : Checked t223 24768 :=
  ⟨bj p648.exclusion⟩

private def p650 : Checked t223 24767 :=
  ⟨bo (L:=24767) p620.exclusion p649.exclusion⟩

private def p651 : Checked t223 23994 :=
  ⟨bj p650.exclusion⟩

private def p652 : Checked t223 23993 :=
  ⟨bo (L:=23993) p619.exclusion p651.exclusion⟩

private def p653 : Checked t223 21024 :=
  ⟨bj p652.exclusion⟩

private def p654 : Checked t223 21023 :=
  ⟨bo (L:=21023) p618.exclusion p653.exclusion⟩

private def p655 : Checked t223 13184 :=
  ⟨bj p654.exclusion⟩

private def p656 : Checked t224 14832 :=
  ⟨bt 26 0x1092426424264266500902666642509026664240099999009664646666502466664064026642406664096419999994240666590199419999⟩

private def p657 : Checked t225 18288 :=
  ⟨bt 30 0x4242640646642424426640646666664250026656466641949909025902659926440999190902664166409596406642426641910259990591666509142419942666466642426426599091026599664259⟩

private def p658 : Checked t226 294912 :=
  ⟨bt 25 0x10909902590266409942599914066402590942449999666644642664242500259996640099964419109665909424199659994509664099599⟩

private def p659 : Checked t227 333738 :=
  ⟨bt 21 0x1090990240999100965990666599⟩

private def p660 : Checked t228 408704 :=
  ⟨bt 10 0x4490906665⟩

private def p661 : Checked t229 459792 :=
  ⟨bt 6 0x1065⟩

private def p662 : Checked t230 566912 :=
  ⟨bt 28 0x11090266646424096644251026642491919999191666424096644409909191999919199910266441999090664425909445999991109991194191999124190999092664241999065999⟩

private def p663 : Checked t231 2551104 :=
  ⟨bt 14 0x400959659⟩

private def p664 : Checked t232 2729984 :=
  ⟨bt 23 0x4242641024265659026541926666449109642426509099664242659264450666442666640994099659⟩

private def p665 : Checked t233 3071232 :=
  ⟨bt 8 0x40665⟩

private def p666 : Checked t234 4194272 :=
  ⟨bt 22 0x1026409990906664241999064099910666409999096416466449242496649⟩

private def p667 : Checked t235 6142464 :=
  ⟨bt 14 0x109009959919⟩

private def p668 : Checked t236 6142464 :=
  ⟨bt 29 0x110991911919924241990919911991199064642564090996590466446412646664449912664999094242659990259466424140964099419266599910924190259990640966425090996409942419966665909099424265905914191264190999665999199⟩

private def p669 : Checked t236 6142463 :=
  ⟨bo (L:=6142463) p667.exclusion p668.exclusion⟩

private def p670 : Checked t236 4746494 :=
  ⟨bj p669.exclusion⟩

private def p671 : Checked t237 4746494 :=
  ⟨bt 14 0x40926406664649⟩

private def p672 : Checked t237 4746493 :=
  ⟨bm (L:=4746493) p670.exclusion p671.exclusion⟩

private def p673 : Checked t237 4194272 :=
  ⟨bj p672.exclusion⟩

private def p674 : Checked t237 4194271 :=
  ⟨bm (L:=4194271) p666.exclusion p673.exclusion⟩

private def p675 : Checked t237 3071232 :=
  ⟨bj p674.exclusion⟩

private def p676 : Checked t237 3071231 :=
  ⟨bo (L:=3071231) p665.exclusion p675.exclusion⟩

private def p677 : Checked t237 2729984 :=
  ⟨bj p676.exclusion⟩

private def p678 : Checked t237 2729983 :=
  ⟨bm (L:=2729983) p664.exclusion p677.exclusion⟩

private def p679 : Checked t237 2551104 :=
  ⟨bj p678.exclusion⟩

private def p680 : Checked t237 2551103 :=
  ⟨bo (L:=2551103) p663.exclusion p679.exclusion⟩

private def p681 : Checked t237 2373248 :=
  ⟨bj p680.exclusion⟩

private def p682 : Checked t238 2551104 :=
  ⟨bt 13 0x1019909026509999⟩

private def p683 : Checked t239 2551104 :=
  ⟨bt 33 0x4490992424642644664990242596644641991026642409999090266642409990909099990909099999090266441990644099424199659999026424664199902642499099990264191996664249094099091996640990264065909099666599⟩

private def p684 : Checked t239 2551103 :=
  ⟨bo (L:=2551103) p682.exclusion p683.exclusion⟩

private def p685 : Checked t239 2373248 :=
  ⟨bj p684.exclusion⟩

private def p686 : Checked t239 2373247 :=
  ⟨bm (L:=2373247) p681.exclusion p685.exclusion⟩

private def p687 : Checked t239 1048574 :=
  ⟨bj p686.exclusion⟩

private def p688 : Checked t240 1048574 :=
  ⟨bt 24 0x44919099242419909909066642426665064164251241900999664096666659⟩

private def p689 : Checked t240 1048573 :=
  ⟨bm (L:=1048573) p687.exclusion p688.exclusion⟩

private def p690 : Checked t240 566912 :=
  ⟨bj p689.exclusion⟩

private def p691 : Checked t240 566911 :=
  ⟨bm (L:=566911) p662.exclusion p690.exclusion⟩

private def p692 : Checked t240 524288 :=
  ⟨bj p691.exclusion⟩

private def p693 : Checked t241 524288 :=
  ⟨bt 15 0x4419401999659⟩

private def p694 : Checked t241 524287 :=
  ⟨bm (L:=524287) p692.exclusion p693.exclusion⟩

private def p695 : Checked t241 459792 :=
  ⟨bj p694.exclusion⟩

private def p696 : Checked t241 459791 :=
  ⟨bo (L:=459791) p661.exclusion p695.exclusion⟩

private def p697 : Checked t241 408704 :=
  ⟨bj p696.exclusion⟩

private def p698 : Checked t241 408703 :=
  ⟨bm (L:=408703) p660.exclusion p697.exclusion⟩

private def p699 : Checked t241 333738 :=
  ⟨bj p698.exclusion⟩

private def p700 : Checked t241 333737 :=
  ⟨bo (L:=333737) p659.exclusion p699.exclusion⟩

private def p701 : Checked t241 294912 :=
  ⟨bj p700.exclusion⟩

private def p702 : Checked t241 294911 :=
  ⟨bo (L:=294911) p658.exclusion p701.exclusion⟩

private def p703 : Checked t241 131072 :=
  ⟨bj p702.exclusion⟩

private def p704 : Checked t242 507902 :=
  ⟨bt 22 0x11491092451096590966491999⟩

private def p705 : Checked t243 507902 :=
  ⟨bt 34 0x11026419940906665909244641909909900999990924906644249909909909999064999064424906666424266424199901990666424914190259942509099666409659914251406666641640966590909942416649999246649999⟩

private def p706 : Checked t243 507901 :=
  ⟨bm (L:=507901) p704.exclusion p705.exclusion⟩

private def p707 : Checked t243 253952 :=
  ⟨bj p706.exclusion⟩

private def p708 : Checked t244 253952 :=
  ⟨bt 18 0x10264026664091025999419165999⟩

private def p709 : Checked t244 253951 :=
  ⟨bm (L:=253951) p707.exclusion p708.exclusion⟩

private def p710 : Checked t244 210944 :=
  ⟨bj p709.exclusion⟩

private def p711 : Checked t245 210944 :=
  ⟨bt 32 0x102649099026426640990666444266419064449116666664242466424999090099640990902664242424095996640966665991096424240199666426424999999⟩

private def p712 : Checked t245 210943 :=
  ⟨bm (L:=210943) p710.exclusion p711.exclusion⟩

private def p713 : Checked t245 131072 :=
  ⟨bj p712.exclusion⟩

private def p714 : Checked t245 131071 :=
  ⟨bm (L:=131071) p703.exclusion p713.exclusion⟩

private def p715 : Checked t245 18542 :=
  ⟨bj p714.exclusion⟩

private def p716 : Checked t246 21024 :=
  ⟨bt 30 0x109090999090902666640990266426424099099909241642590256599990241999042424099909099266590640665199999199942464242644991425642426599095999⟩

private def p717 : Checked t247 23994 :=
  ⟨bt 16 0x409909245026599902590109965999⟩

private def p718 : Checked t248 24768 :=
  ⟨bt 20 0x4490990900999990909900999909424266640990902666419466664242426642506499901099664999094196409964199019999⟩

private def p719 : Checked t249 50222 :=
  ⟨bt 31 0x409902664445009994242650264249964242659999990242642650909910999999009906425999916459⟩

private def p720 : Checked t250 7231968 :=
  ⟨bt 8 0x450959⟩

private def p721 : Checked t251 7593984 :=
  ⟨bt 18 0x11090964099066499919109659⟩

private def p722 : Checked t252 15069312 :=
  ⟨bt 16 0x10641009965999⟩

private def p723 : Checked t253 16777184 :=
  ⟨bt 28 0x10924264902642664241266426416444109665966664191241909999902591094099090666419096666644099424265199991090964242642419199996464096599142426419066641909119999664250264242665999⟩

private def p724 : Checked t254 16777184 :=
  ⟨bt 16 0x1090266419026664092664249092642409990905999909119999⟩

private def p725 : Checked t254 16777183 :=
  ⟨bm (L:=16777183) p723.exclusion p724.exclusion⟩

private def p726 : Checked t254 15069312 :=
  ⟨bj p725.exclusion⟩

private def p727 : Checked t254 15069311 :=
  ⟨bo (L:=15069311) p722.exclusion p726.exclusion⟩

private def p728 : Checked t254 7593984 :=
  ⟨bj p727.exclusion⟩

private def p729 : Checked t254 7593983 :=
  ⟨bo (L:=7593983) p721.exclusion p728.exclusion⟩

private def p730 : Checked t254 7231968 :=
  ⟨bj p729.exclusion⟩

private def p731 : Checked t254 7231967 :=
  ⟨bo (L:=7231967) p720.exclusion p730.exclusion⟩

private def p732 : Checked t254 524288 :=
  ⟨bj p731.exclusion⟩

private def p733 : Checked t255 524288 :=
  ⟨bt 4 0x45⟩

private def p734 : Checked t255 524287 :=
  ⟨bm (L:=524287) p732.exclusion p733.exclusion⟩

private def p735 : Checked t255 131072 :=
  ⟨bj p734.exclusion⟩

private def p736 : Checked t256 131072 :=
  ⟨bt 10 0x109099026499⟩

private def p737 : Checked t256 131071 :=
  ⟨bm (L:=131071) p735.exclusion p736.exclusion⟩

private def p738 : Checked t256 63488 :=
  ⟨bj p737.exclusion⟩

private def p739 : Checked t257 63488 :=
  ⟨bt 32 0x42419919109924240999910992424199064059999990259990909099909400996649990242516664640941906659902642444065999990640909026665666424466449419090999090990902666650924666640644266566659999⟩

private def p740 : Checked t257 63487 :=
  ⟨bm (L:=63487) p738.exclusion p739.exclusion⟩

private def p741 : Checked t257 50222 :=
  ⟨bj p740.exclusion⟩

private def p742 : Checked t257 50221 :=
  ⟨bm (L:=50221) p719.exclusion p741.exclusion⟩

private def p743 : Checked t257 25112 :=
  ⟨bj p742.exclusion⟩

private def p744 : Checked t258 3616128 :=
  ⟨bt 10 0x10409999⟩

private def p745 : Checked t259 4194272 :=
  ⟨bt 34 0x1092492446641264242659094096425049999664099090666590259664424265942566442599244924192644196590099666409964242659⟩

private def p746 : Checked t260 6142464 :=
  ⟨bt 11 0x10909909026665⟩

private def p747 : Checked t261 6428672 :=
  ⟨bt 22 0x42419906425101964099666664419641999109599⟩

private def p748 : Checked t262 6428672 :=
  ⟨bt 28 0x11191199242490649909026664249090999910990664644644919909990909909909095999090942506599924499990909909999096424199099090266642419025999912426464244419999909094066506666416599901996409905964199909599⟩

private def p749 : Checked t262 6428671 :=
  ⟨bm (L:=6428671) p747.exclusion p748.exclusion⟩

private def p750 : Checked t262 6142464 :=
  ⟨bj p749.exclusion⟩

private def p751 : Checked t262 6142463 :=
  ⟨bo (L:=6142463) p746.exclusion p750.exclusion⟩

private def p752 : Checked t262 4194272 :=
  ⟨bj p751.exclusion⟩

private def p753 : Checked t262 4194271 :=
  ⟨bm (L:=4194271) p745.exclusion p752.exclusion⟩

private def p754 : Checked t262 3616128 :=
  ⟨bj p753.exclusion⟩

private def p755 : Checked t262 3616127 :=
  ⟨bo (L:=3616127) p744.exclusion p754.exclusion⟩

private def p756 : Checked t262 131072 :=
  ⟨bj p755.exclusion⟩

private def p757 : Checked t263 149504 :=
  ⟨bt 16 0x10641991245026664664259⟩

private def p758 : Checked t264 226008 :=
  ⟨bt 17 0x409110942426599999⟩

private def p759 : Checked t265 253952 :=
  ⟨bt 33 0x110642494190266402599666402665990946424909099904999099124919126446491166419990999090990990909099666424250942465065025999999242466644924912641259644992449119642506590265999025666426664240266659⟩

private def p760 : Checked t266 253952 :=
  ⟨bt 12 0x104664091099999⟩

private def p761 : Checked t266 253951 :=
  ⟨bm (L:=253951) p759.exclusion p760.exclusion⟩

private def p762 : Checked t266 226008 :=
  ⟨bj p761.exclusion⟩

private def p763 : Checked t266 226007 :=
  ⟨bo (L:=226007) p758.exclusion p762.exclusion⟩

private def p764 : Checked t266 149504 :=
  ⟨bj p763.exclusion⟩

private def p765 : Checked t266 149503 :=
  ⟨bm (L:=149503) p757.exclusion p764.exclusion⟩

private def p766 : Checked t266 131072 :=
  ⟨bj p765.exclusion⟩

private def p767 : Checked t266 131071 :=
  ⟨bm (L:=131071) p756.exclusion p766.exclusion⟩

private def p768 : Checked t266 52322 :=
  ⟨bj p767.exclusion⟩

private def p769 : Checked t267 56502 :=
  ⟨bt 12 0x4090266649⟩

private def p770 : Checked t268 63488 :=
  ⟨bt 25 0x11099096406649911424249126640966590199026651999091909645094666424945999919⟩

private def p771 : Checked t269 73728 :=
  ⟨bt 15 0x10099909419199902651990095999⟩

private def p772 : Checked t270 73728 :=
  ⟨bt 37 0x10119990426640999109909066419040925966666664090266642426409911049966641026642409990902664066409641966666419090906666419009946664591664192419991106664242656666442409996599999⟩

private def p773 : Checked t270 73727 :=
  ⟨bo (L:=73727) p771.exclusion p772.exclusion⟩

private def p774 : Checked t270 63488 :=
  ⟨bj p773.exclusion⟩

private def p775 : Checked t270 63487 :=
  ⟨bm (L:=63487) p770.exclusion p774.exclusion⟩

private def p776 : Checked t270 56502 :=
  ⟨bj p775.exclusion⟩

private def p777 : Checked t270 56501 :=
  ⟨bo (L:=56501) p769.exclusion p776.exclusion⟩

private def p778 : Checked t270 52322 :=
  ⟨bj p777.exclusion⟩

private def p779 : Checked t270 52321 :=
  ⟨bm (L:=52321) p768.exclusion p778.exclusion⟩

private def p780 : Checked t270 26162 :=
  ⟨bj p779.exclusion⟩

private def p781 : Checked t271 26162 :=
  ⟨bt 28 0x109099099099026426426640990990266419910266409990199999094259909100999990026666440902666664096409944405966466664259066659⟩

private def p782 : Checked t271 26161 :=
  ⟨bm (L:=26161) p780.exclusion p781.exclusion⟩

private def p783 : Checked t271 25112 :=
  ⟨bj p782.exclusion⟩

private def p784 : Checked t271 25111 :=
  ⟨bm (L:=25111) p743.exclusion p783.exclusion⟩

private def p785 : Checked t271 24768 :=
  ⟨bj p784.exclusion⟩

private def p786 : Checked t271 24767 :=
  ⟨bo (L:=24767) p718.exclusion p785.exclusion⟩

private def p787 : Checked t271 23994 :=
  ⟨bj p786.exclusion⟩

private def p788 : Checked t271 23993 :=
  ⟨bo (L:=23993) p717.exclusion p787.exclusion⟩

private def p789 : Checked t271 21024 :=
  ⟨bj p788.exclusion⟩

private def p790 : Checked t271 21023 :=
  ⟨bo (L:=21023) p716.exclusion p789.exclusion⟩

private def p791 : Checked t271 18542 :=
  ⟨bj p790.exclusion⟩

private def p792 : Checked t271 18541 :=
  ⟨bm (L:=18541) p715.exclusion p791.exclusion⟩

private def p793 : Checked t271 18288 :=
  ⟨bj p792.exclusion⟩

private def p794 : Checked t271 18287 :=
  ⟨bo (L:=18287) p657.exclusion p793.exclusion⟩

private def p795 : Checked t271 16382 :=
  ⟨bj p794.exclusion⟩

private def p796 : Checked t272 50222 :=
  ⟨bt 40 0x1026424264240999990900999902640241999664192666425026499016406659909999019025909109002659409909094266650942664266666666640199990902409409942666666640991026409640640666599966409909024096640994666665999⟩

private def p797 : Checked t273 50222 :=
  ⟨bt 24 0x4240664024099999994190242666425026416664059104096666666659⟩

private def p798 : Checked t273 50221 :=
  ⟨bm (L:=50221) p796.exclusion p797.exclusion⟩

private def p799 : Checked t273 25112 :=
  ⟨bj p798.exclusion⟩

private def p800 : Checked t274 25112 :=
  ⟨bt 9 0x424242665⟩

private def p801 : Checked t274 25111 :=
  ⟨bm (L:=25111) p799.exclusion p800.exclusion⟩

private def p802 : Checked t274 18288 :=
  ⟨bj p801.exclusion⟩

private def p803 : Checked t275 18542 :=
  ⟨bt 39 0x1119090999425002666596424026640240999999940990241999909406641091091025666666500066665900265665999991102419996442402659990099641999166651666596409959⟩

private def p804 : Checked t276 21024 :=
  ⟨bt 31 0x42509406659002666409099909009999026409106599990244259991425006599999999940026666519999⟩

private def p805 : Checked t277 23994 :=
  ⟨bt 17 0x4250942402426666599⟩

private def p806 : Checked t278 24768 :=
  ⟨bt 30 0x1090994250199640026666402409999900999090990640199990099910265065999999994090999002666510964599901902640964409099666666506599999⟩

private def p807 : Checked t279 131072 :=
  ⟨bt 32 0x44642526419066510994459909099409924264426424509666419094259999049909425910665199991124259912425910964999109990941964459119126499914259991065926659991066419942405999999⟩

private def p808 : Checked t280 131072 :=
  ⟨bt 33 0x412640099999011999106409664516666440990665919991241910990644196666424410265409909166424646659999999019919064259065999101964599906599⟩

private def p809 : Checked t280 131071 :=
  ⟨bm (L:=131071) p807.exclusion p808.exclusion⟩

private def p810 : Checked t280 52322 :=
  ⟨bj p809.exclusion⟩

private def p811 : Checked t281 52322 :=
  ⟨bt 29 0x11064426424099902642419999999026409909066419019999990650090965991991100999026506466664240990640966664099064664191999990426666664426424199090266664490642441265999006599990250666645999⟩

private def p812 : Checked t281 52321 :=
  ⟨bm (L:=52321) p810.exclusion p811.exclusion⟩

private def p813 : Checked t281 50222 :=
  ⟨bj p812.exclusion⟩

private def p814 : Checked t282 63488 :=
  ⟨bt 25 0x442642419906402666664490640990644259999102599990191066664241942409959999906504259096644196644196645064099925999042599451099442499999999⟩

private def p815 : Checked t283 262112 :=
  ⟨bt 29 0x442505900650909909026665966659142666425094194259999⟩

private def p816 : Checked t284 262112 :=
  ⟨bt 40 0x1026424250099966425090242664409910241665999999640190266665025910651999991425025900902665090990909990906641910666665966659142510966445999990941940959459096666666440265909440966666440966599⟩

private def p817 : Checked t284 262111 :=
  ⟨bm (L:=262111) p815.exclusion p816.exclusion⟩

private def p818 : Checked t284 253952 :=
  ⟨bj p817.exclusion⟩

private def p819 : Checked t285 253952 :=
  ⟨bt 25 0x10026665024264509099640994259999090994250902666424265199026509025665990906640265919909264599999⟩

private def p820 : Checked t285 253951 :=
  ⟨bm (L:=253951) p818.exclusion p819.exclusion⟩

private def p821 : Checked t285 131072 :=
  ⟨bj p820.exclusion⟩

private def p822 : Checked t286 131072 :=
  ⟨bt 16 0x40266409909066419009999999⟩

private def p823 : Checked t286 131071 :=
  ⟨bm (L:=131071) p821.exclusion p822.exclusion⟩

private def p824 : Checked t286 73728 :=
  ⟨bj p823.exclusion⟩

private def p825 : Checked t287 73728 :=
  ⟨bt 17 0x109042664426409909099902642419999999⟩

private def p826 : Checked t287 73727 :=
  ⟨bo (L:=73727) p824.exclusion p825.exclusion⟩

private def p827 : Checked t287 63488 :=
  ⟨bj p826.exclusion⟩

private def p828 : Checked t287 63487 :=
  ⟨bm (L:=63487) p814.exclusion p827.exclusion⟩

private def p829 : Checked t287 52322 :=
  ⟨bj p828.exclusion⟩

private def p830 : Checked t288 52322 :=
  ⟨bt 15 0x4242641904241999999⟩

private def p831 : Checked t288 52321 :=
  ⟨bm (L:=52321) p829.exclusion p830.exclusion⟩

private def p832 : Checked t288 50222 :=
  ⟨bj p831.exclusion⟩

private def p833 : Checked t288 50221 :=
  ⟨bm (L:=50221) p813.exclusion p832.exclusion⟩

private def p834 : Checked t288 26162 :=
  ⟨bj p833.exclusion⟩

private def p835 : Checked t289 26162 :=
  ⟨bt 20 0x4244264242666409641944250640666665999⟩

private def p836 : Checked t289 26161 :=
  ⟨bm (L:=26161) p834.exclusion p835.exclusion⟩

private def p837 : Checked t289 25112 :=
  ⟨bj p836.exclusion⟩

private def p838 : Checked t290 25112 :=
  ⟨bt 18 0x102426649090996410999099092424266424264099099990259999⟩

private def p839 : Checked t290 25111 :=
  ⟨bm (L:=25111) p837.exclusion p838.exclusion⟩

private def p840 : Checked t290 24768 :=
  ⟨bj p839.exclusion⟩

private def p841 : Checked t290 24767 :=
  ⟨bo (L:=24767) p806.exclusion p840.exclusion⟩

private def p842 : Checked t290 23994 :=
  ⟨bj p841.exclusion⟩

private def p843 : Checked t290 23993 :=
  ⟨bo (L:=23993) p805.exclusion p842.exclusion⟩

private def p844 : Checked t290 21024 :=
  ⟨bj p843.exclusion⟩

private def p845 : Checked t290 21023 :=
  ⟨bo (L:=21023) p804.exclusion p844.exclusion⟩

private def p846 : Checked t290 18542 :=
  ⟨bj p845.exclusion⟩

private def p847 : Checked t290 18541 :=
  ⟨bm (L:=18541) p803.exclusion p846.exclusion⟩

private def p848 : Checked t290 18288 :=
  ⟨bj p847.exclusion⟩

private def p849 : Checked t290 18287 :=
  ⟨bo (L:=18287) p802.exclusion p848.exclusion⟩

private def p850 : Checked t290 16382 :=
  ⟨bj p849.exclusion⟩

private def p851 : Checked t290 16381 :=
  ⟨bm (L:=16381) p795.exclusion p850.exclusion⟩

private def p852 : Checked t290 14832 :=
  ⟨bj p851.exclusion⟩

private def p853 : Checked t290 14831 :=
  ⟨bo (L:=14831) p656.exclusion p852.exclusion⟩

private def p854 : Checked t290 13184 :=
  ⟨bj p853.exclusion⟩

private def p855 : Checked t290 13183 :=
  ⟨bm (L:=13183) p655.exclusion p854.exclusion⟩

private def p856 : Checked t290 10664 :=
  ⟨bj p855.exclusion⟩

private def p857 : Checked t290 10663 :=
  ⟨bm (L:=10663) p617.exclusion p856.exclusion⟩

private def p858 : Checked t290 9344 :=
  ⟨bj p857.exclusion⟩

private def p859 : Checked t290 9343 :=
  ⟨bm (L:=9343) p594.exclusion p858.exclusion⟩

private def p860 : Checked t290 8192 :=
  ⟨bj p859.exclusion⟩

private def p861 : Checked t291 9344 :=
  ⟨bt 26 0x100999024096666409992459112426650199451999096425026410999990909250099919026519990902599266666424199090199994096419990909945999⟩

private def p862 : Checked t292 9344 :=
  ⟨bt 25 0x4066492492490990649249126402666640990099991264909510996642426424266509099641914066409664424466666640424246666666406640964099665999⟩

private def p863 : Checked t292 9343 :=
  ⟨bm (L:=9343) p861.exclusion p862.exclusion⟩

private def p864 : Checked t292 8192 :=
  ⟨bj p863.exclusion⟩

private def p865 : Checked t292 8191 :=
  ⟨bm (L:=8191) p860.exclusion p864.exclusion⟩

private def p866 : Checked t292 7874 :=
  ⟨bj p865.exclusion⟩

private def p867 : Checked t292 7873 :=
  ⟨bm (L:=7873) p220.exclusion p866.exclusion⟩

private def p868 : Checked t292 6278 :=
  ⟨bj p867.exclusion⟩

private def p869 : Checked t292 6277 :=
  ⟨bm (L:=6277) p210.exclusion p868.exclusion⟩

private def p870 : Checked t292 5504 :=
  ⟨bj p869.exclusion⟩

private def p871 : Checked t292 5503 :=
  ⟨bm (L:=5503) p203.exclusion p870.exclusion⟩

private def p872 : Checked t292 4464 :=
  ⟨bj p871.exclusion⟩

private def p873 : Checked t292 4463 :=
  ⟨bo (L:=4463) p175.exclusion p872.exclusion⟩

private def p874 : Checked t292 128 :=
  ⟨bj p873.exclusion⟩

private def p875 : Checked t293 128 :=
  ⟨bt 4 0x45⟩

private def p876 : Checked t293 127 :=
  ⟨bm (L:=127) p874.exclusion p875.exclusion⟩

private def p877 : Checked t293 104 :=
  ⟨bj p876.exclusion⟩

private def p878 : Checked t294 104 :=
  ⟨bt 7 0x10499⟩

private def p879 : Checked t294 103 :=
  ⟨bm (L:=103) p877.exclusion p878.exclusion⟩

private def p880 : Checked t294 74 :=
  ⟨bj p879.exclusion⟩

private def p881 : Checked t295 74 :=
  ⟨bt 7 0x424199⟩

private def p882 : Checked t295 73 :=
  ⟨bm (L:=73) p880.exclusion p881.exclusion⟩

private def p883 : Checked t295 72 :=
  ⟨bj p882.exclusion⟩

private def p884 : Checked t295 71 :=
  ⟨bo (L:=71) p174.exclusion p883.exclusion⟩

private def p885 : Checked t295 62 :=
  ⟨bj p884.exclusion⟩

private def p886 : Checked t295 61 :=
  ⟨bm (L:=61) p173.exclusion p885.exclusion⟩

private def p887 : Checked t295 44 :=
  ⟨bj p886.exclusion⟩

private def p888 : Checked t296 1952 :=
  ⟨bt 36 0x424099099902642405909419040906659999665999025645990256409099900966659090264240990909999902409999996409902426664194109991026425909025664056642599199999110990909909026644199999942465999006665266665⟩

private def p889 : Checked t297 1952 :=
  ⟨bt 13 0x42500266659⟩

private def p890 : Checked t297 1951 :=
  ⟨bm (L:=1951) p888.exclusion p889.exclusion⟩

private def p891 : Checked t297 104 :=
  ⟨bj p890.exclusion⟩

private def p892 : Checked t298 1664 :=
  ⟨bt 18 0x4249246426424919909249906426490946599⟩

private def p893 : Checked t299 1664 :=
  ⟨bt 40 0x10264242642409990902666664265019900199990199144066590240999966664419009099999026424264240999990099064240666666409906599065990999906426501966640264099026424266666502659999642419919026426599⟩

private def p894 : Checked t299 1663 :=
  ⟨bm (L:=1663) p892.exclusion p893.exclusion⟩

private def p895 : Checked t299 488 :=
  ⟨bj p894.exclusion⟩

private def p896 : Checked t300 488 :=
  ⟨bt 34 0x109099250902409999942424099909025666640990990909099942502404096666665901990924996664242659999⟩

private def p897 : Checked t300 487 :=
  ⟨bm (L:=487) p895.exclusion p896.exclusion⟩

private def p898 : Checked t300 128 :=
  ⟨bj p897.exclusion⟩

private def p899 : Checked t301 128 :=
  ⟨bt 3 0x11⟩

private def p900 : Checked t301 127 :=
  ⟨bm (L:=127) p898.exclusion p899.exclusion⟩

private def p901 : Checked t301 104 :=
  ⟨bj p900.exclusion⟩

private def p902 : Checked t301 103 :=
  ⟨bm (L:=103) p891.exclusion p901.exclusion⟩

private def p903 : Checked t301 74 :=
  ⟨bj p902.exclusion⟩

private def p904 : Checked t302 74 :=
  ⟨bt 11 0x424026599⟩

private def p905 : Checked t302 73 :=
  ⟨bm (L:=73) p903.exclusion p904.exclusion⟩

private def p906 : Checked t302 72 :=
  ⟨bj p905.exclusion⟩

private def p907 : Checked t303 15608 :=
  ⟨bt 7 0x419099⟩

private def p908 : Checked t304 16382 :=
  ⟨bt 14 0x10409666519⟩

private def p909 : Checked t305 131072 :=
  ⟨bt 42 0x102400999999009990264066419109096666664240966409641659199096640964065991090665906449964259909026651106490640964250265946664409942666640942509659966646419664009926599910665999⟩

private def p910 : Checked t306 131072 :=
  ⟨bt 18 0x4250900999990099940099909166640665999⟩

private def p911 : Checked t306 131071 :=
  ⟨bm (L:=131071) p909.exclusion p910.exclusion⟩

private def p912 : Checked t306 18542 :=
  ⟨bj p911.exclusion⟩

private def p913 : Checked t307 18542 :=
  ⟨bt 8 0x42495⟩

private def p914 : Checked t307 18541 :=
  ⟨bm (L:=18541) p912.exclusion p913.exclusion⟩

private def p915 : Checked t307 16382 :=
  ⟨bj p914.exclusion⟩

private def p916 : Checked t307 16381 :=
  ⟨bm (L:=16381) p908.exclusion p915.exclusion⟩

private def p917 : Checked t307 15608 :=
  ⟨bj p916.exclusion⟩

private def p918 : Checked t307 15607 :=
  ⟨bm (L:=15607) p907.exclusion p917.exclusion⟩

private def p919 : Checked t307 8192 :=
  ⟨bj p918.exclusion⟩

private def p920 : Checked t308 8192 :=
  ⟨bt 15 0x102640241996599⟩

private def p921 : Checked t308 8191 :=
  ⟨bm (L:=8191) p919.exclusion p920.exclusion⟩

private def p922 : Checked t308 1952 :=
  ⟨bj p921.exclusion⟩

private def p923 : Checked t309 1952 :=
  ⟨bt 6 0x1095⟩

private def p924 : Checked t309 1951 :=
  ⟨bm (L:=1951) p922.exclusion p923.exclusion⟩

private def p925 : Checked t309 824 :=
  ⟨bj p924.exclusion⟩

private def p926 : Checked t310 824 :=
  ⟨bt 5 0x425⟩

private def p927 : Checked t310 823 :=
  ⟨bm (L:=823) p925.exclusion p926.exclusion⟩

private def p928 : Checked t310 198 :=
  ⟨bj p927.exclusion⟩

private def p929 : Checked t311 198 :=
  ⟨bt 6 0x1065⟩

private def p930 : Checked t311 197 :=
  ⟨bo (L:=197) p928.exclusion p929.exclusion⟩

private def p931 : Checked t311 128 :=
  ⟨bj p930.exclusion⟩

private def p932 : Checked t312 128 :=
  ⟨bt 3 0x11⟩

private def p933 : Checked t312 127 :=
  ⟨bm (L:=127) p931.exclusion p932.exclusion⟩

private def p934 : Checked t312 104 :=
  ⟨bj p933.exclusion⟩

private def p935 : Checked t313 104 :=
  ⟨bt 5 0x419⟩

private def p936 : Checked t313 103 :=
  ⟨bm (L:=103) p934.exclusion p935.exclusion⟩

private def p937 : Checked t313 74 :=
  ⟨bj p936.exclusion⟩

private def p938 : Checked t314 74 :=
  ⟨bt 6 0x109099⟩

private def p939 : Checked t314 73 :=
  ⟨bm (L:=73) p937.exclusion p938.exclusion⟩

private def p940 : Checked t314 72 :=
  ⟨bj p939.exclusion⟩

private def p941 : Checked t314 71 :=
  ⟨bo (L:=71) p906.exclusion p940.exclusion⟩

private def p942 : Checked t314 62 :=
  ⟨bj p941.exclusion⟩

private def p943 : Checked t315 62 :=
  ⟨bt 11 0x409909099902642419999⟩

private def p944 : Checked t315 61 :=
  ⟨bm (L:=61) p942.exclusion p943.exclusion⟩

private def p945 : Checked t315 44 :=
  ⟨bj p944.exclusion⟩

private def p946 : Checked t315 43 :=
  ⟨bm (L:=43) p887.exclusion p945.exclusion⟩

private def p947 : Checked t315 38 :=
  ⟨bj p946.exclusion⟩

private def p948 : Checked t316 5504 :=
  ⟨bt 26 0x424400999090909100999999999665⟩

private def p949 : Checked t317 154592 :=
  ⟨bt 25 0x4240966406641640599664026590909946666406591991002665991009996645094666442519990264265990599⟩

private def p950 : Checked t318 154592 :=
  ⟨bt 35 0x109009990910266666402642409664440965964409659425096666666419026426419102596642510902599199999025906509110950642419996666599109666640990990259094259964096502642409666512559909090259664466666444096596599⟩

private def p951 : Checked t318 154591 :=
  ⟨bm (L:=154591) p949.exclusion p950.exclusion⟩

private def p952 : Checked t318 131072 :=
  ⟨bj p951.exclusion⟩

private def p953 : Checked t319 262112 :=
  ⟨bt 29 0x106402664099910901999902419999909026424419096666642419906425919999902640999090264240666666409909110919966441646666419096641916411999096646664019994099642599⟩

private def p954 : Checked t320 262112 :=
  ⟨bt 19 0x424026640026666664009990240999909106641919999999⟩

private def p955 : Checked t320 262111 :=
  ⟨bm (L:=262111) p953.exclusion p954.exclusion⟩

private def p956 : Checked t320 154592 :=
  ⟨bj p955.exclusion⟩

private def p957 : Checked t321 154592 :=
  ⟨bt 12 0x11242409990909999⟩

private def p958 : Checked t321 154591 :=
  ⟨bm (L:=154591) p956.exclusion p957.exclusion⟩

private def p959 : Checked t321 131072 :=
  ⟨bj p958.exclusion⟩

private def p960 : Checked t321 131071 :=
  ⟨bm (L:=131071) p952.exclusion p959.exclusion⟩

private def p961 : Checked t321 125003 :=
  ⟨bj p960.exclusion⟩

private def p962 : Checked t321 15584 :=
  ⟨bj p961.exclusion⟩

private def p963 : Checked t322 15584 :=
  ⟨bt 42 0x11090909990909900999009990266424190909419066510909942419965909099599999910590909066642466419199666641909024099966425419190959999094099666640641942464666666659⟩

private def p964 : Checked t322 15583 :=
  ⟨bm (L:=15583) p962.exclusion p963.exclusion⟩

private def p965 : Checked t322 8192 :=
  ⟨bj p964.exclusion⟩

private def p966 : Checked t323 8192 :=
  ⟨bt 10 0x4409599⟩

private def p967 : Checked t323 8191 :=
  ⟨bm (L:=8191) p965.exclusion p966.exclusion⟩

private def p968 : Checked t323 5504 :=
  ⟨bj p967.exclusion⟩

private def p969 : Checked t323 5503 :=
  ⟨bm (L:=5503) p948.exclusion p968.exclusion⟩

private def p970 : Checked t323 4832 :=
  ⟨bj p969.exclusion⟩

private def p971 : Checked t324 4832 :=
  ⟨bt 14 0x409900959095999⟩

private def p972 : Checked t324 4831 :=
  ⟨bm (L:=4831) p970.exclusion p971.exclusion⟩

private def p973 : Checked t324 824 :=
  ⟨bj p972.exclusion⟩

private def p974 : Checked t325 824 :=
  ⟨bt 3 0x11⟩

private def p975 : Checked t325 823 :=
  ⟨bm (L:=823) p973.exclusion p974.exclusion⟩

private def p976 : Checked t325 488 :=
  ⟨bj p975.exclusion⟩

private def p977 : Checked t326 488 :=
  ⟨bt 7 0x10259⟩

private def p978 : Checked t326 487 :=
  ⟨bm (L:=487) p976.exclusion p977.exclusion⟩

private def p979 : Checked t326 152 :=
  ⟨bj p978.exclusion⟩

private def p980 : Checked t327 152 :=
  ⟨bt 5 0x425⟩

private def p981 : Checked t327 151 :=
  ⟨bm (L:=151) p979.exclusion p980.exclusion⟩

private def p982 : Checked t327 128 :=
  ⟨bj p981.exclusion⟩

private def p983 : Checked t328 128 :=
  ⟨bt 4 0x109⟩

private def p984 : Checked t328 127 :=
  ⟨bm (L:=127) p982.exclusion p983.exclusion⟩

private def p985 : Checked t328 104 :=
  ⟨bj p984.exclusion⟩

private def p986 : Checked t329 104 :=
  ⟨bt 6 0x4099⟩

private def p987 : Checked t329 103 :=
  ⟨bm (L:=103) p985.exclusion p986.exclusion⟩

private def p988 : Checked t329 72 :=
  ⟨bj p987.exclusion⟩

private def p989 : Checked t330 72 :=
  ⟨bt 8 0x4240999⟩

private def p990 : Checked t330 71 :=
  ⟨bo (L:=71) p988.exclusion p989.exclusion⟩

private def p991 : Checked t330 62 :=
  ⟨bj p990.exclusion⟩

private def p992 : Checked t331 62 :=
  ⟨bt 8 0x11099090999⟩

private def p993 : Checked t331 61 :=
  ⟨bm (L:=61) p991.exclusion p992.exclusion⟩

private def p994 : Checked t331 44 :=
  ⟨bj p993.exclusion⟩

private def p995 : Checked t332 44 :=
  ⟨bt 10 0x442640990909999⟩

private def p996 : Checked t332 43 :=
  ⟨bm (L:=43) p994.exclusion p995.exclusion⟩

private def p997 : Checked t332 38 :=
  ⟨bj p996.exclusion⟩

private def p998 : Checked t332 37 :=
  ⟨bm (L:=37) p947.exclusion p997.exclusion⟩

private def p999 : Checked t332 32 :=
  ⟨bj p998.exclusion⟩

private def p1000 : Checked t333 32 :=
  ⟨bt 14 0x4242426424099909090999999⟩

private def p1001 : Checked t333 31 :=
  ⟨bm (L:=31) p999.exclusion p1000.exclusion⟩

private def p1002 : Checked t333 20 :=
  ⟨bj p1001.exclusion⟩

private def p1003 : Checked t334 20 :=
  ⟨bt 14 0x10240640999999⟩

private def p1004 : Checked t334 19 :=
  ⟨bm (L:=19) p1002.exclusion p1003.exclusion⟩

private def p1005 : Checked t334 18 :=
  ⟨bj p1004.exclusion⟩

private def p1006 : Checked t334 17 :=
  ⟨bo (L:=17) p9.exclusion p1005.exclusion⟩

private def p1007 : Checked t334 14 :=
  ⟨bj p1006.exclusion⟩

private def p1008 : Checked t335 14 :=
  ⟨bt 23 0x1090244109999999026409900966424099909099090909425999999999⟩

private def p1009 : Checked t335 13 :=
  ⟨bm (L:=13) p1007.exclusion p1008.exclusion⟩

private def p1010 : Checked t335 12 :=
  ⟨bj p1009.exclusion⟩

private def p1011 : Checked t336 12 :=
  ⟨bt 22 0x4242642402499999092411099999092409909099090902666406640990909999999999⟩

private def p1012 : Checked t336 11 :=
  ⟨bm (L:=11) p1010.exclusion p1011.exclusion⟩

private def p1013 : Checked t336 8 :=
  ⟨bj p1012.exclusion⟩

private def p1014 : Checked t337 8 :=
  ⟨bt 4 0x109⟩

private def p1015 : Checked t337 7 :=
  ⟨bm (L:=7) p1013.exclusion p1014.exclusion⟩

private def p1016 : Checked t337 6 :=
  ⟨bj p1015.exclusion⟩

private def p1017 : Checked t338 6 :=
  ⟨bt 10 0x400990999⟩

private def p1018 : Checked t338 5 :=
  ⟨bm (L:=5) p1016.exclusion p1017.exclusion⟩


theorem root : Block o (s [] []) 5 := p1018.exclusion
end Search243.OneLock.Double

namespace Search243.OneLock
open Finset LockCheck

theorem double_gap {Q : Finset ℕ} {d : ℕ} (res : Family.Support (2^90) Q {d})
    (cd : (d+1).factorization 3 = 2) : False := by
  have accepted (p : ℕ) (hp : p ∈ Q) : DoubleChargeScreen.reject p = false := by
    obtain ⟨pr,_,ex⟩ := res.allowed p hp
    simp only [mem_insert,mem_singleton,not_or] at ex
    exact DoubleChargeScreen.reject_false pr ex.1 ex.2.1 ex.2.2
  exact closeBlock (fast_agrees _ _ _) res cd accepted Double.root

end Search243.OneLock

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1.H2 := by
  apply OMA.CompositeOneNumerical.second_child
  · intro Q d val support
    exact Search243.OneLock.double_gap support val
  · intro Q d val support
    exact Search243.OneLock.high_gap support (by omega)
  · intro Q d val support
    exact Search243.OneLock.high_gap support (by omega)
