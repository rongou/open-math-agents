import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Rexarrior
-- Uses: @artemmaksov PR #52639 (fixed-prime and square-tail estimates),
-- @kaleidoKurt (maximal-block and budget estimates), and Jared Whalen's
-- sc lemma in R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R2.
/-!
Agent: OpenResearch | Codex
Model: GPT-6.2 Astra high
The disjoint-window quotient recovers each progression index from a bad site.
For a divisor p of the site, translating by i < p preserves each active carry.
The repeated-prime bound works for all p once its unused lower cutoff is removed.
-/
namespace P
open Finset
open scoped Classical

/-- Reducing one less than a multiple gives the largest available residue. -/
theorem pm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem mb {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pm (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem pg (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem db {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem sp (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem st (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=sp N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Specialized to a single positive site: the large-square tail costs at most X/T. -/
theorem ss (X T : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ X/T ∧ ∀ x < X, 0 < x → ∀ p > T, p^2 ∣ x → x ∈ E := by
  let line := fun j : ℕ => (Icc 1 (X/(T+j+1)^2)).image ((T+j+1)^2 * ·)
  refine ⟨(range X).biUnion line, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ range X, (line j).card := card_biUnion_le
      _ ≤ ∑ j ∈ range X, X/(T+j+1)^2 := sum_le_sum fun j _ => by
        simpa [line, Nat.card_Icc] using
          (card_image_le (s := Icc 1 (X/(T+j+1)^2)) (f := ((T+j+1)^2 * ·)))
      _ ≤ X/T := (Nat.le_add_right _ _).trans (st X T X hT)
  · intro x hx hpos p hp hd
    have pp := Nat.le_of_dvd hpos ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
    let j := p-(T+1)
    have ej : T+j+1 = p := by dsimp [j]; omega
    apply mem_biUnion.mpr
    refine ⟨j, mem_range.mpr (by dsimp [j]; omega), ?_⟩
    dsimp [line]; rw [ej]
    exact mem_image.mpr ⟨x/p^2, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos (by omega : 0 < p) 2),
      Nat.div_le_div_right hx.le⟩, (Nat.mul_comm ..).trans (Nat.div_mul_cancel hd)⟩

def O (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

theorem oc {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (O q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (O q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (O q j)
    have bound : ((range (d*q^(j+1))).filter (O q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

theorem fc {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := pg (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) = (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
      (range (d*q^j)).filter (O q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (mb (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (oc hq j d)
  have twice := Nat.mul_le_mul_left (2*C) count
  have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
    simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
  have dd : d*q^j ≤ N+q^j := by
    dsimp [d]
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
  have tot := twice.trans (scale.trans dd)
  rw [Nat.mul_assoc] at tot
  exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

def F (p x : ℕ) : Prop :=
  0 < x ∧ p.Prime ∧ x.centralBinom.factorization p < x.factorization p

theorem fr (p C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (F p)).card ≤ X := by
  by_cases hp : p.Prime
  · let k := 2*C+1
    let q := p^k
    have hq : 2*C ≤ q := (show 2*C ≤ k by dsimp [k]; omega).trans (Nat.lt_pow_self hp.one_lt).le
    obtain ⟨L,low⟩ := fc hp k (2*C) (by dsimp [k]; omega)
    refine ⟨L, fun X hX => ?_⟩
    let high := (Icc 1 (X/q)).image (q*·)
    have budget : 2*C*high.card ≤ X := calc
      _ ≤ 2*C*(X/q) := Nat.mul_le_mul_left _ (by simpa [high, Nat.card_Icc] using
            (card_image_le (s := Icc 1 (X/q)) (f := (q*·))))
      _ ≤ q*(X/q) := Nat.mul_le_mul_right _ hq
      _ ≤ X := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self X q
    apply db _ budget (low X hX)
    apply (card_le_card ?_).trans (card_union_le high _)
    intro x hx
    obtain ⟨hr,hpos,_,hfail⟩ := mem_filter.mp hx
    by_cases hv : k ≤ x.factorization p
    · have hd : q ∣ x := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hv
      have hm := Nat.div_mul_cancel hd
      apply mem_union_left _ (mem_image.mpr ⟨x/q,mem_Icc.mpr ⟨?_,?_⟩,?_⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hpos hd) (pow_pos hp.pos k)
      · exact Nat.div_le_div_right (mem_range.mp hr).le
      · exact (Nat.mul_comm ..).trans hm
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega⟩)
  · refine ⟨0,fun X _ => ?_⟩
    have he : (range X).filter (F p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hp (mem_filter.mp hx).2.2.1
    simp [he]

theorem br (b C : ℕ) :
    ∃ L : ℕ, ∀ X ≥ L, C * ((range X).filter (fun x => ∃ p < b, F p x)).card ≤ X := by
  induction b generalizing C with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨L,hL⟩ := ih (2*C)
    obtain ⟨M,hM⟩ := fr b (2*C)
    refine ⟨max L M, fun X hX => ?_⟩
    apply db _ (hL X ((le_max_left ..).trans hX)) (hM X ((le_max_right ..).trans hX))
    apply (card_le_card ?_).trans (card_union_le _ _)
    intro x hx
    obtain ⟨hr,p,hp,h⟩ := mem_filter.mp hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,hlt,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

/-- Endpoints with a deficient repeated prime have upper density zero. -/
theorem rr (C : ℕ) : ∃ L : ℕ, ∀ X ≥ L,
    C * ((range X).filter (fun x => 0 < x ∧ ∃ p : ℕ, p.Prime ∧ p^2 ∣ x ∧
      x.centralBinom.factorization p < x.factorization p)).card ≤ X := by
  let T := 2*C+1
  obtain ⟨L,bounded⟩ := br (T+1) (2*C)
  refine ⟨L,fun X hX => ?_⟩
  obtain ⟨E,hcard,cover⟩ := ss X T (by dsimp [T]; omega)
  have budget : 2*C*E.card ≤ X := calc
    _ ≤ 2*C*(X/T) := Nat.mul_le_mul_left _ hcard
    _ ≤ T*(X/T) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
    _ ≤ X := by simpa only [Nat.mul_comm T] using Nat.div_mul_le_self X T
  apply db _ (bounded X hX) budget
  apply (card_le_card ?_).trans (card_union_le _ E)
  intro x hx
  obtain ⟨hr,hpos,p,hp,hsq,hfail⟩ := mem_filter.mp hx
  by_cases hcut : p ≤ T
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,by omega,hpos,hp,hfail⟩)
  · exact mem_union_right _ (cover x (mem_range.mp hr) hpos p (by omega) hsq)

theorem sc {p t i j : ℕ} (hp : p.Prime) (div : p∣t)
    (hi : i<p) (hj : 1≤j) (hc : p^j≤2*(t%p^j)) : p^j≤2*((t+i)%p^j) := by
  have pb : p∣p^j := dvd_pow_self p (by omega)
  have dr : p∣t%p^j := (Nat.dvd_mod_iff pb).2 div
  obtain ⟨a,ha⟩ := dr
  obtain ⟨b,hb⟩ := pb
  have lt := Nat.mod_lt t (pow_pos hp.pos j)
  have ab : a<b := by
    by_contra! h
    have h' := Nat.mul_le_mul_left p h
    omega
  have l : t%p^j+i < p^j := by
    have cut := Nat.mul_le_mul_left p (show a+1≤b by omega)
    rw [Nat.mul_succ] at cut
    omega
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a:=i) (by
    have hp' := Nat.le_of_dvd (pow_pos hp.pos j) (dvd_pow_self p (by omega : j≠0))
    omega : i < p^j), Nat.mod_eq_of_lt l]
  omega

noncomputable def cc (p n : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p (n+n)+1)).filter fun j => p^j ≤ n%p^j+n%p^j).card

theorem cm {p x i : ℕ} (hp : p.Prime) (hd : p∣x) (hi : i<p) :
    x.centralBinom.factorization p ≤ cc p (x+i) := by
  have hlog : Nat.log p (x+x) < Nat.log p ((x+i)+(x+i))+1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp hlog]
  apply card_le_card
  intro j hj
  obtain ⟨hr,hh⟩ := mem_filter.mp hj
  have hstep := sc hp hd hi (mem_Ico.mp hr).1 (by simpa only [two_mul] using hh)
  exact mem_filter.mpr ⟨hr,by simpa only [two_mul] using hstep⟩

noncomputable def rs (X : ℕ) : Finset ℕ := (range X).filter fun x =>
  0<x ∧ ∃ p : ℕ, p.Prime ∧ p^2 ∣ x ∧ x.centralBinom.factorization p < x.factorization p

theorem wc (k M N : ℕ) (hk : k+1<M) :
  ((Icc 1 N).filter (fun t => ∃ p : ℕ, p.Prime ∧ k+1<p ∧ ∃ i≤k,
    2 ≤ (t*M-1-i).factorization p ∧ cc p (t*M-1) < (t*M-1-i).factorization p)).card ≤
    (rs (N*M)).card := by
  classical
  apply (card_le_card (t := (rs (N*M)).image (fun x => x/M+1)) ?_).trans card_image_le
  intro t ht
  obtain ⟨ht,p,hp,hpk,i,hi,hsq,hbad⟩ := mem_filter.mp ht
  obtain ⟨ht1,htN⟩ := mem_Icc.mp ht
  have hM : 0 < M := by omega
  have hmin := Nat.le_mul_of_pos_left M (by omega : 0<t)
  have hmax := Nat.mul_le_mul_right M htN
  let x := t*M-1-i
  have hx : 0<x := by dsimp [x]; omega
  have hX : x<N*M := by dsimp [x]; omega
  have hxend : x+i=t*M-1 := by dsimp [x]; omega
  have hpp : p^2 ∣ x := (hp.pow_dvd_iff_le_factorization hx.ne').mpr hsq
  have hd := (dvd_pow_self p (by decide : 2≠0)).trans hpp
  have hmono := cm hp hd (by omega : i<p)
  rw [hxend] at hmono
  have hxrad : x = M*(t-1)+(M-1-i) := by
    dsimp [x]
    have heq : t=t-1+1 := by omega
    conv_lhs => rw [heq,Nat.add_mul,one_mul,Nat.mul_comm (t-1) M]
    omega
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hX,hx,p,hp,hpp,hmono.trans_lt hbad⟩,?_⟩
  rw [hxrad,Nat.mul_add_div hM,Nat.div_eq_of_lt (by omega : M-1-i<M),add_zero]
  omega

end P

open P Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro k M hk hM hsmall
  have powM := Nat.le_of_dvd hM (hsmall 2 Nat.prime_two (by omega))
  have hwidth : k+1<M := (show k+1 < 2^(k+1) from Nat.lt_pow_self (by decide : 1<2)).trans_le powM
  obtain ⟨L,hL⟩ := rr (3*M)
  refine ⟨max L 1,?_⟩
  intro N hN
  have hX : L≤N*M := (show L≤N by omega).trans (Nat.le_mul_of_pos_right N hM)
  have h := hL (N*M) hX
  change 3*M*(rs (N*M)).card ≤ N*M at h
  have card := wc k M N hwidth
  let b := ((Icc 1 N).filter (fun t => ∃ p : ℕ, p.Prime ∧ k+1<p ∧ ∃ i≤k,
    2 ≤ (t*M-1-i).factorization p ∧ cc p (t*M-1) < (t*M-1-i).factorization p)).card
  change 2*b < N
  change b ≤ _ at card
  have bound : 3*b ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ hM
    calc 3*b*M = 3*M*b := by ring
         _ ≤ 3*M*(rs (N*M)).card := Nat.mul_le_mul_left _ card
         _ ≤ N*M := h
  omega

