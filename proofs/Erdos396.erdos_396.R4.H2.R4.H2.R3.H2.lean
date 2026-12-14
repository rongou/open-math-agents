import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3
import Mathlib

/-! A fixed prime rarely has a deficient central-binomial valuation on a finite forward window. -/
namespace ForwardWindowDensity
open Finset
open scoped Classical

-- Carry counting from the paired-window proof for Erdős 396.
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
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
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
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

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

private def Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

private theorem omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
    ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
  induction j with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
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

private theorem few_carries {p : ℕ} (hp : p.Prime) (T C : ℕ) (ht : T ≠ 0) :
    ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter (fun n => n.centralBinom.factorization p < T)).card ≤ N := by
  let q := p^T
  have hq : 2 ≤ q := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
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
      (range (d*q^j)).filter (Omits q j) := by
    intro n hn
    obtain ⟨mem, low⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
      fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
  have count := (card_le_card incl).trans (omitting_count hq j d)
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

private def Rare (P : ℕ → Prop) : Prop := ∀ C : ℕ, ∃ A : ℕ, ∀ N ≥ A,
    C * ((range N).filter P).card ≤ N

private lemma combine {P Q R : ℕ → Prop} (hp : Rare P) (hq : Rare Q)
    (cover : ∀ x, R x → P x ∨ Q x) : Rare R := by
  intro C
  obtain ⟨a, ha⟩ := hp (2*C)
  obtain ⟨b, hb⟩ := hq (2*C)
  refine ⟨max a b, fun N hN => double_bound ?_ (ha N ((le_max_left ..).trans hN))
    (hb N ((le_max_right ..).trans hN))⟩
  apply (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hr, h⟩ := mem_filter.mp hx
  rcases cover x h with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

private lemma shift (p j D : ℕ) (hp : p.Prime) :
    Rare (fun x => x.centralBinom.factorization p < D*(x+j+1).factorization p) := by
  intro C
  let k := 8*C+1
  let q := p^k
  have hq : 8*C ≤ q := (by dsimp [k]; omega : 8*C ≤ k).trans (Nat.lt_pow_self hp.one_lt).le
  obtain ⟨a,low⟩ := few_carries hp (D*k+1) (2*C) (by omega)
  refine ⟨max a (q+j+1), fun N hN => ?_⟩
  have hlarge : q+j+1 ≤ N := (le_max_right ..).trans hN
  let high := (range N).filter (fun x => q ∣ x+j+1)
  have cnt : high.card ≤ (N+j+1)/q+1 := by
    rw [← card_range ((N+j+1)/q+1)]
    apply card_le_card_of_injOn (fun x : ℕ => (x+j+1)/q)
    · intro x hx
      have hx' := mem_range.mp (mem_filter.mp hx).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro x hx y hy he
      have h₁ := Nat.div_mul_cancel (mem_filter.mp hx).2
      have h₂ := Nat.div_mul_cancel (mem_filter.mp hy).2
      change (x+j+1)/q = (y+j+1)/q at he
      rw [he] at h₁
      omega
  have budget : 2*C*high.card ≤ N := by
    have h := Nat.mul_le_mul_right ((N+j+1)/q+1) hq
    rw [Nat.mul_add, Nat.mul_comm q, Nat.mul_one] at h
    have u := Nat.div_mul_le_self (N+j+1) q
    have v := Nat.mul_le_mul_left (2*C) cnt
    nlinarith only [h,u,v,hlarge]
  apply double_bound _ budget (low N ((le_max_left ..).trans hN))
  apply (card_le_card ?_).trans (card_union_le high _)
  intro x hx
  simp only [mem_filter] at hx
  obtain ⟨hr,h⟩ := hx
  by_cases hd : k ≤ (x+j+1).factorization p
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,(hp.pow_dvd_iff_le_factorization (by omega)).mpr hd⟩)
  · have hv := Nat.mul_le_mul_left D (le_of_lt (lt_of_not_ge hd))
    exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega⟩)

private lemma window (p L D : ℕ) (hp : p.Prime) :
    Rare (fun x => x.centralBinom.factorization p <
      D*(∏ j ∈ range L, (x+j+1)).factorization p) := by
  induction L generalizing D with
  | zero => intro C; exact ⟨0, by simp⟩
  | succ L ih =>
    apply combine (ih (2*D)) (shift p L (2*D) hp)
    intro x h
    rw [prod_range_succ, Nat.factorization_mul (by positivity) (by omega),
      Finsupp.add_apply, Nat.mul_add] at h
    by_contra! hn
    simp only [Nat.mul_assoc] at hn
    omega

private lemma finite_primes (B L : ℕ) :
    Rare (fun x => ∃ p < B, p.Prime ∧ x.centralBinom.factorization p <
      2*(∏ j ∈ range L, (x+j+1)).factorization p) := by
  induction B with
  | zero => intro C; exact ⟨0, by simp⟩
  | succ B ih =>
    by_cases hp : B.Prime
    · apply combine ih (window B L 2 hp)
      rintro x ⟨p,hp',h⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp') with hl | rfl
      · exact Or.inl ⟨p,hl,h⟩
      · exact Or.inr h.2
    · apply combine ih ih
      rintro x ⟨p,hp',h⟩
      exact Or.inl ⟨p,by have : p ≠ B := fun e => hp (e ▸ h.1); omega,h⟩

end ForwardWindowDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3.H2 := by
  intro B L c
  obtain ⟨A,h⟩ := ForwardWindowDensity.finite_primes (B+1) L c
  exact ⟨A, fun N hN => by simpa only [Nat.lt_succ_iff] using h N hN.le⟩
