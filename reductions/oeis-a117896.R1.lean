import OMAStatements.S_oeis_a117896
import Mathlib

namespace OMA.R_oeis_a117896_R1
open OMA.S_oeis_a117896 Finset

/-- Only finitely many seventh-power intervals contain two other perfect powers. -/
def H1 : Prop := {n : ℕ | ∃ b ≥ 2, n^2 < b^7 ∧ b^7 < (n+1)^2 ∧
  2 ≤ {x : ℕ | n^2 < x ∧ x < (n+1)^2 ∧ IsPerfectPower x ∧ x ≠ b^7}.ncard}.Finite

/-- Only finitely many intervals about prime powers of exponent at least eleven contain
two other perfect powers. -/
def H2 : Prop := {n : ℕ | ∃ p b : ℕ, p.Prime ∧ 11 ≤ p ∧ 2 ≤ b ∧
  n^2 < b^p ∧ b^p < (n+1)^2 ∧
  2 ≤ {x : ℕ | n^2 < x ∧ x < (n+1)^2 ∧ IsPerfectPower x ∧ x ≠ b^p}.ncard}.Finite

lemma exponent_unique {n b c e : ℕ} (he : 2 ≤ e) (hb : 0 < b)
    (lo : n^2 < b^e) (hi : c^e < (n+1)^2) (bc : b ≤ c) : b = c := by
  by_contra ne
  have hbc : b+1 ≤ c := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add] at lo
  have hu : 1 ≤ b^k := Nat.one_le_pow _ _ hb
  have hnb : n < b*b^k := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left (b^2 * b^k) hu]
  have powle := Nat.pow_le_pow_left hbc (2+k)
  have other := Nat.pow_le_pow_left (show b ≤ b+1 by omega) k
  rw [pow_add] at powle
  have lower := Nat.mul_le_mul_left ((b+1)^2) other
  nlinarith

lemma interval_prime_power {n x : ℕ} (lo : n^2 < x) (hi : x < (n+1)^2)
    (hx : IsPerfectPower x) :
    ∃ p b : ℕ, p.Prime ∧ 2 < p ∧ 2 ≤ b ∧ x = b^p := by
  obtain ⟨b,e,hb,he,rfl⟩ := hx
  obtain ⟨p,hp,d,hd⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have eq : b^e = (b^d)^p := by rw [hd, Nat.mul_comm, pow_mul]
  have base : 2 ≤ b^d := by
    by_contra! h
    have h1 : b^d = 1 := by have := Nat.one_le_pow d b hb; omega
    rw [eq,h1,one_pow] at lo hi
    nlinarith
  refine ⟨p,b^d,hp,?_,base,eq⟩
  by_contra! h
  have : p = 2 := by have := hp.two_le; omega
  rw [eq,this] at lo hi
  rcases le_or_gt (b^d) n with h|h
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) lo
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hi

lemma card_powers (n : ℕ) [DecidablePred IsPerfectPower] :
    a n = ((Ioo (n^2) ((n+1)^2)).filter IsPerfectPower).card := by
  unfold a
  convert Set.ncard_coe_finset ((Ioo (n^2) ((n+1)^2)).filter IsPerfectPower) using 2
  ext; simp [and_assoc]

/-- More distinct powers than available odd prime exponents below r force a large exponent. -/
theorem large_exponent {n r : ℕ}
    (h : ((range r).filter (fun p => p.Prime ∧ 2 < p)).card < a n) :
    ∃ p b : ℕ, p.Prime ∧ r ≤ p ∧ 2 ≤ b ∧ n^2 < b^p ∧ b^p < (n+1)^2 := by
  classical
  let S := (Ioo (n^2) ((n+1)^2)).filter IsPerfectPower
  have repr (x) (hx : x ∈ S) := interval_prime_power (Finset.mem_Ioo.mp (mem_filter.mp hx).1).1
    (Finset.mem_Ioo.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2
  choose p b hrep using repr
  by_contra! bad
  let label (x : ℕ) := if h : x ∈ S then p x h else 0
  have maps : Set.MapsTo label (↑S) (↑((range r).filter (fun p => p.Prime ∧ 2 < p))) := by
    intro x hx
    change x ∈ S at hx
    have ⟨hp,ho,hb,e⟩ := hrep x hx
    have hh := (Finset.mem_Ioo.mp (mem_filter.mp hx).1)
    apply mem_filter.mpr
    simp only [label, dif_pos hx]
    refine ⟨mem_range.mpr ?_,hp,ho⟩
    by_contra! hr
    exact (not_lt_of_ge (bad _ _ hp hr hb (e ▸ hh.1))) (e ▸ hh.2)
  have inj : (↑S : Set ℕ).InjOn label := by
    intro x hx y hy e
    change x ∈ S at hx
    change y ∈ S at hy
    simp only [label, dif_pos hx, dif_pos hy] at e
    obtain ⟨hp,_,bx,ex⟩ := hrep x hx
    obtain ⟨_,_,by',ey⟩ := hrep y hy
    rw [← e] at ey
    have xx := Finset.mem_Ioo.mp (mem_filter.mp hx).1
    have yy := Finset.mem_Ioo.mp (mem_filter.mp hy).1
    rw [ex] at xx
    rw [ey] at yy
    rcases le_total (b x hx) (b y hy) with h|h
    · rw [ex,ey,exponent_unique hp.two_le (by omega) xx.1 yy.2 h]
    · rw [ex,ey,exponent_unique hp.two_le (by omega) yy.1 xx.2 h]
  have hc := card_le_card_of_injOn label maps inj
  rw [card_powers] at h
  exact (not_lt_of_ge hc) h

/-- An explicit sparsity bound for every multiplicity threshold, obtained by counting bases
and exponents in two rectangles. In particular r=7 gives the power-saving bound for triples. -/
theorem count_high_multiplicity (r t : ℕ) (hr : 1 ≤ r) :
    ((range (2^(r*t))).filter (fun n =>
      ((range r).filter (fun p => p.Prime ∧ 2 < p)).card < a n)).card ≤
        3*r*2^(2*t) := by
  classical
  let U := Ico r (2*r) ×ˢ range (2^(2*t))
  let V := range (2*r*t) ×ˢ range (2^t)
  let project (z : ℕ × ℕ) := Nat.sqrt (z.2 ^ z.1)
  have covers : Set.SurjOn project (↑(U ∪ V))
      (↑((range (2^(r*t))).filter (fun n =>
        ((range r).filter (fun p => p.Prime ∧ 2 < p)).card < a n))) := by
    intro n hn
    obtain ⟨ltN,multi⟩ := mem_filter.mp hn
    obtain ⟨p,b,hp,hpr,hb,lo,hi⟩ := large_exponent multi
    have upper : b^p < 2^(2*r*t) := by
      have hh := Nat.pow_le_pow_left (Nat.succ_le_of_lt (mem_range.mp ltN)) 2
      rw [← pow_mul, show r*t*2 = 2*r*t by ring] at hh
      exact hi.trans_le hh
    refine ⟨(p,b),?_,(Nat.eq_sqrt'.mpr ⟨lo.le,hi⟩).symm⟩
    apply mem_union.mpr
    by_cases small : p < 2*r
    · left
      refine mem_product.mpr ⟨mem_Ico.mpr ⟨hpr,small⟩,mem_range.mpr ?_⟩
      by_contra! h
      change 2^(2*t) ≤ b at h
      have h1 := Nat.pow_le_pow_left h r
      have h2 := Nat.pow_le_pow_right (by omega : 0 < b) hpr
      rw [← pow_mul, show 2*t*r = 2*r*t by ring] at h1
      omega
    · right
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        have h1 := Nat.pow_le_pow_left hb p
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h1.trans_lt upper)
      · apply mem_range.mpr
        by_contra! h
        change 2^t ≤ b at h
        have h1 := Nat.pow_le_pow_left h (2*r)
        have h2 := Nat.pow_le_pow_right (by omega : 0 < b) (show 2*r ≤ p by omega)
        rw [← pow_mul, show t*(2*r) = 2*r*t by ring] at h1
        omega
  have bound := (card_le_card_of_surjOn project covers).trans (card_union_le U V)
  simp [U,V, Nat.card_Ico] at bound
  have h := Nat.mul_le_mul_right (2^t) (Nat.le_of_lt (Nat.lt_two_pow_self (n := t)))
  have mul := Nat.mul_le_mul_left (2*r) h
  rw [show 2*t=t+t by omega,pow_add] at *
  have sub : 2*r-r=r := by omega
  rw [sub] at bound
  nlinarith

theorem triple_count (t : ℕ) :
    ((range (2^(7*t))).filter (fun n => 3 ≤ a n)).card ≤ 21*2^(2*t) := by
  have h : ((range 7).filter (fun p => p.Prime ∧ 2 < p)).card = 2 := by decide
  have hc := count_high_multiplicity 7 t (by decide)
  rw [h] at hc
  exact hc

/-- At every cutoff N, the number E of candidate intervals satisfies E⁷ ≤ 84⁷ N². -/
theorem triple_count_all (N : ℕ) :
    (((range N).filter (fun n => 3 ≤ a n)).card)^7 ≤ 84^7*N^2 := by
  by_cases hN : N ≤ 1
  · have h := (card_filter_le (range N) (fun n => 3 ≤ a n)).trans_eq (card_range N)
    have hh := Nat.pow_le_pow_left h 7
    exact hh.trans (by interval_cases N <;> norm_num)
  let t := Nat.clog 128 N
  have tpos : 0 < t := Nat.clog_pos (by decide) (by omega)
  have hi : N ≤ 2^(7*t) := by
    rw [pow_mul]
    exact Nat.le_pow_clog (by decide : 1 < 128) N
  have lo : (128:ℕ)^(t-1) < N := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have h := (card_le_card (filter_subset_filter (fun n => 3 ≤ a n) (range_mono hi))).trans (triple_count t)
  have hh := Nat.pow_le_pow_left h 7
  have small := Nat.pow_le_pow_left lo.le 2
  calc
    _ ≤ (21*2^(2*t))^7 := hh
    _ = 84^7*((128:ℕ)^(t-1))^2 := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero tpos.ne'
      rw [hu]
      simp only [Nat.succ_sub_one]
      rw [show (128:ℕ) = 2^7 by decide, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [show 2*(u+1)*7 = 14+7*u*2 by ring, pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ small

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117896.main := by
  classical
  intro h7 h11
  apply (h7.union h11).subset
  intro n hn
  change 3 ≤ a n at hn
  have hc : ((range 7).filter (fun p => p.Prime ∧ 2 < p)).card = 2 := by decide
  obtain ⟨p,b,hp,hr,hb,lo,hi⟩ := large_exponent (r:=7) (n:=n) (by omega)
  let S := {x : ℕ | n^2 < x ∧ x < (n+1)^2 ∧ IsPerfectPower x}
  have hs : S.Finite := (Set.finite_Ioo (n^2) ((n+1)^2)).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hx : b^p ∈ S := ⟨lo,hi,b,p,by omega,hp.two_le,rfl⟩
  have rem := Set.ncard_sdiff_singleton_of_mem hx
  have eq : S \ {b^p} = {x : ℕ | n^2 < x ∧ x < (n+1)^2 ∧ IsPerfectPower x ∧ x ≠ b^p} := by
    ext; simp [S,and_assoc]
  rw [eq] at rem
  change 3 ≤ S.ncard at hn
  by_cases e : p = 7
  · subst p
    exact Or.inl ⟨b,hb,lo,hi,by omega⟩
  · have hp11 : 11 ≤ p := by
      by_contra! h
      interval_cases p <;> norm_num at *
    exact Or.inr ⟨p,b,hp,hp11,hb,lo,hi,by omega⟩

end OMA.R_oeis_a117896_R1
