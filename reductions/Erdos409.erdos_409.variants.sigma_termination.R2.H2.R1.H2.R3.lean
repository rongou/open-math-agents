import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2.R3 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2
-- Credit: @SeokhunEom

/-!
Write a row as x = c * p^e where c is an odd square. Two nearby
exceptional exponents (e > 1) give an additive triple with small
radical. This finite statement H1 uses no abc hypothesis. In H2
we isolate the open exponent-two form of the abc bound. H3 asks
for just one short segment with small cofactors in each infinite
chain. Applying H3 to a tail lets us start above any fixed height.

If i and j are the selected indices, put P = 2 times the product
of c from i up to but excluding j. From H1 and H2 we get

  x j ≤ K^9 * P^108 * (c j)^16.

Write B for the larger endpoint cofactor. H3 bounds P by a fixed
multiple of B and gives B^128 ≤ x j. Since 108 + 16 < 128, this
bounds x j independently of the chosen tail.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Extract a positive coprime pair and bound the radical. Only the simple
rows have a cofactor bound. There is no abc assumption here. -/
def H1 : Prop :=
  ∀ x c p e : ℕ → ℕ, Monotone x → 528*977 < x 0 →
    (∀ i < 11733, x (i+1)+1 = σ 1 (x i)) →
    (∀ i ≤ 11733, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 3 = 1 ∧
      (c i).Coprime (p i) ∧ (e i = 1 ∨ 9 ≤ e i) ∧ (e i = 1 → 1 < c i ∧ c i ≤ 528) ∧
      x i = c i*p i^e i) →
    ∃ i j : ℕ, i < j ∧ j ≤ 11733 ∧ j ≤ i+5867 ∧ 9 ≤ e i ∧ 9 ≤ e j ∧
      (∀ k, i < k → k < j → e k = 1) ∧
      ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ x j ≤ g*(a+b) ∧
        g*(∏ v ∈ (a*b*(a+b)).primeFactors, v) ≤
          (2*∏ k ∈ Ico i j, c k)^6 * c j * p i^3 * p j

/-- An open special case of the abc conjecture. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    a+b ≤ K*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2

/-- Find one short segment with the two cofactor bounds. -/
def H3 : Prop :=
  ∀ x c p e : ℕ → ℕ, StrictMono x →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ (e i = 1 → 1 < c i) ∧
      x i = c i*p i^e i) →
    ∃ l : ℕ, ∀ i ≤ 11733, (e (l+i) = 1 → c (l+i) ≤ 528) ∧
      (e (l+i) ≠ 1 → c (l+i)^128 ≤ x (l+i))

lemma height {K Y P c p q : ℕ}
    (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      a+b ≤ K*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2)
    (packet : ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < g ∧ Y ≤ g*(a+b) ∧
        g*(∏ v ∈ (a*b*(a+b)).primeFactors, v) ≤ P^6*c*p^3*q)
    (yp : 0 < Y) (head : p^9 ≤ Y) (tail : c*q^9 ≤ Y) :
    Y ≤ K^9*P^108*c^16 := by
  obtain ⟨a,b,g,ap,bp,cp,gp,big,low⟩ := packet
  let R := ∏ v ∈ (a*b*(a+b)).primeFactors, v
  have st : Y ≤ K*(P^6*c*p^3*q)^2 := calc
    _ ≤ g*(K*R^2) := big.trans (Nat.mul_le_mul_left _ (abc a b ap bp cp))
    _ ≤ g^2*(K*R^2) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) g)
    _ = K*(g*R)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low 2)
  have bound : Y^9 ≤ (K^9*P^108*c^16) * Y^8 := calc
    _ ≤ (K*(P^6*c*p^3*q)^2)^9 := Nat.pow_le_pow_left st _
    _ = (K^9*P^108*c^16) * ((p^9)^6 * (c*q^9)^2) := by ring
    _ ≤ (K^9*P^108*c^16) * (Y^6 * Y^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left head 6) (Nat.pow_le_pow_left tail 2))
    _ = _ := by rw [← pow_add]
  rw [show 9 = 8+1 by decide, pow_succ' Y 8] at bound
  exact Nat.le_of_mul_le_mul_right bound (pow_pos yp 8)

lemma product {L i j : ℕ} {c : ℕ → ℕ} (ij : i<j) (jl : j ≤ i+1+L)
    (small : ∀ k, i<k → k<j → c k ≤ 528) :
    2*(∏ k∈Ico i j, c k) ≤ (2*528^L) * c i := by
  rw [prod_eq_prod_Ico_succ_bot ij]
  have lim : (∏ k∈Ico (i+1) j, c k) ≤ 528^L := calc
    _ ≤ ∏ _k∈Ico (i+1) j, (528:ℕ) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk => small k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    _ ≤ _ := by
      rw [prod_const,Nat.card_Ico]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (c i) lim)).trans_eq (by ring)

lemma isolate {Y H D P a b B n m k t : ℕ} (bp : 0<B)
    (price : Y ≤ H*P^n*b^m) (prod : P ≤ D*a) (al : a ≤ B) (bl : b ≤ B)
    (eq : n+m=t*31) (cap : (B^t)^32 ≤ Y) (kdef : k=H*D^n) :
    Y ≤ k^32 := by
  have h : Y ≤ k * (B^t)^31 := calc
    _ ≤ H*(D*B)^n*B^m := price.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (prod.trans (Nat.mul_le_mul_left D al)) _))
      (Nat.pow_le_pow_left bl _))
    _ = k*(B^t)^31 := by rw [kdef,mul_pow,←pow_mul,←eq,pow_add]; ring
  have v : B^t ≤ k := by
    have u := cap.trans h
    rw [show 32=31+1 by decide,pow_succ'] at u
    exact Nat.le_of_mul_le_mul_right u (pow_pos (pow_pos bp _) _)
  exact h.trans ((Nat.mul_le_mul_left k (Nat.pow_le_pow_left v 31)).trans_eq (pow_succ' k 31).symm)

lemma window {K : ℕ} (abc : ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      a+b ≤ K*(∏ v ∈ (a*b*(a+b)).primeFactors, v)^2)
    (h : H1) :
    ∀ x c p e : ℕ → ℕ, Monotone x →
    (∀ i < 11733, x (i+1)+1 = σ 1 (x i)) →
    (∀ i ≤ 11733, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 3 = 1 ∧
      (c i).Coprime (p i) ∧ (e i = 1 ∨ 9 ≤ e i) ∧ (e i = 1 → 1 < c i ∧ c i ≤ 528) ∧
      x i = c i*p i^e i) →
    (∀ i ≤ 11733, e i ≠ 1 → c i^128 ≤ x i) →
    x 0 ≤ max (528*977) ((K^9*(2*528^5866)^108)^32) := by
  intro x c p e mx st hrow cap
  by_contra! high
  obtain ⟨hi0,lo⟩ := max_lt_iff.mp high
  obtain ⟨i,j,ij,jr,jl,ei,ej,mid,w⟩ := h x c p e mx hi0 st hrow
  have ir : i ≤ 11733 := ij.le.trans jr
  obtain ⟨oi,_,pi,_,_,_,_,vi⟩ := hrow i ir
  obtain ⟨oj,_,pj,_,_,_,_,vj⟩ := hrow j jr
  have head : p i^9 ≤ x j := by
    apply le_trans _ (mx ij.le)
    rw [vi]
    exact (Nat.pow_le_pow_right pi.pos ei).trans (Nat.le_mul_of_pos_left _ oi.pos)
  have last : c j*p j^9 ≤ x j := by
    rw [vj]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pj.pos ej)
  have jp : 0 < x j := by rw [vj]; exact Nat.mul_pos oj.pos (pow_pos pj.pos _)
  have price := height abc w jp head last
  have sm (k : ℕ) (ik : i < k) (kj : k < j) : c k ≤ 528 :=
    ((hrow k (kj.le.trans jr)).2.2.2.2.2.2.1 (mid k ik kj)).2
  have lim : (max (c i) (c j))^128 ≤ x j := by
    rcases le_total (c i) (c j) with a|a
    · rw [max_eq_right a]; exact cap j jr (by omega)
    rw [max_eq_left a]
    exact (cap i ir (by omega)).trans (mx ij.le)
  rw [show 128=4*32 by decide,pow_mul] at lim
  have pos := oi.pos.trans_le (le_max_left (c i) (c j))
  have bound := isolate pos price (product (L:=5866) ij jl sm)
    (le_max_left ..) (le_max_right ..) (by decide) lim rfl
  exact (lo.trans_le (mx (Nat.zero_le j))).not_ge bound

lemma stop (sel : H1) (h₂ : H2) (h₃ : H3) :
    ∀ x c p e : ℕ → ℕ, StrictMono x →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ (e i = 1 → 1 < c i) ∧
      x i = c i*p i^e i) →
    False := by
  intro x c p e inc st row
  obtain ⟨K,abc⟩ := h₂
  suffices ∀ s : ℕ, max (528*977) ((K^9*(2*528^5866)^108)^32) < s → False by
    exact this _ (Nat.lt_succ_self _)
  intro s large
  obtain ⟨l,good⟩ := h₃ (fun i => x (s+i)) (fun i => c (s+i))
    (fun i => p (s+i)) (fun i => e (s+i))
    (fun _ _ ij => inc (Nat.add_lt_add_left ij s))
    (fun i => st (s+i)) (fun i => row (s+i))
  have low := large.trans_le ((Nat.le_add_right s (l+0)).trans (inc.id_le _))
  apply low.not_ge
  apply window abc sel (fun i => x (s+(l+i))) (fun i => c (s+(l+i)))
    (fun i => p (s+(l+i))) (fun i => e (s+(l+i)))
    (fun _ _ ij => inc.monotone (Nat.add_le_add_left (Nat.add_le_add_left ij l) s))
    (fun i _ => st (s+(l+i))) _ (fun i hi => (good i hi).2)
  intro i hi
  obtain ⟨o,sq,pr,r,cp,f,t,v⟩ := row (s+(l+i))
  refine ⟨o,sq,pr,?_,cp,?_,fun a => ⟨t a,(good i hi).1 a⟩,v⟩
  · clear low good; omega
  · clear low good; omega

-- The final conversion also appears in PR #273659.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273659
lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma proper {p u e : ℕ} (pr : p.Prime) (up : 0<u) (ep : 0<e)
    (v : 1<e ∨ 1<u) : p < p^e*u^2 := by
  rcases v with a|b
  · exact (show p < p^e by simpa using Nat.pow_lt_pow_right pr.one_lt a).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos up 2))
  exact (Nat.le_self_pow ep.ne' p).trans_lt
    (by
      simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ b (by decide : (2:ℕ)≠0))
        (pow_pos pr.pos e))

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1.H2 := by
  intro sel abc small bad
  obtain ⟨p,e,u,z⟩ := bad
  let x := fun i => p i ^ e i * u i ^ 2
  have oe (i : ℕ) : Odd (e i) := by
    have a := (z i).2.2.1
    exact ⟨e i / 2,by omega⟩
  have lt (i : ℕ) : p i < x i := proper (z i).1 (z i).2.2.2.1.pos (oe i).pos
    (z i).2.2.2.2.2.1
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    obtain ⟨pr,_,_,_,cp,_,eq⟩ := z i
    unfold x
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left _).pow_right 2),
      sigma_one_apply_prime_pow pr]
    exact eq
  have mono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    have d : p i ∣ x i := dvd_mul_of_dvd_left (dvd_pow_self _ (oe i).pos.ne') _
    have g := divisor_gain d (z i).1.one_lt (lt i)
    rw [←st,Nat.add_sub_cancel] at g
    have pp := (z i).1.pos
    omega
  apply stop sel abc small x (fun i => u i ^ 2) p e mono st
  intro i
  obtain ⟨pr,r,f,o,cp,b,_⟩ := z i
  refine ⟨o.pow,⟨u i,pow_two _⟩,pr,r,cp.symm.pow_left 2,f,?_,mul_comm _ _⟩
  intro eq
  exact one_lt_pow₀ (b.resolve_left (by omega)) (by decide)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3
