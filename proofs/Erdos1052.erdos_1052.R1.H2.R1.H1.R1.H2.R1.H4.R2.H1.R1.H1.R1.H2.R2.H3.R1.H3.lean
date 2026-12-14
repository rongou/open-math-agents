import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

/-! Exclusion certificates for the six small 257-companion allocations. -/

section
/-
# Two fixed small allocations in the 607 residual equations

For the eight allocations of the 607 case of #53043.H3, the pairs
`(186,(5,31))` and `(312,(10,607))` contradict the two exact source
equations. The theorem is
`OMA.Weight257.SmallExclusions607.no_fixed_186_312`.

At 186 the binary source contains 31. The forced-prime certificate for
the seven given primes implies that either 3967 or 4111 is present.
The mass limits leave only 4111 on the binary side. The finite
certificate above 124715 closes that source. At 312 the companion
contains 7, 31 and 223. Its two possible assignments of 8191 are
excluded by the corresponding finite forest bounds.

The proof uses the public forest and certificate work at
`RGerhardt-Pressmind/open-math-agents`, in particular
`Weight257CompanionRecords.lean` (70c1149ff5d470243277f6c470a46a7f4aa5be10),
`Weight257No186.lean` (5ba1910a886f253f0a7c44f64e774b3173e7aa9d) and
`Weight257Index391.lean` (77d299e172ded521493839ea8761d8b1226956f3).
The prime-path estimates used there build on the accepted Erdős 1052
reductions and Graham's method for unitary perfect numbers.
-/

section

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤ w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤ p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤ deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤ x) (h1 : x<1) (hm : ∀k∈s,m≤ k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤ z.1 ∧ L≤ z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤ k ∧ L≤ l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → K≤ z.1 ∧ L≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0< D) (hm : 0< M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  let represents (p : ℕ) (k : ℕ) : Prop := p∈s → p+1=2^k*D
  have ex (p : ℕ) : ∃ k : ℕ, represents p k := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → 1≤ z.1 ∧ 1≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤ L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤ p)
    (large : ∀p∈s,M≤ p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7< M := by exact_mod_cast room
  have pos : (0:ℚ)< M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p : ℕ} (hp : 2≤ p) : A p≤ W t p ∧ W t p≤ B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∣ q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣ p+1
  three : ∀{p}, p∈P → 3∣ p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)< p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣ p+1) ∨ (1< d ∧ d< p ∧ d∣ p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣ p+1 ∧ d< c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k< K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  have v := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr h))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  rcases v with hv|low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩
  · exact hv
  · have := (r.prime p hp).two_le; omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤ a) (he : 32≤ e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by norm_num : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤ q) (far : q≤ p) (cap : A c*B q≤ W t c) :
    A c*W t p≤ W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤ A c)).trans cap

theorem windowHint {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ) (pick : ℕ → ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (pick j) xs))=true) : p∈xs := by
  apply window r xs ((List.range K).map pick) hp edge least far pos
  apply List.all_eq_true.mpr
  intro j hj
  simpa only [List.getElem?_map,List.getElem?_range (List.mem_range.mp hj),Option.map_some,
    Option.getD_some] using List.all_eq_true.mp checked j hj

/- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1


inductive B10Bad where
  | heavy (p : ℕ) (S : List ℕ)
  | same (p q c : ℕ)
  | child (p c : ℕ)
  | lacks (p : ℕ)
  | three (p : ℕ)
  | sq (p c : ℕ)

def b10BadOK (yes no acc : List ℕ) : B10Bad → Bool
  | .heavy p S => S.all (fun q => decide (q = p ∨ q ∈ yes)) && decide (2 ≤ ∏ q ∈ S.toFinset, A q)
  | .same p q c => decide (q ∈ yes ∧ c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c ∣ p + 1 ∧ c ∣ q + 1 ∧ p ≠ q)
  | .child p c => decide (c ∈ acc ∧ c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c ∣ p + 1)
  | .lacks p => decide (p ∈ no)
  | .three p => decide (3 ∣ p + 1 ∧ p ≠ 5)
  | .sq p c => decide (c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c * c ∣ p + 1)

def B10Bad.p : B10Bad → ℕ
  | .heavy p _ | .same p _ _ | .child p _ | .lacks p | .three p | .sq p _ => p

def b10BadsOK (yes no : List ℕ) : List ℕ → List B10Bad → Bool
  | _, [] => true
  | acc, b :: bs => b10BadOK yes no acc b && b10BadsOK yes no (b.p :: acc) bs

theorem b10Bads_sound {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    {bs : List B10Bad} {acc : List ℕ} (hacc : ∀ q ∈ acc, q ∉ P)
    (ok : b10BadsOK yes no acc bs = true) : ∀ q ∈ bs.map B10Bad.p, q ∉ P := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [b10BadsOK, Bool.and_eq_true] at ok
    have hb : b.p ∉ P := by
      cases b with
      | heavy p S =>
        intro hp
        simp only [b10BadOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
        have sub : S.toFinset ⊆ P := fun q hq => by
          rcases ok.1.1 q (List.mem_toFinset.mp hq) with rfl | hq'
          · exact hp
          · exact h.has q hq'
        exact (not_le_of_gt (h.r.light _ sub)) ok.1.2
      | same p q c =>
        intro hp
        obtain ⟨qy, pc, c2, cz, dp, dq, ne⟩ := of_decide_eq_true ok.1
        exact ne (h.r.same hp (h.has q qy) pc c2 cz dp dq)
      | child p c =>
        intro hp
        obtain ⟨ca, pc, c2, cz, dp⟩ := of_decide_eq_true ok.1
        exact hacc c ca (h.r.child hp pc c2 cz dp)
      | lacks p => exact h.lacks p (of_decide_eq_true ok.1)
      | three p =>
        intro hp
        obtain ⟨d3, n5⟩ := of_decide_eq_true ok.1
        exact n5 (h.r.three hp d3)
      | sq p c =>
        intro hp
        obtain ⟨pc, c2, cz, dv⟩ := of_decide_eq_true ok.1
        exact h.r.square hp pc c2 cz dv
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact hb
    · exact ih (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx' <;> [exact hb; exact hacc x hx']) ok.2 q hq'

inductive B10Step where
  | same (c q : ℕ)
  | win (c K : ℕ) (sp xs : List ℕ)

def B10Step.c : B10Step → ℕ
  | .same c _ | .win c _ _ _ => c

def b10StepOK (yes : List ℕ) (tbl : List (ℕ × ℚ)) (badPs : List ℕ) : B10Step → Bool
  | .same c q => decide (q ∈ yes ∧ c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c ∣ q + 1 ∧ A c * W tbl q ≤ W tbl c)
  | .win c K sp xs =>
    decide (0 < c ∧ 2 ≤ c * K - 1 ∧ A c * B (c * K - 1) ≤ W tbl c) &&
      (List.range K).all (fun j => decide (optionOK c j (hintAt sp j) xs)) &&
      xs.all (fun p => decide (p ∈ badPs ∨ A c * W tbl p ≤ W tbl c))

theorem b10Step_sound {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    {tbl : List (ℕ × ℚ)} (rows : tbl.all (fun x => decide (A x.1 ≤ x.2 ∧ x.2 ≤ B x.1)) = true)
    {badPs : List ℕ} (hb : ∀ q ∈ badPs, q ∉ P)
    {st : B10Step} (ok : b10StepOK yes tbl badPs st = true)
    {p : ℕ} (hp : p ∈ P) (edge : st.c ∣ p + 1)
    (least : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({257} : Finset ℕ) → d ∣ p + 1 → st.c ≤ d) :
    A st.c * W tbl p ≤ W tbl st.c := by
  cases st with
  | same c q =>
    obtain ⟨qy, pc, c2, cz, dq, le⟩ := of_decide_eq_true ok
    exact (h.r.same hp (h.has q qy) pc c2 cz edge dq) ▸ le
  | win c K sp xs =>
    simp only [b10StepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨cpos, two, cap⟩, tab⟩, xok⟩ := ok
    by_cases far : c * K ≤ p + 1
    · exact farWeight h.r rows hp two (Nat.sub_le_of_le_add far) cap
    · have small := windowHint h.r xs (hintAt sp) hp edge least (Nat.lt_of_not_ge far) cpos
        (List.all_eq_true.mpr fun j hj => decide_eq_true (tab j hj))
      rcases xok p small with bad | good
      · exact (hb p bad hp).elim
      · exact good

end OMA.Weight257ProofTable

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p
end OMA.Weight257Bands

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣ q+1) : r∈X := by
  have all : r∣ s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0< U)
    (pos : ∀p∈X, 0< p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)< p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

end OMA.Weight257SmallCases

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases

theorem union_balance {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
  _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union s.dis]; ring
  _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [s.left,s.right]; ring
  _ = _ := by rw [←pow_add,←pow_add,s.two,s.odd,prod_union s.dis]

theorem xfixed {X A : Finset ℕ} {p : ℕ} (shape : fixed∩X=A) (pa : p∈A) : p∈X :=
  (mem_inter.mp (show p∈fixed∩X from shape ▸ pa)).2

theorem yfixed {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {A : Finset ℕ} {p : ℕ}
    (shape : fixed∩X=A) (pf : p∈fixed) (pa : p∉A) : p∈Y :=
  (mem_union.mp (s.supp pf)).resolve_left fun x => pa (shape ▸ mem_inter.mpr ⟨pf,x⟩)

theorem parent_y {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cy : c∈Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈Y :=
  (mem_union.mp hp).resolve_left (fun px => disjoint_left.mp s.dis
    ((same_side s hp pc c2 cz ed).mp px) cy)

theorem xdis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈X) : p∉Y := disjoint_left.mp s m

theorem ydis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈Y) : p∉X :=
  fun x => disjoint_left.mp s x m

end OMA.Weight257QuotaForest

end

section

open Finset OMA.Weight257Strong OMA.Weight257ProofTable

namespace OMA.Weight257Branch10
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,607] [3967,4111]
private def tbl : List (ℕ×ℚ) := [(3,(1687094079/1000000000)),(5,(1581650699/1250000000)),(7,(11479910497/10000000000)),(19,(10544337993/10000000000)),(31,(10322935753/10000000000)),(223,(2511230421/2500000000)),(607,(10017121093/10000000000)),(8191,(10001909689/10000000000)),(16381,(625043047/625000000)),(16447,(10000686303/10000000000)),(19423,(2500161391/2500000000)),(37633,(1000034401/1000000000))]
private def bads : List B10Bad := [.heavy 61 [3,5,7,19,31,61],.heavy 991 [3,5,7,19,31,223,607,991],.same 37 607 19,.child 2293 37,.lacks 3967,.three 17,.child 67 17,.child 4153 67,.three 47,.child 5827 47,.three 53,.child 6571 53,.sq 7687 31,.heavy 127 [3,5,7,19,31,127],.child 7873 127,.three 71,.child 8803 71,.same 79 19 5,.child 157 79,.child 9733 157,.three 11,.child 43 11,.child 10663 43,.three 107,.child 13267 107,.three 113,.child 14011 113,.same 229 19 5,.child 14197 229,.three 137,.child 16987 137,.three 83,.child 331 83,.child 20521 331,.three 167,.child 20707 167,.child 23311 47,.same 379 19 5,.child 23497 379,.same 409 19 5,.child 25357 409,.same 109 19 5,.child 27031 109,.sq 499 5,.child 30937 499,.three 251,.child 31123 251,.three 263,.child 32611 263,.same 139 19 5,.child 34471 139,.three 281,.child 34843 281,.child 571 11,.child 35401 571,.same 151 607 19,.child 37447 151,.same 619 19 5,.child 38377 619,.three 41,.child 163 41,.child 40423 163,.three 173,.child 691 173,.child 42841 691,.same 181 223 7,.child 44887 181,.same 739 19 5,.child 45817 739,.child 757 379,.child 46933 757,.three 383,.child 47491 383,.three 461,.child 57163 461,.heavy 1783 [3,5,7,19,31,223,607,1783],.child 313 157,.child 139597 313,.sq 337 13,.child 150301 337,.sq 349 5,.child 155653 349,.child 373 11,.child 166357 373,.child 457 229,.child 203821 457,.child 487 61,.child 217201 487,.child 222553 499,.three 269,.child 239947 269,.heavy 1213 [3,5,7,19,31,223,607,1213],.lacks 4111]
private def steps : List B10Step := [.same 3 5,.same 5 19,.same 7 223,.same 19 607,.win 31 1876 [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59,13,11,5,7,1,7,5,5,1,29,53,5,5,13,1,1,5,5,17,7,1,89,5,11,7,1,7,5,41,13,1,19,5,7,11,11,5,5,29,13,7,71,5,103,1,11,23,5,1,1,19,17,5,67,7,13,11,5,59,7,37,7,5,53,1,13,5,5,7,19,43,5,5,7,47,7,5,5,11,11,7,5,5,1,1,17,107,5,19,7,139,13,5,19,7,61,7,5,1,1,11,5,5,7,13,151,5,5,7,1,7,11,5,43,97,23,53,5,1,17,67,47,5,11,7,29,19,5,167,7,13,7,5,11,37,109,17,5,7,1,1,131,5,13,11,7,103,5,1,23,7,41,5,17,29,11,13,5,1,7,1,23,5,1,19,83,7,5,47,13,17,37,5,7,1,1,59,5,181,1,7,5,5,19,23,73,5,5,11,11,1,5,5,107,7,13,5,5,13,11,11,7,5,1,17,79,5,5,7,113,11,97,5,7,1,7,5,5,23,1,179,11,5,101,13,1,5,5,1,7,23,5,5,41,13,59,7,5,17,17,19,29,5,7,109,37,5,5,83,103,7,5,5,23,11,17,151,5,73,19,13,5,5,13,7,11,5,5,163,7,29,7,5,13,41,53,11,5,7,227,1,5,5,197,79,7] [61,991,2293,3967,4153,5827,6571,7687,7873,8803,9733,10663,13267,14011,14197,16987,20521,20707,23311,23497,25357,27031,30937,31123,32611,34471,34843,35401,37447,37633,38377,40423,42841,44887,45817,46933,47491,57163],.win 223 1146 [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41,5,127,157,7,113,5,13,11,5,7,5,19,1,193,37,5,7,7,11,13,5,11,1,83,7,5,1,73,79,11,5,7,13,5,17,5,71,7,7,1,5,331,23,5,7,5,29,47,59,19,5] [1783,139597,150301,155653,166357,203821,217201,222553,239947],.win 607 52 [1,5,29,61,43,1,5,17,11] [1213,19423],.win 8191 4 [1] [16381],.win 16381 16 [181,7,13] [],.win 16447 16 [7,5,7] [],.win 19423 8 [5] [],.win 37633 7 [5] []]
private theorem rows : tbl.all (fun x => decide (A x.1 ≤ x.2 ∧ x.2 ≤ B x.1)) = true := by decide +kernel
private theorem hbads : b10BadsOK [3,5,7,19,31,223,607] [3967,4111] [] bads = true := by decide +kernel
private theorem hsteps : steps.all (b10StepOK [3,5,7,19,31,223,607] tbl (bads.map B10Bad.p)) = true := by decide +kernel
private theorem hcov : tbl.all (fun x => decide (x.1 ∈ steps.map B10Step.c)) = true := by decide +kernel

theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : 32 ≤ a) (he : 32 ≤ e)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) : False := by
  have hb := b10Bads_sound h (by simp) hbads
  have final := cap (R := ({3,7,31,8191,16447,131071} : Finset ℕ)) pr ha he bal (W tbl)
    (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c _ edge least special => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (W_key special)
      obtain ⟨st, hst, hsc⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp hcov x hx))
      rw [← hsc] at edge least ⊢
      exact b10Step_sound h rows hb (List.all_eq_true.mp hsteps st hst) hp edge least)
    (fun p hp hx => (by decide +kernel : ∀ q ∈ smallRoots, q ∈ ({3,7,31,8191,16447,131071} : Finset ℕ) ∨ q ∈ bads.map B10Bad.p) p hx |>.resolve_right fun b => hb p b hp)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch10

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def mass (S : Finset ℕ) : ℚ := ∏p∈S,A p

structure Known (X S O : Finset ℕ) : Prop where
  sub : S⊆X
  openChild : ∀ {p c : ℕ},p∈X\S → c∈S → c∣ p+1 → c∈O

structure Model (X : Finset ℕ) (lo hi : ℚ) : Prop where
  rules : Rules X
  odd : ∀p∈X,p≠2
  low : lo ≤ mass X
  high : ∀S⊆X,mass S< hi

theorem extend {X S O : Finset ℕ} {p : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (h : Known X S O) (hp : p∈X\S) :
    Known X (insert p S) (insert p (O.filter fun d => ¬d∣ p+1)) := by
  refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,h.sub⟩,?_⟩
  intro q c hq hc edge
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  rcases mem_insert.mp hc with rfl | old
  · exact mem_insert_self _ _
  · have qnp : q≠p := fun eq => out (eq ▸ mem_insert_self _ _)
    have qns : q∉S := fun qs => out (mem_insert_of_mem qs)
    have cx := h.sub old
    refine mem_insert_of_mem (mem_filter.mpr ⟨h.openChild (mem_sdiff.mpr ⟨qx,qns⟩) old edge,?_⟩)
    exact fun opposite => qnp (pr.same qx (mem_sdiff.mp hp).1 (pr.prime c cx) (odd c cx)
      (fun e => pr.outside (e ▸ cx)) edge opposite)

theorem uniform_cap {X S O : Finset ℕ} {M L : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (known : Known X S O) (cut : M≤257^(L+1)) (room : 4*L+7< M)
    (large : ∀p∈X\S,M≤ p) :
    mass X ≤ mass S * ((M:ℚ)/((M:ℚ)-4*(L:ℚ)-7)) * (B M)^O.card := by
  classical
  let R := X\S
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have xmem {p : ℕ} (h : p∈R) : p∈X := (mem_sdiff.mp h).1
  have neu {p : ℕ} (h : g p∈R) : g p≠1 := by
    intro eq
    have hpr := pr.prime _ (xmem h)
    exact Nat.not_prime_one (eq ▸ hpr)
  have gpX {p : ℕ} (h : p∈R) (ne : g p≠1) : g p∈X := by
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 ne
    exact pr.child (xmem h) prime n2 (by simpa only [Finset.mem_singleton] using nz) (hg p).1
  have path := path_bound g B R.card R rfl (fun p hp => (pr.prime p (xmem hp)).pos)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      have := two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1
      have := prime.two_le
      omega)
    (fun p hp q hq gp eq => by
      obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (neu gp)
      exact pr.same (xmem hp) (xmem hq) prime n2 (by simpa only [mem_singleton] using nz)
        (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (pr.prime p (xmem hp)).two_le)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      exact B_step prime.two_le (two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1))
  let T := R.filter fun p => g p∉R
  let U := T.filter fun p => g p=1
  let V := T.filter fun p => ¬g p=1
  have ur {p : ℕ} (hp : p∈U) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vr {p : ℕ} (hp : p∈V) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vp {p : ℕ} (hp : p∈V) : g p∈O := by
    have notR : g p∉R := (mem_filter.mp (mem_filter.mp hp).1).2
    have gx := gpX (vr hp) (mem_filter.mp hp).2
    have gs : g p∈S := by
      by_contra n
      exact notR (mem_sdiff.mpr ⟨gx,n⟩)
    exact known.openChild (vr hp) gs (hg p).1
  have card : V.card ≤ O.card := card_le_card_of_injOn g (fun _ hp => vp hp) (by
    intro p hp q hq eq
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (mem_filter.mp hp).2
    exact pr.same (xmem (vr hp)) (xmem (vr hq)) prime n2 (by simpa only [mem_singleton] using nz)
      (hg p).1 (eq ▸ (hg q).1))
  have small := OMA.Weight257Roots.combined_threshold U (by omega : 0< M) cut room
    (fun p hp => (pr.prime p (xmem (ur hp))).two_le)
    (fun p hp => by have := large p (ur hp);omega)
    (fun p hp => by
      by_cases pure : ∃k,p+1=2^k
      · exact Or.inl pure
      · exact Or.inr (zleaf_form (by norm_num : Nat.Prime 257) (by decide)
          (pr.prime p (xmem (ur hp))) (odd p (xmem (ur hp))) ((hg p).2.1 (mem_filter.mp hp).2) pure))
  have Bpos {p : ℕ} (hp : 2≤ p) : 1≤ B p := by
    exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))).trans (one_add_le_B hp)
  have rest : (∏p∈V,B p) ≤ (B M)^O.card := calc
    _ ≤ ∏_p∈V,B M := prod_le_prod
      (fun p hp => (zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
      (fun p hp => B_anti (by omega) (large p (vr hp)))
    _ = (B M)^V.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (Bpos (by omega)) card
  have split : (∏p∈U,B p)*(∏p∈V,B p) = ∏p∈T,B p := prod_filter_mul_prod_filter_not T _ _
  have base : mass R * mass S = mass X := prod_sdiff known.sub
  rw [←base, mul_comm (mass R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _ => by unfold A; positivity))
  apply path.trans
  rw [←split]
  have qroom : (4:ℚ)*L+7< M := by exact_mod_cast room
  have mpos : (0:ℚ) < (M:ℚ)-4*(L:ℚ)-7 := by linarith
  exact mul_le_mul small rest (prod_nonneg (fun p hp => zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
    (div_nonneg (Nat.cast_nonneg _) mpos.le)

end OMA.Weight257Window

/-  The least unexamined source prime has only already known ordinary
prime factors in its successor, each with multiplicity one. -/
namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem first_shape {X S O : Finset ℕ} {p : ℕ} (r : Rules X) (odd : ∀p∈X,p≠2)
    (state : Known X S O) (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) :
    ∃ T⊆O, ∃k l : ℕ, 1≤ k ∧ p+1=2^k*257^l*(∏c∈T,c) := by
  let n := p+1
  let T := (n.primeFactors.erase 2).erase 257
  have npos : n≠0 := by simp [n]
  have tt {c : ℕ} (hc : c∈T) : c.Prime ∧ c∣ n ∧ c≠2 ∧ c≠257 := by
    obtain ⟨nz,hc⟩ := mem_erase.mp hc
    obtain ⟨nt,hf⟩ := mem_erase.mp hc
    exact ⟨(Nat.mem_primeFactors.mp hf).1,(Nat.mem_primeFactors.mp hf).2.1,nt,nz⟩
  have cover : T⊆O := by
    intro c hc
    obtain ⟨pc,edge,n2,nz⟩ := tt hc
    have cx := r.child (mem_sdiff.mp hp).1 pc n2 nz edge
    have bound := two_mul_le pc n2 (r.prime p (mem_sdiff.mp hp).1) (odd p (mem_sdiff.mp hp).1) edge
    have cs : c∈S := by
      by_contra outside
      have h := first c (mem_sdiff.mpr ⟨cx,outside⟩)
      have := pc.two_le
      omega
    exact state.openChild hp cs edge
  have power {c : ℕ} (hc : c∈T) : n.factorization c=1 := by
    obtain ⟨prime,ed,n2,nz⟩ := tt hc
    have pos := prime.factorization_pos_of_dvd npos ed
    have no := r.square (mem_sdiff.mp hp).1 prime n2 nz
    have small : ¬2≤ n.factorization c := fun le => no (by
      simpa only [pow_two] using (prime.pow_dvd_iff_le_factorization npos).mpr le)
    omega
  let J := insert 2 (insert 257 T)
  have included : n.primeFactors⊆J := by
    intro q hq
    by_cases q2 : q=2
    · simp [J,q2]
    by_cases qz : q=257
    · simp [J,qz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨qz,mem_erase.mpr ⟨q2,hq⟩⟩))
  have full := prod_subset (f:=fun c : ℕ => c^(n.factorization c)) included (by
    intro c _ missed
    have z : n.factorization c=0 := by
      by_contra h
      apply missed
      exact (by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h)
    simp [z])
  have a2 : 2∉insert 257 T := by simp [T]
  have az : 257∉T := by simp [T]
  have reduced : (∏c∈T,c^(n.factorization c))=∏c∈T,c := prod_congr rfl (fun c hc => by rw [power hc,pow_one])
  have dv : 2∣ n := by
    rcases (r.prime p (mem_sdiff.mp hp).1).eq_two_or_odd with p2|podd
    · exact (odd p (mem_sdiff.mp hp).1 p2).elim
    · dsimp [n]; omega
  refine ⟨T,cover,n.factorization 2,n.factorization 257,Nat.prime_two.factorization_pos_of_dvd npos dv,?_⟩
  change n=_
  calc
    n = ∏c∈n.primeFactors,c^(n.factorization c) := Nat.prod_primeFactors_pow_factorization npos
    _ = ∏c∈J,c^(n.factorization c) := full
    _ = _ := by dsimp only [J]; rw [prod_insert a2,prod_insert az,reduced,mul_assoc]

/- Subset products up to the supplied bound, pruned before multiplication. -/
def products : List ℕ → ℕ → List ℕ
 | [],_ => [1]
 | c::cs,h => products cs h ++ if c=0 ∨ h< c then [] else (products cs (h/c)).map (c*·)

theorem products_cover (O : List ℕ) (T : Finset ℕ) (h : ℕ) (sub : T⊆O.toFinset)
    (positive : ∀c∈T,0< c) (bound : (∏c∈T,c)≤ h) : (∏c∈T,c)∈products O h := by
  induction O generalizing T h with
  | nil =>
    have e : T=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [e,products]
  | cons c os ih =>
    by_cases hc : c∈T
    · have co := positive c hc
      have split := mul_prod_erase T (fun z : ℕ => z) hc
      have large : c≤ h := by
        have hp : 0 < ∏z∈T.erase c,z := prod_pos fun q hq => positive q (mem_of_mem_erase hq)
        have ge := Nat.mul_le_mul_left c (show 1≤∏z∈T.erase c,z by omega)
        simpa only [Nat.mul_one] using ge.trans (split.trans_le bound)
      have subset : T.erase c⊆os.toFinset := by
        intro q hq
        have v := sub (mem_of_mem_erase hq)
        rw [List.toFinset_cons] at v
        exact (mem_insert.mp v).resolve_left (ne_of_mem_erase hq)
      have bnd : (∏z∈T.erase c,z)≤ h/c := (Nat.le_div_iff_mul_le co).mpr (by simpa [mul_comm] using split.trans_le bound)
      have child := ih (T.erase c) (h/c) subset (fun q hq => positive q (mem_of_mem_erase hq)) bnd
      apply List.mem_append_right
      rw [if_neg (show ¬(c=0 ∨ h< c) by omega)]
      exact List.mem_map.mpr ⟨_,child,split⟩
    · apply List.mem_append_left
      apply ih _ _ _ positive bound
      intro q hq
      have v := sub hq
      rw [List.toFinset_cons] at v
      exact (mem_insert.mp v).resolve_left (fun eq => hc (eq ▸ hq))

end OMA.Weight257Window

/-  A bounded divisor catalogue for the least unexamined source prime. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

def doubles (h : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | fuel+1,n => if n≤ h then n :: doubles h fuel (2*n) else []

def smooth (h kfuel : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | zfuel+1,n => if 2*n≤ h then doubles h kfuel (2*n) ++ smooth h kfuel zfuel (257*n) else []

theorem doubles_cover {h n k fuel : ℕ} (steps : k< fuel) (bound : n*2^k≤ h) :
    n*2^k∈doubles h fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ f ih =>
    have base : n≤ h := (Nat.le_mul_of_pos_right n (by positivity : 0<2^k)).trans bound
    rw [doubles,if_pos base]
    cases k with
    | zero => simp
    | succ k =>
      have eq : n*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

theorem smooth_cover {h n l k zfuel kfuel : ℕ} (zs : l< zfuel) (ks : k< kfuel)
    (bound : n*257^l*2^(k+1)≤ h) : n*257^l*2^(k+1)∈smooth h kfuel zfuel n := by
  induction zfuel generalizing n l with
  | zero => omega
  | succ f ih =>
    have e : 2*n*(257^l*2^k)=n*257^l*2^(k+1) := by rw [pow_succ]; ring
    have base : 2*n≤ h := (Nat.le_mul_of_pos_right (2*n) (by positivity : 0<257^l*2^k)).trans (e.trans_le bound)
    rw [smooth,if_pos base]
    cases l with
    | zero =>
      have eq : n*257^0*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_left _ (doubles_cover ks bound)
    | succ l =>
      have eq : n*257^(l+1)*2^(k+1)=(257*n)*257^l*2^(k+1) := by rw [pow_succ 257]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_right _ (ih (by omega) bound)

def catalog (O : List ℕ) (m h : ℕ) : List ℕ :=
  (products O (h/2)).flatMap fun d => ((smooth h 48 8 d).filter (fun n => m< n)).map (·-1)

theorem catalog_cover {X S : Finset ℕ} {O : List ℕ} {p m h : ℕ}
    (r : Rules X) (odd : ∀p∈X,p≠2) (state : Known X S O.toFinset)
    (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) (lower : m≤ p) (upper : p< h)
    (pow2 : h<2^48) (_pow257 : h<257^8) : p∈catalog O m h := by
  obtain ⟨T,sub,k,l,kpos,eq⟩ := first_shape r odd state hp first
  obtain ⟨b,rfl⟩ : ∃b,k=b+1 := ⟨k-1,by omega⟩
  let d := ∏c∈T,c
  have dp : 0< d := prod_pos fun c hc => by
    by_contra! no
    have z : c=0 := by omega
    have zero : d=0 := by exact prod_eq_zero hc z
    dsimp only [d] at zero
    rw [zero,mul_zero] at eq
    omega
  have bound : d*257^l*2^(b+1)≤ h := by
    calc d*257^l*2^(b+1) = p+1 := by rw [eq]; dsimp only [d]; ring
         _ ≤ h := upper
  have kp : 0 < 2^b := by positivity
  have lp : 0 < 257^l := by positivity
  have twoD : d*2≤ h := by
    have q := Nat.le_mul_of_pos_right (d*2) (by positivity : 0<257^l*2^b)
    calc _ ≤ (d*2)*(257^l*2^b) := q
         _ = d*257^l*2^(b+1) := by rw [pow_succ]; ring
         _ ≤ h := bound
  have dlo : d≤ h/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr twoD
  have posT (c : ℕ) (hc : c∈T) : 0< c := by
    by_contra! no
    have z : c=0 := by omega
    have nz : d=0 := prod_eq_zero hc z
    omega
  have enough2 : b<48 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) far
    rw [pow_succ] at bound
    have m := Nat.le_mul_of_pos_left (2^b*2) (Nat.mul_pos dp lp)
    omega
  have enough257 : l<8 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<257) far
    have m := Nat.le_mul_of_pos_left (257^l) dp
    have m' := Nat.le_mul_of_pos_right (d*257^l) (by positivity : 0<2^(b+1))
    omega
  have form : d*257^l*2^(b+1)=p+1 := by rw [eq]; dsimp only [d]; ring
  apply List.mem_flatMap.mpr
  refine ⟨d,products_cover O T (h/2) sub posT dlo,?_⟩
  apply List.mem_map.mpr
  refine ⟨p+1,List.mem_filter.mpr ⟨?_,by simpa using lower⟩,by omega⟩
  exact form ▸ smooth_cover enough257 enough2 bound

def hasFactor (W1 W2 : ℕ) (fb : List ℕ) (q : ℕ) : Bool :=
  let g1 := Nat.gcd q W1
  if 1 < g1 && g1 < q then true
  else
    let g2 := Nat.gcd q W2
    if 1 < g2 && g2 < q then true
    else fb.any fun w => 1 < w && w < q && q % w == 0

theorem hasFactor_not_prime {W1 W2 : ℕ} {fb : List ℕ} {q : ℕ} (hq : q.Prime)
    (hf : hasFactor W1 W2 fb q = true) : False := by
  unfold hasFactor at hf
  dsimp only at hf
  split at hf
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q W1) with e | e <;> omega
  · split at hf
    · next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q W2) with e | e <;> omega
    · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hw.2) with e | e <;> omega

def okRow (W1 W2 : ℕ) (fb opts : List ℕ) (q : ℕ) : Bool :=
  decide (q ∈ opts) || decide (q ≤ 1) || (decide (q ≠ 5) && (q + 1) % 3 == 0) || hasFactor W1 W2 fb q

theorem allowed {X : Finset ℕ} (r : Rules X) {W1 W2 p : ℕ} {fb qs opts : List ℕ}
    (hp : p ∈ X) (member : p ∈ qs) (table : qs.all (okRow W1 W2 fb opts) = true) : p ∈ opts := by
  have h := List.all_eq_true.mp table p member
  unfold okRow at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ((good | low) | ⟨n5, dv⟩) | hf
  · exact good
  · have := (r.prime p hp).two_le; omega
  · exact (n5 (r.three hp (Nat.dvd_of_mod_eq_zero dv))).elim
  · exact (hasFactor_not_prime (r.prime p hp) hf).elim

end OMA.Weight257Window

/-  Soundness of a finite tree of ordered least-prime choices. The
certificate needs just an interval, tail layer, proper divisors and children. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

inductive Tree where
  | e
  | l (h : ℕ)
  | s (h : ℕ) (cs : List (ℕ × Tree))
  | lm (m h : ℕ)
  | sm (m h : ℕ) (cs : List (ℕ × Tree))

def decH (m h : ℕ) : ℕ := if h == 0 then m else if h < 64 then 2 ^ h + 1 else h
def layerOf (h : ℕ) : ℕ := if h ≤ 257 ^ 3 then 2 else if h ≤ 257 ^ 4 then 3 else if h ≤ 257 ^ 5 then 4 else 5

def unpack (f : ℕ) : Tree → ℕ × ℕ × List (ℕ × Tree)
  | .e => (f, f, [])
  | .l h => (f, decH f h, [])
  | .s h cs => (f, decH f h, cs)
  | .lm m h => (m, decH m h, [])
  | .sm m h cs => (m, decH m h, cs)

def Bounds (lo hi : ℚ) (S O : List ℕ) (f m h l : ℕ) : Prop :=
  (m ≤ f ∨ (1 < m ∧ hi ≤ A (m - 1) * mass S.toFinset)) ∧ h ≤ 257 ^ (l + 1) ∧ 4 * l + 7 < h ∧
  h < 2 ^ 48 ∧ h < 257 ^ 8 ∧ mass S.toFinset * ((h : ℚ) / ((h : ℚ) - 4 * (l : ℚ) - 7)) * (B h) ^ O.toFinset.card < lo
instance (lo hi S O f m h l) : Decidable (Bounds lo hi S O f m h l) := by unfold Bounds; infer_instance

def nodeOK (lo hi : ℚ) (W1 W2 : ℕ) (fb ps S O : List ℕ) (f m h : ℕ) (cs : List (ℕ × Tree)) : Bool :=
  decide (Bounds lo hi S O f m h (layerOf h)) &&
    (decide (h ≤ m) || (catalog O m h).all (okRow W1 W2 fb (cs.map (fun z => ps[z.1]!))))

def validate (lo hi : ℚ) (W1 W2 : ℕ) (fb ps : List ℕ) : ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, S, O, f, t =>
    let u := unpack f t
    nodeOK lo hi W1 W2 fb ps S O f u.1 u.2.1 u.2.2 &&
      u.2.2.all (fun z =>
        let p := ps[z.1]!
        validate lo hi W1 W2 fb ps fuel (p :: S) (p :: O.filter (fun q => ¬q ∣ p + 1)) (p + 1) z.2)

theorem vb {lo hi : ℚ} {W1 W2 : ℕ} {fb ps : List ℕ} {n : ℕ} {S O : List ℕ} {f : ℕ} {t : Tree}
    (hs : List.Forall (fun z =>
      let p := ps[z.1]!
      validate lo hi W1 W2 fb ps n (p :: S) (p :: O.filter (fun q => ¬q ∣ p + 1)) (p + 1) z.2 = true) (unpack f t).2.2)
    (h1 : nodeOK lo hi W1 W2 fb ps S O f (unpack f t).1 (unpack f t).2.1 (unpack f t).2.2 = true := by decide +kernel) :
    validate lo hi W1 W2 fb ps (n + 1) S O f t = true := by
  simp only [validate, Bool.and_eq_true, List.all_eq_true]
  exact ⟨h1, fun z hz => List.forall_iff_forall_mem.mp hs z hz⟩

private theorem min_lower {X S : Finset ℕ} {m p : ℕ} {hi : ℚ}
    (upper : ∀ A ⊆ X, mass A < hi) (sub : S ⊆ X) (pr : ∀ q ∈ X, q.Prime) (hp : p ∈ X \ S)
    (pos : 1 < m) (cal : hi ≤ A (m - 1) * mass S) : m ≤ p := by
  obtain ⟨px, ns⟩ := mem_sdiff.mp hp
  by_contra! smaller
  have ppos : (0 : ℚ) < p := by exact_mod_cast (pr p px).pos
  have mpos : (0 : ℚ) < (m - 1 : ℕ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have ord : (p : ℚ) ≤ (m - 1 : ℕ) := by exact_mod_cast (show p ≤ m - 1 by omega)
  have anti : A (m - 1) ≤ A p := by
    have v : (1 : ℚ) / (m - 1 : ℕ) ≤ 1 / (p : ℚ) := (div_le_div_iff₀ mpos ppos).mpr (by simpa using ord)
    unfold A; linarith
  have posS : 0 ≤ mass S := prod_nonneg fun p _ => by unfold A; positivity
  have ru := upper (insert p S) (insert_subset_iff.mpr ⟨px, sub⟩)
  have eq : mass (insert p S) = A p * mass S := prod_insert ns
  rw [eq] at ru
  exact (not_le_of_gt ru) (cal.trans (mul_le_mul_of_nonneg_right anti posS))

theorem sound {X : Finset ℕ} {lo hi : ℚ} (model : Model X lo hi) (W1 W2 : ℕ) (fb ps : List ℕ) (fuel : ℕ)
    (S O : List ℕ) (f : ℕ) (t : Tree) (state : Known X S.toFinset O.toFinset)
    (after : ∀ q ∈ X \ S.toFinset, f ≤ q) (checked : validate lo hi W1 W2 fb ps fuel S O f t = true) : False := by
  induction fuel generalizing S O f t with
  | zero => simp [validate] at checked
  | succ n ih =>
    simp only [validate, nodeOK, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨numeric, census⟩, verified⟩ := checked
    set u := unpack f t
    obtain ⟨mBound, cut, room, p2, p257, limit⟩ := numeric
    have existsNext : ∃ q ∈ X \ S.toFinset, q < u.2.1 := by
      by_contra! large
      exact (not_lt_of_ge model.low) ((uniform_cap model.rules model.odd state cut room large).trans_lt limit)
    obtain ⟨q, qr, qh⟩ := existsNext
    let R := X \ S.toFinset
    let p := R.min' ⟨q, qr⟩
    have pr : p ∈ R := R.min'_mem _
    have first (y : ℕ) (hy : y ∈ R) : p ≤ y := R.min'_le _ hy
    have ph : p < u.2.1 := (first q qr).trans_lt qh
    have pm : u.1 ≤ p := mBound.elim (fun mf => mf.trans (after p pr))
      (fun weight => min_lower model.high state.sub model.rules.prime pr weight.1 weight.2)
    have ch : u.2.1 ≤ u.1 ∨ (catalog O u.1 u.2.1).all (okRow W1 W2 fb (u.2.2.map (fun z => ps[z.1]!))) = true := by
      simpa using census
    have pass := ch.resolve_left (by omega)
    have member := allowed model.rules (mem_sdiff.mp pr).1
      (catalog_cover model.rules model.odd state pr first pm ph p2 p257) pass
    obtain ⟨⟨v, child⟩, hr, eq⟩ := List.mem_map.mp member
    dsimp only at eq
    have level := List.all_eq_true.mp verified (v, child) hr
    dsimp only at level
    rw [eq] at level
    have nextState := extend model.rules model.odd state pr
    have sets : (p :: O.filter (fun z => ¬z ∣ p + 1)).toFinset = insert p (O.toFinset.filter fun z => ¬z ∣ p + 1) := by
      ext x; simp
    apply ih (p :: S) (p :: O.filter (fun z => ¬z ∣ p + 1)) (p + 1) child _ _ level
    · simpa only [sets, List.toFinset_cons] using nextState
    · intro y hy
      rw [List.toFinset_cons] at hy
      obtain ⟨x, ns⟩ := mem_sdiff.mp hy
      have np : y ≠ p := fun e => ns (e ▸ mem_insert_self _ _)
      have le := first y (mem_sdiff.mpr ⟨x, fun ys => ns (mem_insert_of_mem ys)⟩)
      omega

end OMA.Weight257Window

/-  Verified divisor witnesses for the dyadic component with 257-weight
186. The 1026 nodes have depth at most sixteen and the largest threshold
is 8796093022209. Each omitted candidate has a proper divisor, lies
outside its interval, or conflicts with the forced prime 5. -/
namespace OMA.Weight257Check186
open Weight257Window

def target : ℚ := (257:ℚ)^186/2^1489
def need : ℚ := target*(2^256/(2^256+1))
private def floorMass : ℚ := 6665628/6455705
private def ceilMass : ℚ := 841662291605/815155520864

open Tree

private def W1 : ℕ := 7149881192889435
private def W2 : ℕ := 55780715046386426978294260040138060037114074531265643508401889580912634757389607289709540584333831388137453766938917668007486410670198442251140672659242373405710938696902031212588227469655290854267374091278047826345530159984967915124742146095440955115196543958019
private def fb : List ℕ := [17]
private def ps : List ℕ := [16904431,16842751,2147483647,134742007,269484013,8655068671,4226107,2164293631,558396211327,17377755067,1065151889407,1081892659447,32505727,16777183,4095037,260046847,543054877,4311744511,4328587261,8126431,65011447,34620274687,2080366303,260045791,2113567,2233041526237,16252861,16316353,2207596314493,2199006445567,536866807,266287972351,554059169407,17314316287,261061627,130530823,67108351,1103798157247,1112176324351,551903264767,1069312638727,1073733343,528391,137975824351,275951648701,1082142703,261061663,32505793,33554167,524287,1048573,268371374143,1044246583,278044081087,8126401,263167,131071,277029565363,4194271,1043996671,16252801,253951,507901]
private abbrev V := validate floorMass ceilMass W1 W2 fb ps

private abbrev part2 : Tree := sm 6916635 28 [(1,s 29 [(0,sm 38387476 30 [(36,sm 89695044 32 [(3,sm 268290896 33 [(4,sm 60597642329 41 [(57,s 42 [(53,s 42 [(8,s 43 [(37,s 43 [(28,l 43)]),(29,l 43)]),(37,s 42 [(28,l 43)]),(29,l 42)]),(8,s 42 [(37,s 42 [(38,s 42 [(28,l 42)]),(28,s 42 [(25,l 42)]),(25,l 42)]),(38,s 42 [(29,l 42)]),(29,s 42 [(25,l 42)]),(25,l 42)]),(37,s 42 [(38,s 42 [(28,l 42)]),(28,s 42 [(25,l 42)]),(25,l 42)]),(38,s 42 [(29,l 42)]),(29,s 42 [(25,l 42)]),(25,l 42)]),(53,s 42 [(8,s 42 [(37,s 42 [(28,l 42)]),(29,l 42)]),(37,s 42 [(28,l 42)]),(29,l 42)]),(8,s 42 [(37,s 42 [(38,s 42 [(28,l 42)]),(28,s 42 [(25,l 42)]),(25,l 42)]),(38,s 42 [(29,l 42)]),(29,s 42 [(25,l 42)]),(25,l 42)]),(37,s 42 [(38,s 42 [(28,l 42)]),(28,s 42 [(25,l 42)]),(25,l 42)]),(38,s 42 [(29,l 42)]),(29,e)]),(30,s 34 [(2,s 35 [(7,s 36 [(17,s 36 [(18,s 37 [(5,l 37),(9,l 37),(21,l 37)]),(5,l 36),(9,l 36),(21,l 36)]),(18,s 36 [(5,l 36),(9,l 36),(21,l 36)]),(5,l 36),(9,l 36),(21,l 36)]),(17,s 35 [(5,l 35),(9,l 35)]),(5,l 35),(9,l 35)]),(7,s 35 [(17,s 35 [(18,s 36 [(5,l 36),(9,l 36),(21,l 36)]),(5,l 35),(9,l 35)]),(18,s 35 [(5,l 35),(9,l 35)]),(5,l 35),(9,l 35)]),(17,s 35 [(5,l 35),(9,l 35)]),(5,l 35)]),(2,s 34 [(7,s 34 [(17,s 34 [(18,s 34 [(5,l 34)]),(5,l 34)]),(18,s 34 [(5,l 34)]),(5,l 34)]),(17,s 34 [(5,l 34)]),(5,l 34)]),(7,s 34 [(17,s 34 [(18,s 34 [(5,l 34)]),(5,l 34)]),(18,s 34 [(5,l 34)]),(5,l 34)]),(17,s 34 [(5,l 34)])]),(30,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(3,s 31 [(4,s 31 [(2,e)]),(2,e)])]),(36,s 29 [(3,s 29 [(4,s 29 [(30,e)]),(30,e)]),(30,e)]),(3,s 29 [(4,l 29)])]),(0,s 29 [(36,s 29 [(30,e)])]),(36,l 28)]
private abbrev part154 : Tree := sm 6650857 28 [(1,s 29 [(0,sm 31419129 30 [(48,sm 493781528 34 [(41,s 35 [(2,s 36 [(7,sm 6018606873 38 [(5,sm 19758092390 40 [(31,s 40 [(39,s 40 [(8,l 40)]),(8,l 40)]),(39,s 40 [(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(9,s 39 [(31,l 39)]),(21,s 38 [(31,e)]),(31,e)]),(17,s 37 [(5,l 37),(9,l 37),(21,l 37)]),(5,l 36),(9,l 36),(21,l 36)]),(7,s 36 [(17,s 37 [(18,sm 5921863993 38 [(5,sm 18752397109 40 [(43,s 40 [(31,s 40 [(44,s 40 [(39,s 40 [(32,s 40 [(8,l 41)]),(8,l 40)]),(32,s 40 [(8,l 40)]),(8,l 40)]),(39,s 40 [(32,s 40 [(8,l 40)]),(8,l 40)]),(32,s 40 [(8,l 40)]),(8,l 40)]),(44,s 40 [(39,s 40 [(32,s 40 [(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(32,s 40 [(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(39,s 40 [(32,s 40 [(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(32,s 40 [(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(8,s 40 [(10,e),(11,e)]),(10,e),(11,e)]),(31,s 40 [(39,s 40 [(32,s 40 [(8,l 40)]),(8,l 40)]),(32,s 40 [(8,l 40)]),(8,l 40)]),(39,s 40 [(32,s 40 [(8,s 40 [(10,e),(40,e),(11,e)]),(10,e),(40,e),(11,e)]),(8,s 40 [(10,e),(40,e),(11,e)]),(10,e),(40,e),(11,e)]),(32,s 40 [(8,s 40 [(10,e),(40,e),(11,e)]),(10,e),(40,e),(11,e)]),(8,s 40 [(10,e),(40,e),(11,e)]),(10,e),(40,e),(11,e)]),(9,s 39 [(43,s 39 [(31,s 39 [(44,l 39)]),(44,l 39)]),(31,l 39)]),(21,s 38 [(43,s 38 [(31,l 38)]),(31,e)]),(43,s 38 [(31,e)]),(31,e)]),(5,l 37),(9,l 37),(21,l 37)]),(18,s 37 [(5,l 37),(9,l 37),(21,l 37)]),(5,l 36),(9,l 36),(21,l 36)]),(17,s 36 [(5,l 36),(9,l 36),(21,l 36)]),(5,l 35),(9,l 35)]),(2,s 35 [(7,s 35 [(17,s 36 [(18,s 36 [(5,l 37),(9,l 36),(21,l 36)]),(5,l 36),(9,l 36),(21,l 36)]),(18,s 36 [(5,l 36),(9,l 36),(21,l 36)]),(5,l 36),(9,l 35)]),(17,s 35 [(5,l 35),(9,l 35)]),(5,l 35),(9,l 35)]),(7,s 35 [(17,s 35 [(18,s 35 [(5,l 36),(9,l 35)]),(5,l 35),(9,l 35)]),(18,s 35 [(5,l 35),(9,l 35)]),(5,l 35),(9,l 35)]),(17,s 35 [(5,l 35),(9,l 35)]),(5,l 34)]),(3,s 31 [(15,s 31 [(4,s 31 [(2,e)]),(2,e)]),(4,s 31 [(2,e)]),(2,e)]),(15,l 30)]),(48,s 29 [(3,s 29 [(15,s 30 [(4,s 30 [(16,s 30 [(41,e)]),(41,e)]),(16,s 30 [(41,e)]),(41,e)]),(4,s 30 [(16,s 30 [(41,e)]),(59,e),(41,e)])]),(15,l 29)]),(3,s 29 [(15,s 29 [(4,l 29)]),(4,l 29)]),(15,l 29)]),(0,s 29 [(48,s 29 [(15,l 29)]),(15,l 29)]),(48,s 28 [(15,e)]),(15,e)]
private abbrev part1 : Tree := sm 2572169 26 [(14,part2),(58,part154),(6,sm 6572348 28 [(54,lm 34367902 30),(1,s 29 [(36,s 29 [(3,s 29 [(15,s 29 [(4,s 29 [(30,e)]),(30,e)]),(4,s 29 [(30,e)]),(30,e)]),(15,s 29 [(30,e)]),(30,e)]),(3,s 29 [(15,s 29 [(4,l 29)]),(4,l 29)]),(15,l 29)]),(36,s 28 [(15,e)]),(15,e)]),(54,s 27 [(60,s 27 [(1,s 28 [(0,s 29 [(3,s 29 [(4,l 29)])]),(3,l 28)]),(0,l 28)]),(1,s 27 [(0,s 28 [(3,l 28)])]),(0,l 27)]),(1,s 27 [(0,s 27 [(36,l 27)]),(36,l 27)]),(0,s 27 [(36,l 27)]),(36,e)]
private abbrev part797 : Tree := s 24 [(42,sm 2389756 27 [(14,sm 5738725 28 [(13,s 28 [(1,sm 18090626 30 [(3,s 30 [(4,s 30 [(16,l 30)]),(16,l 30)]),(16,l 30)]),(0,lm 18020005 29)]),(1,s 29 [(0,sm 17944971 30 [(3,s 30 [(4,l 30)])]),(3,s 29 [(4,l 29)])]),(0,l 28)]),(6,sm 5499692 28 [(27,s 28 [(13,s 29 [(1,sm 639924055 35 [(2,s 35 [(7,s 36 [(17,s 37 [(18,sm 5812848821 38 [(33,s 39 [(43,s 39 [(51,s 39 [(44,l 39)]),(44,l 39)]),(51,l 39)]),(43,s 38 [(51,e)]),(51,e)]),(33,l 37)]),(18,s 37 [(33,l 37)]),(33,l 36)]),(17,s 36 [(33,l 36)]),(33,l 35)]),(7,s 35 [(17,s 36 [(18,s 36 [(33,l 36)]),(33,l 36)]),(18,s 36 [(33,l 36)]),(33,l 35)]),(17,s 35 [(33,l 35)]),(33,l 35)]),(35,l 29)]),(1,s 29 [(35,s 30 [(3,s 30 [(4,s 30 [(52,e)]),(52,e)]),(52,e)]),(3,s 30 [(4,l 30)])]),(35,l 28)]),(13,s 28 [(1,s 29 [(3,s 30 [(15,s 30 [(4,l 30)]),(46,s 30 [(4,l 30)]),(4,l 30)]),(15,l 29),(46,l 29)]),(15,e),(46,e)]),(1,s 28 [(47,s 29 [(3,s 29 [(4,l 29)])]),(3,s 29 [(15,s 29 [(4,l 29)]),(46,e),(4,l 29)]),(15,l 28),(46,e)]),(47,l 28),(15,e),(46,e)]),(27,s 27 [(13,s 27 [(1,s 27 [(0,s 28 [(35,s 28 [(3,l 28)]),(3,l 28)]),(35,e)]),(0,s 27 [(35,e)]),(35,e)]),(1,s 27 [(0,s 27 [(35,e)]),(35,e)]),(0,s 27 [(35,e)]),(35,e)]),(13,s 27 [(1,s 27 [(0,l 27)]),(0,l 27)]),(1,s 27 [(0,s 27 [(47,l 27)]),(47,l 27)]),(0,s 27 [(47,l 27)]),(47,l 27)]),(50,s 25 [(24,s 25 [(14,s 26 [(6,s 27 [(1,l 27)]),(1,s 26 [(0,l 26)]),(0,l 26)]),(6,s 26 [(27,s 26 [(1,l 26)]),(1,l 26)]),(27,s 25 [(1,s 26 [(0,l 26)]),(0,l 26)]),(1,s 26 [(0,l 26)]),(0,l 26)]),(14,s 25 [(6,s 25 [(1,l 26)]),(1,s 25 [(0,l 25)]),(0,l 25)]),(6,s 25 [(27,s 25 [(1,l 25)]),(1,l 25)]),(27,e),(1,s 25 [(0,l 25)]),(0,l 25)]),(24,s 24 [(14,s 24 [(6,s 25 [(13,s 25 [(1,l 25)]),(1,l 25)]),(13,e)]),(6,s 24 [(27,e),(13,e)]),(27,e),(13,e)]),(14,s 24 [(6,s 24 [(13,e)]),(13,e)]),(6,s 24 [(27,e),(13,e)]),(27,e),(13,e)]
private abbrev part442 : Tree := sm 3564052 27 [(6,sm 22750449 30 [(12,sm 75807159 31 [(45,s 31 [(2,s 32 [(7,l 32)])]),(2,e)]),(34,l 30)]),(19,s 28 [(26,s 28 [(1,sm 27304538 30 [(3,s 30 [(4,s 30 [(16,s 31 [(45,s 31 [(2,e)]),(2,e)])]),(16,l 30)]),(16,l 30)]),(0,lm 27143978 30)]),(1,s 29 [(0,sm 25643992 30 [(20,s 31 [(3,s 31 [(4,s 32 [(45,s 32 [(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(45,s 31 [(22,e),(2,e)]),(22,e),(2,e)]),(45,s 31 [(22,e),(2,e)]),(22,e),(2,e)]),(3,s 30 [(23,s 30 [(4,s 31 [(45,s 31 [(2,e)]),(2,e)])]),(4,l 30)]),(23,l 30)]),(20,s 29 [(3,s 29 [(4,l 29)])]),(3,s 29 [(23,s 29 [(4,l 29)]),(4,l 29)]),(23,l 29)]),(0,s 28 [(20,l 29),(23,l 28)]),(20,l 28),(23,e)]),(1,s 27 [(0,s 28 [(12,s 28 [(3,l 28)]),(3,s 28 [(34,e)]),(34,e)]),(12,s 28 [(3,l 28)])]),(0,s 27 [(12,l 27)]),(12,l 27)]
private abbrev part553 : Tree := s 24 [(42,sm 3564373 27 [(6,sm 22763535 30 [(12,sm 75952647 31 [(2,s 32 [(7,l 32)])]),(34,l 30)]),(19,s 28 [(26,s 29 [(13,sm 27497727 30 [(16,l 30)]),(1,sm 27323390 30 [(3,s 30 [(4,s 31 [(16,s 31 [(2,e)]),(2,e)]),(16,l 30)]),(16,l 30)]),(0,lm 27162608 30)]),(13,s 29 [(1,sm 25959498 30 [(20,s 31 [(3,s 31 [(4,s 32 [(16,s 32 [(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(16,s 31 [(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)])]),(22,e),(2,e)]),(16,s 31 [(22,e),(2,e)]),(22,e),(2,e)]),(3,s 30 [(23,s 30 [(4,s 31 [(16,s 31 [(2,e)]),(2,e)]),(16,s 31 [(2,e)])]),(4,s 30 [(16,s 31 [(2,e)])]),(16,l 30)]),(23,s 30 [(16,l 30)]),(16,l 30)]),(0,sm 25814324 30 [(20,s 31 [(22,e),(2,e)]),(23,l 30)]),(20,l 29),(23,l 29)]),(1,s 29 [(0,sm 25660619 30 [(20,s 31 [(3,s 31 [(4,s 32 [(22,s 32 [(2,s 32 [(7,l 32)]),(7,l 32)]),(2,s 32 [(7,l 32)]),(7,l 32)]),(22,e),(2,e)]),(22,e),(2,e)]),(3,s 30 [(23,s 30 [(4,s 31 [(2,e)])]),(4,l 30)]),(23,l 30)]),(20,s 29 [(3,s 29 [(4,l 29)])]),(3,s 29 [(23,s 29 [(4,l 29)]),(4,l 29)]),(23,l 29)]),(0,s 29 [(20,l 29),(23,l 29)]),(20,l 28),(23,e)]),(13,s 27 [(1,s 28 [(0,s 29 [(12,s 29 [(3,s 29 [(4,l 29)])]),(3,s 29 [(34,s 29 [(4,l 29)]),(4,l 29)]),(34,l 29)]),(12,s 28 [(3,l 28)]),(3,s 28 [(34,e)]),(34,e)]),(0,s 28 [(12,l 28),(34,e)]),(12,l 28)]),(1,s 27 [(0,s 28 [(12,s 28 [(3,l 28)]),(3,s 28 [(34,e)]),(34,e)]),(12,s 28 [(3,l 28)])]),(0,s 27 [(12,l 28)]),(12,l 27)]),(50,s 25 [(24,s 26 [(6,s 26 [(19,s 27 [(26,s 27 [(1,l 27)]),(1,s 27 [(20,l 27)]),(20,l 27)]),(1,s 26 [(12,l 27)]),(12,l 26)]),(19,s 26 [(26,s 26 [(1,s 26 [(0,l 26)]),(0,l 26)]),(1,s 26 [(0,s 26 [(20,e)]),(20,e)]),(0,s 26 [(20,e)]),(20,e)]),(1,s 26 [(0,s 26 [(12,l 26)]),(12,l 26)]),(0,s 26 [(12,l 26)]),(12,l 26)]),(6,s 25 [(19,s 25 [(26,s 25 [(1,l 26)]),(1,s 26 [(20,e)])]),(1,s 25 [(12,e)]),(12,e)]),(19,s 25 [(26,s 25 [(1,s 25 [(0,l 25)]),(0,l 25)]),(1,s 25 [(0,l 25)]),(0,l 25)]),(1,s 25 [(0,s 25 [(12,e)]),(12,e)]),(0,s 25 [(12,e)]),(12,e)]),(24,s 24 [(6,s 24 [(19,s 25 [(26,s 25 [(13,s 25 [(1,l 25)]),(1,l 25)]),(13,s 25 [(1,l 25)]),(1,l 25)]),(13,e)]),(19,s 24 [(26,e),(13,e)]),(13,e)]),(6,s 24 [(19,s 24 [(26,e),(13,e)]),(13,e)]),(19,s 24 [(26,e),(13,e)]),(13,e)]
private abbrev part441 : Tree := s 23 [(55,part442),(62,s 24 [(49,sm 4897047 27 [(13,s 28 [(1,s 29 [(0,sm 38356610 30 [(3,s 31 [(4,s 31 [(2,e)]),(2,e)])]),(3,s 29 [(4,l 29)])]),(0,l 29)]),(1,s 28 [(0,s 29 [(3,s 29 [(4,l 29)])]),(3,l 28)]),(0,l 28)]),(42,sm 4565813 27 [(1,s 28 [(0,s 29 [(3,s 29 [(4,l 29)])]),(3,l 28)]),(0,l 28)]),(24,s 24 [(6,l 24)]),(6,l 24)]),(49,part553),(42,s 24 [(24,s 24 [(6,s 24 [(19,s 25 [(26,s 25 [(1,l 25)]),(1,l 25)])]),(19,s 24 [(26,e)])]),(6,s 24 [(19,s 24 [(26,e)])]),(19,s 24 [(26,e)])]),(24,s 23 [(6,s 23 [(19,e)]),(19,e)]),(6,s 23 [(19,e)]),(19,e)]
private abbrev part796 : Tree := s 23 [(49,part797),(42,s 24 [(24,s 24 [(14,s 24 [(6,s 25 [(1,l 25)])]),(6,s 24 [(27,e)]),(27,e)]),(14,s 24 [(6,l 24)]),(6,s 24 [(27,e)]),(27,e)]),(24,s 23 [(14,s 23 [(6,l 23)]),(6,l 23)]),(14,s 23 [(6,l 23)]),(6,l 23)]
private abbrev total : Tree := s 22 [(56,part1),(61,part441),(55,part796),(49,s 22 [(42,s 23 [(50,s 23 [(24,s 24 [(14,s 24 [(6,l 24)]),(6,l 24)]),(14,s 23 [(6,l 23)]),(6,l 23)]),(24,s 23 [(14,s 23 [(6,l 23)]),(6,l 23)]),(14,s 23 [(6,l 23)]),(6,l 23)]),(50,s 22 [(24,s 23 [(14,s 23 [(6,l 23)]),(6,l 23)]),(14,s 23 [(6,l 23)])]),(24,s 22 [(14,s 23 [(6,l 23)])]),(14,e)]),(42,s 22 [(24,s 22 [(14,s 23 [(6,l 23)])]),(14,e)]),(24,s 22 [(14,e)]),(14,e)]

private theorem v_part2 : V 16 [4095037,131071,31,4111] [4095037,131071,4111] 4095038 part2 = true := by decide +kernel
private theorem v_part154 : V 16 [4194271,131071,31,4111] [4194271,31,4111] 4194272 part154 = true := by decide +kernel
private theorem v_part1 : V 17 [131071,31,4111] [131071,31,4111] 131072 part1 = true := vb ⟨v_part2,⟨v_part154,⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩
private theorem v_part797 : V 16 [524287,263167,31,4111] [524287,263167,31,4111] 524288 part797 = true := by decide +kernel
private theorem v_part442 : V 16 [263167,253951,31,4111] [263167,253951,4111] 263168 part442 = true := by decide +kernel
private theorem v_part553 : V 16 [524287,253951,31,4111] [524287,253951,4111] 524288 part553 = true := by decide +kernel
private theorem v_part441 : V 17 [253951,31,4111] [253951,4111] 253952 part441 = true := vb ⟨v_part442,⟨(by decide +kernel),⟨v_part553,⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩
private theorem v_part796 : V 17 [263167,31,4111] [263167,31,4111] 263168 part796 = true := vb ⟨v_part797,⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩
private theorem certified : V 18 [31,4111] [31,4111] 124716 total = true := vb ⟨v_part1,⟨v_part441,⟨v_part796,⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩

theorem reject {X : Finset ℕ} (model : Model X need target)
    (state : Known X {31,4111} {31,4111}) (after : ∀p∈X\{31,4111},124716≤ p) : False := by
  have lb : floorMass ≤ need := by decide +kernel
  have ub : target ≤ ceilMass := by decide +kernel
  have outer : Model X floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer W1 W2 fb ps 18 [31,4111] [31,4111] 124716 total _ _ certified
  · simpa using state
  · simpa using after
end OMA.Weight257Check186

namespace OMA.Weight257Check186
open Finset Weight257Bands Weight257SmallCases Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

theorem as_quota {X : Finset ℕ} (pos : ∀p∈X,0< p) :
    Weight257Window.mass X=Weight257Bands.mass X := by
  apply prod_congr rfl
  intro p hp
  have pp : (0:ℚ)< p := by exact_mod_cast pos p hp
  unfold A quota
  field_simp

theorem lower_mass {a i : ℕ} {X : Finset ℕ} (ha : 256≤ a) (exp : a=i+1489)
    (pos : ∀p∈X,0< p)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^186*(∏p∈X,p)) :
    need ≤ Weight257Window.mass X := by
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at cast
  have pp : 0 < (∏p∈X,(p:ℚ)) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have big : (2:ℚ)^256≤2^a := pow_le_pow_right₀ (by norm_num) ha
  have goal : (2:ℚ)^a*target=2^i*257^186 := by
    rw [exp,pow_add]
    unfold target
    field_simp
  have eqm : Weight257Window.mass X=(∏p∈X,((p:ℚ)+1))/(∏p∈X,(p:ℚ)) := by
    rw [as_quota pos]
    unfold Weight257Bands.mass quota
    rw [prod_div_distrib]
  have norm : (2^a+1)*Weight257Window.mass X=(2:ℚ)^a*target := by
    rw [eqm,goal,←mul_div_assoc,div_eq_iff pp.ne']
    exact cast
  have val : Weight257Window.mass X=target*((2:ℚ)^a/(2^a+1)) := by
    rw [←mul_div_assoc,eq_div_iff (by positivity)]
    linarith only [norm]
  rw [val]
  apply mul_le_mul_of_nonneg_left _ (show 0≤ target by unfold target;positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [big]
end OMA.Weight257Check186

end

section

open OMA.Weight257ProofTable

namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣ c*k ∧ p≠5
  else if w%2=0 then 1< w/2 ∧ w/2< p ∧ w/2∣ p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2< c ∧ w/2∣ c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

def rows (c : ℕ) (xs : List ℕ) (start : ℕ) (ws : List ℕ) : Bool :=
  (List.range ws.length).all (fun i => decide (row c (start+i) xs (ws[i]?.getD 0)))

end OMA.Weight257FastRows

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure KnownRange (P : Finset ℕ) (lo hi : ℚ) (cut : ℕ) (yes no : List ℕ) : Prop
    extends Weight257Strong.Known P yes no where
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi
  small : ∀p∈P,p< cut → p∈yes

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤ B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣ q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(33554432/33554413) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by norm_num : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257QuotaForest

/- Multiplicatively closed lists of small multipliers. Any divisor of a
successor inside a fixed source belongs to that source, which bounds the
entire coefficient by a finite list of allowable smooth numbers. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257FastRows

private theorem smooth {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t< limit → d*t∈K) {k : ℕ}
    (pos : 0< k) (bound : k< limit) (factors : ∀d : ℕ,d.Prime → d∣ k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣ k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0< t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t< k := Nat.div_lt_self pos dp.one_lt
    have td : t∣ k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

theorem sparse_window {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {p c lim : ℕ} (fs : List ℕ) (ks : List (ℕ×ℕ)) (xs : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d)
    (range : p+1< c*lim) (positive : 0< c) (small : lim≤ cut)
    (tw : 2∈fs) (z : 257∈fs) (members : ∀q∈yes,c≤ q→q∈fs)
    (one : 1∈ks.map Prod.fst)
    (closed : ∀t∈(ks.map Prod.fst),∀d∈fs,d*t< lim→d*t∈ks.map Prod.fst)
    (cert : ks.all (fun v => decide (row c v.1 xs v.2))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have kb : k< lim := by rwa [eq,Nat.mul_lt_mul_left positive] at range
  have kp : 0< k := by by_contra! h'; rw [show k=0 by omega,Nat.mul_zero] at eq; omega
  have good : k∈ks.map Prod.fst := by
    apply smooth one closed kp kb
    intro d pd dk
    by_cases d2 : d=2
    · simpa [d2] using tw
    by_cases dz : d=257
    · simpa [dz] using z
    have dp : d∣ p+1 := eq ▸ (dk.trans (dvd_mul_left _ _))
    have member := h.r.child hp pd d2 dz dp
    have le := Nat.le_of_dvd kp dk
    exact members d (h.small d member (by omega)) (least d pd d2 (by simpa using dz) dp)
  obtain ⟨v,hv,pair⟩ := List.mem_map.mp good
  have check := of_decide_eq_true (List.all_eq_true.mp cert v hv)
  change row c v.1 xs v.2 at check
  rw [pair] at check
  have shift : c*k-1=p := by omega
  unfold row at check
  dsimp only at check
  rw [shift,←eq] at check
  split at check
  · exact check
  split at check
  · have := (h.r.prime p hp).two_le
    omega
  split at check
  · exact (check.2 (h.r.three hp check.1)).elim
  split at check
  · rcases (Nat.dvd_prime (h.r.prime p hp)).mp check.2.2 with v|v <;> omega
  · exact ((not_le_of_gt check.2.2.2.1) (least _ check.1 check.2.1
      (by simpa using check.2.2.1) check.2.2.2.2)).elim

inductive QBad where
  | lacks (p : ℕ)
  | strict (p : ℕ) (S : List ℕ)
  | sq (p c : ℕ)

def QBad.p : QBad → ℕ
  | .lacks p | .strict p _ | .sq p _ => p

def qbadOK (hi : ℚ) (yes no : List ℕ) : QBad → Bool
  | .lacks p => decide (p ∈ no)
  | .strict p S => S.all (fun y => decide (y = p ∨ y ∈ yes)) && decide (hi ≤ ∏ y ∈ S.toFinset, A y)
  | .sq p c => decide (c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c * c ∣ p + 1)

theorem qbad_sound {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {b : QBad} (ok : qbadOK hi yes no b = true) : b.p ∉ P := by
  cases b with
  | lacks p => exact h.lacks p (of_decide_eq_true ok)
  | strict p S =>
    intro hp
    simp only [qbadOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    have sub : S.toFinset ⊆ P := fun y hy => by
      rcases ok.1 y (List.mem_toFinset.mp hy) with rfl | hy'
      · exact hp
      · exact h.has y hy'
    exact (not_le_of_gt (h.strict S.toFinset sub)) ok.2
  | sq p c =>
    intro hp
    obtain ⟨pc, c2, cz, dv⟩ := of_decide_eq_true ok
    exact h.r.square hp pc c2 cz dv

inductive QStep where
  | same (c q : ℕ)
  | sparse (c lim : ℕ) (ks : List (ℕ × ℕ)) (xs : List ℕ)

def QStep.c : QStep → ℕ
  | .same c _ | .sparse c _ _ _ => c

def qstepOK (cut : ℕ) (yes : List ℕ) (tbl : List (ℕ × ℚ)) (badPs : List ℕ) : QStep → Bool
  | .same c q => decide (q ∈ yes ∧ c.Prime ∧ c ≠ 2 ∧ c ≠ 257 ∧ c ∣ q + 1 ∧ A c * W tbl q ≤ W tbl c)
  | .sparse c lim ks xs =>
    let fs := 2 :: 257 :: yes.filter (fun q => decide (c ≤ q))
    decide (0 < c ∧ lim ≤ cut ∧ 2 ≤ c * lim - 1 ∧ A c * B (c * lim - 1) ≤ W tbl c ∧
      1 ∈ ks.map Prod.fst ∧
      (∀ t ∈ ks.map Prod.fst, ∀ d ∈ fs, d * t < lim → d * t ∈ ks.map Prod.fst)) &&
      ks.all (fun v => decide (row c v.1 xs v.2)) &&
      xs.all (fun p => decide (p ∈ badPs ∨ A c * W tbl p ≤ W tbl c))

theorem qstep_sound {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {tbl : List (ℕ × ℚ)}
    (rows : tbl.all (fun x => decide (A x.1 ≤ x.2 ∧ x.2 ≤ B x.1)) = true)
    {badPs : List ℕ} (hb : ∀ q ∈ badPs, q ∉ P)
    {st : QStep} (ok : qstepOK cut yes tbl badPs st = true)
    {p : ℕ} (hp : p ∈ P) (edge : st.c ∣ p + 1)
    (least : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({257} : Finset ℕ) → d ∣ p + 1 → st.c ≤ d) :
    A st.c * W tbl p ≤ W tbl st.c := by
  cases st with
  | same c q =>
    obtain ⟨qy, pc, c2, cz, dq, le⟩ := of_decide_eq_true ok
    have eq := h.r.same hp (h.has q qy) pc c2 cz edge dq
    exact eq ▸ le
  | sparse c lim ks xs =>
    simp only [qstepOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨cpos, lcut, two, cap, one, closed⟩, cert⟩, xok⟩ := ok
    by_cases far : c * lim ≤ p + 1
    · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two (Nat.sub_le_of_le_add far))
      exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0 ≤ A c)).trans cap
    · have small := sparse_window (lim := lim) h (2 :: 257 :: yes.filter (fun q => decide (c ≤ q)))
        ks xs hp edge least (Nat.lt_of_not_ge far) cpos lcut
        (by simp) (by simp)
        (fun q hq hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hq, decide_eq_true hc⟩)))
        one closed (List.all_eq_true.mpr fun v hv => decide_eq_true (cert v hv))
      rcases xok p small with bad | good
      · exact (hb p bad hp).elim
      · exact good

theorem quotaRejectWith {P : Finset ℕ} {lo hi tail : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) (tbl : List (ℕ × ℚ)) (R : Finset ℕ)
    (bads : List QBad) (steps : List QStep)
    (hcap : (∀ p ∈ P, p.Prime ∧ p ≠ 2) → Rules P → (w : ℕ → ℚ) →
      (∀ p ∈ P, A p ≤ w p ∧ w p ≤ B p) →
      (∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({257} : Finset ℕ) → d ∣ p + 1 → c ≤ d) → w c ≠ B c → A c * w p ≤ w c) →
      (∀ p ∈ P, p ∈ smallRoots → p ∈ R) → (∀ p ∈ R, 1 ≤ w p) →
      (∏ p ∈ P, A p) ≤ (∏ p ∈ R, w p) * tail)
    (rows : tbl.all (fun x => decide (A x.1 ≤ x.2 ∧ x.2 ≤ B x.1)) = true := by decide +kernel)
    (hbads : bads.all (qbadOK hi yes no) = true := by decide +kernel)
    (hsteps : steps.all (qstepOK cut yes tbl (bads.map QBad.p)) = true := by decide +kernel)
    (hcov : tbl.all (fun x => decide (x.1 ∈ steps.map QStep.c)) = true := by decide +kernel)
    (hkeep : ∀ p ∈ smallRoots, p ∈ R ∨ p ∈ bads.map QBad.p := by decide +kernel)
    (hones : ∀ p ∈ R, 1 ≤ W tbl p := by decide +kernel)
    (hfin : (∏ p ∈ R, W tbl p) * tail < lo := by decide +kernel) : False := by
  have hb : ∀ q ∈ bads.map QBad.p, q ∉ P := fun q hq => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact qbad_sound h (List.all_eq_true.mp hbads b hb)
  have final := hcap (fun p hp => ⟨h.r.prime p hp, fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl)
    (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c _ edge least special => by
      have key := W_key special
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp key
      have cm := of_decide_eq_true (List.all_eq_true.mp hcov x hx)
      obtain ⟨st, hst, hsc⟩ := List.mem_map.mp cm
      rw [← hsc] at edge least ⊢
      exact qstep_sound h rows hb (List.all_eq_true.mp hsteps st hst) hp edge least)
    (fun p hp hx => (hkeep p hx).resolve_right fun b => hb p b hp)
    hones
  exact (not_lt_of_ge (h.lower.trans final)) hfin

theorem quotaReject {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) (tbl : List (ℕ × ℚ)) (R : Finset ℕ)
    (bads : List QBad) (steps : List QStep)
    (rows : tbl.all (fun x => decide (A x.1 ≤ x.2 ∧ x.2 ≤ B x.1)) = true := by decide +kernel)
    (hbads : bads.all (qbadOK hi yes no) = true := by decide +kernel)
    (hsteps : steps.all (qstepOK cut yes tbl (bads.map QBad.p)) = true := by decide +kernel)
    (hcov : tbl.all (fun x => decide (x.1 ∈ steps.map QStep.c)) = true := by decide +kernel)
    (hkeep : ∀ p ∈ smallRoots, p ∈ R ∨ p ∈ bads.map QBad.p := by decide +kernel)
    (hones : ∀ p ∈ R, 1 ≤ W tbl p := by decide +kernel)
    (hfin : (∏ p ∈ R, W tbl p) * (33554432 / 33554413) < lo := by decide +kernel) : False :=
  quotaRejectWith h tbl R bads steps cap rows hbads hsteps hcov hkeep hones hfin

end OMA.Weight257QuotaForest

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312A
private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(7,(11479887871/10000000000)),(31,(1290350463/1250000000)),(223,(10044901887/10000000000)),(16447,(312520831/312500000)),(63487,(1250027011/1250000000)),(131071,(5000068627/5000000000))] {7,31,16447,131071,263167,524287,528391,2113567,16842751}
    [.strict 61 [7,31,61],.lacks 991,.lacks 3967,.sq 7687 31,.sq 59581 31,.strict 1783 [7,31,223,1783],.lacks 3,.strict 127 [7,31,127],.lacks 4111,.lacks 8191]
    [.same 7 223,.sparse 31 2986 [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6)] [61,991,3967,7687,59581,63487],.sparse 223 1532 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14)] [1783],.sparse 16447 21 [(1,4),(2,14),(4,6),(8,10),(16,6)] [],.sparse 63487 6 [(1,4),(2,14),(4,6)] [],.sparse 131071 3 [(1,4),(2,22)] []]
end OMA.Weight257QuotaRow312A

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312B
private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(7,(5739912501/5000000000)),(31,(2580686793/2500000000)),(223,(2511211719/2500000000)),(8191,(5000640949/5000000000)),(63487,(5000080661/5000000000)),(131071,(10000082489/10000000000)),(262111,(5000030519/5000000000)),(263167,(10000041809/10000000000)),(524221,(5000011443/5000000000)),(524287,(10000032421/10000000000)),(528391,(625001421/625000000)),(1048573,(10000013347/10000000000)),(2113567,(5000004271/5000000000))] {7,31,8191,131071,263167,524287,528391,2113567,16842751}
    [.strict 61 [7,31,61],.lacks 991,.lacks 3967,.sq 7687 31,.sq 59581 31,.sq 123007 31,.strict 1783 [7,31,223,1783],.strict 16381 [7,31,223,8191,16381],.lacks 3,.strict 127 [7,31,127],.lacks 4111,.strict 16447 [7,31,223,8191,16447]]
    [.same 7 223,.sparse 31 4000 [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6),(3568,6),(3844,6),(3968,0)] [61,991,3967,7687,59581,63487,123007],.sparse 223 23543 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8191,4),(8192,10),(8224,6),(14272,6),(16382,10),(16384,6),(16448,34)] [1783],.sparse 8191 41 [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111],.sparse 63487 83 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,2102),(64,6)] [],.sparse 131071 25 [(1,4),(2,22),(4,6),(8,26),(16,6)] [],.sparse 262111 4 [(1,4),(2,0)] [524221],.sparse 263167 20 [(1,4),(2,214),(4,6),(8,10),(16,6)] [],.sparse 524221 11 [(1,4),(2,34),(4,6),(8,82)] [],.sparse 524287 3 [(1,4),(2,0)] [1048573],.sparse 528391 10 [(1,4),(2,22),(4,6),(8,58)] [],.sparse 1048573 6 [(1,4),(2,10),(4,6)] [],.sparse 2113567 3 [(1,4),(2,94)] []]
end OMA.Weight257QuotaRow312B

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

structure MassWindow (P : Finset ℕ) (lo hi : ℚ) : Prop where
  r : Rules P
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi

theorem pack {P : Finset ℕ} {lo hi : ℚ} (s : MassWindow P lo hi) (cut : ℕ) (yes no : List ℕ)
    (has : ∀p∈yes,p∈P) (lacks : ∀p∈no,p∉P)
    (overweight : hi ≤ A (cut-1) * ∏q∈yes.toFinset,A q) : KnownRange P lo hi cut yes no := by
  refine ⟨⟨s.r,has,lacks⟩,s.odd,s.lower,s.strict,?_⟩
  intro p hp hcut
  by_contra missing
  have fresh : p∉yes.toFinset := by simpa using missing
  have sub : yes.toFinset⊆P := fun q hq => has q (List.mem_toFinset.mp hq)
  have q := s.strict (insert p yes.toFinset) (insert_subset_iff.mpr ⟨hp,sub⟩)
  rw [prod_insert fresh] at q
  have pp : (0:ℚ)< p := by exact_mod_cast (s.r.prime p hp).pos
  have le : (p:ℚ)≤↑(cut-1) := by exact_mod_cast (show p≤ cut-1 by omega)
  have cp : (0:ℚ)<↑(cut-1) := pp.trans_le le
  have anti : A (cut-1) ≤ A p := by
    unfold A
    linarith [one_div_le_one_div_of_le pp le]
  have m0 : 0≤∏q∈yes.toFinset,A q := prod_nonneg fun _ _ => by unfold A; positivity
  exact (not_le_of_gt q) (overweight.trans (mul_le_mul_of_nonneg_right anti m0))

private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0< U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

private theorem range_of_ratio {P : Finset ℕ} {U V : ℕ} {lo hi g : ℚ}
    (r : Rules P) (odd : 2∉P)
    (bound : 4294967296≤ U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p))
    (scale : (V:ℚ)/(U:ℚ)=g) (sl : lo*(4294967297/4294967296)≤ g) (sh : g≤ hi) :
    MassWindow P lo hi := by
  have up : 0< U := by omega
  have uc : (4294967296:ℚ)≤ U := by exact_mod_cast bound
  have mult := (ratio r.prime up eq).trans scale
  have posU : 0<(U:ℚ) := by positivity
  have facL : 1<((U:ℚ)+1)/(U:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((U:ℚ)+1)/(U:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  refine ⟨r,odd,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  · intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

theorem scales {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j ∧
    (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  constructor
  · rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  · rw [←s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp

private theorem shrink {P Q : Finset ℕ} {U i j : ℕ} (r : Rules P) (sub : Q⊆P)
    (prime : ∀p∈Q,p.Prime) (eq : U*(∏p∈Q,(p+1))=2^i*257^j*(∏p∈Q,p)) : Rules Q where
  prime := prime
  outside := fun d => r.outside (sub d)
  child := fun {_p _c} hp => child prime eq hp
  same := fun {_p _q _c} hp hq => r.same (sub hp) (sub hq)
  square := fun {_p _c} hp => r.square (sub hp)
  three := fun {_p} hp => r.three (sub hp)
  light := fun S hS => r.light S (fun _ h => sub (hS h))

theorem on_x {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (ha : 32≤ a)
    (sl : lo*(4294967297/4294967296)≤ weight j) (sh : weight j≤ hi) : MassWindow X lo hi :=
  range_of_ratio (shrink r subset_union_left s.xp s.left)
    (fun hp => odd (mem_union_left _ hp)) (Nat.pow_le_pow_right (by decide : 0<2) ha)
    s.left (scales s).1 sl sh

theorem on_y {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (he : 32≤ e)
    (sl : lo*(4294967297/4294967296)≤2/weight j) (sh : 2/weight j≤ hi) : MassWindow Y lo hi :=
  range_of_ratio (shrink r subset_union_right s.yp s.right)
    (fun hp => odd (mem_union_right _ hp)) ((by decide : 4294967296≤(257:ℕ)^32).trans
      (Nat.pow_le_pow_right (by decide) he)) s.right (scales s).2 sl sh
end OMA.Weight257QuotaForest

end

section

open scoped BigOperators
namespace OMA.Weight257.SmallExclusions607
def blocks : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),
  (18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def fixed : Finset ℕ := {3,5,7,19,31,223,607}

def picked (w : ℕ×ℕ) : Finset ℕ :=
  (if 607∣w.2 then {3,5,19,607} else ∅) ∪
  (if 223∣w.2 then {7,223} else ∅) ∪
  (if 31∣w.2 then {31} else ∅)

private theorem partition_data :
    ∀w∈blocks, picked w⊆fixed ∧ 0<w.2 ∧ 0<4196191/w.2 ∧
    (∏p∈picked w,(p+1))*w.2=2^w.1*(∏p∈picked w,p) ∧
    (∏p∈fixed\picked w,(p+1))*(4196191/w.2)=2^(23-w.1)*(∏p∈fixed\picked w,p) := by
  decide +kernel

private theorem attach {s c h t : ℕ} {U B : Finset ℕ} (cp : 0<c) (dis : Disjoint U B)
    (balance : s*2^h*(∏p∈U,(p+1))=t*c*(∏p∈U,p))
    (block : (∏p∈B,(p+1))*c=2^h*(∏p∈B,p)) :
    s*(∏p∈U∪B,(p+1))=t*(∏p∈U∪B,p) := by
  rw [Finset.prod_union dis,Finset.prod_union dis]
  apply Nat.eq_of_mul_eq_mul_left cp
  calc
    _ = s*(∏p∈U,(p+1))*((∏p∈B,(p+1))*c) := by ring
    _ = s*(∏p∈U,(p+1))*(2^h*(∏p∈B,p)) := by rw [block]
    _ = (s*2^h*(∏p∈U,(p+1)))*(∏p∈B,p) := by ring
    _ = (t*c*(∏p∈U,p))*(∏p∈B,p) := by rw [balance]
    _ = _ := by ring

/- The eight possible allocations put complete prime chains on the two sides. -/
theorem restore_exact {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (wm : w∈blocks) (uv : Disjoint U V) (off : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) :
    ∃ X Y : Finset ℕ, X=U∪picked w ∧ Y=V∪(fixed\picked w) ∧ Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*(∏p∈X,p) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(∏p∈Y,p) := by
  obtain ⟨sub,wp,dp,bc,cc⟩ := partition_data w wm
  let B := picked w
  let C := fixed\B
  have cert : ∀p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 ∧ p≤607 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have away (p : ℕ) (mp : p∈U∪V) (mf : p∈fixed) : False := by
    have m := (pr p mp).1
    have n := (cert p mf).2.2.2
    have eq : p=607 := by omega
    exact off (eq ▸ mp)
  have csub (p : ℕ) (mc : p∈C) : p∈fixed := (Finset.mem_sdiff.mp mc).1
  have dub : Disjoint U B := Finset.disjoint_left.mpr (fun p pu pb =>
    away p (Finset.mem_union_left V pu) (sub pb))
  have dvc : Disjoint V C := Finset.disjoint_left.mpr (fun p pv pc =>
    away p (Finset.mem_union_right U pv) (csub p pc))
  have dxy : Disjoint (U∪B) (V∪C) := by
    apply Finset.disjoint_left.mpr
    intro p px py
    rcases Finset.mem_union.mp px with pu|pb <;> rcases Finset.mem_union.mp py with pv|pc
    · exact Finset.disjoint_left.mp uv pu pv
    · exact away p (Finset.mem_union_left V pu) (csub p pc)
    · exact away p (Finset.mem_union_right U pv) (sub pb)
    · exact (Finset.mem_sdiff.mp pc).2 pb
  have pfix (p : ℕ) (mp : p∈fixed) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨a,b,c,_⟩ := cert p mp
    exact ⟨a,b,c⟩
  have pbig (p : ℕ) (mp : p∈U∪V) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨b,a⟩ := pr p mp
    exact ⟨a,by omega,by omega⟩
  refine ⟨U∪B,V∪C,rfl,rfl,dxy,?_,?_,?_,attach wp dub binary bc,attach dp dvc odd cc⟩
  · by_cases mp : 5∈B
    · exact Or.inl (Finset.mem_union_right U mp)
    · exact Or.inr (Finset.mem_union_right V (Finset.mem_sdiff.mpr ⟨by decide,mp⟩))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_left V m))
      (fun m => pfix p (sub m))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_right U m))
      (fun m => pfix p (csub p m))

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257Strong OMA.Weight257SmallCases OMA.Weight257Bands
open OMA.Weight257QuotaForest

private theorem next_floor {S : Finset ℕ} {p M : ℕ} {u : ℚ}
    (pm : 0 < p) (mp : 0 < M) (outside : p∉S) (bound : mass (insert p S)< u)
    (threshold : u≤ quota M*mass S) : M< p := by
  by_contra! order
  have ppos : (0:ℚ)< p := by exact_mod_cast pm
  have mpos : (0:ℚ)< M := by exact_mod_cast mp
  have leq : (p:ℚ)≤ M := by exact_mod_cast order
  have anti : quota M ≤ quota p := by
    unfold quota
    apply (div_le_div_iff₀ mpos ppos).mpr
    nlinarith
  have positive : 0 ≤ mass S := by unfold mass quota; apply prod_nonneg; intros; positivity
  rw [show mass (insert p S)=quota p*mass S from prod_insert outside] at bound
  exact (not_le_of_gt bound) (threshold.trans (mul_le_mul_of_nonneg_right anti positive))

theorem exclude186 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 186 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257)
    (ha : 256≤ a) (he : 32≤ e) (ai : a=i+1489)
    (x31 : 31∈X) (ys : ({3,5,7,19,223,607}:Finset ℕ)⊆Y) : False := by
  have uP (p : ℕ) (hp : p∈X∪Y) := And.intro (pr p hp).1 (pr p hp).2.1
  have outside : 257∉X∪Y := fun hp => (pr 257 hp).2.2 rfl
  have caps := source_caps s
  have full := union_balance s
  have rules := buildRules uP outside (s.supp (by decide) : 5∈X∪Y) full
  have n3967 : 3967∉X∪Y := by
    intro hp
    have xpos := (same_side s hp (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr x31
    have sub : ({31,3967}:Finset ℕ)⊆X := insert_subset_iff.mpr ⟨x31,singleton_subset_iff.mpr xpos⟩
    exact (not_le_of_gt (caps.1 _ sub)) (by decide +kernel)
  have has4111 : 4111∈X∪Y := by
    by_contra away
    apply OMA.Weight257Branch10.reject _ uP (by omega) he full
    refine ⟨rules,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact s.supp (by decide) | exact Finset.mem_union_right _ (ys (by decide))
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
  have x4111 : 4111∈X := by
    apply (mem_union.mp has4111).resolve_right
    intro y4111
    have sub : ({3,5,7,19,223,607,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact ys (by decide)
    exact (not_le_of_gt (caps.2 _ sub)) (by decide +kernel)
  have xs : ({31,4111}:Finset ℕ)⊆X := insert_subset_iff.mpr ⟨x31,singleton_subset_iff.mpr x4111⟩
  have inP {p : ℕ} (hp : p∈X) : p∈X∪Y := mem_union_left _ hp
  have rulesX : Rules X := {
    prime := s.xp
    outside := fun h => outside (inP h)
    child := fun {p c} hp => child s.xp s.left hp
    same := fun {p q c} hp hq => rules.same (inP hp) (inP hq)
    square := fun {p c} hp => rules.square (inP hp)
    three := fun {p} hp => rules.three (inP hp)
    light := fun T h => rules.light T (fun _ u => inP (h u)) }
  apply OMA.Weight257Check186.reject
  · refine ⟨rulesX,fun p hp => (pr p (inP hp)).2.1,
      OMA.Weight257Check186.lower_mass ha ai (fun p hp => (s.xp p hp).pos) s.left,?_⟩
    intro T sub
    rw [OMA.Weight257Check186.as_quota (fun p hp => (s.xp p (sub hp)).pos)]
    have lg : (257^186:ℕ).log2=1489 := by decide +kernel
    simpa only [weight,lg,OMA.Weight257Check186.target] using caps.1 T sub
  · exact ⟨xs,fun _ h _ => h⟩
  · intro p hp
    obtain ⟨px,notcore⟩ := mem_sdiff.mp hp
    exact next_floor (s.xp p px).pos (by decide) notcore
      (caps.1 _ (insert_subset_iff.mpr ⟨px,xs⟩)) (by decide +kernel)

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257Strong OMA.Weight257SmallCases OMA.Weight257Bands
open OMA.Weight257QuotaForest

theorem exclude312 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 312 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257) (he : 32≤ e) (n991 : 991∉X∪Y)
    (xs : ({3,5,19,607}:Finset ℕ)⊆X) (ys : ({7,31,223}:Finset ℕ)⊆Y) : False := by
  have uP (p : ℕ) (hp : p∈X∪Y) := And.intro (pr p hp).1 (pr p hp).2.1
  have outside : 257∉X∪Y := fun hp => (pr 257 hp).2.2 rfl
  have rules := buildRules uP outside (s.supp (by decide) : 5∈X∪Y) (union_balance s)
  have x3 : 3∈X := xs (by decide)
  have x5 : 5∈X := xs (by decide)
  have x19 : 19∈X := xs (by decide)
  have x607 : 607∈X := xs (by decide)
  have y7 : 7∈Y := ys (by decide)
  have y31 : 31∈Y := ys (by decide)
  have y223 : 223∈Y := ys (by decide)
  have n3967y : 3967∉Y := by
    intro y3967
    have sub : ({7,31,223,3967}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have n4111y : 4111∉Y := by
    intro y4111
    have sub : ({7,31,223,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have n3y := xdis s.dis x3
  have n5y := xdis s.dis x5
  have n19y := xdis s.dis x19
  have n607y := xdis s.dis x607
  have n991y : 991∉Y := fun y => n991 (mem_union_right _ y)
  have win : MassWindow Y (59260415679821/50000000000000) (59260415693619/50000000000000) :=
    on_y s rules (fun h => (uP 2 h).2 rfl) he (by decide +kernel) (by decide +kernel)
  by_cases y8191 : 8191∈Y
  · apply OMA.Weight257QuotaRow312B.reject
    apply pack win 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel
  · apply OMA.Weight257QuotaRow312A.reject
    apply pack win 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257SmallCases

theorem no_fixed_186_312 {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j:ℕ).log2≤ a) (je : j≤ e) (wm : w∈blocks)
    (uv : Disjoint U V) (off607 : 607∉U∪V) (off991 : 991∉U∪V)
    (pr : ∀p∈U∪V,607≤ p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    (j,w)≠(186,5,31) ∧ (j,w)≠(312,10,607) := by
  obtain ⟨X,Y,xm,ym,dis,_,xp,yp,xb,yb⟩ := restore_exact wm uv off607 pr binary odd
  have rx (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp h).elim (xp p) (yp p)
  have supp : OMA.Weight257Bands.fixed⊆X∪Y := by
    have sub : OMA.Weight257Bands.fixed⊆fixed := by decide
    intro p hp
    by_cases hb : p∈picked w
    · exact mem_union_left _ (xm ▸ mem_union_right U hb)
    · exact mem_union_right _ (ym ▸ mem_union_right V (mem_sdiff.mpr ⟨sub hp,hb⟩))
  have n991 : 991∉X∪Y := by
    have sub : picked w⊆fixed := by
      simp only [blocks,mem_insert,mem_singleton] at wm
      rcases wm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    intro h
    rw [xm,ym] at h
    rcases mem_union.mp h with x|y
    · rcases mem_union.mp x with u|b
      · exact off991 (mem_union_left _ u)
      · exact (by decide : 991∉fixed) (sub b)
    · rcases mem_union.mp y with v|c
      · exact off991 (mem_union_right _ v)
      · exact (by decide : 991∉fixed) (mem_sdiff.mp c).1
  have s : Sources a e (a-(257^j:ℕ).log2) j ((257^j:ℕ).log2+1) (e-j) X Y :=
    ⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,dis,supp,xb,yb,by omega,by omega⟩
  constructor
  · intro impossible
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj impossible
    have lg : (257^186:ℕ).log2=1489 := by decide +kernel
    apply exclude186 s rx (by omega) (by omega) (by omega)
    · rw [xm]; exact mem_union_right _ (by decide)
    · rw [ym]
      exact (show ({3,5,7,19,223,607}:Finset ℕ)⊆fixed\picked (5,31) by decide).trans subset_union_right
  · intro impossible
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj impossible
    apply exclude312 s rx (by omega) n991
    · rw [xm]
      exact (show ({3,5,19,607}:Finset ℕ)⊆picked (10,607) by decide).trans subset_union_right
    · rw [ym]
      exact (show ({7,31,223}:Finset ℕ)⊆fixed\picked (10,607) by decide).trans subset_union_right

end OMA.Weight257.SmallExclusions607

end

end

section
/- A single exact source determines every ordinary-prime edge of its own forest. -/
namespace OMA.Weight257Single
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0<U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

theorem window {P : Finset ℕ} {T i k : ℕ} {lo hi g : ℚ}
    (pr : ∀p∈P,p.Prime) (odd : 2∉P) (off : 257∉P)
    (three : ∀p∈P, ¬3∣p+1 ∨ p=5)
    (bound : 4294967296≤T)
    (eqn : (T+1)*(∏p∈P,(p+1))=2^i*257^k*(∏p∈P,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g)
    (sl : lo*(4294967297/4294967296)≤g) (sh : g≤hi) (hiTwo : hi≤2) :
    MassWindow P lo hi := by
  have up : 0<T := by omega
  have uc : (4294967296:ℚ)≤T := by exact_mod_cast bound
  have mult := (ratio pr up eqn).trans scale
  have posU : 0<(T:ℚ) := by positivity
  have facL : 1<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((T:ℚ)+1)/(T:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  have lower : lo≤∏p∈P,A p := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((T:ℚ)+1)/(T:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  have strict : ∀ S⊆P, (∏p∈S,A p)<hi := by
    intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

  have only : ∀ c : ℕ, c.Prime → c ∣ 2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h | h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have lifted : (2^0+1)*(T+1)*(∏p∈P,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈P,p) := by
    calc _ = 2*((T+1)*(∏p∈P,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,fun e => odd (e ▸ hp)⟩) only lifted
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (strict S hS).trans_le hiTwo⟩,odd,lower,strict⟩

theorem dyadic_scale {a d j : ℕ} (da : d≤a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

end OMA.Weight257Single

end

section
/- Root tail at the first additional Mersenne root, 2147483647. -/
namespace OMA.Weight257SingleHigh
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 1,3 => 3
  | 2,1 => 13
  | 2,2 => 3
  | 2,3 => 223
  | 3,1 => 3
  | 3,3 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 4,3 => 11
  | 5,1 => 3
  | 5,3 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 6,3 => 13
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 9,2 => 41
  | 10,0 => 3
  | 10,2 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 11,2 => 743
  | 12,0 => 3
  | 12,1 => 29
  | 12,2 => 3
  | 13,1 => 3
  | 13,2 => 7
  | 14,0 => 3
  | 14,1 => 13
  | 14,2 => 3
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 17,1 => 3
  | 18,0 => 3
  | 18,1 => 11
  | 19,1 => 3
  | 20,0 => 3
  | 20,1 => 23
  | 21,0 => 7
  | 21,1 => 3
  | 22,0 => 3
  | 22,1 => 239
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | 26,0 => 3
  | 27,0 => 7
  | 28,0 => 3
  | 29,0 => 233
  | 30,0 => 3
  | _, _ => 1
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<2147483647)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈OMA.Weight257QuotaForest.smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<33 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 33, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<2147483647 → n∈OMA.Weight257QuotaForest.smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈OMA.Weight257QuotaForest.smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(2147483647/2147483628) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<2147483647)
  let V := L.filter (fun p => ¬p<2147483647)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (2147483647/2147483628:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=2147483647) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by norm_num : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257SingleHigh

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391A
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 14627 [7,223] [16447]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(7,(11479859909/10000000000)),(223,(502243871/500000000)),(131071,(39062941/39062500)),(263167,(1250009027/1250000000))] {7,131071,263167,524287,528391,2113567,16842751}
    [.strict 1783 [7,223,1783],.strict 3 [3],.strict 31 [7,31],.strict 127 [7,127],.strict 4111 [7,223,4111],.strict 8191 [7,223,8191],.lacks 16447]
    [.same 7 223,.sparse 223 2622 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6)] [1783],.sparse 131071 5 [(1,4),(2,22),(4,6)] [],.sparse 263167 3 [(1,4),(2,214)] []]
end OMA.Weight257QuotaRow391A

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391B
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 132120 [7,223,16447] [263167]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(7,(717488897/625000000)),(223,(5022422279/5000000000)),(16447,(2000121903/2000000000)),(524287,(312500941/312500000)),(528391,(10000020427/10000000000)),(1048573,(5000005519/5000000000)),(2113567,(10000006233/10000000000))] {7,16447,524287,528391,2113567,16842751}
    [.strict 1783 [7,223,1783],.sq 6365311 223,.strict 3 [3],.strict 31 [7,31],.strict 127 [7,127],.strict 4111 [7,223,4111],.strict 8191 [7,223,8191],.strict 131071 [7,223,16447,131071],.lacks 263167]
    [.same 7 223,.sparse 223 59714 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4)] [1783,6365311],.sparse 16447 810 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6)] [],.sparse 524287 4 [(1,4),(2,0)] [1048573],.sparse 528391 26 [(1,4),(2,22),(4,6),(8,58),(16,6)] [],.sparse 1048573 13 [(1,4),(2,10),(4,6),(8,14)] [],.sparse 2113567 7 [(1,4),(2,94),(4,6)] []]
end OMA.Weight257QuotaRow391B

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391C
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 265322 [7,223,16447,263167] [524287]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(7,(11479821633/10000000000)),(223,(1255605491/1250000000)),(16447,(10000608889/10000000000)),(263167,(5000019437/5000000000)),(528391,(10000019801/10000000000)),(2113567,(10000005607/10000000000))] {7,16447,263167,528391,2113567,16842751}
    [.strict 1783 [7,223,1783],.sq 6365311 223,.sq 22179133 223,.strict 3 [3],.strict 31 [7,31],.strict 127 [7,127],.strict 4111 [7,223,4111],.strict 8191 [7,223,8191],.strict 131071 [7,223,16447,131071],.lacks 524287]
    [.same 7 223,.sparse 223 102528 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4),(65536,6),(65788,6),(65792,10),(66049,4),(99458,0)] [1783,6365311,22179133],.sparse 16447 1390 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6),(1024,6),(1028,10)] [],.sparse 263167 87 [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14),(64,6)] [],.sparse 528391 44 [(1,4),(2,22),(4,6),(8,58),(16,6),(32,166)] [],.sparse 2113567 11 [(1,4),(2,94),(4,6),(8,10)] []]
end OMA.Weight257QuotaRow391C

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391D
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 537156 [7,223,16447,263167,524287] []
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaRejectWith h [(7,(5739910659/5000000000)),(223,(10044843653/10000000000)),(16447,(2000121723/2000000000)),(263167,(50000193/50000000)),(524287,(2500007303/2500000000)),(1048573,(5000005069/5000000000)),(2113567,(10000005333/10000000000))] {7,16447,263167,524287,2113567,16842751}
    [.strict 1783 [7,223,1783],.sq 6365311 223,.sq 22179133 223,.strict 3 [3],.strict 31 [7,31],.strict 127 [7,127],.strict 4111 [7,223,4111],.strict 8191 [7,223,8191],.strict 131071 [7,223,16447,131071],.strict 528391 [7,223,16447,263167,524287,528391]]
    [.same 7 223,.sparse 223 149234 [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4),(65536,6),(65788,6),(65792,10),(66049,4),(99458,0),(114176,14),(114622,6),(131072,10),(131576,8506),(131584,6),(132098,278)] [1783,6365311,22179133],.sparse 16447 2023 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6),(1024,6),(1028,10)] [],.sparse 263167 127 [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14),(64,6)] [],.sparse 524287 4 [(1,4),(2,0)] [1048573],.sparse 1048573 32 [(1,4),(2,10),(4,6),(8,14),(16,6)] [],.sparse 2113567 16 [(1,4),(2,94),(4,6),(8,10)] []] OMA.Weight257SingleHigh.cap
end OMA.Weight257QuotaRow391D

end

section
/- The dyadic equation at record (391,8,223) is inconsistent. -/
namespace OMA.Weight257Records
open Finset Weight257QuotaForest Weight257Single

theorem no_391 {a : ℕ} {U : Finset ℕ}
    (da : (257^391 : ℕ).log2≤a) (ha : 32≤a)
    (pr : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (eqn : (2^a+1)*2^8*(∏p∈U,(p+1))=
      2^(a-(257^391 : ℕ).log2)*257^391*223*(∏p∈U,p)) : False := by
  let X := insert 7 (insert 223 U)
  have not7 : 7∉U := fun h => by have := (pr _ h).1; omega
  have not223 : 223∉U := fun h => by have := (pr _ h).1; omega
  have h7 : 7∈X := by simp [X]
  have h223 : 223∈X := by simp [X]
  have fresh : 7∉insert 223 U := by simp [not7]
  have specs (p : ℕ) (h : p∈X) : p.Prime ∧ p≠2 ∧ p≠257 ∧ ¬3∣p+1 := by
    rcases mem_insert.mp h with rfl|h
    · decide
    rcases mem_insert.mp h with rfl|h
    · decide +kernel
    obtain ⟨hp,pp,p3⟩ := pr p h
    exact ⟨pp,by omega,by omega,p3⟩
  have source : (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^391:ℕ).log2)*257^391*(∏p∈X,p) := by
    simp only [X, prod_insert fresh,prod_insert not223,Nat.reduceAdd]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<223)
    calc
      _ = ((2^a+1)*2^8*(∏p∈U,(p+1)))*(7*223) := by ring
      _ = _ := by rw [eqn]; generalize (257:ℕ)^391 = z; ring
  have s : MassWindow X (114806055087297/100000000000000) (28701513778507/25000000000000) :=
    window (fun p h => (specs p h).1) (fun h => (specs _ h).2.1 rfl)
      (fun h => (specs _ h).2.2.1 rfl) (fun p h => Or.inl (specs p h).2.2.2)
      (T:=2^a) (Nat.pow_le_pow_right (by decide : 0<2) ha) source (dyadic_scale da)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h1 : 16447∈X
  · by_cases h2 : 263167∈X
    · by_cases h3 : 524287∈X
      · exact Weight257QuotaRow391D.reject (pack s 537156 [7,223,16447,263167,524287] []
          (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl|rfl|rfl <;> assumption) (by simp) (by decide +kernel))
      · exact Weight257QuotaRow391C.reject (pack s 265322 [7,223,16447,263167] [524287]
          (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl|rfl <;> assumption) (by simpa using h3) (by decide +kernel))
    · exact Weight257QuotaRow391B.reject (pack s 132120 [7,223,16447] [263167]
        (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl <;> assumption) (by simpa using h2) (by decide +kernel))
  · exact Weight257QuotaRow391A.reject (pack s 14627 [7,223] [16447]
      (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl <;> assumption) (by simpa using h1) (by decide +kernel))

end OMA.Weight257Records

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow889A
private abbrev H (P : Finset ℕ) := KnownRange P (25003885964153/25000000000000) (1000155438799/1000000000000) 6434 [] [8191]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(16447,(10000659741/10000000000)),(131071,(10000130403/10000000000))] {16447,131071,263167,524287,528391,2113567,16842751}
    [.strict 3 [3],.strict 7 [7],.strict 31 [31],.strict 127 [127],.strict 4111 [4111],.lacks 8191]
    [.sparse 16447 24 [(1,4),(2,14),(4,6),(8,10),(16,6)] [],.sparse 131071 3 [(1,4),(2,22)] []]
end OMA.Weight257QuotaRow889A

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow889B
private abbrev H (P : Finset ℕ) := KnownRange P (25003885964153/25000000000000) (1000155438799/1000000000000) 29986 [8191] []
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(8191,(10001285143/10000000000)),(131071,(5000042867/5000000000)),(262111,(5000032141/5000000000)),(263167,(5000022527/5000000000)),(524221,(1000002613/1000000000)),(524287,(2000007133/2000000000)),(528391,(500001299/500000000)),(1048573,(10000016591/10000000000))] {8191,131071,263167,524287,528391,2113567,16842751}
    [.strict 16381 [8191,16381],.strict 3 [3],.strict 7 [7],.strict 31 [31],.strict 127 [127],.strict 4111 [4111],.strict 16447 [8191,16447]]
    [.sparse 8191 38 [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111],.sparse 131071 17 [(1,4),(2,22),(4,6),(8,26),(16,6)] [],.sparse 262111 3 [(1,4),(2,0)] [524221],.sparse 263167 11 [(1,4),(2,214),(4,6),(8,10)] [],.sparse 524221 6 [(1,4),(2,34),(4,6)] [],.sparse 524287 3 [(1,4),(2,0)] [1048573],.sparse 528391 6 [(1,4),(2,22),(4,6)] [],.sparse 1048573 3 [(1,4),(2,10)] []]
end OMA.Weight257QuotaRow889B

end

section
/- The dyadic equation at record (889,0,1) is already inconsistent on its own. -/
namespace OMA.Weight257Records
open Finset Weight257QuotaForest Weight257Single

theorem no_889 {a : ℕ} {U : Finset ℕ}
    (da : (257^889 : ℕ).log2≤a) (ha : 32≤a)
    (pr : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (eqn : (2^a+1)*(∏p∈U,(p+1))=2^(a-(257^889 : ℕ).log2)*257^889*(∏p∈U,p)) :
    False := by
  have s : MassWindow U (25003885964153/25000000000000) (1000155438799/1000000000000) :=
    window (fun p h => (pr p h).2.1) (fun h => by have := (pr _ h).1; omega)
      (fun h => by have := (pr _ h).1; omega) (fun p h => Or.inl (pr p h).2.2)
      (T:=2^a) (Nat.pow_le_pow_right (by decide : 0<2) ha) eqn (dyadic_scale da)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h : 8191∈U
  · exact Weight257QuotaRow889B.reject (pack s 29986 [8191] []
      (by simpa using h) (by simp) (by decide +kernel))
  · exact Weight257QuotaRow889A.reject (pack s 6434 [] [8191]
      (by simp) (by simpa using h) (by decide +kernel))

end OMA.Weight257Records

end

section
/- The companion with j=703 and record (18,607*223) in the registered #53043.H3 is impossible. -/

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow703A
private abbrev H (P : Finset ℕ) := KnownRange P (5161784857163/5000000000000) (51617848583649/50000000000000) 10437 [31] [3,5,7,19,223,607,991,16447]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(31,(2064556787/2000000000)),(63487,(10000196937/10000000000)),(131071,(10000118103/10000000000))] {31,131071,263167,524287,528391,2113567,16842751}
    [.strict 61 [31,61],.lacks 991,.strict 3967 [31,3967],.sq 7687 31,.sq 59581 31,.lacks 3,.lacks 7,.strict 127 [31,127],.strict 4111 [31,4111],.strict 8191 [31,8191],.lacks 16447]
    [.sparse 31 3277 [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(248,0),(256,6),(257,4),(496,6),(512,118),(514,6),(961,4),(992,14),(1024,6),(1028,22),(1922,0),(1984,6),(2048,0),(2056,6)] [61,991,3967,7687,59581,63487],.sparse 63487 8 [(1,4),(2,14),(4,6)] [],.sparse 131071 4 [(1,4),(2,22)] []]
end OMA.Weight257QuotaRow703A

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow703B
private abbrev H (P : Finset ℕ) := KnownRange P (5161784857163/5000000000000) (51617848583649/50000000000000) 28561 [31,16447] [3,5,7,19,223,607,991]
theorem reject {P : Finset ℕ} (h : H P) : False :=
  quotaReject h [(31,(10322744669/10000000000)),(16447,(10000609399/10000000000)),(63487,(5000079449/5000000000)),(131071,(156251251/156250000)),(263167,(1250004923/1250000000)),(524287,(2500007499/2500000000)),(528391,(10000020311/10000000000)),(1048573,(5000005461/5000000000)),(2113567,(10000006117/10000000000)),(4194271,(10000003769/10000000000))] {31,16447,131071,263167,524287,528391,2113567,16842751}
    [.strict 61 [31,61],.lacks 991,.strict 3967 [31,3967],.sq 7687 31,.sq 59581 31,.sq 123007 31,.lacks 3,.lacks 7,.strict 127 [31,127],.strict 4111 [31,4111],.strict 8191 [31,8191]]
    [.sparse 31 4061 [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(248,0),(256,6),(257,4),(496,6),(512,118),(514,6),(961,4),(992,14),(1024,6),(1028,22),(1922,0),(1984,6),(2048,0),(2056,6),(3844,6),(3968,0)] [61,991,3967,7687,59581,63487,123007],.sparse 16447 878 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6)] [],.sparse 63487 228 [(1,4),(2,14),(4,6),(8,10),(16,6),(32,2102),(64,6),(128,10)] [],.sparse 131071 41 [(1,4),(2,22),(4,6),(8,26),(16,6),(32,0)] [4194271],.sparse 263167 55 [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14)] [],.sparse 524287 4 [(1,4),(2,0)] [1048573],.sparse 528391 28 [(1,4),(2,22),(4,6),(8,58),(16,6)] [],.sparse 1048573 14 [(1,4),(2,10),(4,6),(8,14)] [],.sparse 2113567 7 [(1,4),(2,94),(4,6)] [],.sparse 4194271 4 [(1,4),(2,14)] []]
end OMA.Weight257QuotaRow703B

/- The 703 companion with fixed block 607 times 223 cannot occur. -/
namespace OMA.Weight257No703
open Finset OMA.Weight257QuotaForest OMA.Weight257Strong

private abbrev lo : ℚ := 5161784857163/5000000000000
private abbrev hi : ℚ := 51617848583649/50000000000000

theorem rows {Y : Finset ℕ} (window : MassWindow Y lo hi) (h31 : 31∈Y)
    (off : ∀p∈([3,5,7,19,223,607,991]:List ℕ),p∉Y) : False := by
  by_cases close : 16447∈Y
  · apply OMA.Weight257QuotaRow703B.reject
    apply pack window 28561 [31,16447] [3,5,7,19,223,607,991] _ off (by decide +kernel)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact h31
    · exact close
  · apply OMA.Weight257QuotaRow703A.reject
    apply pack window 10437 [31] [3,5,7,19,223,607,991,16447] _ _ (by decide +kernel)
    · intro p hp
      simpa using (List.mem_singleton.mp hp) ▸ h31
    · intro p m
      by_cases e : p=16447
      · exact e ▸ close
      · apply off p
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
        tauto

theorem reject {e : ℕ} {V : Finset ℕ} (je : 703≤e)
    (p607 : 607∉V) (p991 : 991∉V) (pr : ∀p∈V,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-18)*(∏r∈V,(r+1))=
      2^((257^703:ℕ).log2+1)*257^(e-703)*(4196191/(607*223))*(∏r∈V,r)) : False := by
  let Y := insert 31 V
  have fresh : 31∉V := fun m => by have := (pr 31 m).1;omega
  have h31 : 31∈Y := mem_insert_self _ _
  have outside : ∀p∈([3,5,7,19,223,607,991]:List ℕ), p∉Y := by
    intro p hp m
    obtain sh|old := mem_insert.mp m
    · subst p;exact (by decide : 31∉([3,5,7,19,223,607,991]:List ℕ)) hp
    · have high := (pr p old).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact p607 old | exact p991 old
  have primes : ∀p∈Y,p.Prime := by
    intro p m
    rcases mem_insert.mp m with rfl|old
    · decide
    · exact (pr p old).2.1
  have absent {p : ℕ} (little : p<607) (n31 : p≠31) : p∉Y := by
    intro m
    rcases mem_insert.mp m with e|v
    · exact n31 e
    · exact (Nat.not_lt_of_ge (pr p v).1) little
  have three : ∀p∈Y,¬3∣p+1 ∨ p=5 := by
    intro p m
    rcases mem_insert.mp m with rfl|v
    · exact .inl (by decide)
    · exact .inl (pr p v).2.2
  have eq : (257^e+1)*(∏p∈Y,(p+1))=2^((257^703:ℕ).log2+1)*257^(e-703)*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_insert fresh,prod_insert fresh]
    change (257^e+1)*32*(∏r∈V,(r+1))=2^((257^703:ℕ).log2+1)*257^(e-703)*31*(∏r∈V,r) at bal
    calc _ = (257^e+1)*32*(∏r∈V,(r+1)) := by ring
         _ = _ := bal
         _ = _ := by ring
  let g : ℚ := (2:ℚ)^((257^703:ℕ).log2+1)/257^703
  have scale : ((2^((257^703:ℕ).log2+1)*257^(e-703):ℕ):ℚ)/(257^e:ℕ)=g :=
    OMA.Weight257Single.odd_scale (j:=703) (d:=(257^703:ℕ).log2) je
  have bound : 4294967296≤(257:ℕ)^e :=
    (by decide : 4294967296≤(257:ℕ)^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply rows _ h31 outside
  exact OMA.Weight257Single.window primes (absent (by decide) (by decide)) (absent (by decide) (by decide))
    three bound eq scale (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- Restrict the literal union hypotheses in the accepted H3 to the companion side. -/
theorem original {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ} (j703 : j=703) (record : w=(18,607*223))
    (je : j≤e) (no607 : 607∉U∪V) (no991 : 991∉U∪V)
    (pr : ∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  subst j w
  exact reject je (fun m => no607 (mem_union_right _ m)) (fun m => no991 (mem_union_right _ m))
    (fun p m => by obtain ⟨big,pp,nt,_,_⟩ := pr p (mem_union_right _ m);exact ⟨big,pp,nt⟩) bal

end OMA.Weight257No703

end

section
/- # A finite obstruction for the 577 companion index -/

namespace OMA.Weight257Check577
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
def need : ℚ := target*((2:ℚ)^64/(2^64+1))

private def floorMass : ℚ := 33744096245552803243213/20000000000000000000000
private def ceilMass : ℚ := 843602406138820081126057/500000000000000000000000
open Tree

private def W1 : ℕ := 307444891294245705
private def W2 : ℕ := 19676046295222439937898638300854545939573353447086521274991718762851791444635863936389490826933207165630081551006463420364292285561484141699768733184479681444527623694392557880758006389792941101981
private def fb : List ℕ := [3,71]
private def ps : List ℕ := [2113567,4328587261,16842751,5111775223,4311744511,4194271,528391,2164293631,1048573,5131743103,70919540178943,558396211327,35737357524991,163576807423,139055800063,524287,2147483647,263167,2096893,277027471327,638971903,33554167,1082142703,16777183,1272971263,134742007,9943873,1048447,68979490303,20937831349243,131071,134725567,2545923103,67108351,636484417,2545937671,641466673,155383,2147205121,20367540223,8864946716671,17729893433341,68718952447,554054942653,269484013,1277938951,19423,536866807,8191,17314216957,8829374758783,262111,524221,16447]
private abbrev V := validate floorMass ceilMass W1 W2 fb ps

private abbrev part2 : Tree := sm 2080394 52009852 [(0,sm 132546287 3578749752 [(31,sm 8194159626 254018948516 [(49,s 482249072299 [(39,sm 65857043615 2304996534753 [(28,sm 1454880020107 50920804719871 [(50,s 60966736138311 [(40,s 80211635869595 [(41,s 91385600556275 [(29,s 103607399087102 [(12,s 118492257652919 [(10,l 123795791399592)]),(10,l 107866416210582)]),(12,s 103476857784133 [(10,l 107498612434773)]),(10,l 94683083265399)]),(29,s 89475878562950 [(12,s 101157515156043 [(10,l 104997656782830)]),(10,l 92634601799601)]),(12,s 90007383727465 [(10,l 93034950648857)]),(10,l 82740874732758)]),(29,s 66499075486880 [(12,s 74246322081257 [(10,l 76408282545974)])]),(12,l 67752957591507)]),(40,s 64399568491300 [(41,s 71409810099844 [(29,s 78660533616914 [(12,s 88156764523909 [(10,l 91059105989266)]),(10,l 81091417101344)]),(12,s 79566802497851 [(10,l 81923533771379)]),(10,l 73407512307683)]),(29,s 70238373649878 [(12,s 78188332301259 [(10,l 80462944442299)])]),(12,s 71355897175872 [(10,l 73245543642016)])]),(29,s 54723291644077 [(12,l 60497107734741)]),(12,l 56115027070890)]),(14,s 4378805786634 [(11,l 5965621446131)]),(11,l 2762521378038)]),(28,s 622676608958 [(14,s 727806914580 [(13,s 849771884738 [(11,l 951295530741)]),(11,l 808766608516)]),(13,s 709841253975 [(11,l 787948812462)]),(11,l 687582664489)]),(14,s 542994883535 [(13,s 608112122350 [(11,l 670914461013)])]),(13,l 532931752859)]),(39,s 425004468670 [(42,s 530927527963 [(28,s 706289982327 [(14,s 844687504295 [(11,l 945311719786)]),(11,l 783839091929)]),(14,s 605503926279 [(11,l 667932601623)])]),(28,s 530428213106 [(14,s 604854573711 [(19,s 650683108234 [(43,s 676304166750 [(11,l 749207874255)]),(11,l 719716368972)]),(11,l 667190364296)]),(19,s 565346831050 [(43,s 584588864865 [(11,l 644054772480)]),(11,l 622139649627)])]),(14,s 471489689031 [(19,l 498879119047)]),(19,l 447132629987)]),(42,s 288409348153 [(28,s 333372581736 [(14,s 361315075230 [(13,l 389034951081)]),(13,l 356831595996)]),(14,s 309088941699 [(13,l 329151970932)]),(13,l 305802018225)]),(28,s 288261944151 [(14,s 308919647675 [(13,s 328959992619 [(19,l 342062801293)]),(19,l 320446659750)]),(13,s 305636304715 [(19,l 316915116880)]),(19,l 298273878689)]),(14,s 269924845814 [(13,s 285100869003 [(19,l 294890697462)])]),(13,l 267414728821)]),(20,s 5184362456 [(38,s 5259532059 [(16,s 6140879032 [(7,s 7195667883 [(4,s 8038275013 [(1,s 8488664241 [(3,l 8911478194)]),(3,l 8416412816)]),(1,s 7577374552 [(3,l 7933753265)]),(3,l 7516286508)]),(4,s 6851857092 [(3,l 7141951602)]),(3,l 6388445780)]),(7,s 6136482506 [(4,s 6846715497 [(1,s 7191411547 [(3,l 7511642543)]),(3,l 7136365597)]),(1,s 6430559031 [(3,l 6702550564)]),(3,l 6383687758)]),(4,s 5869129227 [(3,l 6094867122)]),(3,l 5453001777)]),(16,s 5984919190 [(7,s 6928203858 [(4,s 7676524199 [(1,s 8062991658 [(3,l 8422028870)]),(3,l 8001275090)]),(1,s 7260217611 [(3,l 7567296968)]),(3,l 7207299753)]),(4,s 6626360443 [(3,l 6881219866)]),(3,l 6205069474)]),(7,s 5980996002 [(4,s 6621826187 [(1,s 6924483330 [(3,l 7203273519)]),(3,l 6876330243)]),(1,s 6242370326 [(3,l 6482247802)]),(3,l 6200852457)]),(4,s 5741531385 [(3,l 5943837486)]),(3,l 5359711468)]),(24,s 3994691177 [(38,s 3972510953 [(16,s 5319525384 [(7,s 6150356012 [(4,s 6817803248 [(1,l 7139074724)]),(1,l 6427084685)]),(4,l 5897424611)]),(7,s 5316225977 [(4,s 5893615255 [(1,l 6147246219)]),(1,l 5535534296)])]),(16,s 5243664126 [(7,s 6002128443 [(4,s 6607921576 [(1,l 6892289419)]),(1,l 6249729374)]),(4,l 5774258270)]),(7,s 5240652317 [(4,s 5770814877 [(1,l 5999335867)]),(1,l 5440244557)])]),(38,s 3531665779 [(16,s 4082773697 [(7,s 5364888203 [(4,s 5912979136 [(1,s 6153132337 [(9,l 6371404567)]),(9,l 6114267097)]),(1,s 5574244773 [(9,l 5763971724)]),(9,l 5540406943)])]),(7,l 4080542024)]),(16,s 4096697345 [(7,s 5289543224 [(32,s 5302019420 [(4,s 5841005585 [(1,l 6075232222)]),(1,l 5506404558)]),(4,s 5794918994 [(1,s 6012465476 [(9,l 6209078888)]),(9,l 5977346001)]),(1,s 5480905470 [(9,l 5653422020)]),(9,l 5450047080)]),(32,l 4038235748)]),(7,s 4094605308 [(32,l 4036052485)]),(32,l 3495648217)]),(5,s 103195858 [(26,s 162322353 [(2,s 303690525 [(21,s 476026457 [(25,s 554366758 [(44,l 604073331)])]),(25,s 333782581 [(44,l 351181500)])]),(21,l 205557548)]),(2,s 147633701 [(21,s 176375464 [(31,s 185363147 [(25,l 195314716)]),(25,l 185361995)]),(31,s 153878967 [(25,l 160675086)]),(25,l 153878173)]),(21,l 117671850)]),(26,s 60508204 [(2,s 77944499 [(33,l 81742149)])]),(2,l 64086518)]
private abbrev part223 : Tree := s 4423825 [(17,sm 2019915 50497887 [(0,sm 45585910 1230819571 [(20,s 1325375274 [(22,l 1388353529)]),(22,s 1284948809 [(24,l 1334852986)])]),(2,l 61969597)]),(52,s 7958652 [(15,sm 2083374 52084365 [(0,sm 145839199 3937658381 [(34,s 5486463243 [(16,s 6431434670 [(7,s 7572227205 [(4,s 8482573727 [(1,l 8985685690)]),(1,l 7996106382)]),(4,l 7192440289)]),(7,s 6426612422 [(4,s 7186775058 [(1,l 7567513879)]),(1,l 6749886364)]),(4,l 6133983624)]),(20,s 5858061425 [(16,s 6837689397 [(7,s 8019894444 [(4,s 8954019236 [(1,s 9484260595 [(3,l 9984959101)]),(3,l 9398983827)]),(1,s 8468168845 [(3,l 8888892946)]),(3,l 8396264415)]),(4,s 7618190168 [(3,l 7957004375)]),(3,l 7126560192)]),(7,s 6832569034 [(4,s 7612197571 [(1,s 8014909459 [(3,l 8390800725)]),(3,l 7950467120)]),(1,s 7175806452 [(3,l 7494618372)]),(3,l 7120998228)]),(4,s 6521831511 [(3,l 6784118853)]),(3,l 6082932435)]),(24,s 5105987652 [(16,s 5886925984 [(7,s 6804575894 [(4,s 7533074966 [(1,l 7904883956)]),(1,l 7124572715)]),(4,l 6513182115)]),(7,s 5883130175 [(4,s 6508801375 [(1,l 6800986926)]),(1,l 6135840145)]),(4,l 5651286178)]),(16,s 5163344950 [(7,s 5903027177 [(35,s 5960574960 [(4,s 6598228619 [(1,l 6898683567)]),(1,l 6220128773)]),(4,s 6494376630 [(1,s 6768852796 [(9,l 7019076479)]),(9,l 6724373907)]),(1,s 6142356309 [(9,l 6359851173)]),(9,l 6103626651)]),(35,s 5168024850 [(4,l 5722710254)]),(4,s 5682481375 [(9,l 5868135764)]),(9,l 5325724367)]),(7,s 5160424674 [(35,s 5164910646 [(4,s 5719123195 [(1,l 5957654078)]),(1,l 5371669554)]),(4,s 5679146540 [(1,s 5900326036 [(9,l 6100738852)]),(9,l 5864579531)]),(1,s 5353839921 [(9,l 5528624714)]),(9,l 5322617582)]),(35,l 3867523727)]),(23,s 59469190 [(2,l 74789541)]),(2,l 64191293)]),(6,sm 2020999 50524973 [(0,sm 46144197 1245893321 [(20,l 1342870479),(36,l 1243022302)]),(2,l 62007369)]),(0,l 10970604)]),(15,s 8795518 [(6,sm 2020018 54540500 [(0,sm 45638479 1323515911 [(34,l 1327420298),(20,l 1425319131),(36,l 1326624402),(24,l 1372730968)]),(23,s 62006215 [(2,l 77113813)]),(2,l 66563797)]),(8,s 14645332 [(0,s 28102441 [(2,l 32172250)])]),(0,l 12013916)]),(6,s 8741281 [(0,l 11921664)]),(0,l 5494802)]
private abbrev part339 : Tree := s 4872124 [(15,s 9571812 [(6,sm 1959424 56823311 [(0,sm 26867065 832879036 [(31,s 1040345439 [(34,l 1027397338),(20,s 1098014402 [(22,l 1135169863)]),(36,l 1026953367)]),(34,l 813483391),(20,l 869436524),(36,l 813205026)]),(26,s 65887485 [(23,s 77102156 [(2,l 99720764)]),(2,l 82758589)]),(23,s 64337333 [(2,l 79207623)]),(2,l 68739004)]),(27,s 15871938 [(8,sm 2018480 54498965 [(18,sm 53977101 1457381738 [(20,s 1591853430 [(22,l 1683578521)]),(22,s 1533892021 [(24,l 1605545112)]),(24,l 1521914648),(45,l 1408937713)]),(0,sm 44865942 1301112316 [(20,s 1399370258 [(22,l 1464682343)]),(22,s 1357390092 [(24,l 1409205931)]),(24,l 1348645397),(45,e)]),(2,l 66506203)]),(18,s 27771986 [(0,s 58108173 [(23,s 65989408 [(2,l 81559253)]),(2,l 70503175)]),(23,s 29585864 [(2,l 33988677)]),(2,l 31769331)]),(0,s 29714181 [(23,s 31646942 [(2,l 36173220)]),(2,l 33820925)])]),(8,s 15870683 [(0,s 29710692 [(26,s 30838985 [(2,l 35533010)]),(2,l 33816696)]),(26,l 15571143)]),(0,s 12955008 [(26,l 12573863)])]),(6,s 9513162 [(27,s 15711319 [(18,s 27355151 [(0,s 56433020 [(2,l 68205194)]),(2,l 31261980)]),(0,s 29269888 [(2,l 33282992)])]),(0,s 12856313 [(26,l 12472848)])]),(27,s 6256617 [(18,s 7292803 [(0,l 9557773)]),(0,l 7976933)]),(0,l 5994105)]
private abbrev part1 : Tree := sm 123303 2342764 [(30,part2),(51,part223),(17,part339),(15,s 3385600 [(6,s 5336166 [(27,s 6852536 [(8,s 9572380 [(18,s 11942774 [(0,s 19962589 [(2,l 22248622)])]),(0,l 12955965)]),(18,s 7987425 [(0,l 10388992)]),(0,l 8670654)]),(8,s 6852302 [(0,l 8670310)]),(0,l 6515373)]),(27,s 4000798 [(8,s 4889089 [(18,s 5499709 [(0,l 6875418)]),(0,l 6017561)]),(18,s 4400617 [(0,l 5350173)]),(0,l 4815926)]),(8,s 4000711 [(0,l 4815810)]),(0,l 4014235)]),(6,s 3377533 [(27,s 3989538 [(18,s 4386998 [(0,l 5331800)]),(0,l 4801033)]),(0,l 4003883)]),(27,s 2655006 [(18,s 2844567 [(0,l 3383675)]),(0,l 3142224)]),(0,l 2749788)]
private abbrev part446 : Tree := s 273828 [(46,sm 55852 1061203 [(30,s 2043821 [(37,sm 260470 5469879 [(17,sm 25412873 686147590 [(33,s 1104345977 [(47,s 1195420188 [(22,l 1246416096)]),(22,l 1147726550)])]),(15,s 11905624 [(6,sm 25429202 737446878 [(33,s 1187376548 [(47,l 1285407872)])]),(8,s 27602165 [(0,s 57419984 [(5,s 108764849 [(2,s 149572358 [(21,s 174692184 [(25,l 182317120)]),(25,l 155127238)]),(21,l 122451889)]),(2,s 69556954 [(33,l 71963043)])]),(5,s 36498135 [(2,s 42622542 [(21,l 44575021)]),(21,l 38030243)]),(2,l 31562514)]),(0,s 19880350 [(5,s 23764521 [(23,s 24984884 [(2,l 28147807)]),(2,l 26702641)]),(23,s 20727284 [(2,l 23138655)]),(2,l 22153076)]),(5,l 13581823)]),(6,s 11815021 [(0,s 19680482 [(5,s 23479484 [(2,l 26366190)]),(2,l 21921009)]),(5,l 13464038)]),(0,s 6832884 [(5,l 7353752)]),(5,l 5832058)]),(17,s 3552107 [(15,s 5473232 [(6,s 10092884 [(8,s 15684213 [(0,s 26435047 [(5,s 32675777 [(2,s 36820798 [(21,l 38012606)])]),(2,l 29437242)]),(5,s 20902787 [(2,l 23179314)])]),(0,s 13169733 [(5,l 14768802)]),(5,l 11080415)]),(8,s 6917523 [(0,s 8596324 [(5,l 9302463)]),(5,l 7406112)]),(0,s 6594127 [(5,l 7001834)]),(5,l 5774652)]),(6,s 5455538 [(0,s 6570355 [(5,l 6975037)]),(5,l 5754959)]),(0,l 4165348)]),(15,s 2748719 [(6,s 3861000 [(8,s 4527893 [(0,s 5348441 [(5,l 5613562)]),(5,l 4732239)]),(0,s 4498594 [(5,l 4684690)])]),(8,s 3102297 [(0,l 3601926)]),(0,l 3166800)]),(6,s 2743861 [(0,l 3160868)])]),(37,s 1656699 [(17,s 2738384 [(15,s 3992074 [(6,s 6461811 [(8,s 8575715 [(0,l 11056168)]),(0,l 7951112)]),(8,s 4783951 [(0,l 5767533)]),(0,l 4727431)]),(6,s 3981836 [(0,l 4714225)]),(0,l 3196385)]),(15,s 2196363 [(6,s 2999191 [(8,s 3425136 [(0,l 4005171)]),(0,l 3474343)]),(8,s 2439708 [(0,l 2827478)]),(0,l 2530773)]),(6,s 2192966 [(0,l 2526655)])]),(17,s 1488896 [(15,s 1885698 [(6,s 2426111 [(8,s 2673544 [(0,l 3041310)]),(0,l 2746295)]),(8,l 2045643)]),(6,l 1883410)]),(15,s 1312754 [(6,s 1630698 [(8,l 1748954)]),(8,l 1395976)]),(6,l 1311540)]),(30,s 340038 [(17,l 396837)]),(17,l 320184)]
private abbrev total : Tree := sm 7681 130588 [(48,part1),(53,part446),(46,s 216007 [(30,s 267332 [(37,s 293948 [(17,l 345180)]),(17,l 312160)]),(37,l 235242)])]

private theorem v_part2 : V 14 [131071,8191,607,19,5,3] [131071,8191,607] 131072 part2 = true := by decide +kernel
private theorem v_part223 : V 14 [262111,8191,607,19,5,3] [262111,607] 262112 part223 = true := by decide +kernel
private theorem v_part339 : V 14 [263167,8191,607,19,5,3] [263167,8191,607] 263168 part339 = true := by decide +kernel
private theorem v_part1 : V 15 [8191,607,19,5,3] [8191,607] 8192 part1 = true := vb ⟨v_part2,⟨v_part223,⟨v_part339,⟨(by decide +kernel),⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩
private theorem v_part446 : V 15 [16447,607,19,5,3] [16447,607] 16448 part446 = true := by decide +kernel
private theorem certified : V 16 [607,19,5,3] [607] 608 total = true := vb ⟨v_part1,⟨v_part446,(by decide +kernel)⟩⟩

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {607,19,5,3} {607}) (after : ∀p∈Y\{607,19,5,3},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer W1 W2 fb ps 16 [607,19,5,3] [607] 608 total _ _ certified
  · simpa using state
  · simpa using after
end OMA.Weight257Check577

end

section
/- Restore the four ordinary primes on the companion side of H3 at index 577
and construct the exact source data used by its finite search. The single-source
argument follows the quota factorization in OMA.Weight257Single.window, with a
two-to-the-64th power lower bound for the raw seed. -/

namespace OMA.Weight257Raw577
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)


private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0<T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
    mass Y * (((T:ℚ)+1)/(T:ℚ)) = (K:ℚ)/(T:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eqn
  push_cast at numer
  have pos : 0<∏p∈Y,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have nz : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have split : mass Y=(∏p∈Y,((p:ℚ)+1))/(∏p∈Y,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
    unfold A
    field_simp
  rw [split]
  field_simp [pos.ne',nz]
  linarith

private theorem window64 {Y : Finset ℕ} {T i k : ℕ} {g : ℚ}
    (pr : ∀p∈Y,p.Prime) (odd : ∀p∈Y,p≠2) (off : 257∉Y)
    (three : ∀p∈Y,¬3∣p+1 ∨ p=5)
    (large : 2^64≤T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0<T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤T := by exact_mod_cast large
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have factor := (factor_ratio pr tp eqn).trans scale
  have fLo : (1:ℚ)<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ tpos]; linarith
  have fHi : ((T:ℚ)+1)/(T:ℚ)≤(18446744073709551617/18446744073709551616:ℚ) := by
    rw [div_le_iff₀ tpos]
    linarith
  have pos : 0 < mass Y := prod_pos fun _ _ => by unfold A; positivity
  have low : g*((2:ℚ)^64/(2^64+1))≤ mass Y := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<18446744073709551617/18446744073709551616)).mp
    rw [mul_assoc, show (2:ℚ)^64/(2^64+1)*(18446744073709551617/18446744073709551616)=1 by norm_num,
      mul_one, ←factor]
    exact mul_le_mul_of_nonneg_left fHi pos.le
  have high : ∀S⊆Y,mass S<g := by
    intro S sub
    have mono : mass S≤ mass Y := prod_le_prod_of_subset_of_one_le sub
      (fun _ _ => by unfold A; positivity)
      (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine mono.trans_lt ?_
    rw [←factor]
    simpa using mul_lt_mul_of_pos_left fLo pos
  have only : ∀c : ℕ, c.Prime → c∣2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have eq2 : (2^0+1)*(T+1)*(∏p∈Y,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈Y,p) := by
    calc _ = 2*((T+1)*(∏p∈Y,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,odd p hp⟩) only eq2
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (high S hS).trans_le g2⟩,odd,low,high⟩

private theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

private theorem disjoint_core {V : Finset ℕ} (big : ∀p∈V,607≤p) (off : 607∉V) :
    Disjoint V ({607,19,5,3}:Finset ℕ) := by
  apply disjoint_left.mpr
  intro p hv hc
  have n := big p hv
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> first | exact off hv | omega

/- Restoring the four rows multiplies the stripped balance by 285. -/
theorem companion {e : ℕ} {V : Finset ℕ} (big : ∀p∈V,607≤p) (off : 607∉V)
    (bal : (257^e+1)*2^(23-13)*(∏r∈V,(r+1))=
      2^((257^577:ℕ).log2+1)*257^(e-577)*(4196191/(223*31))*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    (257^e+1)*(∏p∈Y,(p+1))=2^((257^577:ℕ).log2+1)*257^(e-577)*(∏p∈Y,p) := by
  dsimp only
  rw [prod_union (disjoint_core big off),prod_union (disjoint_core big off)]
  have shift : (∏p∈({607,19,5,3}:Finset ℕ),(p+1))=291840 := by decide +kernel
  have bare : (∏p∈({607,19,5,3}:Finset ℕ),p)=172995 := by decide +kernel
  rw [shift,bare]
  change (257^e+1)*1024*(∏r∈V,(r+1))=
    2^((257^577:ℕ).log2+1)*257^(e-577)*607*(∏r∈V,r) at bal
  calc _ = ((257^e+1)*1024*(∏r∈V,(r+1)))*285 := by ring
       _ = _ := (congrArg (fun n : ℕ => n*285) bal).trans (by ring)

/- All constituents of the 577 finite search, with no dyadic source assumption. -/
theorem bridge {e : ℕ} {V : Finset ℕ} (je : 577≤e) (off : 607∉V)
    (pr : ∀p∈V,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-13)*(∏r∈V,(r+1))=
      2^((257^577:ℕ).log2+1)*257^(e-577)*(4196191/(223*31))*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    let target := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
    Model Y (target*((2:ℚ)^64/(2^64+1))) target ∧
      Known Y {607,19,5,3} {607} ∧ (∀p∈Y\{607,19,5,3},608≤p) := by
  let F : Finset ℕ := {607,19,5,3}
  let Y := V ∪ F
  let g := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
  change Model Y (g*((2:ℚ)^64/(2^64+1))) g ∧ Known Y F {607} ∧ (∀p∈Y\F,608≤p)
  have core : ∀p∈F,p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by decide +kernel
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by
    rcases mem_union.mp hp with v|f
    · obtain ⟨n,prime,three⟩ := pr p v
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact core p f
  have scale : (↑(2^((257^577:ℕ).log2+1)*257^(e-577) : ℕ):ℚ) / (↑(257^e : ℕ):ℚ)=g :=
    odd_scale (j:=577) (d:=(257^577:ℕ).log2) je
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p h => (allp p h).1) (fun p h => (allp p h).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p h => (allp p h).2.2.2)
      ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (companion (fun p h => (pr p h).1) off bal) scale (by decide +kernel)
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  have state : Known Y F {607} := by
    refine ⟨sub,?_⟩
    intro p c hp hc dv
    have incompatible {d q : ℕ} (mem : q∈F) (prime : d.Prime) (two : d≠2) (z : d≠257)
        (edge : d∣p+1) (previous : d∣q+1) : False := by
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub mem) prime two z edge previous
      exact (mem_sdiff.mp hp).2 (same ▸ mem)
    change c∈({607,19,5,3}:Finset ℕ) at hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact mem_singleton_self _
    · exact (incompatible (q:=607) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (incompatible (q:=19) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (incompatible (q:=5) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
  refine ⟨model,state,?_⟩
  intro p hp
  obtain ⟨py,pf⟩ := mem_sdiff.mp hp
  have pv : p∈V := (mem_union.mp py).resolve_right pf
  have n := (pr p pv).1
  have ne : p≠607 := fun eq => off (eq ▸ pv)
  omega

/- The literal fixed-index and companion-record hypotheses of the 607 branch. -/
theorem original {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (j577 : j=577) (record : w=(13,223*31)) (je : j≤e) (no607 : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    let target := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
    Model Y (target*((2:ℚ)^64/(2^64+1))) target ∧
      Known Y {607,19,5,3} {607} ∧ (∀p∈Y\{607,19,5,3},608≤p) := by
  subst j w
  apply bridge je (fun h => no607 (mem_union_right _ h)) _ bal
  intro p h
  obtain ⟨big,pp,nt,_,_⟩ := pr p (mem_union_right _ h)
  exact ⟨big,pp,nt⟩

end OMA.Weight257Raw577

end

section
/- The companion balance and the finite source search exclude the 577 record. -/
namespace OMA.Weight257Raw577
open Finset

theorem no_577 {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (j577 : j=577) (record : w=(13,223*31)) (je : j≤e) (no607 : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  obtain ⟨model,state,after⟩ := original j577 record je no607 pr bal
  exact OMA.Weight257Check577.reject model state after

end OMA.Weight257Raw577

end
namespace OMA.Weight257LowAllocations
open Finset

/-- The two source equations exclude every allocation in the six small records. -/
theorem no_small_allocations {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (record : (j,w) ∈ ({(186,5,31),(312,10,607),(391,8,223),
      (577,13,223*31),(703,18,607*223),(889,0,1)} : Finset (ℕ×(ℕ×ℕ))))
    (da : (257^j:ℕ).log2 ≤ a) (ha : 488 ≤ a) (je : j ≤ e)
    (uv : Disjoint U V) (no607 : 607 ∉ U∪V) (no991 : 991 ∉ U∪V)
    (pr : ∀p∈U∪V, 607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (wm : w ∈ OMA.Weight257.SmallExclusions607.blocks)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1)) =
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (companion : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1)) =
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  have early := OMA.Weight257.SmallExclusions607.no_fixed_186_312 da je wm uv no607 no991
    (fun p m => ⟨(pr p m).1, (pr p m).2.1⟩) binary companion
  have upr (p : ℕ) (m : p∈U) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨large,prime,three,_,_⟩ := pr p (mem_union_left _ m)
    exact ⟨large,prime,three⟩
  simp only [mem_insert,mem_singleton] at record
  rcases record with h|h|h|h|h|h
  · exact early.1 h
  · exact early.2 h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact OMA.Weight257Records.no_391 da (by omega) upr binary
  · exact OMA.Weight257Raw577.no_577 (congrArg Prod.fst h) (congrArg Prod.snd h)
      je no607 pr companion
  · exact OMA.Weight257No703.original (congrArg Prod.fst h) (congrArg Prod.snd h)
      je no607 no991 pr companion
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    apply OMA.Weight257Records.no_889 da (by omega) upr
    simpa only [pow_zero,mul_one] using binary

end OMA.Weight257LowAllocations

/-- None of the six reconstructed small allocations have any solutions. -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H3 := by
  intro V
  refine ⟨0, ?_⟩
  intro a U record _ _ da ha _ _ je uv no607 no991 pr _ wm binary companion
  exact (OMA.Weight257LowAllocations.no_small_allocations record da ha je uv no607 no991 pr
    wm binary companion).elim
