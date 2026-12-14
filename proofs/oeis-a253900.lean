import OMAStatements.S_oeis_a253900

open Finset Filter OMA.S_oeis_a253900
namespace A253900

def disc (n : ℕ) : ℕ := 4 * n ^ 2 - 1

def poly (r : ℕ) := (2*r+1)*(2*r+3)

lemma disc_add {n : ℕ} (hn : 0 < n) : disc n + 1 = 4 * n ^ 2 := by
  unfold disc
  have : 0 < n ^ 2 := by positivity
  omega

lemma disc_ne {n : ℕ} (hn : 0 < n) : disc n ≠ 0 := by
  have h := disc_add hn
  have : 0 < n ^ 2 := by positivity
  omega

lemma disc_poly {n : ℕ} (hn : 0 < n) : disc n = poly (n-1) := by
  apply Nat.add_right_cancel (m := 1)
  rw [disc_add hn]
  have e : 4*(n-1+1)^2 = poly (n-1)+1 := by unfold poly; ring
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e

lemma factor_pos {n u v : ℕ} (hn : 0 < n) (h : u*v = disc n) : 0 < u := by
  by_contra! hu
  rw [show u = 0 by omega, zero_mul] at h
  exact disc_ne hn h.symm

lemma ordered_pair {n u v : ℕ} (hn : 0 < n) (huv : u ≤ v) (hp : u * v = disc n) :
    ∃ x y : ℕ, x ≤ n ^ 2 ∧ y ^ 2 = x ^ 2 + x + n ^ 2 ∧ v = u + 4*x + 2 := by
  have hm : disc n % 4 = 3 := by have := disc_add hn; omega
  have hm' := Nat.mul_mod u v 4
  rw [hp, hm] at hm'
  have hcheck : ∀ i j : Fin 4, 3 = (i.val*j.val)%4 →
      (i.val=1 ∧ j.val=3) ∨ (i.val=3 ∧ j.val=1) := by decide
  have hr := hcheck ⟨u%4,Nat.mod_lt _ (by decide)⟩ ⟨v%4,Nat.mod_lt _ (by decide)⟩ hm'
  change (u%4=1 ∧ v%4=3) ∨ (u%4=3 ∧ v%4=1) at hr
  let x := (v-u)/4
  let y := (u+v)/4
  have hsum : u+v = 4*y := by dsimp [y]; omega
  have hdiff : v = u+4*x+2 := by dsimp [x]; omega
  have hquad : y ^ 2 = x ^ 2 + x + n ^ 2 := by
    have hh : (u+v)^2 = (4*x+2)^2 + 4*(u*v) := by rw [hdiff]; ring
    rw [hsum, hp] at hh
    nlinarith [disc_add hn]
  have hvd : v ≤ disc n := hp ▸ Nat.le_mul_of_pos_left v (factor_pos hn hp)
  exact ⟨x,y,by have := disc_add hn; omega,hquad,hdiff⟩

lemma square_pair {n x y : ℕ} (hn : 0 < n) (hy : y ^ 2 = x ^ 2 + x + n ^ 2) :
    ∃ u v : ℕ, u < v ∧ u*v = disc n ∧ v = u+4*x+2 := by
  have hyx : x < y := by
    by_contra! hh
    have hle : y^2 ≤ x^2 := Nat.pow_le_pow_left hh _
    have : 0 < n^2 := by positivity
    omega
  let u := 2*y-(2*x+1)
  let v := 2*y+(2*x+1)
  have hsub : u+(2*x+1) = 2*y := by dsimp [u]; omega
  refine ⟨u,v,by dsimp [v]; omega,?_,by dsimp [v]; omega⟩
  apply Nat.add_right_cancel (m := 1)
  rw [disc_add hn]
  zify at hy hsub ⊢
  dsimp only [v]
  push_cast
  linear_combination (norm := ring_nf) 4*hy + (2*(y:ℤ)+2*(x:ℤ)+1) * hsub

lemma anti_card (m : ℕ) : m.divisorsAntidiagonal.card = m.divisors.card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    obtain ⟨h,hm⟩ := Nat.mem_divisorsAntidiagonal.mp h
    exact Nat.mem_divisors.mpr ⟨⟨b,h.symm⟩,hm⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' he
    change a = c at he
    subst c
    obtain ⟨h,hm⟩ := Nat.mem_divisorsAntidiagonal.mp h
    obtain ⟨h',_⟩ := Nat.mem_divisorsAntidiagonal.mp h'
    have ha : a ≠ 0 := by rintro rfl; simp_all
    exact Prod.ext rfl (mul_left_cancel₀ ha (h.trans h'.symm))
  · intro a ha
    obtain ⟨⟨b,h⟩,hm⟩ := Nat.mem_divisors.mp ha
    exact ⟨(a,b),Nat.mem_divisorsAntidiagonal.mpr ⟨h.symm,hm⟩,rfl⟩

lemma sorted_prod (u v : ℕ) : min u v * max u v = u*v := by
  rcases le_total u v with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,mul_comm]

lemma same_pair {a b c d : ℕ}
    (h₁ : a ≤ b) (h₂ : c ≤ d) (hd : b-a = d-c) (hp : a*b = c*d) : a = c ∧ b = d := by
  have he : a = c := by
    by_contra! hn
    rcases lt_or_gt_of_ne hn with h|h
    · have h' : b < d := by omega
      have hk : a*b < c*d := Nat.mul_lt_mul_of_lt_of_lt h h'
      omega
    · have h' : d < b := by omega
      have hk : c*d < a*b := Nat.mul_lt_mul_of_lt_of_lt h h'
      omega
  exact ⟨he,by omega⟩

lemma twice_count {n : ℕ} (hn : 0 < n) : (disc n).divisors.card = 2 * a n := by
  classical
  rw [← anti_card]
  let S := (range (n ^ 2 + 1)).filter (fun x => IsSquare (x ^ 2 + x + n ^ 2))
  change (disc n).divisorsAntidiagonal.card = 2*S.card
  rw [mul_comm 2, ← show (univ : Finset Bool).card = 2 by decide, ← card_product]
  refine card_bij (fun uv _ => ((max uv.1 uv.2 - min uv.1 uv.2)/4, decide (uv.1 < uv.2))) ?_ ?_ ?_
  · rintro ⟨u,v⟩ huv
    have hp := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hh := (sorted_prod u v).trans hp
    obtain ⟨x,y,hx,hy,hd⟩ := ordered_pair hn (le_trans (min_le_left u v) (le_max_left u v)) hh
    have he : (max u v - min u v)/4 = x := by omega
    simp only [mem_product, mem_univ, and_true, he, S, mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨hx,⟨y,by simpa [pow_two] using hy.symm⟩⟩
  · rintro ⟨u,v⟩ huv ⟨r,s⟩ hrs he
    have h₁ := (sorted_prod u v).trans (Nat.mem_divisorsAntidiagonal.mp huv).1
    have h₂ := (sorted_prod r s).trans (Nat.mem_divisorsAntidiagonal.mp hrs).1
    have h₃ := le_trans (min_le_left u v) (le_max_left u v)
    have h₄ := le_trans (min_le_left r s) (le_max_left r s)
    obtain ⟨x,y,_,_,hd₁⟩ := ordered_pair hn h₃ h₁
    obtain ⟨z,w,_,_,hd₂⟩ := ordered_pair hn h₄ h₂
    have h := congrArg Prod.fst he
    change (max u v-min u v)/4 = (max r s-min r s)/4 at h
    have hd : max u v - min u v = max r s - min r s := by omega
    obtain ⟨hmin,hmax⟩ := same_pair h₃ h₄ hd (h₁.trans h₂.symm)
    have hb : decide (u < v) = decide (r < s) := congrArg Prod.snd he
    have hsign := decide_eq_decide.mp hb
    by_cases h : u < v
    · have hr := hsign.mp h
      exact Prod.ext (by simpa [min_eq_left h.le,min_eq_left hr.le] using hmin)
        (by simpa [max_eq_right h.le,max_eq_right hr.le] using hmax)
    · have hr := not_lt.mp (mt hsign.mpr h)
      have hu := not_lt.mp h
      exact Prod.ext (by simpa [max_eq_left hu,max_eq_left hr] using hmax)
        (by simpa [min_eq_right hu,min_eq_right hr] using hmin)
  · rintro ⟨x,b⟩ hb
    obtain ⟨_,hxs⟩ := mem_filter.mp (mem_product.mp hb).1
    obtain ⟨y,hy⟩ := hxs
    have hy' : y^2 = x^2+x+n^2 := by simpa [pow_two] using hy.symm
    obtain ⟨u,v,huv,hp,hd⟩ := square_pair hn hy'
    have hdiv : (v-u)/4 = x := by omega
    cases b
    · exact ⟨(v,u), Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa [mul_comm] using hp,disc_ne hn⟩,
        by simp [max_eq_left huv.le,min_eq_right huv.le,hdiv,not_lt_of_ge huv.le]⟩
    · exact ⟨(u,v), Nat.mem_divisorsAntidiagonal.mpr ⟨hp,disc_ne hn⟩,
        by simp [max_eq_right huv.le,min_eq_left huv.le,hdiv,huv]⟩

lemma prime_count_factor {m p : ℕ} (hm : m ≠ 0)
    (ha : m.divisors.card.isPowerOfTwo) : (m.factorization p + 1).isPowerOfTwo := by
  by_cases hf : m.factorization p = 0
  · rw [hf,zero_add]
    exact Nat.isPowerOfTwo_one
  have hp' : p ∈ m.primeFactors := Finsupp.mem_support_iff.mpr hf
  obtain ⟨k,hk⟩ := ha
  have hd := dvd_prod_of_mem (fun x => m.factorization x + 1) hp'
  rw [← Nat.card_divisors hm, hk] at hd
  obtain ⟨i,_,he⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hd
  exact ⟨i,he⟩

lemma not_bad {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) (ha : m.divisors.card.isPowerOfTwo) :
    ¬ ((p^2 ∣ m ∧ ¬ p^3 ∣ m) ∨ (p^4 ∣ m ∧ ¬ p^7 ∣ m)) := by
  have h := prime_count_factor (p := p) hm ha
  simp only [hp.pow_dvd_iff_le_factorization hm]
  intro hb
  have he : m.factorization p = 2 ∨ m.factorization p = 4 ∨ m.factorization p = 5 ∨
      m.factorization p = 6 := by omega
  rcases he with he|he|he|he <;> rw [he] at h <;> exact (by decide : ¬ Nat.isPowerOfTwo _) h

def roots (p k : ℕ) : Finset ℕ := (range (p^7)).filter (fun r => p^k ∣ poly r)
def allowed (p : ℕ) : Finset ℕ := range (p^7) \ ((roots p 2 \ roots p 3) ∪ (roots p 4 \ roots p 7))
def numerator (p : ℕ) : ℕ := p^7 - 2*(p^5-p^4) - 2*(p^3-1)

lemma root_lin {q c r : ℕ} (hq : Odd q) (hc : Odd c) (hc1 : c ≤ q) (hc0 : 0 < c) :
    q ∣ 2*r+c ↔ r % q = (q-c)/2 := by
  let s := (q-c)/2
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hc
  have hs : 2*s+c = q := by dsimp [s]; omega
  have hslt : s < q := by omega
  have hg : Nat.Coprime 2 q := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    omega
  constructor
  · intro h
    have he : 2*r+c ≡ 2*s+c [MOD q] := by
      change (2*r+c)%q = (2*s+c)%q
      rw [hs, Nat.mod_self, Nat.mod_eq_zero_of_dvd h]
    have hf := Nat.ModEq.cancel_left_of_coprime hg.symm (Nat.ModEq.add_right_cancel' c he)
    change r % q = s % q at hf
    exact hf.trans (Nat.mod_eq_of_lt hslt)
  · intro h
    have he : r ≡ s [MOD q] := h.trans (Nat.mod_eq_of_lt hslt).symm
    have hf := he.mul_left 2 |>.add_right c
    change (2*r+c)%q = (2*s+c)%q at hf
    rwa [hs, Nat.mod_self, ← Nat.dvd_iff_mod_eq_zero] at hf

lemma pow_ge {p k : ℕ} (hp : 2 < p) (hk : 0 < k) : 3 ≤ p^k :=
  (show 3 ≤ p by omega).trans (by simpa using (pow_le_pow_right₀ (by omega : 1 ≤ p) hk : p^1 ≤ p^k))

lemma power_root {p k r : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 0 < k) :
    p^k ∣ poly r ↔ r % p^k = (p^k-1)/2 ∨ r % p^k = (p^k-3)/2 := by
  have hpk := pow_ge hp2 hk
  have hodd : Odd (p^k) := (hp.odd_of_ne_two (by omega)).pow
  rw [poly, ← root_lin hodd (by decide : Odd 1) (by omega) (by decide),
      ← root_lin hodd (by decide : Odd 3) hpk (by decide)]
  constructor
  · intro h
    have hd : p ∣ (2*r+1)*(2*r+3) := by simpa using Nat.pow_dvd_of_le_of_pow_dvd hk h
    have hn : ¬ (p ∣ 2*r+1 ∧ p ∣ 2*r+3) := by
      rintro ⟨ha,hb⟩
      have hd := Nat.dvd_sub hb ha
      have he : (2*r+3)-(2*r+1) = 2 := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    rcases hp.dvd_mul.mp hd with ha|hb
    · have hc := hp.coprime_pow_of_not_dvd (m := k) (fun hb => hn ⟨ha,hb⟩)
      exact Or.inl (hc.symm.dvd_of_dvd_mul_right h)
    · have hc := hp.coprime_pow_of_not_dvd (m := k) (fun ha => hn ⟨ha,hb⟩)
      exact Or.inr (hc.symm.dvd_of_dvd_mul_left h)
  · rintro (h|h)
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _

lemma card_digits {q t : ℕ} (hq : 0 < q) {S : Finset ℕ} (hS : ∀ r ∈ S, r < q) :
    ((range (q*t)).filter (fun r => r % q ∈ S)).card = t*S.card := by
  have he : ((range t) ×ˢ S).card = t*S.card := by rw [card_product,card_range]
  rw [← he]
  apply card_nbij' (fun r : ℕ => (r/q,r%q)) (fun z : ℕ × ℕ => q*z.1+z.2)
  · intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).2 (by simpa [mul_comm] using hr₁)),hr₂⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hz
    have h₁ := mem_range.mp h₁
    have h₂' := hS _ h₂
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,by simpa [Nat.mod_eq_of_lt h₂'] using h₂⟩
    change q*z.1+z.2 < q*t
    have h₃ := Nat.mul_le_mul_left q (show z.1 + 1 ≤ t by omega)
    rw [mul_add, mul_one] at h₃
    omega
  · intro r hr
    exact Nat.div_add_mod r q
  · intro z hz
    have h := hS _ (mem_product.mp hz).2
    exact Prod.ext (by simp [Nat.mul_add_div hq, Nat.div_eq_of_lt h]) (by simp [Nat.mod_eq_of_lt h])

lemma card_roots {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : 0 < k) (hk7 : k ≤ 7) :
    (roots p k).card = 2*p^(7-k) := by
  have hpk := pow_ge hp2 hk
  let S : Finset ℕ := {(p^k-1)/2, (p^k-3)/2}
  have hS : ∀ r ∈ S, r < p^k := by
    intro r hr
    simp only [S, mem_insert, mem_singleton] at hr
    omega
  have hcard : S.card = 2 := by
    have hne : (p^k-1)/2 ≠ (p^k-3)/2 := by omega
    simp [S,hne]
  have he : p^k*p^(7-k) = p^7 := by rw [← pow_add, show k+(7-k)=7 by omega]
  have h := card_digits (t := p^(7-k)) (by omega : 0 < p^k) hS
  rw [he,hcard,mul_comm] at h
  simpa [roots, S, power_root hp hp2 hk] using h

lemma roots_sub {p j k : ℕ} (h : j ≤ k) : roots p k ⊆ roots p j := by
  intro r hr
  obtain ⟨hr, hd⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hr, Nat.pow_dvd_of_le_of_pow_dvd h hd⟩

lemma card_allowed {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : (allowed p).card = numerator p := by
  have h₁ : Disjoint (roots p 2 \ roots p 3) (roots p 4 \ roots p 7) := by
    refine disjoint_left.mpr ?_
    intro r hr hr'
    exact (mem_sdiff.mp hr).2 (roots_sub (by decide : 3 ≤ 4) (mem_sdiff.mp hr').1)
  have h₂ : (roots p 2 \ roots p 3) ∪ (roots p 4 \ roots p 7) ⊆ range (p^7) := by
    intro r hr
    rcases mem_union.mp hr with h|h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
  unfold allowed numerator
  rw [card_sdiff_of_subset h₂, card_union_of_disjoint h₁,
      card_sdiff_of_subset (roots_sub (by decide : 2 ≤ 3)),
      card_sdiff_of_subset (roots_sub (by decide : 4 ≤ 7)), card_range,
      card_roots hp hp2 (by decide : 0 < 2) (by decide),
      card_roots hp hp2 (by decide : 0 < 3) (by decide),
      card_roots hp hp2 (by decide : 0 < 4) (by decide),
      card_roots hp hp2 (by decide : 0 < 7) (by decide)]
  simp only [show 7-2=5 by decide, show 7-3=4 by decide, show 7-4=3 by decide,
    Nat.sub_self, pow_zero, Nat.mul_sub_left_distrib]
  omega

lemma poly_mod {a b q : ℕ} (h : a ≡ b [MOD q]) : (q ∣ poly a) ↔ (q ∣ poly b) := by
  have h' := (h.mul_left 2 |>.add_right 1).mul (h.mul_left 2 |>.add_right 3)
  change poly a % q = poly b % q at h'
  simp only [Nat.dvd_iff_mod_eq_zero, h']

lemma mem_allowed_of {n p : ℕ} (hp : p.Prime)
    (h : ¬ ((p^2 ∣ poly n ∧ ¬ p^3 ∣ poly n) ∨ (p^4 ∣ poly n ∧ ¬ p^7 ∣ poly n))) :
    n % p^7 ∈ allowed p := by
  have hlt : n % p^7 < p^7 := Nat.mod_lt _ (pow_pos hp.pos _)
  have he (k : ℕ) (hk : k ≤ 7) : (p^k ∣ poly (n % p^7)) ↔ (p^k ∣ poly n) :=
    poly_mod ((Nat.mod_modEq n (p^7)).of_dvd (Nat.pow_dvd_of_le_of_pow_dvd hk (dvd_refl _)))
  simpa [allowed,roots,hlt, he 2 (by decide), he 3 (by decide), he 4 (by decide), he 7 (by decide)] using h

lemma qualified {n p : ℕ} (hn : 0 < n) (ha : (a n).isPowerOfTwo) (hp : p.Prime) :
    (n-1) % p^7 ∈ allowed p := by
  have hcount : (disc n).divisors.card.isPowerOfTwo := by
    rw [twice_count hn, mul_comm]
    exact Nat.isPowerOfTwo_mul_two_of_isPowerOfTwo ha
  have h := not_bad (disc_ne hn) hp hcount
  rw [disc_poly hn] at h
  exact mem_allowed_of hp h

lemma combine {s : Finset ℕ} {a b : ℕ} (hp : ∀ p ∈ s, p.Prime)
    (h : ∀ p ∈ s, a ≡ b [MOD p^7]) : a ≡ b [MOD ∏ p ∈ s, p^7] := by
  have hcop : (s : Set ℕ).Pairwise (fun p q => IsRelPrime (p^7) (q^7)) := by
    intro p hps q hqs hpq
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hpq).pow 7 7)
  have aux : ∀ {x y : ℕ}, x ≤ y → (∀ p ∈ s, x ≡ y [MOD p^7]) → x ≡ y [MOD ∏ p ∈ s, p^7] := by
    intro x y hxy h'
    apply (Nat.modEq_iff_dvd' hxy).mpr
    exact prod_dvd_of_isRelPrime hcop (fun p hps => (h' p hps).dvd')
  rcases le_total a b with hab|hba
  · exact aux hab h
  · exact (aux hba (fun p hps => (h p hps).symm)).symm

lemma count_le {N : ℕ} (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hc : ∀ p ∈ s, 2 < p) :
    powCount N ≤ (N/(∏ p ∈ s, p^7)+1)*(∏ p ∈ s, numerator p) := by
  classical
  let M := ∏ p ∈ s, p^7
  let T := s.pi allowed
  have hcard : ((range (N/M+1)) ×ˢ T).card = (N/M+1)*(∏ p ∈ s, numerator p) := by
    rw [card_product,card_range,card_pi]
    congr 1
    exact prod_congr rfl (fun p hps => card_allowed (hp p hps) (hc p hps))
  change _ ≤ (N/M+1)*(∏ p ∈ s, numerator p)
  rw [← hcard]
  unfold powCount
  refine card_le_card_of_injOn (fun n : ℕ => ((n-1)/M, fun (p : ℕ) (_ : p ∈ s) => (n-1) % p^7)) ?_ ?_
  · intro n hn
    obtain ⟨hn, j, _, haj⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
    exact mem_pi.mpr (fun p hps => qualified (by omega) ⟨j, haj⟩ (hp p hps))
  · intro a ha b hb h
    have ha₀ : 1 ≤ a := (mem_Icc.mp (mem_filter.mp ha).1).1
    have hb₀ : 1 ≤ b := (mem_Icc.mp (mem_filter.mp hb).1).1
    have hdiv : (a-1)/M = (b-1)/M := congrArg Prod.fst h
    have hmod : (a-1) % M = (b-1) % M := combine hp (by
      intro p hps
      exact congrFun (congrFun (congrArg Prod.snd h) p) hps)
    have hh₁ := Nat.div_add_mod (a-1) M
    rw [hdiv,hmod,Nat.div_add_mod] at hh₁
    omega

lemma limit_le {M A : ℕ}
    (h : ∀ N : ℕ, powCount N ≤ (N/M+1)*A)
    {p : ℝ} (hp : Tendsto (fun N : ℕ => (powCount N : ℝ) / (N : ℝ)) atTop (nhds p)) :
    (M : ℝ)*p ≤ A := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => (A : ℝ) + ((M : ℝ)*A)*(n : ℝ)⁻¹) atTop (nhds (A : ℝ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul ((M : ℝ)*A))
  refine le_of_tendsto_of_tendsto (hp.const_mul (M : ℝ)) hh ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change (M : ℝ) * ((powCount N : ℝ) / N) ≤ (A : ℝ) + ((M : ℝ)*A)*(N : ℝ)⁻¹
  rw [← mul_div_assoc, div_le_iff₀ hN']
  have hmul : M * powCount N ≤ (N+M)*A := by
    calc
      _ ≤ M*((N/M+1)*A) := Nat.mul_le_mul_left _ (h N)
      _ = (M*(N/M)+M)*A := by ring
      _ ≤ (N+M)*A := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)
  have hm : (M : ℝ) * (powCount N : ℝ) ≤ ((N : ℝ)+M)*A := by exact_mod_cast hmul
  have he : ((A : ℝ) + ((M : ℝ)*A)*(N : ℝ)⁻¹) * N = ((N : ℝ)+M)*A := by
    rw [add_mul, mul_assoc ((M : ℝ)*A), inv_mul_cancel₀ hN'.ne', mul_one, add_mul]
    ring
  rwa [he]

lemma finish {M A : ℕ} {p : ℝ} (hM : 0 < M) (hc : A * 1000 < M * 703)
    (hp : (703 : ℝ)/1000 < p) (hle : (M : ℝ)*p ≤ A) : False := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hcr : (A : ℝ)*1000 < (M : ℝ)*703 := by exact_mod_cast hc
  have h := mul_lt_mul_of_pos_left hp hm
  linarith

def primes : Finset ℕ := (range 500).filter (fun p => 2 < p ∧ p.Prime)
def modulus : ℕ := ∏ p ∈ primes, p ^ 7
def permitted : ℕ := ∏ p ∈ primes, numerator p

lemma prime_mem {p : ℕ} (hp : p ∈ primes) : 2 < p ∧ p.Prime := (mem_filter.mp hp).2

lemma modulus_pos : 0 < modulus := by
  unfold modulus
  exact prod_pos (fun p hp => pow_pos (prime_mem hp).2.pos _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
lemma finite_bound : permitted * 1000 < modulus * 703 := by
  decide
end A253900

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253900.main) := by
  rintro ⟨p,hlim,hlo,_⟩
  have h := A253900.limit_le (M := A253900.modulus) (A := A253900.permitted)
    (fun N => A253900.count_le (N := N) A253900.primes
      (fun _ h => (A253900.prime_mem h).2) (fun _ h => (A253900.prime_mem h).1)) hlim
  exact A253900.finish A253900.modulus_pos A253900.finite_bound hlo h