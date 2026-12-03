import OMAStatements.S_oeis_a179289

open Polynomial

def omaMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | i+1, s => omaMod m i ((s*s + (m-2)) % m)

def omaBlock (m : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | i+1, s => omaBlock m i (omaMod m 223 s)

def omaSeed (m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2, 3)
  | f+1, k =>
    let (x,y) := omaSeed m f (k/2)
    let v := (x*y+(m-3)) % m
    if k%2 == 0 then ((x*x+(m-2))%m, v)
    else (v, (y*y+(m-2))%m)

def omaN : ℕ := 553649 * 2 ^ 42228 - 1

def omaS : ℕ := (omaSeed omaN 20 553649).1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
lemma oma_certificate : omaMod omaN 79 (omaBlock omaN 189 omaS) = 0 := by
  decide +kernel

lemma oma_size : 2 ≤ omaN ∧ omaN % 2 = 1 ∧ omaN < ((2:ℕ)^42228 - 1)^2 := by
  decide +kernel

lemma oma_trace (N p r s : ℕ) [Fact (Nat.Prime p)] (hN : 2 ≤ N) (hp : p ∣ N)
    (x y : AlgebraicClosure (ZMod p)) (hm : x*y = 1) (ha : x+y = s) :
    (omaMod N r s : AlgebraicClosure (ZMod p)) = x^(2^r) + y^(2^r) := by
  let K := AlgebraicClosure (ZMod p)
  have hn : (N : K) = 0 := (CharP.cast_eq_zero_iff K p N).2 hp
  have hmod (t : ℕ) : ((t % N : ℕ) : K) = (t : K) := calc
    _ = ((t % N : ℕ) : K) + (N : K) * ((t/N : ℕ) : K) := by rw [hn, zero_mul, add_zero]
    _ = ((t % N + N*(t/N) : ℕ) : K) := by rw [Nat.cast_add, Nat.cast_mul]
    _ = t := congrArg (fun a : ℕ => (a : K)) (Nat.mod_add_div t N)
  have hstep (u : ℕ) : (((u*u + (N-2)) % N : ℕ) : K) = (u : K)^2 - 2 := by
    rw [hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN, hn]
    push_cast
    ring
  induction r generalizing x y s with
  | zero => simpa [omaMod] using ha.symm
  | succ r ih =>
    rw [omaMod]
    have hs : x^2 + y^2 = (((s*s + (N-2)) % N : ℕ) : K) := by
      rw [hstep, ← ha]
      linear_combination -2*hm
    rw [ih _ (x^2) (y^2) (by rw [← mul_pow, hm, one_pow]) hs, pow_succ' (2 : ℕ), ← pow_mul, ← pow_mul]

lemma oma_add (N a b s : ℕ) : omaMod N (a+b) s = omaMod N b (omaMod N a s) := by
  induction a generalizing s with
  | zero => simp [omaMod]
  | succ a ih => rw [Nat.succ_add, omaMod, omaMod, ih]

lemma oma_block_eq (N r s : ℕ) : omaBlock N r s = omaMod N (223*r) s := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => rw [omaBlock, ih, Nat.mul_succ, Nat.add_comm, oma_add]

lemma oma_roots (p s : ℕ) [Fact (Nat.Prime p)] :
    ∃ x y : AlgebraicClosure (ZMod p), x*y = 1 ∧ x+y = s := by
  let K := AlgebraicClosure (ZMod p)
  let f : K[X] := X^2 - C (s : K) * X + 1
  have hd : f.natDegree ≠ 0 := by
    have h2 : f.coeff 2 = 1 := by simp [f, coeff_add, coeff_sub, coeff_X_pow, coeff_one]
    intro h
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 2)] at h2
    exact zero_ne_one h2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (fun hh => hd (by simp [natDegree, hh]))
  have hx' : x^2 - (s : K)*x + 1 = 0 := by simpa [f, IsRoot, eval_add, eval_sub, eval_mul, eval_pow] using hx
  refine ⟨x, s - x, ?_, by ring⟩
  linear_combination -hx'

lemma oma_frob (p s : ℕ) [Fact (Nat.Prime p)] (x y : AlgebraicClosure (ZMod p))
    (hm : x*y = 1) (ha : x+y = s) : x^p = x ∨ x^p = y := by
  let K := AlgebraicClosure (ZMod p)
  have hc : (s : K)^p = s := by
    rw [← map_natCast (algebraMap (ZMod p) K), ← map_pow, ZMod.pow_card]
  have h1 : x^p + y^p = s := by rw [← add_pow_char, ha, hc]
  have h2 : x^p * y^p = 1 := by rw [← mul_pow, hm, one_pow]
  by_cases hn : x^p = x
  · exact Or.inl hn
  right
  have hh : (x^p-x)*(x^p-y) = 0 := by linear_combination x^p * h1 - h2 - x^p * ha + hm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hn))

lemma oma_big (p s r : ℕ) [hp : Fact (Nat.Prime p)] (hodd : p ≠ 2)
    (ht : ∀ x y : AlgebraicClosure (ZMod p), x*y = 1 → x+y = s →
      x^(2^r) + y^(2^r) = 0) : 2^(r+2) ≤ p+1 := by
  obtain ⟨x,y,hm,ha⟩ := oma_roots p s
  have ht' := ht x y hm ha
  have hm' : x^(2^r) * y^(2^r) = 1 := by rw [← mul_pow, hm, one_pow]
  have hs : x^(2^(r+1)) = -1 := by
    rw [pow_succ (2 : ℕ), pow_mul]
    linear_combination x^(2^r)*ht' - hm'
  have hf : x^(2^(r+1+1)) = 1 := by rw [pow_succ (2 : ℕ), pow_mul, hs]; ring
  have hne : x^(2^(r+1)) ≠ 1 := by
    rw [hs, ne_eq, neg_one_eq_one_iff, ringChar.eq _ p]
    exact hodd
  have ho := orderOf_eq_prime_pow hne hf
  have hpos : x ≠ 0 := by intro h; simp [h] at hm
  rcases oma_frob p s x y hm ha with h | h
  · have he : x^(p-1) = 1 := by
      apply mul_left_cancel₀ hpos
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, h]
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [ho] at hd
    exact (Nat.le_of_dvd (by have := hp.out.two_le; omega) hd).trans (by omega)
  · have he : x^(p+1) = 1 := by rw [pow_succ', h, hm]
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [ho] at hd
    exact Nat.le_of_dvd (by omega) hd

lemma oma_finish (N r : ℕ) (hN : 2 ≤ N) (hodd : N % 2 = 1)
    (hsize : N < (2^(r+2)-1)^2)
    (hd : ∀ p, Nat.Prime p → p ≠ 2 → p ∣ N → 2^(r+2) ≤ p+1) : Nat.Prime N := by
  by_contra hn
  let p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hne : p ≠ 2 := by
    intro h
    rw [h] at hpd
    have := Nat.mod_eq_zero_of_dvd hpd
    omega
  have hb := hd p hp hne hpd
  have hs := Nat.pow_le_pow_left (show 2^(r+2)-1 ≤ p by omega) 2
  have hf : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hn
  omega

lemma oma_prime : Nat.Prime omaN := by
  obtain ⟨hN, hodd, hsize⟩ := oma_size
  have hr : (42226 : ℕ) + 2 = 42228 := rfl
  refine oma_finish omaN 42226 hN hodd (hr.symm ▸ hsize) ?_
  intro p hp hne hd
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  apply oma_big p omaS 42226 hne
  intro x y hm ha
  have hc := oma_certificate
  have ha' : (223 : ℕ) * 189 + 79 = 42226 := rfl
  rw [oma_block_eq, ← oma_add, ha'] at hc
  have ht := oma_trace omaN p 42226 omaS hN hd x y hm ha
  rw [hc, Nat.cast_zero] at ht
  exact ht.symm

lemma oma_witness (n p : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime (p * 2 ^ n - 1)) :
    OMA.S_oeis_a179289.a n ≠ 0 := by
  rcases Nat.subset_range_nth (show p ∈ {x | Nat.Prime x} from hp) with ⟨i, hi⟩
  let P := fun k : ℕ => 0 < k ∧ Nat.Prime (Nat.nth Nat.Prime (k - 1) * 2 ^ n - 1)
  have hex : {k | P k}.Nonempty := ⟨i + 1, by simp [P, hi, hq]⟩
  change sInf {k | P k} ≠ 0
  intro h
  have hm := Nat.sInf_mem hex
  rw [h] at hm
  exact (Nat.lt_irrefl 0) hm.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179289.main) := by
  intro h
  have hp : Nat.Prime 553649 := by norm_num
  exact oma_witness 42228 553649 hp oma_prime h.1
