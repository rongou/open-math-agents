import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-! A maximal chain of simple odd primes starts at 5, at a prime 3 modulo 4,
or at a prime whose odd successor part has at least two prime factors with multiplicity.
This bounds the number of chains in the fixed 3^5 branch. The chain partition
and block gap are due to @yuka30240, reduction PR #46195. The conversion
from unitary perfection to the kernel balance uses its original ancestor proof. -/

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

namespace ModFourChains

private lemma factor_count_product (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ S, f p ≠ 0) :
    Ω (∏ p ∈ S, f p) = ∑ p ∈ S, Ω (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hS ih =>
    rw [Finset.prod_insert hS, Finset.sum_insert hS, cardFactors_mul]
    · rw [ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]
    · exact hf x (Finset.mem_insert_self _ _)
    · exact Finset.prod_ne_zero_iff.mpr fun p hp => hf p (Finset.mem_insert_of_mem hp)

private lemma omega_mono_dvd {x y : ℕ} (hy : y ≠ 0) (h : x ∣ y) : Ω x ≤ Ω y := by
  obtain ⟨k,rfl⟩ := h
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

theorem chain_starts {P : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hbal : (2 ^ a + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p+1) =
      2 ^ (a+1) * 3 ^ 5 * ∏ p ∈ P, p) :
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤
      2 * (P.filter (fun q => q % 4 = 3)).card + 6 := by
  classical
  let f (p : ℕ) := if p % 4 = 1 then (p+1)/2 else 1
  have hodd (p : ℕ) : Odd (f p) := by
    dsimp [f]
    split <;> rw [Nat.odd_iff] <;> omega
  have fnz (p : ℕ) : f p ≠ 0 := by have := Nat.odd_iff.mp (hodd p); omega
  have fdvd (p : ℕ) (hp : p ∈ P) : f p ∣ p+1 := by
    dsimp [f]; split
    · exact ⟨2, by omega⟩
    · exact one_dvd _
  have hd : (∏ p ∈ P, f p) ∣ 2 ^ (a+1) * (3 ^ 5 * ∏ p ∈ P, p) := by
    rw [← mul_assoc, ← hbal]
    exact (Finset.prod_dvd_prod_of_dvd f _ fdvd).mul_left _
  have hc : (∏ p ∈ P, f p).Coprime 2 :=
    Nat.Coprime.prod_left fun p _ => (hodd p).coprime_two_right
  have hsmall := hc.pow_right (a+1) |>.dvd_of_dvd_mul_left hd
  have hprod : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hmass := omega_mono_dvd (mul_ne_zero (by decide : 3 ^ 5 ≠ 0) hprod) hsmall
  rw [factor_count_product P f (fun p _ => fnz p), cardFactors_mul (by decide) hprod,
    cardFactors_apply_prime_pow (by decide : Nat.Prime 3),
    factor_count_product P (fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at hmass
  have hcount : (∑ p ∈ P, Ω p) = P.card := by
    exact (Finset.sum_congr rfl (fun p hp => cardFactors_apply_prime (hP p hp).1)).trans (by simp)
  rw [hcount] at hmass
  have hclose (p : ℕ) (hp : p ∈ P) (hprime : (f p).Prime) : f p = 3 ∨ f p ∈ P := by
    have hd' : f p ∣ 3 ^ 5 * ∏ q ∈ P, q :=
      (Finset.dvd_prod_of_mem f hp).trans hsmall
    rcases hprime.dvd_mul.mp hd' with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 3)).mp
          (hprime.dvd_of_dvd_pow h))
    · obtain ⟨q,hq,dq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp h
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq hprime (hP q hq).1).mp dq) ▸ hq)
  let root (p : ℕ) := ∀ r ∈ P, p+1 ≠ 2*r
  have hpw (p : ℕ) (hp : p ∈ P) :
      (if root p then 1 else 0) + 1 ≤
      Ω (f p) + 2*(if p%4=3 then 1 else 0) + (if p=5 then 1 else 0) := by
    have hpo := (hP p hp).1.odd_of_ne_two (hP p hp).2
    have hpm := Nat.odd_iff.mp hpo
    have hge := (hP p hp).1.two_le
    by_cases hm : p % 4 = 3
    · simp only [if_pos hm]; split_ifs <;> omega
    have hm1 : p % 4 = 1 := by omega
    have hfp : f p = (p+1)/2 := if_pos hm1
    have hpos : 0 < Ω (f p) := cardFactors_pos_iff_one_lt.mpr (by rw [hfp]; omega)
    simp only [if_neg hm, mul_zero, add_zero]
    by_cases hroot : root p <;> simp only [hroot, if_true, if_false]
    · by_cases h5 : p = 5
      · rw [if_pos h5]; omega
      · rw [if_neg h5, add_zero]
        by_contra! hlt
        have h1 := cardFactors_eq_one_iff_prime.mp (show Ω (f p)=1 by omega)
        rcases hclose p hp h1 with h | h
        · omega
        · exact hroot (f p) h (by omega)
    · split_ifs <;> omega
  have hsum := Finset.sum_le_sum hpw
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    mul_one, ← Finset.card_filter] at hsum
  have hsingle : (P.filter (fun p => p=5)).card ≤ 1 :=
    Finset.card_le_one.mpr (by intro x hx y hy; exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  change (P.filter root).card ≤ _
  rw [Finset.card_filter root P]
  omega

end ModFourChains

open scoped BigOperators
namespace ModFourChains

-- The chain partition and the gap for products of its block factors are due to
-- @yuka30240 in the merged reduction #46195.
open Filter

/-- Bounded products from a family that is finite above every threshold greater than one
have a uniform gap below any given rational value. -/
theorem family_gap (V : ℚ → Prop)
    (finiteAbove : ∀ c : ℚ, 1 < c → ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W)
    (k : ℕ) (r : ℚ) :
    ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k → (∀ x ∈ T, V x ∧ 1 ≤ x) →
      T.prod < r → T.prod ≤ b := by
  classical
  have prod_bounds (T : Multiset ℚ) (c : ℚ) (h : ∀ x ∈ T, 1 ≤ x ∧ x ≤ c) :
      1 ≤ T.prod ∧ T.prod ≤ c^T.card := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨hl,hu⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact ⟨one_le_mul_of_one_le_of_one_le ha.1 hl,
        mul_le_mul ha.2 hu (by linarith) (by linarith [ha.1,ha.2])⟩
  have prod_one (T : Multiset ℚ) (h : ∀ x ∈ T, 1 ≤ x) : 1 ≤ T.prod := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
        (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
  induction k generalizing r with
  | zero =>
    refine ⟨if 1 < r then 1 else r-1, by split <;> linarith, ?_⟩
    intro T h _ hp
    have := Multiset.card_eq_zero.mp (by omega : T.card = 0)
    subst T
    simpa using (show (1:ℚ) ≤ (if 1 < r then 1 else r-1) by simp_all)
  | succ k ih =>
    by_cases hr : 1 < r
    · have hlim : Tendsto (fun m : ℕ => (1 + (m : ℚ)⁻¹)^(k+1)) atTop (nhds (1:ℚ)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℚ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ))).pow (k+1)
      obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      let c := 1 + ((max N 1 : ℕ) : ℚ)⁻¹
      have hc : 1 < c := by
        have : (0:ℚ) < ((max N 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < max N 1)
        dsimp [c]; linarith [inv_pos.mpr this]
      have hcr : c^(k+1) < r := hN _ (le_max_left _ _)
      obtain ⟨W,hW⟩ := finiteAbove c hc
      choose b hb hbound using fun x : ℚ => ih (r/x)
      let bounds := insert (c^(k+1)) ((W.filter (c ≤ ·)).image (fun x => b x * x))
      have hbase : c^(k+1) ∈ bounds := Finset.mem_insert_self _ _
      have hn : bounds.Nonempty := ⟨_,hbase⟩
      refine ⟨bounds.max' hn, ?_, ?_⟩
      · rcases Finset.mem_insert.mp (bounds.max'_mem hn) with he | he
        · rwa [he]
        · obtain ⟨x,hx,he⟩ := Finset.mem_image.mp he
          have hcx := (Finset.mem_filter.mp hx).2
          rw [← he]
          exact (lt_div_iff₀ (by linarith)).mp (hb x)
      · intro T hcard hV hp
        by_cases h : ∃ x ∈ T, c ≤ x
        · obtain ⟨x,hx,hcx⟩ := h
          have hx0 : 0 < x := by linarith
          have ht := Multiset.cons_erase hx
          have he : (T.erase x).prod * x = T.prod := by
            rw [mul_comm, ← Multiset.prod_cons, ht]
          have hlo : (T.erase x).prod < r/x := (lt_div_iff₀ hx0).mpr (he ▸ hp)
          have h' := hbound x (T.erase x) (by rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega)
            (fun y hy => hV y (Multiset.mem_of_mem_erase hy)) hlo
          have hmem : b x * x ∈ bounds := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hW x (hV x hx).1 hcx,hcx⟩))
          exact he ▸ (mul_le_mul_of_nonneg_right h' hx0.le).trans (Finset.le_max' _ _ hmem)
        · have hh := (prod_bounds T c (fun x hx =>
            ⟨(hV x hx).2, le_of_not_ge (fun hcx => h ⟨x,hx,hcx⟩)⟩)).2
          exact (hh.trans (pow_le_pow_right₀ hc.le hcard)).trans (Finset.le_max' _ _ hbase)
    · refine ⟨r-1, by linarith, ?_⟩
      intro T _ hV hp
      have h1 := prod_one T (fun x hx => (hV x hx).2)
      linarith

/-- A chain starting at u and ending after j doublings contributes this telescoping ratio. -/
theorem block_bounds (u j : ℕ) (hu : 2 ≤ u) :
    let x := (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)
    1 ≤ x ∧ x ≤ 1 + 2/((u:ℚ)-1) := by
  have h : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpow : 1 ≤ (2:ℚ)^j := one_le_pow₀ (by norm_num)
  have hsub : 0 < (u:ℚ)-1 := by linarith
  have hden : 0 < (2:ℚ)^j * ((u:ℚ)-1) + 1 := by positivity
  dsimp only
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden, add_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add',
        le_div_iff₀ (by linarith)]
    ring_nf
    linarith

theorem block_gap (k : ℕ) (r : ℚ) : ∃ b < r, ∀ T : Multiset ℚ, T.card ≤ k →
    (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
      x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1)) →
    T.prod < r → T.prod ≤ b := by
  classical
  let V := fun x : ℚ => ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧
    x = (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)
  have finiteAbove (c : ℚ) (hc : 1 < c) : ∃ W : Finset ℚ, ∀ x, V x → c ≤ x → x ∈ W := by
    obtain ⟨N,hN⟩ := exists_nat_gt (1 + 2/(c-1))
    let I := Finset.range N
    refine ⟨(I ×ˢ I).image (fun v : ℕ × ℕ => (2:ℚ)^v.2 * (v.1+1) /
      ((2:ℚ)^v.2 * ((v.1:ℚ)-1)+1)), ?_⟩
    rintro x ⟨u,j,hu,hj,rfl⟩ hx
    have hb := hx.trans (block_bounds u j hu).2
    have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
    have hprod : (c-1) * ((u:ℚ)-1) ≤ 2 := (le_div_iff₀ (by linarith)).mp (by linarith)
    have hle : (u:ℚ)-1 ≤ 2/(c-1) := (le_div_iff₀ (by linarith)).mpr (by linarith only [hprod])
    have huN : u < N := by exact_mod_cast (by linarith : (u:ℚ) < N)
    exact Finset.mem_image.mpr ⟨(u,j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr huN, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  obtain ⟨b,hb,h⟩ := family_gap V finiteAbove k r
  refine ⟨b,hb,fun T hcard hV => h T hcard (fun x hx => ⟨hV x hx, ?_⟩)⟩
  obtain ⟨u,j,hu,_,rfl⟩ := hV x hx
  exact (block_bounds u j hu).1

/-- The product over a consecutive chain p, 2p-1, 4p-3, ... telescopes. -/
theorem chain_product (u j : ℕ) (hu : 2 ≤ u) :
    ∏ i ∈ Finset.range (j+1), (1 + (((2^i*(u-1)+1 : ℕ) : ℚ))⁻¹) =
      (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1) + 1) := by
  have huq : (2:ℚ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < (u:ℚ)-1 := by linarith
  have positive (i : ℕ) : 0 < (2:ℚ)^i * ((u:ℚ)-1) + 1 := by positivity
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ u),
    Nat.cast_ofNat, Nat.cast_one]
  induction j with
  | zero => simp; field_simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [(positive j).ne', (positive (j+1)).ne']
    ring

/-- Every finite set of odd primes splits into maximal consecutive chains.
Fermat's little theorem forces the first composite term by index p-1 in a
chain starting at p. -/
theorem prime_blocks (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∃ T : Multiset ℚ,
      T.card ≤ (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ∧
      (∀ x ∈ T, ∃ u j : ℕ, 2 ≤ u ∧ j ≤ u ∧ x =
        (2:ℚ)^j * (u+1) / ((2:ℚ)^j * ((u:ℚ)-1)+1)) ∧
      T.prod = ∏ q ∈ P, (1 + (q:ℚ)⁻¹) := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with h | h
    · subst P
      exact ⟨0, by simp, by simp, by simp⟩
    let p := P.min' h
    have hpP : p ∈ P := P.min'_mem h
    obtain ⟨hpp,hp2⟩ := hP p hpP
    have hp : 2 < p := lt_of_le_of_ne hpp.two_le (Ne.symm hp2)
    let c (i : ℕ) := 2^i*(p-1)+1
    have hzero : c 0 = p := by dsimp [c]; omega
    have hsucc (i : ℕ) : c (i+1)+1 = 2*c i := by dsimp [c]; rw [pow_succ]; ring
    have hmono : StrictMono c := strictMono_nat_of_lt_succ (fun i => by
      have h1 : 1 < c i := by
        dsimp [c]; have := Nat.one_le_two_pow (n := i)
        have h := Nat.le_mul_of_pos_left (p-1) (by omega : 0 < 2^i)
        omega
      have := hsucc i
      omega)
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hpp
      ((Nat.coprime_primes Nat.prime_two hpp).mpr (Ne.symm hp2))
    have hmod : c (p-1) ≡ p [MOD p] := by
      simpa [c,Nat.sub_add_cancel (by omega : 1 ≤ p)] using (hfermat.mul_right (p-1)).add_right 1
    have hd : p ∣ c (p-1) := Nat.modEq_zero_iff_dvd.mp
      (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
    have hmiss : c (p-1) ∉ P := by
      intro hx
      have hlt : p < c (p-1) := by simpa only [hzero] using hmono (by omega : 0 < p-1)
      rcases (Nat.dvd_prime (hP _ hx).1).mp hd with h | h <;> omega
    have ex : ∃ i, c i ∉ P := ⟨p-1,hmiss⟩
    let m := Nat.find ex
    have hm : c m ∉ P := Nat.find_spec ex
    have hmpos : 0 < m := by
      by_contra! h0
      exact hm (by simpa [show m=0 by omega,hzero] using hpP)
    let j := m-1
    have hmj : m = j+1 := by dsimp [j]; omega
    have hjp : j ≤ p := by
      have hmle : m ≤ p-1 := Nat.find_min' ex hmiss
      omega
    have hin (i : ℕ) (hi : i < j+1) : c i ∈ P := by
      by_contra hout
      have hmle : m ≤ i := Nat.find_min' ex hout
      omega
    let C := (Finset.range (j+1)).image c
    have hC : C ⊆ P := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hin i (Finset.mem_range.mp hi)
    have hpc : p ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hzero⟩
    let R := P \ C
    have hRP : R ⊂ P := Finset.ssubset_iff_of_subset (show R ⊆ P from Finset.sdiff_subset) |>.mpr
      ⟨p, hpP, fun hx => (Finset.mem_sdiff.mp hx).2 hpc⟩
    obtain ⟨T,hcard,hvalues,hprod⟩ := ih R hRP (fun q hq => hP q (Finset.mem_sdiff.mp hq).1)
    let B := P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpP, by
      intro r hr
      have hle : p ≤ r := Finset.min'_le P r hr
      omega⟩
    have hsub : R.filter (fun q => ∀ r ∈ R, q+1 ≠ 2*r) ⊆ B.erase p := by
      intro q hq
      obtain ⟨hqR,hnone⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP,hqC⟩ := Finset.mem_sdiff.mp hqR
      refine Finset.mem_erase.mpr ⟨fun he => hqC (he ▸ hpc), Finset.mem_filter.mpr ⟨hqP, ?_⟩⟩
      intro r hrP hrq
      by_cases hrC : r ∈ C
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrC
        have hi' := Finset.mem_range.mp hi
        have hq' : q = c (i+1) := by have := hsucc i; omega
        by_cases hh : i+1 < j+1
        · exact hqC (Finset.mem_image.mpr ⟨i+1, Finset.mem_range.mpr hh, hq'.symm⟩)
        · exact hm (by simpa only [show m=i+1 by omega, ← hq'] using hqP)
      · exact hnone r (Finset.mem_sdiff.mpr ⟨hrP,hrC⟩) hrq
    let w := (2:ℚ)^j * (p+1) / ((2:ℚ)^j * ((p:ℚ)-1)+1)
    refine ⟨w ::ₘ T, ?_, ?_, ?_⟩
    · have hb := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hpB] at hb
      change (w ::ₘ T).card ≤ B.card
      rw [Multiset.card_cons]
      have := Finset.card_pos.mpr ⟨p,hpB⟩
      omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨p,j,hpp.two_le,hjp,rfl⟩
      · exact hvalues x hx
    · have hpr : ∏ q ∈ C, (1 + (q:ℚ)⁻¹) = w := by
        rw [Finset.prod_image (fun a _ b _ hh => hmono.injective hh)]
        exact chain_product p j hpp.two_le
      rw [Multiset.prod_cons,hprod,← hpr,mul_comm]
      exact Finset.prod_sdiff hC


/-- With a fixed repeated component 3^5 a bound on the number of chains bounds
the exponent of two. The product formula gives the exact distance from 243/122. -/
theorem bound_exponent (B : ℕ) : ∃ A : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (P.filter (fun q => ∀ r ∈ P, q+1 ≠ 2*r)).card ≤ B →
    (2 ^ a + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p+1) =
      2 ^ (a+1) * 3 ^ 5 * ∏ p ∈ P, p → a ≤ A := by
  obtain ⟨b,hb,hgap⟩ := block_gap B (243/122)
  obtain ⟨A,hA⟩ := exists_nat_gt (b / (243/122 - b))
  refine ⟨A, ?_⟩
  intro a P hp hc heq
  obtain ⟨T, hT, hV, hprod⟩ := prime_blocks P hp
  have hpos : ∀ p ∈ P, (0 : ℚ) < p := fun p h => by exact_mod_cast (hp p h).1.pos
  have hE : ((2:ℚ)^a+1)*244*∏ p ∈ P, ((p:ℚ)+1) =
      2*2^a*243*∏ p ∈ P, (p:ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) heq
    push_cast at h
    linear_combination h
  have hratio : T.prod = (∏ p ∈ P, ((p:ℚ)+1)) / (∏ p ∈ P, (p:ℚ)) := by
    rw [hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p h => ?_)
    rw [add_div, div_self (hpos p h).ne', one_div]
  have prodpos : (0 : ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos hpos
  have balance : ((2:ℚ)^a+1)*T.prod = (2:ℚ)^a * (243/122) := by
    rw [hratio, ← mul_div_assoc, div_eq_iff prodpos.ne']
    linear_combination (1/244 : ℚ) * hE
  have tpos : 0 < T.prod := by
    rw [hratio]
    exact div_pos (Finset.prod_pos fun p h => by have := hpos p h; positivity) prodpos
  have powerpos : (0:ℚ) < 2^a := by positivity
  have ht : T.prod < 243/122 := by
    by_contra! h
    nlinarith [mul_nonneg powerpos.le (sub_nonneg.mpr h)]
  have hbelow := hgap T (hT.trans hc) hV ht
  have hpow : (2:ℚ)^a ≤ b / (243/122-b) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg powerpos.le (sub_nonneg.mpr hbelow)]
  have ha : (a : ℚ) ≤ (2:ℚ)^a := by exact_mod_cast (Nat.lt_two_pow_self (n:=a)).le
  exact_mod_cast (ha.trans hpow).trans hA.le

end ModFourChains

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro K
  obtain ⟨A,hA⟩ := ModFourChains.bound_exponent (2*K+6)
  refine ⟨A+2, ?_⟩
  rintro n R ⟨hn, hiff, he, _⟩ _ _ _ _ _ hK
  let P := (n.primeFactors.erase 2).erase 3
  have hn0 := hn.2.ne'
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by rw [he]; decide),hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have pos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have low : ¬ 2 ≤ n.factorization r := fun h => hr3 ((hiff r).mp
      ⟨pr,hr2,(pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hp,E⟩ := kernel_balance_one hn h3pf (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have hP : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) = P := by
    ext x
    simp [P,Finset.mem_erase,and_comm]
  rw [hP] at hp E
  have sub : P.filter (fun q => q%4=3) ⊆ n.primeFactors.filter (fun q => q%4=3) := by
    intro q hq
    obtain ⟨hq, hm⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq), hm⟩
  have count := ModFourChains.chain_starts hp E
  have h3 := (Finset.card_le_card sub).trans hK
  have bound := hA (padicValNat 2 n) P hp (by omega) E
  have all := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  have := Finset.card_filter_le n.primeFactors (fun p => p%4=1)
  omega
