import OMAReductions.R_oeis_a078611_R3
import Mathlib

-- Credit: @Aranduil
-- The spectral estimate may use the fixed modulus 421 or a cutoff chosen for each prime.
-- The periodic sieve modulo the squares of all primes through K excludes powers of exponents 2 through K.
namespace OMA.R_oeis_a078611_R3_H2_R2
open Finset ArithmeticFunction Real

/-- Finite small-summand fact reported by Oliveira e Silva, Herzog and Pardi.
The proof below checks the extra bridge where a summand could equal the center. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n-q).Prime

/-- A signed Fourier estimate for either periodic restriction of the Mangoldt weights.
Only centers whose every prime representation stays in the diagonal residue class
modulo 8 require this estimate. Choose the fixed sieve with none or the moving sieve with some k. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2*10^18 < p → ¬(2*p-3).Prime → ¬(2*p-5).Prime →
    (∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8) →
    ∀ hn : NeZero (2*p), letI := hn;
      ∃ choice : Option ℕ,
        let K := choice.getD 10;
        let keep : ℕ → Prop := fun m => match choice with
          | none => ∀ a e : ℕ, 2≤e → e≤10 → a^e%421≠m%421
          | some k => ∀ ℓ ∈ Nat.primesLE k, ¬ (m:ℤ) ≡ (m:ℤ)^ℓ [ZMOD (ℓ:ℤ)^2];
        let w : ℕ → ℝ := fun m => @ite ℝ (keep m) (Classical.propDecidable _) (ArithmeticFunction.vonMangoldt m) 0;
        let f : ZMod (2*p) → ℂ := fun a => (w a.val:ℂ);
        ((2*p:ℕ):ℝ)*((Real.log p)^2 + 2*((Nat.primesLE (Nat.nthRoot (K+1) (2*p))).card:ℝ)*(Real.log (2*p))^2)
          < (∑ m ∈ Finset.range (2*p), w m)^2 + ∑ k ∈ Finset.univ.erase (0:ZMod (2*p)), ((ZMod.dft f k)^2).re

open scoped Classical in
/-- The extra premise of H2 restricts centers to a power-saving exceptional set:
the two modulus-four Goldbach exceptional counts on the right are bounded by
Liu and Zhan (see also Bauer--Wang, Acta Arith. 159, p. 227, eq. (1.2)). -/
lemma exceptional_centers_le (X : ℕ) :
    let S := fun a : ℕ => (Icc 4 (4*X)).filter (fun n => n%4=2 ∧
      ¬ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=n ∧ q%4=a ∧ r%4=a)
    let E := (Ioc X (2*X)).filter (fun p => p.Prime ∧ 2<p ∧
      ∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8)
    E.card ≤ (S 1).card + (S 3).card := by
  classical
  intro S E
  have sub : E.image (2*·) ⊆ S 1 ∪ S 3 := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hI,hprime,h2,hr⟩ := mem_filter.mp hp
    have hu := (mem_Ioc.mp hI).2
    have ho := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    have interval : 2*p ∈ Icc 4 (4*X) := mem_Icc.mpr ⟨by omega,by omega⟩
    have enter (a : ℕ) (ha : a≠p%4) : 2*p ∈ S a := by
      refine mem_filter.mpr ⟨interval,by omega,?_⟩
      rintro ⟨q,r,hq,hrp,hs,hq4,_⟩
      have hh := hr q r hq hrp hs
      omega
    by_cases h : p%4 = 1
    · exact mem_union_right _ (enter 3 (by omega))
    · exact mem_union_left _ (enter 1 (by omega))
  calc
    E.card = (E.image (2*·)).card := (card_image_of_injective E (fun a b h => by omega)).symm
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _

set_option maxHeartbeats 1500000 in
lemma pair_of_spectral (spectral : H2) {p : ℕ} (hp : p.Prime) (hb : 2*10^18<p)
    (h3 : ¬(2*p-3).Prime) (h5 : ¬(2*p-5).Prime) [NeZero (2*p)] : ∃ q<p, q.Prime ∧ (2*p-q).Prime := by
  classical
  let primePart (n : ℕ) : ℝ := if n.Prime then vonMangoldt n else 0

  let weighted (n : ℕ) : ℝ :=
    ∑ m ∈ range (n+1), vonMangoldt m * vonMangoldt (n-m)

  let primeWeighted (n : ℕ) : ℝ :=
    ∑ m ∈ range (n+1), primePart m * primePart (n-m)

  have primePart_nonneg (n : ℕ) : 0 ≤ primePart n := by
    by_cases h : n.Prime <;> simp [primePart, h, vonMangoldt_nonneg]

  have mangoldt_le_log_of_le {m n : ℕ} (hmn : m ≤ n) : vonMangoldt m ≤ Real.log n := by
    by_cases h : m = 0
    · subst m
      cases n <;> simp [Real.log_nonneg]
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hmn))

  have primeWeighted_eq_diagonal {p : ℕ}
      (h : ¬ ∃ q < p, q.Prime ∧ (2*p-q).Prime) :
      primeWeighted (2*p) = primePart p ^ 2 := by
    unfold primeWeighted
    rw [sum_eq_single p]
    · rw [show 2*p-p=p by omega, pow_two]
    · intro m hm hmp
      have hmle := mem_range.mp hm
      by_cases hprime : m.Prime
      · have hother : ¬ (2*p-m).Prime := by
          intro hr
          apply h
          rcases lt_or_gt_of_ne hmp with hlt | hgt
          · exact ⟨m, hlt, hprime, hr⟩
          · refine ⟨2*p-m, by omega, hr, ?_⟩
            rwa [show 2*p-(2*p-m)=m by omega]
        simp [primePart, hother]
      · simp [primePart, hprime]
    · intro hn
      exact (hn (mem_range.mpr (by omega))).elim

  have dft_pair {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
      ∑ k, ZMod.dft f k * g k = ∑ j, f j * ZMod.dft g j := by
    simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [mul_comm k j]
    ring


  have dft_squares {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
      (∑ k, (ZMod.dft f k)^2) = n * ∑ j, f j * f (-j) := by
    simp only [pow_two]
    rw [dft_pair, ZMod.dft_dft, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [smul_eq_mul]
    ring

  let budget (n B : ℕ) := ∏ a ∈ Nat.primesLE B, a^(Nat.log a n)

  have budget_pos (n B : ℕ) : 0<budget n B := by
    apply Finset.prod_pos
    intro a ha
    exact pow_pos (Nat.prime_of_mem_primesLE ha).pos _

  have in_budget {n B a k : ℕ} (ha : a.Prime) (haB : a≤B) (hk : a^k≤n) :
      a^k∣budget n B := by
    have h := pow_dvd_pow a (Nat.le_log_of_pow_le ha.one_lt hk)
    exact h.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨haB,ha⟩))

  have log_budget {n B : ℕ} (hn : 0<n) :
      Real.log (budget n B) ≤ ((Nat.primesLE B).card:ℝ)*Real.log n := by
    unfold budget
    rw [Nat.cast_prod,Real.log_prod]
    · calc
        _ ≤ ∑ a ∈ Nat.primesLE B, Real.log n := by
          apply sum_le_sum
          intro a ha
          exact Real.log_le_log (by exact_mod_cast pow_pos (Nat.prime_of_mem_primesLE ha).pos _) (by exact_mod_cast Nat.pow_log_le_self a hn.ne')
        _ = _ := by simp
    · intro a ha
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primesLE ha).pos (Nat.log a n)).ne'

  let tail (n B m : ℕ) : ℝ := if m∈(budget n B).divisors then vonMangoldt m else 0

  have tail_nonneg (n B m : ℕ) : 0≤tail n B m := by
    unfold tail; split_ifs <;> first | exact vonMangoldt_nonneg | rfl

  have tail_sum {n B : ℕ} (hn : 0<n) :
      ∑ m ∈ range (n+1), tail n B m ≤ ((Nat.primesLE B).card:ℝ)*Real.log n := by
    unfold tail
    rw [← sum_filter]
    calc
      _ ≤ ∑ m ∈ (budget n B).divisors, vonMangoldt m := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm;exact (mem_filter.mp hm).2
        · intro m _ _;exact vonMangoldt_nonneg
      _ = _ := vonMangoldt_sum
      _ ≤ _ := log_budget hn

  let conv (w : ℕ → ℝ) (n : ℕ) := ∑ m ∈ range (n+1), w m*w (n-m)


  have failure_bound {p B : ℕ} (hp : p.Prime) (w : ℕ → ℝ)
      (hw : ∀ m, 0≤w m ∧ w m≤vonMangoldt m)
      (cover : ∀ m r, m+r=2*p → w m≠0 → w r≠0 → ¬(m.Prime ∧ r.Prime) →
         m∣budget (2*p) B ∨ r∣budget (2*p) B)
      (hn : ¬∃ q<p, q.Prime ∧ (2*p-q).Prime) :
      conv w (2*p) ≤ (Real.log p)^2 + 2*((Nat.primesLE B).card:ℝ)*(Real.log (2*p))^2 := by
    let n := 2*p
    let L := Real.log (n:ℝ)
    have hn0 : 0<n := by dsimp [n];have := hp.pos;omega
    have hL : 0≤L := Real.log_nonneg (by exact_mod_cast hn0)
    have one {m r : ℕ} (hmr : m+r=n) (hd : m∣budget n B) :
        w m*w r ≤ (tail n B m+tail n B r)*L := by
      have he : tail n B m = vonMangoldt m := if_pos (Nat.mem_divisors.mpr ⟨hd,(budget_pos _ _).ne'⟩)
      have hb : w r≤L := (hw r).2.trans (mangoldt_le_log_of_le (by omega : r≤n))
      exact mul_le_mul ((hw m).2.trans (by rw [←he]; linarith [tail_nonneg n B r])) hb (hw r).1 (by linarith [tail_nonneg n B m,tail_nonneg n B r])
    have point (m : ℕ) (hm : m∈range (n+1)) :
        w m*w (n-m) ≤ primePart m*primePart (n-m) + (tail n B m+tail n B (n-m))*L := by
      have hh := mem_range.mp hm
      have hmr : m+(n-m)=n := by omega
      have hpr := mul_nonneg (primePart_nonneg m) (primePart_nonneg (n-m))
      have htail := mul_nonneg (add_nonneg (tail_nonneg n B m) (tail_nonneg n B (n-m))) hL
      by_cases hz : w m=0
      · rw [hz,zero_mul]; linarith
      by_cases hr : w (n-m)=0
      · rw [hr,mul_zero];linarith
      by_cases good : m.Prime ∧ (n-m).Prime
      · have hprod := mul_le_mul (hw m).2 (hw (n-m)).2 (hw (n-m)).1 vonMangoldt_nonneg
        simpa only [primePart,if_pos good.1,if_pos good.2] using hprod.trans (le_add_of_nonneg_right htail)
      rcases cover _ _ hmr hz hr good with h|h
      · linarith [one hmr h]
      · have hb := one (m:=n-m) (r:=m) (by omega) h
        rw [mul_comm (w (n-m)),add_comm (tail n B (n-m))] at hb
        linarith
    have hs := sum_le_sum point
    have href : ∑ m ∈ range (n+1), tail n B (n-m) = ∑ m ∈ range (n+1), tail n B m := by
      simpa using sum_range_reflect (tail n B) (n+1)
    rw [sum_add_distrib,←sum_mul,sum_add_distrib,href] at hs
    have hd := primeWeighted_eq_diagonal hn
    change (∑ m ∈ range (n+1), primePart m*primePart (n-m)) = _ at hd
    simp only [primePart,if_pos hp,vonMangoldt_apply_prime hp] at hd
    rw [hd] at hs
    have hb := mul_le_mul_of_nonneg_right (tail_sum (B:=B) hn0) hL
    rw [← show Real.log (n:ℝ)=Real.log (2*(p:ℝ)) by simp [n]]
    change (∑ m ∈ range (n+1), w m*w (n-m)) ≤ (Real.log p)^2+2*((Nat.primesLE B).card:ℝ)*L^2
    change (∑ m ∈ range (n+1), tail n B m)*L ≤ ((Nat.primesLE B).card:ℝ)*L*L at hb
    linarith
  let allowed (m : ℕ) : Prop := ∀ a e : ℕ, 2≤e → e≤10 → a^e%421≠m%421

  let kept (m : ℕ) : ℝ := by
    classical
    exact if allowed m then vonMangoldt m else 0

  have kept_bounds (m : ℕ) : 0≤kept m ∧ kept m≤vonMangoldt m := by
    classical
    by_cases h : allowed m <;> simp [kept,h,vonMangoldt_nonneg]

  have small_base {n B a k e : ℕ} (ha : a.Prime) (hk : e≤k)
      (hh : a^k≤n) (hn : n<(B+1)^e) : a^k∣budget n B := by
    apply in_budget ha _ hh
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show B+1≤a by omega) e
    have h2 := Nat.pow_le_pow_right ha.pos hk
    omega

  have kept_composite {m n B : ℕ} (h : kept m≠0) (hm : ¬m.Prime)
      (hle : m≤n) (hn : n<(B+1)^11) : m∣budget n B := by
    classical
    have hg : allowed m := by by_contra hh;exact h (by simp [kept,hh])
    have hv : vonMangoldt m≠0 := by simpa [kept,hg] using h
    obtain ⟨a,k,ha,hk,rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.mp hv)
    have hk1 : k≠1 := by intro hh;subst k;simp_all
    have h11 : 11≤k := by
      by_contra! hh
      exact hg a k (by omega) (by omega) rfl
    exact small_base ha h11 hle hn


  have filter_failure {p B : ℕ} (hp : p.Prime) (hB : 2*p<(B+1)^11)
      (hn : ¬∃ q<p, q.Prime ∧ (2*p-q).Prime) :
      conv kept (2*p) ≤ (Real.log p)^2 + 2*((Nat.primesLE B).card:ℝ)*(Real.log (2*p))^2 := by
    apply failure_bound hp kept kept_bounds _ hn
    intro m r hmr hm hr hbad
    by_cases h : m.Prime
    · exact Or.inr (kept_composite hr (fun h' => hbad ⟨h,h'⟩) (by omega) hB)
    · exact Or.inl (kept_composite hm h (by omega) hB)
  let mass (w : ℕ → ℝ) (n : ℕ) := ∑ m ∈ range n, w m
  let modes (w : ℕ → ℝ) (n : ℕ) [NeZero n] : ℝ :=
    ∑ k ∈ (univ : Finset (ZMod n)).erase 0, ((ZMod.dft (fun a : ZMod n => (w a.val:ℂ)) k)^2).re


  have restricted_identity (w : ℕ→ℝ) (hw : w 0=0) (n : ℕ) [NeZero n] :
      (n:ℝ)*conv w n = (mass w n)^2 + modes w n := by
    let f : ZMod n → ℂ := fun a => (w a.val:ℂ)
    have reps (g : ℕ → ℂ) : (∑ a : ZMod n, g a.val) = ∑ i ∈ range n, g i := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact Fin.sum_univ_eq_sum_range g _
    have pair : (∑ a : ZMod n, f a * f (-a)) = (conv w n : ℂ) := by
      unfold conv
      rw [sum_range_succ]
      simp only [Nat.sub_self,hw,mul_zero,add_zero,Complex.ofReal_sum,Complex.ofReal_mul]
      rw [← reps (fun i => (w i:ℂ)*(w (n-i):ℂ))]
      apply sum_congr rfl
      intro a _
      by_cases hz : a=0
      · simp [hz,f,hw]
      · have : NeZero a := ⟨hz⟩
        simp [f,ZMod.val_neg_of_ne_zero]
    have zero : ∑ a, f a = (mass w n : ℂ) := by simpa [f,mass] using reps (fun i => (w i:ℂ))
    have h := dft_squares f
    rw [pair,←sum_erase_add _ _ (mem_univ (0 : ZMod n)),ZMod.dft_apply_zero,zero] at h
    have hre := congrArg Complex.re h
    simpa [modes,f,Complex.re_sum,← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_mul,add_comm] using hre.symm

  have filter_suffices {p : ℕ} (hp : p.Prime) [NeZero (2*p)]
      (hs : (2*(p:ℝ))*((Real.log p)^2+2*((Nat.primesLE (Nat.nthRoot 11 (2*p))).card:ℝ)*(Real.log (2*p))^2)
        < (mass kept (2*p))^2 + modes kept (2*p)) : ∃ q<p, q.Prime ∧ (2*p-q).Prime := by
    by_contra hn
    have hh := filter_failure hp (Nat.lt_pow_nthRoot_add_one (by decide : 11≠0) (2*p)) hn
    have hw : kept 0=0 := by simp [kept,ArithmeticFunction.map_zero]
    have hi := restricted_identity kept hw (2*p)
    push_cast at hi
    linarith [mul_le_mul_of_nonneg_left hh (show 0≤2*(p:ℝ) by positivity)]
  have lift_pow {ℓ : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (ℓ:ℤ)]) :
      a ^ ℓ ≡ b ^ ℓ [ZMOD (ℓ:ℤ)^2] := by
    obtain ⟨t,ht⟩ := h.dvd
    have hb : b = a + ℓ*t := by linarith
    have h₁ : (ℓ:ℤ)^2 ∣ ((ℓ:ℤ)*t)^2 := by rw [mul_pow]; exact dvd_mul_right _ _
    have h₂ : (ℓ:ℤ)^2 ∣ a^(ℓ-1) * ((ℓ:ℤ)*t) * ℓ := ⟨a^(ℓ-1)*t, by ring⟩
    apply Int.modEq_of_dvd
    rw [hb]
    have hh := dvd_add (h₁.trans (sq_dvd_add_pow_sub_sub ((ℓ:ℤ)*t) a ℓ)) h₂
    have he : (a + (ℓ:ℤ)*t)^ℓ - a^(ℓ-1)*((ℓ:ℤ)*t)*ℓ - a^ℓ + a^(ℓ-1)*((ℓ:ℤ)*t)*ℓ = (a+(ℓ:ℤ)*t)^ℓ - a^ℓ := by abel
    exact he ▸ hh

  let wheelAllowed (K : ℕ) (m : ℤ) : Prop :=
    ∀ ℓ ∈ Nat.primesLE K, ¬ m ≡ m ^ ℓ [ZMOD (ℓ:ℤ)^2]

  have exclude_power (K a k : ℕ) (hk : 2 ≤ k) (hle : k ≤ K) : ¬ wheelAllowed K (a^k : ℕ) := by
    intro h
    let ℓ := k.minFac
    have hp : ℓ.Prime := Nat.minFac_prime (by omega)
    have hm : ℓ ∈ Nat.primesLE K := Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans hle,hp⟩
    obtain ⟨j,hj⟩ := Nat.minFac_dvd k
    let b := (a:ℤ)^j
    have heq : ((a^k:ℕ):ℤ) = b^ℓ := by push_cast; dsimp [b]; rw [←pow_mul]; congr 1; simpa [Nat.mul_comm,ℓ] using hj
    apply h ℓ hm
    rw [heq]
    exact (lift_pow (Int.ModEq.pow_prime_eq_self hp b)).symm

  let wheelWeight (K m : ℕ) : ℝ := by
    classical
    exact @ite ℝ (wheelAllowed K m) (Classical.propDecidable _) (vonMangoldt m) 0

  have wheelBounds (K m : ℕ) : 0 ≤ wheelWeight K m ∧ wheelWeight K m ≤ vonMangoldt m := by
    classical
    by_cases h : wheelAllowed K m <;> simp [wheelWeight,h,vonMangoldt_nonneg]

  have wheelCover {K m n B : ℕ} (hw : wheelWeight K m ≠ 0) (hm : ¬m.Prime)
      (hle : m ≤ n) (hB : n < (B+1)^(K+1)) : m ∣ budget n B := by
    classical
    have h : wheelAllowed K m := by by_contra hh;exact hw (by simp [wheelWeight,hh])
    have hv : vonMangoldt m≠0 := by simpa [wheelWeight,h] using hw
    obtain ⟨a,k,ha,hk,rfl⟩ := (isPrimePow_nat_iff _).1 (vonMangoldt_ne_zero_iff.mp hv)
    have hk1 : k ≠ 1 := by intro hh;subst k;simp_all
    have hkK : K+1 ≤ k := by by_contra! hh;exact exclude_power K a k (by omega) (by omega) h
    apply in_budget ha _ hle
    by_contra! hn
    have h₁ := Nat.pow_le_pow_left (show B+1 ≤ a by omega) (K+1)
    have h₂ := Nat.pow_le_pow_right ha.pos hkK
    omega


  have arbitrary_cutoff {p K : ℕ} (hp : p.Prime) (hn : ¬∃ q<p, q.Prime ∧ (2*p-q).Prime) :
      conv (wheelWeight K) (2*p) ≤ (Real.log p)^2 +
        2*((Nat.primesLE (Nat.nthRoot (K+1) (2*p))).card:ℝ)*(Real.log (2*p))^2 := by
    have hB := Nat.lt_pow_nthRoot_add_one (Nat.succ_ne_zero K) (2*p)
    apply failure_bound hp (wheelWeight K) (wheelBounds K) _ hn
    intro m r hmr hm hr hbad
    by_cases h : m.Prime
    · exact Or.inr (wheelCover hr (fun h' => hbad ⟨h,h'⟩) (by omega) hB)
    · exact Or.inl (wheelCover hm h (by omega) hB)

  have cutoff_suffices {p K : ℕ} (hp : p.Prime) [NeZero (2*p)]
      (spectral : ((2*p:ℕ):ℝ)*((Real.log p)^2 +
        2*((Nat.primesLE (Nat.nthRoot (K+1) (2*p))).card:ℝ)*(Real.log (2*p))^2) <
        (mass (wheelWeight K) (2*p))^2 + modes (wheelWeight K) (2*p)) :
      ∃ q<p, q.Prime ∧ (2*p-q).Prime := by
    by_contra hn
    have hw : wheelWeight K 0 = 0 := by simp [wheelWeight,ArithmeticFunction.map_zero]
    rw [← restricted_identity _ hw] at spectral
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (arbitrary_cutoff (K:=K) hp hn) (by positivity))) spectral
  by_cases same : ∀ q r : ℕ, q.Prime → r.Prime → q+r=2*p → q%8=p%8
  · obtain ⟨choice, hc⟩ := spectral p hp hb h3 h5 same inferInstance
    cases choice with
    | none =>
      apply filter_suffices hp
      push_cast at hc
      exact hc
    | some k =>
      apply cutoff_suffices (K:=k) hp
      simpa only [wheelWeight,wheelAllowed,mass,modes,Option.getD,Nat.cast_mul,Nat.cast_ofNat] using hc
  · push Not at same
    obtain ⟨q,r,hq,hr,hs,hm⟩ := same
    by_cases h : q<p
    · exact ⟨q,h,hq,by rwa [show 2*p-q=r by omega]⟩
    · have hne : q≠p := fun he => hm (congrArg (·%8) he)
      exact ⟨r,by omega,hr,by rwa [show 2*p-r=q by omega]⟩

lemma coprime_certificate {n : ℕ} (hn : n < 141 ^ 2) (hlarge : 140 < n)
    (hc : n.Coprime (Nat.factorial 140)) : n.Prime := by
  by_contra hcomp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hcomp
  have hd : n.minFac ≤ 140 := by
    by_contra! hbig
    have := Nat.pow_le_pow_left (show 141 ≤ n.minFac by omega) 2
    omega
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd n)
    (Nat.dvd_factorial hp.pos hd))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
/-- The finite bridge holds for composite centers as well. The factorial
contains every possible least factor of a composite endpoint in range. -/
lemma finite_pair {p : ℕ} (h3 : 3 < p) (hp : p ≤ 9781) :
    ∃ q < p, q.Prime ∧ (2 * p - q).Prime := by
  let primes : List ℕ :=
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
     139, 149, 151, 157, 163, 167, 173]
  let test := fun n : ℕ =>
    if n ≤ 140 then decide n.Prime else decide (n.Coprime (Nat.factorial 140))
  let check := fun m : ℕ => decide (m ≤ 3) ||
    primes.any (fun q => decide (q < m) && test (2 * m - q))
  have primeList : primes.all (fun q => decide q.Prime) = true := by
    dsimp only [primes]
    decide +kernel
  have blocks (group : ℕ) (hg : group < 10) :
      (List.range 8).all (fun j => (List.range 128).all (fun i =>
        check (1024 * group + 128 * j + i))) = true := by
    dsimp only [check, test, primes]
    interval_cases group <;> decide +kernel
  have hb := List.all_eq_true.mp (blocks (p / 1024) (by omega)) (p % 1024 / 128)
    (List.mem_range.mpr (by omega))
  have hi := List.all_eq_true.mp hb (p % 128) (List.mem_range.mpr (by omega))
  rw [show 1024 * (p / 1024) + 128 * (p % 1024 / 128) + p % 128 = p by omega] at hi
  have hany : primes.any (fun q => decide (q < p) && test (2*p-q)) = true := by
    simpa [check, Nat.not_le.mpr h3] using hi
  obtain ⟨q, hmem, hq⟩ := List.any_eq_true.mp hany
  have hprime := of_decide_eq_true (List.all_eq_true.mp primeList q hmem)
  obtain ⟨hqp, hr⟩ := Bool.and_eq_true_iff.mp hq
  refine ⟨q, of_decide_eq_true hqp, hprime, ?_⟩
  by_cases h : 2*p-q ≤ 140
  · simpa [test, h] using hr
  · exact coprime_certificate (by omega) (by omega) (by simpa [test, h] using hr)


/-- The assumptions actually give a distinct prime pair at each remaining center. -/
lemma remaining_pair (data : H1) (spectral : H2) {p : ℕ} (hp : p.Prime)
    (hp5 : 5 < p) (h3 : ¬(2*p-3).Prime) (h5 : ¬(2*p-5).Prime) :
    ∃ q < p, q.Prime ∧ (2*p-q).Prime := by
  by_cases small : p ≤ 9781
  · exact finite_pair (by omega) small
  by_cases published : p ≤ 2*10^18
  · obtain ⟨q, hq, hbound, hr⟩ := data (2*p) ⟨p, by omega⟩ (by omega) (by omega)
    exact ⟨q, by omega, hq, hr⟩
  have hn : NeZero (2*p) := ⟨by omega⟩
  exact pair_of_spectral spectral hp (by omega) h3 h5

theorem main : H1 → H2 → OMA.R_oeis_a078611_R3.H2 := by
  intro data spectral p hp hp5 h3 h5 q a b _ _ _ hb hab hfac _
  obtain ⟨s, hsp, hs, hr⟩ := remaining_pair data spectral hp hp5 h3 h5
  have ha : a*2 ≤ 2*p := calc
    a*2 ≤ a*b := Nat.mul_le_mul_left a hb.two_le
    _ = 2*p-q := hfac.symm
    _ ≤ 2*p := Nat.sub_le _ _
  exact ⟨s, hsp, hs, by rw [hr.minFac_eq]; omega⟩

end OMA.R_oeis_a078611_R3_H2_R2
