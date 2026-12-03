import FormalConjectures.OEIS.«80101»

-- Reduction OeisA80101.conjecture.R2 of Number of prime powers strictly between $n$-th prime and $(n+1)$-th prime
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA80101_conjecture_R2

open OeisA80101

private lemma properPrimePower {x : ℕ} (hpow : IsPrimePow x) (hnp : ¬ x.Prime) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e = x := by
  obtain ⟨p,e,hp,he,h⟩ := (isPrimePow_nat_iff x).mp hpow
  refine ⟨p,e,hp,?_,h⟩
  by_contra! he2
  have he1 : e = 1 := by omega
  rw [he1,pow_one] at h
  exact hnp (h ▸ hp)

private lemma gapNoPrime {n x : ℕ} (hn : n ≠ 0)
    (hL : Nat.nth Nat.Prime (n-1) < x) (hR : x < Nat.nth Nat.Prime n) : ¬ x.Prime := by
  intro hprime
  have hstep : n-1+1 = n := by omega
  exact (not_le_of_gt hL)
    (Nat.le_nth_of_lt_nth_succ (p:=Nat.Prime) (k:=n-1) (by simpa only [hstep] using hR) hprime)

private lemma orderedProperPowers {n : ℕ} (h : 2 < a n) :
    ∃ x y z : ℕ, Nat.nth Nat.Prime (n-1) < x ∧ x < y ∧ y < z ∧ z < Nat.nth Nat.Prime n ∧
      (IsPrimePow x ∧ ¬ x.Prime) ∧ (IsPrimePow y ∧ ¬ y.Prime) ∧ (IsPrimePow z ∧ ¬ z.Prime) := by
  have hn : n ≠ 0 := by intro h0; subst n; simp [a] at h
  let S := (Finset.Ioo (Nat.nth Nat.Prime (n-1)) (Nat.nth Nat.Prime n)).filter IsPrimePow
  have hS : 3 ≤ S.card := by
    have h' : 2 < S.card := by simpa only [a, if_neg hn, S] using h
    omega
  obtain ⟨U,hUS,hU⟩ := Finset.le_card_iff_exists_subset_card.mp hS
  let f := U.orderEmbOfFin hU
  have hm (i : Fin 3) : (Nat.nth Nat.Prime (n-1) < f i ∧ f i < Nat.nth Nat.Prime n) ∧ IsPrimePow (f i) := by
    have hmem : f i ∈ S := hUS (U.orderEmbOfFin_mem hU i)
    have hh := Finset.mem_filter.mp hmem
    exact ⟨Finset.mem_Ioo.mp hh.1,hh.2⟩
  have hp (i : Fin 3) : IsPrimePow (f i) ∧ ¬ (f i).Prime :=
    ⟨(hm i).2, gapNoPrime hn (hm i).1.1 (hm i).1.2⟩
  exact ⟨f 0,f 1,f 2,(hm 0).1.1,f.strictMono (by decide),f.strictMono (by decide),(hm 2).1.2,
    hp 0,hp 1,hp 2⟩

private lemma powGap {a b d : ℕ} (ha : 2 ≤ a) (hab : a < b) (hd : 2 ≤ d) :
    4 * a ^ d < (b ^ d - a ^ d) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 2 := ⟨d - 2, by omega⟩
  have hstep : a ^ (k + 2) + 2 * a ^ (k + 1) + a ^ k ≤ b ^ (k + 2) := by
    calc
      a ^ (k + 2) + 2 * a ^ (k + 1) + a ^ k = a ^ k * (a + 1) ^ 2 := by
        rw [pow_add a k 2, pow_add a k 1]
        ring
      _ ≤ (a + 1) ^ k * (a + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) k)
      _ = (a + 1) ^ (k + 2) := by rw [pow_add]
      _ ≤ b ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
  have hapow : 1 ≤ a ^ k := Nat.succ_le_of_lt (Nat.pow_pos (show 0 < a by omega))
  have hdiff : 2 * a ^ (k + 1) < b ^ (k + 2) - a ^ (k + 2) := by omega
  calc
    4 * a ^ (k + 2) = (4 * a ^ (k + 2)) * 1 := by simp
    _ ≤ (4 * a ^ (k + 2)) * a ^ k := Nat.mul_le_mul_left _ hapow
    _ = (2 * a ^ (k + 1)) ^ 2 := by
      rw [pow_add a k 2, pow_add a k 1]
      ring
    _ < (b ^ (k + 2) - a ^ (k + 2)) ^ 2 := Nat.pow_lt_pow_left hdiff (by decide)

private lemma coprimeOfClosePowers {x y p q d e : ℕ}
    (hp : 2 ≤ p) (hd : 2 ≤ d)
    (hx : p^d = x) (hy : q^e = y) (hlt : x < y) (hclose : (y-x)^2 ≤ 4*x) :
    d.Coprime e := by
  by_contra hn
  let g := Nat.gcd d e
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left e (by omega)
  have hg1 : g ≠ 1 := hn
  have hg : 2 ≤ g := by omega
  obtain ⟨i, hdi⟩ := Nat.gcd_dvd_left d e
  obtain ⟨j, hej⟩ := Nat.gcd_dvd_right d e
  change d = g*i at hdi
  change e = g*j at hej
  have hi : 0 < i := by
    by_contra! hz
    have hzero : i = 0 := by omega
    simp [hzero] at hdi
    omega
  have hpin : 2 ≤ p^i := by
    calc
      2 ≤ p := hp
      _ = p^1 := (pow_one _).symm
      _ ≤ p^i := Nat.pow_le_pow_right (by omega : 0 < p) hi
  have hx' : (p^i)^g = x := by rw [← pow_mul, mul_comm i g, ← hdi, hx]
  have hy' : (q^j)^g = y := by rw [← pow_mul, mul_comm j g, ← hej, hy]
  have hpq : p^i < q^j := by
    by_contra! hrev
    have hc := Nat.pow_le_pow_left hrev g
    rw [hx', hy'] at hc
    omega
  have hgap := powGap hpin hpq hg
  rw [hx', hy'] at hgap
  exact (not_lt_of_ge hclose) hgap

private lemma oddOfCoprime {d e : ℕ} (h : d.Coprime e) (hd : ¬ d % 2 = 1) : e % 2 = 1 := by
  by_contra he
  have hd' : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have he' : 2 ∣ e := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hg := Nat.dvd_gcd hd' he'
  change Nat.gcd d e = 1 at h
  rw [h] at hg
  norm_num at hg

/-- The finite range below the chosen lower prime endpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.nth Nat.Prime (n-1) < 10^18 → a n ≤ 2

/-- A short gap estimate for the tail. At this width two distinct
perfect powers cannot fit if their exponents share a divisor greater than one. -/
def H2 : Prop :=
  ∀ n : ℕ, 10^18 ≤ Nat.nth Nat.Prime (n-1) →
    (Nat.nth Nat.Prime n - Nat.nth Nat.Prime (n-1))^2 ≤
      4 * Nat.nth Nat.Prime (n-1)

/-- Separate just the close pairs with coprime odd exponents. -/
def H3 : Prop :=
  ∀ p q d e : ℕ, p.Prime → q.Prime → 3 ≤ d → 3 ≤ e →
    d % 2 = 1 → e % 2 = 1 → d.Coprime e →
    10^18 ≤ p^d → p^d < q^e → (q^e-p^d)^2 ≤ 4*p^d →
    ∃ r : ℕ, r.Prime ∧ p^d < r ∧ r < q^e

theorem main : H1 → H2 → H3 → type_of% @OeisA80101.conjecture := by
  intro hfinite hgap hsep n
  by_cases hsmall : Nat.nth Nat.Prime (n-1) < 10^18
  · exact hfinite n hsmall
  by_contra! hcount
  have hn : n ≠ 0 := by intro h; subst n; simp [a] at hcount
  let lo := Nat.nth Nat.Prime (n-1)
  let hi := Nat.nth Nat.Prime n
  have hlarge : 10^18 ≤ lo := le_of_not_gt hsmall
  have hshort : (hi-lo)^2 ≤ 4*lo := hgap n hlarge
  obtain ⟨x, y, z, hlox, hxy, hyz, hzhi, hxpow, hypow, hzpow⟩ := orderedProperPowers hcount
  obtain ⟨p, d, hp, hd, hx⟩ := properPrimePower hxpow.1 hxpow.2
  obtain ⟨q, e, hq, he, hy⟩ := properPrimePower hypow.1 hypow.2
  obtain ⟨s, f, hs, hf, hz⟩ := properPrimePower hzpow.1 hzpow.2
  change lo < x at hlox
  change z < hi at hzhi
  have close {u v : ℕ} (hu : lo < u) (hv : v < hi) : (v-u)^2 ≤ 4*u :=
    (Nat.pow_le_pow_left (by omega : v-u ≤ hi-lo) 2).trans (hshort.trans (by omega))
  have hde := coprimeOfClosePowers hp.two_le hd hx hy hxy (close hlox (hyz.trans hzhi))
  have hdf := coprimeOfClosePowers hp.two_le hd hx hz (hxy.trans hyz) (close hlox hzhi)
  have hef := coprimeOfClosePowers hq.two_le he hy hz hyz (close (hlox.trans hxy) hzhi)
  have incompatible {u v r t i j : ℕ} (hr : r.Prime) (ht : t.Prime)
      (hi2 : 2 ≤ i) (hj2 : 2 ≤ j) (ho1 : i % 2 = 1) (ho2 : j % 2 = 1)
      (hc : i.Coprime j) (hru : r^i = u) (htv : t^j = v)
      (hu : lo < u) (huv : u < v) (hv : v < hi) : False := by
    have hclose := close hu hv
    rw [← hru] at hu
    rw [← htv] at hv
    rw [← hru, ← htv] at huv hclose
    obtain ⟨w, hw, hlw, hwr⟩ := hsep r t i j hr ht (by omega) (by omega) ho1 ho2 hc
      (hlarge.trans hu.le) huv hclose
    exact gapNoPrime hn (hu.trans hlw) (hwr.trans hv) hw
  by_cases hdo : d % 2 = 1
  · by_cases heo : e % 2 = 1
    · exact incompatible hp hq hd he hdo heo hde hx hy hlox hxy (hyz.trans hzhi)
    · exact incompatible hp hs hd hf hdo (oddOfCoprime hef heo) hdf hx hz
        hlox (hxy.trans hyz) hzhi
  · exact incompatible hq hs he hf (oddOfCoprime hde hdo) (oddOfCoprime hdf hdo)
      hef hy hz (hlox.trans hxy) hyz hzhi

end OMA.R_OeisA80101_conjecture_R2
