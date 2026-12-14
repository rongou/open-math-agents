import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2
import Mathlib
/-! Excluding large proper divisors in the 73359 balance.
The component construction follows VestigeClub PRs 46557 and 54273, and
the Graham path bounds from adammcarter. The odd Mersenne tail, geometric
quotient and disjointness use our earlier work from PRs 63192 and 68645.
The exact joint allocation, ascending forest bounds and interval
certificates are developed here.
-/
-- uses note #308738
-- uses note #297204
namespace X2ForestSource

open Finset

/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr
end X2ForestSource
namespace X2ForestTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end X2ForestTail
namespace X2ForestTower

theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end X2ForestTower
namespace X2Forest
open Finset X2ForestSource X2ForestTower
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
end X2Forest

/-! Disjoint descendant sets and the integer core allocated to each source.
The component construction and disjointness follow the submitted x2 proof
in PR 68645, building on VestigeClub PR 46557 and the parent prime lemmas. -/
namespace BinaryAllocation
open Finset X2ForestSource X2Forest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem allocate {S k c extra : ℕ} (co : Odd c) {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : S*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏i∈I,C i) ∣ S) :
    ∃ (T : ι→Finset ℕ) (D t : ι→ℕ), (∏i∈I,D i) ∣ c ∧
      (∀i∈I,∀j∈I,i≠j → Disjoint (T i) (T j)) ∧
      ∀i∈I, T i ⊆ Q ∧ Odd (D i) ∧
        C i*(∏q∈T i,(q+1))=2^(t i)*D i*(∏q∈T i,q) := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : S*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have cnz := co.pos.ne'
  have kernel : ∀ q : ℕ, q.Prime → q∣c → q∈c.primeFactors :=
    fun q pr d => Nat.mem_primeFactors.mpr ⟨pr,d,cnz⟩
  have off {q : ℕ} (h : ¬q∣c) : q∉c.primeFactors := fun hq => h (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := Generic.facts pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := component_set (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub roots edge _ inc using groups
  let X (i : ι) := C i * ∏ p∈T i,(p+1)
  have dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (T i) (T j) := by
    intro i hi j hj ne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra bad
    let U := T i ∩ T j
    have non : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr bad
    let q := U.max' non
    obtain ⟨qi,qj⟩ := mem_inter.mp (U.max'_mem non)
    have hq := sub i hi qi
    rcases inc i hi q qi with d|⟨p,pi,dp⟩
    · have s := d.trans (divis i hi)
      have dj := (roots j hj q hq s).mp qj
      have both : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      have dv := prod_dvd_prod_of_subset {i,j} I C both
      rw [prod_pair ne] at dv
      exact sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2) ((mul_dvd_mul d dj).trans (dv.trans src))
    · have hp := sub i hi pi
      have pj := (edge j hj q hq p hp dp).mp qj
      have ple := U.le_max' p (mem_inter.mpr ⟨pi,pj⟩)
      have ge := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 dp
      have := (hQ q hq).1.two_le
      change p≤q at ple
      omega
  have unite : I.biUnion T ⊆ Q := by intro p hp; obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp; exact sub i hi ht
  let G := S*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos

  have split (i : ι) (hi : i∈I) :
      ∃ t D : ℕ, Odd D ∧ X i = 2^t*D*(∏q∈T i,q) ∧
       ∀q∈Q, ¬q∣D := by
    have support (q : ℕ) (hq : q∈Q) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        rcases (hQ q hq).1.dvd_mul.mp hd with rootDiv|childDiv
        · exact (roots i hi q hq (rootDiv.trans (divis i hi))).mpr rootDiv
        · obtain ⟨r,hr,dr⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp childDiv
          exact (edge i hi q hq r (sub i hi hr) dr).mpr hr
      · intro h
        rcases inc i hi q h with d|⟨r,hr,d⟩
        · exact d.mul_right _
        · exact (d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _
    have dv : (∏q∈T i,q) ∣ X i := by
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp q hq diff
        exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
          (hQ p (sub i hi hp)).1 (hQ q (sub i hi hq)).1).mpr diff)
      · exact fun q h => (support q (sub i hi h)).mpr h
    obtain ⟨w,hw⟩ := dv
    have wn : w≠0 := fun h => (xpos i hi).ne' (by simp [hw,h])
    obtain ⟨t,D,odd,wd⟩ := Nat.exists_eq_two_pow_mul_odd wn
    have he : X i=2^t*D*(∏q∈T i,q) := by rw [hw,wd]; ring
    refine ⟨t,D,odd,he,?_⟩
    intro q hq hd
    have ht := (support q hq).mp ((hd.mul_left (2^t)).mul_right _ |>.trans (dvd_of_eq he.symm))
    have dd := mul_dvd_mul (hd.mul_left (2^t)) (dvd_prod_of_mem (fun q : ℕ => q) ht)
    have dst : X i ∣ G := (dvd_prod_of_mem X hi).trans all
    exact Generic.S_sq pair kernel E (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
      (dd.trans ((dvd_of_eq he.symm).trans dst))
  choose! t D odd he avoid using split
  let V := ∏i∈I,D i
  have vc : V.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => ((hQ q hq).1.coprime_iff_not_dvd.mpr (avoid i hi q hq)).symm
  have vo : V.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((Nat.coprime_two_left.mpr (odd i hi)).symm.pow_right _)
  have vg : V ∣ G := (prod_dvd_prod_of_dvd D X fun i hi =>
    (dvd_mul_left (D i) (2^(t i))).mul_right _ |>.trans (dvd_of_eq (he i hi).symm)).trans all
  change V ∣ S*K*(∏p∈Q,(p+1)) at vg
  rw [E] at vg
  exact ⟨T,D,t,vo.dvd_of_dvd_mul_left (vc.dvd_of_dvd_mul_right vg),dis,
    fun i hi => ⟨sub i hi,odd i hi,he i hi⟩⟩

end BinaryAllocation

/-! A bound on all completions of an ascending ordinary-prime forest.
The path and Mersenne bounds derive from the merged Graham reductions
and from the proof in PR 68645. -/
namespace ForestCertificate
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def gain (T : Finset ℕ) : ℚ := ∏q∈T, (1+1/(q:ℚ))
def weight (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

structure Tail (Q : Finset ℕ) (D n : ℕ) : Prop where
  primes : ∀q∈Q, q.Prime ∧ q≠2 ∧ n<q ∧ ¬q∣D
  supply : ∃k : ℕ, (∏q∈Q,(q+1)) ∣ 2^k*D*(∏q∈Q,q)

private theorem count_of_charges (L : Finset ℕ) (g : ℕ→ℕ)
    (pr : ∀q∈L,(g q).Prime) {D : ℕ} (nz : D≠0) (dv : (∏q∈L,g q)∣D) :
    L.card ≤ ArithmeticFunction.cardFactors D := by
  classical
  have count (F : Finset ℕ) (hF : F⊆L) :
      ArithmeticFunction.cardFactors (∏q∈F,g q)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert x F hx ih =>
      have sub : F⊆L := fun j hj => hF (mem_insert_of_mem hj)
      rw [prod_insert hx, ArithmeticFunction.cardFactors_mul (pr x (hF (mem_insert_self ..))).ne_zero
         (prod_pos (fun q hq => (pr q (sub hq)).pos)).ne',
         ArithmeticFunction.cardFactors_apply_prime (pr x (hF (mem_insert_self ..))),
         ih sub, card_insert_of_notMem hx]
      omega
  obtain ⟨w,hw⟩ := dv
  have w0 : w≠0 := fun h => nz (by simp [hw,h])
  have cap := ArithmeticFunction.cardFactors_mul (prod_pos (fun q hq => (pr q hq).pos)).ne' w0
  rw [← hw,count L Subset.rfl] at cap
  omega

theorem upper {Q : Finset ℕ} {D n b : ℕ} (tail : Tail Q D n) (nz : D≠0)
    (odd : Odd b) (big : 3≤b) (cut : 2^b≤n) :
    gain Q ≤ (4*(2:ℚ)^b/(4*(2:ℚ)^b-3)) * weight n ^ ArithmeticFunction.cardFactors D := by
  classical
  obtain ⟨k,w,hw⟩ := tail.supply
  have E : 1*w*(∏q∈Q,(q+1))=2^k*D*(∏q∈Q,q) := by rw [hw]; ring
  have hp (q : ℕ) (hq : q∈Q) := And.intro (tail.primes q hq).1 (tail.primes q hq).2.1
  have ker (q : ℕ) (p : q.Prime) (h : q∣D) : q∈D.primeFactors := Nat.mem_primeFactors.mpr ⟨p,h,nz⟩
  obtain ⟨_,_,uni,_⟩ := X2Forest.Generic.facts hp ker E
  have unique (q : ℕ) (h : q∈Q) := uni q (hp q h).1 (hp q h).2
      (fun m => (tail.primes q h).2.2.2 (Nat.dvd_of_mem_primeFactors m))
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := Q.filter fun q => g q ∉ Q
  let M := L.filter fun q => g q = 1
  let R := L \ M
  have Ma : M⊆L := filter_subset .. 
  have La : L⊆Q := filter_subset ..
  have Ra : R⊆L := sdiff_subset
  have pr (q : ℕ) (h : q∈R) : (g q).Prime ∧ g q≠2 := by
    have non : g q≠1 := fun eq => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨Ra h,eq⟩)
    exact ⟨((hg q).2.2.1 non).1,((hg q).2.2.1 non).2.1⟩
  have path : gain Q ≤ ∏q∈L,weight q := path_bound g weight Q.card Q rfl
    (fun q h => (hp q h).1.pos)
    (fun q h hc => by
      have := two_mul_le (hp _ hc).1 (hp _ hc).2 (hp _ h).1 (hp _ h).2 (hg q).1
      have := (hp _ hc).1.two_le
      omega)
    (fun q h r hr hc he => unique _ hc q h r hr (hg q).1 (he ▸ (hg r).1))
    (fun q h => one_add_le_B (hp _ h).1.two_le)
    (fun q h hc => B_step (hp _ hc).1.two_le
      (two_mul_le (hp _ hc).1 (hp _ hc).2 (hp _ h).1 (hp _ h).2 (hg q).1))
  have mers := X2ForestTail.leaf_bound odd big M (fun q h => by
    have hq := La (Ma h)
    refine ⟨(hp q hq).1,lt_of_le_of_lt cut (tail.primes q hq).2.2.1,
      two_pow_of_no_odd_prime ?_⟩
    intro c hc n2 dv
    exact notMem_empty c ((hg q).2.1 (mem_filter.mp h).2 c hc n2 dv))
  let V := ∏q∈R,g q
  have cp : V.Coprime (∏q∈Q,q) := Nat.Coprime.prod_left fun p h =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (pr p h).1 (hp q hq).1).mpr
      (fun eq => (mem_filter.mp (Ra h)).2 (eq ▸ hq))
  have c2 : V.Coprime (2^k) := (Nat.Coprime.prod_left fun p h =>
    (Nat.coprime_primes (pr p h).1 Nat.prime_two).mpr (pr p h).2).pow_right _
  have vd : V∣D := by
    exact c2.dvd_of_dvd_mul_left (cp.dvd_of_dvd_mul_right (by
      apply dvd_trans (prod_dvd_prod_of_dvd g (fun q : ℕ => q+1) (fun q (_ : q∈R) => (hg q).1))
      exact (prod_dvd_prod_of_subset _ Q _ (Ra.trans La)).trans ⟨w,hw⟩))
  have cap := count_of_charges R g (fun q h => (pr q h).1) nz vd
  have n2 : 2≤n := le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0<2) big : 2^3≤2^b) cut |> le_trans (by decide : 2≤2^3)
  have w1 : 1≤weight n := (show (1:ℚ)≤1+1/(n:ℚ) by exact le_add_of_nonneg_right (by positivity)).trans (one_add_le_B n2)
  have bound : (∏q∈R,weight q) ≤weight n^ArithmeticFunction.cardFactors D := calc
    _ ≤ ∏_q∈R,weight n := Finset.prod_le_prod (fun q h => by
      exact le_trans (by positivity : (0:ℚ)≤1+1/(q:ℚ)) (one_add_le_B (hp q (La (Ra h))).1.two_le))
      (fun q h => B_anti n2 (tail.primes q (La (Ra h))).2.2.1.le)
    _ = _ := prod_const _
    _ ≤ _ := pow_le_pow_right₀ w1 cap
  rw [← prod_sdiff (f:=weight) Ma, mul_comm] at path
  exact path.trans (mul_le_mul mers bound (Finset.prod_nonneg (fun q h =>
    le_trans (by positivity : (0:ℚ)≤1+1/(q:ℚ)) (one_add_le_B (hp q (La (Ra h))).1.two_le)))
    (by have z : (1:ℚ)≤2^b := one_le_pow₀ (by norm_num); exact div_nonneg (by positivity) (by linarith)))

end ForestCertificate

/-! Sound branching rules for interval certificates on ordinary prime forests. -/

namespace ForestCertificate
open Finset

def veto : List ℕ := [2,3,5,7,11,13,19,23,137,547]
def parts : List ℕ → List ℕ
  | [] => [1]
  | p::S => parts S ++ (parts S).map (p*·)

theorem parts_complete (S : List ℕ) (prime : ∀p∈S, Nat.Prime p) {d : ℕ}
    (dv : d∣S.prod) : d∈parts S := by
  induction S generalizing d with
  | nil => simpa [parts] using Nat.dvd_one.mp dv
  | cons p S ih =>
    have pp := prime p (by simp)
    have ps (x) (h : x∈S) := prime x (by simp [h])
    change d∣p*S.prod at dv
    simp only [parts, List.mem_append, List.mem_map]
    by_cases h : p∣d
    · obtain ⟨k,rfl⟩ := h
      exact Or.inr ⟨k, ih ps (Nat.dvd_of_mul_dvd_mul_left pp.pos dv), rfl⟩
    · exact Or.inl (ih ps ((pp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left dv))

private theorem length_charge (S : List ℕ) (pr : ∀p∈S, Nat.Prime p) :
    S.prod≠0 ∧ ArithmeticFunction.cardFactors S.prod=S.length := by
  induction S with
  | nil => simp
  | cons p S ih =>
    have pp := pr p (by simp)
    obtain ⟨nz,eq⟩ := ih (fun x hx => pr x (by simp [hx]))
    simp [Nat.mul_ne_zero pp.ne_zero nz, ArithmeticFunction.cardFactors_mul pp.ne_zero nz,
      ArithmeticFunction.cardFactors_apply_prime pp, eq, Nat.add_comm]

structure Witness (slots : List ℕ) (n : ℕ) (v low high : ℚ) where
  Q : Finset ℕ
  tail : Tail Q slots.prod n
  prime : ∀p∈slots, Nat.Prime p
  allow : ∀p∈Q, p∉veto
  pos : 0≤v
  lower : low ≤ v*gain Q
  upper : v*gain Q ≤ high

theorem min_data {S : List ℕ} {n m b E : ℕ} {v low high : ℚ} (w : Witness S n v low high)
    (bo : Odd b) (bb : 3≤b) (bc : 2^b ≤ m) (el : m+1 < 2^E)
    (gap : v*((4*(2:ℚ)^b/(4*(2:ℚ)^b-3))*weight m ^ S.length)<low) :
    ∃ q ∈ w.Q, (∀r∈w.Q, q≤r) ∧ n<q ∧ q ≤ m ∧
      ∃ d∈parts S, ∃ e < E, q+1=2^e*d ∧ Odd d ∧
        v*(1+1/(q:ℚ))≤high := by
  classical
  have hit : ∃q∈w.Q, q ≤ m := by
    by_contra! large
    have tail : Tail w.Q S.prod m := ⟨fun q h => ⟨(w.tail.primes q h).1,
      (w.tail.primes q h).2.1,large q h,(w.tail.primes q h).2.2.2⟩,w.tail.supply⟩
    obtain ⟨nz,len⟩ := length_charge S w.prime
    have bound := ForestCertificate.upper tail nz bo bb bc
    rw [len] at bound
    exact (not_lt_of_ge (w.lower.trans (mul_le_mul_of_nonneg_left bound w.pos))) gap
  obtain ⟨x,hx,small⟩ := hit
  let q := w.Q.min' ⟨x,hx⟩
  have hq : q∈w.Q := min'_mem ..
  have mn (r : ℕ) (hr : r∈w.Q) : q≤r := w.Q.min'_le r hr 
  have qm := (mn x hx).trans small
  obtain ⟨pr,ne,cut,off⟩ := w.tail.primes q hq
  obtain ⟨e,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  have even : Even (q+1) := by simpa [Nat.even_add_one] using pr.odd_of_ne_two ne
  have ep : e≠0 := by rintro rfl; simp at eq; exact (Nat.not_even_iff_odd.mpr odd) (eq ▸ even)
  have dsmall : d<q := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e by omega)
    have := Nat.mul_le_mul_right d h
    have := pr.two_le
    simp only [pow_one] at *
    omega
  have de : d∣q+1 := by change d ∣ q.succ; rw [eq]; exact dvd_mul_left .. 
  obtain ⟨k,hk⟩ := w.tail.supply
  have dvd := de.trans ((dvd_prod_of_mem (fun q : ℕ => q+1) hq).trans hk)
  have cpr : d.Coprime (∏r∈w.Q,r) := Nat.Coprime.prod_right fun r hr =>
    (Nat.coprime_of_lt_prime odd.pos.ne' (dsmall.trans_le (mn r hr)) (w.tail.primes r hr).1).symm
  have ds := (odd.coprime_two_right.pow_right k).dvd_of_dvd_mul_left (cpr.dvd_of_dvd_mul_right dvd)
  have pe : 2^e ≤q+1 := Nat.le_of_dvd (by omega) (by change 2^e ∣ q.succ; rw [eq]; exact dvd_mul_right ..)
  have eE : e<E := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^e<2^E)
  have prodRest : 1≤gain (w.Q.erase q) := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have eqGain : (1+1/(q:ℚ))*gain (w.Q.erase q)=gain w.Q := mul_prod_erase w.Q (fun r : ℕ => 1+1/(r:ℚ)) hq
  have one : 1+1/(q:ℚ) ≤ gain w.Q := by rw [←eqGain]; exact le_mul_of_one_le_right (by positivity) prodRest
  exact ⟨q,hq,mn,cut,qm,d,parts_complete S w.prime ds,e,eE,eq,odd,
    (mul_le_mul_of_nonneg_left one w.pos).trans w.upper⟩

theorem advance {S S' : List ℕ} {q n d f u : ℕ} {v v' low high : ℚ}
    (w : Witness S n v low high) (hq : q∈w.Q) (mn : ∀r∈w.Q,q≤r)
    (orig : S.prod=d*f) (dest : S'.prod=f*q) (shift : d∣q+1) (nz : d≠0)
    (primes : ∀x∈S', x=q ∨ x∈S) (scale : v'=v*(1+1/(q:ℚ))) (cut : u=q) :
    (Witness S' u v' low high → False) → False := by
  intro next
  classical
  subst u; subst v'
  obtain ⟨k,hk⟩ := w.tail.supply
  let R := w.Q.erase q
  have left := mul_prod_erase w.Q (fun r : ℕ => r+1) hq
  have right := mul_prod_erase w.Q (fun r : ℕ => r) hq
  have supply : (∏r∈R,(r+1)) ∣ 2^k*S'.prod*(∏r∈R,r) := by
    have div := (mul_dvd_mul shift (dvd_refl (∏r∈R,(r+1)))).trans ((dvd_of_eq left).trans hk)
    rw [orig,←right] at div
    rw [dest]
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero nz)
    change d*(∏r∈R,(r+1)) ∣ 2^k*(d*f)*(q*(∏r∈R,r)) at div
    convert div using 1 <;> ring
  apply next
  refine ⟨R,⟨?_,⟨k,supply⟩⟩,?_,fun p h => w.allow p (mem_of_mem_erase h),
    mul_nonneg w.pos (by positivity),?_,?_⟩
  · intro r hr
    have h := mem_of_mem_erase hr
    have ne := (mem_erase.mp hr).1
    obtain ⟨pr,n2,_,off⟩ := w.tail.primes r h
    refine ⟨pr,n2,lt_of_le_of_ne (mn r h) ne.symm,?_⟩
    rw [dest,pr.dvd_mul]
    exact fun alt => alt.elim (fun df => off (df.trans (orig ▸ dvd_mul_left ..)))
      (fun dq => ne ((Nat.prime_dvd_prime_iff_eq pr (w.tail.primes q hq).1).mp dq))
  · intro x h
    exact (primes x h).elim (fun eq => eq ▸ (w.tail.primes q hq).1) (w.prime x)
  all_goals rw [mul_assoc,show (1+1/(q:ℚ))*gain R=gain w.Q from mul_prod_erase w.Q (fun r : ℕ => 1+1/(r:ℚ)) hq]
  · exact w.lower
  · exact w.upper

end ForestCertificate


/-! Finite coverage certificate for the least remaining prime. -/
namespace ForestCertificate

private inductive Cert | N (m : ℕ) (ch : List (ℕ × Cert))

private abbrev L (m : ℕ) : Cert := .N m []

private def blen : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m = 0 then 0 else 1 + blen k (m / 2)

private def oddPart : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => if x % 2 = 0 then oddPart k (x / 2) else x

private theorem oddPart_dvd : ∀ k x, oddPart k x ∣ x
  | 0, _ => dvd_refl _
  | k + 1, x => by
    unfold oddPart; split
    · next h => exact (oddPart_dvd k (x / 2)).trans ⟨2, by omega⟩
    · exact dvd_refl _

private def removeDiv : List ℕ → ℕ → List ℕ × ℕ
  | [], d => ([], d)
  | p :: S, d =>
    if d % p = 0 then removeDiv S (d / p)
    else let r := removeDiv S d; (p :: r.1, r.2)

private theorem removeDiv_spec : ∀ S d,
    (removeDiv S d).2 = 1 → S.prod = d * (removeDiv S d).1.prod ∧ ∀ x ∈ (removeDiv S d).1, x ∈ S
  | [], d, h => by simp [removeDiv] at h ⊢; exact h.symm
  | p :: S, d, h => by
    unfold removeDiv at h ⊢
    split at h
    · next hd =>
      simp only [hd, ↓reduceIte]
      have ⟨hp, hmem⟩ := removeDiv_spec S (d / p) h
      refine ⟨?_, fun x hx => List.mem_cons_of_mem p (hmem x hx)⟩
      rw [List.prod_cons, hp, ← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
    · next hd =>
      simp only [hd, ↓reduceIte]
      have ⟨hp, hmem⟩ := removeDiv_spec S d h
      refine ⟨?_, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (hmem x hx)⟩
      rw [List.prod_cons, List.prod_cons, hp]; ring

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 61, 67, 71, 79, 89, 103, 139, 151, 157, 181, 191, 197, 227, 229, 233, 241, 379, 383, 389, 421, 761, 1289, 1531, 1873, 1889, 2707, 6563]
private def primP : ℕ := 18995962268151180785320828032067590042815102659689876126647048978638895274081574880910

private def isComp (q : ℕ) : Bool :=
  (2 < q && q % 2 == 0) || (3 < q && q % 3 == 0) || (5 < q && q % 5 == 0) ||
  let g := Nat.gcd q primP
  (1 < g && g < q) || smallPrimes.any (fun f => 1 < f && f < q && q % f == 0)

private theorem isComp_not_prime {q : ℕ} (hq : q.Prime) (hc : isComp q = true) : False := by
  unfold isComp at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hc
  rcases hc with (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨f, _, ⟨h1, h2⟩, h3⟩))
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
  · rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left q primP) with h | h <;> omega
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

private def checkCand (n m vn vd hiN loD : ℕ) (ch : List (ℕ × Cert)) (q : ℕ) : Bool :=
  q ≤ n || m < q || veto.contains q || ch.any (fun p => p.1 == q) ||
  hiN * vd * q < vn * (q + 1) * loD || isComp q

private def checkPow (n m vn vd hiN loD : ℕ) (ch : List (ℕ × Cert)) : ℕ → ℕ → Bool
  | 0, _ => true
  | e + 1, x =>
    if m + 1 < x then true
    else checkCand n m vn vd hiN loD ch (x - 1) && checkPow n m vn vd hiN loD ch e (2 * x)

private theorem checkPow_spec {n m vn vd hiN loD : ℕ} {ch : List (ℕ × Cert)} :
    ∀ E x, checkPow n m vn vd hiN loD ch E x = true →
      ∀ e < E, m < 2 ^ e * x - 1 ∨ checkCand n m vn vd hiN loD ch (2 ^ e * x - 1) = true
  | 0, _, _, _, he => (Nat.not_lt_zero _ he).elim
  | E + 1, x, h, e, he => by
    unfold checkPow at h
    split at h
    · next hmx =>
      left
      have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have h2 : x ≤ 2 ^ e * x := Nat.le_mul_of_pos_left x (by omega)
      omega
    · simp only [Bool.and_eq_true] at h
      cases e with
      | zero => right; simpa using h.1
      | succ e' =>
        have ih := checkPow_spec E (2 * x) h.2 e' (by omega)
        simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm 2 x] using ih

private theorem gap_of_nat {vn vd b m len loN loD : ℕ}
    (hvd : 0 < vd) (hloD : 0 < loD) (hb : 3 ≤ b) (hm : 2 ^ b ≤ m)
    (h : vn * (4 * 2 ^ b) * (m + 1) ^ len * loD < loN * vd * (4 * 2 ^ b - 3) * (m - 1) ^ len) :
    ((vn : ℚ) / vd) * ((4 * (2 : ℚ) ^ b / (4 * (2 : ℚ) ^ b - 3)) * weight m ^ len) < (loN : ℚ) / loD := by
  have h8 : 8 ≤ 2 ^ b := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hb)
  have hm2 : 2 ≤ m := by omega
  have hq : ((vn : ℚ) * (4 * (2 : ℚ) ^ b) * ((m : ℚ) + 1) ^ len * loD) <
      (loN : ℚ) * vd * (4 * (2 : ℚ) ^ b - 3) * ((m : ℚ) - 1) ^ len := by
    have hc : ((4 * 2 ^ b - 3 : ℕ) : ℚ) = 4 * (2 : ℚ) ^ b - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hcm : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h' : ((vn * (4 * 2 ^ b) * (m + 1) ^ len * loD : ℕ) : ℚ) <
        ((loN * vd * (4 * 2 ^ b - 3) * (m - 1) ^ len : ℕ) : ℚ) := by exact_mod_cast h
    push_cast [hc, hcm] at h'
    exact h'
  have hd1 : (0 : ℚ) < vd := by exact_mod_cast hvd
  have hd2 : (0 : ℚ) < loD := by exact_mod_cast hloD
  have hd3 : (0 : ℚ) < 4 * (2 : ℚ) ^ b - 3 := by
    have : (8 : ℚ) ≤ (2 : ℚ) ^ b := by exact_mod_cast h8
    linarith
  have hm2q : (2 : ℚ) ≤ m := by exact_mod_cast hm2
  have hd4 : (0 : ℚ) < ((m : ℚ) - 1) ^ len := pow_pos (by linarith) _
  unfold weight
  rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) hd2]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hq

private theorem hi_of_nat {vn vd q hiN loD : ℕ} (hvd : 0 < vd) (hloD : 0 < loD) (hq : 0 < q)
    (h : hiN * vd * q < vn * (q + 1) * loD) :
    (hiN : ℚ) / loD < ((vn : ℚ) / vd) * (1 + 1 / (q : ℚ)) := by
  have h' : (hiN : ℚ) * vd * q < (vn : ℚ) * ((q : ℚ) + 1) * loD := by exact_mod_cast h
  have hd1 : (0 : ℚ) < vd := by exact_mod_cast hvd
  have hd2 : (0 : ℚ) < loD := by exact_mod_cast hloD
  have hd3 : (0 : ℚ) < q := by exact_mod_cast hq
  rw [show (1 : ℚ) + 1 / (q : ℚ) = ((q : ℚ) + 1) / q by field_simp]
  rw [div_mul_div_comm, div_lt_div_iff₀ hd2 (by positivity)]
  linarith

private theorem scale_of_nat {vn vd q : ℕ} (hvd : 0 < vd) (hq : 0 < q) :
    let num := vn * (q + 1)
    let den := vd * q
    let g := Nat.gcd num den
    ((num / g : ℕ) : ℚ) / ((den / g : ℕ) : ℚ) = ((vn : ℚ) / vd) * (1 + 1 / (q : ℚ)) := by
  intro num den g
  have hden : 0 < den := Nat.mul_pos hvd hq
  have hg : 0 < g := Nat.gcd_pos_of_pos_right num hden
  have hdn : g ∣ num := Nat.gcd_dvd_left num den
  have hdd : g ∣ den := Nat.gcd_dvd_right num den
  have hnum_eq : ((num / g : ℕ) : ℚ) * (g : ℚ) = (num : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdn
  have hden_eq : ((den / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdd
  have hgq : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hdgq : ((den / g : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hden hdd) hg).ne'
  have hvdq : (vd : ℚ) ≠ 0 := by exact_mod_cast hvd.ne'
  have hqq : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show (1 : ℚ) + 1 / (q : ℚ) = ((q : ℚ) + 1) / q by field_simp]
  rw [div_mul_div_comm, div_eq_div_iff hdgq (mul_ne_zero hvdq hqq)]
  apply mul_right_cancel₀ hgq
  calc ((num / g : ℕ) : ℚ) * ((vd : ℚ) * q) * g
      = (((num / g : ℕ) : ℚ) * g) * ((vd : ℚ) * q) := by ring
    _ = (num : ℚ) * (den : ℚ) := by rw [hnum_eq]; dsimp [den]; push_cast; ring
    _ = (vn : ℚ) * ((q : ℚ) + 1) * (((den / g : ℕ) : ℚ) * g) := by
        rw [hden_eq]; dsimp [num]; push_cast; ring
    _ = (vn : ℚ) * ((q : ℚ) + 1) * ((den / g : ℕ) : ℚ) * g := by ring

private def loD : ℕ := 1208925819614629174706176

private def check : ℕ → Cert → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, .N m ch, S, n, vn, vd, loN, hiN =>
    let E := blen 30 (m + 1)
    let b0 := blen 30 m - 1
    let b := if b0 % 2 = 1 then b0 else b0 - 1
    (3 ≤ b) && (b % 2 == 1) && (2 ^ b ≤ m) && (m + 1 < 2 ^ E) &&
    (vn * (4 * 2 ^ b) * (m + 1) ^ S.length * loD < loN * vd * (4 * 2 ^ b - 3) * (m - 1) ^ S.length) &&
    (parts S).all (fun d => checkPow n m vn vd hiN loD ch E d) &&
    ch.all fun p =>
      let q := p.1
      let d := oddPart 30 (q + 1)
      let r := removeDiv S d
      (0 < q) && (0 < d) && (r.2 == 1) &&
      let num := vn * (q + 1)
      let den := vd * q
      let g := Nat.gcd num den
      check fuel p.2 (q :: r.1) q (num / g) (den / g) loN hiN

private theorem check_sound : ∀ fuel c S n vn vd loN hiN,
    0 < vd →
    check fuel c S n vn vd loN hiN = true →
    Witness S n ((vn : ℚ) / vd) ((loN : ℚ) / loD) ((hiN : ℚ) / loD) → False
  | 0, _, _, _, _, _, _, _, _, h, _ => Bool.noConfusion h
  | fuel + 1, .N m ch, S, n, vn, vd, loN, hiN, hvd, h, w => by
    unfold check at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hb3, hbodd⟩, hbm⟩, hmE⟩, hgap⟩, hcov⟩, hch⟩ := h
    have hbo : Odd (if (blen 30 m - 1) % 2 = 1 then blen 30 m - 1 else blen 30 m - 1 - 1) :=
      Nat.odd_iff.mpr hbodd
    obtain ⟨q, hq, mn, nq, qm, d, dm, e, eb, eq, _, lim⟩ :=
      min_data w hbo hb3 hbm hmE (gap_of_nat hvd (by decide : 0 < loD) hb3 hbm hgap)
    have hpow := checkPow_spec _ d (List.all_eq_true.mp hcov d dm) e eb
    rw [← eq, Nat.add_sub_cancel] at hpow
    rcases hpow with hgt | hcand
    · omega
    · unfold checkCand at hcand
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hcand
      rcases hcand with (((((h1 | h2) | h3) | ⟨⟨q', c'⟩, hmem, hqq'⟩) | h4) | h5)
      · omega
      · omega
      · exact w.allow q hq h3
      · dsimp only at hqq'; subst q'
        have hp := List.all_eq_true.mp hch (q, c') hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
        obtain ⟨⟨⟨hq0, hd0⟩, hr1⟩, hrec⟩ := hp
        obtain ⟨hprod, hsub⟩ := removeDiv_spec S _ hr1
        exact advance (S' := q :: (removeDiv S (oddPart 30 (q + 1))).1)
          (d := oddPart 30 (q + 1)) (f := (removeDiv S (oddPart 30 (q + 1))).1.prod)
          w hq mn hprod (by simp [Nat.mul_comm]) (oddPart_dvd 30 (q + 1)) (by omega)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr (hsub x hx))
          (scale_of_nat hvd hq0) rfl
          (check_sound fuel c' _ q _ _ loN hiN
            (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hvd hq0) (Nat.gcd_dvd_right _ _))
              (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hvd hq0)))
            hrec)
      · exact not_lt_of_ge lim (hi_of_nat hvd (by decide : 0 < loD) (w.tail.primes q hq).1.pos h4)
      · exact isComp_not_prime (w.tail.primes q hq).1 h5

end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev ElevenLow : ℚ := (1246704751477586336415743/1208925819614629174706176:ℚ)
private abbrev ElevenHigh : ℚ := (1246704751477586336415745/1208925819614629174706176:ℚ)
private def certEleven : Cert := .N 143 [(127,L 255),(43,L 703)]
theorem gapEleven (w : Witness [11] 3 1 ElevenLow ElevenHigh) : False :=
  check_sound 14 certEleven [11] 3 1 1 1246704751477586336415743 1246704751477586336415745 (by decide) (by decide +kernel) (by simpa [ElevenLow, ElevenHigh, loD] using w)
end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev OneSeventyOneLow : ℚ := (1211287002856063997313023/1208925819614629174706176:ℚ)
private abbrev OneSeventyOneHigh : ℚ := (1211287002856063997313025/1208925819614629174706176:ℚ)
private def certOneSeventyOne : Cert := .N 4607 [(1151,.N 9215 [(8191,.N 16383 [(16381,L 16381)]),(4603,.N 9207 [(8191,.N 16383 [(16381,L 16381)])])]),(607,.N 38911 [(8191,.N 65535 [(19423,.N 77695 [(73727,L 73727)]),(58271,L 58271),(21851,L 43703),(16381,.N 131055 [(73727,L 73727),(19423,.N 155391 [(131071,.N 262143 [(155383,.N 310767 [(294911,L 294911)])]),(73727,.N 147455 [(131071,.N 262143 [(155383,L 310767)])]),(155383,L 155383),(116537,.N 233075 [(131071,L 262143)])]),(58271,L 116543),(21851,.N 87407 [(87403,.N 174807 [(131071,L 262143)])]),(87407,L 87407)])]),(6143,.N 98303 [(8191,.N 1048575 [(131071,.N 1048575 [(524287,.N 2097151 [(786431,.N 1572863 [(1572607,L 3145215),(1048447,.N 2096895 [(1572607,.N 3145215 [(2096893,L 2096893)]),(1048573,.N 2097147 [(1572607,.N 3145215 [(2096893,L 4193787)]),(2096893,L 4193787)]),(2096893,L 2096893)]),(1048573,.N 2097147 [(1572607,L 3145215)])]),(1864703,L 1864703),(1572607,L 1572607),(1048447,.N 2096895 [(1864703,L 1864703),(1572607,L 1572607),(1048573,.N 2097147 [(1864703,L 1864703),(1572607,.N 3145215 [(1864703,L 1864703),(2096893,L 2096893)]),(2096893,L 2096893)]),(2096893,L 2096893)]),(1048573,.N 2097147 [(1864703,L 1864703),(1572607,L 1572607)])]),(786431,.N 1572863 [(1572607,L 1572607),(1048447,.N 2096895 [(1572607,L 1572607),(2096893,L 2096893)])]),(262111,.N 2096895 [(524287,.N 4194303 [(786431,.N 3145727 [(1572607,L 3145215),(1048573,.N 4194295 [(1572607,.N 6290431 [(4194271,L 4194271)]),(4194271,L 4194271)])]),(1864703,L 3729407),(1572607,.N 3145215 [(1864703,L 3729407)]),(2358911,L 2358911),(4194271,L 4194271),(1048573,.N 4194295 [(1864703,L 3729407),(1572607,.N 3145215 [(1864703,L 3729407)]),(2358911,L 2358911),(4194271,L 4194271)]),(3145721,L 3145721)]),(786431,.N 3145727 [(1572607,L 3145215)]),(1864703,L 1864703),(1572607,L 1572607),(524221,.N 2096887 [(524287,.N 4194303 [(786431,.N 6291455 [(1572607,.N 6290431 [(4194271,L 8388543)]),(4194271,L 4194271),(1048573,.N 8388591 [(1572607,.N 12580863 [(4194271,L 8388543)]),(4194271,L 8388543)])]),(1864703,L 3729407),(1572607,.N 3145215 [(1864703,L 3729407)]),(2358911,.N 4717823 [(4194271,L 4194271)]),(4194271,L 4194271),(1048573,.N 4194295 [(1864703,L 3729407),(1572607,.N 6290431 [(1864703,.N 7458815 [(4194271,L 8388543)]),(4194271,.N 8388543 [(6291437,L 6291437)])]),(2358911,.N 4717823 [(4194271,L 4194271)]),(4194271,L 4194271)]),(3145721,L 3145721)]),(786431,.N 3145727 [(1572607,L 3145215)]),(1864703,L 1864703),(1572607,.N 3145215 [(1864703,L 1864703)])])]),(1048447,L 1048447),(196583,.N 1572671 [(524287,.N 4194303 [(1572607,L 3145215),(4194271,L 4194271),(3145327,L 3145327),(1048573,.N 4194295 [(1572607,L 3145215),(4194271,L 4194271),(3145327,L 3145327)])]),(1572607,L 1572607)])]),(524287,.N 1048575 [(786431,L 786431),(1048447,L 1048447),(1048573,L 1048573)]),(786431,L 786431),(58271,.N 3729407 [(524287,.N 16777215 [(1572607,.N 25161727 [(16777183,L 33554367)]),(1048447,.N 67100671 [(25161727,L 50323455),(16777183,.N 67108735 [(25161727,L 100646911)])]),(1048573,.N 67108735 [(25161727,L 50323455)]),(16777183,L 16777183)]),(1572607,L 3145215),(1048447,.N 4193791 [(1572607,.N 6290431 [(2096893,L 16775151)]),(2096893,L 8387575)])]),(262111,.N 1048447 [(524287,.N 1048575 [(786431,.N 1572863 [(1572607,L 1572607),(1048573,L 1048573)]),(1048573,L 1048573)]),(786431,L 786431),(524221,.N 1048443 [(524287,.N 1048575 [(786431,.N 1572863 [(1572607,L 1572607),(1048573,.N 2097147 [(1572607,L 1572607)])]),(1048573,L 1048573)]),(786431,L 786431)])]),(1048447,L 1048447),(196583,.N 786335 [(524287,.N 1048575 [(1048573,L 1048573)])])]),(19423,.N 155391 [(131071,.N 262143 [(155383,L 155383)]),(24571,.N 196575 [(131071,.N 262143 [(155383,L 310767)]),(155383,L 310767),(116537,.N 233075 [(131071,L 262143)])]),(36857,.N 147431 [(131071,.N 262143 [(155383,L 155383)])]),(155383,L 155383),(116537,L 116537)]),(7283,.N 1864703 [(524287,.N 4194303 [(1572607,L 3145215),(1048573,.N 4194295 [(1572607,L 6290431)])]),(1572607,L 1572607)]),(58271,L 58271),(24571,.N 98287 [(58271,L 116543)]),(36857,L 73715)]),(19423,L 38847),(7283,.N 58271 [(8191,.N 262143 [(131071,.N 262143 [(262111,.N 524223 [(524221,L 524221)]),(196583,L 393167)]),(29131,.N 932223 [(131071,.N 4194303 [(524287,.N 8388607 [(786431,.N 25165823 [(4194271,.N 67108351 [(16777183,.N 67108735 [(33554167,L 67108335)]),(33554167,L 67108335)]),(16777183,L 33554367)]),(1048447,.N 16775167 [(4194271,.N 16777087 [(6290681,.N 25162727 [(16777183,.N 33554367 [(33554167,L 33554167)])])]),(3145721,.N 25165775 [(4194271,.N 33554175 [(33554167,L 33554167)])]),(2096893,.N 33550303 [(4194271,.N 67108351 [(16777183,.N 134217471 [(33554167,.N 134216671 [(100663097,L 100663097)]),(100663097,L 100663097)]),(12581357,.N 100650863 [(16777183,.N 134217471 [(33554167,L 268433343)]),(33554167,L 134216671)]),(33554167,L 67108335)]),(16777183,L 33554367),(3145721,.N 100663103 [(67108351,L 134216703)]),(12581357,.N 50325431 [(16777183,.N 67108735 [(67108351,L 67108351)])])]),(6290681,L 12581363)]),(4194271,L 8388543),(1048573,.N 16777183 [(4194271,.N 16777087 [(6291437,L 25165751)]),(6291437,L 12582875)]),(3145721,.N 12582887 [(4194271,L 8388543)])]),(786431,.N 6291455 [(1048447,.N 8387583 [(4194271,L 8388543),(2096893,.N 16775151 [(4194271,L 16777087)])]),(4194271,L 4194271)]),(1048447,.N 4193791 [(2096893,L 4193787)]),(4194271,L 4194271)]),(524287,.N 1048575 [(786431,.N 1572863 [(1048447,.N 2096895 [(1048573,.N 2097147 [(2096893,L 2096893)]),(2096893,L 2096893)]),(1048573,L 2097147)]),(1048447,.N 2096895 [(1048573,.N 2097147 [(2096893,L 2096893)]),(2096893,L 2096893)]),(1048573,L 2097147)]),(786431,L 786431),(262111,.N 1048447 [(524287,.N 2097151 [(786431,.N 3145727 [(1048573,L 4194295)]),(1048573,L 4194295)]),(786431,L 1572863),(524221,.N 2096887 [(524287,.N 4194303 [(786431,.N 6291455 [(1048573,L 8388591)]),(1048573,L 4194295),(3145721,L 3145721)]),(786431,L 3145727)])]),(196583,.N 1572671 [(524287,.N 2097151 [(1048573,.N 4194295 [(3145327,L 3145327)])])])]),(262111,L 262111),(196583,L 196583)]),(29131,L 58263)]),(21851,L 21851)]),(911,.N 14591 [(8191,.N 16383 [(16381,L 16381)]),(6143,.N 12287 [(8191,.N 16383 [(16381,L 16381)])]),(3643,.N 14575 [(8191,.N 32767 [(16381,L 32763)]),(6143,.N 24575 [(8191,.N 32767 [(24571,L 49143),(16381,.N 65527 [(24571,L 49143)])]),(24571,L 24571)])])]),(1823,.N 7295 [(6143,L 6143)]),(683,.N 10943 [(8191,.N 16383 [(16381,L 32763)]),(2731,L 43711)]),(1367,L 2735)]
theorem gapOneSeventyOne (w : Witness [3,3,19] 3 1 OneSeventyOneLow OneSeventyOneHigh) : False :=
  check_sound 14 certOneSeventyOne [3,3,19] 3 1 1 1211287002856063997313023 1211287002856063997313025 (by decide) (by decide +kernel) (by simpa [OneSeventyOneLow, OneSeventyOneHigh, loD] using w)
end ForestCertificate

/-! Exact interval exclusion for the ordinary-prime components of PR 68568. -/
namespace ForestCertificate
private abbrev ThirtyThreeLow : ℚ := (1246704751477586336415743/1208925819614629174706176:ℚ)
private abbrev ThirtyThreeHigh : ℚ := (1246704751477586336415745/1208925819614629174706176:ℚ)
private def certThirtyThree : Cert := .N 287 [(127,.N 511 [(191,L 767),(383,L 767),(131,.N 527 [(523,L 523)]),(263,L 527)]),(47,.N 767 [(127,.N 4095 [(751,.N 24063 [(8191,.N 32767 [(16381,L 32763)]),(6007,.N 24031 [(8191,.N 65535 [(16381,L 65527)])])]),(1033,.N 8271 [(8191,.N 16383 [(8263,.N 16527 [(16381,L 16381)]),(16381,L 16381)]),(8263,L 8263)])]),(751,L 751)]),(191,L 383),(43,.N 703 [(191,L 3071),(383,.N 1535 [(1531,L 1531)]),(257,L 1031)]),(131,L 131),(263,L 263)]
theorem gapThirtyThree (w : Witness [3,11] 3 1 ThirtyThreeLow ThirtyThreeHigh) : False :=
  check_sound 14 certThirtyThree [3,11] 3 1 1 1246704751477586336415743 1246704751477586336415745 (by decide) (by decide +kernel) (by simpa [ThirtyThreeLow, ThirtyThreeHigh, loD] using w)
end ForestCertificate

/-! A large prime divisor of the exponent forces a factor of 19 in its own
component of the 73359 balance. The odd core is reserved before allocation. -/
namespace PrimePacket
open Finset ForestCertificate

theorem normalized {T : Finset ℕ} (pr : ∀q∈T,q.Prime) :
    gain T * ((∏q∈T,q : ℕ):ℚ) = ((∏q∈T,(q+1) : ℕ):ℚ) := by
  simp only [gain,Nat.cast_prod,Nat.cast_add,Nat.cast_one,←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  have nz : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr (pr q hq).ne_zero
  field_simp

theorem gain_range {a : ℕ} {Q T : Finset ℕ} (pr : ∀q∈Q,q.Prime)
    (sub : T⊆Q)
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) :
    1≤gain T ∧ gain T ≤73359/65536 := by
  have H : ((2:ℚ)^a+1)*131072*((∏q∈Q,(q+1):ℕ):ℚ)=
      (2:ℚ)^(a+1)*73359*((∏q∈Q,q:ℕ):ℚ) := by exact_mod_cast bal
  rw [←normalized pr,pow_succ] at H
  have pos : (0:ℚ)<((∏q∈Q,q : ℕ):ℚ) := by exact_mod_cast prod_pos (fun q h => (pr q h).pos)
  have eq : ((2:ℚ)^a+1)*131072*gain Q=(2:ℚ)^a*2*73359 := by
    apply mul_right_cancel₀ pos.ne'
    linear_combination H
  have one (R : Finset ℕ) : 1≤gain R := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have subset : gain T≤gain Q := by
    unfold gain
    rw [←prod_sdiff (f:=fun q : ℕ => 1+1/(q:ℚ)) sub]
    exact le_mul_of_one_le_left (by exact le_trans (by norm_num) (one T)) (one _)
  refine ⟨one T,subset.trans ?_⟩
  apply le_of_not_gt
  intro gt
  nlinarith [mul_pos (sub_pos.mpr gt) (show (0:ℚ)<2^a by positivity),one Q]

private theorem candidates (D j : ℕ) (dv : D∣24453) (ej : j<18)
    (h1 : 2^j≤3*D) (h2 : 100*(3*D)≤112*2^j) :
    (D=11 ∧ j=5) ∨ (D=171 ∧ j=9) ∨ (D=741 ∧ j=11) ∨ (D=24453 ∧ j=16) := by
  have c : ∀d∈ForestCertificate.parts [3,3,11,13,19], ∀t∈List.range 18,
      2^t≤3*d → 100*(3*d)≤112*2^t →
      (d=11 ∧ t=5) ∨ (d=171 ∧ t=9) ∨ (d=741 ∧ t=11) ∨ (d=24453 ∧ t=16) := by decide +kernel
  exact c D (parts_complete _ (by decide +kernel) dv) j (List.mem_range.mpr ej) h1 h2

theorem scalar {p D t : ℕ} {G : ℚ} (large : 257<p) (dv : D∣24453)
    (lo : 1≤G) (hi : G≤73359/65536)
    (raw : G*((2:ℚ)^p+1)=(2:ℚ)^t*(3*D)) :
    (D=11 ∧ 33/32-1/(2:ℚ)^80≤G ∧ G≤33/32+1/(2:ℚ)^80) ∨
    (D=171 ∧ 513/512-1/(2:ℚ)^80≤G ∧ G≤513/512+1/(2:ℚ)^80) ∨
    D=741 ∨ D=24453 := by
  have dp := Nat.pos_of_dvd_of_pos dv (by decide : 0<24453)
  have Dp : (1:ℚ)≤D := by exact_mod_cast dp
  have big : (2:ℚ)^100≤2^p := pow_le_pow_right₀ (by norm_num) (by omega)
  have P : (0:ℚ)<2^p := by positivity
  have H : G*(1+1/(2:ℚ)^p)*(2:ℚ)^p=(2:ℚ)^t*(3*D) := by
    rw [←raw]; field_simp
  have tiny : G/(2:ℚ)^p ≤ 1/(2:ℚ)^80 := by
    apply (div_le_iff₀ P).mpr
    nlinarith [show (0:ℚ)≤((2:ℚ)^p-2^100)/2^80 by positivity [sub_nonneg.mpr big]]
  have cap : G*(1+1/(2:ℚ)^p) ≤ 112/100 := by linarith [show G*(1+1/(2:ℚ)^p)=G+G/2^p by ring]
  have lower : 1≤G*(1+1/(2:ℚ)^p) := by
    exact one_le_mul_of_one_le_of_one_le lo (le_add_of_nonneg_right (by positivity))
  have tp : t≤p := by
    by_contra! bad
    have double : (2:ℚ)^(p+1)≤2^t := pow_le_pow_right₀ (by norm_num) bad
    rw [pow_succ] at double
    nlinarith [mul_le_mul_of_nonneg_right cap P.le,
      mul_nonneg (sub_nonneg.mpr Dp) (show (0:ℚ)≤2^t by positivity)]
  let j := p-t
  have sep : (2:ℚ)^p=2^j*2^t := by rw [←pow_add,show j+t=p by dsimp [j]; omega]
  have un : G*(1+1/(2:ℚ)^p)*(2:ℚ)^j=3*D := by
    apply mul_right_cancel₀ (by positivity : (2:ℚ)^t≠0)
    conv_lhs => rw [mul_assoc,←sep]
    simpa [mul_comm] using H
  have power : (0:ℚ)<2^j := by positivity
  have h1 : 2^j≤3*D := by exact_mod_cast (show (2:ℚ)^j≤3*D by nlinarith [mul_le_mul_of_nonneg_right lower power.le])
  have h2 : 100*(3*D)≤112*2^j := by exact_mod_cast (show (100:ℚ)*(3*D)≤112*2^j by nlinarith [mul_le_mul_of_nonneg_right cap power.le])
  have ej : j<18 := by
    have d := Nat.le_of_dvd (by decide : 0<24453) dv
    by_contra! bad
    have high := Nat.pow_le_pow_right (by decide : 0<2) bad
    change 262144≤2^j at high
    omega
  have eq : (G+G/(2:ℚ)^p)*(2:ℚ)^j=3*D := by convert un using 1 <;> ring
  rcases candidates D j dv ej h1 h2 with ⟨rfl,h⟩|⟨rfl,h⟩|⟨h,_⟩|⟨h,_⟩
  · rw [h] at eq; norm_num at eq
    exact Or.inl ⟨rfl,by linarith,by linarith [div_nonneg (by linarith : 0≤G) P.le]⟩
  · rw [h] at eq; norm_num at eq
    exact Or.inr (Or.inl ⟨rfl,by linarith,by linarith [div_nonneg (by linarith : 0≤G) P.le]⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end PrimePacket

/-! The geometric quotient after a large prime source forces a second
independent odd-core allocation. -/
namespace PrimePacket
open Finset ForestCertificate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem component_real {T : Finset ℕ} {C D t : ℕ} (pr : ∀q∈T,q.Prime)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q)) :
    (C:ℚ)*gain T=(2:ℚ)^t*D := by
  have pos : (0:ℚ)<((∏q∈T,q:ℕ):ℚ) := by exact_mod_cast prod_pos (fun q h => (pr q h).pos)
  apply mul_right_cancel₀ pos.ne'
  rw [mul_assoc,normalized pr]
  exact_mod_cast eq

theorem refuse {T : Finset ℕ} {C D t : ℕ} (S : List ℕ) (prod : S.prod=D)
    (pr : ∀x∈S,Nat.Prime x) (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q)) {lo hi : ℚ}
    (excluded : Witness S 3 1 lo hi → False) (lower : lo≤gain T) (upper : gain T≤hi) : False := by
  apply excluded
  have basic (q : ℕ) (hq : q∈T) : q≠2 ∧ q≠3 := by
    have ban := (good q hq).2.1
    simp only [veto,List.mem_cons,List.not_mem_nil,or_false,not_or] at ban
    exact ⟨ban.1,ban.2.1⟩
  refine ⟨T,⟨fun q h => ⟨(good q h).1,(basic q h).1,by have := (good q h).1.two_le; have := basic q h; omega,
    prod ▸ (good q h).2.2⟩,⟨t,?_⟩⟩,pr,fun q h => (good q h).2.1,by norm_num,by simpa,by simpa⟩
  rw [prod,←eq]
  exact dvd_mul_left .. 

theorem first_cost {p C t D : ℕ} {T : Finset ℕ} (large : 257<p)
    (src : C*3=2^p+1) (dv : D∣24453)
    (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q))
    (lo : 1≤gain T) (hi : gain T≤73359/65536) : 741∣D := by
  have scalarEq := component_real (fun q h => (good q h).1) eq
  have root : (C:ℚ)*3=(2:ℚ)^p+1 := by exact_mod_cast src
  have raw : gain T*((2:ℚ)^p+1)=(2:ℚ)^t*(3*D) := by rw [←root]; linear_combination 3*scalarEq
  rcases scalar large dv lo hi raw with ⟨rfl,l,h⟩|⟨rfl,l,h⟩|rfl|rfl
  · exact (refuse [11] rfl (by decide +kernel) good eq gapEleven (le_trans (by decide +kernel) l) (le_trans h (by decide +kernel))).elim
  · exact (refuse [3,3,19] rfl (by decide +kernel) good eq gapOneSeventyOne (le_trans (by decide +kernel) l) (le_trans h (by decide +kernel))).elim
  · exact dvd_refl _
  · decide

private theorem residual_dyad (D j : ℕ) (dv : D∣33) (ej : j<8)
    (l : 32*2^j≤33*D) (h : 100*D≤112*2^j) : (D=1 ∧ j=0) ∨ (D=33 ∧ j=5) := by
  have H : ∀d∈parts [3,11], ∀i∈List.range 8,32*2^i≤33*d → 100*d≤112*2^i →
      (d=1 ∧ i=0) ∨ (d=33 ∧ i=5) := by decide +kernel
  exact H D (parts_complete _ (by decide +kernel) dv) j (List.mem_range.mpr ej) l h

theorem residual_cost {p u C D t : ℕ} {T : Finset ℕ} (op : Odd p) (large : 257<p) (tw : 2≤u)
    (src : 2^(p*u)+1=(2^p+1)*C) (dv : D∣33)
    (good : ∀q∈T,q.Prime ∧ q∉veto ∧ ¬q∣D)
    (eq : C*(∏q∈T,(q+1))=2^t*D*(∏q∈T,q))
    (lo : 1≤gain T) (hi : gain T≤73359/65536) : False := by
  let G := gain T
  let b (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let F := b (p*u)/b p
  let h := p*u-p
  have cf : 32/33≤F ∧ F≤1 := X2ForestTower.corr_bounds (by omega) tw
  have cs : (C:ℚ)=F*2^h := X2ForestTower.step_scalar tw src
  have val : G*F*(2:ℚ)^h=(2:ℚ)^t*D := by rw [mul_assoc,←cs,mul_comm G]; exact component_real (fun q m => (good q m).1) eq
  have Dp : (1:ℚ)≤D := by exact_mod_cast Nat.pos_of_dvd_of_pos dv (by decide : 0<33)
  have lb : 32/33≤G*F := cf.1.trans (le_mul_of_one_le_left (by linarith [cf.1]) lo)
  have ub : G*F≤112/100 := by
    apply le_trans (mul_le_of_le_one_right (by dsimp [G]; linarith) cf.2)
    exact hi.trans (by norm_num)
  have th : t≤h := by
    by_contra! bad
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) bad
    change (2:ℚ)^(h+1)≤2^t at pow
    rw [pow_succ] at pow
    nlinarith [mul_le_mul_of_nonneg_right ub (show 0≤(2:ℚ)^h by positivity),
      mul_nonneg (sub_nonneg.mpr Dp) (show 0≤(2:ℚ)^t by positivity),show 0<(2:ℚ)^h by positivity]
  let j := h-t
  have sep : (2:ℚ)^h=2^j*2^t := by rw [←pow_add,show j+t=h by dsimp [j]; omega]
  have v : G*F*(2:ℚ)^j=D := by
    apply mul_right_cancel₀ (by positivity : (2:ℚ)^t≠0)
    conv_lhs => rw [mul_assoc,←sep]
    simpa [mul_comm] using val
  have hn := mul_le_mul_of_nonneg_right lb (show 0≤(2:ℚ)^j by positivity)
  have hu := mul_le_mul_of_nonneg_right ub (show 0≤(2:ℚ)^j by positivity)
  have ll : 32*2^j≤33*D := by exact_mod_cast (show (32:ℚ)*2^j≤33*D by linarith)
  have hh : 100*D≤112*2^j := by exact_mod_cast (show (100:ℚ)*D≤112*2^j by linarith)
  have small : j<8 := by
    have d := Nat.le_of_dvd (by decide : 0<33) dv
    by_contra! bad
    have high := Nat.pow_le_pow_right (by decide : 0<2) bad
    change 256≤2^j at high
    omega
  rcases residual_dyad D j dv small ll hh with ⟨rfl,j0⟩|⟨rfl,j5⟩
  · rw [j0,pow_zero,mul_one,Nat.cast_one] at v
    have pairs (q : ℕ) (m : q∈T) : q.Prime ∧ q≠2 := ⟨(good q m).1, fun e =>
      (good q m).2.1 (by simp [veto,e])⟩
    have E : C*1*(∏q∈T,(q+1))=2^t*1*(∏q∈T,q) := by simpa using eq
    obtain ⟨child,_,uni,_⟩ := X2Forest.Generic.facts (N:=∅) pairs
      (fun q pr hd => (pr.not_dvd_one hd).elim) E
    apply X2ForestTail.no_zero_forest op (by omega) tw T pairs
      (fun q m r pr ne => child r pr ne (notMem_empty _) q m)
      (fun r rm => uni r (pairs r rm).1 (pairs r rm).2 (notMem_empty _))
    change G=(1+1/(2:ℚ)^p)/(1+1/((2:ℚ)^p)^u)
    rw [← X2ForestTower.reciprocal p u]
    exact (eq_div_iff (by linarith [cf.1] : F≠0)).mpr v
  · rw [j5] at v
    norm_num at v
    have upper_b : b p ≤ 1+1/(2:ℚ)^100 := by
      dsimp [b]
      gcongr
      omega
    have gf : G≤(G*F)*b p := by
      have z : F*b p=b (p*u) := div_mul_cancel₀ _ (by dsimp [b]; positivity)
      rw [mul_assoc,z]
      exact le_mul_of_one_le_right (by dsimp [G]; linarith) (le_add_of_nonneg_right (by positivity))
    have gp : 0≤G*F := by linarith
    have leG : G*F≤G := mul_le_of_le_one_right (by dsimp [G]; linarith) cf.2
    apply refuse [3,11] rfl (by decide +kernel) good eq gapThirtyThree
    · apply le_trans (b:=33/32-1/(2:ℚ)^80) (by decide +kernel)
      change 33/32-1/(2:ℚ)^80≤G
      linarith
    · apply le_trans (b:=33/32+1/(2:ℚ)^80) _ (by decide +kernel)
      change G≤33/32+1/(2:ℚ)^80
      linarith [mul_le_mul_of_nonneg_left upper_b gp]
end PrimePacket

/-! Every odd exponent in the 73359 balance divisible by a prime above 257
is that prime itself. -/
namespace PrimePacket
open Finset ForestCertificate

theorem collapse {a p : ℕ} (oa : Odd a) (large : 257<p) (pa : p∣a)
    {Q : Finset ℕ} (good : ∀q∈Q,q.Prime ∧ q∉({2,3,5,7,11,13,19,23,137,547} : Finset ℕ))
    (bal : (2^a+1)*131072*(∏q∈Q,(q+1))=2^(a+1)*73359*(∏q∈Q,q)) : a=p := by
  classical
  by_contra ne
  obtain ⟨u,rfl⟩ := pa
  have ou := oa.of_dvd_nat (dvd_mul_left u p)
  have op := oa.of_dvd_nat (dvd_mul_right p u)
  have tw : 2≤u := by
    have zp := ou.pos
    by_contra! small
    have : u=1 := by omega
    simp [this] at ne
  obtain ⟨C,cSource⟩ := X2ForestTower.extract_step p ou
  obtain ⟨P,ps⟩ : 3∣2^p+1 := by
    simpa using Odd.nat_add_dvd_pow_add_pow 2 1 op
  have pSource : P*3=2^p+1 := by omega
  have raw : P*C*131072*(∏q∈Q,(q+1))=2^(p*u+1)*24453*(∏q∈Q,q) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [cSource,ps] at bal
    linear_combination bal
  have outside (q : ℕ) (h : q∈Q) : q.Prime ∧ q∉veto ∧ ¬q∣24453 := by
    have pr := (good q h).1
    have ban := (good q h).2
    simp only [mem_insert,mem_singleton,not_or] at ban
    refine ⟨pr,by simpa only [veto,List.mem_cons,List.not_mem_nil,or_false,not_or] using ban,?_⟩
    intro d
    have hd : q ∣ 3 * 3 * 11 * 13 * 19 := d
    simp only [pr.dvd_mul] at hd
    have hne := pr.ne_one
    rcases hd with (((h | h) | h) | h) | h <;>
      rcases (Nat.dvd_prime (by norm_num)).mp h with h1 | h1 <;> omega
  let src : Bool → ℕ := fun i => if i then C else P
  have sf : (∏i : Bool,src i)∣P*C := by simp [src,mul_comm]
  obtain ⟨T,D,t,prod,_,parts⟩ := BinaryAllocation.allocate (by decide : Odd 24453)
    (fun q h => ⟨(outside q h).1,fun e => (outside q h).2.1 (by simp [veto,e]),(outside q h).2.2⟩)
    (dvd_of_eq raw) univ src sf
  rw [Fintype.prod_bool,mul_comm (D true)] at prod
  have da : D false∣24453 := (dvd_mul_right ..).trans prod
  have db : D true∣24453 := (dvd_mul_left ..).trans prod
  have hF := parts false (mem_univ _)
  have hT := parts true (mem_univ _)
  have qual (i : Bool) (di : D i∣24453) (q : ℕ) (m : q∈T i) :
      q.Prime ∧ q∉veto ∧ ¬q∣D i := by
    obtain ⟨pr,ban,off⟩ := outside q ((parts i (mem_univ _)).1 m)
    exact ⟨pr,ban,fun d => off (d.trans di)⟩
  have gF := gain_range (fun q m => (good q m).1) hF.1 bal
  have gT := gain_range (fun q m => (good q m).1) hT.1 bal
  have cost := first_cost large pSource da (qual false da) hF.2.2 gF.1 gF.2
  have reserve : 741*(D true)∣741*33 := (mul_dvd_mul cost (dvd_refl _)).trans prod
  exact residual_cost op large tw cSource (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<741) reserve)
    (qual true db) hT.2.2 gT.1 gT.2

end PrimePacket

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R2.H1 := by
  intro a b oa large ba Q good eq
  exact PrimePacket.collapse oa large ba good eq
