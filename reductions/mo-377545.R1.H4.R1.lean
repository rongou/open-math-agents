import OMAReductions.R_mo_377545_R1

/-! Toda's odd-primary calculation is stated in Grbić–Theriault,
Self-maps of low rank Lie groups at odd primes (2010), Thm. 6.1.
For even spheres use Serre's odd-local splitting, as in Ravenel,
What we still don’t know about loop spaces of spheres, §2, equation (2.3).
The stable residue list is taken from Behrens–Mahowald–Quigley, The 2-primary
Hurewicz image of tmf, Thm. 1.2 and §7 (arXiv:2011.08956).
Below the first beta stem, two different summands can coincide in the
remaining residue classes only at n=2(p−1), s=2(p−1)²−2. -/
namespace OMA.R_mo_377545_R1_H4_R1
open OMA.S_mo_377545

/-- Presence of finite p-torsion below the first beta stem, and the rank-two
consequence when both odd-sphere summands have a Toda row. For an even n,
the second factor has stem s−n+1. The diagonal of that factor is torsion-free. -/
def H1 : Prop := ∀ (n k p : ℕ) (x : Sphere n),
    let s := k+1-n
    let L := 2*(p-1)
    let A := ∃ r : ℕ, 1 ≤ r ∧ r < p ∧
      (s+1=r*L ∨ (s+2=r*L ∧ 2 ≤ r ∧ n+n%2 ≤ 2*r))
    let B := Even n ∧ n ≤ s ∧ ∃ r : ℕ, 1 ≤ r ∧ r < p ∧
      (s+2=n+r*L ∨ (s+3=n+r*L ∧ 2 ≤ r ∧ n ≤ r))
    6 ≤ n → 0 < s → p.Prime → 3 < p → s+2 < 2*p*(p-1) →
    ((∀ a : HomotopyGroup.Pi (k+1) (Sphere n) x, orderOf a=p → A ∨ B) ∧
      (A → B → p^2 ∣ Nat.card (HomotopyGroup.Pi (k+1) (Sphere n) x)))

/-- The stabilized groups in these stems have nonzero 2-primary torsion, and
Freudenthal is onto throughout s<n, including the endpoint s=n−1. -/
def H2 : Prop := ∀ (n k : ℕ) (x : Sphere n), let s := k+1-n
    0 < s → s < n → s%192 ∈ ([6,14,20,21,22,28,45,46,52,53,54,60,68,70,85,100,102,110,116,117,118,124,125,142,148,149,150,156,164] : List ℕ) →
    2 ∣ Nat.card (HomotopyGroup.Pi (k+1) (Sphere n) x)

/-- Small primes, or larger primes only on the indicated genuinely unstable
arithmetic rows. The double occurrence has already been discarded. -/
def H3 : Prop := ∀ (n k p : ℕ) (x : Sphere n),
    let s := k+1-n
    let L := 2*(p-1)
    6 ≤ n → 50 < s → (s < n-1 → 90 < s) → 4 ≤ s%8 → s%8 ≤ 6 → p.Prime → 3 < p →
    (s < n → s%192 ∉ ([6,14,20,21,22,28,45,46,52,53,54,60,68,70,85,100,102,110,116,117,118,124,125,142,148,149,150,156,164] : List ℕ)) →
    (2*p*(p-1) ≤ s+2 ∨
      (n ≤ s ∧ ¬(n=L ∧ s+2=2*(p-1)^2) ∧
       ((s%8=6 ∧ L ∣ s+2 ∧ (n+n%2)*(p-1) ≤ s+2) ∨
        (((s%8=4 ∧ n%4=2) ∨ (s%8=6 ∧ n%4=0)) ∧ L ∣ s+2-n) ∨
        (s%8=5 ∧ n%4=0 ∧ L ∣ s+3-n ∧ n*L ≤ s+3-n)))) →
    ∀ a : HomotopyGroup.Pi (k+1) (Sphere n) x, orderOf a=p → Subgroup.zpowers a ≠ ⊤


theorem rows {n s p : ℕ} (hn : 6 ≤ n) (slo : 4 ≤ s%8) (shi : s%8 ≤ 6)
    (pr : p.Prime) (pp : 3 < p) :
    let L := 2*(p-1)
    let A := ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ (s+1=r*L ∨ (s+2=r*L ∧ 2 ≤ r ∧ n+n%2 ≤ 2*r))
    let B := Even n ∧ n ≤ s ∧ ∃ r : ℕ, 1 ≤ r ∧ r < p ∧
      (s+2=n+r*L ∨ (s+3=n+r*L ∧ 2 ≤ r ∧ n ≤ r))
    ((A ∨ B) → n ≤ s ∧
      ((s%8=6 ∧ L ∣ s+2 ∧ (n+n%2)*(p-1) ≤ s+2) ∨
       (((s%8=4 ∧ n%4=2) ∨ (s%8=6 ∧ n%4=0)) ∧ L ∣ s+2-n) ∨
       (s%8=5 ∧ n%4=0 ∧ L ∣ s+3-n ∧ n*L ≤ s+3-n))) ∧
    ((A ∧ B) ↔ (n=L ∧ s+2=2*(p-1)^2)) := by
  dsimp only
  let L := 2*(p-1)
  have lp : 8 ≤ L := by dsimp [L]; have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)); omega
  have four (r : ℕ) : 4 ∣ r*L := by
    obtain ⟨z,hz⟩ := pr.odd_of_ne_two (by omega)
    have lz : L=4*z := by dsimp [L]; omega
    exact ⟨r*z,by rw [lz]; ring⟩
  constructor
  · intro h
    rcases h with ⟨r,_,_,a|⟨a,_,nr⟩⟩ | ⟨en,ns,r,_,_,b|⟨b,_,nr⟩⟩
    · have := four r; change s+1=r*L at a; omega
    · change s+2=r*L at a
      have rr := Nat.mul_le_mul_left r lp
      have md := four r
      refine ⟨by omega, Or.inl ⟨by omega,a ▸ dvd_mul_left _ _,?_⟩⟩
      have bound := Nat.mul_le_mul_right (p-1) nr
      change s+2=r*(2*(p-1)) at a
      nlinarith only [bound,a]
    · change s+2=n+r*L at b
      have := four r
      have parity := Nat.even_iff.mp en
      refine ⟨ns,Or.inr (Or.inl ⟨by omega,?_⟩)⟩
      rw [show s+2-n=r*L by omega]
      exact dvd_mul_left _ _
    · change s+3=n+r*L at b
      have := four r
      have parity := Nat.even_iff.mp en
      refine ⟨ns,Or.inr (Or.inr ⟨by omega,by omega,?_,?_⟩)⟩
      · rw [show s+3-n=r*L by omega]; exact dvd_mul_left _ _
      · change n*L ≤ s+3-n
        rw [show s+3-n=r*L by omega]
        exact Nat.mul_le_mul_right _ nr
  constructor
  · rintro ⟨⟨i,_,ip,a|⟨a,_,nr⟩⟩,en,_,j,_,_,b⟩
    · have := four i; change s+1=i*L at a; omega
    change s+2=i*L at a
    have ai := four i
    have parity := Nat.even_iff.mp en
    rcases b with b | ⟨b,_,_⟩
    · change s+2=n+j*L at b
      have dv : L ∣ n := by
        rw [show n=i*L-j*L by omega]
        exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
      have nlo := Nat.le_of_dvd (by omega : 0 < n) dv
      have eqn : n=L := by dsimp [L] at *; omega
      have idx : i=p-1 := by dsimp [L] at eqn; omega
      exact ⟨eqn,by rw [a,idx]; dsimp [L];ring⟩
    · change s+3=n+j*L at b
      have := four j
      omega
  · rintro ⟨nfix,sfix⟩
    have eq1 : s+2=(p-1)*L := by rw [sfix]; dsimp [L]; ring
    have eq2 : s+2=n+(p-2)*L := by
      rw [nfix,eq1,show p-1=(p-2)+1 by omega, Nat.add_mul]
      omega
    have par : Even n := ⟨p-1,by rw [nfix];omega⟩
    have rbig := Nat.mul_le_mul_right L (show 2 ≤ p-1 by omega)
    exact ⟨⟨p-1,by omega,by omega,Or.inr ⟨eq1,by omega,by dsimp [L] at *;omega⟩⟩,
      par,by omega,p-2,by omega,by omega,Or.inl eq2⟩

lemma independent_summands {G : Type*} [Group G] {p : ℕ} (pp : 1 < p)
    (rank : p^2 ∣ Nat.card G) {a : G} (ord : orderOf a=p) : Subgroup.zpowers a ≠ ⊤ := by
  intro full
  have generates := (Subgroup.zpowers a).eq_top_iff'.mp full
  have card := (orderOf_eq_card_of_forall_mem_zpowers generates).symm.trans ord
  rw [card] at rank
  have ub := Nat.le_of_dvd (by omega : 0 < p) rank
  nlinarith only [ub,pp,sq_nonneg (p-1:ℤ)]

/-- In the stable range and the first epistable stem, this rules out the
existence of any such p-element, irrespective of whether it generates. -/
lemma stable_prime_bound (low : H1) {n k p : ℕ} (x : Sphere n)
    (hn : 6 ≤ n) (hs : 0 < k+1-n) (short : k+1-n < n)
    (lo : 4 ≤ (k+1-n)%8) (hi : (k+1-n)%8 ≤ 6) (pr : p.Prime) (pp : 3 < p)
    {a : HomotopyGroup.Pi (k+1) (Sphere n) x} (ord : orderOf a=p) :
    2*p*(p-1) ≤ k+1-n+2 := by
  by_contra! outside
  have support := (low n k p x hn hs pr pp outside).1 a ord
  have large := ((rows hn lo hi pr pp).1 support).1
  omega

/-- Both odd-sphere summands contribute at this explicit family. For instance,
p=7 gives π₈₂(S¹²). Only the published low-stem input is used here. -/
lemma double_row_exclusion (low : H1) {n k p : ℕ} (x : Sphere n) (pr : p.Prime) (pp : 3 < p)
    (nfix : n=2*(p-1)) (sfix : k+1-n+2=2*(p-1)^2)
    {a : HomotopyGroup.Pi (k+1) (Sphere n) x} (ord : orderOf a=p) : Subgroup.zpowers a ≠ ⊤ := by
  let s := k+1-n
  change s+2=2*(p-1)^2 at sfix
  have even := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have hn : 6 ≤ n := by omega
  obtain ⟨z,hz⟩ := pr.odd_of_ne_two (by omega)
  have h : p-1=2*z := by omega
  have div : 8 ∣ s+2 := ⟨z^2,by rw [sfix,h];ring⟩
  have res : s%8=6 := by omega
  have beta : s+2 < 2*p*(p-1) := by
    have eq : p=(p-1)+1 := by omega
    rw [sfix]
    calc
      2*(p-1)^2 < 2*((p-1)+1)*(p-1) := by nlinarith only [show 0 < p-1 by omega]
      _ = _ := by rw [←eq]
  have both := (rows (n:=n) (s:=s) hn (by omega) (by omega) pr pp).2.mpr ⟨nfix,sfix⟩
  have rank := (low n k p x hn (by omega : 0 < s) pr pp beta).2 both.1 both.2
  exact independent_summands (by omega) rank ord

theorem main : H1 → H2 → H3 → OMA.R_mo_377545_R1.H4 := by
  intro low periodic remaining n k p x s hn hs stable rlo rhi pr pp a ord full
  have avoids : s < n → s%192 ∉ ([6,14,20,21,22,28,45,46,52,53,54,60,68,70,85,100,102,110,116,117,118,124,125,142,148,149,150,156,164] : List ℕ) := by
    intro short mem
    have divides := periodic n k x (by omega : 0 < s) short mem
    have generates := (Subgroup.zpowers a).eq_top_iff'.mp full
    have card := (orderOf_eq_card_of_forall_mem_zpowers generates).symm.trans ord
    rw [card] at divides
    exact (pr.odd_of_ne_two (by omega)).not_two_dvd_nat divides
  apply remaining n k p x hn hs stable rlo rhi pr pp avoids _ a ord full
  by_cases beta : 2*p*(p-1) ≤ s+2
  · exact Or.inl beta
  obtain ⟨support,rank⟩ := low n k p x hn (by omega : 0 < s) pr pp (by omega : s+2 < 2*p*(p-1))
  have reduced := rows (n:=n) (s:=s) hn rlo rhi pr pp
  obtain ⟨unstable,divs⟩ := reduced.1 (support a ord)
  refine Or.inr ⟨unstable,?_,divs⟩
  intro collision
  have both := reduced.2.mpr collision
  exact independent_summands (by omega) (rank both.1 both.2) ord full

end OMA.R_mo_377545_R1_H4_R1
