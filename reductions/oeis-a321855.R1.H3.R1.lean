import OMAReductions.R_oeis_a321855_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Linarith

/-!
For Sun's odd permutations, 2 is fixed. Above 3 there are no edges
between opposite prime residue classes modulo 3. The single vertex 3
can join either class but never both within one cycle cover. This gives
two independent matching problems and an exact product rule for their signs.
Source: https://oeis.org/A321855.
-/
namespace OMA.R_oeis_a321855_R1_H3_R1
open OMA.S_oeis_a321855 Equiv Equiv.Perm

private noncomputable def primeAt {n : ℕ} (i : Fin n) := Nat.nth Nat.Prime i.val
private def edge (p q : ℕ) := (p*q-2).Prime
private noncomputable def block (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => primeAt i=3 ∨ 5 ≤ primeAt i ∧ primeAt i%3=r

private theorem primeAt_prime {n : ℕ} (i : Fin n) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.val

private theorem primeAt_inj {n : ℕ} : Function.Injective (primeAt (n:=n)) :=
  fun _ _ he => Fin.ext ((Nat.nth_injective Nat.infinite_setOfPred_prime) he)

private theorem two_edge {q : ℕ} (hq : q.Prime) (he : edge 2 q) : q=2 := by
  have div : 2 ∣ 2*q-2 := ⟨q-1,by have := hq.two_le; omega⟩
  have eq := ((Nat.dvd_prime he).mp div).resolve_left (by decide)
  have := hq.two_le
  omega

private theorem residues {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) : p%3=1 ∨ p%3=2 := by
  have nd : ¬3 ∣ p := by
    intro d
    have e := ((Nat.dvd_prime hp).mp d).resolve_left (by decide)
    omega
  have := Nat.mod_lt p (by decide : 0 < 3)
  have := mt Nat.dvd_of_mod_eq_zero nd
  omega

theorem edge_residues {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lp : 5 ≤ p) (lq : 5 ≤ q) (he : edge p q) : p%3=q%3 := by
  by_contra hn
  have mod : (p*q)%3=2 := by
    rw [Nat.mul_mod]
    rcases residues hp lp with a|a <;> rcases residues hq lq with b|b <;> simp_all
  have large : 5 < p*q := by nlinarith only [Nat.mul_le_mul lp lq]
  have div : 3 ∣ p*q-2 := Nat.dvd_of_mod_eq_zero (by omega)
  have e := ((Nat.dvd_prime he).mp div).resolve_left (by decide)
  omega

theorem fixes_two {n : ℕ} (f : Perm (Fin n)) (hg : Good f) {i : Fin n} (hi : primeAt i=2) : f i=i := by
  apply primeAt_inj
  have hed : edge (primeAt i) (primeAt (f i)) := hg i
  rw [hi] at hed ⊢
  exact two_edge (primeAt_prime _) hed

private theorem mem_block {n r : ℕ} (i : Fin n) :
    i ∈ block n r ↔ primeAt i=3 ∨ 5 ≤ primeAt i ∧ primeAt i%3=r := by simp [block]

private theorem classify_prime {p : ℕ} (hp : p.Prime) : p=2 ∨ p=3 ∨ 5 ≤ p := by
  have := hp.two_le
  have h4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  omega

theorem invariant_block {n : ℕ} (hn : 2 < n) (f : Perm (Fin n)) (hf : Good f) :
    ∃ r : ℕ, (r=1 ∨ r=2) ∧ ∀ i : Fin n, f i ∈ block n r ↔ i ∈ block n r := by
  let j : Fin n := ⟨1,by omega⟩
  have hj : primeAt j=3 := Nat.nth_prime_one_eq_three
  have notTwo {k : Fin n} (h : primeAt k≠2) : primeAt (f k)≠2 := by
    intro eq
    have back : edge 2 (primeAt k) := by
      have h' : edge (primeAt k) (primeAt (f k)) := hf k
      simpa [edge,eq,Nat.mul_comm] using h'
    exact h (two_edge (primeAt_prime _) back)
  let r := if primeAt (f j)%3=2 then 2 else 1
  have hr : r=1 ∨ r=2 := by unfold r; split <;> simp
  have pivot : f j ∈ block n r := by
    rw [mem_block]
    rcases classify_prime (primeAt_prime (f j)) with h|h|h
    · exact (notTwo (by omega : primeAt j≠2) h).elim
    · exact Or.inl h
    · right
      refine ⟨h,?_⟩
      rcases residues (primeAt_prime _) h with eq|eq <;> simp [r,eq]
  have forward (i : Fin n) (inBlock : i ∈ block n r) : f i ∈ block n r := by
    rcases (mem_block _).mp inBlock with ih|⟨big,ri⟩
    · have eq : i=j := primeAt_inj (ih.trans hj.symm)
      exact eq ▸ pivot
    · rw [mem_block]
      rcases classify_prime (primeAt_prime (f i)) with h|h|h
      · exact (notTwo (by omega : primeAt i≠2) h).elim
      · exact Or.inl h
      · exact Or.inr ⟨h,(edge_residues (primeAt_prime _) (primeAt_prime _) big h (hf i)).symm.trans ri⟩
  exact ⟨r,hr,fun i => ⟨fun h => by
    have back := perm_symm_on_of_perm_on_finset forward h
    simpa using back,forward i⟩⟩

private def worksOn {n : ℕ} {S : Fin n → Prop} (f : Perm (Subtype S)) : Prop :=
  ∀ i : Subtype S, edge (primeAt i.val) (primeAt (f i).val)

private theorem glue {n : ℕ} {S : Fin n → Prop} [DecidablePred S]
    (u : Perm (Subtype S)) (v : Perm {i // ¬S i}) :
    Good (u.subtypeCongr v) ↔ worksOn u ∧ worksOn v := by
  constructor
  · intro h
    constructor
    · intro i
      have e : edge (primeAt i.val) (primeAt (u.subtypeCongr v i.val)) := h i.val
      rwa [subtypeCongr.left_apply_subtype] at e
    · intro i
      have e : edge (primeAt i.val) (primeAt (u.subtypeCongr v i.val)) := h i.val
      rwa [subtypeCongr.right_apply_subtype] at e
  · rintro ⟨a,b⟩ i
    change edge (primeAt i) (primeAt (u.subtypeCongr v i))
    by_cases hi : S i
    · rw [subtypeCongr.left_apply _ _ hi]
      exact a ⟨i,hi⟩
    · rw [subtypeCongr.right_apply _ _ hi]
      exact b ⟨i,hi⟩

private def blockPair (n r : ℕ) : Prop :=
  ∃ (u : Perm {i : Fin n // i ∈ block n r}) (v : Perm {i : Fin n // i ∉ block n r}),
    worksOn u ∧ worksOn v ∧ sign u * sign v = -1

/-- The arithmetic block classification and exact rule for gluing witnesses. -/
def H1 : Prop := (∀ n : ℕ, ∀ f : Perm (Fin n), Good f → ∀ i, primeAt i=2 → f i=i) ∧
  (∀ n : ℕ, 2 < n → ∀ f : Perm (Fin n), Good f →
    ∃ r : ℕ, (r=1 ∨ r=2) ∧ ∀ i, f i ∈ block n r ↔ i ∈ block n r) ∧
  ∀ n r : ℕ, ∀ (u : Perm {i : Fin n // i ∈ block n r}) (v : Perm {i : Fin n // i ∉ block n r}),
    Good (u.subtypeCongr v) ↔ worksOn u ∧ worksOn v

theorem H1_holds : H1 := ⟨fun _ f h _ => fixes_two f h,fun _ h _ hf => invariant_block h _ hf,
  fun _ _ u v => glue u v⟩

/-- Local cycle covers in the two blocks with opposite signs. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → (blockPair n 1 ∨ blockPair n 2)

theorem main : H1 → H2 → OMA.R_oeis_a321855_R1.H3 := by
  rintro ⟨_,_,join⟩ pairs n hn
  have assemble (r : ℕ) (h : blockPair n r) : ∃ f : Perm (Fin n), sign f = -1 ∧ Good f := by
    obtain ⟨u,v,hu,hv,parity⟩ := h
    have same := Subsingleton.elim (Finset.Subtype.fintype (block n r)) (Subtype.fintype (fun i : Fin n => i ∈ block n r))
    rw [same] at parity
    exact ⟨u.subtypeCongr v,by simpa only [sign_subtypeCongr] using parity,(join n r u v).mpr ⟨hu,hv⟩⟩
  exact (pairs n hn).elim (assemble 1) (assemble 2)

theorem equivalent : H2 ↔ OMA.R_oeis_a321855_R1.H3 := by
  refine ⟨main H1_holds,?_⟩
  intro odd n hn
  obtain ⟨f,sg,hg⟩ := odd n hn
  obtain ⟨r,hr,h⟩ := invariant_block hn f hg
  let u := f.subtypePerm h
  let v := f.subtypePerm (p:=fun i => i ∉ block n r) (fun i => not_congr (h i))
  have eg : u.subtypeCongr v=f := by
    ext i
    by_cases hi : i ∈ block n r
    · rw [subtypeCongr.left_apply _ _ hi]; rfl
    · rw [subtypeCongr.right_apply _ _ hi]; rfl
  have localGood := (glue u v).mp (eg.symm ▸ hg)
  have localSign : sign u*sign v= -1 := by
    have same := Subsingleton.elim (Finset.Subtype.fintype (block n r)) (Subtype.fintype (fun i : Fin n => i ∈ block n r))
    rw [same,← sign_subtypeCongr u v,eg,sg]
  have both : blockPair n r := ⟨u,v,localGood.1,localGood.2,localSign⟩
  rcases hr with rfl|rfl
  · exact Or.inl both
  · exact Or.inr both

private noncomputable def admissible (n : ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun f => sign f= -1 ∧ Good f

private def preserves {n : ℕ} (r : ℕ) (f : Perm (Fin n)) : Prop :=
  ∀ i : Fin n, f i ∈ block n r ↔ i ∈ block n r

private noncomputable def choices (n r : ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact (admissible n).filter (preserves r)

private noncomputable def fixingThree (n : ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact (admissible n).filter fun f => ∀ i, primeAt i=3 → f i=i

private theorem if_three_fixed {n : ℕ} {f : Perm (Fin n)} (good : Good f)
    (fix : ∀ i, primeAt i=3 → f i=i) (r : ℕ) : preserves r f := by
  have forward (i : Fin n) (hi : i ∈ block n r) : f i ∈ block n r := by
    rcases (mem_block i).mp hi with three|⟨big,residue⟩
    · rwa [fix i three]
    · apply (mem_block _).mpr
      rcases classify_prime (primeAt_prime (f i)) with two|three|large
      · have he : edge (primeAt i) (primeAt (f i)) := good i
        have re : edge 2 (primeAt i) := by simpa [edge,two,Nat.mul_comm] using he
        have := two_edge (primeAt_prime _) re
        omega
      · exact Or.inl three
      · exact Or.inr ⟨large,(edge_residues (primeAt_prime _) (primeAt_prime _) big large (good i)).symm.trans residue⟩
  intro i
  exact ⟨fun h => by simpa using perm_symm_on_of_perm_on_finset forward h,forward i⟩

/-- The two block choices overlap exactly in the odd covers fixing 3.
Adding those covers once gives the sum of the two block counts. -/
theorem counting_formula {n : ℕ} (hn : 2 < n) :
    (admissible n).card+(fixingThree n).card=(choices n 1).card+(choices n 2).card := by
  classical
  have union : choices n 1 ∪ choices n 2=admissible n := by
    ext f
    simp only [choices,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro h
      have good : Good f := (Finset.mem_filter.mp h).2.2
      obtain ⟨r,hr,perm⟩ := invariant_block hn f good
      rcases hr with rfl|rfl
      · exact Or.inl ⟨h,perm⟩
      · exact Or.inr ⟨h,perm⟩
  have inter : choices n 1 ∩ choices n 2=fixingThree n := by
    ext f
    simp only [choices,fixingThree,Finset.mem_inter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨mem,a⟩,_,b⟩
      refine ⟨mem,?_⟩
      intro i three
      have h1 := (mem_block _).mp ((a i).mpr ((mem_block _).mpr (Or.inl three)))
      have h2 := (mem_block _).mp ((b i).mpr ((mem_block _).mpr (Or.inl three)))
      apply primeAt_inj
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega
    · rintro ⟨h,fix⟩
      have good : Good f := (Finset.mem_filter.mp h).2.2
      exact ⟨⟨h,if_three_fixed good fix 1⟩,h,if_three_fixed good fix 2⟩
  rw [←union,←inter,Finset.card_union_add_card_inter]

end OMA.R_oeis_a321855_R1_H3_R1
