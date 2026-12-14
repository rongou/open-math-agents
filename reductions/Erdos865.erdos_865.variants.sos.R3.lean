import FormalConjectures.ErdosProblems.«865»

/-!
# Two quarter-scale restrictions for the Erdős–Sós threshold
Credit: @aptimass. The layered lower bound and limit argument below are
from @LordMike's first reduction of this problem.

When the interval has length 4n, a set containing no simultaneous doubles
has at most 2n elements outside the first quarter and at most 2n elements
which are not multiples of four. Both restrictions therefore exceed the
preceding density threshold. The surplus pays for arbitrary deletions of
up to εn elements in either restriction. A clique in the first quarter
also forces a linear number of holes in the top half unless it extends.
Odd holes in that half can be filled while preserving independence. Iterating
the quarter bound limits their number, so a first-quarter clique consisting
of even vertices extends to an odd vertex for clique sizes at least four.
-/

namespace OMA.R_Erdos865_erdos_865_variants_sos_R3

open Finset Filter Asymptotics Erdos865

/-- A positive density of simultaneous doubles forces cliques of any fixed size.
This is the dense-doubles case of the existing coarse upper bound. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
    δ*N ≤ ((A.filter (fun x => 2*x ∈ A)).card : ℝ) →
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A

/-- The remaining density bound on a multiple of four. Each of the two quarter-scale
restrictions still contains a smaller clique after any indicated deletion, and at
least n/(j+3) positions in the top half are missing. Few of these holes are odd.
For j ≥ 1, every (j+2)-clique in the first quarter contains an odd vertex. -/
def H2 : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 (4*n),
    (∀ x ∈ A, 2*x ∉ A) →
    ((1/2 : ℝ)*(∑ r ∈ range (j+2), (1/4:ℝ)^r) + ε)*(4*n) ≤ A.card →
    n ≤ (j+3)*((Ioc (2*n) (4*n)) \ A).card →
    4^(j+2)*(((Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)).card) ≤ 4*n →
    (1 ≤ j → ∀ S ⊆ A ∩ Icc 1 n, S.card = j+2 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A) → ∃ x ∈ S, x%2=1) →
    (∀ B ∈ ({A ∩ Icc 1 n, (Icc 1 n).filter (fun x => 4*x∈A)} : Finset (Finset ℕ)),
      ∀ D ⊆ B, (D.card:ℝ) ≤ ε*n →
      ∃ S ⊆ B \ D, S.card = j+2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ B \ D) →
    ∃ S ⊆ A, S.card = j+3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A

lemma transfer (h1 : H1) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 (4*n),
      (∀ x ∈ A, 2*x ∉ A) → (c+η)*(4*n) ≤ A.card →
      ∃ S ⊆ A, S.card=k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N, (c+ε)*N ≤ A.card →
      ∃ S ⊆ A, S.card=k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A := by
  intro ε hε
  let δ := ε/4
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h δ hd)
  have large : ∀ᶠ N : ℕ in atTop, 3*(c+δ)/δ ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (4*M),large,h1 k δ hd] with N hN he star
  intro A hA dense
  let D := A.filter (fun x => 2*x ∈ A)
  by_cases many : δ*N ≤ (D.card:ℝ)
  · exact star A hA many
  let B := A \ D
  let n := (N+3)/4
  have lo : N ≤ 4*n := by dsimp [n]; omega
  have hi : 4*n ≤ N+3 := by dsimp [n]; omega
  have sub : B ⊆ A := sdiff_subset
  have ind (x : ℕ) (hx : x∈B) (hy : 2*x∈B) : False :=
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx, sub hy⟩)
  have card : B.card + D.card = A.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have cr : (B.card:ℝ) + D.card = A.card := by exact_mod_cast card
  have rr : 4*(n:ℝ) ≤ N+3 := by exact_mod_cast hi
  have hmul := mul_le_mul_of_nonneg_left rr (add_nonneg hc hd.le)
  have big := (div_le_iff₀ hd).mp he
  obtain ⟨S,hs,eq,sm⟩ := hM n (by dsimp [n]; omega) B
    (sub.trans (hA.trans (Icc_subset_Icc_right lo))) ind (by
      dsimp only [δ] at *
      have nn := Nat.cast_nonneg (α := ℝ) N
      nlinarith [mul_nonneg hε.le nn])
  exact ⟨S,hs.trans sub,eq,fun x hx y hy ne => sub (sm x hx y hy ne)⟩

lemma quarter_budgets {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 (4*n))
    (ind : ∀ x ∈ A, 2*x ∉ A) :
    A.card ≤ 2*n + (A ∩ Icc 1 n).card ∧
    A.card ≤ 2*n + ((Icc 1 n).filter (fun x => 4*x ∈ A)).card := by
  classical
  have pair {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) : 2*x ≠ y := by
    rintro rfl
    exact ind x hx hy
  constructor
  · let B := A ∩ Icc 1 n
    have hB : B ⊆ A := inter_subset_left
    have ho (x : ℕ) (hx : x ∈ A \ B) : x ∈ A ∧ n < x ∧ x ≤ 4*n := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      have h := mem_Icc.mp (hA ha)
      exact ⟨ha,by by_contra! hn; exact hb (mem_inter.mpr ⟨ha,mem_Icc.mpr ⟨h.1,hn⟩⟩),h.2⟩
    have h := card_le_card_of_injOn (s := A \ B) (t := Ioc (2*n) (4*n))
      (fun x => if x ≤ 2*n then 2*x else x) (by
        intro x hx
        obtain ⟨_,hl,hr⟩ := ho x hx
        apply mem_Ioc.mpr
        dsimp only
        split <;> omega) (by
        intro x hx y hy eq
        have ax := (ho x hx).1
        have ay := (ho y hy).1
        have p := pair ax ay
        have q := pair ay ax
        dsimp at eq
        split at eq <;> split at eq <;> omega)
    rw [Nat.card_Ioc] at h
    have := card_sdiff_add_card_eq_card hB
    change A.card ≤ 2*n + B.card
    omega
  · let B := A.filter (fun x => x % 4 = 0)
    have hB : B ⊆ A := filter_subset _ _
    have ho (x : ℕ) (hx : x ∈ A \ B) : x ∈ A ∧ x%4 ≠ 0 ∧ 1 ≤ x ∧ x ≤ 4*n := by
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      exact ⟨ha,fun h => hb (mem_filter.mpr ⟨ha,h⟩),mem_Icc.mp (hA ha)⟩
    have h := card_le_card_of_injOn (s := A \ B) (t := Icc 1 (2*n))
      (fun x => if x%2 = 0 then (x/2+1)/2 else (x+1)/2) (by
        intro x hx
        obtain ⟨_,hm,hl,hr⟩ := ho x hx
        apply mem_Icc.mpr
        dsimp only
        split <;> omega) (by
        intro x hx y hy eq
        obtain ⟨ax,mx,_,_⟩ := ho x hx
        obtain ⟨ay,my,_,_⟩ := ho y hy
        have p := pair ax ay
        have q := pair ay ax
        dsimp at eq
        split at eq <;> split at eq <;> omega)
    have h' := card_le_card_of_injOn (s := B) (t := (Icc 1 n).filter (fun x => 4*x ∈ A))
      (fun x => x/4) (by
        intro x hx
        obtain ⟨ax,mx⟩ := mem_filter.mp hx
        change x%4 = 0 at mx
        have hh := mem_Icc.mp (hA ax)
        apply mem_filter.mpr
        dsimp only
        exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by rwa [show 4*(x/4)=x by omega]⟩) (by
        intro x hx y hy eq
        have mx := (mem_filter.mp hx).2
        have my := (mem_filter.mp hy).2
        change x%4=0 at mx
        change y%4=0 at my
        dsimp at eq
        omega)
    rw [Nat.card_Icc] at h
    have := card_sdiff_add_card_eq_card hB
    omega

lemma blocked_translates {n : ℕ} {A S : Finset ℕ} (hS : S ⊆ A ∩ Icc 1 n)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A)
    (free : ¬∃ T ⊆ A, T.card = S.card + 1 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x+y ∈ A) :
    n ≤ (S.card+1)*((Ioc (2*n) (4*n)) \ A).card := by
  classical
  let U := Ioc (2*n) (3*n)
  let D := (Ioc (2*n) (4*n)) \ A
  have obs (x : ℕ) (hx : x ∈ U) : ∃ d ∈ insert 0 S, x+d ∈ D := by
    have hb := mem_Ioc.mp hx
    by_contra! no
    have yes (d : ℕ) (hd : d ∈ insert 0 S) : x+d ∈ A := by
      have hdn : d ≤ n := by
        rcases mem_insert.mp hd with rfl | hd
        · omega
        · exact (mem_Icc.mp (mem_inter.mp (hS hd)).2).2
      by_contra bad
      exact no d hd (mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,bad⟩)
    have ax : x ∈ A := by simpa using yes 0 (mem_insert_self ..)
    have nx : x ∉ S := by
      intro hxS
      have := (mem_Icc.mp (mem_inter.mp (hS hxS)).2).2
      omega
    apply free
    refine ⟨insert x S, insert_subset ax (hS.trans inter_subset_left),card_insert_of_notMem nx,?_⟩
    intro a ha b hbb ne
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hbb with rfl | hbS
    · exact False.elim (ne rfl)
    · exact yes b (mem_insert_of_mem hbS)
    · rw [add_comm]; exact yes a (mem_insert_of_mem haS)
    · exact hsum a haS b hbS ne
  choose! d hd hD using obs
  have hh := card_le_card_of_injOn (s := U) (t := (insert 0 S) ×ˢ D)
    (fun x => (d x,x + d x)) (fun x hx => mem_product.mpr ⟨hd x hx,hD x hx⟩)
    (by intro x hx y hy eq; simp only [Prod.mk.injEq] at eq; omega)
  have h0 : 0 ∉ S := fun h => by have := (mem_Icc.mp (mem_inter.mp (hS h)).2).1; omega
  change (Ioc (2*n) (3*n)).card ≤ _ at hh
  rw [Nat.card_Ioc,card_product,card_insert_of_notMem h0] at hh
  simpa only [show 3*n-2*n=n by omega] using hh

lemma cap_layers (t m : ℕ) {A : Finset ℕ} (ha : A ⊆ Icc 1 (4^t*m))
    (ind : ∀ x ∈ A, 2*x ∉ A) :
    (A.card:ℝ) ≤ (1/2:ℝ)*(∑ r ∈ range t, (1/4:ℝ)^r)*(4^t*m)+m := by
  induction t generalizing A with
  | zero =>
    have h := card_le_card ha
    simp [Nat.card_Icc] at h
    simpa using (show (A.card:ℝ) ≤ m by exact_mod_cast h)
  | succ t ih =>
    let n := 4^t*m
    have eqn : 4^(t+1)*m = 4*n := by dsimp [n]; ring
    rw [eqn] at ha
    have cap := (quarter_budgets ha ind).1
    have lo := ih (A := A ∩ Icc 1 n) inter_subset_right
      (fun x hx h2x => ind x (mem_inter.mp hx).1 (mem_inter.mp h2x).1)
    have rr : (A.card:ℝ) ≤ 2*(n:ℝ)+(A ∩ Icc 1 n).card := by exact_mod_cast cap
    rw [sum_range_succ']
    simp_rw [pow_succ, ← sum_mul]
    dsimp only [n] at rr
    push_cast at rr
    linarith only [rr,lo]

lemma odd_holes_budget (t : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 (4*n), (∀ x ∈ A, 2*x ∉ A) →
      ((1/2:ℝ)*(∑ r ∈ range t,(1/4:ℝ)^r)+ε)*(4*n) ≤ A.card →
      4^t*(((Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)).card) ≤ 4*n := by
  classical
  let c := (1/2:ℝ)*(∑ r ∈ range t,(1/4:ℝ)^r)
  let q : ℕ := 4^t
  have hq : 0 < q := by dsimp [q]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have large : ∀ᶠ n : ℕ in atTop, (c*q+1)/ε ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [large] with n hlarge
  intro A ha ind dense
  let D := (Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)
  have dd (x : ℕ) (hx : x∈D) : 2*n < x ∧ x ≤ 4*n ∧ x%2=1 ∧ x∉A := by
    obtain ⟨hr,hh⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    exact ⟨hl,hu,hh⟩
  have sub : A ∪ D ⊆ Icc 1 (4*n) := by
    apply union_subset ha
    intro x hx
    obtain ⟨hl,hu,_⟩ := dd x hx
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hin (x : ℕ) (hx : x ∈ A ∪ D) (hy : 2*x ∈ A ∪ D) : False := by
    rcases mem_union.mp hy with ay | dy
    · rcases mem_union.mp hx with ax | dx
      · exact ind x ax ay
      · have := (dd x dx).1; have := (mem_Icc.mp (ha ay)).2; omega
    · have := (dd (2*x) dy).2.2.1; omega
  let m := (4*n)/q + 1
  have hlo : 4*n ≤ q*m := (Nat.lt_mul_div_succ _ hq).le
  have hhi : q*m ≤ 4*n+q := by
    dsimp [m]
    rw [Nat.mul_add,Nat.mul_one]
    have h := Nat.div_mul_le_self (4*n) q
    rwa [Nat.mul_comm q, Nat.add_le_add_iff_right]
  have b := cap_layers t m (sub.trans (Icc_subset_Icc_right hlo)) hin
  have hdis : Disjoint A D := disjoint_left.mpr (fun _ hx hd => (dd _ hd).2.2.2 hx)
  rw [card_union_of_disjoint hdis,Nat.cast_add] at b
  have qr : (q:ℝ) = (4:ℝ)^t := by simp [q]
  change (A.card:ℝ)+D.card ≤ c*(4^t*m)+m at b
  rw [← qr] at b
  have hi : (q:ℝ)*m ≤ 4*(n:ℝ)+q := by exact_mod_cast hhi
  have cm := mul_le_mul_of_nonneg_left hi hc
  have big := (div_le_iff₀ he).mp hlarge
  change (c+ε)*(4*n) ≤ A.card at dense
  have bd : (D.card:ℝ) ≤ m-1 := by
    nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]
  have natbd : D.card+1 ≤ m := by exact_mod_cast (show (D.card:ℝ)+1 ≤ m by linarith)
  have bd' : D.card ≤ (4*n)/q := by dsimp [m] at natbd; omega
  change q*D.card ≤ 4*n
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hq).mp bd'

lemma blocked_even {n : ℕ} {A S : Finset ℕ} (hS : S ⊆ A ∩ Icc 1 n)
    (evenS : ∀ x ∈ S, x%2=0)
    (hsum : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A)
    (free : ¬∃ T ⊆ A, T.card = S.card + 1 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x+y ∈ A) :
    n ≤ 2*((S.card+1)*((Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)).card) := by
  classical
  let U := Ioc (2*n) (3*n)
  let D := (Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)
  have obs (x : ℕ) (hx : x ∈ U) (ox : x%2=1) : ∃ d ∈ insert 0 S, x+d ∈ D := by
    have hb := mem_Ioc.mp hx
    by_contra! no
    have yes (d : ℕ) (hd : d ∈ insert 0 S) : x+d ∈ A := by
      have hdn : d ≤ n := by
        rcases mem_insert.mp hd with rfl | hd
        · omega
        · exact (mem_Icc.mp (mem_inter.mp (hS hd)).2).2
      by_contra bad
      have ed : d%2=0 := by
        rcases mem_insert.mp hd with rfl | hs
        · decide
        · exact evenS d hs
      exact no d hd (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by omega,bad⟩)
    have ax : x ∈ A := by simpa using yes 0 (mem_insert_self ..)
    have nx : x ∉ S := by
      intro hxS
      have := (mem_Icc.mp (mem_inter.mp (hS hxS)).2).2
      omega
    apply free
    refine ⟨insert x S, insert_subset ax (hS.trans inter_subset_left),card_insert_of_notMem nx,?_⟩
    intro a ha b hbb ne
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hbb with rfl | hbS
    · exact False.elim (ne rfl)
    · exact yes b (mem_insert_of_mem hbS)
    · rw [add_comm]; exact yes a (mem_insert_of_mem haS)
    · exact hsum a haS b hbS ne
  let z := fun i : ℕ => 2*n+2*i+1
  have obs' (i : ℕ) (hi : i ∈ range ((n+1)/2)) : ∃ d ∈ insert 0 S, z i+d ∈ D := by
    have := mem_range.mp hi
    exact obs (z i) (mem_Ioc.mpr ⟨by dsimp [z]; omega,by dsimp [z]; omega⟩) (by dsimp [z]; omega)
  choose! d hd hD using obs'
  have hh := card_le_card_of_injOn (s := range ((n+1)/2)) (t := (insert 0 S) ×ˢ D)
    (fun i => (d i,z i + d i)) (fun i hi => mem_product.mpr ⟨hd i hi,hD i hi⟩)
    (by intro i hi j hj eq; simp only [Prod.mk.injEq,z] at eq; omega)
  have h0 : 0 ∉ S := fun h => by have := (mem_Icc.mp (mem_inter.mp (hS h)).2).1; omega
  rw [card_range,card_product,card_insert_of_notMem h0] at hh
  change n ≤ 2*((S.card+1)*D.card)
  omega

lemma scale_gap (i : ℕ) (hi : 1 ≤ i) : 8*(i+3) < 4^(i+2) := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [show i+1+2=(i+2)+1 by omega,pow_succ]
    omega

lemma forcing (h1 : H1) (h2 : H2) (j : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Icc 1 N,
      ((1/2:ℝ)*(∑ r ∈ range (j+1), (1/4:ℝ)^r)+ε)*N ≤ A.card →
      ∃ S ⊆ A, S.card=j+2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ A := by
  classical
  induction j with
  | zero =>
    intro ε he
    have large : ∀ᶠ N : ℕ in atTop, 3/ε ≤ (N:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [large] with N hN
    intro A hA dense
    have hn := (div_le_iff₀ he).mp hN
    simp at dense
    have bd : N+5 ≤ 2*A.card := by
      have : (N:ℝ)+5 ≤ 2*(A.card:ℝ) := by nlinarith
      exact_mod_cast this
    obtain ⟨a,ha,b,hb,ne,hab⟩ := erdos_865.variants.k2 ((N+1)/2) A
      (hA.trans (Icc_subset_Icc_right (by omega))) (by omega)
    refine ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),card_pair ne,?_⟩
    intro x hx y hy hxy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | exact hab | simpa [add_comm] using hab
  | succ i ih =>
    apply transfer h1 _ _ (by positivity)
    intro ε he
    filter_upwards [ih ε he, h2 i ε he, odd_holes_budget (i+2) ε he, eventually_ge_atTop 1] with n small step holes hn
    intro A hA ind dense
    have hb := quarter_budgets hA ind
    let c := (1/2:ℝ)*(∑ r ∈ range (i+1), (1/4:ℝ)^r)
    have recu : (1/2:ℝ)*(∑ r ∈ range (i+2), (1/4:ℝ)^r) = 1/2 + c/4 := by
      rw [sum_range_succ']
      simp_rw [pow_succ, ← sum_mul]
      dsimp only [c]
      ring
    change ((1/2:ℝ)*(∑ r ∈ range (i+2), (1/4:ℝ)^r)+ε)*(4*n) ≤ A.card at dense
    have robust (B : Finset ℕ)
        (hB : B ∈ ({A ∩ Icc 1 n, (Icc 1 n).filter (fun x => 4*x∈A)} : Finset (Finset ℕ)))
        (D : Finset ℕ) (hdB : D ⊆ B) (hd : (D.card:ℝ) ≤ ε*n) :
        ∃ S ⊆ B \ D, S.card=i+2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ∈ B \ D := by
      simp only [mem_insert,mem_singleton] at hB
      have sub : B ⊆ Icc 1 n := by
        rcases hB with rfl | rfl
        · exact inter_subset_right
        · exact filter_subset _ _
      have cap : A.card ≤ 2*n+B.card := by
        rcases hB with rfl | rfl
        · exact hb.1
        · exact hb.2
      have capr : (A.card:ℝ) ≤ 2*(n:ℝ)+B.card := by exact_mod_cast cap
      have cd := card_sdiff_add_card_eq_card hdB
      have cr : ((B \ D).card:ℝ)+D.card=B.card := by exact_mod_cast cd
      apply small (B \ D) (sdiff_subset.trans sub)
      rw [recu] at dense
      change (c+ε)*n ≤ _
      nlinarith [mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) n)]
    by_contra free
    obtain ⟨S,hs,eq,sm⟩ := robust (A ∩ Icc 1 n) (mem_insert_self ..) ∅ (empty_subset _) (by simp; positivity)
    simp only [sdiff_empty] at hs sm
    have cover := blocked_translates hs (fun x hx y hy ne => (mem_inter.mp (sm x hx y hy ne)).1)
      (by rw [eq]; exact free)
    rw [eq] at cover
    have few := holes A hA ind dense
    apply free (step A hA ind dense cover few ?_ robust)
    intro hi T hT hcard hsum
    by_contra! noOdd
    have evenT (x : ℕ) (hx : x ∈ T) : x%2=0 := by have := noOdd x hx; omega
    have bound := blocked_even hT evenT hsum (by rw [hcard]; exact free)
    rw [hcard] at bound
    let m := ((Ioc (2*n) (4*n)).filter (fun x => x%2=1 ∧ x∉A)).card
    change n ≤ 2*((i+3)*m) at bound
    change 4^(i+2)*m ≤ 4*n at few
    have hm : 0 < m := by by_contra! hz; rw [show m=0 by omega] at bound; omega
    have gap := Nat.mul_lt_mul_of_pos_right (scale_gap i hi) hm
    nlinarith only [gap,bound,few]

/-- Two elements of layer `r` cannot have their sum in a layer `s`. -/
lemma layer_sum_false {N x y r s : ℕ} (hx1 : x * 4 ^ r ≤ N) (hx2 : N < x * (2 * 4 ^ r))
    (hy1 : y * 4 ^ r ≤ N) (hy2 : N < y * (2 * 4 ^ r))
    (hs1 : (x + y) * 4 ^ s ≤ N) (hs2 : N < (x + y) * (2 * 4 ^ s)) : False := by
  rcases le_or_gt r s with hrs | hrs
  · have hP : 4 ^ r ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hrs
    have h1 : (x + y) * 4 ^ r ≤ (x + y) * 4 ^ s := Nat.mul_le_mul_left _ hP
    nlinarith
  · have hP : 4 ^ (s + 1) ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) hrs
    have h1 : (x + y) * 4 ^ (s + 1) ≤ (x + y) * 4 ^ r := Nat.mul_le_mul_left _ hP
    rw [pow_succ] at h1
    nlinarith

/-- An element lies in at most one layer. -/
lemma layer_unique {N x r s : ℕ} (hrs : r < s) (hr2 : N < x * (2 * 4 ^ r))
    (hs1 : x * 4 ^ s ≤ N) : False := by
  have hP : 4 ^ (r + 1) ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hrs
  have h1 : x * 4 ^ (r + 1) ≤ x * 4 ^ s := Nat.mul_le_mul_left _ hP
  rw [pow_succ] at h1
  nlinarith

/-- Size of one layer. -/
lemma layer_card (N r : ℕ) :
    (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r * N - 1 ≤ ((N / 4 ^ r - N / (2 * 4 ^ r) : ℕ) : ℝ) := by
  have hD : 0 < 4 ^ r := by positivity
  have hDr : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
  have h2 : N / (2 * 4 ^ r) = N / 4 ^ r / 2 := by
    rw [mul_comm, Nat.div_div_eq_div_mul]
  have h3 : N < 4 ^ r * (N / 4 ^ r + 1) := Nat.lt_mul_div_succ N hD
  have h3r : (N : ℝ) < (4 : ℝ) ^ r * ((N / 4 ^ r : ℕ) + 1) := by exact_mod_cast h3
  have h4 : (N : ℝ) / (4 : ℝ) ^ r < ((N / 4 ^ r : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDr]; linarith
  have h5 : N / 4 ^ r / 2 ≤ N / 4 ^ r := Nat.div_le_self _ _
  have h6 : ((N / 4 ^ r / 2 : ℕ) : ℝ) ≤ ((N / 4 ^ r : ℕ) : ℝ) / 2 := Nat.cast_div_le
  rw [h2, Nat.cast_sub h5]
  have h7 : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ r * N = (N : ℝ) / (4 : ℝ) ^ r / 2 := by
    rw [one_div_pow]; field_simp
  rw [h7]
  linarith

/-- The layered set: at most `j + 1` elements of it can have all pairwise sums in it. -/
lemma exists_free (N j : ℕ) :
    ∃ A ⊆ Icc 1 N, (∀ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A) → S.card ≤ j + 1) ∧
      (1 / 2 : ℝ) * (∑ r ∈ range (j + 1), (1 / 4 : ℝ) ^ r) * N - (j + 1) ≤ A.card := by
  classical
  have hmem : ∀ x, x ∈ (range (j + 1)).biUnion (fun r => Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)) ↔
      ∃ r, r < j + 1 ∧ N < x * (2 * 4 ^ r) ∧ x * 4 ^ r ≤ N := by
    intro x
    simp only [mem_biUnion, mem_range, mem_Ioc]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (Nat.div_lt_iff_lt_mul (by positivity)).mp h1,
        (Nat.le_div_iff_mul_le (by positivity)).mp h2⟩
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, hr, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1,
        (Nat.le_div_iff_mul_le (by positivity)).mpr h2⟩
  refine ⟨(range (j + 1)).biUnion (fun r => Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, -, h1, h2⟩ := (hmem x).mp hx
    have hD : 0 < 4 ^ r := by positivity
    rw [mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h1
      · exact h0
    · nlinarith
  · intro S hS hsum
    by_contra hcard
    have hcard' : (range (j + 1)).card < S.card := by
      rw [card_range]; omega
    have hex : ∀ x ∈ S, ∃ r, r < j + 1 ∧ N < x * (2 * 4 ^ r) ∧ x * 4 ^ r ≤ N :=
      fun x hx => (hmem x).mp (hS hx)
    choose! g hg using hex
    have hmaps : ∀ x ∈ S, g x ∈ range (j + 1) := fun x hx => mem_range.mpr (hg x hx).1
    obtain ⟨x, hx, y, hy, hxy, hgxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard' hmaps
    obtain ⟨s, -, hs2, hs1⟩ := (hmem (x + y)).mp (hsum x hx y hy hxy)
    have hx' := hg x hx
    have hy' := hg y hy
    rw [← hgxy] at hy'
    exact layer_sum_false hx'.2.2 hx'.2.1 hy'.2.2 hy'.2.1 hs1 hs2
  · have hdisj : ∀ r ∈ range (j + 1), ∀ s ∈ range (j + 1), r ≠ s →
        Disjoint (Ioc (N / (2 * 4 ^ r)) (N / 4 ^ r)) (Ioc (N / (2 * 4 ^ s)) (N / 4 ^ s)) := by
      intro r _ s _ hrs
      rw [Finset.disjoint_left]
      intro x hxr hxs
      rw [mem_Ioc] at hxr hxs
      have hr2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hxr.1
      have hr1 := (Nat.le_div_iff_mul_le (by positivity)).mp hxr.2
      have hs2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hxs.1
      have hs1 := (Nat.le_div_iff_mul_le (by positivity)).mp hxs.2
      rcases Nat.lt_or_gt_of_ne hrs with h | h
      · exact layer_unique h hr2 hs1
      · exact layer_unique h hs2 hr1
    rw [card_biUnion hdisj]
    simp only [Nat.card_Ioc]
    rw [Nat.cast_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    have hsum : ∑ r ∈ range (j + 1), ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ r * N) - 1) ≤
        ∑ r ∈ range (j + 1), ((N / 4 ^ r - N / (2 * 4 ^ r) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      have := layer_card N r
      linarith
    rw [Finset.sum_sub_distrib] at hsum
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at hsum
    push_cast at hsum ⊢
    linarith

/-- The lower bound for `f`. -/
lemma f_lower (N j : ℕ) :
    (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r) * N - (j + 1) ≤ (f N (j + 2) : ℝ) := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_free N j
  have hne : {m | ∀ A ⊆ Icc 1 N, A.card ≥ m →
      ∃ S ⊆ A, S.card = j + 2 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A}.Nonempty := by
    refine ⟨N + 1, ?_⟩
    intro B hB hcardB
    have := card_le_card hB
    rw [Nat.card_Icc] at this
    omega
  have hmem := Nat.sInf_mem hne
  have hlt : A.card < f N (j + 2) := by
    by_contra hle
    obtain ⟨S, hS, hSc, hSs⟩ := hmem A hA (not_lt.mp hle)
    have := hfree S hS hSs
    omega
  have hsumeq : ∑ r ∈ range (j + 1), (1 / 4 : ℝ) ^ r = 1 + ∑ r ∈ Icc 1 j, (1 / 4 : ℝ) ^ r := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun r => (1 / 4 : ℝ) ^ r) 0 j 1]
    rfl
  rw [← hsumeq]
  have : (A.card : ℝ) ≤ (f N (j + 2) : ℝ) := by exact_mod_cast hlt.le
  linarith

/-- An upper bound for `f` from a forcing threshold. -/
lemma f_upper (N k : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ A ⊆ Icc 1 N, t ≤ (A.card : ℝ) →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A) :
    (f N k : ℝ) ≤ t + 1 := by
  have hle : f N k ≤ ⌈t⌉₊ := by
    apply Nat.sInf_le
    intro A hA hcard
    exact h A hA ((Nat.ceil_le.mp hcard))
  have h1 : (f N k : ℝ) ≤ (⌈t⌉₊ : ℝ) := by exact_mod_cast hle
  have h2 := Nat.ceil_lt_add_one ht
  linarith

/-- Lower bound for every `N` and an eventual upper bound with slack give the asymptotic. -/
lemma equiv_of_bounds (g : ℕ → ℕ) (c K : ℝ) (hc : 0 < c)
    (hlow : ∀ N : ℕ, c * N - K ≤ (g N : ℝ))
    (hup : ∀ ε : ℝ, 0 < ε → ∃ K' : ℝ, ∀ᶠ (N : ℕ) in atTop, (g N : ℝ) ≤ (c + ε) * N + K') :
    (fun N ↦ (g N : ℝ)) ~[atTop] (fun N ↦ c * N) := by
  rw [IsEquivalent, isLittleO_iff]
  intro δ hδ
  obtain ⟨K', hK'⟩ := hup (δ * c / 2) (by positivity)
  have hev : ∀ᶠ (N : ℕ) in atTop, (2 * (|K| + |K'|) / (δ * c) : ℝ) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hK', hev] with N hN1 hN2
  have hδc : 0 < δ * c := by positivity
  have hN3 : 2 * (|K| + |K'|) ≤ δ * c * N := by
    rw [div_le_iff₀ hδc] at hN2; linarith
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlow' := hlow N
  have hKa := le_abs_self K
  have hKb := le_abs_self K'
  have hKc := abs_nonneg K
  have hKd := abs_nonneg K'
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * N), abs_le]
  constructor <;> nlinarith

theorem main : H1 → H2 → type_of% @Erdos865.erdos_865.variants.sos := by
  intro h1 h2 k hk
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  rw [show j+2-2=j by omega]
  let c := (1/2:ℝ)*(1+∑ r ∈ Icc 1 j, (1/4:ℝ)^r)
  have hc : 0 < c := by dsimp [c]; positivity
  refine equiv_of_bounds (fun N => f N (j+2)) c (j+1) hc (fun N => f_lower N j) ?_
  have eq : (1/2:ℝ)*(∑ r ∈ range (j+1), (1/4:ℝ)^r) = c := by
    rw [sum_range_succ',pow_zero,add_comm]
    dsimp only [c]
    congr 2
    rw [Finset.range_eq_Ico,Finset.sum_Ico_add' (fun r => (1/4:ℝ)^r) 0 j 1]
    rfl
  intro ε he
  refine ⟨1,?_⟩
  filter_upwards [forcing h1 h2 j ε he] with N h
  rw [eq] at h
  exact f_upper N (j+2) ((c+ε)*N) (by positivity) h

end OMA.R_Erdos865_erdos_865_variants_sos_R3
