import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1


/-!
The finite-support abundance gap of @Dolcruz (#50168), for the exponent-five core.
The original exact enumeration and mathematical approach are in desk notes
#237767 and #238343–238345. Here each remaining chain is charged to a distinct
unspent prefix prime or a ternary valuation. A geometric estimate controls the
Mersenne chains, so one explicit rational bound certifies each discarded prefix.
The remaining prefixes are checked by the Lean kernel using modular divisibility
tests and a decomposed Boolean replay.
-/

/-! Accounting for unused predecessor labels in the prefix search for OMA #50168. -/
namespace OMA.SupportGap
open Finset
open scoped Classical

def cost (p r : ℕ) := (p+1).factorization r
def free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p+1
def leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p+1
def pure (p : ℕ) : Prop := ∃ i : ℕ, p+1=2^i

theorem label_facts {P : Finset ℕ} (h : ∀ r, 3<r →
    (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) {r : ℕ} (hr : r.Prime) (hr3 : 3<r) :
    (∀ p∈P, r∣p+1 → r∈P) ∧ (∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) := by
  have hb := h r hr3
  have cap : (∑ p∈P,cost p r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos {p : ℕ} (hd : r∣p+1) : 0<cost p r :=
    hr.factorization_pos_of_dvd (by omega) hd
  constructor
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have low := single_le_sum (f:=fun t : ℕ => cost t r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp q hq hdp hdq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have c := sum_le_sum_of_subset_of_nonneg (f:=fun t => cost t r) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at c
    have a := pos hdp
    have b := pos hdq
    omega

/-- Each non-Mersenne leaf either consumes one of the remaining ternary valuations
or uses an ordinary prefix prime that no other successor, even in the prefix, uses. -/
theorem resource_bound {P X : Finset ℕ} (hX : X⊆P)
    (budget : (∑ p∈P,cost p 3) ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) :
    ((leaves (P \ X)).filter fun p => ¬pure p).card + (∑ p∈X,cost p 3)
      ≤ (free X).card + 4 := by
  classical
  let T := P \ X
  let L := (leaves T).filter fun p => ¬pure p
  let D := L.filter fun p => 3∣p+1
  let O := L.filter fun p => ¬3∣p+1
  have hTL {p : ℕ} (hp : p∈L) : p∈T := (mem_filter.mp (mem_filter.mp hp).1).1
  have hOP {p : ℕ} (hp : p∈O) : p∈P := (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1
  have unused (p : ℕ) (hp : p∈O) : ∃ r∈free X, r.Prime ∧ 3<r ∧ r∣p+1 := by
    obtain ⟨hL,h3⟩ := mem_filter.mp hp
    obtain ⟨hleaf,hn⟩ := mem_filter.mp hL
    obtain ⟨hT,nt⟩ := mem_filter.mp hleaf
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1) with yes | ⟨r,rp,rd,ro⟩
    · exact (hn yes).elim
    have r2 : r≠2 := by rintro rfl; exact absurd ro (by decide)
    have r3 : r≠3 := by rintro rfl; exact h3 rd
    have large : 3<r := by have := rp.two_le; omega
    obtain ⟨inside,uniq⟩ := label_facts labels rp large
    have rP := inside p (hOP hp) rd
    have rX : r∈X := by
      by_contra hn
      exact nt r (mem_sdiff.mpr ⟨rP,hn⟩) rd
    refine ⟨r,mem_filter.mpr ⟨rX,?_⟩,rp,large,rd⟩
    intro q hq qd
    exact (mem_sdiff.mp hT).2 (uniq q (hX hq) p (hOP hp) qd rd ▸ hq)
  let f (p : ℕ) := if hp : p∈O then (unused p hp).choose else 0
  have spec (p : ℕ) (hp : p∈O) : f p∈free X ∧ (f p).Prime ∧ 3<f p ∧ f p∣p+1 := by
    simpa only [f,dif_pos hp] using (unused p hp).choose_spec
  have hO : O.card ≤ (free X).card := by
    apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
    intro p hp q hq eq
    obtain ⟨_,pr,gt,dv⟩ := spec p hp
    exact (label_facts labels pr gt).2 p (hOP hp) q (hOP hq) dv (eq ▸ (spec q hq).2.2.2)
  have hD : D.card ≤ ∑ p∈D,cost p 3 := by
    calc
      D.card = ∑ _p∈D, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
  have dis : Disjoint D X := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).2
  have sub : D ∪ X ⊆ P := union_subset (fun _ hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1) hX
  have hs := (sum_le_sum_of_subset_of_nonneg (f:=fun p => cost p 3) sub (fun _ _ _ => Nat.zero_le _)).trans budget
  rw [sum_union dis] at hs
  have hc : D.card + O.card = L.card := card_filter_add_card_filter_not ..
  change L.card + _ ≤ _
  omega

end OMA.SupportGap


/-! A product bound for prime successor sets with no repeated supplier. -/

namespace OMA.SupportGap
open Finset
open scoped Classical

theorem tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ T, ((p:ℚ)+1)/p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1), ((p:ℚ)+1)/(p-1) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1)
  let U := T \ L
  let C (p : ℕ) := ((p:ℚ)+1)/(p-1)
  let A (p : ℕ) := (p:ℚ)/(p-1)
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have choice (p : ℕ) : ∃ r, p ∈ U → r ∈ T ∧ r ∣ p+1 := by
    by_cases h : p ∈ U
    · obtain ⟨ht,hl⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬r ∣ p+1 := fun H => hl (mem_filter.mpr ⟨ht,H⟩)
      push Not at hn
      obtain ⟨r,hr,hd⟩ := hn
      exact ⟨r,fun _ => ⟨hr,hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using choice
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu he
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2
      (he ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (hf p hp).1
  have hpos (p) (ht : p ∈ T) : (3:ℚ) < p := by exact_mod_cast (hp p ht).2
  have apos (p) (ht : p ∈ T) : 0 < A p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have cpos (p) (ht : p ∈ T) : 0 < C p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have edge (p) (hu : p ∈ U) : C p ≤ A (f p) := by
    obtain ⟨hr,hd⟩ := hf p hu
    obtain ⟨hprime,hn⟩ := hp p (hUT hu)
    obtain ⟨rprime,rn⟩ := hp _ hr
    have op := hprime.odd_of_ne_two (by omega)
    have or' := rprime.odd_of_ne_two (by omega)
    have evenp : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := op; omega
    have div := Nat.Coprime.mul_dvd_of_dvd_of_dvd or'.coprime_two_left evenp hd
    have hs : (2:ℚ)*(f p) ≤ p+1 := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < p+1) div
    apply (div_le_div_iff₀ (by linarith [hpos p (hUT hu)]) (by linarith [hpos _ hr])).mpr
    nlinarith
  have hcharge : (∏ p ∈ U, C p) ≤ ∏ p ∈ T, A p := calc
    _ ≤ ∏ p ∈ U, A (f p) := prod_le_prod (fun p hu => (cpos p (hUT hu)).le) edge
    _ = ∏ r ∈ U.image f, A r := (prod_image inj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le himg (fun r hr => (apos r (himg hr)).le)
      (fun r hr _ => (le_div_iff₀ (by linarith [hpos r hr])).mpr (by linarith))
  have hmass : (∏ p ∈ T, ((p:ℚ)+1)/p) * (∏ p ∈ T, A p) = ∏ p ∈ T, C p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p ht
    dsimp [A,C]
    field_simp [show (p:ℚ)≠0 by linarith [hpos p ht], show (p:ℚ)-1≠0 by linarith [hpos p ht]]
  apply (le_of_mul_le_mul_right _ (prod_pos apos))
  change _ ≤ (∏ p ∈ L, C p) * ∏ p ∈ T, A p
  rw [hmass, ← prod_sdiff (f:=C) hLT, mul_comm (∏ _ ∈ T\L, _)]
  exact mul_le_mul_of_nonneg_left hcharge (prod_nonneg fun p hl => (cpos p (hLT hl)).le)

/-- Each ordinary prime is available for at most one successor in the original valuation ledger. -/
theorem ledger_unique {P : Finset ℕ} (hpr : ∀ p∈P, p.Prime ∧ 3<p)
    (hv : ∀ r, 3<r → (∑ p∈P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q := by
  classical
  intro r hr p hp q hq hd he
  by_contra hne
  have hw := hv r (hpr r hr).2
  rw [if_pos hr] at hw
  have hw₁ := (hpr r hr).1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) hd
  have hw₂ := (hpr r hr).1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) he
  have sub : ({p,q} : Finset ℕ) ⊆ P := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (t+1).factorization r)
    sub (fun _ _ _ => Nat.zero_le _)
  simp [hne] at sum
  omega

/-- The original ledger therefore supplies the tail bound for every subset of the support. -/
theorem ledger_tail {P T : Finset ℕ} (hTP : T ⊆ P) (hpr : ∀ p∈P, p.Prime ∧ 3<p)
    (hv : ∀ r, 3<r → (∑ p∈P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    (∏ p ∈ T, ((p:ℚ)+1)/p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1), ((p:ℚ)+1)/(p-1) :=
  tail_bound T (fun p hp => hpr p (hTP hp)) (fun r hr p hp q hq =>
    ledger_unique hpr hv r (hTP hr) p (hTP hp) q (hTP hq))

end OMA.SupportGap


/-! A uniform weight bound for a finite family of Mersenne numbers above a cutoff. -/

namespace OMA.SupportGap
open Finset

theorem mersenne_tail (M : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hlo : ∀ p ∈ M, m ≤ p) (hpow : ∀ p ∈ M, ∃ i : ℕ, p+1=2^i) :
    (∏ p ∈ M, ((p:ℚ)+1)/(p-1)) ≤ ((m:ℚ)+1)/(m-3) := by
  induction M using Finset.induction_on_min generalizing m with
  | empty =>
    simp only [prod_empty]
    have h : (5:ℚ) ≤ m := by exact_mod_cast hm
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | insert p M hmin ih =>
    have hp : p ∉ M := fun h => (lt_irrefl p) (hmin p h)
    have hmp := hlo p (mem_insert_self ..)
    obtain ⟨i,hi⟩ := hpow p (mem_insert_self ..)
    have gap (q : ℕ) (hq : q∈M) : 2*p+1 ≤ q := by
      obtain ⟨j,hj⟩ := hpow q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      have exp : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
      rw [pow_succ] at hle
      omega
    have htail := ih (2*p+1) (by omega) gap (fun q hq => hpow q (mem_insert_of_mem hq))
    rw [prod_insert hp]
    have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
    have p5 : (m:ℚ) ≤ p := by exact_mod_cast hmp
    have hfrac : 0 ≤ ((p:ℚ)+1)/(p-1) := div_nonneg (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left htail hfrac).trans
    push_cast
    calc
      _ ≤ ((p:ℚ)+1)/(p-3) := by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
        nlinarith
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

def abundance (X : Finset ℕ) : ℚ := ∏ p∈X, ((p:ℚ)+1)/p
def ternary (X : Finset ℕ) := ∑ p∈X,cost p 3
def tailCap (m c : ℕ) : ℚ := (((m:ℚ)+1)/(m-1))^c * (((m:ℚ)+1)/(m-3))

/-- A single rational expression bounds all completions, regardless of their length. -/
theorem coarse_tail {P X : Finset ℕ} (hX : X⊆P) (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
    abundance (P\X) ≤ tailCap m ((free X).card + (4-ternary X)) := by
  classical
  let T := P\X
  let L := leaves T
  let M := L.filter pure
  let D := L.filter fun p => ¬pure p
  let C := fun p : ℕ => ((p:ℚ)+1)/(p-1)
  have hLT : L ⊆ T := filter_subset _ _
  have hTL : T ⊆ P := sdiff_subset
  have hpath : abundance T ≤ ∏ p∈L,C p := ledger_tail hTL hp labels
  have hM := mersenne_tail M m hm (fun p hp => hlo p (hLT (mem_filter.mp hp).1))
    (fun _ hp => (mem_filter.mp hp).2)
  have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
  have hle {p : ℕ} (hp : p∈L) : C p ≤ C m := by
    have hmp : (m:ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    dsimp [C]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have cp {p : ℕ} (hp : p∈L) : 0 ≤ C p := by
    have hmp : (m:ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
    exact div_nonneg (by linarith) (by linarith)
  have one : 1 ≤ C m := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
  have count := resource_bound hX budget labels
  change D.card + ternary X ≤ (free X).card + 4 at count
  have bx := (sum_le_sum_of_subset_of_nonneg (f:=fun p => cost p 3) hX
    (fun _ _ _ => Nat.zero_le _)).trans budget
  change ternary X ≤ 4 at bx
  have hD : (∏ p∈D,C p) ≤ (C m)^((free X).card + (4-ternary X)) := calc
    _ ≤ ∏ _p∈D, C m := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1)
      (fun p hp => hle (mem_filter.mp hp).1)
    _ = (C m)^D.card := by simp
    _ ≤ _ := pow_le_pow_right₀ one (by omega)
  have split : (∏ p∈M,C p)*(∏ p∈D,C p) = ∏ p∈L,C p := prod_filter_mul_prod_filter_not _ _ _
  rw [← split] at hpath
  calc
    _ ≤ _ := hpath
    _ = (∏ p∈D,C p)*(∏ p∈M,C p) := mul_comm _ _
    _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
      (pow_nonneg (by linarith : 0 ≤ C m) _)

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

def D : ℕ := 2^128

def strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
  ((D+1 : ℕ):ℚ) * s * abundance T < (D:ℚ) * t

theorem abundance_split {p : ℕ} {T : Finset ℕ} (hp : p∈T) :
    abundance T = (((p:ℚ)+1)/p) * abundance (T.erase p) := by
  exact (Finset.mul_prod_erase _ _ hp).symm

theorem abundance_ge_one {T : Finset ℕ} (hp : ∀ p∈T,0<p) : 1 ≤ abundance T := by
  apply Finset.one_le_prod
  intro p h
  have h' : (0:ℚ) < p := by exact_mod_cast hp p h
  exact (le_div_iff₀ h').mpr (by linarith)

/-- Any completion below the target enforces a lower bound on the next prime. -/
theorem quotient_lower {T : Finset ℕ} {p s t : ℕ} (hp : p∈T)
    (pos : ∀ q∈T,0<q) (hs : 0<s) (sub : (s:ℚ) * abundance T < t) :
    s/(t-s)+1 ≤ p := by
  have ap := abundance_ge_one pos
  have sp : (s:ℚ) ≤ s * abundance T := by
    simpa using mul_le_mul_of_nonneg_left ap (show (0:ℚ) ≤ s by positivity)
  have st : s<t := by exact_mod_cast sp.trans_lt sub
  have ppos : (0:ℚ) < p := by exact_mod_cast pos p hp
  have tail := abundance_ge_one (T:=T.erase p) (fun q hq => pos q (mem_of_mem_erase hq))
  rw [abundance_split hp] at sub
  have fac : (0:ℚ) ≤ ((p:ℚ)+1)/p := by positivity
  have lb := mul_le_mul_of_nonneg_left
    (show ((p:ℚ)+1)/p ≤ ((p:ℚ)+1)/p * abundance (T.erase p) by
      simpa using mul_le_mul_of_nonneg_left tail fac) (show (0:ℚ) ≤ s by positivity)
  have sineq := lb.trans_lt sub
  rw [← mul_div_assoc, div_lt_iff₀ ppos] at sineq
  have num : (s:ℚ) < (t-s:ℕ)* (p:ℚ) := by rw [Nat.cast_sub st.le]; nlinarith
  have hn : s < p*(t-s) := by rw [mul_comm]; exact_mod_cast num
  exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt st)).mpr hn

/-- The cross-multiplied bound uses only natural-number arithmetic. -/
theorem coarse_cut {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t m c : ℕ} (cm : c = (free X).card+(4-ternary X)) (hm : 5 ≤ m)
    (hlo : ∀ q∈P\X, m ≤ q)
    (cap : (D+1)*s*(m+1)^(c+1) < D*t*(m-1)^c*(m-3)) :
    strictGap s t (P\X) := by
  have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
  have cv : (((D:ℚ)+1)*s*((m:ℚ)+1)^(c+1)) < (D:ℚ)*t*((m:ℚ)-1)^c*((m:ℚ)-3) := by
    have m1 : 1 ≤ m := by omega
    have m3 : 3 ≤ m := by omega
    exact_mod_cast cap
  have den1 : (0:ℚ)<((m:ℚ)-1)^c := pow_pos (by linarith) _
  have den2 : (0:ℚ)<((m:ℚ)-3) := by linarith
  have cmp : ((D:ℚ)+1)*s*tailCap m c < (D:ℚ)*t := by
    rw [tailCap,div_pow,div_mul_div_comm,← mul_div_assoc,div_lt_iff₀ (mul_pos den1 den2)]
    rw [pow_succ] at cv
    linarith only [show (((D:ℚ)+1)*s)*(((m:ℚ)+1)^c*((m:ℚ)+1)) <
      (D:ℚ)*t*(((m:ℚ)-1)^c*((m:ℚ)-3)) by linarith only [cv]]
  have ub := coarse_tail hX hpr budget labels hm hlo
  rw [← cm] at ub
  unfold strictGap
  push_cast
  exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans_lt cmp

/-- One replay step, expressed independently of the data structure for its certificate. -/
theorem complete_step {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t B minP c : ℕ} (hs : 0<s) (cm : c = (free X).card+(4-ternary X))
    (small : (D+1)*s < D*t) (B5 : 5 ≤ B)
    (cap : (D+1)*s*(B+1)^(c+1) < D*t*(B-1)^c*(B-3))
    (lb : ∀ p∈P\X,minP ≤ p)
    (child : ∀ p∈P\X, (∀ q∈P\X,p≤q) → max minP (s/(t-s)+1) ≤ p → p<B →
      ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) < (t*p:ℕ) →
      strictGap (s*(p+1)) (t*p) (P\insert p X))
    (sub : (s:ℚ)*abundance (P\X) < t) : strictGap s t (P\X) := by
  classical
  let T := P \ X
  have hTP : T ⊆ P := sdiff_subset
  rcases (T.eq_empty_or_nonempty) with empty | ne
  · change strictGap s t T
    simpa [strictGap,empty,abundance] using (show (((D+1)*s:ℕ):ℚ)<((D*t:ℕ):ℚ) by exact_mod_cast small)
  let p := T.min' ne
  have pm : p∈T := min'_mem _ _
  have least : ∀ q∈T,p≤q := fun q hq => min'_le _ _ hq
  by_cases b : B ≤ p
  · exact coarse_cut hX hpr budget labels cm B5 (fun q hq => b.trans (least q hq)) cap
  have npos (q) (hq : q∈T) : 0<q := by have := (hpr q (hTP hq)).2; omega
  have pl := quotient_lower pm npos hs sub
  have pe : P \ insert p X = T.erase p := by ext z; simp [T, and_assoc, and_comm]
  have posp : (0:ℚ)<p := by exact_mod_cast npos p pm
  have wt : (s:ℚ)*abundance T*(p:ℚ) = ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) := by
    rw [pe,abundance_split pm]
    push_cast
    field_simp
  have ch := child p pm least (max_le (lb p pm) pl) (lt_of_not_ge b) (by
    rw [← wt, Nat.cast_mul]
    exact mul_lt_mul_of_pos_right sub posp)
  unfold strictGap at ch ⊢
  change (((D+1:ℕ):ℚ)*s*abundance T) < _
  apply (mul_lt_mul_iff_left₀ posp).mp
  rw [Nat.cast_mul t p] at ch
  linarith only [show (((D+1:ℕ):ℚ)) * ((s:ℚ)*abundance T*(p:ℚ)) < (D:ℚ) * ((t:ℚ)*(p:ℚ)) by
    rw [wt]; simpa only [mul_assoc] using ch]

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

theorem update_labels {labels : List ℕ} {p : ℕ} {X : Finset ℕ}
    (ld : labels.Nodup) (leq : labels.toFinset = free X) (pX : p∉X)
    (newFree : free (insert p X) = insert p ((free X).filter (fun r => ¬r∣p+1))) :
    let ls := p::labels.filter (fun r => (p+1)%r != 0)
    ls.Nodup ∧ ls.toFinset = free (insert p X) := by
  intro ls
  have pn : p∉labels := by
    intro hp
    have h : p∈labels.toFinset := List.mem_toFinset.mpr hp
    exact pX (mem_filter.mp (leq ▸ h)).1
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun hm => pn (List.mem_filter.mp hm).1,ld.filter _⟩
  · rw [newFree,← leq]
    ext r
    simp [ls,Nat.dvd_iff_mod_eq_zero]

theorem budget_update {X : Finset ℕ} {p j : ℕ} (pX : p∉X)
    (hj : j = cost p 3) :
    4-ternary X-j = 4-ternary (insert p X) := by
  simp only [ternary, sum_insert pX,hj]
  omega

theorem init_lower {P : Finset ℕ} (hpr : ∀ p∈P,p.Prime ∧ 3<p) : ∀ p∈P,5≤p := by
  intro p hp
  obtain ⟨pr,gt⟩ := hpr p hp
  have ne : p≠4 := by rintro rfl; exact absurd pr (by decide)
  omega

theorem original_gap {P : Finset ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (pass : (128:ℚ)*abundance P < 243 → strictGap 128 243 P) :
    let S := 128*∏ p∈P,(p+1)
    let K := 243*∏ p∈P,p
    S<K → (2^128+1)*S < 2^128*K := by
  intro S K less
  have pos : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
  have aeq : abundance P = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [abundance,prod_div_distrib]
  have ss : (S:ℚ) = 128*∏ p∈P,((p:ℚ)+1) := by simp [S]
  have kk : (K:ℚ) = 243*∏ p∈P,(p:ℚ) := by simp [K]
  have lessR : (S:ℚ)<K := by exact_mod_cast less
  rw [ss,kk] at lessR
  have gap := pass (by rwa [aeq,← mul_div_assoc,div_lt_iff₀ pos])
  unfold strictGap at gap
  rw [aeq,← mul_div_assoc,div_lt_iff₀ pos] at gap
  have goalR : (((D+1:ℕ):ℚ))*S < (D:ℚ)*K := by
    rw [ss,kk]
    simpa only [mul_assoc, Nat.cast_ofNat] using gap
  exact_mod_cast goalR

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

/-- The least unexamined prime uses only as-yet unused primes from the examined prefix. -/
theorem nextfactor {P X : Finset ℕ} {p : ℕ} (hx : X ⊆ P)
    (hpr : ∀ q ∈ P, q.Prime ∧ 3<q) (budget : (∑ q∈P,cost q 3) ≤ 4)
    (labels : ∀ r, 3<r → (∑ q∈P,cost q r) ≤ if r∈P then 1 else 0)
    (hp : p ∈ P \ X) (hmin : ∀ q ∈ P \ X, p ≤ q) :
    ∃ U ⊆ free X, ∃ i j : ℕ, U = (free X).filter (fun r => r ∣ p+1) ∧ j=cost p 3 ∧
      0 < i ∧ j+(∑ q∈X,cost q 3) ≤ 4 ∧
      p+1 = 2^i*3^j*(∏ r∈U,r) := by
  classical
  let U := (p+1).primeFactors.filter fun r => 3 < r
  obtain ⟨hpP,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨pp,p3⟩ := hpr p hpP
  have oddp := pp.odd_of_ne_two (by omega)
  have two : 2 ∣ p+1 := by obtain ⟨u,hu⟩ := oddp; omega
  have inside {r : ℕ} (hu : r∈U) : r∈free X ∧ cost p r=1 := by
    obtain ⟨hr,r3⟩ := mem_filter.mp hu
    have prime := Nat.prime_of_mem_primeFactors hr
    have dv := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨forced,uniq⟩ := label_facts labels prime r3
    have rP := forced p hpP dv
    have dv₂ := (prime.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd two dv
    have le := Nat.le_of_dvd (by omega : 0<p+1) dv₂
    have rX : r∈X := by
      by_contra hn
      have := hmin r (mem_sdiff.mpr ⟨rP,hn⟩)
      omega
    have u := labels r r3
    rw [if_pos rP] at u
    have l := single_le_sum (f:=fun q => cost q r) (fun _ _ => Nat.zero_le _) hpP
    have pos : 0<cost p r := prime.factorization_pos_of_dvd (by omega) dv
    refine ⟨mem_filter.mpr ⟨rX,?_⟩,by omega⟩
    intro q hq hd
    exact hpX (uniq q (hx hq) p hpP hd dv ▸ hq)
  have identified : U = (free X).filter (fun r => r ∣ p+1) := by
    ext r
    constructor
    · intro hr
      exact mem_filter.mpr ⟨(inside hr).1,Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1⟩
    · intro hr
      obtain ⟨hf,dv⟩ := mem_filter.mp hr
      obtain ⟨pr,gt⟩ := hpr r (hx (mem_filter.mp hf).1)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  refine ⟨U,fun _ hr => (inside hr).1,cost p 2,cost p 3,identified,rfl,
    Nat.prime_two.factorization_pos_of_dvd (by omega) two,?_,?_⟩
  · have sub : insert p X ⊆ P := insert_subset hpP hx
    have h := (sum_le_sum_of_subset_of_nonneg (f:=fun q => cost q 3) sub (fun _ _ _ => Nat.zero_le _)).trans budget
    rwa [sum_insert hpX] at h
  · let S := insert 2 (insert 3 U)
    have cover : (p+1).primeFactors ⊆ S := by
      intro r hr
      by_cases h : 3<r
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr,h⟩))
      · have low := (Nat.prime_of_mem_primeFactors hr).two_le
        rcases (by omega : r=2 ∨ r=3) with rfl | rfl <;> simp [S]
    have n3 : 3 ∉ U := fun h => (lt_irrefl 3) (mem_filter.mp h).2
    have n2 : 2 ∉ insert 3 U := by
      simp only [mem_insert, Nat.reduceEqDiff, false_or]
      exact fun h => (by have := (mem_filter.mp h).2; omega)
    calc
      p+1 = ∏ r∈(p+1).primeFactors,r^cost p r := Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ r∈S,r^cost p r := by
        apply prod_subset cover
        intro r _ hr
        have hz : (p+1).factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa using hr)
        simp [cost,hz]
      _ = _ := by
        unfold S
        rw [prod_insert n2,prod_insert n3,mul_assoc]
        have eq : (∏ r∈U,r^cost p r) = ∏ r∈U,r :=
          prod_congr rfl (fun r hr => by simp [(inside hr).2])
        rw [eq]

/-- The inserted prime becomes a free label and the labels supplied to it are spent. -/
theorem free_insert {X U : Finset ℕ} {p : ℕ} (hpp : p.Prime) (h3 : 3 < p)
    (hX : ∀ q ∈ X, q.Prime ∧ 3<q ∧ q<p)
    (idU : U = (free X).filter fun r => r ∣ p+1) :
    free (insert p X) = insert p (free X \ U) := by
  classical
  have no (q : ℕ) (hq : q ∈ insert p X) : ¬p ∣ q+1 := by
    rcases mem_insert.mp hq with rfl | hq
    · intro h
      exact hpp.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp (by simpa [add_comm] using h))
    · obtain ⟨pr,gt,lt⟩ := hX q hq
      obtain ⟨u,hu⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := pr.odd_of_ne_two (by omega)
      intro dvd
      have := Nat.le_of_dvd (by omega : 0 < q+1) dvd
      omega
  ext r
  by_cases hr : r=p
  · subst r
    exact iff_of_true (mem_filter.mpr ⟨mem_insert_self ..,no⟩) (mem_insert_self ..)
  · simp only [idU,free,mem_filter,forall_mem_insert]
    simp only [mem_insert,hr,false_or,mem_sdiff,mem_filter]
    tauto

end OMA.SupportGap


/-! Numerical forest replay for the odd exponent-five branch of Erdős 1052.
The search is based on the algorithm contributed by @Dolcruz. -/
namespace OMA.SupportGap

def capOK (m s t c : ℕ) : Bool :=
  decide ((2^128+1)*s*(m+1)^(c+1) < 2^128*t*(m-1)^c*(m-3))

def capCeiling (s t c : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => if capOK m s t c then m else capCeiling s t c n (2*m)

/-- Enumerate odd products of a subset, discarding those above the ceiling. -/
def supportProducts (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | r :: rs, u =>
    supportProducts B rs u ++
      (if 2*(u*r) ≤ B+1 then supportProducts B rs (u*r) else [])

/-- Repeated squaring with a fixed number of binary digits. -/
def fermatAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v
  | k+1, a, e, v => fermatAux p k (a*a%p) (e/2) (if e%2=0 then v else v*a%p)

/-- A prime has no nontrivial common divisor with any of the fixed integers. -/
def coprimeOrDivides (p v : ℕ) : Bool :=
  let g := p.gcd v
  g == 1 || g == p

def possiblePrime (p : ℕ) : Bool :=
  let g := p.gcd 301885879036580993591969405800184654295847669019550178277685145281712104931658547038172977798214778754137435391861821189011153134792730731026192638745086689990850574330734542560727918868864693691274781772270682172501824404487609795813452557403980466442433083317733050113496439888234684042261354333005537470551856134517888806158353623308355158998132388994007488604559738947106418496227665151076893278411521377890079117161074450415076563181817700705629323260606250618187547182385811631342510063226214562541214935094055901333939875479132721166133285643996687033185075717773495416896279807774283472596581427662586539397253925640332125820631752914819476960444517917713656536453854426968320139296540774355560687044184119575905582216094013525162161964130872857042011458463015574985070019701925397342051888271841319176383661828019267351805600450150369669782990384346902020601501413497775877504979072926233029024137706846910174547700250433351479904665987006362986232660622895869106079270328914181853361093760677280311700158187343983579071869694577948650196951844389151266373138084920713666618154581587586443271713807977154712219826797152831065531184439861425306869357383345409681515955101064263532752871196438481347035070329997928360771798250123669267245864801080029219307310359745269616259886351734732069710128050263365235780898186283302733796889101445915387692478681939190370426522880910271127604886669022424518124928396946461269258849027246393414568767201401384277014822822687308725415337578475449596815854156267628257384013806162837447977464280755958165728565031128361794041329468119790460259251616250564691385081572585771467571408857121335620203979826303156135069832570067671232263189156213946971383928747938480203883926125082906478187242151946678974833059877868923437803561669510417813590793519740912917206533314752560148913981996405818235310648992566715606296737609414155461387045065777124240246624593243752113748354846195987696078765012623179722279135844792502988842278438758521341363311213459914375992365296827034705195364095168582291023335026838650989390816499604419052224800907575390852880648422833103856576356003707403311326665546914275254591061812318095650018366985725768953976920349462450835586497822458783610021193610540417371869068338542906911951415291744155983909288356136016441397384709884279457123766877999692697932117459275767081588562837589520742951873678539643804146821166370057190883220695850671431208378438797480689220552138940776826100504531318099485927685257608431283018952714144110854932815023772176942042442938111461191417241429300533544587724502602853133078838403490765218786742863251760649216610221337602007955621429134402404097731470895528194228895317901899120601388579499429269941388821199242144152080549531402308142712071338067271007314578213704219565240092606136782986974081930196708041612990924062013563940866364018251061067087681680805977027674070039693664058959784161675323374774469003522716511983965453716096606034170219765584360610849386525948674251106139604203963997536558066675493227590094410029699957495641553499693545017111866118641527513036777515016383974221182121448051678204143009011728472351823765739252228346856822614213362708204882339222000476945055
  g == 1 || (g == p && ([1246493179049640193009455302531694877002234378393171879356372899295259646001383779010773225176760193520186515767104491536187474693262120851838115988726119579871652749815855364767619401630933324872990476795834641548344807584292111525323651853045524230639340508240932152321379288805612845844864101103056575860662791568317648277331638867267268709088826318108345772654451392563584808927825267516495568695315720197332039871332340464731426936010679115647635,3152282691268621198963526090759539864471990437817047289705772654872587638894228624145558500284888149820374061962629600732127301508999543,1618470090055063675898499088035648211405638463,22587872778997] : List ℕ).all (coprimeOrDivides p))

/-- The interval of binary exponents is trimmed using floor logarithms. -/
def powersFor (low B u : ℕ) : List ℕ :=
  let start := max 1 (low.log2 - u.log2)
  let stop := ((B+1)/u).log2 + 1
  (List.range (stop-start)).map (fun k => 2^(start+k)*u-1)

def options (low B budget : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (supportProducts B labels 1).flatMap fun v =>
    (List.range (budget+1)).flatMap fun j =>
      ((powersFor low B (v*3^j)).filter fun p =>
        low ≤ p && p ≤ B && p != 31 && p != 61 && possiblePrime p).map fun p => (p,j)

def replay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, s, t, minP, budget, labels =>
    if t ≤ s then true else
    if (2^128+1)*s ≥ 2^128*t then false else
    let low := max minP (s/(t-s)+1)
    let c := labels.length + budget
    if capOK low s t c then true else
    let B := capCeiling s t c 128 low
    capOK B s t c && (options low B budget labels).all fun pj =>
      replay fuel (s*(pj.1+1)) (t*pj.1) (pj.1+1) (budget-pj.2)
        (pj.1 :: labels.filter (fun r => (pj.1+1)%r != 0))

end OMA.SupportGap


namespace OMA.SupportGap

theorem mem_supportProducts {B : ℕ} (labels : List ℕ) (test : ℕ → Bool)
    (pos : ∀ r ∈ labels, 0 < r) (u : ℕ)
    (leB : 2*(u*(labels.filter test).prod) ≤ B+1) :
    u*(labels.filter test).prod ∈ supportProducts B labels u := by
  induction labels generalizing u with
  | nil => simp [supportProducts]
  | cons r rs ih =>
    have prs : ∀ x ∈ rs, 0 < x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    by_cases hr : test r = true
    · simp [hr,← Nat.mul_assoc] at leB ⊢
      have pv : 0 < (rs.filter test).prod := List.prod_pos (fun x hx =>
        prs x (List.mem_filter.mp hx).1)
      have small := Nat.le_mul_of_pos_right (u*r) pv
      have full : 2*((u*r)*(rs.filter test).prod) ≤ B+1 := by simpa only [Nat.mul_assoc] using leB
      have hbound : 2*(u*r) ≤ B+1 := (Nat.mul_le_mul_left 2 small).trans full
      exact List.mem_append_right _ (by simpa only [if_pos hbound] using ih prs (u*r) full)
    · simp [hr] at leB ⊢
      exact List.mem_append_left _ (ih prs u leB)

private theorem log2_mul_pow (u i : ℕ) (hu : 0<u) :
    Nat.log 2 (2^i*u) = Nat.log 2 u + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm (2^i) 2 u,
      Nat.log_mul_base (by decide) (by positivity), ih]
    omega

theorem mem_powersFor {p low B u i : ℕ} (hu : 0<u) (hi : 1 ≤ i)
    (hp : p+1 = 2^i*u) (hlo : low ≤ p) (hhi : p ≤ B) :
    p ∈ powersFor low B u := by
  let start := max 1 (low.log2-u.log2)
  have lowLog := Nat.log_mono_right (b:=2) (show low ≤ 2^i*u by omega)
  rw [log2_mul_pow u i hu] at lowLog
  have hs : start ≤ i := by
    dsimp [start]
    simp only [Nat.log2_eq_log_two]
    omega
  have hdiv : 2^i ≤ (B+1)/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have hstop := Nat.le_log_of_pow_le (by decide : 1<2) hdiv
  rw [← Nat.log2_eq_log_two] at hstop
  apply List.mem_map.mpr
  refine ⟨i-start, List.mem_range.mpr ?_, ?_⟩
  · change i-start < ((B+1)/u).log2+1-start
    omega
  · change 2^(start+(i-start))*u-1 = p
    rw [Nat.add_sub_of_le hs, ← hp]
    omega

theorem mem_options {p low B i j budget : ℕ} {labels : List ℕ}
    (test : ℕ → Bool) (pos : ∀ r ∈ labels, 0<r) (hlo : low ≤ p) (hhi : p ≤ B)
    (hi : 1 ≤ i) (hj : j ≤ budget)
    (eq : p+1 = 2^i * ((labels.filter test).prod * 3^j))
    (h31 : p ≠ 31) (h61 : p ≠ 61) (pass : possiblePrime p = true) :
    (p,j) ∈ options low B budget labels := by
  let v := (labels.filter test).prod
  have hv : 0<v := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have h3 : 1 ≤ 3^j := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2^i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk,pow_add]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  change p+1 = 2^i*(v*3^j) at eq
  have hv2 : 2*v ≤ p+1 := calc
    2*v ≤ 2^i*(v*3^j) := Nat.mul_le_mul h2 (Nat.le_mul_of_pos_right v h3)
    _ = p+1 := eq.symm
  have hmem : v ∈ supportProducts B labels 1 := by
    simpa [v] using mem_supportProducts labels test pos 1 (by simpa [v] using hv2.trans (Nat.succ_le_succ hhi))
  apply List.mem_flatMap.mpr
  refine ⟨v,hmem,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨mem_powersFor (Nat.mul_pos hv (by positivity)) hi eq hlo hhi,
    by simp [hlo,hhi,h31,h61,pass]⟩,rfl⟩

theorem le_capCeiling (s t c n m : ℕ) : m ≤ capCeiling s t c n m := by
  induction n generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [capCeiling]
    split
    · exact le_rfl
    · exact (show m ≤ 2*m by omega).trans (ih _)

/-- The one-step interface used to induct over a genuine finite support. -/
theorem replay_cases {fuel s t minP budget : ℕ} {labels : List ℕ}
    (h : replay (fuel+1) s t minP budget labels = true) :
    t ≤ s ∨ ((2^128+1)*s < 2^128*t ∧
      let lo := max minP (s/(t-s)+1)
      capOK lo s t (labels.length+budget) = true ∨
        ∃ B ≥ lo, capOK B s t (labels.length+budget) = true ∧
          ∀ p j, (p,j) ∈ options lo B budget labels →
            replay fuel (s*(p+1)) (t*p) (p+1) (budget-j)
              (p :: labels.filter (fun r => (p+1)%r != 0)) = true) := by
  by_cases hi : t ≤ s
  · exact Or.inl hi
  apply Or.inr
  by_cases hg : (2^128+1)*s ≥ 2^128*t
  · simp only [replay, if_neg hi, if_pos hg, Bool.false_eq_true] at h
  refine ⟨Nat.lt_of_not_ge hg, ?_⟩
  let lo := max minP (s/(t-s)+1)
  let c := labels.length+budget
  by_cases hl : capOK lo s t c = true
  · exact Or.inl hl
  refine Or.inr ⟨capCeiling s t c 128 lo, le_capCeiling s t c 128 lo, ?_⟩
  simp only [replay, if_neg hi, if_neg hg] at h
  change (if capOK lo s t c then true else _) = true at h
  rw [if_neg hl] at h
  obtain ⟨hb, all⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hb, fun p j mem => List.all_eq_true.mp all (p,j) mem⟩

end OMA.SupportGap

namespace OMA.SupportGap

theorem possiblePrime_of_prime {p : ℕ} (hp : p.Prime) (_h : 3 < p) : possiblePrime p = true := by
  have gcd_options (v : ℕ) : p.gcd v=1 ∨ p.gcd v=p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p v)
  simp only [possiblePrime,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  rcases gcd_options _ with h | h
  · exact Or.inl h
  · right
    refine ⟨h,?_⟩
    intro v _
    simpa only [coprimeOrDivides,Bool.or_eq_true,beq_iff_eq] using gcd_options v

end OMA.SupportGap


/-! The terminal cutoff can be checked by linear arithmetic, independently of forest depth. -/
namespace OMA.SupportGap

private theorem linear_power (x u : ℚ) (hu : 0 ≤ u) (hx : u ≤ x) (n : ℕ) :
    (x-n*u)*x^n ≤ x*(x-u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have x0 := hu.trans hx
    have non : 0 ≤ (n:ℚ)*u^2*x^n := by positivity
    have old := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx)
    nlinarith only [non,old]

theorem linear_cap {m c D s t : ℕ} (hm : 5 ≤ m)
    (h : (D+1)*s*(m+1) < D*t*(m-2*c-3)) :
    (D+1)*s*(m+1)^(c+1) < D*t*(m-1)^c*(m-3) := by
  have hz : 0 < m-2*c-3 := by by_contra! h0; rw [show m-2*c-3=0 by omega] at h; omega
  have hm' : 2*c+3 < m := by omega
  let x : ℚ := (m:ℚ)+1
  let l : ℚ := (D+1)*s
  let r : ℚ := (D:ℚ)*t
  have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
  have xpos : 0 < x := by dsimp [x]; linarith
  have cpos : 0 ≤ (c:ℚ) := by positivity
  have rpos : 0 ≤ r := by dsimp [r]; positivity
  have power := linear_power x 2 (by norm_num) (by dsimp [x]; linarith) c
  have prodle : (x-2*c-4)*x^(c+1) ≤ x*(x-2)^c*(x-4) := by
    have prod := mul_le_mul_of_nonneg_right power (show 0 ≤ x-4 by dsimp [x]; linarith)
    have non : 0 ≤ 8*(c:ℚ)*x^c := by positivity
    rw [pow_succ]
    nlinarith only [prod,non]
  have diff : (↑(m-2*c-3):ℚ) = x-2*c-4 := by
    have hc : 2*c ≤ m := by omega
    have h3 : 3 ≤ m-2*c := by omega
    push_cast [Nat.cast_sub h3,Nat.cast_sub hc]
    dsimp only [x]
    ring
  have lin : l*x < r*(x-2*c-4) := by
    rw [←diff]
    dsimp [l,r,x]
    exact_mod_cast h
  have lhs := mul_lt_mul_of_pos_right lin (pow_pos xpos (c+1))
  have rhs := mul_le_mul_of_nonneg_left prodle rpos
  have cut : l*x^(c+1) < r*(x-2)^c*(x-4) := by
    apply (mul_lt_mul_iff_left₀ xpos).mp
    nlinarith only [lhs,rhs]
  have hx2 : x-2=(m:ℚ)-1 := by dsimp [x]; ring
  have hx4 : x-4=(m:ℚ)-3 := by dsimp [x]; ring
  rw [hx2,hx4] at cut
  dsimp only [l,r,x] at cut
  have m1 : 1 ≤ m := by omega
  have m3 : 3 ≤ m := by omega
  exact_mod_cast cut

end OMA.SupportGap


namespace OMA.SupportGap

def exactCut (s t c : ℕ) : ℕ :=
  (2^128*t*(2*c+3)+(2^128+1)*s)/(2^128*t-(2^128+1)*s)+1

theorem exactCut_cap {s t c m : ℕ} (hm : 5 ≤ m)
    (gap : (2^128+1)*s < 2^128*t) (hc : exactCut s t c ≤ m) : capOK m s t c = true := by
  let L := (2^128+1)*s
  let R := 2^128*t
  have g : L<R := gap
  have q : (R*(2*c+3)+L)/(R-L) < m := hc
  have lt := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt g)).mp q
  have exactR : (R-L)+L=R := by omega
  have mR : m*R = m*(R-L)+m*L := by rw [← Nat.mul_add,exactR]
  have mlarge : 2*c+3 < m := by
    by_contra! le
    have b := Nat.mul_le_mul_left R le
    nlinarith only [b,lt,mR]
  have diff : (m-2*c-3) + (2*c+3) = m := by omega
  have rsum := congrArg (fun x : ℕ => R*x) diff
  rw [Nat.mul_add] at rsum
  have lin : L*(m+1) < R*(m-2*c-3) := by nlinarith only [rsum,lt,mR]
  exact decide_eq_true (linear_cap hm lin)

def linearReplay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1,s,t,minP,b,ls =>
    if t ≤ s then true else if 2^128*t ≤ (2^128+1)*s then false else
    let lo := max minP (s/(t-s)+1)
    let B := exactCut s t (ls.length+b)
    if B ≤ lo then true else
    (options lo (B-1) b ls).all fun pj =>
      linearReplay f (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1+1)%r != 0))

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

theorem linear_replay_sound
    (opt : ∀ {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ},
      ls.Nodup → (∀ r ∈ ls,0 < r) → U ⊆ ls.toFinset → 0 < i → j ≤ b →
      p+1 = 2^i*3^j*(∏ r ∈ U,r) → p.Prime → 3 < p → p ≠ 31 → p ≠ 61 →
      low ≤ p → p ≤ B → (p,j)∈options low B b ls)
    {P : Finset ℕ} (hp : ∀ p ∈ P,p.Prime ∧ 3 < p) (tern : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P,cost p r) ≤ if r ∈ P then 1 else 0)
    (no31 : 31 ∉ P) (no61 : 61 ∉ P)
    (fuel : ℕ) (s t minP b : ℕ) (ls : List ℕ) (X : Finset ℕ)
    (hx : X ⊆ P) (hpref : ∀ r ∈ X,r < minP) (hres : ∀ r ∈ P\X,minP ≤ r)
    (min5 : 5≤ minP) (hs : 0 < s) (hb : b=4-ternary X)
    (hls : ls.toFinset=free X) (nodup : ls.Nodup)
    (run : linearReplay fuel s t minP b ls = true)
    (sub : (s:ℚ)*abundance (P\X) < t) : strictGap s t (P\X) := by
  induction fuel generalizing s t minP b ls X with
  | zero => simp [linearReplay] at run
  | succ fuel ih =>
    have one := abundance_ge_one (T:=P\X) (fun q hq => (hp q (mem_sdiff.mp hq).1).1.pos)
    have lowprod : (s:ℚ) ≤ (s:ℚ)*abundance (P\X) := by
      simpa using mul_le_mul_of_nonneg_left one (by positivity : (0:ℚ) ≤ s)
    have st : s < t := by exact_mod_cast lowprod.trans_lt sub
    simp only [linearReplay,if_neg (not_le_of_gt st)] at run
    split at run
    · contradiction
    next small =>
      let lo := max minP (s/(t-s)+1)
      let c := ls.length+b
      have lo5 : 5≤ lo := min5.trans (le_max_left ..)
      have cval : c=(free X).card+(4-ternary X) := by
        rw [←hls,List.toFinset_card_of_nodup nodup,←hb]
      have close (B : ℕ) (B5 : 5 ≤ B) (cap : capOK B s t c = true)
          (rec : ∀ p ∈ P\X, (∀ q ∈ P\X,p ≤ q) → lo ≤ p → p < B →
            ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) < (t*p:ℕ) →
            strictGap (s*(p+1)) (t*p) (P\insert p X)) : strictGap s t (P\X) :=
        complete_step hx hp tern labels hs cval (lt_of_not_ge small) B5
          (of_decide_eq_true cap) hres rec sub
      let B := exactCut s t c
      by_cases done : B ≤ lo
      · exact close lo lo5 (exactCut_cap lo5 (lt_of_not_ge small) done)
          (fun _ _ _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂))
      · have B5 : 5 ≤ B := lo5.trans (le_of_not_ge done)
        have hr : ∀ pj∈options lo (B-1) b ls,
            linearReplay fuel (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
              (pj.1::ls.filter (fun r => (pj.1+1)%r != 0)) = true := by
          change (if B ≤ lo then true else _) = true at run
          simpa only [if_neg done,List.all_eq_true] using run
        apply close B B5 (exactCut_cap B5 (lt_of_not_ge small) (le_refl B))
        intro p pm least lop pB tailSub
        obtain ⟨pP,pX⟩ := mem_sdiff.mp pm
        have pp := hp p pP
        obtain ⟨U,Usub,i,j,Uid,jid,ipos,jcap,fact⟩ := nextfactor hx hp tern labels pm least
        have poss : ∀ r ∈ ls,0 < r := by
          intro r hm
          have hm' : r ∈ free X := hls ▸ List.mem_toFinset.mpr hm
          exact (hp r (hx (mem_filter.mp hm').1)).1.pos
        have jb : j ≤ b := by change j+ternary X ≤ 4 at jcap; omega
        have op : (p,j) ∈ options lo (B-1) b ls := opt nodup poss (hls ▸ Usub) ipos jb
          fact pp.1 pp.2 (fun h => no31 (h ▸ pP)) (fun h => no61 (h ▸ pP)) lop (by omega)
        have fnew := free_insert pp.1 pp.2 (fun q hq =>
          ⟨(hp q (hx hq)).1,(hp q (hx hq)).2,(hpref q hq).trans_le (hres p pm)⟩) Uid
        have ds : free X \ U = (free X).filter fun r => ¬r∣p+1 := by
          ext r
          simp only [Uid,mem_sdiff,mem_filter]
          tauto
        rw [ds] at fnew
        obtain ⟨nd,lsnew⟩ := update_labels nodup hls pX fnew
        apply ih (s*(p+1)) (t*p) (p+1) (b-j) _ (insert p X)
          (insert_subset pP hx) _ _ (by omega) (by positivity) _ lsnew nd
          (hr (p,j) op) tailSub
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · omega
          · have := hpref q hq; have := hres p pm; omega
        · intro q hq
          obtain ⟨qp,qn⟩ := mem_sdiff.mp hq
          have qm : q ∈ P\X := mem_sdiff.mpr ⟨qp,fun h => qn (mem_insert_of_mem h)⟩
          have qne : q ≠ p := fun h => qn (mem_insert.mpr (Or.inl h))
          have := least q qm
          omega
        · rw [hb]
          exact budget_update pX jid

end OMA.SupportGap


namespace OMA.SupportGap
open Finset
open scoped Classical

theorem linear_replay_implies_gap (checked : linearReplay 100 128 243 5 4 [] = true) :
    ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3<p) ∧
     (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
     ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    31 ∉ P → 61 ∉ P →
    let S := 128*∏ p ∈ P,(p+1)
    let K := 243*∏ p ∈ P,p
    S<K → (2^128+1)*S < 2^128*K := by
  classical
  intro P cond no31 no61
  obtain ⟨hp,budget,ledger⟩ := cond
  apply original_gap hp
  intro sub
  have opt {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ}
      (nd : ls.Nodup) (pos : ∀ r∈ls,0<r) (us : U⊆ls.toFinset) (ipos : 0 < i) (jb : j ≤ b)
      (f : p+1=2^i*3^j*(∏ r∈U,r)) (pp : p.Prime) (p3 : 3<p) (n31 : p≠31) (n61 : p≠61)
      (lo : low ≤ p) (hi : p ≤ B) : (p,j)∈options low B b ls := by
    let test := fun r => decide (r∈U)
    have eqset : (ls.filter test).toFinset = U := by
      ext r
      simp only [List.mem_toFinset,List.mem_filter,test,decide_eq_true_eq]
      exact ⟨And.right,fun hu => ⟨List.mem_toFinset.mp (us hu),hu⟩⟩
    have hmap := List.prod_toFinset (fun x : ℕ => x) (nd.filter test)
    rw [eqset] at hmap
    have eqprod : (∏ r∈U,r)=(ls.filter test).prod := by simpa using hmap
    apply mem_options test pos lo hi ipos jb _ n31 n61 (possiblePrime_of_prime pp p3)
    rw [←eqprod,f]
    ring
  have raw := linear_replay_sound @opt hp budget ledger no31 no61 100 128 243 5 4 [] ∅
    (empty_subset _) (by simp) (by simpa using init_lower hp)
    (by decide) (by decide) (by simp [ternary]) (by simp [free]) (by simp) checked
  simpa using raw (by simpa using sub)

end OMA.SupportGap

namespace OMA.SupportGap.LinearCertificate

abbrev BranchState := Nat × Nat × Nat × Nat × List Nat

def statePass (fuel : Nat) (st : BranchState) : Bool :=
  linearReplay fuel st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2

def childState (st : BranchState) (key : Nat × Nat) : BranchState :=
  let (s,t,_,budget,labels) := st
  (s*(key.1+1), t*key.1, key.1+1, budget-key.2,
    key.1 :: labels.filter (fun r => (key.1+1)%r != 0))

def nextKeys (st : BranchState) : Option (List (Nat × Nat)) :=
  let (s,t,minP,b,ls) := st
  if t ≤ s then some [] else if 2^128*t ≤ (2^128+1)*s then none else
  let lo := max minP (s/(t-s)+1)
  let B := exactCut s t (ls.length+b)
  if B ≤ lo then some [] else some (options lo (B-1) b ls)

/-- The successor keys are exactly the recursive tests required by the verifier. -/
theorem composeKeys {fuel : Nat} {st : BranchState} {ks : List (Nat × Nat)}
    (eq : nextKeys st = some ks) (sub : ∀ k ∈ ks, statePass fuel (childState st k) = true) :
    statePass (fuel+1) st = true := by
  obtain ⟨s,t,minP,b,ls⟩ := st
  unfold nextKeys at eq
  dsimp only at eq
  simp only [statePass, linearReplay]
  split
  · rfl
  · rename_i openUpper
    rw [if_neg openUpper] at eq
    split
    · rename_i gap
      simp only [if_pos gap] at eq
      contradiction
    · rename_i gap
      rw [if_neg gap] at eq
      split
      · rfl
      · rename_i more
        rw [if_neg more] at eq
        obtain rfl := Option.some.inj eq
        exact List.all_eq_true.mpr (fun k hk => sub k hk)

/-- Evaluate all children except the designated keys, whose proofs may be
compiled separately. A missing or invalid branch remains a failed check. -/
def unmaskedPass (fuel : Nat) (st : BranchState) (heavy : List (Nat × Nat)) : Bool :=
  match nextKeys st with
  | none => false
  | some ks => ks.all fun k => heavy.contains k || statePass fuel (childState st k)

theorem composeMasked {fuel : Nat} {st : BranchState} {heavy : List (Nat × Nat)}
    (light : unmaskedPass fuel st heavy = true)
    (checked : ∀ k ∈ heavy, statePass fuel (childState st k) = true) :
    statePass (fuel+1) st = true := by
  cases eq : nextKeys st with
  | none => simp [unmaskedPass,eq] at light
  | some ks =>
    apply composeKeys eq
    intro k hk
    have good := List.all_eq_true.mp (by simpa [unmaskedPass,eq] using light :
      ks.all (fun k => heavy.contains k || statePass fuel (childState st k)) = true) k hk
    by_cases h : k ∈ heavy
    · exact checked k h
    · simpa [h] using good

end OMA.SupportGap.LinearCertificate

namespace OMA.SupportGap.LinearCertificate.Generated
private def childrenOK (fuel : Nat) (st : BranchState) : List (Nat × Nat) → Prop
  | [] => True
  | k :: ks => statePass fuel (childState st k) = true ∧ childrenOK fuel st ks
private def light (fuel : Nat) (s : BranchState) (heavy : List (Nat × Nat)) : Bool :=
  match nextKeys s with
  | none => false
  | some ks => ks.all fun k => heavy.contains k || statePass fuel (childState s k)
private theorem children_sound {fuel : Nat} {s : BranchState} {ks : List (Nat × Nat)}
    (ok : childrenOK fuel s ks) : ∀ k ∈ ks, statePass fuel (childState s k) = true := by
  intro k hk
  induction ks with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp hk with e | hs
    · subst k; exact ok.1
    · exact ih ok.2 hs
private theorem verify {fuel : Nat} {s : BranchState} (heavy : List (Nat × Nat))
    (l : light fuel s heavy = true) (ok : childrenOK fuel s heavy) : statePass (fuel+1) s = true := by
  cases eq : nextKeys s with
  | none => simp [light,eq] at l
  | some ks =>
    apply composeKeys eq
    intro k hk
    have h := List.all_eq_true.mp (by simpa only [light,eq] using l :
      ks.all (fun k => heavy.contains k || statePass fuel (childState s k)) = true) k hk
    by_cases member : k ∈ heavy
    · exact children_sound ok k member
    · simpa [member] using h
private theorem L {f s} (h : statePass f s = true := by decide +kernel) : statePass f s = true := h
private theorem v {f s} (ks : List (Nat × Nat)) (ok : childrenOK f s ks)
    (l : light f s ks = true := by decide +kernel) : statePass (f+1) s = true := verify ks l ok
private theorem u {f s} (p j : Nat) (c : statePass f (childState s (p, j)) = true)
    (l : light f s [(p, j)] = true := by decide +kernel) : statePass (f+1) s = true := verify [(p, j)] l ⟨c, trivial⟩
private theorem u0 {f s} (p : Nat) (c : statePass f (childState s (p, 0)) = true)
    (l : light f s [(p, 0)] = true := by decide +kernel) : statePass (f+1) s = true := verify [(p, 0)] l ⟨c, trivial⟩
private theorem b0 {f s} (p1 p2 : Nat)
    (c1 : statePass f (childState s (p1, 0)) = true) (c2 : statePass f (childState s (p2, 0)) = true)
    (l : light f s [(p1, 0), (p2, 0)] = true := by decide +kernel) : statePass (f+1) s = true :=
  verify [(p1, 0), (p2, 0)] l ⟨c1, c2, trivial⟩
private abbrev s0 : BranchState := (128,243,5,4,[])
private abbrev s1 : BranchState := childState s0 (5,1)
private abbrev s2 : BranchState := childState s1 (7,0)
private abbrev s3 : BranchState := childState s2 (11,1)
private abbrev s4 : BranchState := childState s3 (13,0)
private abbrev s5 : BranchState := childState s4 (19,0)
private abbrev s6 : BranchState := childState s5 (23,1)
private abbrev s7 : BranchState := childState s6 (37,0)
private abbrev s8 : BranchState := childState s7 (43,0)
private abbrev s9 : BranchState := childState s8 (103,0)
private abbrev s10 : BranchState := childState s9 (127,0)
private abbrev s11 : BranchState := childState s10 (367,0)
private abbrev s12 : BranchState := childState s11 (5503,0)
private abbrev s13 : BranchState := childState s12 (8191,0)
private abbrev s14 : BranchState := childState s13 (131071,0)
private abbrev s296 : BranchState := childState s11 (8191,0)
set_option maxHeartbeats 0 in
private theorem t0 : statePass 91 (childState s8 (73,0)) = true :=
  (v [(367,0),(257,1),(191,1)] ⟨(u 383 1 (b0 1531 733 (b0 3061 1663 (b0 6121 5503 (v [(8191,0),(6277,0),(7591,0)] ⟨(b0 9343 11743 (u0 11743 (u0 12241 (u0 16381 (u0 131071 (u0 391711 (u0 524287 (u0 783421 (u0 4194271 (u0 6267367 (b0 16158367 12855967 (u0 16777183 (u0 33548287 (u0 33554167 L))) (u0 16777183 L))))))))))) L),(u0 8191 (b0 12241 11743 (u0 12553 (b0 97927 131071 (u0 131071 (u0 152671 (u0 524287 (u0 1048447 L)))) (u0 152671 L))) (u0 12241 (u0 97927 (u0 131071 L))))),(u0 8191 (u0 11743 (u0 12241 (b0 60727 24481 (u0 97927 (u0 121453 (u0 131071 L))) (u0 131071 L))))),trivial⟩) (u0 6121 (v [(8191,0),(9343,0),(7591,0)] ⟨(b0 12241 11743 (b0 16381 24481 (b0 97927 131071 (u0 131071 (u0 152671 (u0 50138623 L))) (u0 149503 (u0 391711 L))) (b0 30367 38167 (u0 131071 (u0 524287 (u0 1048447 (u0 1048573 L)))) (u0 131071 L))) (u0 16381 (u0 131071 (u0 149503 L)))),(u0 11743 (u0 12241 (u0 131071 (u0 391711 (u0 524287 (u0 783421 (u0 1048573 L))))))),(u0 8191 (u0 60727 (u0 121453 (u0 131071 (u0 524287 L))))),trivial⟩))) (b0 8191 5503 (u0 11743 L) L)) (b0 8191 6277 (b0 9343 16381 (v [(98047,0),(131071,0),(76231,0)] ⟨(b0 131071 262111 (u0 524287 (v [(1048447,0),(803497,0),(1048573,0)] ⟨(u0 2096893 (b0 4194271 10196887 (b0 16777183 33554167 (v [(306151423,0),(384303103,0),(205695487,0),(219149407,0)] ⟨(u0 539650687 L),L,L,L,trivial⟩) L) L)),L,L,trivial⟩)) L),(b0 262111 252151 L L),(b0 262111 152461 L L),trivial⟩) (b0 25111 30367 (b0 50221 76231 (u0 131071 (b0 25100287 13631383 (b0 33548287 50200573 (u0 67108351 L) (u0 67108351 L)) L)) L) L)) (u0 12553 (u0 131071 (u0 524287 (u0 1048573 (u0 1305511 L)))))))),(u0 367 (v [(8191,0),(4111,0),(7591,0)] ⟨(b0 9343 11743 (u0 16447 L) (u0 16381 (u0 16447 L))),(u0 11743 L),L,trivial⟩)),(b0 1117 1471 (u0 1471 (u0 8191 (u0 131071 (u0 149503 (u0 262111 (u0 524221 (u0 524287 (u0 571903 (u0 4194271 L))))))))) L),trivial⟩)
set_option maxHeartbeats 0 in
private theorem t1 : statePass 89 (childState s10 (383,1)) = true :=
  (v [(5503,0),(8191,0),(3181,0)] ⟨(b0 8191 9397 (v [(16381,0),(13183,0),(9397,0)] ⟨(b0 26161 37591 (u0 52321 (v [(131071,0),(94207,0),(98047,0)] ⟨(v [(407221,0),(281887,0),(524287,0)] ⟨(u0 524287 (b0 1048573 1568767 (b0 4194271 4813531 (b0 6697087 25100287 (u0 33548287 L) L) (u0 9627061 (u0 19254121 (u0 25100287 (u0 38508241 L))))) (b0 4194271 1674271 (u0 4813531 L) L))),(u0 524287 (u0 4194271 (u0 26788351 (u0 33554167 L)))),(u0 1048573 L),trivial⟩),(u0 524287 (u0 1568767 (b0 6971317 6697087 L L))),(u0 524287 (u0 1048573 L)),trivial⟩)) (u0 75181 (u0 94207 (u0 98047 (u0 131071 (u0 524287 (b0 2405791 4194271 (u0 16777183 (b0 1231764991 2147483647 L L)) (u0 9623167 L)))))))),(u0 37591 (b0 75181 94207 (v [(131071,0),(94207,0),(98047,0)] ⟨(b0 262111 281887 (b0 524221 524287 (u0 524287 (v [(2405791,0),(1568767,0),(2025103,0)] ⟨(b0 4811581 4194271 (b0 9623161 16777183 (u0 67108351 (u0 80785423 L)) (u0 25100287 (u0 50200573 L))) (u0 16777183 (u0 33554167 (u0 80785423 (u0 646283383 L))))),(u0 9623167 L),L,trivial⟩)) (u0 1048573 (u0 1568767 L))) (u0 524287 L)),(u0 524287 L),(u0 524287 L),trivial⟩) (u0 131071 L))),(v [(94207,0),(98047,0),(131071,0)] ⟨(b0 131071 98047 (b0 262111 210943 (u0 524287 (b0 1048573 1568767 (u0 4194271 L) (u0 4194271 L))) (u0 524287 L)) L),(u0 131071 (b0 262111 210943 (u0 524287 (u0 1048573 L)) L)),(u0 210943 L),trivial⟩),trivial⟩) (u0 13183 (u0 18793 (u0 131071 (u0 150343 (u0 524287 (u0 1048573 (u0 1202743 (u0 4194271 L))))))))),(u0 9397 (b0 13183 15823 (b0 16381 15823 (u0 18793 (u0 131071 (u0 150343 (u0 524287 (b0 1568767 4194271 (u0 16777183 (u0 33548287 L)) (u0 4534951 L)))))) (u0 18793 (v [(126583,0),(131071,0),(150343,0)] ⟨L,L,L,trivial⟩))) (u0 16381 (u0 18793 (b0 98047 126583 (u0 126583 (u0 131071 L)) (u0 131071 (u0 150343 (u0 210943 L)))))))),(u0 25447 (u0 26161 (u0 50893 L))),trivial⟩)
set_option maxHeartbeats 0 in
private theorem t2 : statePass 92 (childState s7 (47,1)) = true ∧ statePass 88 (childState s11 (7621,0)) = true ∧ statePass 87 (childState s296 (9887,1)) = true :=
  ⟨(b0 73 103 (u0 127 (v [(1471,0),(2161,0),(1033,0),(1663,0),(2287,0)] ⟨(v [(8191,0),(3301,0),(7591,0)] ⟨(b0 9151 9343 (v [(18301,0),(16381,0),(9343,0)] ⟨(u0 18541 (b0 131071 146407 (b0 262111 146407 (b0 524287 524221 (u0 770047 (u0 1048573 (u0 4194271 (b0 9492991 12050431 (u0 33554167 (u0 149921791 (u0 4797497311 L))) (u0 24100861 L))))) (u0 524287 (u0 2373247 (u0 4746493 (u0 12050431 L))))) (u0 1048447 (u0 2096893 L))) (u0 262111 L))),(b0 18541 18301 (u0 131071 (b0 524287 770047 (b0 33548287 26922241 (u0 151887871 L) L) L)) (b0 146407 149503 (u0 524287 (u0 12050431 L)) (u0 524287 L))),(u0 131071 (u0 262111 (u0 524221 (u0 524287 (u0 770047 (u0 1048573 (u0 67108351 (b0 536866807 306151423 L L)))))))),trivial⟩) (u0 13441 L)),(u0 26407 (u0 131071 (u0 149503 L))),(u0 8191 (u0 16381 L)),trivial⟩),(b0 3301 2287 (u0 8191 (b0 9343 16381 (u0 26407 (u0 524287 (u0 1048573 L))) (u0 26407 (u0 52813 (u0 69151 L))))) (u0 8191 (u0 131071 (u0 262111 (u0 524287 L))))),(u0 18541 L),(u0 8191 (u0 8647 L)),L,trivial⟩)) (u0 127 (u0 367 (b0 751 733 (b0 1627 6007 (b0 6007 3253 (u0 8191 (u0 131071 (b0 210943 262111 (u0 262111 (u0 372871 (u0 524221 L))) (b0 335161 372871 L L)))) L) L) (u0 1627 L))))), (b0 8191 11743 (b0 16381 15241 (v [(131071,0),(243871,0),(372871,0),(195071,1),(524287,0),(393143,1)] ⟨(v [(33548287,0),(32319487,0),(41945983,0),(36077567,1),(31459487,1),(33292033,0),(23411711,1),(36070961,1)] ⟨(u0 41945983 L),L,L,L,L,L,L,L,trivial⟩),(b0 524287 487741 (b0 699007 1048573 L L) L),(u0 524287 L),L,L,L,trivial⟩) (v [(524287,0),(786431,1),(699007,0),(1048447,0)] ⟨(b0 1048447 1048573 (v [(5242903,0),(6290681,1)] ⟨L,L,trivial⟩) L),L,L,L,trivial⟩)) L), (b0 11743 16381 (u0 131071 (b0 262111 524287 (b0 524287 524221 (b0 4194271 10124287 (u0 16777183 (u0 153976831 L)) (u0 11184127 L)) L) (u0 699007 L))) (u0 37591 (u0 131071 (u0 524287 (u0 1048573 (u0 4194271 L))))))⟩
set_option maxHeartbeats 0 in
private theorem t3 : statePass 95 (childState s4 (17,2)) = true ∧ statePass 92 (childState s7 (73,0)) = true ∧ statePass 86 (childState s13 (108631,0)) = true :=
  ⟨(u0 19 (b0 37 43 (v [(73,0),(43,0),(67,0)] ⟨(b0 103 127 (u0 271 (u0 541 (b0 8191 9343 (v [(131071,0),(69247,0),(149503,0)] ⟨(v [(210943,0),(149503,0),(262111,0),(240607,0)] ⟨(u0 262111 (u0 524287 (u0 1048573 (b0 4194271 4431871 (u0 33554167 (v [(1073733343,0),(738197503,0),(912961303,0),(1971051391,0),(2147477503,0)] ⟨(u0 2147477503 L),(u0 2147477503 L),L,L,L,trivial⟩)) (v [(38273023,0),(37125967,0),(46137211,0)] ⟨L,L,L,trivial⟩))))),(u0 524287 (u0 1048447 L)),(u0 290047 L),L,trivial⟩),(u0 524287 (u0 962431 L)),(u0 210943 L),trivial⟩) L))) (u0 271 (u0 541 (u0 571 (u0 8191 (b0 18541 16381 (u0 69247 (u0 131071 (b0 262111 138493 (u0 292351 (u0 524221 (u0 524287 (u0 2215903 L)))) (u0 524287 L)))) (b0 69247 131071 (u0 138493 L) L))))))),(u0 271 (u0 541 (v [(5503,0),(4327,0),(3847,0)] ⟨(u0 8191 (u0 15391 (u0 30781 (u0 131071 L)))),L,L,trivial⟩))),(u0 73 (b0 6967 8191 L L)),trivial⟩) (u0 67 (u0 103 (b0 127 151 (b0 8191 5503 (u0 13183 (u0 16381 (u0 34303 (b0 274423 131071 (b0 524287 500953 L L) (u0 699007 L))))) (u0 13183 (u0 34303 (u0 131071 (u0 524287 (u0 1048573 (u0 4194271 L))))))) (u0 823 (u0 5503 (u0 8191 (u0 110281 (u0 131071 (u0 524287 L))))))))))), (u0 103 (u0 127 (u 131 1 (u0 367 (u0 523 (b0 8191 9343 (v [(16381,0),(26161,0),(18541,0)] ⟨(v [(131071,0),(372871,0),(210943,0)] ⟨(u0 4194271 (v [(17137663,0),(33548287,0),(33554167,0)] ⟨(u0 54001663 L),(u0 33554167 L),(u0 38273023 L),trivial⟩)),L,L,trivial⟩),(b0 52321 66943 (u0 131071 (u0 524287 (u0 1048447 (b0 1048573 1674271 L L)))) (u0 131071 (u0 262111 L))),(u0 131071 (b0 262111 210943 (u0 524287 (b0 1209631 1048573 (u0 2373247 L) L)) (u0 524287 (u0 2373247 (u0 4194271 L))))),trivial⟩) (u0 13183 L))))))), (v [(131071,0),(210943,0),(262111,0),(195071,1),(196583,1)] ⟨(b0 1048447 1397761 (u0 4194271 (u0 4534471 L)) L),(u0 524287 (u0 1048447 (u0 1397761 L))),(u0 524221 (u0 524287 (u0 1397761 L))),L,L,trivial⟩)⟩
set_option maxHeartbeats 0 in
private theorem t4 : statePass 93 (childState s6 (43,0)) = true ∧ statePass 89 (childState s10 (823,0)) = true ∧ statePass 87 (childState s296 (8807,1)) = true :=
  ⟨(u 47 1 (u0 103 (u0 127 (b0 151 367 (b0 751 823 (b0 4831 1471 (b0 5503 6007 (b0 6007 8191 (b0 8191 9661 (u0 26161 (b0 131071 154591 (u0 524287 (b0 1048447 1048573 (b0 2096893 1777807 (u0 13394431 L) L) L)) (u0 524287 (u0 1048447 (u0 1236727 L))))) (u0 26161 (u0 52321 (u0 131071 (u0 524287 (u0 1048573 L)))))) (u0 9661 (b0 16381 13183 L L))) (u0 8191 (b0 9661 13183 (b0 15823 16381 (u0 26161 (u0 126583 L)) L) L))) L) (v [(1471,0),(2161,0),(4831,0)] ⟨(u0 8191 (u0 28387 (b0 262111 524287 (u0 524287 (u0 7210297 L)) (u0 699007 L)))),(b0 5503 4831 (u0 8191 (u0 16381 (u0 131071 L))) (u0 8191 (u0 69151 L))),L,trivial⟩)) (u0 607 (u0 733 (u0 751 (u0 823 (b0 5503 6007 (u0 8191 (b0 19423 16381 (u0 131071 (u0 155383 (b0 190753 262111 (u0 262111 (u0 524221 L)) L))) L)) (u0 8191 (u0 16381 L))))))))))), (v [(1031,1),(1471,0),(887,1)] ⟨(u0 1471 (u0 8191 (u0 37591 (b0 65983 75181 (b0 131071 75181 (u0 262111 (u0 524221 (u0 524287 (u0 4194271 L)))) (u0 524287 (u0 2405791 L))) (u0 131071 (u0 262111 (u0 524221 (u0 524287 (u0 1048573 (u0 1685503 L)))))))))),(v [(1523,1),(3181,0)] ⟨(b0 5503 3181 (u0 6091 (u0 8191 (u0 131071 (u0 194911 (u0 262111 (u0 407221 L)))))) (u0 8191 (u0 25447 (u0 131071 (u0 262111 (u0 524221 (u0 524287 (u0 1048573 (u0 1685503 L))))))))),L,trivial⟩),(u0 1471 (u0 56767 L)),trivial⟩), (v [(13183,0),(35227,0),(26161,0)] ⟨(b0 131071 262111 (b0 524287 699007 (v [(1048447,0),(3902167,0),(1048573,0)] ⟨(u0 16777183 L),L,L,trivial⟩) (u0 1048447 L)) (u0 524221 L)),(u0 37591 (u0 75181 (u0 131071 (b0 210943 262111 (b0 524287 262111 (u0 1048447 (u0 1048573 (u0 1127263 L))) (u0 524287 L)) (u0 524221 (u0 524287 (u0 1048573 L))))))),L,trivial⟩)⟩
set_option maxHeartbeats 0 in
private theorem t5 : statePass 85 (childState s14 (210943,0)) = true ∧ statePass 89 (childState s10 (617,1)) = true ∧ statePass 88 (childState s11 (7103,1)) = true :=
  ⟨(v [(524287,0),(262111,0),(372871,0),(407221,0),(451103,1)] ⟨(v [(1048447,0),(786431,1),(780287,1),(1048573,0)] ⟨(b0 1048573 1397761 (v [(1397761,0),(1265657,1)] ⟨(u0 2096893 (u0 2795521 (u0 4194271 (u0 5591041 L)))),(u0 1397761 (u0 2795521 (u0 5591041 (u0 67108351 (u0 310377607 L))))),trivial⟩) L),(u0 1048447 (b0 1397761 1048573 (u0 2096893 (u0 2795521 (u0 5591041 (u0 67108351 L)))) (u0 2096893 L))),(u0 1048447 L),L,trivial⟩),(v [(524287,0),(524221,0),(1265657,1),(786431,1)] ⟨(v [(16777183,0),(8386571,1),(19396213,0),(33292033,0),(14435327,1)] ⟨(v [(19396213,0),(33292033,0),(62439127,0),(64627231,0),(49938431,1),(67108351,0)] ⟨(v [(64627231,0),(36077567,1)] ⟨L,L,trivial⟩),L,L,L,L,L,trivial⟩),(u0 62439127 L),L,L,L,trivial⟩),(u 8386571 1 L),L,L,trivial⟩),(b0 524287 745741 (v [(1048447,0),(786431,1),(1048573,0)] ⟨(v [(4194271,0),(3145721,1)] ⟨(u0 16777183 (u0 33554167 (u 201325001 1 (u0 805300003 (u0 2147483647 L))))),(u0 67108351 L),trivial⟩),(u0 67108351 L),(u0 4194271 L),trivial⟩) (u0 1048447 (u0 2096893 L))),(u0 524287 (v [(1048447,0),(786431,1)] ⟨(v [(2096893,0),(3145721,1)] ⟨(u0 16777183 (u0 67108351 (u0 381820927 L))),L,trivial⟩),L,trivial⟩)),L,trivial⟩), (u0 1471 (b0 2467 3181 (b0 4933 5503 (u0 8191 (u0 131071 (v [(262111,0),(524287,0),(404113,0)] ⟨(b0 524287 524221 (v [(4194271,0),(1696951,0),(10102783,0),(1460167,0),(5840671,0)] ⟨(v [(10102783,0),(5840671,0),(5011927,0),(11184127,0),(12050431,0),(5978143,0)] ⟨(u0 11184127 (u0 12050431 (u0 16777183 L))),L,L,L,L,L,trivial⟩),(b0 12050431 16777183 L L),L,L,L,trivial⟩) (b0 4194271 1696951 (b0 10102783 5840671 L L) L)),(b0 699007 1048447 (u0 1048447 (u0 1048573 (u0 2096893 L))) L),(u0 524287 L),trivial⟩))) (u0 8191 (u0 37591 L))) (u0 6361 (u0 8191 (u0 12721 (u0 16381 (u0 131071 (u0 524287 (u0 1048573 (u0 4194271 (b0 10108927 12050431 (u0 33554167 L) L))))))))))), (b0 8191 11743 (b0 28411 26161 (b0 131071 56821 (b0 210943 262111 (b0 262111 372871 (b0 372871 524221 L L) L) (u0 372871 L)) (v [(262111,0),(524287,0),(372871,0),(210943,0)] ⟨(u0 524287 L),(u0 699007 L),(u0 524287 L),L,trivial⟩)) (u0 113647 (u0 131071 (u0 524287 (u0 1048447 L))))) (u0 13183 L))⟩
set_option maxHeartbeats 0 in
private theorem t6 : statePass 87 (childState s296 (9397,0)) = true ∧ statePass 85 (childState s14 (262111,0)) = true ∧ statePass 86 (childState s13 (121951,0)) = true :=
  ⟨(v [(18793,0),(13183,0),(11743,0),(16381,0)] ⟨(v [(33023,1),(53147,1),(39551,1),(66047,1),(131071,0),(79103,1)] ⟨(b0 131071 150343 (u0 524287 (u0 2113471 (b0 54001663 67108351 (u0 67631071 L) (u0 67631071 L)))) (u0 524287 (b0 1202743 1048447 (u0 2113471 (u0 9621943 L)) L))),(u0 131071 (u0 150343 (u0 262111 L))),(b0 131071 150343 (u0 262111 L) L),(u0 131071 (u0 150343 (u0 210943 L))),(u0 150343 L),L,trivial⟩),(b0 131071 262111 (v [(262111,0),(225527,1),(196583,1),(316391,1),(524287,0)] ⟨(v [(524221,0),(504991,0),(316391,1)] ⟨(u0 524287 (v [(1048573,0),(528383,1),(786431,1)] ⟨L,L,L,trivial⟩)),(u0 524221 (u0 524287 (u0 4194271 (u0 4811263 L)))),(u0 524287 L),trivial⟩),L,L,L,L,trivial⟩) L),(v [(131071,0),(262111,0),(210943,0),(524287,0),(225527,1)] ⟨(v [(1935781,0),(4194271,0),(2419057,0)] ⟨(u0 4194271 L),L,L,trivial⟩),(b0 524221 524287 (u0 524287 (u0 2419057 L)) (u 786431 1 L)),(u0 524287 (u0 1048447 (u0 2096893 L))),(v [(563663,1),(566911,0)] ⟨L,L,trivial⟩),L,trivial⟩),(v [(33023,1),(131071,0)] ⟨L,L,trivial⟩),trivial⟩), (v [(524221,0),(372871,0),(407221,0),(524287,0)] ⟨(u0 524287 (v [(1048573,0),(786431,1),(731711,1),(1209631,0),(780287,1),(1397761,0)] ⟨(b0 1209631 1397761 (u0 1397761 (u0 2795521 (u0 9677047 (u0 67108351 (u0 89456671 (u0 536866807 L)))))) (u0 2795521 L)),(b0 1048573 1397761 (u0 1397761 (u0 44728351 (u0 67108351 L))) (u0 2795521 L)),L,L,L,L,trivial⟩)),(v [(524221,0),(524287,0),(407221,0)] ⟨(u0 524287 (b0 4534471 4194271 (u0 16777183 (u0 67108351 (u0 145103071 (u0 536866807 L)))) (v [(33554167,0),(16777183,0),(18137887,0)] ⟨L,L,L,trivial⟩))),(u0 745741 (u 3145721 1 (u0 4194271 L))),L,trivial⟩),(b0 524287 524221 (v [(780287,1),(786431,1)] ⟨(u0 1209631 (u0 4194271 (u0 16777183 (u0 33554167 (u0 619331071 L))))),L,trivial⟩) (u0 524287 (u0 4194271 (u 9773303 1 L)))),(v [(786431,1),(1048573,0),(731711,1)] ⟨(u0 1048573 L),L,L,trivial⟩),trivial⟩), (v [(131071,0),(262111,0),(372871,0),(524287,0)] ⟨(b0 524287 1048447 (u0 4194271 (u 5853647 1 (u0 16777183 L))) (u0 1397761 (u0 2096893 (u0 4194271 (u0 33554167 (u0 249755647 L)))))),(b0 524221 372871 (u0 524287 (u0 1048573 L)) L),L,L,trivial⟩)⟩
set_option maxHeartbeats 0 in
private theorem t7 : statePass 87 (childState s296 (11743,0)) = true ∧ statePass 88 (childState s11 (6143,1)) = true ∧ statePass 85 (childState s14 (196583,1)) = true :=
  ⟨(v [(13183,0),(16381,0),(14207,1),(26161,0),(37591,0)] ⟨(v [(37591,0),(33023,1),(48767,1),(38183,1),(70457,1),(131071,0)] ⟨(b0 131071 262111 (v [(524287,0),(262111,0),(316391,1)] ⟨(v [(1048447,0),(786431,1),(563663,1)] ⟨(b0 1048573 2096893 (b0 2096893 4194271 (b0 4194271 4811647 (u 8454143 1 L) L) L) L),(u0 1048447 (u0 4194271 L)),(u0 1048447 L),trivial⟩),L,L,trivial⟩) L),(b0 131071 262111 (u0 2113471 (u0 3902167 L)) (u0 524221 (u0 524287 (u0 1048573 L)))),L,L,L,L,trivial⟩),(v [(37591,0),(26161,0),(33023,1),(26573,1),(48767,1),(70457,1)] ⟨(v [(75181,0),(70457,1),(131071,0)] ⟨(u0 131071 (v [(524287,0),(210943,0),(393143,1)] ⟨(v [(563663,1),(566911,0),(528383,1),(786431,1)] ⟨(u0 566911 (u0 2405791 (u0 4811581 (u0 9623161 L)))),(u 786431 1 L),(u0 1048573 L),L,trivial⟩),(v [(1265657,1),(2405791,0)] ⟨(u0 2405791 (u0 4194271 L)),L,trivial⟩),(u0 524287 (u0 1048573 (u0 2405791 L))),trivial⟩)),(u0 131071 (u0 524287 L)),L,trivial⟩),(u0 131071 L),L,L,L,L,trivial⟩),(u0 26161 (u0 262111 L)),L,L,trivial⟩), (v [(8191,0),(9397,0),(13183,0),(11743,0)] ⟨(v [(37591,0),(131071,0),(108631,0)] ⟨(v [(131071,0),(210943,0),(262111,0)] ⟨(v [(524287,0),(1048447,0),(566911,0),(504991,0)] ⟨(v [(1048447,0),(1048573,0),(1572607,0),(1209631,0),(2019967,0)] ⟨(v [(16777183,0),(25161727,0),(27591793,0),(32319487,0)] ⟨(u0 67108351 (b0 100646911 144286783 L L)),(u0 54001663 L),L,L,trivial⟩),(v [(25161727,0),(27591793,0),(32319487,0),(45083263,0)] ⟨(b0 45083263 54001663 (u0 54001663 L) L),(u0 54001663 L),L,L,trivial⟩),(b0 4194271 4811647 (b0 16777183 6749383 L L) (u0 6749383 L)),(b0 4811647 9677047 (u0 619331071 (u0 1238662141 L)) L),(u0 4194271 (u0 4811647 L)),trivial⟩),(u0 1209631 (u0 1572607 L)),L,L,trivial⟩),(b0 262111 524287 (u0 524287 (u0 16777183 L)) L),(b0 524221 504991 L L),trivial⟩),L,L,trivial⟩),(u0 24571 (u0 131071 (u0 524287 (u0 786271 (u0 1209631 (u0 4194271 L)))))),(u0 24571 (u0 37591 (u0 75181 (u0 524287 L)))),(u0 24571 L),trivial⟩), (v [(524287,0),(407221,0),(372871,0)] ⟨(u0 1048573 (u0 1209631 (u0 1397761 (u0 2795521 (u0 3145327 (u0 4194271 (u0 5591041 (u0 33554167 (u0 619331071 (u0 1073733343 L)))))))))),(u0 524287 (u0 1209631 (u0 3145327 L))),L,trivial⟩)⟩
set_option maxHeartbeats 0 in
theorem checked : statePass 100 (128,243,5,4,[]) = true :=
  (u 5 1 (u0 7 (u 11 1 (u0 13 (v [(19,0),(17,2)] ⟨(v [(23,1),(37,0)] ⟨(b0 37 43 (v [(43,0),(47,1),(73,0)] ⟨(b0 103 73 (v [(127,0),(191,1),(137,1)] ⟨(v [(367,0),(383,1),(617,1),(823,0),(761,1),(443,1)] ⟨(v [(5503,0),(8191,0),(6143,1),(7621,0),(7103,1),(3181,0),(8807,1),(4127,1),(9397,0),(4943,1)] ⟨(v [(8191,0),(11743,0),(7621,0),(14207,1),(13183,0),(9397,0)] ⟨(v [(131071,0),(121951,0),(108631,0),(210943,0),(79103,1),(262111,0),(132071,1),(91463,1),(195071,1),(196583,1),(162947,1),(182927,1),(372871,0)] ⟨(v [(210943,0),(262111,0),(196583,1),(372871,0),(195071,1),(132071,1),(162947,1),(524287,0),(182927,1),(156971,1),(407221,0)] ⟨t5.1,t6.2.1,t7.2.2,(b0 407221 524287 (u0 524287 (u0 745741 (v [(1048447,0),(786431,1)] ⟨(u0 1048573 L),(u0 1048573 L),trivial⟩))) (v [(745741,0),(731711,1)] ⟨(u 786431 1 L),L,trivial⟩)),(b0 524287 407221 (u0 1048447 (u0 1048573 (u0 1209631 (u0 2096893 (u0 4194271 (u0 9677047 (u0 33554167 (u0 1073733343 L)))))))) (u0 524287 (b0 1048447 1209631 L L))),(u0 524287 (b0 1048573 1209631 (u0 6749383 (u0 53995063 (u0 67108351 (b0 536866807 312744127 L L)))) L)),(u0 524287 (u0 1048447 (u0 1397761 L))),(v [(786431,1),(1048447,0)] ⟨L,L,trivial⟩),(u0 524287 L),(u0 524287 L),(u0 524287 (u 786431 1 L)),trivial⟩),t6.2.2,t3.2.2,(b0 262111 372871 (v [(372871,0),(524221,0),(407221,0)] ⟨(b0 407221 524221 L L),L,L,trivial⟩) (u0 407221 L)),(b0 524287 372871 (u0 1048447 L) L),(b0 372871 407221 L L),(b0 210943 262111 L L),(u0 365851 L),(u0 210943 L),L,L,L,L,trivial⟩),(b0 37591 26161 (v [(75181,0),(70457,1)] ⟨(u0 131071 (u0 210943 (u0 524287 (u0 2405791 (u0 4194271 L))))),L,trivial⟩) L),(b0 243871 131071 (u0 487741 L) (u0 1397761 L)),L,L,L,trivial⟩),(v [(9397,0),(11743,0),(8807,1),(9887,1),(14207,1),(13183,0),(16381,0)] ⟨t6.1,t7.1,t4.2.2,t2.2.2,(u0 16381 (u0 26161 (u0 52321 (u0 131071 (u0 524287 (b0 1048573 909247 (u0 3636991 (u0 4194271 (u0 6697087 (u0 33554167 L)))) (u0 4194271 (u0 6697087 L)))))))),(u0 16381 (u0 37591 (u 66047 1 L))),L,trivial⟩),t7.2.1,t2.2.1,t5.2.2,(v [(131071,0),(210943,0),(372871,0)] ⟨(u0 33292033 L),L,L,trivial⟩),(u0 9397 (u0 18793 (u0 35227 (u0 131071 L)))),(u0 13183 L),(u0 11743 L),(u0 11743 L),trivial⟩),t1,t5.2.1,t4.2.1,(u0 823 (u0 3181 (u0 8191 (u0 25447 (u0 50893 (u0 94207 (u0 131071 L))))))),L,trivial⟩),(u0 367 L),L,trivial⟩) t0),t2.1,t3.2.1,trivial⟩) t4.1),(u0 43 (u 47 1 L)),trivial⟩),t3.1,trivial⟩)))))
end OMA.SupportGap.LinearCertificate.Generated

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 :=
  OMA.SupportGap.linear_replay_implies_gap OMA.SupportGap.LinearCertificate.Generated.checked
