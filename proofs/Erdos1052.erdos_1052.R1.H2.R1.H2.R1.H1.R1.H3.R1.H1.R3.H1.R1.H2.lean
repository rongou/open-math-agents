import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1
/-! Exclusion of the two-repeat 3967 branch. The finite table and the supplier forest bound adapt @jaredsaintaubin's #39881. The divisor weights use the merged 607-family lemmas of @Dugongue and @adammcarter. The target's repeated 3967 hypothesis is from #52411 by @npnelson.
Agent: OpenResearch | Codex. Model: GPT-6.2 Astra (low). -/
abbrev IUP (n : ℕ) : Prop := Erdos1052.IsUnitaryPerfect n

namespace Repeated3967
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7 (smooth_recip)

lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
lemma component_divisor {n p d : ℕ} (hn : IUP n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))


theorem forestLeafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
    (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
    (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,2/((p:ℚ)+1)≤b) (small : b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  have wtPot {p : ℕ} (hp : 2 ≤ p) : wt p*pot p=cap p := by
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    simp only [wt,pot,cap]
    field_simp
  have supplierStep {c p : ℕ} (hc : 2 ≤ c) (sup : 2*c≤p+1) : cap p≤pot c := by
    have hh : 2 ≤ p := by omega
    have pc : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have h : 2*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sup
    apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)).mpr
    nlinarith
  have oneLePot {p : ℕ} (hp : 2≤p) : 1≤pot p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)
  have capNonnegative {p : ℕ} (hp : 2≤p) : 0≤cap p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    unfold cap
    exact div_nonneg (by positivity) (by linarith)
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      unfold cap charge
      field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small


/-- A finite selection of nonnegative terms is bounded by the geometric series. -/
lemma finiteGeom (S : Finset ℕ) {x : ℚ} (hx : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ S, x^i ≤ 1/(1-x) := by
  let N := S.sup id + 1
  have sub : S ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have ble : ∑ i ∈ S, x^i ≤ ∑ i ∈ Finset.range N, x^i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pow_nonneg hx i)
  have identity (m : ℕ) : (∑ i ∈ Finset.range m, x^i)*(1-x) = 1-x^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,add_mul,ih,pow_succ]; ring
  apply ble.trans
  apply (le_div_iff₀ (by linarith : 0 < 1-x)).mpr
  rw [identity]
  linarith [pow_nonneg hx N]


theorem dyadicTail (T : Finset ℕ) {B d : ℕ} (big : ∀ p ∈ T, B < p)
    (shape : ∀ p ∈ T, ∃ i : ℕ, p+1=2^i*d) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
  classical
  by_cases hne : T.Nonempty
  · let index (p : ℕ) := if hp : p∈T then (shape p hp).choose else 0
    have eq (p : ℕ) (hp : p∈T) : p+1=2^(index p)*d := by
      simpa [index,hp] using (shape p hp).choose_spec
    let A := T.image index
    have an : A.Nonempty := hne.image index
    let k := A.min' an
    obtain ⟨w,hw,iw⟩ := Finset.mem_image.mp (show k ∈ A from Finset.min'_mem A an)
    let j := fun p => index p - k
    have least (p : ℕ) (hp : p∈T) : k ≤ index p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem index hp)
    have shift (p : ℕ) (hp : p∈T) : p+1=(w+1)*2^(j p) := by
      have h := least p hp
      have split : index p = k + j p := by dsimp [j]; omega
      calc
        p+1 = 2^(index p)*d := eq p hp
        _ = (2^k*d)*2^(j p) := by
          conv_lhs => rw [split,pow_add]
          ac_rfl
        _ = (w+1)*2^(j p) := by rw [eq w hw,iw]
    have inj : Set.InjOn j T := by
      intro p hp q hq e
      have z := shift p hp
      rw [e,←shift q hq] at z
      omega
    have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=
        (2/((w:ℚ)+1))*(1/2:ℚ)^(j p) := by
      have e : (p:ℚ)+1=((w:ℚ)+1)*(2:ℚ)^(j p) := by exact_mod_cast shift p hp
      rw [e,div_pow,one_pow]
      field_simp
    have g := finiteGeom (T.image j) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at g
    have first : (B:ℚ) < w := by exact_mod_cast big w hw
    calc
      _ = (2/((w:ℚ)+1))*∑i∈T.image j,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ (2/((w:ℚ)+1))*2 := mul_le_mul_of_nonneg_left g (by positivity)
      _ = 4/((w:ℚ)+1) := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity

theorem twoPrimeLeafCharge (T : Finset ℕ) {B z y : ℕ} (zpr : z.Prime) (ypr : y.Prime) (ne : z≠y)
    (big : ∀ p∈T, B<p) (odd : ∀p∈T, p%2=1)
    (smooth : ∀p∈T, ∀r : ℕ, r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 12/((B:ℚ)+1) +
      2*((z:ℚ)/(z-1)*(y:ℚ)/(y-1)-1-1/z-1/y) := by
  classical
  let a (p : ℕ) := (p+1)/2
  let k (p : ℕ) := (a p).factorization 2
  let u (p : ℕ) := a p / 2^(k p)
  have half (p : ℕ) (hp : p∈T) : 2*a p = p+1 := by
    have h := odd p hp
    dsimp [a]; omega
  have posA (p : ℕ) (hp : p∈T) : 0<a p := by have h := half p hp; omega
  have form (p : ℕ) (hp : p∈T) : p+1 = 2 * 2^(k p)*u p := by
    rw [mul_assoc,Nat.ordProj_mul_ordCompl_eq_self (a p) 2,half p hp]
  have unitData (p : ℕ) (hp : p∈T) :
      u p ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣u p → r∈({z,y}:Finset ℕ) := by
    refine ⟨(Nat.ordCompl_pos 2 (posA p hp).ne').ne',?_⟩
    intro r hr hd
    have r2 : r≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (posA p hp).ne' hd
    have dp : r∣p+1 := (form p hp) ▸ (dvd_mul_of_dvd_right hd _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using smooth p hp r hr r2 dp
  let U := (T.image u).filter (fun v => v≠1 ∧ v≠z ∧ v≠y)
  let D := insert 1 (insert z (insert y U))
  have yU : y ∉ U := fun h => (Finset.mem_filter.mp h).2.2.2 rfl
  have zU : z ∉ insert y U := by
    intro h
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp h).resolve_left ne)).2.2.1 rfl
  have oneD : 1 ∉ insert z (insert y U) := by
    intro h
    have hu := (Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left zpr.ne_one.symm)).resolve_left ypr.ne_one.symm
    exact (Finset.mem_filter.mp hu).2.1 rfl
  have maps (p : ℕ) (hp : p∈T) : u p ∈ D := by
    by_cases a : u p=1
    · exact Finset.mem_insert.mpr (Or.inl a)
    by_cases b : u p=z
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl b))
    by_cases c : u p=y
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl c)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,a,b,c⟩)))
  have allowed (d : ℕ) (hd : d∈D) :
      d ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣d → r∈({z,y}:Finset ℕ) := by
    rcases Finset.mem_insert.mp hd with h|h
    · subst d
      exact ⟨one_ne_zero,fun r hr rd=>(hr.not_dvd_one rd).elim⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨zpr.ne_zero, fun r hr rd => Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr zpr).mp rd))⟩
    rcases Finset.mem_insert.mp h with h|h
    · subst d
      exact ⟨ypr.ne_zero,fun r hr rd=>Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr ypr).mp rd))⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
    exact unitData p hp
  have recips := smooth_recip ({z,y}:Finset ℕ) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with h|h
    · exact h ▸ zpr
    · exact (Finset.mem_singleton.mp h) ▸ ypr) D allowed
  change (∑d∈insert 1 (insert z (insert y U)), 1/(d:ℚ)) ≤ _ at recips
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU,
    Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at recips
  norm_num only [Nat.cast_one,div_one] at recips
  let fiber (d : ℕ) := T.filter (fun p => u p=d)
  have cutoff (d : ℕ) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 4/((B:ℚ)+1) := by
    apply dyadicTail (d:=d) _ (fun p hp => big p (Finset.mem_filter.mp hp).1)
    intro p hp
    obtain ⟨ht,eq⟩ := Finset.mem_filter.mp hp
    exact ⟨k p+1,by rw [pow_succ',←eq]; exact form p ht⟩
  have tail (d : ℕ) (_hd : d∈U) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 2*(1/(d:ℚ)) := by
    have inj : Set.InjOn k (fiber d) := by
      intro p hp q hq eq
      have sp := form p (Finset.mem_filter.mp hp).1
      have sq := form q (Finset.mem_filter.mp hq).1
      rw [eq,(Finset.mem_filter.mp hp).2] at sp
      rw [(Finset.mem_filter.mp hq).2] at sq
      omega
    have term (p : ℕ) (hp : p∈fiber d) : 2/((p:ℚ)+1) = 1/(d:ℚ)*(1/2:ℚ)^(k p) := by
      have sp := form p (Finset.mem_filter.mp hp).1
      rw [(Finset.mem_filter.mp hp).2] at sp
      have e : (p:ℚ)+1=2*(2:ℚ)^(k p)*d := by exact_mod_cast sp
      rw [e,div_pow,one_pow]
      field_simp
    have geom := finiteGeom ((fiber d).image k) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at geom
    calc
      _ = 1/(d:ℚ)*∑i∈(fiber d).image k,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ 1/(d:ℚ)*2 := mul_le_mul_of_nonneg_left geom (by positivity)
      _ = _ := mul_comm _ _
  have tailSum := Finset.sum_le_sum tail
  rw [←Finset.mul_sum] at tailSum
  rw [← Finset.sum_fiberwise_of_maps_to (g:=u) (t:=D) maps]
  change (∑d∈insert 1 (insert z (insert y U)), ∑p∈fiber d,2/((p:ℚ)+1)) ≤ _
  rw [Finset.sum_insert oneD,Finset.sum_insert zU,Finset.sum_insert yU]
  linear_combination 2*recips + tailSum + cutoff 1 + cutoff z + cutoff y


theorem pairForestTail (P F : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (yz : y≠3967)
    (data : ∀p∈P, p.Prime ∧ p≠2 ∧ B<p) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=3967 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((3967:ℚ)/3966*y/(y-1)-1-1/3967-1/y) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let K := L.filter (child F)
  let H := L \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sK : K⊆L := Finset.filter_subset _ _
  have sH : H⊆L := Finset.sdiff_subset
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans sL) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast (data p (sL (sK hp))).2.2
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sH hp)
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=3967 ∨ r=y := by
    obtain ⟨hpL,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hpL
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpL,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 3967) yp yz.symm
    (fun p hp => (data p (far hp)).2.2)
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2.1) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (3967:ℚ)-1=3966 by norm_num] at charge
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    rw [←split]
    linarith only [charge,kcharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2.1
        (data p (sI hp)).1 (data p (sI hp)).2.1 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

theorem pairOddCollision {n p q r : ℕ} (hn : IUP n)
    (hp : p∈n.primeFactors) (hq : q∈n.primeFactors) (op : n.factorization p%2=1)
    (oq : n.factorization q%2=1) (cp : r.Coprime 2) (sq : ¬r^2∣n)
    (dp : r∣p+1) (dq : r∣q+1) : p=q := by
  by_contra ne
  obtain ⟨hpos,eq⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at eq
  have dvd {s : ℕ} (o : n.factorization s%2=1) (d : r∣s+1) : r∣1+s^n.factorization s := by
    rw [add_comm]
    exact d.trans (by simpa only [pow_one] using odd_multiple_factor (b:=s) (d:=1) o)
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp hq
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => 1+s^n.factorization s) sub
  rw [Finset.prod_insert (by simpa using ne),Finset.prod_singleton,eq] at both
  apply sq
  apply (cp.pow_left 2).dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul (dvd op dp) (dvd oq dq)).trans both

theorem unitComponentBalance {n : ℕ} (hn : IUP n) :
    (∏p∈n.primeFactors,(1+1/(p:ℚ)^n.factorization p))=2 := by
  have hpos := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1
  have nz : (n:ℚ)≠0 := by exact_mod_cast hpos.ne'
  have num : (∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p))=2*n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have den : (∏p∈n.primeFactors,(p:ℚ)^n.factorization p)=n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hpos.ne'
  calc
    _ = ∏p∈n.primeFactors,(1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have pn : (p:ℚ)≠0 := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
      field_simp
      ring
    _ = _ := by rw [Finset.prod_div_distrib,num,den]; field_simp


theorem listWeightIdentity (L : List ℕ) (nd : L.Nodup) (pos : ∀ p∈L, 0<p) :
    0 < (L.prod:ℚ) ∧
    (∏ p∈L.toFinset, (1+1/(p:ℚ))) * (L.prod:ℚ) = ((L.map Nat.succ).prod:ℚ) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h,nds⟩ := List.nodup_cons.mp nd
    obtain ⟨dpos,formula⟩ := ih nds (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have pp : (0:ℚ)<p := by exact_mod_cast pos p (List.mem_cons_self ..)
    have pm : p∉ps.toFinset := by simpa only [List.mem_toFinset] using h
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul,Nat.cast_succ,List.toFinset_cons,
      Finset.prod_insert pm]
    refine ⟨mul_pos pp dpos,?_⟩
    calc
      _ = ((1+1/(p:ℚ))*p) * ((∏ q∈ps.toFinset, (1+1/(q:ℚ))) * (ps.prod:ℚ)) := by ring
      _ = _ := by rw [formula]; field_simp

theorem weightsBySubset {X Y : Finset ℕ} (h : X⊆Y) :
    (∏ p∈X, (1+1/(p:ℚ))) ≤ ∏ p∈Y, (1+1/(p:ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _; exact le_add_of_nonneg_right (by positivity)

theorem belowWeightWindow (X : Finset ℕ) (L : List ℕ) (sub : X⊆L.toFinset)
    (nd : L.Nodup) (pos : ∀p∈L,0<p) (floorNat : ℕ)
    (hlo : (floorNat:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (no : List ℕ) (absent : ∀p∈no, p∉X)
    (lt : let avail := L.filter fun p => decide (p∉no)
          (avail.map Nat.succ).prod*10000000000000 < floorNat*avail.prod) : False := by
  let A := L.filter fun p => decide (p∉no)
  have cap : X⊆A.toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hp),decide_eq_true (fun h=> absent p h hp)⟩
  obtain ⟨dp,eq⟩ := listWeightIdentity A (nd.filter _) (fun p h=>pos p (List.mem_filter.mp h).1)
  have lim := mul_le_mul_of_nonneg_right (hlo.trans (weightsBySubset cap)) dp.le
  rw [eq] at lim
  have lt' : ((A.map Nat.succ).prod:ℚ)*10000000000000 < (floorNat:ℚ)*(A.prod:ℚ) := by exact_mod_cast lt
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem window (p : ℕ) (hp : p.Prime) (lo : 151<p) (cap : p≤10000000)
    (residue : p%3=1)
    (available : ∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[31,223,607] ++ 65537 :: ([3967,7933,8191,16381,19423,37633,63463,63487,126943,131071,155383,253951,262111,262147,507901,524221,524287,602143,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8123383,8126401,8126431,8662657,9630661,9943873]: List ℕ))
    (sq : ∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) : p∈([3967,7933,8191,16381,19423,37633,63463,63487,126943,131071,155383,253951,262111,262147,507901,524221,524287,602143,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8123383,8126401,8126431,8662657,9630661,9943873,3,5,7,19,31,223,607,433,991,1213,1783,65537]: List ℕ) := by
  let slots := [31,223,607]
  let cands := [3967,7933,8191,16381,19423,37633,63463,63487,126943,131071,155383,253951,262111,262147,507901,524221,524287,602143,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8123383,8126401,8126431,8662657,9630661,9943873]
  let accepted := [3967,7933,8191,16381,19423,37633,63463,63487,126943,131071,155383,253951,262111,262147,507901,524221,524287,602143,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8123383,8126401,8126431,8662657,9630661,9943873,3,5,7,19,31,223,607,433,991,1213,1783,65537]
  let lim : ℕ := 5000000
  let bases := slots ++ cands
  let testDivisors := [5,7,11,13,17,19,23,29,41,47,53,59,89,137,163,181,211,223,233,419,587,683,1051,1321,1543,1567,2017]

  let sp (limit : ℕ) (L : List ℕ) : List ℕ :=
    L.foldr (fun q rest => rest ++ ((rest.map (q * ·)).filter (· ≤ limit))) [1]
  have subNil (limit : ℕ) : sp limit [] = [1] := rfl
  have subCons (limit q : ℕ) (qs : List ℕ) : sp limit (q::qs) =
      sp limit qs ++ (((sp limit qs).map (q * ·)).filter (· ≤ limit)) := rfl

  have product_mem {L : List ℕ} {T : Finset ℕ} {limit : ℕ}
      (allowed : ∀ x ∈ T, x ∈ L) (pos : ∀ x ∈ T, 0 < x) (cap : ∏ x ∈ T, x ≤ limit) :
      (∏ x ∈ T, x) ∈ sp limit L := by
    induction L generalizing T with
    | nil =>
      have ht : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => List.not_mem_nil (allowed x hx))
      simp [ht,subNil]
    | cons q qs ih =>
      rw [subCons, List.mem_append]
      by_cases hq : q ∈ T
      · right
        have allow : ∀ x ∈ T.erase q, x ∈ qs := by
          intro x hx
          exact (List.mem_cons.mp (allowed x (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have eq := Finset.mul_prod_erase T (fun x : ℕ => x) hq
        have le : (∏ x ∈ T.erase q, x) ≤ ∏ x ∈ T, x := by
          rw [← eq]
          exact Nat.le_mul_of_pos_left _ (pos q hq)
        refine List.mem_filter.mpr ⟨?_, by simpa using cap⟩
        exact List.mem_map.mpr ⟨_, ih allow (fun x hx => pos x (Finset.mem_erase.mp hx).2) (le.trans cap),eq⟩
      · left
        exact ih (fun x hx => (List.mem_cons.mp (allowed x hx)).resolve_left (fun e => hq (e ▸ hx))) pos cap

  let oddProducts := [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933,3967,607,4971937,4815331,2407969,223,4331329,3652963,1826593,1769059,884641,135361,31,4816873,4063201,3935233,1968097,1967353,1166623,602113,507811,253921,245923,122977,18817,6913,4196191]
  have productTable : sp lim bases = oddProducts := by
    have h0 : sp lim [] = [1] := rfl
    have h1 : sp lim (cands.drop 31) = [1] := by
      decide
    have h2 : sp lim (cands.drop 30) = [1] := by
      decide
    have h3 : sp lim (cands.drop 29) = [1] := by
      decide
    have h4 : sp lim (cands.drop 28) = [1] := by
      decide
    have h5 : sp lim (cands.drop 27) = [1] := by
      decide
    have h6 : sp lim (cands.drop 26) = [1] := by
      decide
    have h7 : sp lim (cands.drop 25) = [1] := by
      decide
    have h8 : sp lim (cands.drop 24) = [1,4194271] := by
      decide
    have h9 : sp lim (cands.drop 23) = [1,4194271,2096893] := by
      decide
    have h10 : sp lim (cands.drop 22) = [1,4194271,2096893,2031103] := by
      decide
    have h11 : sp lim (cands.drop 21) = [1,4194271,2096893,2031103,1769281] := by
      decide
    have h12 : sp lim (cands.drop 20) = [1,4194271,2096893,2031103,1769281,1048573] := by
      decide
    have h13 : sp lim (cands.drop 19) = [1,4194271,2096893,2031103,1769281,1048573,1048447] := by
      decide
    have h14 : sp lim (cands.drop 18) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423] := by
      decide
    have h15 : sp lim (cands.drop 17) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143] := by
      decide
    have h16 : sp lim (cands.drop 16) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287] := by
      decide
    have h17 : sp lim (cands.drop 15) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221] := by
      decide
    have h18 : sp lim (cands.drop 14) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901] := by
      decide
    have h19 : sp lim (cands.drop 13) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147] := by
      decide
    have h20 : sp lim (cands.drop 12) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111] := by
      decide
    have h21 : sp lim (cands.drop 11) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951] := by
      decide
    have h22 : sp lim (cands.drop 10) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383] := by
      decide
    have h23 : sp lim (cands.drop 9) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071] := by
      decide
    have h24 : sp lim (cands.drop 8) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943] := by
      decide
    have h25 : sp lim (cands.drop 7) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487] := by
      decide
    have h26 : sp lim (cands.drop 6) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463] := by
      decide
    have h27 : sp lim (cands.drop 5) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633] := by
      decide
    have h28 : sp lim (cands.drop 4) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423] := by
      decide
    have h29 : sp lim (cands.drop 3) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381] := by
      decide
    have h30 : sp lim (cands.drop 2) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191] := by
      decide
    have h31 : sp lim (cands.drop 1) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933] := by
      decide
    have h32 : sp lim cands = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933,3967] := by
      decide
    have h33 : sp lim (607 :: cands) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933,3967,607,4971937,4815331,2407969] := by
      rw [subCons,h32]
      decide
    have h34 : sp lim (223 :: 607 :: cands) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933,3967,607,4971937,4815331,2407969,223,4331329,3652963,1826593,1769059,884641,135361] := by
      rw [subCons,h33]
      decide
    have h35 : sp lim (31 :: 223 :: 607 :: cands) = [1,4194271,2096893,2031103,1769281,1048573,1048447,1015423,602143,524287,524221,507901,262147,262111,253951,155383,131071,126943,63487,63463,37633,19423,16381,8191,7933,3967,607,4971937,4815331,2407969,223,4331329,3652963,1826593,1769059,884641,135361,31,4816873,4063201,3935233,1968097,1967353,1166623,602113,507811,253921,245923,122977,18817,6913,4196191] := by
      rw [subCons,h34]
      decide
    exact h35

  let coveredRow (u : ℕ) : Prop := ∀ k ∈ List.range 36, ∀ j ∈ List.range 3,
      let p := 2^k*65537^j*u-1
      0 < k → 151 < p → p ≤ 10000000 → p%3=1 →
      p ∈ accepted ∨ ∃ d ∈ testDivisors, 1<d ∧ d<p ∧ d∣p
  let checkEntry (u k j : ℕ) : Bool :=
    let p := 2^k*65537^j*u-1
    if k=0 ∨ p≤151 ∨ 10000000<p ∨ p%3≠1 then true
    else if p∈accepted then true
    else testDivisors.any fun d => decide (1<d ∧ d<p ∧ p%d=0)
  let checkRow (u : ℕ) : Bool :=
    (List.range 36).all fun k => (List.range 3).all fun j => checkEntry u k j
  have rowSound {u : ℕ} (ok : checkRow u = true) : coveredRow u := by
    intro k hk j hj
    dsimp only
    intro kp l h r
    have val : checkEntry u k j = true := List.all_eq_true.mp (List.all_eq_true.mp ok k hk) j hj
    unfold checkEntry at val
    dsimp only at val
    rw [if_neg (by omega)] at val
    by_cases mem : 2^k*65537^j*u-1 ∈ accepted
    · exact Or.inl mem
    · rw [if_neg mem] at val
      obtain ⟨d,hd,w⟩ := List.any_eq_true.mp val
      have w' := of_decide_eq_true w
      exact Or.inr ⟨d,hd,w'.1,w'.2.1,Nat.dvd_of_mod_eq_zero w'.2.2⟩
  have coverTable : ∀u∈oddProducts,coveredRow u := by
    intro u hu
    apply rowSound
    simp only [oddProducts,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals decide

  let a := (p+1)/2
  let k := a.factorization 2
  let m := a / 2^k
  let j := m.factorization 65537
  let t := m / 65537^j
  have odd := hp.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have ha : 2*a=p+1 := by dsimp [a]; omega
  have ha0 : 0<a := by omega
  have em : 2^k*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dm : m∣a := Nat.ordCompl_dvd a 2
  have hm : m≠0 := (Nat.ordCompl_pos 2 ha0.ne').ne'
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two ha0.ne'
  have et : 65537^j*t=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have dt : t∣m := Nat.ordCompl_dvd m 65537
  have tz : ¬65537∣t := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 65537) hm
  have da : a∣p+1 := ha ▸ dvd_mul_left a 2
  have dshift := dt.trans (dm.trans da)
  have t2 : ¬2∣t := fun h => m2 (h.trans dt)
  have ss : Squarefree t := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    have dr := (dvd_mul_right r r).trans hd
    have r2 : r≠2 := by rintro rfl; exact t2 dr
    have rz : r≠65537 := by rintro rfl; exact tz dr
    exact sq r hr r2 rz (by simpa only [pow_two] using hd.trans dshift)
  have allow (r : ℕ) (hr : r∈t.primeFactors) : r∈bases := by
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hr
    have r2 : r≠2 := by rintro rfl; exact t2 div
    have rz : r≠65537 := by rintro rfl; exact tz div
    rcases List.mem_append.mp (available r pr r2 (div.trans dshift)) with h|h
    · exact List.mem_append_left cands h
    · exact List.mem_append_right slots ((List.mem_cons.mp h).resolve_left rz)
  have eq := Nat.prod_primeFactors_of_squarefree ss
  have bound : ∏r∈t.primeFactors,r ≤ lim := by
    rw [eq]
    have le := Nat.le_of_dvd ha0 (dt.trans dm)
    clear * - le ha cap
    omega
  have mem := product_mem (L:=bases) allow (fun r hr=>(Nat.mem_primeFactors.mp hr).1.pos) bound
  rw [productTable,eq] at mem
  have hk : k+1<36 := by
    by_contra! h
    have hlarge : (2:ℕ)^35≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have le := Nat.le_of_dvd ha0 (show 2^k∣a from ⟨m,em.symm⟩)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have hj : j<3 := by
    by_contra! h
    have hlarge : (65537:ℕ)^3≤65537^j := Nat.pow_le_pow_right (by decide) h
    have le := Nat.le_of_dvd ha0 ((show 65537^j∣m from ⟨t,et.symm⟩).trans dm)
    norm_num at hlarge
    clear * - hlarge le ha cap
    omega
  have form : 2^(k+1)*65537^j*t-1=p := by rw [mul_assoc,et,pow_succ',mul_assoc,em,ha]; omega
  have row := coverTable t mem (k+1) (List.mem_range.mpr hk) j (List.mem_range.mpr hj)
  dsimp only at row
  rw [form] at row
  rcases row (by omega) lo cap residue with hc|⟨d,_,hd1,hdp,hd⟩
  · exact hc
  · rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega


lemma coreRatioValue : (∏ p ∈ ([3,5,7,19,31,223,607] : List ℕ).toFinset,
    (1+1/(p:ℚ))) = 8388608/4196191 := by
  change (∏ p ∈ ({3,5,7,19,31,223,607} : Finset ℕ), (1+1/(p:ℚ))) = _
  norm_num [Finset.prod_insert]

set_option maxHeartbeats 1200000 in
theorem pairSimpleConstraints {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : IUP n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 3967) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 65000<y) (yz : y≠3967) (yb : 65000≤B) (_zb : 3967≤B)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠3967 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607]:List ℕ),p∣n)
    (opt : ∀p∈opts, 607<p ∧ p≤B ∧ p≠3967 ∧ p≠y)
    (support : ∀p∈n.primeFactors,p≠2 → p≠3967 → p≠y → p≤B →
      p∈([3,5,7,19,31,223,607]:List ℕ) ∨ p∈opts)
    {b : ℚ} (budget : 2*((7+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((3967:ℚ)/3966*y/(y-1)-1-1/3967-1/y)≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(3967:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (4196191/4194304)*(1-b)) :
    ∃X : Finset ℕ, X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 4196191/4194304 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠3967 → r≠y → r∣p+1 → r∣q+1 → False) := by
  classical
  let core := [3,5,7,19,31,223,607]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let P := n.primeFactors.filter (fun p => B<p ∧ p≠y)
  let F := C∪X
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠3967) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤607 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤607 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 607<p ∧ p≤B ∧ p≠3967 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ B<p := ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠3967 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,big⟩ := pdata h
      exact ⟨mem,by omega,by omega,(Finset.mem_filter.mp h).2.2⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠3967) (py : p≠y) : p∈P∪F := by
    by_cases big : B<p
    · exact pMem (Finset.mem_filter.mpr ⟨hp,big,py⟩)
    rcases support p hp p2 pz py (Nat.le_of_not_gt big) with hc|hx
    · exact cMem (List.mem_toFinset.mpr hc)
    · exact xMem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hp⟩)
  have fcard : F.card ≤ 7+opts.length := by
    have ccard : C.card=7 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  have tail := pairForestTail P F yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1,(pdata hp).2⟩) fcard
    (by
      intro p hp r hr h2 d
      by_cases rz : r=3967
      · exact Or.inl rz
      by_cases ry : r=y
      · exact Or.inr (Or.inl ry)
      exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) hr h2 d) h2 rz ry)))
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 3967) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 3967 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=3967
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : 3967∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 3967 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := by
    apply Finset.disjoint_left.mpr
    intro p hp hf
    have big := (pdata hp).2
    rcases Finset.mem_union.mp hf with h|h
    · have v := (cdata h).2.2; omega
    · exact (Nat.not_lt_of_ge (xdata h).2.2.1) big
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=8388608/4196191 from coreRatioValue] at bal
  have exactG : f 2*f 3967*f y*R X*R P=4196191/4194304 := by
    linear_combination (4196191/8388608:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 3967)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 3967) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 3967)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(3967:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 4196191/4194304 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 3967*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 3967*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 3967*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  refine ⟨X,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)

private abbrev opts : List ℕ := [7933,8191,16381,19423,37633,63463,63487,126943,131071,155383,253951,262111,262147,507901,524221,524287,602143,1015423,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8123383,8126401,8126431,8662657,9630661,9943873]
private abbrev core : List ℕ := [3,5,7,19,31,223,607]

set_option maxHeartbeats 1400000 in
private theorem coverWindow {n y : ℕ} (hn : IUP n)
    (_yp : y.Prime) (big : y=65537 ∨ 10000001<y)
    (simple : ∀r : ℕ,r.Prime → r≠2 → r≠3967 → r≠y → ¬r^2∣n)
    (known : ∀p∈core,p∣n)
    (gap : ∀p : ℕ,p.Prime → p∣n → p<152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (excluded : ∀p∈([433,991,1213,1783]:List ℕ),¬p∣n) :
    ∀p∈n.primeFactors,p≠2 → p≠3967 → p≠y → p≤10000000 → p∈core ∨ p∈opts := by
  have yl : 65537≤y := by rcases big with h|h <;> omega
  have nn := hn.2.ne'
  have data : ∀q∈core,q.Prime ∧ q≠2 ∧ q≠3967 ∧ q<65537 := by
    intro q h; simp only [core,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have spent : ∀r∈core,r∉([31,223,607]:List ℕ) → ∃t∈core,r∣t+1 := by decide
  have cp {r : ℕ} (pr : r.Prime) (r2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm)).symm
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro pm p2 pz py ub
    by_cases pc : p∈core
    · exact Or.inl pc
    obtain ⟨pr,pn,_⟩ := Nat.mem_primeFactors.mp pm
    have lo : 151<p := by
      by_contra! low
      have h := gap p pr pn (by omega)
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at pc
      clear * - pc h p2
      omega
    have exp : n.factorization p=1 := by
      have pos := pr.factorization_pos_of_dvd nn pn
      have le := mt (pr.pow_dvd_iff_le_factorization nn).mpr (simple p pr p2 pz py)
      omega
    have shift {r : ℕ} (cop : r.Coprime 2) (dvd : r∣p+1) : r∣n :=
      component_divisor hn pr pn cop (by simpa [exp] using dvd)
    have unused {r t : ℕ} (rp : r.Prime) (r2 : r≠2) (rz : r≠3967) (ry : r≠y)
        (ht : t∈core) (dr : r∣p+1) (dt : r∣t+1) : False := by
      have htD := data t ht
      have htP := Nat.mem_primeFactors.mpr ⟨htD.1, known t ht,nn⟩
      have te : n.factorization t=1 := by
        have pos := htD.1.factorization_pos_of_dvd nn (known t ht)
        have le := mt (htD.1.pow_dvd_iff_le_factorization nn).mpr
          (simple t htD.1 htD.2.1 htD.2.2.1 (ne_of_lt (lt_of_lt_of_le htD.2.2.2 yl)))
        omega
      exact pc ((pairOddCollision hn pm htP (by simp [exp]) (by simp [te])
        (cp rp r2) (simple r rp r2 rz ry) dr dt) ▸ ht)
    have res : p%3=1 := by
      have h0 : ¬3∣p := fun h => (ne_of_gt (show p>3 by omega)) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h).symm
      have h1 : ¬3∣p+1 := fun h => unused Nat.prime_three (by decide) (by decide) (by omega) (by decide : 5∈core) h (by decide)
      clear * - h0 h1
      omega
    have cert := window p pr lo ub res (by
      intro r rp r2 dv
      have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rp r2 pr p2 dv
      change r∈[31,223,607] ++ 65537 :: 3967 :: opts
      by_cases rZ : r=3967
      · exact List.mem_append_right _ (by simp [rZ])
      by_cases rY : r=y
      · have h : r=65537 := by rcases big with h|h <;> omega
        exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl h))
      have rd := shift (cp rp r2) dv
      rcases ih r (by omega) (Nat.mem_primeFactors.mpr ⟨rp,rd,nn⟩) r2 rZ rY (by omega) with hc|hx
      · apply List.mem_append_left
        by_contra ns
        obtain ⟨t,ht,dt⟩ := spent r hc ns
        exact unused rp r2 rZ rY ht dv dt
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (by
        intro r rp r2 r65 ds
        have bound := Nat.le_of_dvd (Nat.succ_pos p) ds
        by_cases rz : r=3967
        · clear * - rz bound ub
          subst r; norm_num at bound; omega
        by_cases ry : r=y
        · have rle := Nat.le_of_dvd (Nat.succ_pos p) (dvd_trans (dvd_pow_self r (by decide : 2≠0)) ds)
          clear * - rle big ry r65 ub
          rcases big with h|h <;> omega
        exact simple r rp r2 rz ry (shift ((cp rp r2).pow_left 2) ds))
    change p∈3967 :: ((opts ++ core) ++ ([433,991,1213,1783,65537]:List ℕ)) at cert
    rcases List.mem_cons.mp cert with h|h
    · exact (pz h).elim
    rcases List.mem_append.mp h with h|other
    · rcases List.mem_append.mp h with h|h
      · exact Or.inr h
      · exact Or.inl h
    · have suff : p∈([433,991,1213,1783]:List ℕ) ∨ p=65537 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false,or_assoc] using other
      rcases suff with bad|eq
      · exact (excluded p bad pn).elim
      · subst p; norm_num at res

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
private theorem exclude {n y : ℕ} (hn : IUP n)
    (yp : y.Prime) (big : y=65537 ∨ 10000001<y)
    (simple : ∀r : ℕ,r.Prime → r≠2 → r≠3967 → r≠y → ¬r^2∣n)
    (known : ∀p∈core,p∣n)
    (gap : ∀p : ℕ,p.Prime → p∣n → p<152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31)
    (excluded : ∀p∈([433,991,1213,1783]:List ℕ),¬p∣n)
    (ha : 48≤n.factorization 2) (hz : 2≤n.factorization 3967) (hy : 2≤n.factorization y) : False := by
  have yl : 65537≤y := by rcases big with h|h <;> omega
  have yq : (65537:ℚ)≤y := by exact_mod_cast yl
  have ypos : 0<(y:ℚ) := by exact_mod_cast yp.pos
  have y1 : 0<(y:ℚ)-1 := by linarith
  have inv : 1/((y:ℚ)-1)≤1/65536 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have inv2 : 1/((y:ℚ)*((y:ℚ)-1))≤1/(65537*65536) :=
    one_div_le_one_div_of_le (by norm_num) (mul_le_mul yq (by linarith) (by norm_num) ypos.le)
  have recid : (3967:ℚ)/3966*y/(y-1)-1-1/3967-1/y =
      1/(3967*3966) + 1/((y:ℚ)*((y:ℚ)-1)) + (1/3966)*(1/((y:ℚ)-1)) := by
    field_simp; ring
  have budget : 2*((7+opts.length:ℕ):ℚ)/(10000000+1)+12/(10000000+1)+
      2*((3967:ℚ)/3966*y/(y-1)-1-1/3967-1/y)≤274452330968605219/30715582862404117266432 := by
    rw [recid]
    rw [show opts.length=31 by decide]
    push_cast
    linarith only [inv,inv2]
  have ymax : 1/(y:ℚ)^2≤1/(65537:ℚ)^2 :=
    one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) yq 2)
  obtain ⟨X,sub,hi,lo,closed,unique⟩ := pairSimpleConstraints (B:=10000000) (floorNat:=10004408927537) opts hn ha hz yp hy
    (by omega) (by omega) (by decide) (by decide) simple known (by
      intro p hp
      have bounds := (show ∀p∈opts,607<p ∧ p≤10000000 ∧ p≠3967 ∧ p≠65537 by decide) p hp
      refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,?_⟩
      clear * - bounds big
      rcases big with eq|gt <;> omega)
    (coverWindow hn yp big simple known gap excluded) budget (by norm_num) (by
      linarith only [ymax])

  by_cases yes7933 : 7933 ∈ X
  · by_cases yes8191 : 8191 ∈ X
    · by_cases yes16381 : 16381 ∈ X
      · by_cases yes19423 : 19423 ∈ X
        · have no37633 : 37633 ∉ X := fun hp => unique hp yes19423 (by decide) (by norm_num : Nat.Prime 607) (by decide) (by decide) (by omega) (by decide) (by decide)
          apply belowWeightWindow X opts sub (by decide) (by decide) 10004408927537 lo [37633] _ (by decide)
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          obtain rfl := hp
          assumption
        · have no19423 := yes19423
          apply belowWeightWindow X opts sub (by decide) (by decide) 10004408927537 lo [19423] _ (by decide)
          intro p hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          obtain rfl := hp
          assumption
      · have no16381 := yes16381
        apply belowWeightWindow X opts sub (by decide) (by decide) 10004408927537 lo [16381] _ (by decide)
        intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        obtain rfl := hp
        assumption
    · have no8191 := yes8191
      apply belowWeightWindow X opts sub (by decide) (by decide) 10004408927537 lo [8191] _ (by decide)
      intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      obtain rfl := hp
      assumption
  · have no7933 := yes7933
    apply belowWeightWindow X opts sub (by decide) (by decide) 10004408927537 lo [7933] _ (by decide)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    obtain rfl := hp
    assumption
end Repeated3967
set_option maxRecDepth 4000 in
set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H1_R1.H2 := by
  refine ⟨47,?_⟩
  intro n hn hns S hs had hcap h4 h3 h5 h7 h19 hN h16 h64 h31 gap h607 h223 n433 n991 n1213 n1783 h3967 e1 e2 e3 e4 e5 hc phase extra incoming
  by_cases small : padicValNat 2 n≤47
  · exact small
  have ha : 48≤padicValNat 2 n := Nat.succ_le_of_lt (Nat.lt_of_not_ge small)
  have hZ : 2≤n.factorization 3967 := incoming.1
  have zd : 3967∈S := (hs _).mpr ⟨by norm_num,by decide,((by norm_num : Nat.Prime 3967).pow_dvd_iff_le_factorization hn.2.ne').mpr hZ⟩
  obtain ⟨y,hy,hyseed,hy3⟩ := (hN S (Finset.Subset.refl S) (fun p hp => ⟨((hs p).mp hp).1,had p hp⟩) hcap).1
  have yz : y≠3967 := by intro h; subst y; norm_num at hy3
  have ym : y∈S.erase 3967 := Finset.mem_erase.mpr ⟨yz,hy⟩
  have yP := ((hs y).mp hy).1
  have big : y=65537 ∨ 10000001<y := by
    rcases phase with ⟨_,eq⟩|⟨_,all⟩
    · exact Or.inl (Finset.mem_singleton.mp (eq ▸ ym))
    · right
      obtain ⟨k,hk⟩ := all y ym
      by_contra! low
      have hpos := yP.two_le
      have h : y=4194305 ∨ y=8388609 := by
        clear * - hk hpos low
        omega
      rcases h with rfl|rfl <;> norm_num at yP
  have simple (p : ℕ) (pr : p.Prime) (p2 : p≠2) (pz : p≠3967) (py : p≠y) : ¬p^2∣n := by
    intro sq
    have pm := Finset.mem_erase.mpr ⟨pz,(hs p).mpr ⟨pr,p2,sq⟩⟩
    exact py (Finset.card_le_one.mp hc p pm y ym)
  apply False.elim
  apply Repeated3967.exclude hn yP big simple
  · intro p hp; simp only [Repeated3967.core,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · exact gap
  · intro p hp; simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact n433
    · exact n991
    · exact n1213
    · exact n1783
  · simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  · exact hZ
  · exact (yP.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs y).mp hy).2.2
