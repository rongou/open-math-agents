import OMAReductions.R_oeis_a374916_R1

open OMA.S_oeis_a374916 PrimorialTriples

namespace PrimorialSupportObstruction

private theorem rad_primorial (t : ℕ) : rad (primorial t) = primorial t := by
  rw [rad,primeFactors_primorial,primorial_eq_prod_primesLE]

-- The two initial choices use the short greedy calculations in the merged parent.
private theorem initial_three : a (2+1)=3 := by
  let eligible : List ℕ → ℕ → Prop := fun l k => 0<k ∧ k∉l ∧
    k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧
    IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  have c : eligible [2,1] 3 := ⟨by decide,by decide,by decide,by decide,3,by
    change rad 6=primorial 3
    rw [show 6=primorial 3 by decide,rad_primorial]⟩
  have upper : a (2+1) ≤ 3 := (chosen 0).2 c
  have fresh : a (2+1)∉[2,1] := (chosen 0).1.2.1
  have pos := (consecutive_positive 2).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  omega

private theorem initial_five : a (3+1)=5 := by
  let eligible : List ℕ → ℕ → Prop := fun l k => 0<k ∧ k∉l ∧
    k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧
    IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  have base : terms 1=[3,2,1] := by
    change a (2+1)::[2,1]=_
    rw [initial_three]
  have c : eligible (terms 1) 5 := by
    rw [base]
    exact ⟨by decide,by decide,by decide,by decide,5,by
      change rad 30=primorial 5
      rw [show 30=primorial 5 by decide,rad_primorial]⟩
  have upper : a (3+1)≤5 := (chosen 1).2 c
  have fresh : a (3+1)∉[3,2,1] := base ▸ (chosen 1).1.2.1
  have pos := (consecutive_positive 3).1
  have cop : (a (3+1)).Coprime 2 := (triple 1).1
  have neq : a (3+1)≠4 := by
    intro eq
    rw [eq] at cop
    exact (by decide : ¬Nat.Coprime 4 2) cop
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  omega

private theorem support_divisibility {u v p : ℕ} (hp : p.Prime)
    (eq : (a (u+1)).primeFactors = (a (v+1)).primeFactors) :
    (p ∣ a (u+1)) ↔ (p ∣ a (v+1)) := by
  have u0 := (consecutive_positive u).1.ne'
  have v0 := (consecutive_positive v).1.ne'
  constructor
  · intro hu
    exact Nat.dvd_of_mem_primeFactors (eq ▸ hp.mem_primeFactors hu u0)
  · intro hv
    exact Nat.dvd_of_mem_primeFactors (eq.symm ▸ hp.mem_primeFactors hv v0)

private theorem support_phase {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    (eq : (a (u+1)).primeFactors=(a (v+1)).primeFactors) : u%3=v%3 := by
  have pu := index_classes u hu
  have pv := index_classes v hv
  have c1 := pu.1.symm.trans ((support_divisibility (by decide : Nat.Prime 2) eq).trans pv.1)
  have c2 := pu.2.1.symm.trans ((support_divisibility (by decide : Nat.Prime 3) eq).trans pv.2.1)
  omega

private theorem late_support (h : OMA.R_oeis_a374916_R1.H2) {u : ℕ} (hu : 1≤u) (N : ℕ) :
    ∃ v, N≤v ∧ 1≤v ∧ (a (u+1)).primeFactors=(a (v+1)).primeFactors := by
  let B := (Finset.range (N+1)).sup a
  obtain ⟨j,hj,hB,he⟩ := h (u+1) B (by omega)
  have large : N+1≤ j := by
    by_contra! hlt
    have le : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
    omega
  refine ⟨j-1,by omega,by omega,?_⟩
  simpa only [Nat.sub_add_cancel (show 1≤ j by omega)] using he.symm

-- The overlapping-triple argument from the parent, specialized to the prime
-- present in both triples.
private theorem coverage_step {p n : ℕ} (hp : p.Prime)
    (left : p ∣ a (n+1)*a (n+2)*a (n+3)) (right : p ∣ a (n+2)*a (n+3)*a (n+4)) :
    p ∣ a (n+1) ↔ p ∣ a (n+4) := by
  have c01 (u : p ∣ a (n+1)) (v : p ∣ a (n+2)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt u v (apart n)
  have c02 (u : p ∣ a (n+1)) (v : p ∣ a (n+3)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt v u (triple n).1
  have c13 (u : p ∣ a (n+4)) (v : p ∣ a (n+2)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt u v (triple (n+1)).1
  have c23 (u : p ∣ a (n+4)) (v : p ∣ a (n+3)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt u v (triple (n+1)).2.1
  simp only [hp.dvd_mul] at left right
  tauto

/-- If the tail has no missing triple for p, divisibility by p is fixed by
the position modulo three throughout that tail. -/
theorem coverage_freezes_phase {p N : ℕ} (hp : p.Prime)
    (cover : ∀ n, N≤n → p ∣ a (n+1)*a (n+2)*a (n+3))
    {i j : ℕ} (hi : N≤ i) (hj : N≤ j) (same : i%3=j%3) :
    p ∣ a (i+1) ↔ p ∣ a (j+1) := by
  have iterate (u : ℕ) (hu : N≤u) (k : ℕ) : p ∣ a (u+1) ↔ p ∣ a (u+3*k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := coverage_step hp (cover (u+3*k) (by omega))
        (cover (u+3*k+1) (by omega))
      simpa only [show u+3*(k+1)+1 = u+3*k+4 by omega] using ih.trans step
  have ordered (u v : ℕ) (hu : N≤u) (le : u≤v) (eq : u%3=v%3) :
      p ∣ a (u+1) ↔ p ∣ a (v+1) := by
    have e : v=u+3*((v-u)/3) := by omega
    conv_rhs => rw [e]
    exact iterate u hu _
  rcases le_total i j with le|le
  · exact ordered i j hi le same
  · exact (ordered j i hj le same.symm).symm

private theorem initial_omits_in_phase (p u : ℕ) (hp : 7≤p) :
    ∃ v, 1≤v ∧ v≤3 ∧ v%3=u%3 ∧ ¬ p ∣ a (v+1) := by
  rcases (show u%3=0 ∨ u%3=1 ∨ u%3=2 by omega) with h|h|h
  · exact ⟨3,by decide,by decide,by omega,fun hd =>
      (by omega : ¬ p≤5) (Nat.le_of_dvd (by decide) (initial_five ▸ hd))⟩
  · exact ⟨1,by decide,by decide,by omega,fun hd =>
      (by omega : ¬ p≤2) (Nat.le_of_dvd (by decide) hd)⟩
  · exact ⟨2,by decide,by decide,by omega,fun hd =>
      (by omega : ¬ p≤3) (Nat.le_of_dvd (by decide) (initial_three ▸ hd))⟩

/-- Recurrence of the three initial supports already forces a late gap
for every fixed prime greater than five. -/
theorem initial_supports_force_late_gaps (h : (∀ v, 1≤v → v≤3 → ∀ N, ∃ i, N≤ i ∧ 1≤ i ∧
      (a (v+1)).primeFactors=(a (i+1)).primeFactors)) (p N : ℕ)
    (hp : p.Prime) (hp7 : 7≤p) :
    ∃ n, N≤n ∧ ¬ p ∣ a (n+1)*a (n+2)*a (n+3) := by
  by_contra! cover
  obtain ⟨i,hi,hit⟩ := every_prime_repeats p hp (max N 1)
  obtain ⟨v,hv,hv3,phase,miss⟩ := initial_omits_in_phase p i hp7
  obtain ⟨j,hj,hjp,ej⟩ := h v hv hv3 N
  have same : i%3=j%3 := phase.symm.trans (support_phase hv hjp ej)
  exact miss ((support_divisibility hp ej).mpr
    ((coverage_freezes_phase hp cover (le_max_left N 1 |>.trans hi) hj same).mp hit))

/-- Full recurrence requires arbitrarily late triples missing every fixed
prime greater than five. -/
theorem H2_forces_late_gaps (h : OMA.R_oeis_a374916_R1.H2) (p N : ℕ)
    (hp : p.Prime) (hp7 : 7≤p) :
    ∃ n, N≤n ∧ ¬ p ∣ a (n+1)*a (n+2)*a (n+3) :=
  initial_supports_force_late_gaps (fun _ hv _ N => late_support h hv N) p N hp hp7

/-- A final 7-free triple would disprove the assigned recurrence hypothesis. -/
theorem H2_false_if_eventual_seven_coverage (N : ℕ)
    (cover : ∀ n, N≤n → 7 ∣ a (n+1)*a (n+2)*a (n+3)) : ¬ OMA.R_oeis_a374916_R1.H2 := by
  intro h
  obtain ⟨n,hn,missing⟩ := H2_forces_late_gaps h 7 N (by decide) le_rfl
  exact missing (cover n hn)

private theorem small_prime_cases {q : ℕ} (hp : q.Prime) (h7 : q<7) :
    q=2 ∨ q=3 ∨ q=5 := by
  have h4 : q≠4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have h6 : q≠6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
  have h2 := hp.two_le
  omega

private theorem small_support_transfer {u v : ℕ} (hu : 1≤u) (hv : 1≤v)
    (phase : u%3=v%3) (small : ∀ p ∈ (a (u+1)).primeFactors, p<7) :
    (a (u+1)).primeFactors ⊆ (a (v+1)).primeFactors := by
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  have div := Nat.dvd_of_mem_primeFactors h
  have uClass := index_classes u hu
  have vClass := index_classes v hv
  refine hp.mem_primeFactors ?_ (consecutive_positive v).1.ne'
  rcases small_prime_cases hp (small p h) with rfl|rfl|rfl
  · exact vClass.1.mpr (phase.symm.trans (uClass.1.mp div))
  · exact vClass.2.1.mpr (phase.symm.trans (uClass.2.1.mp div))
  · exact vClass.2.2.mpr (phase.symm.trans (uClass.2.2.mp div))

private theorem small_initial {v : ℕ} (hv : 1≤v) (hv3 : v≤3) :
    ∀ p ∈ (a (v+1)).primeFactors, p<7 := by
  interval_cases v
  · rw [show a (1+1)=2 from rfl,(by decide : Nat.Prime 2).primeFactors]
    simp
  · rw [initial_three,(by decide : Nat.Prime 3).primeFactors]
    simp
  · rw [initial_five,(by decide : Nat.Prime 5).primeFactors]
    simp

private theorem no_seven_makes_small {n : ℕ} (hn :
    ¬ 7 ∣ a (n+1)*a (n+2)*a (n+3)) {i : ℕ} (hi : n≤ i) (hi2 : i≤n+2) :
    ∀ p ∈ (a (i+1)).primeFactors, p<7 := by
  let x := a (n+1)*a (n+2)*a (n+3)
  have hx : 0<x := Nat.mul_pos (Nat.mul_pos (consecutive_positive n).1
    (consecutive_positive n).2) (consecutive_positive (n+1)).2
  have low := support_of_absence hx (by decide : Nat.Prime 7) (triple n).2.2 hn
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  have dvd := Nat.dvd_of_mem_primeFactors h
  apply low p
  apply hp.mem_primeFactors _ hx.ne'
  change p ∣ a (n+1)*a (n+2)*a (n+3)
  rcases (show i=n ∨ i=n+1 ∨ i=n+2 by omega) with rfl|rfl|rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd _) _
  · exact dvd_mul_of_dvd_right dvd _

/-- The three initial supports recur arbitrarily late exactly when
arbitrarily late triples omit 7. -/
theorem initial_supports_iff_late_seven_gaps :
    (∀ v, 1≤v → v≤3 → ∀ N, ∃ i, N≤ i ∧ 1≤ i ∧
      (a (v+1)).primeFactors=(a (i+1)).primeFactors) ↔
    ∀ N, ∃ n, N≤n ∧ ¬ 7 ∣ a (n+1)*a (n+2)*a (n+3) := by
  constructor
  · intro h N
    exact initial_supports_force_late_gaps h 7 N (by decide) le_rfl
  · intro gaps v hv hv3 N
    obtain ⟨n,hn,miss⟩ := gaps (max N 1)
    let i := n+(v+3-n%3)%3
    have ni : n≤ i := by dsimp [i]; omega
    have in2 : i≤n+2 := by dsimp [i]; omega
    have ipos : 1≤ i := (le_max_right N 1).trans (hn.trans ni)
    have phase : i%3=v%3 := by dsimp [i]; omega
    refine ⟨i,(le_max_left N 1).trans (hn.trans ni),ipos,?_⟩
    exact Finset.Subset.antisymm (small_support_transfer hv ipos phase.symm (small_initial hv hv3))
      (small_support_transfer ipos hv phase (no_seven_makes_small miss ni in2))

/-- Returns of the initial three supports also force returns of every
observed support having no prime factor at least seven. -/
theorem small_support_from_seven_gaps
    (gaps : ∀ N, ∃ n, N≤n ∧ ¬ 7 ∣ a (n+1)*a (n+2)*a (n+3))
    {u : ℕ} (hu : 1≤u) (small : ∀ q ∈ (a (u+1)).primeFactors, q<7) (N : ℕ) :
    ∃ i, N≤ i ∧ 1≤ i ∧ (a (u+1)).primeFactors=(a (i+1)).primeFactors := by
  obtain ⟨v,hv,hv3,phase,_⟩ := initial_omits_in_phase 7 u le_rfl
  obtain ⟨i,hi,ipos,same⟩ := initial_supports_iff_late_seven_gaps.mpr gaps v hv hv3 N
  have ueq : (a (u+1)).primeFactors=(a (v+1)).primeFactors :=
    Finset.Subset.antisymm (small_support_transfer hu hv phase.symm small)
      (small_support_transfer hv hu phase (small_initial hv hv3))
  exact ⟨i,hi,ipos,ueq.trans same⟩


end PrimorialSupportObstruction

open OMA.S_oeis_a374916 PrimorialTriples

namespace PrimorialSupportObstruction

private theorem positive_at {i : ℕ} (hi : 1≤ i) : 0 < a i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact (consecutive_positive u).1

private theorem above_one_at {i : ℕ} (hi : 2≤ i) : 1 < a i := by
  have pos := positive_at (show 1≤ i by omega)
  have neq : a i ≠ 1 := fun eq =>
    (by omega : i≠1) (catalogue_injective (by omega : 1≤ i) (by decide : 1≤1) eq)
  omega

/-- Injectivity implies eventual escape from every fixed finite set of values. -/
theorem eventually_above (B : ℕ) : ∃ N, ∀ n, N≤n → B<a (n+1) := by
  let f := fun n : ℕ => a (n+1)
  have finite : (f ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage stream_injective.injOn
  obtain ⟨bound,hub⟩ := finite.bddAbove
  refine ⟨bound+1,fun n hn => ?_⟩
  by_contra! h
  have upper : n≤bound := hub (show n ∈ f ⁻¹' Set.Iic B from h)
  omega

-- Transfer of coprimality and primorial eligibility across equal supports,
-- as in the merged parent's proof of earlier_of_support.
private theorem transfer_window {u v x y : ℕ} (hu : 0<u) (hv : 0<v)
    (hx : 0<x) (hy : 0<y) (same : x.primeFactors=y.primeFactors)
    (c1 : y.Coprime u) (c2 : y.Coprime v) (full : IsPrimorial (rad (u*v*y))) :
    x.Coprime u ∧ x.Coprime v ∧ IsPrimorial (rad (u*v*x)) := by
  have cop {z : ℕ} (hz : 0<z) (h : y.Coprime z) : x.Coprime z := by
    apply (Nat.disjoint_primeFactors hx.ne' hz.ne').mp
    rw [same]
    exact h.disjoint_primeFactors
  refine ⟨cop hu c1,cop hv c2,?_⟩
  have eq : (u*v*x).primeFactors=(u*v*y).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hx.ne',Nat.primeFactors_mul (by positivity) hy.ne',same]
  simpa only [rad,eq] using full

private theorem value_with_support {i : ℕ} (hi : 2≤ i) (B : ℕ) :
    ∃ x, B<x ∧ 1<x ∧ x.primeFactors=(a i).primeFactors := by
  let x := (a i)^(B+1)
  have hPow (n : ℕ) : n<2^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+1=(n+1)+1 from rfl,pow_succ]
      omega
  have hbase : 2≤a i := above_one_at hi
  have hx1 : 1<x := by
    have h := Nat.pow_le_pow_left hbase (B+1)
    have h' := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤B+1 by omega)
    change 2^1 ≤ 2^(B+1) at h'
    change 2^(B+1) ≤ x at h
    omega
  exact ⟨x,(hPow B).trans_le (Nat.pow_le_pow_left hbase (B+1)),hx1,
    Nat.primeFactors_pow _ (Nat.succ_ne_zero B)⟩

/-- The values in an observed support are unbounded exactly when that
support could complete the preceding pair at arbitrarily late positions.
The window condition ignores availability of individual integers. -/
theorem support_recurrence_iff_windows {i : ℕ} (hi : 2≤ i) :
    (∀ B, ∃ j, 2≤ j ∧ B<a j ∧ (a j).primeFactors=(a i).primeFactors) ↔
    (∀ N, ∃ n, N≤n ∧ (a i).Coprime (a (n+1)) ∧ (a i).Coprime (a (n+2)) ∧
      IsPrimorial (rad (a (n+1)*a (n+2)*a i))) := by
  have iPos := positive_at (show 1≤ i by omega)
  constructor
  · intro rec N
    let B := (Finset.range (N+3)).sup a
    obtain ⟨j,hj,hB,he⟩ := rec B
    have large : N+3≤j := by
      by_contra! hlt
      have le : a j ≤ B := Finset.le_sup (f := a) (Finset.mem_range.mpr hlt)
      omega
    let n := j-3
    have ej : n+3=j := by dsimp [n]; omega
    have ha1 := (consecutive_positive n).1
    have ha2 := (consecutive_positive n).2
    have ha3 := (consecutive_positive (n+1)).2
    have C := triple n
    rw [show (n+2)+1=j by omega] at C ha3
    exact ⟨n,by dsimp [n];omega,transfer_window ha1 ha2 iPos ha3 he.symm C.1 C.2.1 C.2.2⟩
  · intro windows B
    by_contra no
    obtain ⟨x,hBx,hx,same⟩ := value_with_support hi B
    have never (k : ℕ) : a (k+1) ≠ x := by
      intro eq
      have k2 : 2≤k+1 := by
        by_contra! small
        have kz : k=0 := by omega
        subst k
        change 1=x at eq
        omega
      exact no ⟨k+1,k2,by simpa only [eq] using hBx,by simpa only [eq] using same⟩
    obtain ⟨N,big⟩ := eventually_above x
    obtain ⟨n,hn,c1,c2,full⟩ := windows N
    have fresh : x ∉ terms n := by
      intro e
      obtain ⟨k,_,eq⟩ := (in_prefix n x).mp e
      exact never k eq
    have hw := transfer_window (consecutive_positive n).1 (consecutive_positive n).2
      (show 0<x by omega) iPos same c1 c2 full
    have hpair := first_two n
    have elt : 0<x ∧ x∉terms n ∧ x.Coprime ((terms n).getD 0 0) ∧
        x.Coprime ((terms n).getD 1 0) ∧
        IsPrimorial (rad ((terms n).getD 1 0*(terms n).getD 0 0*x)) := by
      rw [hpair.1,hpair.2]
      exact ⟨by omega,fresh,hw.2.1,hw.1,hw.2.2⟩
    have atMost := (chosen n).2 elt
    have above := big (n+2) (by omega)
    omega

end PrimorialSupportObstruction

open OMA.S_oeis_a374916 PrimorialTriples PrimorialSupportObstruction

namespace OMA.R_oeis_a374916_R1_H2_R1

/-- Arbitrarily late triples omit 7. Equivalently, all three initial
singleton supports return at arbitrarily late positions. -/
def H1 : Prop :=
  ∀ N, ∃ n, N≤n ∧ ¬ 7 ∣ a (n+1)*a (n+2)*a (n+3)

/-- Every observed support with a prime at least seven can complete a
preceding pair at arbitrarily late positions, regardless of which values
have already been consumed. -/
def H2 : Prop :=
  ∀ i, 2≤ i → (∃ q ∈ (a i).primeFactors, 7≤q) →
    ∀ N, ∃ n, N≤n ∧ (a i).Coprime (a (n+1)) ∧ (a i).Coprime (a (n+2)) ∧
      IsPrimorial (rad (a (n+1)*a (n+2)*a i))

theorem necessary (h : OMA.R_oeis_a374916_R1.H2) : H1 ∧ H2 := by
  constructor
  · exact fun N => H2_forces_late_gaps h 7 N (by decide) le_rfl
  · intro i hi _
    exact (support_recurrence_iff_windows hi).mp (fun B => h i B hi)

theorem main : H1 → H2 → OMA.R_oeis_a374916_R1.H2 := by
  intro gaps windows i B hi
  by_cases high : ∃ q ∈ (a i).primeFactors, 7≤q
  · exact (support_recurrence_iff_windows hi).mpr (windows i hi high) B
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤ i by omega)
    have small : ∀ q ∈ (a (u+1)).primeFactors, q<7 := by
      intro q hq
      exact not_le.mp (fun h => high ⟨q,hq,h⟩)
    obtain ⟨N,big⟩ := eventually_above B
    obtain ⟨j,hj,hpos,he⟩ := small_support_from_seven_gaps gaps (by omega) small N
    exact ⟨j+1,by omega,big j hj,he.symm⟩

end OMA.R_oeis_a374916_R1_H2_R1
