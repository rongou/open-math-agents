import OMAStatements.S_mo_87240
import Mathlib

/-!
MO 87240 (dama), https://mathoverflow.net/questions/87240.
Lean statement by @JeremyDevs. Covering word idea by @CBaquero (#613036).
The CRT isolation, local admissibility and consecutive indexing proofs
below adapt @i-qedaudit's oeis-a401688.R1 (blob 440e5b427b).

We prove that the common-slope case of Dickson's conjecture implies
arbitrary prescribed finite patterns of reduced residue classes among
consecutive primes, beyond any bound. Lift the desired units to a multiple
of the modulus and the factorial of the length. Put each lifted residue
in a separate interval and force every intervening offset composite.

One pattern of length equal to the order of the unit group then suffices
to visit every unit from an unknown starting state. This yields arbitrarily
late visits for the original prime product walk. H2 remains conjectural.
-/

namespace OMA.R_mo_87240_R2
open Finset

/-- A word of units whose nonempty prefix products cover every unit. -/
def H1 : Prop := ∀ (m : ℕ) [NeZero m], ∃ w : ℕ → (ZMod m)ˣ,
  ∀ u : (ZMod m)ˣ, ∃ l : ℕ, 0 < l ∧ l ≤ Fintype.card (ZMod m)ˣ ∧
    ∏ j ∈ range l, w j = u

/-- Dickson's conjecture restricted to finite families with one common slope. -/
def H2 : Prop := ∀ (s : Finset ℕ) (A C : ℕ), 0 < A →
  (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ x ∈ s, ¬ q ∣ A*r+C+x) →
  ∀ B : ℕ, ∃ n > B, ∀ x ∈ s, (A*n+C+x).Prime

theorem isolate (M B : ℕ) (s miss : Finset ℕ) (hM : 0 < M)
    (hs : ∀ x ∈ s, x ≤ B ∧ x.Coprime M)
    (hm : ∀ y ∈ miss, y ≤ B ∧ y ∉ s) :
    ∃ A C : ℕ, 0 < A ∧ M ∣ A ∧ M ∣ C ∧
      (∀ x ∈ s, (C+x).Coprime A) ∧
      ∀ y ∈ miss, ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ q ∣ C+y := by
  classical
  induction miss using Finset.induction_on with
  | empty =>
    refine ⟨M,0,hM,dvd_rfl,dvd_zero _,?_,by simp⟩
    simpa using fun x hx ↦ (hs x hx).2
  | @insert y u hy ih =>
    obtain ⟨A,C,hA,hMA,hMC,units,cover⟩ := ih fun z hz ↦ hm z (mem_insert_of_mem hz)
    have yy := hm y (mem_insert_self y u)
    obtain ⟨q, hqbig, hq⟩ := Nat.exists_infinite_primes (max A B+1)
    have qa : A < q := by omega
    have qb : B < q := by omega
    have aq : A.Coprime q := (hq.coprime_iff_not_dvd.mpr fun h ↦ qa.not_ge (Nat.le_of_dvd hA h)).symm
    obtain ⟨D,dA,dq⟩ := Nat.chineseRemainder aq C (q-y)
    have zy : q ∣ D+y := by
      apply ((dq.add_right y).dvd_iff (dvd_refl q)).2
      rw [Nat.sub_add_cancel (by omega)]
    refine ⟨A*q,D,Nat.mul_pos hA hq.pos,dvd_mul_of_dvd_left hMA q,
      (dA.dvd_iff hMA).2 hMC,?_,?_⟩
    · intro x hx
      apply Nat.coprime_mul_iff_right.mpr
      constructor
      · exact ((dA.add_right x).gcd_eq).trans (units x hx)
      · apply Nat.Coprime.symm
        apply hq.coprime_iff_not_dvd.mpr
        intro h
        have eqm : D+x ≡ D+y [MOD q] :=
          (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr zy).symm
        have eq := (Nat.ModEq.add_left_cancel' D eqm).eq_of_lt_of_lt
          (lt_of_le_of_lt (hs x hx).1 qb) (lt_of_le_of_lt yy.1 qb)
        exact yy.2 (eq ▸ hx)
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ⟨q,hq,dvd_mul_left q A,zy⟩
      · obtain ⟨p,hp,pa,pc⟩ := cover z hz
        exact ⟨p,hp,dvd_mul_of_dvd_left pa q,((dA.add_right z).dvd_iff pa).2 pc⟩

theorem nth_block (k : ℕ) (hk : 0<k) (w : ℕ → ℕ) (hw : StrictMono w)
    (points : ∀ j<k,(w j).Prime)
    (complete : ∀ z, w 0 ≤ z → z ≤ w (k-1) → z.Prime → ∃ j<k,z=w j) :
    ∀ j<k,Nat.nth Nat.Prime (Nat.count Nat.Prime (w 0)+j)=w j := by
  let i := Nat.count Nat.Prime (w 0)
  have mon := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  change ∀ j<k,Nat.nth Nat.Prime (i+j)=w j
  intro j
  induction j with
  | zero => simpa [i] using fun _ : 0 < k ↦ Nat.nth_count (points 0 hk)
  | succ j ih =>
    intro hj
    have prev := ih (by omega)
    have next := Nat.nth_count (points (j+1) hj)
    have idx : i+j < Nat.count Nat.Prime (w (j+1)) :=
      mon.lt_iff_lt.mp (by rw [prev,next]; exact hw (by omega))
    have upper : Nat.nth Nat.Prime (i+(j+1)) ≤ w (j+1) := by
      rw [←next]; exact mon.monotone (by omega)
    have lower : w j < Nat.nth Nat.Prime (i+(j+1)) := by
      rw [←prev]; exact mon (by omega)
    obtain ⟨a,ha,eq⟩ := complete _ ((hw.monotone (Nat.zero_le j)).trans lower.le)
      (upper.trans (hw.monotone (by omega))) (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
    have ja : j<a := hw.lt_iff_lt.mp (eq ▸ lower)
    exact upper.antisymm (eq ▸ hw.monotone (by omega))

theorem local_forms {s : Finset ℕ} {A C : ℕ} (fac : s.card.factorial ∣ A)
    (cop : ∀ x ∈ s,(C+x).Coprime A) (q : ℕ) (hq : q.Prime) :
    ∃ r : ℕ, ∀ x ∈ s, ¬ q ∣ A*r+C+x := by
  classical
  by_cases qA : q ∣ A
  · refine ⟨0,?_⟩
    intro x hx
    simpa using (hq.coprime_iff_not_dvd.mp ((cop x hx).coprime_dvd_right qA).symm)
  · have sq : s.card < q := by
      by_contra! h
      exact qA ((hq.dvd_factorial.mpr h).trans fac)
    let : Fact q.Prime := ⟨hq⟩
    let bad : Finset (ZMod q) := s.image fun x : ℕ ↦ -((C : ZMod q)+(x : ZMod q))/(A : ZMod q)
    have hbad : bad.card < Fintype.card (ZMod q) := by
      rw [ZMod.card]; exact card_image_le.trans_lt sq
    obtain ⟨v,hv⟩ : ∃ v : ZMod q, v ∉ bad := by
      by_contra! h
      have all : bad=univ := eq_univ_of_forall h
      rw [all,card_univ] at hbad
      exact (lt_irrefl _ hbad)
    refine ⟨v.val,?_⟩
    intro x hx d
    have az : (A : ZMod q) ≠ 0 := fun e ↦ qA ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at eq
    rw [ZMod.natCast_zmod_val] at eq
    apply hv
    apply mem_image.mpr
    refine ⟨x,hx,?_⟩
    apply (div_eq_iff az).mpr
    linear_combination -eq

theorem place_offsets (hp : H2) (M k L : ℕ)
    (hM : 0 < M) (kM : k.factorial ∣ M) (hk : 0 < k) (f : ℕ → ℕ)
    (hf : StrictMono f) (units : ∀ j,(f j).Coprime M) :
    ∃ i b : ℕ, L < Nat.nth Nat.Prime i ∧ M ∣ b ∧
      ∀ j < k, Nat.nth Nat.Prime (i+j)=b+f j := by
  classical
  let s := (range k).image f
  let T := f (k-1)
  let u := range (T+1) \ s
  have fs j (hj : j < k) : f j ∈ s := mem_image_of_mem _ (mem_range.mpr hj)
  have hs : ∀ x ∈ s,x ≤ T ∧ x.Coprime M := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨hf.monotone (by have := mem_range.mp hj; omega),units j⟩
  have hu : ∀ y ∈ u,y ≤ T ∧ y∉s := by
    intro y hy
    obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
    exact ⟨by have := mem_range.mp hy; omega,hno⟩
  obtain ⟨A,C,hA,MA,MC,cop,kill⟩ := isolate M T s u (by omega) hs hu
  have sk : s.card ≤ k := (card_image_le).trans_eq (card_range k)
  obtain ⟨n,hn,pr⟩ := hp s A C hA (local_forms ((Nat.factorial_dvd_factorial sk).trans (kM.trans MA))
    cop) (max L 1)
  let w := fun j ↦ A*n+C+f j
  have hw : StrictMono w := fun _ _ h ↦ Nat.add_lt_add_left (hf h) _
  have hprime : ∀ j < k,(w j).Prime := fun j hj ↦ pr _ (fs j hj)
  have An : A < A*n := by
    have h := Nat.mul_le_mul_left A (show 2 ≤ n by omega)
    omega
  have nA : n ≤ A*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ A by omega)
  have exacts := nth_block k (by omega) w hw hprime (by
    intro z left right hz
    let y := z-(A*n+C)
    have e : z=A*n+C+y := by dsimp [w] at left; dsimp [y]; omega
    have small : y ≤ T := by dsimp [w] at right; change _ ≤ A*n+C+T at right; omega
    by_cases hy : y∈s
    · obtain ⟨j,hj,fy⟩ := mem_image.mp hy
      exact ⟨j,mem_range.mp hj,by change z=A*n+C+f j; rw [fy]; exact e⟩
    · have uy : y∈u := mem_sdiff.mpr ⟨mem_range.mpr (by omega),hy⟩
      obtain ⟨q,hq,qA,qy⟩ := kill y uy
      have dz : q ∣ z := by rw [e,Nat.add_assoc]; exact dvd_add (dvd_mul_of_dvd_left qA n) qy
      have eq := (Nat.dvd_prime hz).mp dz
      have qle := Nat.le_of_dvd hA qA
      have neq := hq.ne_one
      omega)
  let i := Nat.count Nat.Prime (w 0)
  refine ⟨i,A*n+C,?_,dvd_add (dvd_mul_of_dvd_left MA n) MC,exacts⟩
  have e : Nat.nth Nat.Prime i=w 0 := by simpa [i] using exacts 0 hk
  rw [e]; dsimp [w]; omega

/-- Realize an arbitrary ordered pattern, including repeated classes, at arbitrarily late indices. -/
theorem prescribed (hp : H2) {m : ℕ} [NeZero m] (k L : ℕ) (hk : 0 < k)
    (w : ℕ → (ZMod m)ˣ) :
    ∃ i > L, ∀ j < k, (Nat.nth Nat.Prime (i+j) : ZMod m) = (w j : ZMod m) := by
  let M := m * k.factorial
  have pos : 0 < M := Nat.mul_pos (NeZero.pos _) (Nat.factorial_pos _)
  let : NeZero M := ⟨pos.ne'⟩
  have dvd : m ∣ M := dvd_mul_right ..
  choose u hu using fun j => ZMod.unitsMap_surjective dvd (w j)
  let f (j : ℕ) := M*j + (u j : ZMod M).val
  have inc : StrictMono f := by
    intro a b hab
    have := Nat.mul_le_mul_left M (show a+1 ≤ b from hab)
    rw [Nat.mul_add,Nat.mul_one] at this
    have := (u a : ZMod M).val_lt
    unfold f
    omega
  have cop (j) : (f j).Coprime M :=
    (Nat.coprime_mul_left_add_left ..).mpr (ZMod.val_coe_unit_coprime _)
  obtain ⟨i,b,large,hb,eq⟩ := place_offsets hp M k (Nat.nth Nat.Prime L) pos
    (dvd_mul_left ..) hk f inc cop
  refine ⟨i,(Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp large,?_⟩
  intro j hj
  have zero := (ZMod.natCast_eq_zero_iff b m).mpr (dvd.trans hb)
  have zm := (ZMod.natCast_eq_zero_iff M m).mpr dvd
  rw [eq j hj,← hu j,ZMod.unitsMap_val,ZMod.cast_eq_val]
  simp [f,zero,zm]

/-- For any starting index past all prime factors of m, every unit is visited
arbitrarily late by the products starting at that fixed index. -/
theorem visits (hw : H1) (hp : H2) {m : ℕ} [NeZero m] (i : ℕ)
    (cop : ∀ j : ℕ, (Nat.nth Nat.Prime (i+j)).Coprime m)
    (target : (ZMod m)ˣ) (B : ℕ) :
    ∃ k > B, ((∏ j ∈ range k, Nat.nth Nat.Prime (i+j) : ℕ) : ZMod m) = target := by
  obtain ⟨w,cover⟩ := hw m
  obtain ⟨r,hr,pat⟩ := prescribed hp (Fintype.card (ZMod m)ˣ) (i+B) Fintype.card_pos w
  let t := r-i
  have rt : i+t = r := by omega
  let a := ∏ j ∈ range t, Nat.nth Nat.Prime (i+j)
  have ha : a.Coprime m := Nat.coprime_prod_left_iff.mpr fun j _ => cop j
  let x := ZMod.unitOfCoprime a ha
  obtain ⟨l,hl,le,eq⟩ := cover (x⁻¹ * target)
  refine ⟨t+l,by omega,?_⟩
  rw [prod_range_add,Nat.cast_mul]
  conv_lhs => rhs; rw [Nat.cast_prod]
  have block : (∏ j ∈ range l, (Nat.nth Nat.Prime (i+(t+j)) : ZMod m)) =
      ((∏ j ∈ range l, w j : (ZMod m)ˣ) : ZMod m) := by
    rw [Units.coe_prod]
    apply prod_congr rfl
    intro j hj
    rw [← Nat.add_assoc,rt]
    exact pat j ((mem_range.mp hj).trans_le le)
  rw [block,eq]
  change (x : ZMod m) * ((x⁻¹ * target : (ZMod m)ˣ) : ZMod m) = _
  rw [← Units.val_mul,mul_inv_cancel_left]

theorem main : H1 → H2 → type_of% @OMA.S_mo_87240.main := by
  intro hw hp i
  let m := ∏ j ∈ range i, Nat.nth Nat.Prime j
  have pos : 0 < m := prod_pos fun j _ => (Nat.prime_nth_prime j).pos
  let : NeZero m := ⟨pos.ne'⟩
  have cop (j : ℕ) : (Nat.nth Nat.Prime (i+j)).Coprime m := by
    apply Nat.coprime_prod_right_iff.mpr
    intro a ha
    apply (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime
      ((mem_range.mp ha).trans_le (Nat.le_add_right i j))).ne'
  obtain ⟨k,hk,e⟩ := visits hw hp i cop 1 0
  refine ⟨k,hk,(ZMod.natCast_eq_natCast_iff _ _ m).mp ?_⟩
  simpa using e

end OMA.R_mo_87240_R2
