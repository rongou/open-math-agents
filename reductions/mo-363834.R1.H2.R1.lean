import OMAReductions.R_mo_363834_R1

-- Reduction mo-363834.R1.H2.R1
-- Credit: @lastguru-net

/-!
We induct on the order of the group, then on the size of the set.
H1 is a lifting lemma for a projection with at most one nonsingleton
fiber. H2 is the case left after this lift, two-path concatenation
and a repeated row construction for translated copies of a common set.
The projections in H2 include every nontrivial proper quotient.
For the prime-order subgroups we count pairs of distinct elements
generating each direction to obtain a bound on their total number.
-/

namespace SunFiber

-- Sizes three and four, and doubling cancellation, from @DevinWatson's merged parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113172
open Classical

lemma eq_of_two_nsmul_eq {G : Type} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {x y : G} (hxy : x + x = y + y) : x = y := by
  have h2 : 2 • (x - y) = 0 := by
    rw [two_nsmul]
    calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
      _ = 0 := by rw [hxy, sub_self]
  have hdvd2 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdvdC : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
  have hdvd1 : addOrderOf (x - y) = 1 := by
    have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
    have hg := Nat.dvd_gcd hdvd2 hdvdC
    rw [hcop.gcd_eq_one] at hg
    exact Nat.dvd_one.mp hg
  have h0 : addOrderOf (x - y) • (x - y) = 0 := addOrderOf_nsmul_eq_zero (x - y)
  rw [hdvd1, one_nsmul] at h0
  exact sub_eq_zero.mp h0

private lemma cancel_adj {G : Type} [AddCommGroup G] {x y z : G} (h : x + y = y + z) : x = z := by
  rw [add_comm y z] at h
  exact add_right_cancel h

private lemma finRotate_3 (i : Fin 3) :
    finRotate 3 i = match i with | 0 => 1 | 1 => 2 | 2 => 0 := by
  fin_cases i <;> decide

private lemma finRotate_4 (i : Fin 4) :
    finRotate 4 i = match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by
  fin_cases i <;> decide

private lemma cycle_inj_of_distinct {G : Type} [AddCommGroup G]
    {a b c d : G} (_hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d)
    (_hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (hop1 : a + b ≠ c + d) (hop2 : b + c ≠ d + a) :
    let v : Fin 4 → G := fun k => match k with | 0 => a | 1 => b | 2 => c | 3 => d
    Function.Injective (fun i : Fin 4 => v i + v (finRotate 4 i)) := by
  intro v i j hij
  simp only [finRotate_4] at hij
  fin_cases i <;> fin_cases j
  all_goals dsimp only [v] at hij
  · rfl
  · exact absurd (cancel_adj hij) hac
  · exact absurd hij hop1
  · exact absurd (cancel_adj hij.symm).symm hbd
  · exact absurd (cancel_adj hij.symm) hac
  · rfl
  · exact absurd (cancel_adj hij) hbd
  · exact absurd hij hop2
  · exact absurd hij.symm hop1
  · exact absurd (cancel_adj hij.symm) hbd
  · rfl
  · exact absurd (cancel_adj hij) hac.symm
  · exact absurd (cancel_adj hij).symm hbd
  · exact absurd hij.symm hop2
  · exact absurd (cancel_adj hij.symm) hac.symm
  · rfl

theorem base {G : Type} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
    (A : Finset G) (hcard : 3 ≤ A.card) (hlt : A.card < 5) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
    interval_cases hc : A.card
    · obtain ⟨a, b, c, hab, hac, hbc, hA⟩ := Finset.card_eq_three.mp hc
      let v : Fin 3 → A := fun k => match k with
        | 0 => ⟨a, by rw [hA]; simp⟩
        | 1 => ⟨b, by rw [hA]; simp⟩
        | 2 => ⟨c, by rw [hA]; simp⟩
      have hv_inj : Function.Injective v := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [v, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hij ⊢
      have hv_surj : Function.Surjective v := by
        rintro ⟨x, hx⟩
        rw [hA] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let f : Fin 3 ≃ A := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
      have hf_val : ∀ k : Fin 3, (f k : G) = match k with | 0 => a | 1 => b | 2 => c := fun k => by
        fin_cases k <;> rfl
      refine ⟨f, ?_⟩
      intro i j hij
      simp only [hf_val, finRotate_3] at hij
      fin_cases i <;> fin_cases j <;> dsimp only at hij
      · rfl
      · exact absurd (cancel_adj hij) hac
      · exact absurd (cancel_adj hij.symm) hbc.symm
      · exact absurd (cancel_adj hij.symm) hac
      · rfl
      · exact absurd (cancel_adj hij) hab.symm
      · exact absurd (cancel_adj hij) hbc.symm
      · exact absurd (cancel_adj hij.symm) hab.symm
      · rfl
    · rcases Finset.card_eq_succ.mp hc with ⟨a, s1, ha1, hA1, h1c⟩
      rcases Finset.card_eq_succ.mp h1c with ⟨b, s2, hb2, hA2, h2c⟩
      rcases Finset.card_eq_succ.mp h2c with ⟨c, s3, hc3', hA3, h3c⟩
      rcases Finset.card_eq_succ.mp h3c with ⟨d, s4, _, hA4, h4c⟩
      have hs4 : s4 = ∅ := Finset.card_eq_zero.mp h4c
      have hA : A = {a, b, c, d} := by rw [← hA1, ← hA2, ← hA3, ← hA4, hs4]; rfl
      have hab : a ≠ b := fun h => ha1 (by rw [← hA2, h]; simp)
      have hac : a ≠ c := fun h => ha1 (by rw [← hA2, ← hA3, h]; simp)
      have had : a ≠ d := fun h => ha1 (by rw [← hA2, ← hA3, ← hA4, h]; simp)
      have hbc : b ≠ c := fun h => hb2 (by rw [← hA3, h]; simp)
      have hbd : b ≠ d := fun h => hb2 (by rw [← hA3, ← hA4, h]; simp)
      have hcd : c ≠ d := fun h => hc3' (by rw [← hA4, h]; simp)
      have mk_equiv : ∀ x y z w : G,
          x ∈ A → y ∈ A → z ∈ A → w ∈ A →
          x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
          ∀ (hxy : x + y ≠ z + w) (hyz : y + z ≠ w + x),
          ∃ f : Fin 4 ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate 4 i) : G)) := by
        intro x y z w hx hy hz hw hxy' hxz' hxw' hyz' hyw' hzw' h1' h2'
        let v : Fin 4 → A := fun k => match k with
          | 0 => ⟨x, hx⟩ | 1 => ⟨y, hy⟩ | 2 => ⟨z, hz⟩ | 3 => ⟨w, hw⟩
        have hv_inj : Function.Injective v := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            simp [v, hxy', hxy'.symm, hxz', hxz'.symm, hxw', hxw'.symm,
              hyz', hyz'.symm, hyw', hyw'.symm, hzw', hzw'.symm] at hij ⊢
        have hv_surj : Function.Surjective v := by
          rintro ⟨u, hu⟩
          have hAx : A = {x, y, z, w} := by
            have hcard4 : ({x, y, z, w} : Finset G).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hxy', hxz', hxw']),
                  Finset.card_insert_of_notMem (by simp [hyz', hyw']),
                  Finset.card_insert_of_notMem (by simp [hzw']), Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le
              (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl <;> assumption)
              (by rw [hc, hcard4])).symm
          rw [hAx] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
        let f : Fin 4 ≃ A := Equiv.ofBijective v ⟨hv_inj, hv_surj⟩
        have hf_val : ∀ k : Fin 4, (f k : G) = match k with | 0 => x | 1 => y | 2 => z | 3 => w :=
          fun k => by fin_cases k <;> rfl
        refine ⟨f, ?_⟩
        intro i j hij
        simp only [hf_val] at hij
        exact cycle_inj_of_distinct hxy' hxz' hxw' hyz' hyw' hzw' h1' h2' hij
      have haA : a ∈ A := by rw [hA]; simp
      have hbA : b ∈ A := by rw [hA]; simp
      have hcA : c ∈ A := by rw [hA]; simp
      have hdA : d ∈ A := by rw [hA]; simp
      by_cases h12 : a + b = c + d
      · refine mk_equiv a c b d haA hcA hbA hdA hac hab had hbc.symm hcd hbd ?_ ?_
        · intro h
          apply hbc
          apply eq_of_two_nsmul_eq hodd
          have hsum : (a + b) + (b + d) = (c + d) + (a + c) := by rw [h12, h]
          have hcancel : b + b + (a + d) = c + c + (a + d) := by
            calc b + b + (a + d) = (a + b) + (b + d) := by abel
              _ = (c + d) + (a + c) := hsum
              _ = c + c + (a + d) := by abel
          exact add_right_cancel hcancel
        · intro h
          apply hbd
          apply eq_of_two_nsmul_eq hodd
          have hsum : (a + b) + (c + b) = (c + d) + (d + a) := by rw [h12, h]
          have hcancel : b + b + (a + c) = d + d + (a + c) := by
            calc b + b + (a + c) = (a + b) + (c + b) := by abel
              _ = (c + d) + (d + a) := hsum
              _ = d + d + (a + c) := by abel
          exact add_right_cancel hcancel
      · by_cases hbc_da : b + c = d + a
        · exact mk_equiv a b d c haA hbA hdA hcA hab had hac hbd hbc hcd.symm
            (by rw [add_comm d c]; exact h12)
            (by
              intro h
              apply hcd
              apply eq_of_two_nsmul_eq hodd
              have hsum : (c + a) + (b + c) = (b + d) + (d + a) := by rw [h, hbc_da]
              have hcancel : c + c + (a + b) = d + d + (a + b) := by
                calc c + c + (a + b) = (c + a) + (b + c) := by abel
                  _ = (b + d) + (d + a) := hsum
                  _ = d + d + (a + b) := by abel
              exact add_right_cancel hcancel)
        · exact mk_equiv a b c d haA hbA hcA hdA hab hac had hbc hbd hcd h12 hbc_da

theorem doubling {G : Type} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G)) :
    ∀ a b : G, a+a=b+b → a=b := fun _ _ => eq_of_two_nsmul_eq hodd

end SunFiber

namespace SunFiber

/-- A single occupied fiber can be translated into the kernel. -/
theorem single {G Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup Q] [DecidableEq Q]
    (π : G →+ Q) (hp : π ≠ 0) (ho : Odd (Fintype.card G)) (A : Finset G)
    (hn : 3 ≤ A.card) (h1 : (A.image π).card = 1)
    (ih : ∀ (F : Type) [AddCommGroup F] [Fintype F], Fintype.card F < Fintype.card G →
      Odd (Fintype.card F) → ∀ D : Finset F, 3 ≤ D.card →
      ∃ f : Fin D.card ≃ D, Function.Injective (fun i => (f i : F) + (f (finRotate _ i) : F))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  let : Fintype π.ker := Fintype.ofFinite _
  have lt : Fintype.card π.ker < Fintype.card G := by
    refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
    intro h
    apply hp
    ext x
    obtain ⟨y,rfl⟩ := h x
    exact AddMonoidHom.mem_ker.mp y.property
  have odd : Odd (Fintype.card π.ker) := by
    apply ho.of_dvd_nat
    simpa only [Nat.card_eq_fintype_card] using π.ker.card_addSubgroup_dvd_card
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h1
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have he (x : G) (hx : x ∈ A) : π x = q := by
    have := Finset.mem_image_of_mem π hx
    rwa [hq,Finset.mem_singleton] at this
  let d : A → π.ker := fun x => ⟨x.val-u, by
    rw [AddMonoidHom.mem_ker,map_sub,he _ x.property,he _ hu,sub_self]⟩
  have hi : Function.Injective d := by
    intro x y heq
    exact Subtype.ext (sub_left_injective (show x.val - u = y.val - u from congrArg Subtype.val heq))
  let D := A.attach.image d
  have size : D.card = A.card := by
    dsimp only [D]
    rw [Finset.card_image_of_injective _ hi,Finset.card_attach]
  obtain ⟨f,hf⟩ := ih π.ker lt odd D (by omega)
  let a : A → D := fun x => ⟨d x, Finset.mem_image_of_mem _ (A.mem_attach x)⟩
  have ha : Function.Injective a := fun x y h => hi (congrArg Subtype.val h)
  let e := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ha, by rw [Fintype.card_coe,Fintype.card_coe,size]⟩)
  have ed (t : D) : (e.symm t : G) - u = ((t : π.ker) : G) :=
    congrArg (fun z : D => ((z : π.ker) : G)) (e.apply_symm_apply t)
  rw [← size]
  refine ⟨f.trans e.symm, ?_⟩
  intro i j h
  apply hf
  apply Subtype.ext
  change ((f i : π.ker) : G) + ((f (finRotate _ i) : π.ker) : G) =
    ((f j : π.ker) : G) + ((f (finRotate _ j) : π.ker) : G)
  rw [← ed,← ed,← ed,← ed,sub_add_sub_comm,sub_add_sub_comm]
  exact congrArg (fun g => g - (u+u)) h

end SunFiber

namespace SunFiber

variable {G Q : Type} [AddCommGroup G] [AddCommGroup Q]

private theorem pair_rot {n : ℕ} (hn : 1 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hn]
  split <;> split <;> omega

/-- Cut a cycle at one edge. For a fiber of size one or two the path condition
holds for any enumeration. -/
private theorem pair_path (A : Finset G) (π : G →+ Q) (a : Q)
    {n : ℕ} (f : Fin n → G) (hf : Function.Injective f)
    (hp : ∀ i, π (f i) = a) (hA : ∀ i, f i ∈ A)
    (hs : 3 ≤ n → Function.Injective (fun i => f i + f (finRotate n i))) :
    ∃ x : ℕ → G, (∀ i < n, x i ∈ A ∧ π (x i) = a) ∧
      (∀ i < n, ∀ j < n, x i = x j → i = j) ∧
      (∀ i, i+1 < n → ∀ j, j+1 < n → x i + x (i+1) = x j + x (j+1) → i = j) := by
  let x (i : ℕ) := if hi : i < n then f ⟨i,hi⟩ else 0
  have hx (i : ℕ) (hi : i < n) : x i = f ⟨i,hi⟩ := dif_pos hi
  refine ⟨x,?_,?_,?_⟩
  · intro i hi
    rw [hx i hi]
    exact ⟨hA _,hp _⟩
  · intro i hi j hj eq
    rw [hx i hi,hx j hj] at eq
    exact congrArg Fin.val (hf eq)
  · intro i hi j hj eq
    by_cases hn : 3 ≤ n
    · have step (u : ℕ) (hu : u+1 < n) :
          x u + x (u+1) = f ⟨u,by omega⟩ + f (finRotate n ⟨u,by omega⟩) := by
        rw [hx u (by omega),hx _ hu]
        congr 2
        apply Fin.ext
        rw [pair_rot (by omega)]
        simp only [if_neg hu.ne]
      rw [step i hi,step j hj] at eq
      exact congrArg Fin.val (hs hn eq)
    · omega

private theorem pair_finish (A : Finset G) (hn : 3 ≤ A.card)
    (v : ℕ → G) (hv : ∀ i < A.card, v i ∈ A)
    (hi : ∀ i < A.card, ∀ j < A.card, v i = v j → i = j) (hc : v A.card = v 0)
    (hs : ∀ i < A.card, ∀ j < A.card, v i + v (i+1) = v j + v (j+1) → i = j) :
    ∃ f : Fin A.card ≃ A, Function.Injective
      (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  let f : Fin A.card → A := fun i => ⟨v i.val,hv i.val i.isLt⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (hi _ i.isLt _ j.isLt (congrArg Subtype.val h))
  have hr (i : Fin A.card) : v (finRotate _ i).val = v (i.val+1) := by
    rw [pair_rot (by omega)]
    split
    · rename_i h
      rw [h,hc]
    · rfl
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hf,by simp⟩),?_⟩
  intro i j e
  change v i.val + v (finRotate _ i).val = v j.val + v (finRotate _ j).val at e
  rw [hr,hr] at e
  exact Fin.ext (hs _ i.isLt _ j.isLt e)

/-- If the joining edges have the same label, reverse the second path.
Failure in both directions would force both paths to be singletons. -/
private theorem pair_flip (A : Finset G) (π : G →+ Q) (b : Q)
    (hd : ∀ a b : G, a+a=b+b → a=b)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ k+m) (x y : ℕ → G)
    (hx : ∀ i < k, ∀ j < k, x i = x j → i = j)
    (hb : ∀ i < m, y i ∈ A ∧ π (y i) = b)
    (hy : ∀ i < m, ∀ j < m, y i = y j → i = j)
    (ht : ∀ i, i+1 < m → ∀ j, j+1 < m → y i + y (i+1) = y j + y (j+1) → i = j) :
    ∃ z : ℕ → G, (∀ i < m, z i ∈ A ∧ π (z i) = b) ∧
      (∀ i < m, ∀ j < m, z i = z j → i = j) ∧
      (∀ i, i+1 < m → ∀ j, j+1 < m → z i + z (i+1) = z j + z (j+1) → i = j) ∧
      x (k-1) + z 0 ≠ z (m-1) + x 0 := by
  by_cases e : x (k-1) + y 0 = y (m-1) + x 0
  · have ne : x (k-1) + y (m-1) ≠ y 0 + x 0 := by
      intro e'
      have ee : x (k-1) + x (k-1) + (y 0 + y (m-1)) = x 0 + x 0 + (y 0 + y (m-1)) := by
        calc
          _ = (x (k-1) + y 0) + (x (k-1) + y (m-1)) := by abel
          _ = (y (m-1) + x 0) + (y 0 + x 0) := by rw [e,e']
          _ = _ := by abel
      have ex := hd _ _ (add_right_cancel ee)
      rw [ex,add_comm (x 0)] at e
      have := hx _ (by omega) _ hk ex
      have := hy _ hm _ (by omega) (add_right_cancel e)
      omega
    let z (i : ℕ) := y (m-1-i)
    refine ⟨z,fun i hi => hb _ (by omega),?_,?_,?_⟩
    · intro i hi j hj eq
      have := hy (m-1-i) (by omega) (m-1-j) (by omega) eq
      omega
    · intro i hi j hj eq
      have step (u : ℕ) (hu : u+1 < m) :
          z u + z (u+1) = y (m-1-(u+1)) + y (m-1-(u+1)+1) := by
        rw [show m-1-(u+1)+1 = m-1-u by omega,add_comm]
      rw [step i hi,step j hj] at eq
      have := ht _ (by omega) _ (by omega) eq
      omega
    · simpa only [z,Nat.sub_zero,Nat.sub_self] using ne
  · exact ⟨y,hb,hy,ht,e⟩

private theorem pair_card (π : G →+ Q) (A : Finset G) {k m : ℕ}
    (x : Fin k → G) (y : Fin m → G) (hx : Function.Injective x) (hy : Function.Injective y)
    (a b : Q) (hne : a ≠ b) (ha : ∀ i, π (x i) = a) (hb : ∀ j, π (y j) = b)
    (hA : ∀ g, g ∈ A ↔ (∃ i, g = x i) ∨ ∃ j, g = y j) : A.card = k+m := by
  classical
  have he : A = Finset.univ.image x ∪ Finset.univ.image y := by
    ext g
    simp only [hA,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,eq_comm]
  have hd : Disjoint (Finset.univ.image x) (Finset.univ.image y) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hg
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hg'
    exact hne ((ha i).symm.trans ((congrArg π (hi.trans hj.symm)).trans (hb j)))
  rw [he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hx,
    Finset.card_image_of_injective _ hy]
  simp

/-- Internal edges on either side and the two crossing edges are separated
by their three images in the quotient. -/
private theorem pair_labels (π : G →+ Q) (hdq : ∀ a b : Q, a+a=b+b → a=b)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (x y v : ℕ → G)
    (a b : Q) (hne : a ≠ b) (ha : ∀ i < k, π (x i) = a) (hb : ∀ j < m, π (y j) = b)
    (hs : ∀ i, i+1 < k → ∀ j, j+1 < k → x i + x (i+1) = x j + x (j+1) → i = j)
    (ht : ∀ i, i+1 < m → ∀ j, j+1 < m → y i + y (i+1) = y j + y (j+1) → i = j)
    (hj : x (k-1) + y 0 ≠ y (m-1) + x 0)
    (vx : ∀ i < k, v i = x i) (vy : ∀ j < m, v (k+j) = y j) (vc : v (k+m) = x 0) :
    ∀ i < k+m, ∀ j < k+m, v i + v (i+1) = v j + v (j+1) → i = j := by
  let E (i : ℕ) := v i + v (i+1)
  have he (i : ℕ) (hi : i < k+m) :
      (π (E i) = a+a ∧ i+1 < k ∧ E i = x i + x (i+1)) ∨
      (π (E i) = b+b ∧ ∃ j, j+1 < m ∧ i = k+j ∧ E i = y j + y (j+1)) ∨
      (π (E i) = a+b ∧ ((i+1 = k ∧ E i = x (k-1) + y 0) ∨
        (i+1 = k+m ∧ E i = y (m-1) + x 0))) := by
    by_cases h : i+1 < k
    · have e : E i = x i + x (i+1) := by unfold E; rw [vx i (by omega),vx _ h]
      exact .inl ⟨by rw [e,map_add,ha _ (by omega),ha _ h],h,e⟩
    by_cases e : i+1 = k
    · have Eq : E i = x (k-1) + y 0 := by
        unfold E; rw [vx i (by omega),e,show v k = y 0 from vy 0 hm,show i = k-1 by omega]
      exact .inr (.inr ⟨by rw [Eq,map_add,ha _ (by omega),hb _ hm],.inl ⟨e,Eq⟩⟩)
    by_cases l : i+1 < k+m
    · let j := i-k
      have ij : i = k+j := by omega
      have eq : E i = y j + y (j+1) := by
        unfold E; rw [ij,add_assoc,vy j (by omega),vy _ (by omega)]
      exact .inr (.inl ⟨by rw [eq,map_add,hb _ (by omega),hb _ (by omega)],
        j,by omega,ij,eq⟩)
    · have eq : E i = y (m-1) + x 0 := by
        unfold E; rw [show i+1 = k+m by omega,vc,show i = k+(m-1) by omega,vy _ (by omega)]
      exact .inr (.inr ⟨by rw [eq,map_add,hb _ (by omega),ha _ hk,add_comm],.inr ⟨by omega,eq⟩⟩)
  intro i hi j hj' eq
  change E i = E j at eq
  have ab : a+a ≠ b+b := fun h => hne (hdq _ _ h)
  have ac : a+a ≠ a+b := fun h => hne (add_left_cancel h)
  have bc : b+b ≠ a+b := fun h => hne (add_right_cancel h.symm)
  rcases he i hi with ⟨pi,li,ei⟩ | ⟨pi,u,lu,iu,ei⟩ | ⟨pi,ei⟩ <;>
    rcases he j hj' with ⟨pj,lj,ej⟩ | ⟨pj,w,lw,jw,ej⟩ | ⟨pj,ej⟩ <;>
    have pp := pi.symm.trans ((congrArg π eq).trans pj)
  · exact hs _ li _ lj (ei.symm.trans (eq.trans ej))
  · exact (ab pp).elim
  · exact (ac pp).elim
  · exact (ab pp.symm).elim
  · rw [iu,jw,ht _ lu _ lw (ei.symm.trans (eq.trans ej))]
  · exact (bc pp).elim
  · exact (ac pp.symm).elim
  · exact (bc pp.symm).elim
  · rcases ei with ⟨li,ei⟩ | ⟨li,ei⟩ <;> rcases ej with ⟨lj,ej⟩ | ⟨lj,ej⟩
    · omega
    · exact (hj (ei.symm.trans (eq.trans ej))).elim
    · exact (hj (ej.symm.trans (eq.symm.trans ei))).elim
    · omega

/-- Concatenate paths in two distinct fibers of a homomorphism. -/
theorem pair {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q)
    (hd : ∀ a b : G, a+a=b+b → a=b) (hdq : ∀ a b : Q, a+a=b+b → a=b)
    (A : Finset G) (hn : 3 ≤ A.card) {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (x : Fin k → G) (y : Fin m → G) (hx : Function.Injective x) (hy : Function.Injective y)
    (a b : Q) (hne : a ≠ b) (ha : ∀ i, π (x i) = a) (hb : ∀ j, π (y j) = b)
    (hs : 3 ≤ k → Function.Injective (fun i => x i + x (finRotate k i)))
    (ht : 3 ≤ m → Function.Injective (fun j => y j + y (finRotate m j)))
    (hA : ∀ g, g ∈ A ↔ (∃ i, g = x i) ∨ ∃ j, g = y j) :
    ∃ f : Fin A.card ≃ A, Function.Injective
      (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have hc := pair_card π A x y hx hy a b hne ha hb hA
  obtain ⟨X,hX,iX,sX⟩ := pair_path A π a x hx ha
    (fun i => (hA _).mpr (.inl ⟨i,rfl⟩)) hs
  obtain ⟨Y,hY,iY,sY⟩ := pair_path A π b y hy hb
    (fun j => (hA _).mpr (.inr ⟨j,rfl⟩)) ht
  obtain ⟨Z,hZ,iZ,sZ,hj⟩ := pair_flip A π b hd hk hm (by omega) X Y iX hY iY sY
  let v (i : ℕ) := if i < k then X i else if i < k+m then Z (i-k) else X 0
  have vx (i : ℕ) (hi : i < k) : v i = X i := if_pos hi
  have vz (j : ℕ) (hj : j < m) : v (k+j) = Z j := by
    unfold v
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
  have vc : v (k+m) = X 0 := by
    unfold v
    rw [if_neg (by omega),if_neg (by omega)]
  have splitV (i : ℕ) (hi : i < k+m) :
      (i < k ∧ v i = X i) ∨ ∃ j < m, i = k+j ∧ v i = Z j := by
    by_cases h : i < k
    · exact .inl ⟨h,vx i h⟩
    · have e : i = k+(i-k) := by omega
      exact .inr ⟨i-k,by omega,e,(congrArg v e).trans (vz _ (by omega))⟩
  have ne (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < m) : X i ≠ Z j :=
    fun e => hne ((hX _ hi).2.symm.trans ((congrArg π e).trans (hZ _ hj).2))
  apply pair_finish A hn v <;> rw [hc]
  · intro i hi
    rcases splitV i hi with ⟨li,ei⟩ | ⟨j,lj,_,ei⟩ <;> rw [ei]
    · exact (hX _ li).1
    · exact (hZ _ lj).1
  · intro i hi j hj' eq
    rcases splitV i hi with ⟨li,ei⟩ | ⟨u,lu,iu,ei⟩ <;>
      rcases splitV j hj' with ⟨lj,ej⟩ | ⟨w,lw,jw,ej⟩ <;> rw [ei,ej] at eq
    · exact iX _ li _ lj eq
    · exact (ne _ li _ lw eq).elim
    · exact (ne _ lj _ lu eq.symm).elim
    · rw [iu,jw,iZ _ lu _ lw eq]
  · rw [vc,vx _ hk]
  · exact pair_labels π hdq hk hm X Z v a b hne
      (fun i h => (hX i h).2) (fun j h => (hZ j h).2) sX sZ hj vx vz vc

end SunFiber

namespace SunFiber

/-- When the projection has exactly two values, each fiber admits a path by
induction, and these two paths concatenate in a suitable orientation. -/
theorem twoCosets {G Q : Type} [AddCommGroup G] [AddCommGroup Q] [DecidableEq Q]
    (π : G →+ Q) (hd : ∀ a b : G, a+a=b+b → a=b) (hdq : ∀ a b : Q, a+a=b+b → a=b)
    (A : Finset G) (hn : 3 ≤ A.card) (h2 : (A.image π).card = 2)
    (ih : ∀ B : Finset G, 3 ≤ B.card → B.card < A.card →
      ∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ f : Fin A.card ≃ A, Function.Injective
      (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have fiber (q : Q) (hq : q ∈ A.image π) :
      ∃ n : ℕ, 0 < n ∧ ∃ x : Fin n → G, Function.Injective x ∧ (∀ i, π (x i) = q) ∧
        (3 ≤ n → Function.Injective (fun i => x i + x (finRotate n i))) ∧
        (∀ g, g ∈ A ∧ π g = q ↔ ∃ i, g = x i) := by
    let B := A.filter (fun g => π g = q)
    have hB (g : G) : g ∈ B ↔ g ∈ A ∧ π g = q := Finset.mem_filter
    obtain ⟨u,hu,eu⟩ := Finset.mem_image.mp hq
    have hp : 0 < B.card := Finset.card_pos.mpr ⟨u,(hB u).mpr ⟨hu,eu⟩⟩
    have hl : B.card < A.card := by
      obtain ⟨r,hr,hrq⟩ := Finset.exists_mem_ne (s := A.image π) (by omega) q
      obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp hr
      apply Finset.card_lt_card
      exact ⟨Finset.filter_subset _ _,fun h => hrq (ev.symm.trans ((hB v).mp (h hv)).2)⟩
    have he : ∃ f : Fin B.card ≃ B, 3 ≤ B.card → Function.Injective
        (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
      by_cases h : 3 ≤ B.card
      · obtain ⟨f,hf⟩ := ih B h hl
        exact ⟨f,fun _ => hf⟩
      · exact ⟨B.equivFin.symm,fun h' => (h h').elim⟩
    obtain ⟨f,hf⟩ := he
    refine ⟨B.card,hp,fun i => (f i : G),fun _ _ e => f.injective (Subtype.ext e),
      fun i => ((hB _).mp (f i).property).2,hf,?_⟩
    intro g
    rw [← hB]
    constructor
    · intro hg
      exact ⟨f.symm ⟨g,hg⟩,by simp⟩
    · rintro ⟨i,rfl⟩
      exact (f i).property
  obtain ⟨a,b,hne,hab⟩ := Finset.card_eq_two.mp h2
  obtain ⟨k,hk,x,hx,ha,hs,hX⟩ := fiber a (by simp [hab])
  obtain ⟨m,hm,y,hy,hb,ht,hY⟩ := fiber b (by simp [hab])
  apply pair π hd hdq A hn hk hm x y hx hy a b hne ha hb hs ht
  intro g
  rw [← hX,← hY,← and_or_left]
  refine ⟨fun hg => ⟨hg,?_⟩,And.left⟩
  have hg' := Finset.mem_image_of_mem π hg
  simpa only [hab,Finset.mem_insert,Finset.mem_singleton] using hg'

end SunFiber

namespace SunFiber

private theorem grid_rotate {n : ℕ} (hn : 1 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply, Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hn]
  split <;> split <;> omega

/-- At the last column the cyclic successor also advances the row. -/
private theorem grid_step {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) (j : Fin m) (i : Fin k) :
    finRotate (m*k) (finProdFinEquiv (j,i)) =
      finProdFinEquiv ((if i.val+1 = k then finRotate m j else j), finRotate k i) := by
  have hmk : 1 < m*k := by nlinarith
  apply Fin.ext
  rw [grid_rotate hmk,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  dsimp only
  rw [grid_rotate (by omega : 1 < k)]
  have he : k * j.val + k ≤ m*k := by
    rw [← Nat.mul_succ, Nat.mul_comm m k]
    exact Nat.mul_le_mul_left _ j.isLt
  by_cases hi : i.val+1 = k
  · rw [if_pos hi,if_pos hi,grid_rotate (by omega : 1 < m)]
    by_cases hj : j.val+1 = m
    · have eq : k * j.val + k = m*k := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hj,Nat.mul_comm]
      rw [if_pos hj,if_pos (by omega),mul_zero,add_zero]
    · have lt : k * j.val + k < m*k := by
        rw [← Nat.mul_succ, Nat.mul_comm m k]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [if_neg hj,if_neg (by omega),Nat.mul_succ]
      omega
  · rw [if_neg hi,if_neg hi,if_neg (by omega)]
    omega

private theorem grid_card {G : Type} [AddCommGroup G] {A : Finset G} {n : ℕ}
    (f : Fin n ≃ A) (hf : Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ g : Fin A.card ≃ A, Function.Injective (fun i => (g i : G) + (g (finRotate _ i) : G)) := by
  have hn : n = A.card := by simpa using Fintype.card_congr f
  subst n
  exact ⟨f,hf⟩

/-- Read the translated copies of the representative cycle one row at a time.
The projected sum determines the column. Interior edges then distinguish
rows by doubling, and closing edges distinguish them by the translation cycle. -/
theorem grid {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (π : G →+ Q)
    (hd : ∀ a b : G, a+a=b+b → a=b) (A : Finset G) {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m)
    (x : Fin k → G) (y : Fin m → G)
    (hx : Function.Injective (fun i => π (x i))) (hy : Function.Injective y)
    (hz : ∀ j, π (y j) = 0)
    (hs : Function.Injective (fun i => π (x i) + π (x (finRotate k i))))
    (ht : Function.Injective (fun j => y j + y (finRotate m j)))
    (hA : ∀ g, g ∈ A ↔ ∃ i j, g = x i + y j) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  let v : Fin m × Fin k → A := fun u =>
    ⟨x u.2 + y u.1, (hA _).mpr ⟨u.2,u.1,rfl⟩⟩
  have hv : Function.Bijective v := by
    constructor
    · rintro ⟨j,i⟩ ⟨j',i'⟩ he
      have hh : x i + y j = x i' + y j' := congrArg Subtype.val he
      have hp := congrArg π hh
      simp only [map_add,hz,add_zero] at hp
      have hi : i = i' := hx hp
      subst i'
      exact Prod.ext (hy (add_left_cancel hh)) rfl
    · rintro ⟨g,hg⟩
      obtain ⟨i,j,rfl⟩ := (hA _).mp hg
      exact ⟨(j,i),rfl⟩
  let f : Fin (m*k) ≃ A := finProdFinEquiv.symm.trans (Equiv.ofBijective v hv)
  have row (j : Fin m) (i : Fin k) : (f (finProdFinEquiv (j,i)) : G) = x i + y j := by
    simp [f,v]
  refine grid_card f ?_
  intro r s he
  obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨j',i'⟩,rfl⟩ := finProdFinEquiv.surjective s
  dsimp only at he
  rw [grid_step hk hm,grid_step hk hm,row,row,row,row] at he
  have hp := congrArg π he
  simp only [map_add,hz,add_zero] at hp
  have hi : i = i' := hs hp
  subst i'
  rw [add_add_add_comm (x i) (y j),add_add_add_comm (x i) (y j')] at he
  have hw := add_left_cancel he
  have hj : j = j' := by
    by_cases hc : i.val+1 = k
    · rw [if_pos hc,if_pos hc] at hw
      exact ht hw
    · rw [if_neg hc,if_neg hc] at hw
      exact hy (hd _ _ hw)
  rw [hj]

end SunFiber

namespace SunFiber

theorem rectangle {G Q : Type} [AddCommGroup G] [AddCommGroup Q] [DecidableEq Q]
    (π : G →+ Q) (hd : ∀ a b : G, a+a=b+b → a=b)
    (A : Finset G) (hk : 3 ≤ (A.image π).card)
    (hq : ∃ f : Fin (A.image π).card ≃ (A.image π),
      Function.Injective (fun i => (f i : Q) + (f (finRotate _ i) : Q)))
    (B : Finset G) (hm : 3 ≤ B.card) (hz : ∀ b ∈ B, π b = 0)
    (r : Q → G) (hr : ∀ a ∈ A.image π, π (r a) = a)
    (cov : ∀ g, g ∈ A ↔ ∃ a ∈ A.image π, ∃ b ∈ B, g = r a + b)
    (ih : ∀ D : Finset G, 3 ≤ D.card → D.card < A.card →
      ∃ f : Fin D.card ≃ D, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have hlt : B.card < A.card := by
    obtain ⟨a,ha,c,hc,hne⟩ := Finset.one_lt_card.mp (show 1 < (A.image π).card by omega)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    let e : G ↪ G := ⟨fun t => r a + t, fun _ _ h => add_left_cancel h⟩
    have hsub : B.map e ⊂ A := by
      constructor
      · intro g hg
        obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hg
        exact (cov _).mpr ⟨a,ha,t,ht,rfl⟩
      · intro h
        have hmem : r c + b ∈ A := (cov _).mpr ⟨c,hc,b,hb,rfl⟩
        obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (h hmem)
        change r a + t = r c + b at he
        apply hne
        simpa only [map_add,hr a ha,hr c hc,hz _ ht,hz _ hb,add_zero] using congrArg π he
    simpa only [Finset.card_map] using Finset.card_lt_card hsub
  obtain ⟨f,hf⟩ := hq
  obtain ⟨g,hg⟩ := ih B hm hlt
  have hp (i) : π (r (f i)) = (f i : Q) := hr _ (f i).property
  refine grid π hd A hk hm (fun i => r (f i)) (fun j => (g j : G))
    ?_ (Subtype.val_injective.comp g.injective) (fun j => hz _ (g j).property) ?_ hg ?_
  · intro i j h
    apply f.injective
    apply Subtype.ext
    simpa only [hp] using h
  · intro i j h
    apply hf
    simpa only [hp] using h
  · intro t
    rw [cov]
    constructor
    · rintro ⟨a,ha,b,hb,ht⟩
      exact ⟨f.symm ⟨a,ha⟩,g.symm ⟨b,hb⟩,by simpa only [Equiv.apply_symm_apply] using ht⟩
    · rintro ⟨i,j,ht⟩
      exact ⟨_,(f i).property,_,(g j).property,ht⟩

end SunFiber

namespace SunFiber

/-- Two distinct nonsingleton cosets give four different ordered pairs
generating the subgroup when it has prime order. -/
theorem four_pairs {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [DecidableEq (AddSubgroup G)] (A : Finset G)
    (H : AddSubgroup G) (hp : (Nat.card H).Prime)
    (hc : ∀ a : G ⧸ H, ∃ x ∈ A, ∃ y ∈ A,
      (x : G ⧸ H) = (y : G ⧸ H) ∧ (x : G ⧸ H) ≠ a ∧ x ≠ y) :
    4 ≤ (A.offDiag.filter (fun t => AddSubgroup.zmultiples (-t.1 + t.2) = H)).card := by
  obtain ⟨x,hx,y,hy,e,_,xy⟩ := hc 0
  obtain ⟨u,hu,v,hv,f,g,uv⟩ := hc x
  have xu : x ≠ u := fun h => g (by rw [h])
  have xv : x ≠ v := fun h => g (f.trans (by rw [h]))
  have yu : y ≠ u := fun h => g ((show (u : G ⧸ H) = (y : G ⧸ H) by rw [h]).trans e.symm)
  have yv : y ≠ v := fun h => g (f.trans ((show (v : G ⧸ H) = (y : G ⧸ H) by rw [h]).trans e.symm))
  let P : Finset (G × G) := {(x,y),(y,x),(u,v),(v,u)}
  have size : P.card = 4 := Finset.card_eq_four.mpr
    ⟨(x,y),(y,x),(u,v),(v,u),by simp [xy],by simp [xu],by simp [xv],
      by simp [yu],by simp [yv],by simp [uv],rfl⟩
  have addPair (a b : G) (ha : a ∈ A) (hb : b ∈ A) (ne : a ≠ b)
      (eq : (a : G ⧸ H) = (b : G ⧸ H)) :
      (a,b) ∈ A.offDiag.filter (fun t => AddSubgroup.zmultiples (-t.1 + t.2) = H) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,?_⟩
    have le : AddSubgroup.zmultiples (-a+b) ≤ H := AddSubgroup.zmultiples_le.mpr
      (QuotientAddGroup.eq.mp eq)
    apply AddSubgroup.eq_of_le_of_card_ge le
    rcases (Nat.dvd_prime hp).mp (AddSubgroup.card_dvd_of_le le) with t|t
    · have hpos := (AddSubgroup.one_lt_card_iff_ne_bot _).mpr
        (AddSubgroup.zmultiples_ne_bot.mpr (show -a+b ≠ 0 from fun z => ne (neg_add_eq_zero.mp z)))
      omega
    · exact t.ge
  rw [← size]
  apply Finset.card_le_card
  intro t ht
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact addPair x y hx hy xy e
  · exact addPair y x hy hx xy.symm e.symm
  · exact addPair u v hu hv uv f
  · exact addPair v u hv hu uv.symm f.symm

/-- Count these pairs simultaneously over all primes. A pair belongs to
just one direction, namely the subgroup generated by its difference. -/
theorem direction_bound {G : Type} [AddCommGroup G] [Fintype G]
    (ho : Odd (Fintype.card G)) (nc : ¬ IsAddCyclic G) (A : Finset G)
    (coll : ∀ (Q : Type) [AddCommGroup Q] [Fintype Q],
      Fintype.card Q < Fintype.card G → Odd (Fintype.card Q) → ∀ π : G →+ Q, π ≠ 0 →
      ∀ a : Q, ∃ x ∈ A, ∃ y ∈ A, π x = π y ∧ π x ≠ a ∧ x ≠ y)
    (S : Finset (AddSubgroup G)) (hs : ∀ H ∈ S, (Nat.card H).Prime) :
    4 * S.card ≤ A.card * (A.card - 1) := by
  classical
  let d : G × G → AddSubgroup G := fun t => AddSubgroup.zmultiples (-t.1 + t.2)
  have lower (H : AddSubgroup G) (hH : H ∈ S) :
      4 ≤ (A.offDiag.filter (fun t => d t = H)).card := by
    have pr := hs H hH
    let : Fintype (G ⧸ H) := Fintype.ofFinite _
    have mult : Fintype.card G = Fintype.card (G ⧸ H) * Nat.card H := by
      simpa only [Nat.card_eq_fintype_card] using H.card_eq_card_quotient_mul_card_addSubgroup
    have lt : Fintype.card (G ⧸ H) < Fintype.card G := by
      rw [mult]
      simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt (Fintype.card_pos (α := G ⧸ H))
    have odd := ho.of_dvd_nat (show Fintype.card (G ⧸ H) ∣ Fintype.card G from ⟨_,mult⟩)
    have nz : QuotientAddGroup.mk' H ≠ 0 := by
      intro h
      have top : H = ⊤ := by
        apply H.eq_top_iff'.mpr
        intro g
        apply (QuotientAddGroup.eq_zero_iff g).mp
        exact DFunLike.congr_fun h g
      have e := H.card_eq_iff_eq_top.mpr top
      let : Fact (Nat.card H).Prime := ⟨pr⟩
      exact nc (isAddCyclic_of_prime_card e.symm)
    exact four_pairs A H pr (coll _ lt odd _ nz)
  calc
    4 * S.card = ∑ _H ∈ S, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ H ∈ S, (A.offDiag.filter (fun t => d t = H)).card := Finset.sum_le_sum lower
    _ = (A.offDiag.filter (fun t => d t ∈ S)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ d
    _ ≤ A.offDiag.card := Finset.card_filter_le _ _
    _ = A.card * (A.card - 1) := by rw [Finset.offDiag_card,Nat.mul_sub_one]

end SunFiber

namespace OMA.R_mo_363834_R1_H2_R1

/-- A projection with at most one nonsingleton fiber. In the cyclic case
no ordering in the image is assumed. The exceptional fiber, if large,
only needs its own circular ordering. -/
def H1 : Prop :=
  ∀ (G Q : Type) [AddCommGroup G] [AddCommGroup Q] [Fintype G] [Fintype Q] [DecidableEq Q],
    Odd (Fintype.card G) → Odd (Fintype.card Q) →
    ∀ (π : G →+ Q) (A : Finset G), 3 ≤ (A.image π).card →
    (IsAddCyclic Q ∨ ∃ f : Fin (A.image π).card ≃ (A.image π),
      Function.Injective (fun i => (f i : Q) + (f (finRotate _ i) : Q))) →
    ∀ a : Q, (∀ x ∈ A, ∀ y ∈ A, π x = π y → π x ≠ a → x = y) →
    (∀ B : Finset G, (∀ g, g ∈ B ↔ g ∈ A ∧ π g = a) → 3 ≤ B.card →
      ∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) →
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- The irreducible case. Every smaller nonzero projection has three or
more occupied fibers, at least two nonsingletons, and cannot have all
occupied fibers translates of a common set of three or more elements.
Each prime-order subgroup uses at least four distinct ordered pairs. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → ¬ IsAddCyclic G →
    ∀ A : Finset G, 5 ≤ A.card →
    (∀ D : Finset G, 3 ≤ D.card → D.card < A.card →
      ∃ f : Fin D.card ≃ D, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) →
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q],
      Fintype.card Q < Fintype.card G → Odd (Fintype.card Q) → ∀ π : G →+ Q, π ≠ 0 →
      3 ≤ (A.image π).card ∧
      (∀ a : Q, ∃ x ∈ A, ∃ y ∈ A, π x = π y ∧ π x ≠ a ∧ x ≠ y) ∧
      (∀ B : Finset G, 3 ≤ B.card → (∀ b ∈ B, π b = 0) →
        ∀ r : Q → G, (∀ a ∈ A.image π, π (r a) = a) →
          ¬ (∀ g, g ∈ A ↔ ∃ a ∈ A.image π, ∃ b ∈ B, g = r a + b))) →
    (∀ S : Finset (AddSubgroup G), (∀ H ∈ S, (Nat.card H).Prime) →
      4 * S.card ≤ A.card * (A.card - 1)) →
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

theorem descend (one : H1) (rest : H2)
    (G : Type) [AddCommGroup G] [Fintype G] (ho : Odd (Fintype.card G))
    (ih : ∀ (F : Type) [AddCommGroup F] [Fintype F], Fintype.card F < Fintype.card G →
      Odd (Fintype.card F) → ∀ D : Finset F, 3 ≤ D.card →
      ∃ f : Fin D.card ≃ D, Function.Injective (fun i => (f i : F) + (f (finRotate _ i) : F)))
    (A : Finset G) (hn : 3 ≤ A.card)
    (sub : ∀ B : Finset G, 3 ≤ B.card → B.card < A.card →
      ∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  classical
  by_cases hlt : A.card < 5
  · exact SunFiber.base ho A hn hlt
  by_cases hc : IsAddCyclic G
  · let π := AddMonoidHom.id G
    have size : (A.image π).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => h)
    apply one G G ho ho π A (by omega) (.inl hc) 0 (fun _ _ _ _ h _ => h)
    intro B hB hb
    have small : B ⊆ {0} := by
      intro b h
      exact Finset.mem_singleton.mpr ((hB _).mp h).2
    have h := Finset.card_le_card small
    rw [Finset.card_singleton] at h
    omega
  by_contra bad
  apply bad
  have proj : (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q],
      Fintype.card Q < Fintype.card G → Odd (Fintype.card Q) → ∀ π : G →+ Q, π ≠ 0 →
      3 ≤ (A.image π).card ∧
      (∀ a : Q, ∃ x ∈ A, ∃ y ∈ A, π x = π y ∧ π x ≠ a ∧ x ≠ y) ∧
      (∀ B : Finset G, 3 ≤ B.card → (∀ b ∈ B, π b = 0) →
        ∀ r : Q → G, (∀ a ∈ A.image π, π (r a) = a) →
          ¬ (∀ g, g ∈ A ↔ ∃ a ∈ A.image π, ∃ b ∈ B, g = r a + b))) := by
    intro Q _ _ _ smaller odd π hp
    have hk : 3 ≤ (A.image π).card := by
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have pos := Finset.card_pos.mpr (show (A.image π).Nonempty from
        ⟨π u,Finset.mem_image_of_mem π hu⟩)
      by_contra h
      rcases (by omega : (A.image π).card = 1 ∨ (A.image π).card = 2) with e|e
      · exact bad (SunFiber.single π hp ho A hn e ih)
      · exact bad (SunFiber.twoCosets π (SunFiber.doubling ho) (SunFiber.doubling odd) A hn e sub)
    have hq := ih Q smaller odd _ hk
    refine ⟨hk, ?_, ?_⟩
    · intro a
      by_contra! h
      apply bad
      apply one G Q ho odd π A hk (.inr hq) a h
      intro B hB hb
      apply sub B hb
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset (fun g hg => ((hB g).mp hg).1)).mpr ?_
      obtain ⟨b,hb,hne⟩ := Finset.exists_mem_ne (s := A.image π) (by omega) a
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      exact ⟨x,hx,fun hh => hne ((hB x).mp hh).2⟩
    · intro B hm hz r hr cov
      exact bad (SunFiber.rectangle π (SunFiber.doubling ho) A hk hq B hm hz r hr cov sub)
  apply rest G ho hc A (by omega) sub proj
  apply SunFiber.direction_bound ho hc A
  intro Q _ _ lt odd π hp
  exact (proj Q lt odd π hp).2.1

theorem solve (one : H1) (rest : H2) (n : ℕ) :
    ∀ (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = n →
      Odd (Fintype.card G) → ∀ A : Finset G, 3 ≤ A.card →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ card ho A
    induction A using (measure (fun D : Finset G => D.card)).wf.induction with
    | _ A sub =>
      intro hn
      apply descend one rest G ho _ A hn
      · intro B hb lt
        exact sub B lt hb
      · intro F _ _ lt
        exact ih _ (lt.trans_eq card) F rfl

theorem main : H1 → H2 → OMA.R_mo_363834_R1.H2 := by
  intro one rest G _ _ ho _ A hn
  exact solve one rest _ G rfl ho A (by omega)

end OMA.R_mo_363834_R1_H2_R1
