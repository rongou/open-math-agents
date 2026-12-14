import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1

/-! Packing progression-free extremizers in separated intervals. -/

open Erdos142

private lemma emptyFree (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hc, _⟩ := hap
  have he : t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => ht hx
  simp [he] at hc
  simp [← hc]

private lemma extremal (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let T := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have attained : sSup T ∈ T := by
    apply Nat.sSup_mem
    · exact ⟨0, ∅, Finset.empty_subset _, by simpa using emptyFree k, rfl⟩
    · refine ⟨(Finset.Icc 1 N).card, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      exact Finset.card_le_card hS
  obtain ⟨S, hb, hf, hc⟩ := attained
  exact ⟨S, hb, hf, hc⟩

private lemma glue {k N : ℕ} (hk : 3 ≤ k) (A S : Finset ℕ)
    (ha : (A : Set ℕ).IsAPOfLengthFree k) (hs : (S : Set ℕ).IsAPOfLengthFree k)
    (small : ∀ x ∈ A, 4*x ≤ 3*N) (bound : S ⊆ Finset.Icc 1 N) :
    ((A ∪ S.image (fun x => 2*N+x) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  rintro t ht ⟨a,d,hcard,he⟩
  let p := fun i : ℕ => a+i*d
  have mem (i : ℕ) (hi : i < k) : p i ∈ t := by
    rw [he]
    exact ⟨i, by exact_mod_cast hi, rfl⟩
  have side (i : ℕ) (hi : i < k) : p i ∈ A ∨ ∃ x ∈ S, 2*N+x = p i :=
    Finset.mem_union.mp (ht (mem i hi)) |>.imp_right Finset.mem_image.mp
  have upper (i : ℕ) (hi : i < k) : p i ≤ 3*N := by
    rcases side i hi with h | ⟨x,hx,heq⟩
    · have := small _ h
      omega
    · have := (Finset.mem_Icc.mp (bound hx)).2
      omega
  by_cases low : a ∈ A
  · have al := small _ low
    have h1 : p 1 ∈ A := by
      rcases side 1 (by omega) with h | ⟨x,hx,eq⟩
      · exact h
      · have := upper 2 (by omega)
        have := (Finset.mem_Icc.mp (bound hx)).1
        simp [p, two_mul] at *
        omega
    have dl := small _ h1
    simp [p] at dl
    have allSmall (i : ℕ) (hi : i < k) : p i ∈ A := by
      induction i with
      | zero => simpa [p] using low
      | succ i ih =>
        have prev := small _ (ih (by omega))
        rcases side (i+1) hi with h | ⟨x,hx,eq⟩
        · exact h
        · have := (Finset.mem_Icc.mp (bound hx)).1
          simp only [p, Nat.add_mul, one_mul] at prev eq
          omega
    apply ha t _ ⟨a,d,hcard,he⟩
    rintro y hy
    rw [he] at hy
    obtain ⟨i,hi,rfl⟩ := hy
    exact allSmall i (by exact_mod_cast hi)
  · have start := side 0 (by omega)
    simp [p,low] at start
    obtain ⟨x,hx,hx0⟩ := start
    let u : Set ℕ := {x + i • d | (i : ℕ) (_ : i < (k : ℕ∞))}
    have trans : (fun z => 2*N+z) '' u = t := by
      rw [he]
      ext y
      constructor
      · rintro ⟨_, ⟨i,hi,rfl⟩,rfl⟩
        exact ⟨i,hi,by simp [← hx0, Nat.add_assoc]⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨_,⟨i,hi,rfl⟩,by simp [← hx0, Nat.add_assoc]⟩
    apply hs u _ ⟨x,d,?_,rfl⟩
    · rintro y ⟨i,hi,rfl⟩
      rcases side i (by exact_mod_cast hi) with h | ⟨z,hz,eq⟩
      · have := small _ h
        have := (Finset.mem_Icc.mp (bound hx)).1
        dsimp [p] at *
        omega
      · have : z = x+i*d := by dsimp [p] at eq; omega
        simpa [this] using hz
    · rw [← trans, ENat.card_image_of_injOn (show Function.Injective (fun z : ℕ => 2*N+z) from fun _ _ h => Nat.add_left_cancel h).injOn] at hcard
      exact hcard

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1.H2 := by
  classical
  intro k m hk
  suffices ∃ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧
      (∀ x ∈ A, 4*x ≤ 3*4^m) ∧
      (∑ j ∈ Finset.range m, (r k (4^j) : ℝ) / 4^j) ≤ 3*∑ a ∈ A, (a : ℝ)⁻¹ by
    obtain ⟨A,h,_,b⟩ := this
    exact ⟨A,h,b⟩
  induction m with
  | zero => exact ⟨∅, by simpa using emptyFree k, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨A,ha,small,mass⟩ := ih
    let N : ℕ := 4^m
    obtain ⟨S,bound,hs,card⟩ := extremal k N
    let B := S.image (fun x => 2*N+x)
    have bounds (y : ℕ) (hy : y ∈ B) : 2*N < y ∧ y ≤ 3*N := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      have := Finset.mem_Icc.mp (bound hx)
      omega
    change ∀ x ∈ A, 4*x ≤ 3*N at small
    refine ⟨A ∪ B, glue hk A S ha hs small bound, ?_, ?_⟩
    · intro x hx
      change 4*x ≤ 3*(N*4)
      rcases Finset.mem_union.mp hx with h | h
      · have := small _ h
        omega
      · have := bounds _ h
        omega
    · have dis : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy => by
        have := small _ hx
        have := bounds _ hy
        omega
      have cb : B.card = r k N := (Finset.card_image_of_injective _ (show Function.Injective (fun z : ℕ => 2*N+z) from fun _ _ h => Nat.add_left_cancel h)).trans card
      have nn : (0 : ℝ) < N := by dsimp [N]; positivity
      have term (y : ℕ) (hy : y ∈ B) : (1 : ℝ)/N ≤ 3*(y : ℝ)⁻¹ := by
        obtain ⟨hl,hu⟩ := bounds y hy
        have yp : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ nn yp).2
        simpa using (show (y : ℝ) ≤ 3*N by exact_mod_cast hu)
      have total := Finset.sum_le_sum term
      simp only [Finset.sum_const, nsmul_eq_mul, cb, ← Finset.mul_sum] at total
      rw [Finset.sum_range_succ, Finset.sum_union dis, mul_add]
      apply add_le_add mass
      simpa [N, div_eq_mul_inv] using total
