import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1

/-! Packing translated extremizers at alternating dyadic scales. -/

open Erdos142

private lemma emptyFree (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hp
  have := hp.card
  simp_all
  exact_mod_cast (this.symm.le.trans (by decide : (0 : ℕ∞) ≤ 1))

private lemma extremal (k M : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k M := by
  let D := {c : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 M ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = c}
  have hn : D.Nonempty := ⟨0, ∅, Finset.empty_subset _, by simpa using emptyFree k, rfl⟩
  have hb : BddAbove D := by
    refine ⟨(Finset.Icc 1 M).card, ?_⟩
    rintro c ⟨S, hs, _, rfl⟩
    exact Finset.card_le_card hs
  have eq : D = {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 M) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
    ext c
    simp [D, and_left_comm]
  have hm := Nat.sSup_mem hn hb
  change ∃ S : Finset ℕ, S ⊆ _ ∧ _ ∧ S.card = sSup D at hm
  rwa [eq] at hm

private lemma extendBlock {k M : ℕ} (hk : 3 ≤ k) (A S : Finset ℕ)
    (ha : (A : Set ℕ).IsAPOfLengthFree k) (hs : (S : Set ℕ).IsAPOfLengthFree k)
    (lo : ∀ x ∈ A, x ≤ M) (interval : S ⊆ Finset.Icc 1 M) :
    let B := S.image (fun x => 2*M+x)
    ((A ∪ B : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  classical
  let B := S.image (fun x => 2*M+x)
  have bounds {x} (h : x ∈ B) : 2*M < x ∧ x ≤ 3*M := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_Icc.mp (interval hz)
    omega
  change ((A ∪ B : Finset ℕ) : Set ℕ).IsAPOfLengthFree k
  intro t ht hp
  obtain ⟨a,d,hcard,he⟩ := hp
  have mem (i : ℕ) (hi : i < k) : a+i*d ∈ A ∨ a+i*d ∈ B := by
    apply Finset.mem_union.mp
    apply ht
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  by_cases h : a ∈ B
  · have ba := bounds h
    let u := {z : ℕ | 2*M+z ∈ t}
    apply hs u
    · intro z hz
      rcases Finset.mem_union.mp (ht hz) with hz'|hz'
      · have := lo _ hz'
        have hm : 0 < M := by omega
        change 2*M+z ∈ A at hz'
        have := lo _ hz'
        omega
      · obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hz'
        exact (show w = z by omega) ▸ hw
    · refine ⟨a-2*M,d,?_,?_⟩
      · rw [← hcard]
        apply ENat.card_congr
        refine Equiv.ofBijective (fun z : u => (⟨2*M+z.val,z.property⟩ : t)) ⟨?_,?_⟩
        · intro x y hxy
          apply Subtype.ext
          exact Nat.add_left_cancel (congrArg Subtype.val hxy)
        · rintro ⟨y,hy⟩
          rw [he] at hy
          obtain ⟨i,hi,rfl⟩ := hy
          have e : 2*M+(a+i • d-2*M) = a+i • d := by omega
          refine ⟨⟨_,show 2*M+(a+i • d-2*M) ∈ t by rw [e,he]; exact ⟨i,hi,rfl⟩⟩,Subtype.ext e⟩
      · ext z
        change (2*M+z ∈ t) ↔ _
        rw [he]
        constructor
        · rintro ⟨i,hi,eq⟩
          exact ⟨i,hi,by omega⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨i,hi,by omega⟩
  · have aLow := (by simpa using mem 0 (by omega) : a ∈ A ∨ a ∈ B).resolve_right h
    have al := lo _ aLow
    have hd : d ≤ M := by
      by_contra! large
      rcases mem 1 (by omega) with v|v
      · have := lo _ v
        simp at this
        omega
      · have v1 := bounds v
        rcases mem 2 (by omega) with w|w
        · have := lo _ w
          omega
        · have := bounds w
          omega
    have allLow (i : ℕ) (hi : i < k) : a+i*d ∈ A := by
      induction i with
      | zero => simpa using aLow
      | succ i ih =>
        have prev := lo _ (ih (by omega))
        rcases mem (i+1) hi with v|v
        · exact v
        · have := bounds v
          rw [Nat.add_mul] at this
          omega
    apply ha t _ ⟨a,d,hcard,he⟩
    intro z hz
    rw [he] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    exact allLow i (by exact_mod_cast hi)

private lemma pack (k : ℕ) (hk : 3 ≤ k) (J : ℕ) :
    ∃ A B : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k ∧ (B : Set ℕ).IsAPOfLengthFree k ∧
      (∀ x ∈ A, 4*x ≤ 3*2^J) ∧ (∀ x ∈ B, 2*x ≤ 3*2^J) ∧
      ∑ j ∈ Finset.range J, (r k (2^j) : ℝ) / 2^j ≤
        3*((∑ x ∈ A, (1:ℝ)/x)+(∑ x ∈ B, (1:ℝ)/x)) := by
  classical
  induction J with
  | zero => exact ⟨∅,∅,by simpa using emptyFree k,by simpa using emptyFree k,by simp,by simp,by simp⟩
  | succ J ih =>
    obtain ⟨A,B,ha,hb,al,bl,wt⟩ := ih
    let M := 2^J
    obtain ⟨S,ints,hs,card⟩ := extremal k M
    let T := S.image (fun x => 2*M+x)
    have low (x) (hx : x ∈ A) : x ≤ M := by have := al x hx; change 4*x ≤ 3*M at this; omega
    have bd {x} (hx : x ∈ T) : 2*M < x ∧ x ≤ 3*M := by
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_Icc.mp (ints hz)
      omega
    have dis : Disjoint A T := Finset.disjoint_left.mpr fun {_} hx ht => by
      have := low _ hx
      have := bd ht
      omega
    refine ⟨B,A ∪ T,hb,extendBlock hk A S ha hs low ints,?_,?_,?_⟩
    · intro x hx
      have := bl x hx
      rw [pow_succ]
      omega
    · intro x hx
      rw [pow_succ]
      change 2*x ≤ 3*(M*2)
      rcases Finset.mem_union.mp hx with h|h
      · have := low _ h; omega
      · have := bd h; omega
    · have pos : (0:ℝ) < M := by dsimp [M]; positivity
      have est : ∑ x ∈ T, 1/(3*(M:ℝ)) ≤ ∑ x ∈ T, (1:ℝ)/x := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨xl,xu⟩ := bd hx
        apply one_div_le_one_div_of_le (by exact_mod_cast (show 0 < x by omega))
        exact_mod_cast xu
      have ct : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
      simp only [Finset.sum_const, nsmul_eq_mul, ct, card] at est
      rw [Finset.sum_range_succ, Finset.sum_union dis]
      have e : (r k M : ℝ)/(M:ℝ) = 3*((r k M : ℝ)*(1/(3*(M:ℝ)))) := by field_simp
      change _ + (r k M : ℝ) / (2:ℝ)^J ≤ _
      have cm : (M:ℝ) = (2:ℝ)^J := by simp [M]
      rw [← cm,e]
      linarith

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1.H2 := by
  intro k hk J
  obtain ⟨A,B,ha,hb,_,_,w⟩ := pack k hk J
  rcases le_total (∑ x ∈ A, (1:ℝ)/x) (∑ x ∈ B, (1:ℝ)/x) with h|h
  · exact ⟨B,hb,by linarith⟩
  · exact ⟨A,ha,by linarith⟩
