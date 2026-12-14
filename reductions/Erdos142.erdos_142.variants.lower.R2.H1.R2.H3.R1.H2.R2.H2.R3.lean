import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2

/-
# A sparse sequence of lengths for Erdős 142

The extremal cardinality of a progression-free set is subadditive by cutting
an interval and translating its right part. It follows that the density
bound at lengths 2^(2^j) controls every intervening length. If m is the last
such length below N, then N ≤ m² and at most N/m + 1 intervals suffice.
These two comparisons account for the factors 16 and 2 in the transfer.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R3

open Filter Real

private theorem size_bound {k N : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Icc 1 N)
    (free : (s : Set ℕ).IsAPOfLengthFree k) :
    s.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro z ⟨t, ht, _, rfl⟩
    exact (Finset.card_le_card ht).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨s, hs, free, rfl⟩

private theorem upper_by_sets {k N v : ℕ}
    (f : ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 N → (s : Set ℕ).IsAPOfLengthFree k → s.card ≤ v) :
    Set.IsAPOfLengthFree.maxCard k N ≤ v := by
  apply csSup_le'
  rintro z ⟨s, hs, free, rfl⟩
  exact f s hs free

private theorem translate_ap {u : Set ℕ} {k : ℕ} (hu : u.IsAPOfLength k) (b : ℕ) :
    ((fun x : ℕ => b+x) '' u).IsAPOfLength k := by
  obtain ⟨a,d,card,mem⟩ := hu
  refine ⟨b+a,d,?_,?_⟩
  · exact (ENat.card_image_of_injective _ _ (fun x y h => Nat.add_left_cancel h)).trans card
  · rw [mem]
    ext x
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨i,hi,Nat.add_assoc _ _ _⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨_,⟨i,hi,rfl⟩,(Nat.add_assoc _ _ _).symm⟩

theorem split (k b c : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (b+c) ≤ 
    Set.IsAPOfLengthFree.maxCard k b + Set.IsAPOfLengthFree.maxCard k c := by
  classical
  apply upper_by_sets
  intro s range free
  let head := s.filter (fun x => x ≤ b)
  let tail := s.filter (fun x => ¬ x ≤ b)
  let rest := tail.image (fun x => x-b)
  have front : head.card ≤ Set.IsAPOfLengthFree.maxCard k b := by
    apply size_bound
    · intro x hx
      have mem := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (range mem.1)).1,mem.2⟩
    · exact fun t ht ap => free t (fun x hx => (Finset.mem_filter.mp (ht hx)).1) ap
  have back : rest.card ≤ Set.IsAPOfLengthFree.maxCard k c := by
    apply size_bound
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨ins,above⟩ := Finset.mem_filter.mp hx
      have lim := (Finset.mem_Icc.mp (range ins)).2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro t ht ap
      apply free ((fun x : ℕ => b+x) '' t) _ (translate_ap ap b)
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (ht hy)
      obtain ⟨ins,above⟩ := Finset.mem_filter.mp hx
      have e : b+y=x := by omega
      change b+y ∈ s
      simpa only [e] using ins
  have card : rest.card=tail.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy eq
    have ax := (Finset.mem_filter.mp hx).2
    have ay := (Finset.mem_filter.mp hy).2
    change x-b=y-b at eq
    omega
  have sum : head.card+tail.card=s.card := Finset.card_filter_add_card_filter_not (s:=s) _
  omega

theorem monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro m n h
  apply upper_by_sets
  intro s hs hf
  apply size_bound _ hf
  intro x hx
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (hs hx)
  exact Finset.mem_Icc.mpr ⟨lo,hi.trans h⟩

theorem blocks (k m q : ℕ) : Set.IsAPOfLengthFree.maxCard k (q*m) ≤ 
    q*Set.IsAPOfLengthFree.maxCard k m := by
  induction q with
  | zero =>
    simp only [Nat.zero_mul]
    apply upper_by_sets
    intro s hs _
    simpa using Finset.card_le_card hs
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (split k _ _).trans (Nat.add_le_add_right ih _)

open Filter Real

theorem cover (k N m : ℕ) (pos : 0 < m) : Set.IsAPOfLengthFree.maxCard k N ≤ 
    (N/m+1)*Set.IsAPOfLengthFree.maxCard k m := by
  have h := Nat.mod_add_div N m
  have r := Nat.mod_lt N pos
  have lim : N ≤ (N/m+1)*m := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (N/m) m]; omega
  exact (monotone k lim).trans (blocks k m (N/m+1))

theorem sparse_transfer (r : ℕ → ℕ → ℕ)
    (covering : ∀ k N m, 0 < m → r k N ≤ (N/m+1)*r k m)
    (sparse : ∀ k : ℕ, 5 ≤ k → ∀ᶠ j : ℕ in atTop,
      let m : ℕ := 2^(2^j : ℕ)
      1024*(r k m : ℝ)*Real.log (m : ℝ)^4 ≤ (m : ℝ)) :
    ∀ k : ℕ, 5 ≤ k → ∀ᶠ N : ℕ in atTop,
      32*(r k N : ℝ)*Real.log (N : ℝ)^4 ≤ (N : ℝ) := by
  intro k hk
  obtain ⟨J,budget⟩ := eventually_atTop.mp (sparse k hk)
  apply eventually_atTop.mpr
  refine ⟨2^(2^J : ℕ),?_⟩
  intro N threshold
  have base : 1 < 2 := by decide
  have one : 1 ≤ 2^J := Nat.one_le_pow _ _ (by decide)
  have lower : 2 ≤ N := (show 2^1 ≤ 2^(2^J : ℕ) from Nat.pow_le_pow_right (by decide) one).trans threshold
  have nz : N ≠ 0 := by omega
  let e := Nat.log 2 N
  let j := Nat.log 2 e
  let m : ℕ := 2^(2^j : ℕ)
  have threshold_e : 2^J ≤ e := (Nat.le_log_iff_pow_le base nz).mpr threshold
  have ez : e ≠ 0 := by omega
  have threshold_j : J ≤ j := (Nat.le_log_iff_pow_le base ez).mpr threshold_e
  have le_exp : 2^j ≤ e := Nat.pow_log_le_self _ ez
  have ge_exp : e < 2^(j+1) := Nat.lt_pow_succ_log_self base e
  have m_le : m ≤ N := (Nat.pow_le_pow_right (by decide) le_exp).trans (Nat.pow_log_le_self 2 nz)
  have N_le : N ≤ m^2 := by
    have bound := Nat.lt_pow_succ_log_self base N
    have upper : 2^(e+1) ≤ 2^(2^(j+1) : ℕ) := Nat.pow_le_pow_right (by decide) ge_exp
    have ident : 2^(2^(j+1) : ℕ)=m^2 := by dsimp [m]; rw [←pow_mul, pow_succ (2:ℕ) j]
    exact bound.le.trans (upper.trans_eq ident)
  have pm : 0 < m := Nat.pow_pos (by decide)
  have mreal : 0 < (m:ℝ) := by exact_mod_cast pm
  have nreal : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lN : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have lM : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have lbound : Real.log (N:ℝ) ≤ 2*Real.log (m:ℝ) := by
    have h := Real.log_le_log nreal (show (N:ℝ) ≤ (m:ℝ)^2 by exact_mod_cast N_le)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have l4 : Real.log (N:ℝ)^4 ≤ 16*Real.log (m:ℝ)^4 := by
    calc
      _ ≤ (2*Real.log (m:ℝ))^4 := pow_le_pow_left₀ lN lbound _
      _ = _ := by ring
  let q := N/m+1
  have qm : q*m ≤ 2*N := by
    have h := Nat.div_mul_le_self N m
    dsimp [q]; rw [Nat.add_mul,Nat.one_mul]; omega
  have rq : (r k N : ℝ) ≤ (q:ℝ)*(r k m:ℝ) := by exact_mod_cast covering k N m pm
  have bj : 1024*(r k m:ℝ)*Real.log (m:ℝ)^4 ≤ (m:ℝ) := budget j threshold_j
  have cmp : 32*(r k N:ℝ)*Real.log (N:ℝ)^4 ≤ 512*(q:ℝ)*(r k m:ℝ)*Real.log (m:ℝ)^4 := by
    calc
      _ ≤ 32*((q:ℝ)*(r k m:ℝ))*(16*Real.log (m:ℝ)^4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left rq (by norm_num)) l4 (by positivity) (by positivity)
      _ = _ := by ring
  have qb := mul_le_mul_of_nonneg_left bj (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have qmn : (q:ℝ)*(m:ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast qm
  linarith

def H1 : Prop := ∀ k N m : ℕ, 0 < m → Erdos142.r k N ≤ (N/m+1)*Erdos142.r k m

def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ∀ᶠ j : ℕ in atTop,
  let m : ℕ := 2^(2^j : ℕ)
  1024*(Erdos142.r k m : ℝ)*Real.log (m : ℝ)^4 ≤ (m : ℝ)

theorem checked_cover : H1 := cover

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2.H2 := sparse_transfer Erdos142.r

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R3
