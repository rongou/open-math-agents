import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-! A maximal persistent support separates the fixed and escaping cases. -/

-- Source: reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H3.R1.H3.R1.lean
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

private def base : Finset ℕ := {65537,2478250459649,9113387193240421672340993}

private def Packet (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    well S ∧
    cap S ∧
    65537∈S ∧
    K⊆S ∧
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) ∧
    Erdos1052.IsUnitaryPerfect n ∧
    ¬Squarefree (n/2^a) ∧
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) ∧
    (∀ q∈L, q∣n) ∧
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) ∧
    80≤a ∧
    (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 ∧
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) ∧
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) ∧
    a%32=16 ∧
    (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) ∧
    v 65537%512=256 ∧
    (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) ∧
    32 ∣ v P ∧
    32 ∣ v R ∧
    (∀ z∈E, 10^16<z) ∧
    10≤S.card ∧
    (∃ z∈E, 6*z < 10^16*(S.card-3)) ∧
    4∣a ∧
    16∣a ∧
    a%64≠32 ∧
    (∀ z∈S, z=65537 ∨ 40422≤z) ∧
    ¬7933∣n ∧
    ¬16381∣n ∧
    ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) ∧
    4≤S.card ∧
    B⊆W ∧
    W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} ∧
    (4398180729727 ∈ W ∧ 4398113619967 ∉ W) ∧
    (((P^2048+1)/2) ∣ n ∨ ((R^1024+1)/2) ∣ n)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem size_bound {n : ℕ} {S : Finset ℕ} (h : Packet n S) : S.card ≤ 121 := by
  let f (z : ℕ) : ℚ := ((z:ℚ)+1)/((z:ℚ)-2-S.card)
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have ge : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast (h.1 z hz).2
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (pos z hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have mem : 65537 ∈ S := h.2.2.1
  have sub : ({65537} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr mem
  have le : ∏ z ∈ ({65537} : Finset ℕ), f z ≤ 2101/2097 :=
    le_trans (Finset.prod_le_prod_of_subset_of_one_le (f := f) sub
      (fun z hz => le_trans zero_le_one (one z (sub hz))) (fun z hz _ => one z hz)) h.2.1
  rw [Finset.prod_singleton] at le
  have q := (div_le_iff₀ (pos 65537 mem)).mp le
  have lt : (S.card:ℚ) < 122 := by norm_num at q; linarith only [q]
  exact Nat.le_of_lt_succ (by exact_mod_cast lt : S.card < 122)

/-- Unbounded exponents with all the primes of T retained. -/
private def Persistent (T : Finset ℕ) : Prop :=
  ∀ A : ℕ, ∃ (n : ℕ) (S : Finset ℕ), Packet n S ∧ T ⊆ S ∧ A < padicValNat 2 n

private def Escape (T : Finset ℕ) : Prop :=
  ∀ B : ℕ, ∃ (n : ℕ) (S : Finset ℕ), Packet n S ∧ T ⊂ S ∧
    B < padicValNat 2 n ∧ ∀ z ∈ S \ T, B < z

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem mass_limit {T : Finset ℕ} (esc : Escape T) :
    6/(10:ℚ)^16 ≤ ∑ z ∈ T \ base, 1/(z:ℚ) := by
  by_contra! small
  let gap := 6/(10:ℚ)^16 - ∑ z ∈ T \ base, 1/(z:ℚ)
  have gp : 0 < gap := sub_pos.mpr small
  obtain ⟨B, big⟩ := exists_nat_gt (121 / gap)
  have bp : 0 < (B:ℚ) := (by positivity : 0 < 121 / gap).trans big
  obtain ⟨n, S, h, hTS, _, far⟩ := esc B
  let U := (S \ base) \ (T \ base)
  have card : (U.card:ℚ) ≤ 121 := by
    have sub : U ⊆ S := fun _ hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    exact_mod_cast (Finset.card_le_card sub).trans (size_bound h)
  have tail : (∑ z ∈ U, 1/(z:ℚ)) < gap := by
    calc
      _ ≤ ∑ _z ∈ U, 1/(B:ℚ) := by
        apply Finset.sum_le_sum
        intro z hz
        obtain ⟨hzS, hzT⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨zs, zb⟩ := Finset.mem_sdiff.mp hzS
        have gt := far z (Finset.mem_sdiff.mpr ⟨zs, fun zt => hzT (Finset.mem_sdiff.mpr ⟨zt,zb⟩)⟩)
        exact one_div_le_one_div_of_le bp (by exact_mod_cast gt.le)
      _ = (U.card:ℚ) * (1/(B:ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 121 * (1/(B:ℚ)) := mul_le_mul_of_nonneg_right card (by positivity)
      _ < gap := by
        rw [← mul_div_assoc, mul_one, div_lt_iff₀ bp, mul_comm gap]
        exact (div_lt_iff₀ gp).mp big
  have total : 6/(10:ℚ)^16 < ∑ z ∈ S \ base, 1/(z:ℚ) := h.2.2.2.2.1
  have sub : T \ base ⊆ S \ base := Finset.sdiff_subset_sdiff_left base hTS.1
  rw [← Finset.sum_sdiff sub] at total
  exact (not_lt_of_ge total.le) (lt_sub_iff_add_lt.mp tail)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem avoid {T : Finset ℕ} (maximal : ∀ z ∉ T, ¬ Persistent (insert z T))
    (F : Finset ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Packet n S → T ⊆ S →
      A < padicValNat 2 n → ∀ z ∈ S \ T, z ∉ F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ _ _ _ => Finset.notMem_empty _⟩
  | @insert x F _ ih =>
    obtain ⟨A, ha⟩ := ih
    have bound : ∃ C : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Packet n S → T ⊆ S →
        C < padicValNat 2 n → x ∉ S \ T := by
      by_cases xt : x ∈ T
      · exact ⟨0, fun _ _ _ _ _ hx => (Finset.mem_sdiff.mp hx).2 xt⟩
      obtain ⟨C, hc⟩ := not_forall.mp (show ¬ ∀ A : ℕ, ∃ (n : ℕ) (S : Finset ℕ),
        Packet n S ∧ insert x T ⊆ S ∧ A < padicValNat 2 n from maximal x xt)
      exact ⟨C, fun n S h sub large hx =>
        hc ⟨n, S, h, Finset.insert_subset (Finset.mem_sdiff.mp hx).1 sub, large⟩⟩
    obtain ⟨C, hc⟩ := bound
    refine ⟨max A C, ?_⟩
    intro n S h sub large z hz hmem
    rcases Finset.mem_insert.mp hmem with rfl | old
    · exact hc n S h sub ((le_max_right A C).trans_lt large) hz
    · exact ha n S h sub ((le_max_left A C).trans_lt large) z hz old

/-- The bound may depend on the entire fixed square support. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S.card ≤ 121 → ∃ A : ℕ, ∀ n : ℕ, Packet n S → padicValNat 2 n ≤ A

/-- Only a proper core with nonvanishing reciprocal mass needs to be considered. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, base ⊆ T → T.card ≤ 120 →
    6/(10:ℚ)^16 ≤ ∑ z ∈ T \ base, 1/(z:ℚ) → ¬ Escape T


set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro fixed moving
  have uniform : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Packet n S → padicValNat 2 n ≤ A := by
    classical
    by_contra! unbounded
    let sizes := (Finset.range 122).filter fun k => ∃ T : Finset ℕ,
      base ⊆ T ∧ Persistent T ∧ T.card = k
    have start : Persistent base := by
      intro A
      obtain ⟨n, S, h, large⟩ := unbounded A
      exact ⟨n, S, h, h.2.2.2.1, large⟩
    have mem (T : Finset ℕ) (sub : base ⊆ T) (run : Persistent T) : T.card ∈ sizes := by
      obtain ⟨n,S,h,inc,_⟩ := run 0
      have le := (Finset.card_le_card inc).trans (size_bound h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), T, sub, run, rfl⟩
    have nonempty : sizes.Nonempty := ⟨_, mem base (fun _ hx => hx) start⟩
    obtain ⟨_, T, sub, run, eq⟩ := Finset.mem_filter.mp (sizes.max'_mem nonempty)
    have maximal : ∀ z ∉ T, ¬ Persistent (insert z T) := by
      intro z hz extended
      have hi : base ⊆ insert z T := fun _ hx => Finset.mem_insert_of_mem (sub hx)
      have le : (insert z T).card ≤ T.card :=
        (sizes.le_max' _ (mem _ hi extended)).trans eq.ge
      rw [Finset.card_insert_of_notMem hz] at le
      exact Nat.not_succ_le_self _ le
    obtain ⟨n,S,h,inc,_⟩ := run 0
    obtain ⟨A,ha⟩ := fixed T ((Finset.card_le_card inc).trans (size_bound h))
    have esc : Escape T := by
      intro B
      obtain ⟨C,hc⟩ := avoid maximal (Finset.range (B+1))
      obtain ⟨m,U,p,tu,large⟩ := run (max (max A B) C)
      have strict : T ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨tu, ?_⟩
        intro same
        subst U
        exact (not_lt_of_ge (ha m p)) (by omega)
      refine ⟨m,U,p,strict,by omega,?_⟩
      intro z hz
      have out := hc m U p tu (by omega) z hz
      exact lt_of_not_ge (fun le => out (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))
    obtain ⟨m,U,p,tu,_,_⟩ := esc 0
    have lt := (Finset.card_lt_card tu).trans_le (size_bound p)
    exact moving T sub (by omega) (mass_limit esc) esc
  obtain ⟨A, bound⟩ := uniform
  refine ⟨A, ?_⟩
  intro n S
  dsimp only
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34
  exact bound n S ⟨h3, h4, h29, h17, h20, h0, h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h18, h19, h21, h22, h23, h24, h25, h26, h27, h28, h30, h31, h32, h33, h34⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
