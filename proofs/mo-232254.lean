import OMAStatements.S_mo_232254
-- Problem: Simple groups with Sylow orders as character degrees (MO 232254)
-- Upstream: statements/mo-232254.lean (declaration OMA.S_mo_232254.main)
-- Credit: @shanyao114

namespace MO232254_A
open Equiv Equiv.Perm Finset Module Representation
noncomputable section
abbrev HasDegree (G : Type) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ (g : G) (v : Fin d → ℂ), v ∈ W → ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤
abbrev HasSylowDegrees (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ Nat.card G →
    HasDegree G (p ^ (Nat.card G).factorization p)
lemma a110 (q : ℕ) (hq : 6 ≤ q) :
    7 * q + 7 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h7 : 7 ≤ 2 ^ k := le_trans (by norm_num) ih
    calc 7 * (k + 1) + 7 = (7 * k + 7) + 7 := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h7
      _ = 2 ^ (k + 1) := by ring
lemma a90 (k : ℕ) (hk : 2 < k)
    (hno : ∀ p : ℕ, Nat.Prime p → k < p → 2 * k - 2 < p) :
    Nat.centralBinom k ≤ (2 * k) * ((2 * k) ^ Nat.sqrt (2 * k) * 4 ^ (2 * k / 3)) := by
  have hk_pos : 0 < k := by omega
  have hk2_pos : 1 ≤ 2 * k := by omega
  let f : ℕ → ℕ := fun p => p ^ (Nat.centralBinom k).factorization p
  have hsplit : Nat.centralBinom k =
      (∏ p ∈ Finset.range (2 * k / 3 + 1), f p) *
      (∏ p ∈ Finset.Ico (2 * k / 3 + 1) (2 * k + 1), f p) := by
    rw [← k.prod_pow_factorization_centralBinom]
    have hle : 2 * k / 3 + 1 ≤ 2 * k + 1 := by omega
    rw [← Finset.prod_range_mul_prod_Ico f hle]
  rw [hsplit, mul_comm (2 * k)]
  apply Nat.mul_le_mul
  · let S := (Finset.range (2 * k / 3 + 1)).filter Nat.Prime
    have hS : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2 * k / 3 + 1), f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom k) h, pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * k))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * k)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * k))).card = Nat.sqrt (2 * k) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right hk2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * k / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        have hp_prime : Nat.Prime p := (Finset.mem_filter.1 h1).2
        refine (Nat.pow_le_pow_right hp_prime.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.1 h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · have hmem : 2 * k - 1 ∈ Finset.Ico (2 * k / 3 + 1) (2 * k + 1) := by
      rw [Finset.mem_Ico]; omega
    have hprod_eq : ∏ p ∈ Finset.Ico (2 * k / 3 + 1) (2 * k + 1), f p = f (2 * k - 1) := by
      refine Finset.prod_eq_single (2 * k - 1) ?_ (fun h => (h hmem).elim)
      intro p hp hne
      rw [Finset.mem_Ico] at hp
      by_cases hpr : Nat.Prime p
      · by_cases hpk : p ≤ k
        · have hlt : 2 * k < 3 * p := by omega
          dsimp only [f]
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hk hpk hlt, pow_zero]
        · have hgt := hno p hpr (by omega)
          have hpeq : p = 2 * k := by omega
          have h2dvd : 2 ∣ p := by rw [hpeq]; exact dvd_mul_right 2 k
          have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd |>.symm
          omega
      · dsimp only [f]
        rw [Nat.factorization_eq_zero_of_not_prime (Nat.centralBinom k) hpr, pow_zero]
    rw [hprod_eq]
    exact Nat.pow_factorization_choose_le (by omega)
lemma a73 (k : ℕ) (hk : 1024 ≤ k) :
    ∃ p : ℕ, Nat.Prime p ∧ k < p ∧ p ≤ 2 * k - 2 := by
  by_contra hno
  push Not at hno
  have hcb := a90 k (by omega) hno
  have hlow : 4 ^ k < k * Nat.centralBinom k :=
    Nat.four_pow_lt_mul_centralBinom k (by omega)
  set m := Nat.sqrt (2 * k)
  have hm45 : 45 ≤ m := by
    rw [Nat.le_sqrt]; omega
  have hm_sq : m ^ 2 ≤ 2 * k := by
    simpa [sq] using Nat.sqrt_le (2 * k)
  have h2k_lt : 2 * k < (m + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (2 * k)
  have hbound : 4 ^ k < (2 * k) ^ (m + 2) * 4 ^ (2 * k / 3) := by
    calc 4 ^ k < k * Nat.centralBinom k := hlow
      _ ≤ (2 * k) * Nat.centralBinom k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * k) * ((2 * k) * ((2 * k) ^ m * 4 ^ (2 * k / 3))) :=
          Nat.mul_le_mul_left _ hcb
      _ = (2 * k) ^ (m + 2) * 4 ^ (2 * k / 3) := by ring
  have hsplit4 : 4 ^ k = 4 ^ (k - 2 * k / 3) * 4 ^ (2 * k / 3) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit4] at hbound
  have hlt : 4 ^ (k - 2 * k / 3) < (2 * k) ^ (m + 2) :=
    Nat.lt_of_mul_lt_mul_right hbound
  have hq : 6 ≤ m / 7 := by omega
  have hm1_le : m + 1 ≤ 2 ^ (m / 7) := by
    calc m + 1 ≤ 7 * (m / 7) + 7 := by omega
      _ ≤ 2 ^ (m / 7) := a110 (m / 7) hq
  have h2k_le : 2 * k ≤ 2 ^ (2 * (m / 7)) := by
    calc 2 * k ≤ (m + 1) ^ 2 := h2k_lt.le
      _ ≤ (2 ^ (m / 7)) ^ 2 := Nat.pow_le_pow_left hm1_le 2
      _ = 2 ^ (2 * (m / 7)) := by rw [← pow_mul, mul_comm]
  have hrhs : (2 * k) ^ (m + 2) ≤ 2 ^ (2 * (m / 7) * (m + 2)) := by
    calc (2 * k) ^ (m + 2) ≤ (2 ^ (2 * (m / 7))) ^ (m + 2) := Nat.pow_le_pow_left h2k_le _
      _ = 2 ^ (2 * (m / 7) * (m + 2)) := by rw [← pow_mul]
  have hlhs : 4 ^ (k - 2 * k / 3) = 2 ^ (2 * (k - 2 * k / 3)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hexp : 2 * (m / 7) * (m + 2) ≤ 2 * (k - 2 * k / 3) := by
    have h6 : m ^ 2 ≤ 6 * (k - 2 * k / 3) := by omega
    have h7m : 7 * (m / 7) ≤ m := by omega
    have hstep1 : 42 * ((m / 7) * (m + 2)) ≤ 6 * m * (m + 2) := by nlinarith
    have hstep2 : 6 * m * (m + 2) ≤ 7 * m ^ 2 := by nlinarith
    have hstep3 : 7 * m ^ 2 ≤ 42 * (k - 2 * k / 3) := by nlinarith
    nlinarith
  have hcontra : (2 * k) ^ (m + 2) ≤ 4 ^ (k - 2 * k / 3) := by
    rw [hlhs]
    exact hrhs.trans (Nat.pow_le_pow_right (by norm_num) hexp)
  omega
lemma a99 (n : ℕ) (hn : 7 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n / 2 < p ∧ p ≤ n - 2 := by
  by_cases hodd : n % 2 = 1
  · obtain ⟨p, hp, hgt, hle⟩ := Nat.bertrand (n / 2) (by omega)
    refine ⟨p, hp, hgt, ?_⟩
    have hne : p ≠ 2 * (n / 2) := by
      intro heq
      have h2dvd : 2 ∣ p := by rw [heq]; exact dvd_mul_right 2 _
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd |>.symm
      omega
    omega
  · set k := n / 2
    have hn2k : n = 2 * k := by omega
    have hk4 : 4 ≤ k := by omega
    suffices ∃ p : ℕ, Nat.Prime p ∧ k < p ∧ p ≤ 2 * k - 2 by
      rcases this with ⟨p, hp, h1, h2⟩
      exact ⟨p, hp, h1, by omega⟩
    by_cases hk : 1024 ≤ k
    · exact a73 k hk
    · by_cases h1 : k < 5
      · exact ⟨5, by norm_num, by omega, by omega⟩
      · by_cases h2 : k < 7
        · exact ⟨7, by norm_num, by omega, by omega⟩
        · by_cases h3 : k < 11
          · exact ⟨11, by norm_num, by omega, by omega⟩
          · by_cases h4 : k < 17
            · exact ⟨17, by norm_num, by omega, by omega⟩
            · by_cases h5 : k < 29
              · exact ⟨29, by norm_num, by omega, by omega⟩
              · by_cases h6 : k < 53
                · exact ⟨53, by norm_num, by omega, by omega⟩
                · by_cases h7 : k < 101
                  · exact ⟨101, by norm_num, by omega, by omega⟩
                  · by_cases h8 : k < 197
                    · exact ⟨197, by norm_num, by omega, by omega⟩
                    · by_cases h9 : k < 389
                      · exact ⟨389, by norm_num, by omega, by omega⟩
                      · by_cases h10 : k < 769
                        · exact ⟨769, by norm_num, by omega, by omega⟩
                        · exact ⟨1523, by norm_num, by omega, by omega⟩
lemma a111 (n : ℕ) (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hidx : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [hidx, mul_comm] at hmul
  simpa [Nat.card_eq_fintype_card, Fintype.card_perm] using hmul
lemma a108 {n p : ℕ} (hp : Nat.Prime p)
    (hpn : p ≤ n) (hn2p : n < 2 * p) :
    n.factorial.factorization p = 1 := by
  induction n, hpn using Nat.le_induction with
  | base =>
    rw [← Nat.mul_factorial_pred hp.ne_zero,
      Nat.factorization_mul hp.ne_zero (Nat.factorial_ne_zero _),
      Finsupp.add_apply, hp.factorization_self]
    have hndvd : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]; omega
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
  | succ m hm ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, ih (by omega)]
    have hndvd : ¬ p ∣ (m + 1) := by
      rintro ⟨c, hc⟩
      have : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
      rcases this with rfl | rfl | hc2 <;> nlinarith
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
lemma a123 {n : ℕ} (hn : 7 ≤ n)
    (h : HasSylowDegrees (alternatingGroup (Fin n))) :
    ∃ p : ℕ, 1 < p ∧ p < n - 1 ∧ HasDegree (alternatingGroup (Fin n)) p := by
  obtain ⟨p, hp, hgt, hle⟩ := a99 n hn
  have hp5 : 5 ≤ p := by
    have : 4 ≤ p := by omega
    have hne4 : p ≠ 4 := by intro heq; rw [heq] at hp; norm_num at hp
    omega
  have hp2 : p ≠ 2 := by omega
  have hcard := a111 n (by omega)
  have hcard_ne : Nat.card (alternatingGroup (Fin n)) ≠ 0 := by
    have := Nat.factorial_ne_zero n
    omega
  have hdvd_fac : p ∣ n.factorial := hp.dvd_factorial.mpr (by omega)
  have hdvd : p ∣ Nat.card (alternatingGroup (Fin n)) := by
    rw [← hcard] at hdvd_fac
    rcases hp.dvd_mul.mp hdvd_fac with h2 | hA
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · exact hA
  have hfac_eq : (Nat.card (alternatingGroup (Fin n))).factorization p = 1 := by
    have h1 : n.factorial.factorization p = 1 :=
      a108 hp (by omega) (by omega)
    rw [← hcard, Nat.factorization_mul (by norm_num) hcard_ne, Finsupp.add_apply] at h1
    have h2 : (2 : ℕ).factorization p = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      intro h2dvd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd
      omega
    omega
  have hdeg := h p hp hdvd
  rw [hfac_eq, pow_one] at hdeg
  exact ⟨p, by omega, by omega, hdeg⟩
lemma a40 {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] {x : M} (hx : x ≠ 0) :
    1 ≤ Module.finrank ℂ M := by
  let f : ℂ →ₗ[ℂ] M := LinearMap.toSpanSingleton ℂ M x
  have hinj : Function.Injective f := by
    intro a b hab
    have h0 : (a - b) • x = 0 := by
      simpa [f, sub_smul] using sub_eq_zero.mpr hab
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact (hx h).elim
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle
lemma a124 {G : Type} [Group G] {d : ℕ}
    (h : HasDegree G d) :
    ∃ ρ : Representation ℂ G (Fin d → ℂ), ρ.IsIrreducible := by
  rcases h with ⟨hd, ρ, hρ⟩
  refine ⟨ρ, ?_⟩
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro heq
    have hv : (Pi.single ⟨0, hd⟩ (1 : ℂ) : Fin d → ℂ) ∈ (⊤ : Subrepresentation ρ) := trivial
    rw [← heq] at hv
    have h0 : (Pi.single ⟨0, hd⟩ (1 : ℂ) : Fin d → ℂ) = 0 := hv
    have h1 : (1 : ℂ) = 0 := by
      have := congrFun h0 ⟨0, hd⟩
      simp at this
    exact one_ne_zero h1
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine ⟨fun W => ?_⟩
  rcases hρ W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) with hbot | htop
  · left; exact Subrepresentation.toSubmodule_injective hbot
  · right; exact Subrepresentation.toSubmodule_injective htop
lemma a65 {G V : Type*} [Group G] [IsSimpleGroup G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hnc : ∃ x y : G, x * y ≠ y * x)
    (ρ : Representation ℂ G V) (h1 : Module.finrank ℂ V = 1) :
    ∀ g : G, ρ g = 1 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
  have hspan : ∀ v : V, ∃ c : ℂ, c • v₀ = v := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp h1
  have hscalar : ∀ g : G, ∃ c : ℂ, ρ g = c • (1 : Module.End ℂ V) := by
    intro g
    obtain ⟨c, hc⟩ := hspan (ρ g v₀)
    refine ⟨c, ?_⟩
    ext v
    obtain ⟨a, rfl⟩ := hspan v
    simp [map_smul, ← hc, smul_smul, mul_comm]
  obtain ⟨x, y, hxy⟩ := hnc
  have hker_ne_bot : MonoidHom.ker ρ ≠ ⊥ := by
    intro hbot
    obtain ⟨cx, hcx⟩ := hscalar x
    obtain ⟨cy, hcy⟩ := hscalar y
    have hcomm : ρ (x * y) = ρ (y * x) := by
      simp only [map_mul, hcx, hcy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, smul_smul, mul_comm cx cy]
    have hmem : x * y * (y * x)⁻¹ ∈ MonoidHom.ker ρ := by
      rw [MonoidHom.mem_ker, map_mul, hcomm, ← map_mul, mul_inv_cancel, map_one]
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hxy (mul_inv_eq_one.mp hmem)
  have hker_top : MonoidHom.ker ρ = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker ρ)).resolve_left hker_ne_bot
  intro g
  have : g ∈ MonoidHom.ker ρ := by rw [hker_top]; trivial
  exact this
lemma a35 {G V : Type*} [Group G] [IsSimpleGroup G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible) (hdim : 1 < Module.finrank ℂ V) :
    Function.Injective ρ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker ρ) with hbot | htop
  · exact hbot
  · exfalso
    have htriv : ∀ g : G, ρ g = 1 := fun g => by
      have : g ∈ MonoidHom.ker ρ := by rw [htop]; trivial
      exact this
    obtain ⟨v₀, hv₀⟩ : ∃ v : V, v ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
    let W : Subrepresentation ρ := {
      toSubmodule := Submodule.span ℂ {v₀}
      apply_mem_toSubmodule := fun g v hv => by rw [htriv g]; simpa using hv }
    rcases hirr.eq_bot_or_eq_top W with hWbot | hWtop
    · have : v₀ ∈ (⊥ : Subrepresentation ρ) := by
        rw [← hWbot]; exact Submodule.subset_span (Set.mem_singleton v₀)
      exact hv₀ this
    · have hle : Module.finrank ℂ V ≤ 1 := by
        have htop' : Submodule.span ℂ {v₀} = ⊤ := congrArg Subrepresentation.toSubmodule hWtop
        have hfr := finrank_span_singleton (K := ℂ) hv₀
        rw [htop', finrank_top] at hfr
        exact hfr.le
      omega
lemma a9 {G V W : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    FiniteDimensional ℂ (IntertwiningMap ρ σ) := by
  let f : IntertwiningMap ρ σ →ₗ[ℂ] (V →ₗ[ℂ] W) := {
    toFun := IntertwiningMap.toLinearMap
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (IntertwiningMap.toLinearMap_injective ρ σ)
lemma a63 {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h1 : Module.finrank ℂ (IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by
  have : FiniteDimensional ℂ (IntertwiningMap ρ ρ) := a9 ρ ρ
  have hntV : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Subsingleton (IntertwiningMap ρ ρ) :=
      ⟨fun f g => IntertwiningMap.ext <| LinearMap.ext fun v => Subsingleton.elim _ _⟩
    have h0 : Module.finrank ℂ (IntertwiningMap ρ ρ) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro heq
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : v ∈ (⊥ : Subrepresentation ρ) := by rw [heq]; trivial
    exact hv this
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun W => ?_⟩
  have hss : IsSemisimpleRepresentation ρ := inferInstance
  obtain ⟨W', hcompl⟩ := hss.exists_isCompl W
  have hcompl_sub : IsCompl W.toSubmodule W'.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
    · rw [codisjoint_iff]
      exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let projLin : V →ₗ[ℂ] V :=
    W.toSubmodule.subtype.comp (Submodule.projectionOnto W.toSubmodule W'.toSubmodule hcompl_sub)
  have hproj_mem : ∀ v : V, projLin v ∈ W.toSubmodule := fun v =>
    (Submodule.projectionOnto W.toSubmodule W'.toSubmodule hcompl_sub v).2
  have hproj_eq_of_mem : ∀ w ∈ W.toSubmodule, projLin w = w := fun w hw => by
    simp only [projLin, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_of_mem_left hcompl_sub hw)
  have hproj_eq_zero_of_mem : ∀ w' ∈ W'.toSubmodule, projLin w' = 0 := fun w' hw' => by
    simp only [projLin, LinearMap.comp_apply, Submodule.coe_subtype]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hcompl_sub ⟨w', hw'⟩)
  let P : IntertwiningMap ρ ρ := {
    toLinearMap := projLin
    isIntertwining' := fun g => LinearMap.ext fun v => by
      have hv : v ∈ W.toSubmodule ⊔ W'.toSubmodule := by rw [hcompl_sub.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨w, hw, w', hw', rfl⟩
      simp only [LinearMap.comp_apply, map_add, hproj_eq_of_mem w hw,
        hproj_eq_zero_of_mem w' hw', add_zero, map_zero,
        hproj_eq_of_mem (ρ g w) (W.apply_mem_toSubmodule g hw),
        hproj_eq_zero_of_mem (ρ g w') (W'.apply_mem_toSubmodule g hw')] }
  have hid_ne : IntertwiningMap.id ρ ≠ 0 := by
    intro h0
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have := congrArg (fun f : IntertwiningMap ρ ρ => f v) h0
    exact hv this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (IntertwiningMap.id ρ) hid_ne).mp h1 P
  have hPsq : P.comp P = P := IntertwiningMap.ext <| LinearMap.ext fun v =>
    hproj_eq_of_mem (projLin v) (hproj_mem v)
  have hc2 : c * c = c := by
    have hcomp : (c • IntertwiningMap.id ρ).comp (c • IntertwiningMap.id ρ) =
        c • IntertwiningMap.id ρ := by rw [hc, hPsq]
    have hdiff : (c * c - c) • IntertwiningMap.id ρ = 0 := by
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      have hv := congrArg (fun f : IntertwiningMap ρ ρ => f v) hcomp
      change c • (c • v) = c • v at hv
      rw [smul_smul] at hv
      change (c * c - c) • v = 0
      rw [sub_smul, sub_eq_zero]
      exact hv
    rcases smul_eq_zero.mp hdiff with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact (hid_ne h0).elim
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with rfl | h
    · left; rfl
    · right; exact sub_eq_zero.mp h
  rcases hc01 with rfl | rfl
  · left
    apply Subrepresentation.toSubmodule_injective
    ext w
    change w ∈ W.toSubmodule ↔ w = 0
    refine ⟨fun hw => ?_, fun h0 => h0 ▸ W.toSubmodule.zero_mem⟩
    have h0 := congrArg (fun f : IntertwiningMap ρ ρ => f w) hc
    change (0 : ℂ) • w = projLin w at h0
    rw [zero_smul, hproj_eq_of_mem w hw] at h0
    exact h0.symm
  · right
    apply Subrepresentation.toSubmodule_injective
    ext v
    change v ∈ W.toSubmodule ↔ True
    rw [iff_true]
    have h1v := congrArg (fun f : IntertwiningMap ρ ρ => f v) hc
    change (1 : ℂ) • v = projLin v at h1v
    rw [one_smul] at h1v
    rw [h1v]
    exact hproj_mem v
lemma a61 {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hnt : ∃ g : G, ρ g ≠ 1) :
    ∃ U : Subrepresentation ρ, U.toRepresentation.IsIrreducible ∧
      ∃ g : G, U.toRepresentation g ≠ 1 := by
  suffices h : ∀ d : ℕ, ∀ W : Subrepresentation ρ,
      Module.finrank ℂ W.toSubmodule = d →
      (∃ g : G, W.toRepresentation g ≠ 1) →
      ∃ U : Subrepresentation ρ, U ≤ W ∧ U.toRepresentation.IsIrreducible ∧
        ∃ g : G, U.toRepresentation g ≠ 1 by
    have htop_nt : ∃ g : G, (⊤ : Subrepresentation ρ).toRepresentation g ≠ 1 := by
      obtain ⟨g, hg⟩ := hnt
      refine ⟨g, fun h1 => hg (LinearMap.ext fun v => ?_)⟩
      have := congrArg (fun f => (f ⟨v, trivial⟩ : V)) h1
      simpa [Subrepresentation.toRepresentation] using this
    obtain ⟨U, _, hirr, hUnt⟩ :=
      h (Module.finrank ℂ (⊤ : Subrepresentation ρ).toSubmodule) ⊤ rfl htop_nt
    exact ⟨U, hirr, hUnt⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hWd hWnt
    by_cases hirr : W.toRepresentation.IsIrreducible
    · exact ⟨W, le_rfl, hirr, hWnt⟩
    · have hW_nontriv : Nontrivial W.toSubmodule := by
        obtain ⟨g, hg⟩ := hWnt
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hg (LinearMap.ext fun x => Subsingleton.elim _ _)
      have hbot_ne_top : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := by
        intro heq
        obtain ⟨x, hx⟩ := exists_ne (0 : W.toSubmodule)
        have : x ∈ (⊥ : Subrepresentation W.toRepresentation) := by rw [heq]; trivial
        exact hx this
      have : Nontrivial (Subrepresentation W.toRepresentation) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
      have hex : ∃ S : Subrepresentation W.toRepresentation, S ≠ ⊥ ∧ S ≠ ⊤ := by
        by_contra hall
        push Not at hall
        exact hirr ⟨fun S => by by_cases hS : S = ⊥; exact Or.inl hS; exact Or.inr (hall S hS)⟩
      obtain ⟨S₁, hS₁_bot, hS₁_top⟩ := hex
      have hss : IsSemisimpleRepresentation W.toRepresentation := inferInstance
      obtain ⟨S₂, hcompl⟩ := hss.exists_isCompl S₁
      have hS₂_bot : S₂ ≠ ⊥ := by
        intro h0
        apply hS₁_top
        rw [← hcompl.sup_eq_top, h0, sup_bot_eq]
      let liftSub : Subrepresentation W.toRepresentation → Subrepresentation ρ := fun S => {
        toSubmodule := S.toSubmodule.map W.toSubmodule.subtype
        apply_mem_toSubmodule := fun g v hv => by
          rcases Submodule.mem_map.mp hv with ⟨w, hw, rfl⟩
          exact Submodule.mem_map.mpr ⟨W.toRepresentation g w, S.apply_mem_toSubmodule g hw, rfl⟩ }
      let U₁ := liftSub S₁
      let U₂ := liftSub S₂
      have hU₁_le : U₁ ≤ W := fun v hv => by
        rcases Submodule.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hU₂_le : U₂ ≤ W := fun v hv => by
        rcases Submodule.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hfr_lift : ∀ S : Subrepresentation W.toRepresentation,
          Module.finrank ℂ (liftSub S).toSubmodule = Module.finrank ℂ S.toSubmodule := fun S =>
        Submodule.finrank_map_subtype_eq W.toSubmodule S.toSubmodule
      have hcompl_sub : IsCompl S₁.toSubmodule S₂.toSubmodule := by
        constructor
        · rw [disjoint_iff]; exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
        · rw [codisjoint_iff]; exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
      have hfr_sum : Module.finrank ℂ S₁.toSubmodule + Module.finrank ℂ S₂.toSubmodule = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq S₁.toSubmodule S₂.toSubmodule
        rw [hcompl_sub.sup_eq_top, hcompl_sub.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
        omega
      have hfr1_pos : 0 < Module.finrank ℂ S₁.toSubmodule := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        by_contra h0
        push Not at h0
        apply hS₁_bot
        apply Subrepresentation.toSubmodule_injective
        ext x
        change x ∈ S₁.toSubmodule ↔ x = 0
        exact ⟨fun hx => congrArg Subtype.val (h0 ⟨x, hx⟩), fun h => h ▸ S₁.toSubmodule.zero_mem⟩
      have hfr2_pos : 0 < Module.finrank ℂ S₂.toSubmodule := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        by_contra h0
        push Not at h0
        apply hS₂_bot
        apply Subrepresentation.toSubmodule_injective
        ext x
        change x ∈ S₂.toSubmodule ↔ x = 0
        exact ⟨fun hx => congrArg Subtype.val (h0 ⟨x, hx⟩), fun h => h ▸ S₂.toSubmodule.zero_mem⟩
      have hnt_either : (∃ g : G, U₁.toRepresentation g ≠ 1) ∨
          (∃ g : G, U₂.toRepresentation g ≠ 1) := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h1, h2⟩
        obtain ⟨g, hg⟩ := hWnt
        apply hg
        apply LinearMap.ext
        intro w
        have hw : w ∈ S₁.toSubmodule ⊔ S₂.toSubmodule := by rw [hcompl_sub.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have hgw₁ : ρ g w₁.1 = w₁.1 := by
          have hw₁' : w₁.1 ∈ U₁.toSubmodule := Submodule.mem_map.mpr ⟨w₁, hw₁, rfl⟩
          exact congrArg (fun f => (f ⟨w₁.1, hw₁'⟩ : V)) (h1 g)
        have hgw₂ : ρ g w₂.1 = w₂.1 := by
          have hw₂' : w₂.1 ∈ U₂.toSubmodule := Submodule.mem_map.mpr ⟨w₂, hw₂, rfl⟩
          exact congrArg (fun f => (f ⟨w₂.1, hw₂'⟩ : V)) (h2 g)
        apply Subtype.ext
        change ρ g (w₁.1 + w₂.1) = w₁.1 + w₂.1
        rw [map_add, hgw₁, hgw₂]
      rcases hnt_either with hU₁_nt | hU₂_nt
      · obtain ⟨U, hUle, hUirr, hUnt⟩ := ih (Module.finrank ℂ U₁.toSubmodule)
          (by rw [hfr_lift]; omega) U₁ rfl hU₁_nt
        exact ⟨U, hUle.trans hU₁_le, hUirr, hUnt⟩
      · obtain ⟨U, hUle, hUirr, hUnt⟩ := ih (Module.finrank ℂ U₂.toSubmodule)
          (by rw [hfr_lift]; omega) U₂ rfl hU₂_nt
        exact ⟨U, hUle.trans hU₂_le, hUirr, hUnt⟩
def a26 {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (W : Subrepresentation ρ) :
    IntertwiningMap W.toRepresentation ρ where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' _ := LinearMap.ext fun _ => rfl
lemma a74 {G V : Type*} [Monoid G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ G V} {r : ℕ}
    (W : Fin r → Subrepresentation ρ)
    (π : ∀ i : Fin r, IntertwiningMap ρ (W i).toRepresentation)
    (hπ_self : ∀ i v, π i (a26 (W i) v) = v)
    (hπ_ne : ∀ i j, i ≠ j → ∀ v, π i (a26 (W j) v) = 0) :
    ∑ i : Fin r, ∑ j : Fin r,
      Module.finrank ℂ (IntertwiningMap (W i).toRepresentation (W j).toRepresentation) ≤
      Module.finrank ℂ (IntertwiningMap ρ ρ) := by
  have : FiniteDimensional ℂ (IntertwiningMap ρ ρ) := a9 ρ ρ
  have : ∀ i j : Fin r,
      FiniteDimensional ℂ (IntertwiningMap (W i).toRepresentation (W j).toRepresentation) :=
    fun i j => a9 _ _
  let Φ : (∀ i j : Fin r, IntertwiningMap (W i).toRepresentation (W j).toRepresentation) →ₗ[ℂ]
      IntertwiningMap ρ ρ := {
    toFun := fun T => ∑ i : Fin r, ∑ j : Fin r, (a26 (W j)).comp ((T i j).comp (π i))
    map_add' := fun T₁ T₂ => IntertwiningMap.ext <| LinearMap.ext fun v => by
      simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.add_toLinearMap,
        LinearMap.add_apply, IntertwiningMap.sum_apply, IntertwiningMap.comp_apply,
        Pi.add_apply, IntertwiningMap.coe_add, map_add, Finset.sum_add_distrib]
    map_smul' := fun c T => IntertwiningMap.ext <| LinearMap.ext fun v => by
      simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.sum_apply,
        IntertwiningMap.comp_apply, RingHom.id_apply]
      change (∑ i : Fin r, ∑ j : Fin r, (a26 (W j)) (c • T i j (π i v))) =
        c • ((∑ i : Fin r, ∑ j : Fin r, (a26 (W j)).comp ((T i j).comp (π i))) v)
      simp only [IntertwiningMap.sum_apply, IntertwiningMap.comp_apply, map_smul, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    intro T₁ T₂ hEq
    have hdiff : Φ (T₁ - T₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hzero : T₁ - T₂ = 0 := by
      funext i₀ j₀
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro v
      have h0 := congrArg (fun f : IntertwiningMap ρ ρ => π j₀ (f (a26 (W i₀) v))) hdiff
      simp only [IntertwiningMap.coe_zero, Pi.zero_apply, map_zero] at h0
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, IntertwiningMap.sum_apply, map_sum,
        IntertwiningMap.comp_apply] at h0
      have hinner : ∀ i : Fin r,
          ∑ j : Fin r, π j₀ (a26 (W j) ((T₁ - T₂) i j (π i (a26 (W i₀) v)))) =
          if i = i₀ then (T₁ - T₂) i₀ j₀ v else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          rw [if_pos rfl, hπ_self]
          rw [Finset.sum_eq_single j₀]
          · rw [hπ_self]
          · intro j _ hne; rw [hπ_ne j₀ j (Ne.symm hne)]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        · rw [if_neg hi, hπ_ne i i₀ hi]
          simp [map_zero]
      simp_rw [hinner] at h0
      simpa using h0
    exact sub_eq_zero.mp hzero
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi_fintype] at hle
  simp_rw [Module.finrank_pi_fintype] at hle
  exact hle
def a20 (G : Type*) [Group G] (S : Type*) [MulAction G S] :
    Representation ℂ G (S → ℂ) where
  toFun g := {
    toFun := fun f s => f (g⁻¹ • s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' g₁ g₂ := LinearMap.ext fun _ => funext fun _ => by simp [mul_smul]
lemma a146 {G S : Type*} [Group G] [MulAction G S]
    (g : G) (f : S → ℂ) (s : S) :
    a20 G S g f s = f (g⁻¹ • s) := rfl
lemma a158 {G S : Type*} [Group G] [DecidableEq S] [MulAction G S]
    (g : G) (s : S) :
    a20 G S g (Pi.single s (1 : ℂ)) = Pi.single (g • s) (1 : ℂ) := by
  ext t
  simp only [a146, Pi.single_apply]
  by_cases h : g⁻¹ • t = s
  · rw [if_pos h, if_pos (by rw [← h, smul_inv_smul])]
  · rw [if_neg h, if_neg (by intro heq; apply h; rw [heq, inv_smul_smul])]
lemma a97 {G S κ : Type*} [Group G]
    [Fintype S] [DecidableEq S] [MulAction G S] [Fintype κ]
    (orb : S × S → κ)
    (horb : ∀ p q : S × S, orb p = orb q → ∃ g : G, g • p.1 = q.1 ∧ g • p.2 = q.2) :
    Module.finrank ℂ (IntertwiningMap (a20 G S) (a20 G S)) ≤ Fintype.card κ := by
  have : FiniteDimensional ℂ (IntertwiningMap (a20 G S) (a20 G S)) :=
    a9 _ _
  classical
  let mat : IntertwiningMap (a20 G S) (a20 G S) → S × S → ℂ :=
    fun T p => T (Pi.single p.2 1) p.1
  have hmat_inv : ∀ (T : IntertwiningMap (a20 G S) (a20 G S)) (g : G) (p : S × S),
      mat T (g • p.1, g • p.2) = mat T p := by
    intro T g p
    dsimp only [mat]
    rw [← a158 g p.2, T.isIntertwining, a146, inv_smul_smul]
  let ev : IntertwiningMap (a20 G S) (a20 G S) →ₗ[ℂ] (κ → ℂ) := {
    toFun := fun T k => if h : ∃ p : S × S, orb p = k then mat T (Classical.choose h) else 0
    map_add' := fun T₁ T₂ => funext fun k => by
      by_cases h : ∃ p : S × S, orb p = k
      · simp only [Pi.add_apply, dif_pos h, mat, IntertwiningMap.coe_add]
      · simp only [Pi.add_apply, dif_neg h, add_zero]
    map_smul' := fun c T => funext fun k => by
      by_cases h : ∃ p : S × S, orb p = k
      · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos h, mat, smul_eq_mul]
        rfl
      · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg h, smul_zero] }
  have hev_inj : Function.Injective ev := by
    intro T₁ T₂ hEq
    have hdiff : ev (T₁ - T₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hzero : T₁ - T₂ = 0 := by
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro f
      funext s
      have hmat0 : ∀ p : S × S, mat (T₁ - T₂) p = 0 := by
        rintro ⟨a, b⟩
        have hex : ∃ q : S × S, orb q = orb (a, b) := ⟨(a, b), rfl⟩
        have h0 := congrFun hdiff (orb (a, b))
        simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex, Pi.zero_apply] at h0
        obtain ⟨g, hg1, hg2⟩ := horb (Classical.choose hex) (a, b) (Classical.choose_spec hex)
        have hinv := hmat_inv (T₁ - T₂) g (Classical.choose hex)
        rw [hg1, hg2] at hinv
        rw [hinv, h0]
      have hf : f = ∑ t : S, f t • Pi.single t (1 : ℂ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf]
      simp only [IntertwiningMap.toLinearMap_apply, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      have := hmat0 (s, t)
      simp only [mat] at this
      rw [this, mul_zero]
    exact sub_eq_zero.mp hzero
  have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
  simpa using hle
def a149 {k n : ℕ} (hkn : k ≤ n) : Fin k ≃ {i : Fin n // i.val < k} where
  toFun i := ⟨Fin.castLE hkn i, i.2⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
def a71 {k n : ℕ} (hkn : k ≤ n) : Perm (Fin k) →* Perm (Fin n) where
  toFun σ := Perm.ofSubtype (Equiv.permCongr (a149 hkn) σ)
  map_one' := by
    rw [← map_one (Perm.ofSubtype (p := fun i : Fin n => i.val < k))]
    congr 1
  map_mul' σ τ := by
    rw [← map_mul (Perm.ofSubtype (p := fun i : Fin n => i.val < k))]
    congr 1
lemma a138 {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (a71 hkn) := fun _ _ h =>
  (Equiv.permCongr (a149 hkn)).injective (Perm.ofSubtype_injective h)
lemma a137 {k n : ℕ} (hkn : k ≤ n) (σ : Perm (Fin k)) :
    Equiv.Perm.sign (a71 hkn σ) = Equiv.Perm.sign σ := by
  simp [a71, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
lemma a120 {k n : ℕ} (hkn : k ≤ n) (σ : Perm (Fin k))
    (i : Fin n) (hi : i.val < k) :
    a71 hkn σ i = Fin.castLE hkn (σ ⟨i.val, hi⟩) := by
  simp [a71, Perm.ofSubtype_apply_of_mem, a149, hi]
lemma a118 {k n : ℕ} (hkn : k ≤ n) (σ : Perm (Fin k))
    (i : Fin n) (hi : k ≤ i.val) :
    a71 hkn σ i = i := by
  have hnot : ¬ i.val < k := not_lt.mpr hi
  simp [a71, Perm.ofSubtype_apply_of_not_mem, hnot]
def a8 {k n : ℕ} (hkn : k ≤ n) :
    alternatingGroup (Fin k) →* alternatingGroup (Fin n) where
  toFun g := ⟨a71 hkn g.1, by
    rw [mem_alternatingGroup, a137, ← mem_alternatingGroup]
    exact g.2⟩
  map_one' := Subtype.ext (map_one (a71 hkn))
  map_mul' g₁ g₂ := Subtype.ext (map_mul (a71 hkn) g₁.1 g₂.1)
lemma a75 {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (a8 hkn) := by
  intro g₁ g₂ h
  apply Subtype.ext
  exact a138 hkn (congrArg Subtype.val h)
lemma a56 {k n : ℕ} (hkn : k ≤ n) (g : alternatingGroup (Fin k))
    (i : Fin n) (hi : i.val < k) :
    (a8 hkn g : Perm (Fin n)) i = Fin.castLE hkn (g.1 ⟨i.val, hi⟩) :=
  a120 hkn g.1 i hi
lemma a13 {k n : ℕ} (hkn : k ≤ n) (g : alternatingGroup (Fin k))
    (i : Fin n) (hi : k ≤ i.val) :
    (a8 hkn g : Perm (Fin n)) i = i :=
  a118 hkn g.1 i hi
lemma a47 {k n : ℕ} (hkn : k ≤ n) (g : alternatingGroup (Fin n)) :
    g ∈ (a8 hkn).range ↔ ∀ i : Fin n, k ≤ i.val → (g : Perm (Fin n)) i = i := by
  constructor
  · rintro ⟨h, rfl⟩ i hi
    exact a13 hkn h i hi
  · intro hfix
    have hlt_mem : ∀ i : Fin n, i.val < k → ((g : Perm (Fin n)) i).val < k := by
      intro i hi
      by_contra hge
      have hge' : k ≤ ((g : Perm (Fin n)) i).val := not_lt.mp hge
      have heq := hfix ((g : Perm (Fin n)) i) hge'
      have hgi : (g : Perm (Fin n)) i = i := g.1.injective heq
      omega
    have hlt_inv : ∀ i : Fin n, i.val < k → ((g : Perm (Fin n))⁻¹ i).val < k := by
      intro i hi
      by_contra hge
      have hge' : k ≤ ((g : Perm (Fin n))⁻¹ i).val := not_lt.mp hge
      have heq := hfix ((g : Perm (Fin n))⁻¹ i) hge'
      have hinv : (g : Perm (Fin n)) ((g : Perm (Fin n))⁻¹ i) = i :=
        Equiv.apply_symm_apply g.1 i
      rw [hinv] at heq
      omega
    let σ : Perm (Fin k) := {
      toFun := fun i => ⟨((g : Perm (Fin n)) (Fin.castLE hkn i)).val, hlt_mem _ i.2⟩
      invFun := fun i => ⟨((g : Perm (Fin n))⁻¹ (Fin.castLE hkn i)).val, hlt_inv _ i.2⟩
      left_inv := fun i => by ext; simp
      right_inv := fun i => by ext; simp }
    have hperm : a71 hkn σ = g.1 := by
      ext i
      by_cases hi : i.val < k
      · rw [a120 hkn σ i hi]
        rfl
      · rw [a118 hkn σ i (not_lt.mp hi), hfix i (not_lt.mp hi)]
    have hsign : σ ∈ alternatingGroup (Fin k) := by
      rw [mem_alternatingGroup, ← a137 hkn σ, hperm, ← mem_alternatingGroup]
      exact g.2
    exact ⟨⟨σ, hsign⟩, Subtype.ext hperm⟩
lemma a157 {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (a8 hbc).comp (a8 hab) = a8 (hab.trans hbc) := by
  apply MonoidHom.ext; intro g
  apply Subtype.ext; apply Equiv.ext; intro i
  change (a8 hbc (a8 hab g) : Perm (Fin c)) i =
    (a8 (hab.trans hbc) g : Perm (Fin c)) i
  by_cases ha : i.val < a
  · have hb : i.val < b := lt_of_lt_of_le ha hab
    rw [a56 hbc _ i hb, a56 hab _ ⟨i.val, hb⟩ ha,
      a56 (hab.trans hbc) _ i ha]
    rfl
  · by_cases hb : i.val < b
    · rw [a56 hbc _ i hb, a13 hab _ ⟨i.val, hb⟩ (not_lt.mp ha),
        a13 (hab.trans hbc) _ i (not_lt.mp ha)]
      rfl
    · rw [a13 hbc _ i (not_lt.mp hb),
        a13 (hab.trans hbc) _ i (not_lt.mp ha)]
lemma a66 {n k : ℕ} (hk : k ≤ n - 2)
    (x y : Fin k ↪ Fin n) :
    ∃ g : alternatingGroup (Fin n), ∀ i : Fin k, g • x i = y i := by
  have hmt : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n)
      (Nat.card (Fin n) - 2) :=
    alternatingGroup.isMultiplyPretransitive (Fin n)
  rw [Nat.card_fin] at hmt
  have : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) k :=
    MulAction.isMultiplyPretransitive_of_le hk (by rw [Nat.card_fin]; omega)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin n)) x y
  exact ⟨g, fun i => Function.Embedding.ext_iff.mp hg i⟩
lemma a125 {n : ℕ} (hn : 3 ≤ n) (i₁ i₂ : Fin n) :
    ∃ g : alternatingGroup (Fin n), g • i₁ = i₂ := by
  let x : Fin 1 ↪ Fin n := ⟨fun _ => i₁, fun a b _ => Subsingleton.elim a b⟩
  let y : Fin 1 ↪ Fin n := ⟨fun _ => i₂, fun a b _ => Subsingleton.elim a b⟩
  obtain ⟨g, hg⟩ := a66 (by omega) x y
  exact ⟨g, hg 0⟩
lemma a82 {n : ℕ} (hn : 4 ≤ n)
    (i₁ j₁ i₂ j₂ : Fin n) (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∃ g : alternatingGroup (Fin n), g • i₁ = i₂ ∧ g • j₁ = j₂ := by
  let x : Fin 2 ↪ Fin n := ⟨![i₁, j₁], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [h₁.symm]⟩
  let y : Fin 2 ↪ Fin n := ⟨![i₂, j₂], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [h₂.symm]⟩
  obtain ⟨g, hg⟩ := a66 (by omega) x y
  exact ⟨g, hg 0, hg 1⟩
lemma a59 {n : ℕ} (hn : 5 ≤ n)
    (a₁ b₁ c₁ a₂ b₂ c₂ : Fin n)
    (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (hbc₂ : b₂ ≠ c₂) :
    ∃ g : alternatingGroup (Fin n), g • a₁ = a₂ ∧ g • b₁ = b₂ ∧ g • c₁ = c₂ := by
  let x : Fin 3 ↪ Fin n := ⟨![a₁, b₁, c₁], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [hab₁.symm, hac₁.symm, hbc₁.symm]⟩
  let y : Fin 3 ↪ Fin n := ⟨![a₂, b₂, c₂], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [hab₂.symm, hac₂.symm, hbc₂.symm]⟩
  obtain ⟨g, hg⟩ := a66 (by omega) x y
  exact ⟨g, hg 0, hg 1, hg 2⟩
lemma a142 {n : ℕ} (hn : 6 ≤ n)
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Fin n)
    (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (had₁ : a₁ ≠ d₁)
    (hbc₁ : b₁ ≠ c₁) (hbd₁ : b₁ ≠ d₁) (hcd₁ : c₁ ≠ d₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (had₂ : a₂ ≠ d₂)
    (hbc₂ : b₂ ≠ c₂) (hbd₂ : b₂ ≠ d₂) (hcd₂ : c₂ ≠ d₂) :
    ∃ g : alternatingGroup (Fin n),
      g • a₁ = a₂ ∧ g • b₁ = b₂ ∧ g • c₁ = c₂ ∧ g • d₁ = d₂ := by
  let x : Fin 4 ↪ Fin n := ⟨![a₁, b₁, c₁, d₁], fun i j hij => by
    fin_cases i <;> fin_cases j <;>
      simp_all [hab₁.symm, hac₁.symm, had₁.symm, hbc₁.symm, hbd₁.symm, hcd₁.symm]⟩
  let y : Fin 4 ↪ Fin n := ⟨![a₂, b₂, c₂, d₂], fun i j hij => by
    fin_cases i <;> fin_cases j <;>
      simp_all [hab₂.symm, hac₂.symm, had₂.symm, hbc₂.symm, hbd₂.symm, hcd₂.symm]⟩
  obtain ⟨g, hg⟩ := a66 (by omega) x y
  exact ⟨g, hg 0, hg 1, hg 2, hg 3⟩
def a57 (m : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin m)) (Fin m)) where
  toSubmodule := {
    carrier := {f : Fin m → ℂ | ∀ i j : Fin m, f i = f j}
    add_mem' := fun hf hg i j => by simp [hf i j, hg i j]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hf i j => by simp [hf i j] }
  apply_mem_toSubmodule g _ hf i j := hf (g⁻¹ • i) (g⁻¹ • j)
def a6 (m : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin m)) (Fin m)) where
  toSubmodule := {
    carrier := {f : Fin m → ℂ | ∑ i : Fin m, f i = 0}
    add_mem' := fun {f g} hf hg => by
      change ∑ i : Fin m, f i = 0 at hf
      change ∑ i : Fin m, g i = 0 at hg
      change ∑ i : Fin m, (f i + g i) = 0
      rw [Finset.sum_add_distrib, hf, hg, add_zero]
    zero_mem' := by change ∑ _ : Fin m, (0 : ℂ) = 0; simp
    smul_mem' := fun c {f} hf => by
      change ∑ i : Fin m, f i = 0 at hf
      change ∑ i : Fin m, c * f i = 0
      rw [← Finset.mul_sum, hf, mul_zero] }
  apply_mem_toSubmodule g f hf := by
    change ∑ i : Fin m, f i = 0 at hf
    change ∑ i : Fin m, f (g⁻¹ • i) = 0
    have heq := Equiv.sum_comp (MulAction.toPerm g⁻¹) f
    simpa [MulAction.toPerm_apply] using heq.trans hf
lemma a55 {m : ℕ} (hm : 0 < m) :
    Module.finrank ℂ (a6 m).toSubmodule = m - 1 := by
  let s : (Fin m → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∑ i : Fin m, f i
    map_add' := fun f g => Finset.sum_add_distrib
    map_smul' := fun c f => by simp [Finset.mul_sum] }
  have hker : LinearMap.ker s = (a6 m).toSubmodule := by
    ext f; rfl
  have hsurj : Function.Surjective s := fun c =>
    ⟨Pi.single ⟨0, hm⟩ c, by simp [s]⟩
  have hrange : LinearMap.range s = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hnull := LinearMap.finrank_range_add_finrank_ker s
  rw [hrange, finrank_top, Module.finrank_self, hker, Module.finrank_fin_fun] at hnull
  omega
lemma a117 {m : ℕ} (hm : 4 ≤ m) :
    (a6 m).toRepresentation.IsIrreducible := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W : Fin 2 → Subrepresentation (a20 (alternatingGroup (Fin m)) (Fin m)) := fun k =>
    match k with
    | ⟨0, _⟩ => a57 m
    | ⟨1, _⟩ => a6 m
  let π₀ : IntertwiningMap (a20 (alternatingGroup (Fin m)) (Fin m))
      (a57 m).toRepresentation := {
    toLinearMap := {
      toFun := fun f => ⟨fun _ => (∑ i : Fin m, f i) / (m : ℂ), fun _ _ => rfl⟩
      map_add' := fun f g => Subtype.ext <| funext fun _ => by
        simp [Finset.sum_add_distrib, add_div]
      map_smul' := fun c f => Subtype.ext <| funext fun _ => by
        simp [← Finset.mul_sum, mul_div_assoc] }
    isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext <| funext fun _ => by
      change (∑ j : Fin m, f (g⁻¹ • j)) / (m : ℂ) = (∑ j : Fin m, f j) / (m : ℂ)
      have heq := Equiv.sum_comp (MulAction.toPerm g⁻¹) f
      simpa [MulAction.toPerm_apply] using congrArg (· / (m : ℂ)) heq }
  let π₁ : IntertwiningMap (a20 (alternatingGroup (Fin m)) (Fin m))
      (a6 m).toRepresentation := {
    toLinearMap := {
      toFun := fun f => ⟨fun i => f i - (∑ j : Fin m, f j) / (m : ℂ), by
        change ∑ i : Fin m, (f i - (∑ j : Fin m, f j) / (m : ℂ)) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hm_ne, sub_self]⟩
      map_add' := fun f g => Subtype.ext <| funext fun i => by
        change f i + g i - (∑ j : Fin m, (f j + g j)) / (m : ℂ) =
          (f i - (∑ j : Fin m, f j) / (m : ℂ)) + (g i - (∑ j : Fin m, g j) / (m : ℂ))
        rw [Finset.sum_add_distrib, add_div]; ring
      map_smul' := fun c f => Subtype.ext <| funext fun i => by
        change c * f i - (∑ j : Fin m, c * f j) / (m : ℂ) =
          c * (f i - (∑ j : Fin m, f j) / (m : ℂ))
        rw [← Finset.mul_sum, mul_div_assoc]; ring }
    isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext <| funext fun i => by
      change f (g⁻¹ • i) - (∑ j : Fin m, f (g⁻¹ • j)) / (m : ℂ) =
        f (g⁻¹ • i) - (∑ j : Fin m, f j) / (m : ℂ)
      have heq := Equiv.sum_comp (MulAction.toPerm g⁻¹) f
      simpa [MulAction.toPerm_apply] using congrArg (fun x => f (g⁻¹ • i) - x / (m : ℂ)) heq }
  let π : ∀ k : Fin 2, IntertwiningMap (a20 (alternatingGroup (Fin m)) (Fin m))
      (W k).toRepresentation := fun k =>
    match k with
    | ⟨0, _⟩ => π₀
    | ⟨1, _⟩ => π₁
  have hπ_self : ∀ k v, π k (a26 (W k) v) = v := by
    rintro ⟨k, hk⟩ v
    match k with
    | 0 =>
      apply Subtype.ext; funext i
      change (∑ j : Fin m, v.1 j) / (m : ℂ) = v.1 i
      have hsum : ∑ j : Fin m, v.1 j = (m : ℂ) * v.1 i := by
        calc ∑ j : Fin m, v.1 j = ∑ _ : Fin m, v.1 i :=
              Finset.sum_congr rfl fun j _ => v.2 j i
          _ = (m : ℂ) * v.1 i := by simp
      rw [hsum, mul_div_cancel_left₀ _ hm_ne]
    | 1 =>
      apply Subtype.ext; funext i
      change v.1 i - (∑ j : Fin m, v.1 j) / (m : ℂ) = v.1 i
      have hv0 : ∑ j : Fin m, v.1 j = 0 := v.2
      rw [hv0, zero_div, sub_zero]
    | k + 2 => omega
  have hπ_ne : ∀ i j, i ≠ j → ∀ v, π i (a26 (W j) v) = 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij v
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 =>
      apply Subtype.ext; funext a
      change (∑ b : Fin m, v.1 b) / (m : ℂ) = 0
      have hv0 : ∑ b : Fin m, v.1 b = 0 := v.2
      rw [hv0, zero_div]
    | 1, 0 =>
      apply Subtype.ext; funext a
      change v.1 a - (∑ b : Fin m, v.1 b) / (m : ℂ) = 0
      have hsum : ∑ b : Fin m, v.1 b = (m : ℂ) * v.1 a := by
        calc ∑ b : Fin m, v.1 b = ∑ _ : Fin m, v.1 a :=
              Finset.sum_congr rfl fun b _ => v.2 b a
          _ = (m : ℂ) * v.1 a := by simp
      rw [hsum, mul_div_cancel_left₀ _ hm_ne, sub_self]
    | 1, 1 => exact (hij rfl).elim
    | i + 2, _ => omega
    | _, j + 2 => omega
  have hlow := a74 W π hπ_self hπ_ne
  have hup : Module.finrank ℂ (IntertwiningMap (a20 (alternatingGroup (Fin m)) (Fin m))
      (a20 (alternatingGroup (Fin m)) (Fin m))) ≤ 2 := by
    have h2 := a97 (G := alternatingGroup (Fin m)) (S := Fin m)
      (fun p : Fin m × Fin m => decide (p.1 = p.2)) (fun p q hpq => by
        by_cases hp : p.1 = p.2
        · have hq : q.1 = q.2 := by simpa [hp] using hpq.symm
          obtain ⟨g, hg⟩ := a125 (by omega) p.1 q.1
          exact ⟨g, hg, by rw [← hp, ← hq, hg]⟩
        · have hq : q.1 ≠ q.2 := by simpa [hp] using hpq.symm
          exact a82 hm p.1 p.2 q.1 q.2 hp hq)
    simpa using h2
  have hpos0 : 1 ≤ Module.finrank ℂ
      (IntertwiningMap (a57 m).toRepresentation (a57 m).toRepresentation) := by
    have : FiniteDimensional ℂ
        (IntertwiningMap (a57 m).toRepresentation (a57 m).toRepresentation) :=
      a9 _ _
    refine a40 (x := IntertwiningMap.id (a57 m).toRepresentation) fun h0 => ?_
    have hc : (⟨fun _ => (1 : ℂ), fun _ _ => rfl⟩ : (a57 m).toSubmodule) = 0 := by
      have h' := congrArg (fun f : IntertwiningMap _ _ => f ⟨fun _ => 1, fun _ _ => rfl⟩) h0
      exact h'
    have h10 : (1 : ℂ) = 0 := congrFun (congrArg Subtype.val hc) ⟨0, by omega⟩
    exact one_ne_zero h10
  have hpos1 : 1 ≤ Module.finrank ℂ
      (IntertwiningMap (a6 m).toRepresentation (a6 m).toRepresentation) := by
    have : FiniteDimensional ℂ
        (IntertwiningMap (a6 m).toRepresentation (a6 m).toRepresentation) :=
      a9 _ _
    obtain ⟨v, hv⟩ : ∃ v : (a6 m).toSubmodule, v ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
        (by rw [a55 (by omega)]; omega)
    exact a40 (x := IntertwiningMap.id (a6 m).toRepresentation) fun h0 =>
      hv (congrArg (fun f : IntertwiningMap _ _ => f v) h0)
  rw [Fin.sum_univ_two] at hlow
  simp only [Fin.sum_univ_two] at hlow
  change (Module.finrank ℂ
      (IntertwiningMap (a57 m).toRepresentation (a57 m).toRepresentation) +
    Module.finrank ℂ
      (IntertwiningMap (a57 m).toRepresentation (a6 m).toRepresentation)) +
    (Module.finrank ℂ
      (IntertwiningMap (a6 m).toRepresentation (a57 m).toRepresentation) +
    Module.finrank ℂ
      (IntertwiningMap (a6 m).toRepresentation (a6 m).toRepresentation)) ≤ _ at hlow
  have heq1 : Module.finrank ℂ
      (IntertwiningMap (a6 m).toRepresentation (a6 m).toRepresentation) = 1 := by
    omega
  exact a63 _ heq1
def a34 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (H : Subgroup G) : Submodule ℂ V where
  carrier := {v : V | ∀ h ∈ H, ρ h v = v}
  add_mem' := fun hv hw h hh => by simp [hv h hh, hw h hh]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := fun c _ hv h hh => by simp [hv h hh]
lemma a102 {m : ℕ} (hm : 4 ≤ m)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (σ : Representation ℂ (alternatingGroup (Fin m)) W)
    (hfix : 2 ≤ Module.finrank ℂ (a34 σ (a8 (Nat.sub_le m 1)).range))
    (hdim : Module.finrank ℂ W < 2 * (m - 1)) :
    ∃ w : W, w ≠ 0 ∧ ∀ g : alternatingGroup (Fin m), σ g w = w := by
  by_contra hno
  push Not at hno
  have htriv_fix : ∀ w : W, (∀ g : alternatingGroup (Fin m), σ g w = w) → w = 0 := by
    intro w hw
    by_contra hne
    obtain ⟨g, hg⟩ := hno w hne
    exact hg (hw g)
  set H₁ := (a8 (Nat.sub_le m 1)).range
  let last : Fin m := ⟨m - 1, by omega⟩
  have hH₁_mem : ∀ g : alternatingGroup (Fin m), g ∈ H₁ ↔ g • last = last := by
    intro g
    rw [a47]
    constructor
    · intro h; exact h last le_rfl
    · intro h i hi
      have heq : i = last := Fin.ext (by change i.val = m - 1; omega)
      rw [heq]; exact h
  choose g_el hg_el using fun i : Fin m => a125 (by omega) last i
  have hrel : ∀ (g : alternatingGroup (Fin m)) (i : Fin m) (w : a34 σ H₁),
      σ g (σ (g_el i) w.1) = σ (g_el (g • i)) w.1 := by
    intro g i w
    have hmem : (g_el (g • i))⁻¹ * (g * g_el i) ∈ H₁ := by
      rw [hH₁_mem, mul_smul, mul_smul, hg_el i, inv_smul_eq_iff, hg_el (g • i)]
    have hw := w.2 _ hmem
    have h1 := congrArg (σ (g_el (g • i))) hw
    have h2 : σ (g_el (g • i)) (σ ((g_el (g • i))⁻¹ * (g * g_el i)) w.1) =
        σ g (σ (g_el i) w.1) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, Module.End.mul_apply]
    exact h2.symm.trans h1
  let Φ : a34 σ H₁ →ₗ[ℂ]
      IntertwiningMap (a20 (alternatingGroup (Fin m)) (Fin m)) σ := {
    toFun := fun w => {
      toLinearMap := {
        toFun := fun f => ∑ i : Fin m, f i • σ (g_el i) w.1
        map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [smul_smul, Finset.smul_sum] }
      isIntertwining' := fun g => LinearMap.ext fun f => by
        change ∑ i : Fin m, f (g⁻¹ • i) • σ (g_el i) w.1 =
          σ g (∑ i : Fin m, f i • σ (g_el i) w.1)
        rw [map_sum]
        simp_rw [map_smul, hrel g _ w]
        have heq := Equiv.sum_comp (MulAction.toPerm g)
          (fun i => f (g⁻¹ • i) • σ (g_el i) w.1)
        rw [← heq]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [MulAction.toPerm_apply, inv_smul_smul] }
    map_add' := fun w₁ w₂ => IntertwiningMap.ext <| LinearMap.ext fun f => by
      change ∑ i : Fin m, f i • σ (g_el i) (w₁.1 + w₂.1) =
        (∑ i : Fin m, f i • σ (g_el i) w₁.1) + (∑ i : Fin m, f i • σ (g_el i) w₂.1)
      simp [map_add, smul_add, Finset.sum_add_distrib]
    map_smul' := fun c w => IntertwiningMap.ext <| LinearMap.ext fun f => by
      change ∑ i : Fin m, f i • σ (g_el i) (c • w.1) =
        c • (∑ i : Fin m, f i • σ (g_el i) w.1)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_comm] }
  let ιU := a26 (a6 m)
  let Ψ : a34 σ H₁ →ₗ[ℂ]
      IntertwiningMap (a6 m).toRepresentation σ := {
    toFun := fun w => (Φ w).comp ιU
    map_add' := fun w₁ w₂ => IntertwiningMap.ext <| LinearMap.ext fun u => by
      change (Φ (w₁ + w₂)) (ιU u) = (Φ w₁) (ιU u) + (Φ w₂) (ιU u)
      rw [map_add]; rfl
    map_smul' := fun c w => IntertwiningMap.ext <| LinearMap.ext fun u => by
      change (Φ (c • w)) (ιU u) = c • (Φ w) (ιU u)
      rw [map_smul]; rfl }
  have hΨ_inj : Function.Injective Ψ := by
    intro w₁ w₂ hEq
    have hdiff : Ψ (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    set w := w₁ - w₂
    have hconst : Φ w (fun _ => 1) = 0 := by
      apply htriv_fix
      intro g
      have hcomm := IntertwiningMap.isIntertwining _ _ (Φ w) g (fun _ => 1)
      have h1 : a20 (alternatingGroup (Fin m)) (Fin m) g (fun _ => 1) = (fun _ => 1) := rfl
      rw [h1] at hcomm
      exact hcomm.symm
    have hΦ_zero : Φ w = 0 := IntertwiningMap.ext <| LinearMap.ext fun f => by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      set c := (∑ i : Fin m, f i) / (m : ℂ)
      let u : (a6 m).toSubmodule := ⟨fun i => f i - c, by
        change ∑ i : Fin m, (f i - c) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hm_ne, sub_self]⟩
      have hf : f = c • (fun _ => (1 : ℂ)) + u.1 := by
        ext i; simp [u]
      change (Φ w) f = 0
      rw [hf, map_add, map_smul, hconst, smul_zero, zero_add]
      exact congrArg (fun F : IntertwiningMap _ _ => F u) hdiff
    have heval := congrArg (fun F : IntertwiningMap _ _ => F (Pi.single last 1)) hΦ_zero
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, IntertwiningMap.coe_mk,
      IntertwiningMap.coe_zero, Pi.zero_apply] at heval
    have hsingle : (∑ i : Fin m, (Pi.single last (1 : ℂ) : Fin m → ℂ) i • σ (g_el i) w.1) =
        σ (g_el last) w.1 := by
      rw [Finset.sum_eq_single last]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ last)).elim
    rw [hsingle] at heval
    have hglast : g_el last ∈ H₁ := (hH₁_mem _).mpr (hg_el last)
    rw [w.2 _ hglast] at heval
    exact sub_eq_zero.mp (Subtype.ext heval)
  have : FiniteDimensional ℂ (IntertwiningMap (a6 m).toRepresentation σ) :=
    a9 _ _
  have hfin2 : 2 ≤ Module.finrank ℂ (IntertwiningMap (a6 m).toRepresentation σ) :=
    hfix.trans (LinearMap.finrank_le_finrank_of_injective hΨ_inj)
  have hirr : (a6 m).toRepresentation.IsIrreducible := a117 hm
  obtain ⟨F₁, hF₁⟩ : ∃ F : IntertwiningMap (a6 m).toRepresentation σ, F ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
  have hnot_span : ∃ F₂ : IntertwiningMap (a6 m).toRepresentation σ,
      F₂ ∉ Submodule.span ℂ {F₁} := by
    by_contra hall
    push Not at hall
    have htop : Submodule.span ℂ {F₁} = ⊤ := eq_top_iff.mpr fun F _ => hall F
    have hle : Module.finrank ℂ (IntertwiningMap (a6 m).toRepresentation σ) ≤ 1 := by
      have := finrank_span_singleton (K := ℂ) hF₁
      rw [htop, finrank_top] at this
      exact this.le
    omega
  obtain ⟨F₂, hF₂_not⟩ := hnot_span
  have hF₂ : F₂ ≠ 0 := fun h0 => hF₂_not (h0 ▸ Submodule.zero_mem _)
  have hF₁_inj : Function.Injective F₁ :=
    (Representation.IsIrreducible.injective_or_eq_zero F₁).resolve_right hF₁
  have hF₂_inj : Function.Injective F₂ :=
    (Representation.IsIrreducible.injective_or_eq_zero F₂).resolve_right hF₂
  let K : Subrepresentation (a6 m).toRepresentation := {
    toSubmodule := (LinearMap.range F₂.toLinearMap).comap F₁.toLinearMap
    apply_mem_toSubmodule := fun g u hu => by
      rcases hu with ⟨v, hv⟩
      refine ⟨(a6 m).toRepresentation g v, ?_⟩
      change F₂ ((a6 m).toRepresentation g v) =
        F₁ ((a6 m).toRepresentation g u)
      rw [F₂.isIntertwining, F₁.isIntertwining]
      exact congrArg (σ g) hv }
  rcases hirr.eq_bot_or_eq_top K with hKbot | hKtop
  · have hinf : LinearMap.range F₁.toLinearMap ⊓ LinearMap.range F₂.toLinearMap = ⊥ := by
      ext y
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      refine ⟨fun ⟨⟨u₁, hu₁⟩, hu₂⟩ => ?_, fun h => h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
      have hu₁K : u₁ ∈ K := by
        change F₁.toLinearMap u₁ ∈ LinearMap.range F₂.toLinearMap
        rw [hu₁]; exact hu₂
      rw [hKbot] at hu₁K
      have hu₁0 : u₁ = 0 := hu₁K
      rw [← hu₁, hu₁0, map_zero]
    have hfr1 : Module.finrank ℂ (LinearMap.range F₁.toLinearMap) = m - 1 := by
      rw [LinearMap.finrank_range_of_inj hF₁_inj, a55 (by omega)]
    have hfr2 : Module.finrank ℂ (LinearMap.range F₂.toLinearMap) = m - 1 := by
      rw [LinearMap.finrank_range_of_inj hF₂_inj, a55 (by omega)]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range F₁.toLinearMap) (LinearMap.range F₂.toLinearMap)
    rw [hinf, finrank_bot, add_zero, hfr1, hfr2] at hsup
    have hle := Submodule.finrank_le (LinearMap.range F₁.toLinearMap ⊔ LinearMap.range F₂.toLinearMap)
    omega
  · have hle_range : ∀ u : (a6 m).toSubmodule, ∃ v, F₂ v = F₁ u := by
      intro u
      have : u ∈ K := by rw [hKtop]; trivial
      exact this
    choose E_fun hE_fun using hle_range
    let E : IntertwiningMap (a6 m).toRepresentation (a6 m).toRepresentation := {
      toLinearMap := {
        toFun := E_fun
        map_add' := fun u₁ u₂ => hF₂_inj (by rw [map_add, hE_fun, hE_fun, hE_fun, map_add])
        map_smul' := fun c u => hF₂_inj (by simp [map_smul, hE_fun]) }
      isIntertwining' := fun g => LinearMap.ext fun u => hF₂_inj <| by
        change F₂ (E_fun ((a6 m).toRepresentation g u)) =
          F₂ ((a6 m).toRepresentation g (E_fun u))
        rw [hE_fun, F₂.isIntertwining, hE_fun, F₁.isIntertwining] }
    have hbij := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (k := ℂ) (ρ := (a6 m).toRepresentation)
    obtain ⟨c, hc⟩ := hbij.surjective E
    have hE_eq : E = c • IntertwiningMap.id _ := by
      rw [← hc]
      apply IntertwiningMap.ext; apply LinearMap.ext; intro u
      simp [Algebra.algebraMap_eq_smul_one]
    have hF1_eq : F₁ = c • F₂ := IntertwiningMap.ext <| LinearMap.ext fun u => by
      have hFu := (hE_fun u).symm
      change F₁ u = F₂ (E u) at hFu
      rw [hE_eq] at hFu
      change F₁ u = c • F₂ u
      rw [hFu]
      exact map_smul F₂ c u
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_smul] at hF1_eq; exact hF₁ hF1_eq
    apply hF₂_not
    rw [Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [hF1_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
structure PairNe (n : ℕ) where
  fst : Fin n
  snd : Fin n
  ne : fst ≠ snd
  deriving DecidableEq
lemma PairNe.ext {n : ℕ} {p q : PairNe n} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p; cases q; cases h1; cases h2; rfl
def a164 (n : ℕ) : PairNe n ≃ {p : Fin n × Fin n // p.1 ≠ p.2} where
  toFun p := ⟨(p.fst, p.snd), p.ne⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance instFintypePairNe (n : ℕ) : Fintype (PairNe n) :=
  Fintype.ofEquiv _ (a164 n).symm
instance instMulActionAltPairNe (n : ℕ) :
    MulAction (alternatingGroup (Fin n)) (PairNe n) where
  smul g p := ⟨g • p.fst, g • p.snd, fun h => p.ne ((MulAction.toPerm g).injective h)⟩
  one_smul _ := PairNe.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := PairNe.ext (mul_smul _ _ _) (mul_smul _ _ _)
def a62 {n : ℕ} : PairNe n ≃ PairNe n where
  toFun p := ⟨p.snd, p.fst, p.ne.symm⟩
  invFun p := ⟨p.snd, p.fst, p.ne.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma a152 (n : ℕ) : Fintype.card (PairNe n) = n * (n - 1) := by
  let e : PairNe n ≃ Σ i : Fin n, {j : Fin n // j ≠ i} := {
    toFun := fun p => ⟨p.fst, ⟨p.snd, p.ne.symm⟩⟩
    invFun := fun s => ⟨s.1, s.2.1, s.2.2.symm⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ i : Fin n, Fintype.card {j : Fin n // j ≠ i} = n - 1 := fun i => by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp [hfib]
lemma a121 (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) := by
  let e : PairNe n ≃ {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} := {
    toFun := fun p =>
      if h : p.fst < p.snd then Sum.inl ⟨(p.fst, p.snd), h⟩
      else Sum.inr ⟨(p.snd, p.fst), lt_of_le_of_ne (not_lt.mp h) p.ne.symm⟩
    invFun := Sum.elim (fun q => ⟨q.1.1, q.1.2, ne_of_lt q.2⟩)
      (fun q => ⟨q.1.2, q.1.1, ne_of_gt q.2⟩)
    left_inv := fun p => by
      by_cases h : p.fst < p.snd
      · simp [h]
      · simp [h]
    right_inv := fun s => by
      rcases s with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
      · simp [hij]
      · simp [not_lt.mpr hij.le] }
  have hc := Fintype.card_congr e
  rw [a152, Fintype.card_sum, ← two_mul] at hc
  exact hc.symm
def a103 {n : ℕ} (pq : PairNe n × PairNe n) : Fin 7 :=
  let p := pq.1
  let q := pq.2
  if p.fst = q.fst ∧ p.snd = q.snd then 0
  else if p.fst = q.snd ∧ p.snd = q.fst then 1
  else if p.fst = q.fst then 2
  else if p.snd = q.snd then 3
  else if p.fst = q.snd then 4
  else if p.snd = q.fst then 5
  else 6
lemma a116 {n : ℕ} (hn : 6 ≤ n) :
    Module.finrank ℂ (IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a20 (alternatingGroup (Fin n)) (PairNe n))) ≤ 7 := by
  have horb_aux : ∀ (p q p' q' : PairNe n), a103 (p, q) = a103 (p', q') →
      ∃ g : alternatingGroup (Fin n), g • p = p' ∧ g • q = q' := by
    intro p q p' q' horb
    have hp := p.ne; have hq := q.ne; have hp' := p'.ne; have hq' := q'.ne
    have hspec : ∀ (u v : PairNe n),
        (a103 (u, v) = 0 → u.fst = v.fst ∧ u.snd = v.snd) ∧
        (a103 (u, v) = 1 → u.fst = v.snd ∧ u.snd = v.fst) ∧
        (a103 (u, v) = 2 → u.fst = v.fst ∧ u.snd ≠ v.snd) ∧
        (a103 (u, v) = 3 → u.snd = v.snd ∧ u.fst ≠ v.fst) ∧
        (a103 (u, v) = 4 → u.fst = v.snd ∧ u.snd ≠ v.fst) ∧
        (a103 (u, v) = 5 → u.snd = v.fst ∧ u.fst ≠ v.snd) ∧
        (a103 (u, v) = 6 → u.fst ≠ v.fst ∧ u.snd ≠ v.snd ∧ u.fst ≠ v.snd ∧ u.snd ≠ v.fst) := by
      intro u v
      dsimp only [a103]
      split_ifs with c0 c1 c2 c3 c4 c5
      · refine ⟨fun _ => c0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd h (by decide)
      · refine ⟨?_, fun _ => c1, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact absurd h (by decide)
      · refine ⟨?_, ?_, fun _ => ⟨c2, fun heq => c0 ⟨c2, heq⟩⟩, ?_, ?_, ?_, ?_⟩ <;>
          intro h <;> exact absurd h (by decide)
      · refine ⟨?_, ?_, ?_, fun _ => ⟨c3, fun heq => c0 ⟨heq, c3⟩⟩, ?_, ?_, ?_⟩ <;>
          intro h <;> exact absurd h (by decide)
      · refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨c4, fun heq => c1 ⟨c4, heq⟩⟩, ?_, ?_⟩ <;>
          intro h <;> exact absurd h (by decide)
      · refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ⟨c5, fun heq => c1 ⟨heq, c5⟩⟩, ?_⟩ <;>
          intro h <;> exact absurd h (by decide)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨c2, c3, c4, c5⟩⟩ <;>
          intro h <;> exact absurd h (by decide)
    generalize hk : a103 (p, q) = k
    have hk' : a103 (p', q') = k := horb.symm.trans hk
    fin_cases k
    · obtain ⟨h1, h2⟩ := (hspec p q).1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').1 hk'
      obtain ⟨g, hg1, hg2⟩ := a82 (by omega) p.fst p.snd p'.fst p'.snd hp hp'
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext (by change g • q.fst = q'.fst; rw [← h1, ← h1', hg1])
          (by change g • q.snd = q'.snd; rw [← h2, ← h2', hg2])⟩
    · obtain ⟨h1, h2⟩ := (hspec p q).2.1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').2.1 hk'
      obtain ⟨g, hg1, hg2⟩ := a82 (by omega) p.fst p.snd p'.fst p'.snd hp hp'
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext (by change g • q.fst = q'.fst; rw [← h2, ← h2', hg2])
          (by change g • q.snd = q'.snd; rw [← h1, ← h1', hg1])⟩
    · obtain ⟨h1, h2⟩ := (hspec p q).2.2.1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').2.2.1 hk'
      obtain ⟨g, hg1, hg2, hg3⟩ := a59 (by omega)
        p.fst p.snd q.snd p'.fst p'.snd q'.snd hp (by rw [h1]; exact hq) h2
        hp' (by rw [h1']; exact hq') h2'
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext (by change g • q.fst = q'.fst; rw [← h1, ← h1', hg1]) hg3⟩
    · obtain ⟨h1, h2⟩ := (hspec p q).2.2.2.1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').2.2.2.1 hk'
      obtain ⟨g, hg1, hg2, hg3⟩ := a59 (by omega)
        p.fst p.snd q.fst p'.fst p'.snd q'.fst hp h2 (by rw [h1]; exact hq.symm)
        hp' h2' (by rw [h1']; exact hq'.symm)
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext hg3 (by change g • q.snd = q'.snd; rw [← h1, ← h1', hg2])⟩
    · obtain ⟨h1, h2⟩ := (hspec p q).2.2.2.2.1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').2.2.2.2.1 hk'
      obtain ⟨g, hg1, hg2, hg3⟩ := a59 (by omega)
        p.fst p.snd q.fst p'.fst p'.snd q'.fst hp (by rw [h1]; exact hq.symm) h2
        hp' (by rw [h1']; exact hq'.symm) h2'
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext hg3 (by change g • q.snd = q'.snd; rw [← h1, ← h1', hg1])⟩
    · obtain ⟨h1, h2⟩ := (hspec p q).2.2.2.2.2.1 hk
      obtain ⟨h1', h2'⟩ := (hspec p' q').2.2.2.2.2.1 hk'
      obtain ⟨g, hg1, hg2, hg3⟩ := a59 (by omega)
        p.fst p.snd q.snd p'.fst p'.snd q'.snd hp h2 (by rw [h1]; exact hq)
        hp' h2' (by rw [h1']; exact hq')
      exact ⟨g, PairNe.ext hg1 hg2,
        PairNe.ext (by change g • q.fst = q'.fst; rw [← h1, ← h1', hg2]) hg3⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (hspec p q).2.2.2.2.2.2 hk
      obtain ⟨h1', h2', h3', h4'⟩ := (hspec p' q').2.2.2.2.2.2 hk'
      obtain ⟨g, hg1, hg2, hg3, hg4⟩ := a142 hn
        p.fst p.snd q.fst q.snd p'.fst p'.snd q'.fst q'.snd
        hp h1 h3 h4 h2 hq hp' h1' h3' h4' h2' hq'
      exact ⟨g, PairNe.ext hg1 hg2, PairNe.ext hg3 hg4⟩
  have h7 := a97 (G := alternatingGroup (Fin n)) (S := PairNe n) a103
    (fun ⟨p, q⟩ ⟨p', q'⟩ horb => horb_aux p q p' q' horb)
  simpa using h7
def a5 {n : ℕ} (f : PairNe n → ℂ) (i : Fin n) : ℂ :=
  ∑ j : Fin n, if h : i ≠ j then f ⟨i, j, h⟩ else 0
def a24 {n : ℕ} (f : PairNe n → ℂ) : ℂ :=
  ∑ p : PairNe n, f p
lemma a79 {n : ℕ} (f g : PairNe n → ℂ) (i : Fin n) :
    a5 (f + g) i = a5 f i + a5 g i := by
  simp only [a5, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
lemma a147 {n : ℕ} (f g : PairNe n → ℂ) (i : Fin n) :
    a5 (f - g) i = a5 f i - a5 g i := by
  simp only [a5, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
lemma a67 {n : ℕ} (c : ℂ) (f : PairNe n → ℂ) (i : Fin n) :
    a5 (c • f) i = c * a5 f i := by
  simp only [a5, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
lemma a148 {n : ℕ} (f g : PairNe n → ℂ) :
    a24 (f + g) = a24 f + a24 g :=
  Finset.sum_add_distrib
lemma a155 {n : ℕ} (c : ℂ) (f : PairNe n → ℂ) :
    a24 (c • f) = c * a24 f := by
  simp [a24, Finset.mul_sum]
lemma a50 {n : ℕ} (f : PairNe n → ℂ) :
    ∑ i : Fin n, a5 f i = a24 f := by
  unfold a5 a24
  rw [← Fintype.sum_prod_type']
  have hfilt : ∑ q : Fin n × Fin n, (if h : q.1 ≠ q.2 then f ⟨q.1, q.2, h⟩ else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2),
        if h : q.1 ≠ q.2 then f ⟨q.1, q.2, h⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ => (p.fst, p.snd)) ?_ ?_ ?_ ?_
  · intro p _; simp [p.ne]
  · intro p₁ _ p₂ _ h; exact PairNe.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨⟨q.1, q.2, hq⟩, Finset.mem_univ _, rfl⟩
  · intro p _; simp [p.ne]
lemma a44 {n : ℕ} (g : alternatingGroup (Fin n))
    (f : PairNe n → ℂ) (i : Fin n) :
    a5 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) i = a5 f (g⁻¹ • i) := by
  unfold a5
  rw [← Equiv.sum_comp (MulAction.toPerm g)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiff : (i ≠ g • j) ↔ (g⁻¹ • i ≠ j) := by
    constructor <;> intro h heq <;> apply h
    · rw [← heq, smul_inv_smul]
    · rw [heq, inv_smul_smul]
  simp only [MulAction.toPerm_apply]
  by_cases h : g⁻¹ • i ≠ j
  · have h' : i ≠ g • j := hiff.mpr h
    rw [dif_pos h', dif_pos h]
    change f (g⁻¹ • ⟨i, g • j, h'⟩) = f ⟨g⁻¹ • i, j, h⟩
    congr 1
    exact PairNe.ext rfl (inv_smul_smul g j)
  · have h' : ¬ i ≠ g • j := fun hc => h (hiff.mp hc)
    rw [dif_neg h', dif_neg h]
lemma a139 {n : ℕ} (g : alternatingGroup (Fin n)) (f : PairNe n → ℂ) :
    a24 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) = a24 f := by
  unfold a24
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) f
lemma a88 {n : ℕ} {f : PairNe n → ℂ} (hf : ∀ p, f (a62 p) = -f p) :
    a24 f = 0 := by
  have h1 : a24 f = ∑ p : PairNe n, f (a62 p) := (Equiv.sum_comp a62 f).symm
  have h2 : ∑ p : PairNe n, f (a62 p) = -a24 f := by
    simp only [hf, Finset.sum_neg_distrib, a24]
  have h3 : a24 f = -a24 f := h1.trans h2
  linear_combination h3 / 2
lemma a151 {n : ℕ} (_hn : 1 ≤ n) (c : ℂ) (i : Fin n) :
    a5 (fun _ : PairNe n => c) i = ((n - 1 : ℕ) : ℂ) * c := by
  unfold a5
  have hsplit : ∑ j : Fin n, (if _ : i ≠ j then c else 0) =
      ∑ j ∈ Finset.univ.erase i, c := by
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [ne_comm]
  rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
lemma a163 {n : ℕ} (c : ℂ) :
    a24 (fun _ : PairNe n => c) = ((n * (n - 1) : ℕ) : ℂ) * c := by
  simp [a24, a152]
lemma a23 {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℂ}
    (ha : ∑ j : Fin n, a j = 0) (i : Fin n) :
    a5 (fun p => a p.fst + a p.snd) i = ((n - 2 : ℕ) : ℂ) * a i := by
  unfold a5
  have h1 : ∑ j : Fin n, (if _ : i ≠ j then a i + a j else 0) =
      ∑ j ∈ Finset.univ.erase i, (a i + a j) := by
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [ne_comm]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.erase i, a j = -a i := by
    have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    exact eq_neg_of_add_eq_zero_right (hadd.trans ha)
  rw [h2]
  have hcast : ((n - 1 : ℕ) : ℂ) - 1 = ((n - 2 : ℕ) : ℂ) := by
    have : (n - 2) + 1 = n - 1 := by omega
    rw [← this]; push_cast; ring
  linear_combination (a i) * hcast
lemma a30 {n : ℕ} {a : Fin n → ℂ}
    (ha : ∑ j : Fin n, a j = 0) (i : Fin n) :
    a5 (fun p => a p.fst - a p.snd) i = (n : ℂ) * a i := by
  unfold a5
  have h1 : ∑ j : Fin n, (if _ : i ≠ j then a i - a j else 0) =
      ∑ j ∈ Finset.univ.erase i, (a i - a j) := by
    simp only [dite_eq_ite]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp [ne_comm]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.erase i, a j = -a i := by
    have hadd := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    exact eq_neg_of_add_eq_zero_right (hadd.trans ha)
  rw [h2]
  have hn1 : 1 ≤ n := Fin.pos i
  have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
    have : (n - 1) + 1 = n := by omega
    rw [← this]; push_cast; ring
  linear_combination (a i) * hcast
def a15 {n : ℕ} (f : PairNe n → ℂ) : PairNe n → ℂ :=
  fun p => (f p + f (a62 p)) / 2
def a7 {n : ℕ} (f : PairNe n → ℂ) : PairNe n → ℂ :=
  fun p => (f p - f (a62 p)) / 2
lemma a161 {n : ℕ} (f : PairNe n → ℂ) (p : PairNe n) :
    a15 f (a62 p) = a15 f p := by
  rcases p with ⟨i, j, hij⟩
  simp [a15, a62]; ring
lemma a105 {n : ℕ} (f : PairNe n → ℂ) (p : PairNe n) :
    a7 f (a62 p) = -a7 f p := by
  rcases p with ⟨i, j, hij⟩
  simp [a7, a62]; ring
lemma a113 {n : ℕ} (f : PairNe n → ℂ) (p : PairNe n) :
    a15 f p + a7 f p = f p := by
  simp [a15, a7]; ring
lemma a140 {n : ℕ} (f : PairNe n → ℂ) :
    a24 (a15 f) = a24 f := by
  have h : a24 f = a24 (a15 f) + a24 (a7 f) := by
    rw [← a148]
    exact Finset.sum_congr rfl fun p _ => (a113 f p).symm
  rw [a88 (a105 f), add_zero] at h
  exact h.symm
lemma a135 {n : ℕ} (g : alternatingGroup (Fin n)) (f : PairNe n → ℂ) :
    a15 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) =
      a20 (alternatingGroup (Fin n)) (PairNe n) g (a15 f) := by
  funext p; rfl
lemma a133 {n : ℕ} (g : alternatingGroup (Fin n)) (f : PairNe n → ℂ) :
    a7 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) =
      a20 (alternatingGroup (Fin n)) (PairNe n) g (a7 f) := by
  funext p; rfl
def a46 (n : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n)) where
  toSubmodule := {
    carrier := {f : PairNe n → ℂ | ∀ p q : PairNe n, f p = f q}
    add_mem' := fun hf hg p q => by simp [hf p q, hg p q]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hf p q => by simp [hf p q] }
  apply_mem_toSubmodule g _ hf p q := hf (g⁻¹ • p) (g⁻¹ • q)
def a19 (n : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n)) where
  toSubmodule := {
    carrier := {f : PairNe n → ℂ | ∃ a : Fin n → ℂ, (∑ i : Fin n, a i = 0) ∧
      ∀ p : PairNe n, f p = a p.fst + a p.snd}
    add_mem' := fun ⟨a, ha0, ha⟩ ⟨b, hb0, hb⟩ =>
      ⟨a + b, by simp [Finset.sum_add_distrib, ha0, hb0], fun p => by
        simp [ha p, hb p]; ring⟩
    zero_mem' := ⟨0, by simp, fun _ => by simp⟩
    smul_mem' := fun c _ ⟨a, ha0, ha⟩ =>
      ⟨c • a, by simp [← Finset.mul_sum, ha0], fun p => by
        simp [ha p]; ring⟩ }
  apply_mem_toSubmodule := fun g _ ⟨a, ha0, ha⟩ =>
    ⟨fun i => a (g⁻¹ • i),
      by
        have heq := Equiv.sum_comp (MulAction.toPerm g⁻¹) a
        simpa [MulAction.toPerm_apply] using heq.trans ha0,
      fun p => ha (g⁻¹ • p)⟩
def a21 (n : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n)) where
  toSubmodule := {
    carrier := {f : PairNe n → ℂ | ∃ a : Fin n → ℂ, (∑ i : Fin n, a i = 0) ∧
      ∀ p : PairNe n, f p = a p.fst - a p.snd}
    add_mem' := fun ⟨a, ha0, ha⟩ ⟨b, hb0, hb⟩ =>
      ⟨a + b, by simp [Finset.sum_add_distrib, ha0, hb0], fun p => by
        simp [ha p, hb p]; ring⟩
    zero_mem' := ⟨0, by simp, fun _ => by simp⟩
    smul_mem' := fun c _ ⟨a, ha0, ha⟩ =>
      ⟨c • a, by simp [← Finset.mul_sum, ha0], fun p => by
        simp [ha p]; ring⟩ }
  apply_mem_toSubmodule := fun g _ ⟨a, ha0, ha⟩ =>
    ⟨fun i => a (g⁻¹ • i),
      by
        have heq := Equiv.sum_comp (MulAction.toPerm g⁻¹) a
        simpa [MulAction.toPerm_apply] using heq.trans ha0,
      fun p => ha (g⁻¹ • p)⟩
def a54 (n : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n)) where
  toSubmodule := {
    carrier := {f : PairNe n → ℂ | (∀ p : PairNe n, f (a62 p) = f p) ∧
      ∀ i : Fin n, a5 f i = 0}
    add_mem' := fun ⟨hs1, hr1⟩ ⟨hs2, hr2⟩ =>
      ⟨fun p => by simp [hs1 p, hs2 p], fun i => by rw [a79, hr1 i, hr2 i, add_zero]⟩
    zero_mem' := ⟨fun _ => rfl, fun i => by simp [a5]⟩
    smul_mem' := fun c _ ⟨hs, hr⟩ =>
      ⟨fun p => by simp [hs p], fun i => by rw [a67, hr i, mul_zero]⟩ }
  apply_mem_toSubmodule := fun g _ ⟨hs, hr⟩ =>
    ⟨fun p => hs (g⁻¹ • p), fun i => by rw [a44, hr (g⁻¹ • i)]⟩
def a52 (n : ℕ) :
    Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n)) where
  toSubmodule := {
    carrier := {f : PairNe n → ℂ | (∀ p : PairNe n, f (a62 p) = -f p) ∧
      ∀ i : Fin n, a5 f i = 0}
    add_mem' := fun ⟨hs1, hr1⟩ ⟨hs2, hr2⟩ =>
      ⟨fun p => by simp [hs1 p, hs2 p]; ring, fun i => by rw [a79, hr1 i, hr2 i, add_zero]⟩
    zero_mem' := ⟨fun _ => by simp, fun i => by simp [a5]⟩
    smul_mem' := fun c _ ⟨hs, hr⟩ =>
      ⟨fun p => by simp [hs p], fun i => by rw [a67, hr i, mul_zero]⟩ }
  apply_mem_toSubmodule := fun g _ ⟨hs, hr⟩ =>
    ⟨fun p => hs (g⁻¹ • p), fun i => by rw [a44, hr (g⁻¹ • i)]⟩
lemma a70 {n : ℕ} {f : PairNe n → ℂ} :
    f ∈ (a46 n).toSubmodule ↔ ∀ p q : PairNe n, f p = f q := Iff.rfl
lemma a33 {n : ℕ} {f : PairNe n → ℂ} :
    f ∈ (a19 n).toSubmodule ↔
      ∃ a : Fin n → ℂ, (∑ i : Fin n, a i = 0) ∧ ∀ p : PairNe n, f p = a p.fst + a p.snd := Iff.rfl
lemma a37 {n : ℕ} {f : PairNe n → ℂ} :
    f ∈ (a21 n).toSubmodule ↔
      ∃ a : Fin n → ℂ, (∑ i : Fin n, a i = 0) ∧ ∀ p : PairNe n, f p = a p.fst - a p.snd := Iff.rfl
lemma a100 {n : ℕ} {f : PairNe n → ℂ} :
    f ∈ (a54 n).toSubmodule ↔
      (∀ p : PairNe n, f (a62 p) = f p) ∧ ∀ i : Fin n, a5 f i = 0 := Iff.rfl
lemma a95 {n : ℕ} {f : PairNe n → ℂ} :
    f ∈ (a52 n).toSubmodule ↔
      (∀ p : PairNe n, f (a62 p) = -f p) ∧ ∀ i : Fin n, a5 f i = 0 := Iff.rfl
def a17 (n : ℕ) :
    Fin 5 → Subrepresentation (a20 (alternatingGroup (Fin n)) (PairNe n))
  | ⟨0, _⟩ => a46 n
  | ⟨1, _⟩ => a19 n
  | ⟨2, _⟩ => a21 n
  | ⟨3, _⟩ => a54 n
  | ⟨4, _⟩ => a52 n
lemma a76 {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℂ (a46 n).toSubmodule = 1 := by
  let p₀ : PairNe n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  let e : ℂ ≃ₗ[ℂ] (a46 n).toSubmodule := {
    toFun := fun c => ⟨fun _ => c, a70.mpr fun _ _ => rfl⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun f => f.1 p₀
    left_inv := fun _ => rfl
    right_inv := fun f => Subtype.ext <| funext fun p => a70.mp f.2 p₀ p }
  rw [← e.finrank_eq, Module.finrank_self]
lemma a77 {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℂ (a19 n).toSubmodule = n - 1 := by
  have hnm2 : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : (a6 n).toSubmodule ≃ₗ[ℂ] (a19 n).toSubmodule := {
    toFun := fun a => ⟨fun p => a.1 p.fst + a.1 p.snd, a33.mpr ⟨a.1, a.2, fun _ => rfl⟩⟩
    map_add' := fun a b => Subtype.ext <| funext fun p => by
      change (a.1 p.fst + b.1 p.fst) + (a.1 p.snd + b.1 p.snd) =
        (a.1 p.fst + a.1 p.snd) + (b.1 p.fst + b.1 p.snd)
      ring
    map_smul' := fun c a => Subtype.ext <| funext fun p => by
      change c * a.1 p.fst + c * a.1 p.snd = c * (a.1 p.fst + a.1 p.snd)
      ring
    invFun := fun f => ⟨fun i => a5 f.1 i / ((n - 2 : ℕ) : ℂ), by
      rcases a33.mp f.2 with ⟨a, ha0, ha⟩
      have hrow : ∀ i, a5 f.1 i = ((n - 2 : ℕ) : ℂ) * a i := fun i => by
        have hfeq : f.1 = fun p => a p.fst + a p.snd := funext ha
        rw [hfeq, a23 (by omega) ha0]
      change ∑ i : Fin n, a5 f.1 i / ((n - 2 : ℕ) : ℂ) = 0
      simp_rw [hrow, mul_div_cancel_left₀ _ hnm2]
      exact ha0⟩
    left_inv := fun a => Subtype.ext <| funext fun i => by
      change a5 (fun p => a.1 p.fst + a.1 p.snd) i / ((n - 2 : ℕ) : ℂ) = a.1 i
      rw [a23 (by omega) a.2, mul_div_cancel_left₀ _ hnm2]
    right_inv := fun f => Subtype.ext <| funext fun p => by
      rcases a33.mp f.2 with ⟨a, ha0, ha⟩
      have hfeq : f.1 = fun q => a q.fst + a q.snd := funext ha
      change a5 f.1 p.fst / ((n - 2 : ℕ) : ℂ) + a5 f.1 p.snd / ((n - 2 : ℕ) : ℂ) = f.1 p
      rw [hfeq, a23 (by omega) ha0, a23 (by omega) ha0,
        mul_div_cancel_left₀ _ hnm2, mul_div_cancel_left₀ _ hnm2] }
  rw [← e.finrank_eq, a55 (by omega)]
lemma a72 {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℂ (a21 n).toSubmodule = n - 1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : (a6 n).toSubmodule ≃ₗ[ℂ] (a21 n).toSubmodule := {
    toFun := fun a => ⟨fun p => a.1 p.fst - a.1 p.snd, a37.mpr ⟨a.1, a.2, fun _ => rfl⟩⟩
    map_add' := fun a b => Subtype.ext <| funext fun p => by
      change (a.1 p.fst + b.1 p.fst) - (a.1 p.snd + b.1 p.snd) =
        (a.1 p.fst - a.1 p.snd) + (b.1 p.fst - b.1 p.snd)
      ring
    map_smul' := fun c a => Subtype.ext <| funext fun p => by
      change c * a.1 p.fst - c * a.1 p.snd = c * (a.1 p.fst - a.1 p.snd)
      ring
    invFun := fun f => ⟨fun i => a5 f.1 i / (n : ℂ), by
      rcases a37.mp f.2 with ⟨a, ha0, ha⟩
      have hrow : ∀ i, a5 f.1 i = (n : ℂ) * a i := fun i => by
        have hfeq : f.1 = fun p => a p.fst - a p.snd := funext ha
        rw [hfeq, a30 ha0]
      change ∑ i : Fin n, a5 f.1 i / (n : ℂ) = 0
      simp_rw [hrow, mul_div_cancel_left₀ _ hn0]
      exact ha0⟩
    left_inv := fun a => Subtype.ext <| funext fun i => by
      change a5 (fun p => a.1 p.fst - a.1 p.snd) i / (n : ℂ) = a.1 i
      rw [a30 a.2, mul_div_cancel_left₀ _ hn0]
    right_inv := fun f => Subtype.ext <| funext fun p => by
      rcases a37.mp f.2 with ⟨a, ha0, ha⟩
      have hfeq : f.1 = fun q => a q.fst - a q.snd := funext ha
      change a5 f.1 p.fst / (n : ℂ) - a5 f.1 p.snd / (n : ℂ) = f.1 p
      rw [hfeq, a30 ha0, a30 ha0,
        mul_div_cancel_left₀ _ hn0, mul_div_cancel_left₀ _ hn0] }
  rw [← e.finrank_eq, a55 (by omega)]
def a18 (n : ℕ) :
    IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a46 n).toRepresentation where
  toLinearMap := {
    toFun := fun f => ⟨fun _ => a24 f / ((n * (n - 1) : ℕ) : ℂ), a70.mpr fun _ _ => rfl⟩
    map_add' := fun f g => Subtype.ext <| funext fun _ => by simp [a148, add_div]
    map_smul' := fun c f => Subtype.ext <| funext fun _ => by simp [a155, mul_div_assoc] }
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext <| funext fun _ => by
    change a24 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) / ((n * (n - 1) : ℕ) : ℂ) =
      a24 f / ((n * (n - 1) : ℕ) : ℂ)
    rw [a139]
def a12 {n : ℕ} (hn : 3 ≤ n) :
    IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a19 n).toRepresentation where
  toLinearMap := {
    toFun := fun f =>
      let c := a24 f / ((n * (n - 1) : ℕ) : ℂ)
      let a : Fin n → ℂ := fun i =>
        (a5 (a15 f) i - ((n - 1 : ℕ) : ℂ) * c) / ((n - 2 : ℕ) : ℂ)
      ⟨fun p => a p.fst + a p.snd, a33.mpr ⟨a, by
        have hnn1 : ((n * (n - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
          have : 0 < n := by omega
          have : 0 < n - 1 := by omega
          positivity)
        simp only [a, ← Finset.sum_div, Finset.sum_sub_distrib, a50,
          a140, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul : (n : ℂ) * (((n - 1 : ℕ) : ℂ) * c) = a24 f := by
          dsimp only [c]
          rw [← mul_assoc, ← Nat.cast_mul, mul_div_cancel₀ _ hnn1]
        rw [hmul, sub_self, zero_div], fun _ => rfl⟩⟩
    map_add' := fun f g => Subtype.ext <| funext fun p => by
      have hsym : a15 (f + g) = a15 f + a15 g := funext fun q => by
        simp [a15]; ring
      change ((a5 (a15 (f + g)) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 (f + g) / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 (f + g)) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 (f + g) / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = _
      rw [hsym, a79, a79, a148]
      change _ = (((a5 (a15 f) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 f) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) +
        ((a5 (a15 g) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 g / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 g) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 g / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)))
      ring
    map_smul' := fun r f => Subtype.ext <| funext fun p => by
      have hsym : a15 (r • f) = r • a15 f := funext fun q => by
        simp [a15]; ring
      change ((a5 (a15 (r • f)) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 (r • f) / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 (r • f)) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 (r • f) / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = _
      rw [hsym, a67, a67, a155]
      change _ = r * ((a5 (a15 f) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 f) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ))
      ring }
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext <| funext fun p => by
    change ((a5 (a15 (a20 (alternatingGroup (Fin n)) (PairNe n) g f)) p.fst -
        ((n - 1 : ℕ) : ℂ) *
          (a24 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) / ((n * (n - 1) : ℕ) : ℂ))) /
        ((n - 2 : ℕ) : ℂ) +
      (a5 (a15 (a20 (alternatingGroup (Fin n)) (PairNe n) g f)) p.snd -
        ((n - 1 : ℕ) : ℂ) *
          (a24 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) / ((n * (n - 1) : ℕ) : ℂ))) /
        ((n - 2 : ℕ) : ℂ)) =
      ((a5 (a15 f) (g⁻¹ • p.fst) -
        ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
      (a5 (a15 f) (g⁻¹ • p.snd) -
        ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ))
    rw [a135, a44, a44, a139]
def a16 (n : ℕ) :
    IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a21 n).toRepresentation where
  toLinearMap := {
    toFun := fun f =>
      let b : Fin n → ℂ := fun i => a5 (a7 f) i / (n : ℂ)
      ⟨fun p => b p.fst - b p.snd, a37.mpr ⟨b, by
        simp only [b, ← Finset.sum_div, a50,
          a88 (a105 f), zero_div], fun _ => rfl⟩⟩
    map_add' := fun f g => Subtype.ext <| funext fun p => by
      have hsk : a7 (f + g) = a7 f + a7 g := funext fun q => by
        simp [a7]; ring
      change a5 (a7 (f + g)) p.fst / (n : ℂ) - a5 (a7 (f + g)) p.snd / (n : ℂ) =
        (a5 (a7 f) p.fst / (n : ℂ) - a5 (a7 f) p.snd / (n : ℂ)) +
        (a5 (a7 g) p.fst / (n : ℂ) - a5 (a7 g) p.snd / (n : ℂ))
      rw [hsk, a79, a79]; ring
    map_smul' := fun r f => Subtype.ext <| funext fun p => by
      have hsk : a7 (r • f) = r • a7 f := funext fun q => by
        simp [a7]; ring
      change a5 (a7 (r • f)) p.fst / (n : ℂ) - a5 (a7 (r • f)) p.snd / (n : ℂ) =
        r * (a5 (a7 f) p.fst / (n : ℂ) - a5 (a7 f) p.snd / (n : ℂ))
      rw [hsk, a67, a67]; ring }
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext <| funext fun p => by
    change a5 (a7 (a20 (alternatingGroup (Fin n)) (PairNe n) g f)) p.fst / (n : ℂ) -
        a5 (a7 (a20 (alternatingGroup (Fin n)) (PairNe n) g f)) p.snd / (n : ℂ) =
      a5 (a7 f) (g⁻¹ • p.fst) / (n : ℂ) - a5 (a7 f) (g⁻¹ • p.snd) / (n : ℂ)
    rw [a133, a44, a44]
def a49 {n : ℕ} (hn : 3 ≤ n) :
    IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a54 n).toRepresentation where
  toLinearMap := {
    toFun := fun f =>
      ⟨a15 f - (a18 n f).1 - (a12 hn f).1, a100.mpr <| by
        constructor
        · intro p
          have h0 : (a18 n f).1 (a62 p) = (a18 n f).1 p := rfl
          have h1 : (a12 hn f).1 (a62 p) = (a12 hn f).1 p := by
            rcases a33.mp (a12 hn f).2 with ⟨a, _, ha⟩
            rw [ha (a62 p), ha p]; exact add_comm _ _
          simp only [Pi.sub_apply, a161, h0, h1]
        · intro i
          have hnm2 : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [a147, a147]
          have h0 : a5 (a18 n f).1 i =
              ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ)) :=
            a151 (by omega) _ i
          have h1 : a5 (a12 hn f).1 i =
              a5 (a15 f) i - ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ)) := by
            rcases a33.mp (a12 hn f).2 with ⟨a, ha0, ha⟩
            have hfeq : (a12 hn f).1 = fun q => a q.fst + a q.snd := funext ha
            have ha_def : ∀ j, a j =
                (a5 (a15 f) j -
                  ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) := by
              intro j
              have hrow : a5 (a12 hn f).1 j = ((n - 2 : ℕ) : ℂ) * a j := by
                rw [hfeq, a23 (by omega) ha0]
              have hdef : (a12 hn f).1 = fun p =>
                  ((a5 (a15 f) p.fst -
                    ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) +
                  ((a5 (a15 f) p.snd -
                    ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) :=
                rfl
              have hsum0 : ∑ k : Fin n, ((a5 (a15 f) k -
                    ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = 0 := by
                have hnn1 : ((n * (n - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
                  have : 0 < n := by omega
                  have : 0 < n - 1 := by omega
                  positivity)
                rw [← Finset.sum_div, Finset.sum_sub_distrib, a50, a140,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, ← Nat.cast_mul, mul_div_cancel₀ _ hnn1, sub_self, zero_div]
              have hrow' : a5 (a12 hn f).1 j =
                  ((n - 2 : ℕ) : ℂ) * ((a5 (a15 f) j -
                    ((n - 1 : ℕ) : ℂ) * (a24 f / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) := by
                rw [hdef]; exact a23 (by omega) hsum0 j
              exact mul_left_cancel₀ hnm2 (hrow.symm.trans hrow')
            rw [hfeq, a23 (by omega) ha0, ha_def, mul_div_cancel₀ _ hnm2]
          rw [h0, h1]; ring⟩
    map_add' := fun f g => Subtype.ext <| funext fun p => by
      have hsym : a15 (f + g) p = a15 f p + a15 g p := by simp [a15]; ring
      have h0 : (a18 n (f + g)).1 p = (a18 n f).1 p + (a18 n g).1 p := by
        rw [map_add]; rfl
      have h1 : (a12 hn (f + g)).1 p = (a12 hn f).1 p + (a12 hn g).1 p := by
        rw [map_add]; rfl
      change a15 (f + g) p - (a18 n (f + g)).1 p - (a12 hn (f + g)).1 p =
        (a15 f p - (a18 n f).1 p - (a12 hn f).1 p) +
        (a15 g p - (a18 n g).1 p - (a12 hn g).1 p)
      rw [hsym, h0, h1]; ring
    map_smul' := fun r f => Subtype.ext <| funext fun p => by
      have hsym : a15 (r • f) p = r * a15 f p := by simp [a15]; ring
      have h0 : (a18 n (r • f)).1 p = r * (a18 n f).1 p := by
        rw [map_smul]; rfl
      have h1 : (a12 hn (r • f)).1 p = r * (a12 hn f).1 p := by
        rw [map_smul]; rfl
      change a15 (r • f) p - (a18 n (r • f)).1 p - (a12 hn (r • f)).1 p =
        r * (a15 f p - (a18 n f).1 p - (a12 hn f).1 p)
      rw [hsym, h0, h1]; ring }
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext <| funext fun p => by
    have h0 := congrFun (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ (a18 n) g f)) p
    have h1 := congrFun (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ (a12 hn) g f)) p
    change a15 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) p -
        (a18 n (a20 (alternatingGroup (Fin n)) (PairNe n) g f)).1 p -
        (a12 hn (a20 (alternatingGroup (Fin n)) (PairNe n) g f)).1 p =
      a15 f (g⁻¹ • p) - (a18 n f).1 (g⁻¹ • p) - (a12 hn f).1 (g⁻¹ • p)
    rw [a135, h0, h1]; rfl
def a53 {n : ℕ} (hn : 1 ≤ n) :
    IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a52 n).toRepresentation where
  toLinearMap := {
    toFun := fun f =>
      ⟨a7 f - (a16 n f).1, a95.mpr <| by
        constructor
        · intro p
          have h2 : (a16 n f).1 (a62 p) = -(a16 n f).1 p := by
            rcases a37.mp (a16 n f).2 with ⟨b, _, hb⟩
            rw [hb (a62 p), hb p]; dsimp [a62]; ring
          simp only [Pi.sub_apply, a105, h2]; ring
        · intro i
          have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [a147]
          have h2 : a5 (a16 n f).1 i = a5 (a7 f) i := by
            have hsum0 : ∑ k : Fin n, a5 (a7 f) k / (n : ℂ) = 0 := by
              rw [← Finset.sum_div, a50,
                a88 (a105 f), zero_div]
            have hdef : (a16 n f).1 = fun p =>
                a5 (a7 f) p.fst / (n : ℂ) - a5 (a7 f) p.snd / (n : ℂ) := rfl
            rw [hdef, a30 hsum0, mul_div_cancel₀ _ hn0]
          rw [h2, sub_self]⟩
    map_add' := fun f g => Subtype.ext <| funext fun p => by
      have hsk : a7 (f + g) p = a7 f p + a7 g p := by simp [a7]; ring
      have h2 : (a16 n (f + g)).1 p = (a16 n f).1 p + (a16 n g).1 p := by
        rw [map_add]; rfl
      change a7 (f + g) p - (a16 n (f + g)).1 p =
        (a7 f p - (a16 n f).1 p) + (a7 g p - (a16 n g).1 p)
      rw [hsk, h2]; ring
    map_smul' := fun r f => Subtype.ext <| funext fun p => by
      have hsk : a7 (r • f) p = r * a7 f p := by simp [a7]; ring
      have h2 : (a16 n (r • f)).1 p = r * (a16 n f).1 p := by
        rw [map_smul]; rfl
      change a7 (r • f) p - (a16 n (r • f)).1 p =
        r * (a7 f p - (a16 n f).1 p)
      rw [hsk, h2]; ring }
  isIntertwining' g := LinearMap.ext fun f => Subtype.ext <| funext fun p => by
    have h2 := congrFun (congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ (a16 n) g f)) p
    change a7 (a20 (alternatingGroup (Fin n)) (PairNe n) g f) p -
        (a16 n (a20 (alternatingGroup (Fin n)) (PairNe n) g f)).1 p =
      a7 f (g⁻¹ • p) - (a16 n f).1 (g⁻¹ • p)
    rw [a133, h2]; rfl
def a87 {n : ℕ} (hn : 3 ≤ n) :
    ∀ k : Fin 5, IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n))
      (a17 n k).toRepresentation
  | ⟨0, _⟩ => a18 n
  | ⟨1, _⟩ => a12 hn
  | ⟨2, _⟩ => a16 n
  | ⟨3, _⟩ => a49 hn
  | ⟨4, _⟩ => a53 (by omega)
lemma a150 {n : ℕ} (hn : 3 ≤ n) (f : PairNe n → ℂ) :
    (a18 n f).1 + (a12 hn f).1 + (a16 n f).1 +
      (a49 hn f).1 + (a53 (by omega) f).1 = f := by
  funext p
  change (a18 n f).1 p + (a12 hn f).1 p + (a16 n f).1 p +
    (a15 f p - (a18 n f).1 p - (a12 hn f).1 p) +
    (a7 f p - (a16 n f).1 p) = f p
  have := a113 f p
  linear_combination this
lemma a80 {n : ℕ} {f : PairNe n → ℂ} (hf : ∀ p, f (a62 p) = f p) :
    a15 f = f := by
  funext p; simp [a15, hf p]
lemma a64 {n : ℕ} {f : PairNe n → ℂ} (hf : ∀ p, f (a62 p) = f p) :
    a7 f = 0 := by
  funext p; simp [a7, hf p]
lemma a93 {n : ℕ} {f : PairNe n → ℂ} (hf : ∀ p, f (a62 p) = -f p) :
    a15 f = 0 := by
  funext p; simp [a15, hf p]
lemma a78 {n : ℕ} {f : PairNe n → ℂ} (hf : ∀ p, f (a62 p) = -f p) :
    a7 f = f := by
  funext p; simp [a7, hf p]
lemma a112 {n : ℕ} (hn : 3 ≤ n) :
    (∀ k v, a87 hn k (a26 (a17 n k) v) = v) ∧
    (∀ i j, i ≠ j → ∀ v, a87 hn i (a26 (a17 n j) v) = 0) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm2 : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn1 : ((n * (n - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    have : 0 < n := by omega
    have : 0 < n - 1 := by omega
    positivity)
  have h0_const : ∀ v : (a46 n).toSubmodule,
      a18 n v.1 = v ∧ a12 hn v.1 = 0 ∧ a16 n v.1 = 0 ∧
      a49 hn v.1 = 0 ∧ a53 (by omega) v.1 = 0 := by
    intro v
    have hv := a70.mp v.2
    have hsym : ∀ p, v.1 (a62 p) = v.1 p := fun p => hv (a62 p) p
    let p₀ : PairNe n := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have hv_eq : v.1 = fun _ => v.1 p₀ := funext fun p => hv p p₀
    have htot : a24 v.1 = ((n * (n - 1) : ℕ) : ℂ) * v.1 p₀ := by
      rw [hv_eq, a163]
    have hrow : ∀ i, a5 v.1 i = ((n - 1 : ℕ) : ℂ) * v.1 p₀ := fun i => by
      rw [hv_eq, a151 (by omega)]
    have hp0 : a18 n v.1 = v := Subtype.ext <| funext fun p => by
      change a24 v.1 / ((n * (n - 1) : ℕ) : ℂ) = v.1 p
      rw [htot, mul_div_cancel_left₀ _ hnn1, hv p₀ p]
    have hp1 : a12 hn v.1 = 0 := Subtype.ext <| funext fun p => by
      change ((a5 (a15 v.1) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 v.1) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = 0
      rw [a80 hsym, htot, mul_div_cancel_left₀ _ hnn1, hrow, hrow]; ring
    have hp2 : a16 n v.1 = 0 := Subtype.ext <| funext fun p => by
      change a5 (a7 v.1) p.fst / (n : ℂ) - a5 (a7 v.1) p.snd / (n : ℂ) = 0
      rw [a64 hsym]; simp [a5]
    have hp3 : a49 hn v.1 = 0 := Subtype.ext <| funext fun p => by
      change a15 v.1 p - (a18 n v.1).1 p - (a12 hn v.1).1 p = 0
      rw [a80 hsym, hp0, hp1]; simp
    have hp4 : a53 (by omega) v.1 = 0 := Subtype.ext <| funext fun p => by
      change a7 v.1 p - (a16 n v.1).1 p = 0
      rw [a64 hsym, hp2]; simp
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  have h1_uplus : ∀ v : (a19 n).toSubmodule,
      a18 n v.1 = 0 ∧ a12 hn v.1 = v ∧ a16 n v.1 = 0 ∧
      a49 hn v.1 = 0 ∧ a53 (by omega) v.1 = 0 := by
    intro v
    rcases a33.mp v.2 with ⟨a, ha0, ha⟩
    have hveq : v.1 = fun p => a p.fst + a p.snd := funext ha
    have hsym : ∀ p, v.1 (a62 p) = v.1 p := fun p => by rw [ha (a62 p), ha p]; exact add_comm _ _
    have hrow : ∀ i, a5 v.1 i = ((n - 2 : ℕ) : ℂ) * a i := fun i => by
      rw [hveq, a23 (by omega) ha0]
    have htot : a24 v.1 = 0 := by
      rw [← a50]; simp_rw [hrow, ← Finset.mul_sum, ha0, mul_zero]
    have hp0 : a18 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a24 v.1 / ((n * (n - 1) : ℕ) : ℂ) = 0; rw [htot, zero_div]
    have hp1 : a12 hn v.1 = v := Subtype.ext <| funext fun p => by
      change ((a5 (a15 v.1) p.fst -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 v.1) p.snd -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = v.1 p
      simp only [a80 hsym, htot, zero_div, mul_zero, sub_zero, hrow,
        mul_div_cancel_left₀ _ hnm2, ha p]
    have hp2 : a16 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a5 (a7 v.1) _ / (n : ℂ) - a5 (a7 v.1) _ / (n : ℂ) = 0
      rw [a64 hsym]; simp [a5]
    have hp3 : a49 hn v.1 = 0 := Subtype.ext <| funext fun p => by
      change a15 v.1 p - (a18 n v.1).1 p - (a12 hn v.1).1 p = 0
      rw [a80 hsym, hp0, hp1]; simp
    have hp4 : a53 (by omega) v.1 = 0 := Subtype.ext <| funext fun p => by
      change a7 v.1 p - (a16 n v.1).1 p = 0
      rw [a64 hsym, hp2]; simp
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  have h2_uminus : ∀ v : (a21 n).toSubmodule,
      a18 n v.1 = 0 ∧ a12 hn v.1 = 0 ∧ a16 n v.1 = v ∧
      a49 hn v.1 = 0 ∧ a53 (by omega) v.1 = 0 := by
    intro v
    rcases a37.mp v.2 with ⟨a, ha0, ha⟩
    have hveq : v.1 = fun p => a p.fst - a p.snd := funext ha
    have hsk : ∀ p, v.1 (a62 p) = -v.1 p := fun p => by
      rw [ha (a62 p), ha p]; dsimp [a62]; ring
    have hrow : ∀ i, a5 v.1 i = (n : ℂ) * a i := fun i => by
      rw [hveq, a30 ha0]
    have htot : a24 v.1 = 0 := a88 hsk
    have hp0 : a18 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a24 v.1 / ((n * (n - 1) : ℕ) : ℂ) = 0; rw [htot, zero_div]
    have hp1 : a12 hn v.1 = 0 := Subtype.ext <| funext fun _ => by
      change ((a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = 0
      rw [a93 hsk, htot]; simp [a5]
    have hp2 : a16 n v.1 = v := Subtype.ext <| funext fun p => by
      change a5 (a7 v.1) p.fst / (n : ℂ) - a5 (a7 v.1) p.snd / (n : ℂ) = v.1 p
      rw [a78 hsk, hrow, hrow, mul_div_cancel_left₀ _ hn0, mul_div_cancel_left₀ _ hn0,
        ← ha p]
    have hp3 : a49 hn v.1 = 0 := Subtype.ext <| funext fun p => by
      change a15 v.1 p - (a18 n v.1).1 p - (a12 hn v.1).1 p = 0
      rw [a93 hsk, hp0, hp1]; simp
    have hp4 : a53 (by omega) v.1 = 0 := Subtype.ext <| funext fun p => by
      change a7 v.1 p - (a16 n v.1).1 p = 0
      rw [a78 hsk, hp2]; simp
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  have h3_wplus : ∀ v : (a54 n).toSubmodule,
      a18 n v.1 = 0 ∧ a12 hn v.1 = 0 ∧ a16 n v.1 = 0 ∧
      a49 hn v.1 = v ∧ a53 (by omega) v.1 = 0 := by
    intro v
    rcases a100.mp v.2 with ⟨hsym, hrow⟩
    have htot : a24 v.1 = 0 := by rw [← a50]; simp [hrow]
    have hp0 : a18 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a24 v.1 / ((n * (n - 1) : ℕ) : ℂ) = 0; rw [htot, zero_div]
    have hp1 : a12 hn v.1 = 0 := Subtype.ext <| funext fun _ => by
      change ((a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = 0
      rw [a80 hsym, htot, hrow, hrow]; simp
    have hp2 : a16 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a5 (a7 v.1) _ / (n : ℂ) - a5 (a7 v.1) _ / (n : ℂ) = 0
      rw [a64 hsym]; simp [a5]
    have hp3 : a49 hn v.1 = v := Subtype.ext <| funext fun p => by
      change a15 v.1 p - (a18 n v.1).1 p - (a12 hn v.1).1 p = v.1 p
      rw [a80 hsym, hp0, hp1]; simp
    have hp4 : a53 (by omega) v.1 = 0 := Subtype.ext <| funext fun p => by
      change a7 v.1 p - (a16 n v.1).1 p = 0
      rw [a64 hsym, hp2]; simp
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  have h4_wminus : ∀ v : (a52 n).toSubmodule,
      a18 n v.1 = 0 ∧ a12 hn v.1 = 0 ∧ a16 n v.1 = 0 ∧
      a49 hn v.1 = 0 ∧ a53 (by omega) v.1 = v := by
    intro v
    rcases a95.mp v.2 with ⟨hsk, hrow⟩
    have htot : a24 v.1 = 0 := a88 hsk
    have hp0 : a18 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a24 v.1 / ((n * (n - 1) : ℕ) : ℂ) = 0; rw [htot, zero_div]
    have hp1 : a12 hn v.1 = 0 := Subtype.ext <| funext fun _ => by
      change ((a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ) +
        (a5 (a15 v.1) _ -
          ((n - 1 : ℕ) : ℂ) * (a24 v.1 / ((n * (n - 1) : ℕ) : ℂ))) / ((n - 2 : ℕ) : ℂ)) = 0
      rw [a93 hsk, htot]; simp [a5]
    have hp2 : a16 n v.1 = 0 := Subtype.ext <| funext fun _ => by
      change a5 (a7 v.1) _ / (n : ℂ) - a5 (a7 v.1) _ / (n : ℂ) = 0
      rw [a78 hsk, hrow, hrow]; simp
    have hp3 : a49 hn v.1 = 0 := Subtype.ext <| funext fun p => by
      change a15 v.1 p - (a18 n v.1).1 p - (a12 hn v.1).1 p = 0
      rw [a93 hsk, hp0, hp1]; simp
    have hp4 : a53 (by omega) v.1 = v := Subtype.ext <| funext fun p => by
      change a7 v.1 p - (a16 n v.1).1 p = v.1 p
      rw [a78 hsk, hp2]; simp
    exact ⟨hp0, hp1, hp2, hp3, hp4⟩
  constructor
  · rintro ⟨k, hk⟩ v
    match k with
    | 0 => exact (h0_const v).1
    | 1 => exact (h1_uplus v).2.1
    | 2 => exact (h2_uminus v).2.2.1
    | 3 => exact (h3_wplus v).2.2.2.1
    | 4 => exact (h4_wminus v).2.2.2.2
    | k + 5 => omega
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij v
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, 1 => exact (h1_uplus v).1
    | 0, 2 => exact (h2_uminus v).1
    | 0, 3 => exact (h3_wplus v).1
    | 0, 4 => exact (h4_wminus v).1
    | 1, 0 => exact (h0_const v).2.1
    | 1, 1 => exact (hij rfl).elim
    | 1, 2 => exact (h2_uminus v).2.1
    | 1, 3 => exact (h3_wplus v).2.1
    | 1, 4 => exact (h4_wminus v).2.1
    | 2, 0 => exact (h0_const v).2.2.1
    | 2, 1 => exact (h1_uplus v).2.2.1
    | 2, 2 => exact (hij rfl).elim
    | 2, 3 => exact (h3_wplus v).2.2.1
    | 2, 4 => exact (h4_wminus v).2.2.1
    | 3, 0 => exact (h0_const v).2.2.2.1
    | 3, 1 => exact (h1_uplus v).2.2.2.1
    | 3, 2 => exact (h2_uminus v).2.2.2.1
    | 3, 3 => exact (hij rfl).elim
    | 3, 4 => exact (h4_wminus v).2.2.2.1
    | 4, 0 => exact (h0_const v).2.2.2.2
    | 4, 1 => exact (h1_uplus v).2.2.2.2
    | 4, 2 => exact (h2_uminus v).2.2.2.2
    | 4, 3 => exact (h3_wplus v).2.2.2.2
    | 4, 4 => exact (hij rfl).elim
    | i + 5, _ => omega
    | _, j + 5 => omega
lemma a83 {n : ℕ} (hn : 3 ≤ n) :
    2 * Module.finrank ℂ (a54 n).toSubmodule + 2 * n = n * (n - 1) ∧
    2 * Module.finrank ℂ (a52 n).toSubmodule + 2 * (n - 1) = n * (n - 1) := by
  let Sym : Submodule ℂ (PairNe n → ℂ) := {
    carrier := {f | ∀ p, f (a62 p) = f p}
    add_mem' := fun hf hg p => by simp [hf p, hg p]
    zero_mem' := fun _ => rfl
    smul_mem' := fun c _ hf p => by simp [hf p] }
  let Skew : Submodule ℂ (PairNe n → ℂ) := {
    carrier := {f | ∀ p, f (a62 p) = -f p}
    add_mem' := fun hf hg p => by simp [hf p, hg p]; ring
    zero_mem' := fun _ => by simp
    smul_mem' := fun c _ hf p => by simp [hf p] }
  let eSymLt : Sym ≃ₗ[ℂ] ({p : Fin n × Fin n // p.1 < p.2} → ℂ) := {
    toFun := fun f q => f.1 ⟨q.1.1, q.1.2, ne_of_lt q.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun g => ⟨fun p =>
      if h : p.fst < p.snd then g ⟨(p.fst, p.snd), h⟩
      else g ⟨(p.snd, p.fst), lt_of_le_of_ne (not_lt.mp h) p.ne.symm⟩, fun p => by
        by_cases h : p.fst < p.snd
        · have h' : ¬ p.snd < p.fst := not_lt.mpr h.le
          simp [a62, h, h']
        · have h' : p.snd < p.fst := lt_of_le_of_ne (not_lt.mp h) p.ne.symm
          simp [a62, h, h']⟩
    left_inv := fun f => Subtype.ext <| funext fun p => by
      by_cases h : p.fst < p.snd
      · simp [h]
      · simp [h]; exact f.2 p
    right_inv := fun g => funext fun ⟨⟨i, j⟩, hij⟩ => by simp [hij] }
  let eSkewLt : Skew ≃ₗ[ℂ] ({p : Fin n × Fin n // p.1 < p.2} → ℂ) := {
    toFun := fun f q => f.1 ⟨q.1.1, q.1.2, ne_of_lt q.2⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun g => ⟨fun p =>
      if h : p.fst < p.snd then g ⟨(p.fst, p.snd), h⟩
      else -g ⟨(p.snd, p.fst), lt_of_le_of_ne (not_lt.mp h) p.ne.symm⟩, fun p => by
        by_cases h : p.fst < p.snd
        · have h' : ¬ p.snd < p.fst := not_lt.mpr h.le
          simp [a62, h, h']
        · have h' : p.snd < p.fst := lt_of_le_of_ne (not_lt.mp h) p.ne.symm
          simp [a62, h, h']⟩
    left_inv := fun f => Subtype.ext <| funext fun p => by
      by_cases h : p.fst < p.snd
      · simp [h]
      · simp only [dif_neg h]
        change -f.1 (a62 p) = f.1 p
        rw [f.2 p, neg_neg]
    right_inv := fun g => funext fun ⟨⟨i, j⟩, hij⟩ => by simp [hij] }
  have hSym_dim : 2 * Module.finrank ℂ Sym = n * (n - 1) := by
    rw [eSymLt.finrank_eq, Module.finrank_fintype_fun_eq_card, a121]
  have hSkew_dim : 2 * Module.finrank ℂ Skew = n * (n - 1) := by
    rw [eSkewLt.finrank_eq, Module.finrank_fintype_fun_eq_card, a121]
  have hproj := a112 hn
  let eSymSplit : Sym ≃ₗ[ℂ]
      (a46 n).toSubmodule ×
      ((a19 n).toSubmodule × (a54 n).toSubmodule) := {
    toFun := fun f => (a18 n f.1, (a12 hn f.1, a49 hn f.1))
    map_add' := fun f g => by simp [map_add]
    map_smul' := fun c f => by simp [map_smul]
    invFun := fun ⟨v0, v1, v3⟩ => ⟨v0.1 + v1.1 + v3.1, fun p => by
      have h0 : v0.1 (a62 p) = v0.1 p := (a70.mp v0.2) (a62 p) p
      have h1 : v1.1 (a62 p) = v1.1 p := by
        rcases a33.mp v1.2 with ⟨a, _, ha⟩; rw [ha (a62 p), ha p]; exact add_comm _ _
      have h3 : v3.1 (a62 p) = v3.1 p := (a100.mp v3.2).1 p
      simp [h0, h1, h3]⟩
    left_inv := fun f => Subtype.ext <| funext fun p => by
      have hsum := congrFun (a150 hn f.1) p
      have hsk0 : a7 f.1 = 0 := a64 f.2
      have hp2 : (a16 n f.1).1 p = 0 := by
        change a5 (a7 f.1) p.fst / (n : ℂ) - a5 (a7 f.1) p.snd / (n : ℂ) = 0
        rw [hsk0]; simp [a5]
      have hp4 : (a53 (by omega) f.1).1 p = 0 := by
        change a7 f.1 p - (a16 n f.1).1 p = 0
        rw [hsk0, hp2]; simp
      change (a18 n f.1).1 p + (a12 hn f.1).1 p + (a49 hn f.1).1 p = f.1 p
      simp only [Pi.add_apply] at hsum
      linear_combination hsum - hp2 - hp4
    right_inv := fun ⟨v0, v1, v3⟩ => by
      apply Prod.ext
      · change a18 n (v0.1 + v1.1 + v3.1) = v0
        rw [map_add, map_add]
        have a0 : a18 n v0.1 = v0 := hproj.1 0 v0
        have a1 : a18 n v1.1 = 0 := hproj.2 0 1 (by decide) v1
        have a3 : a18 n v3.1 = 0 := hproj.2 0 3 (by decide) v3
        rw [a0, a1, a3, add_zero, add_zero]
      · apply Prod.ext
        · change a12 hn (v0.1 + v1.1 + v3.1) = v1
          rw [map_add, map_add]
          have b0 : a12 hn v0.1 = 0 := hproj.2 1 0 (by decide) v0
          have b1 : a12 hn v1.1 = v1 := hproj.1 1 v1
          have b3 : a12 hn v3.1 = 0 := hproj.2 1 3 (by decide) v3
          rw [b0, b1, b3, zero_add, add_zero]
        · change a49 hn (v0.1 + v1.1 + v3.1) = v3
          rw [map_add, map_add]
          have c0 : a49 hn v0.1 = 0 := hproj.2 3 0 (by decide) v0
          have c1 : a49 hn v1.1 = 0 := hproj.2 3 1 (by decide) v1
          have c3 : a49 hn v3.1 = v3 := hproj.1 3 v3
          rw [c0, c1, c3, zero_add, zero_add] }
  let eSkewSplit : Skew ≃ₗ[ℂ]
      (a21 n).toSubmodule × (a52 n).toSubmodule := {
    toFun := fun f => (a16 n f.1, a53 (by omega) f.1)
    map_add' := fun f g => by simp [map_add]
    map_smul' := fun c f => by simp [map_smul]
    invFun := fun ⟨v2, v4⟩ => ⟨v2.1 + v4.1, fun p => by
      have h2 : v2.1 (a62 p) = -v2.1 p := by
        rcases a37.mp v2.2 with ⟨a, _, ha⟩; rw [ha (a62 p), ha p]; dsimp [a62]; ring
      have h4 : v4.1 (a62 p) = -v4.1 p := (a95.mp v4.2).1 p
      simp [h2, h4]; ring⟩
    left_inv := fun f => Subtype.ext <| funext fun p => by
      have hsk : a7 f.1 = f.1 := a78 f.2
      change (a16 n f.1).1 p + (a7 f.1 p - (a16 n f.1).1 p) = f.1 p
      rw [hsk]; ring
    right_inv := fun ⟨v2, v4⟩ => by
      apply Prod.ext
      · change a16 n (v2.1 + v4.1) = v2
        rw [map_add]
        have a2 : a16 n v2.1 = v2 := hproj.1 2 v2
        have a4 : a16 n v4.1 = 0 := hproj.2 2 4 (by decide) v4
        rw [a2, a4, add_zero]
      · change a53 (by omega) (v2.1 + v4.1) = v4
        rw [map_add]
        have b2 : a53 (by omega) v2.1 = 0 := hproj.2 4 2 (by decide) v2
        have b4 : a53 (by omega) v4.1 = v4 := hproj.1 4 v4
        rw [b2, b4, zero_add] }
  have h1 := eSymSplit.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod, a76 (by omega),
    a77 hn] at h1
  have h2 := eSkewSplit.finrank_eq
  rw [Module.finrank_prod, a72 (by omega)] at h2
  constructor <;> omega
lemma a109 {n : ℕ} (hn : 6 ≤ n) (k : Fin 5) :
    (a17 n k).toRepresentation.IsIrreducible := by
  have hnm2 : ((n - 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hproj := a112 (n := n) (by omega)
  have hlow := a74 (a17 n) (a87 (by omega))
    hproj.1 hproj.2
  have hup := a116 hn
  have hdims := a83 (n := n) (by omega)
  have hdim_pos : ∀ i : Fin 5, 0 < Module.finrank ℂ (a17 n i).toSubmodule := by
    rintro ⟨i, hi⟩
    match i with
    | 0 => change 0 < Module.finrank ℂ (a46 n).toSubmodule
           rw [a76 (by omega)]; omega
    | 1 => change 0 < Module.finrank ℂ (a19 n).toSubmodule
           rw [a77 (by omega)]; omega
    | 2 => change 0 < Module.finrank ℂ (a21 n).toSubmodule
           rw [a72 (by omega)]; omega
    | 3 => change 0 < Module.finrank ℂ (a54 n).toSubmodule
           have hnn : 2 * n < n * (n - 1) := by
             have : 5 ≤ n - 1 := by omega
             nlinarith
           omega
    | 4 => change 0 < Module.finrank ℂ (a52 n).toSubmodule
           have hnn : 2 * (n - 1) < n * (n - 1) := by
             have : 5 ≤ n - 1 := by omega
             nlinarith
           omega
    | i + 5 => omega
  have hdiag : ∀ i : Fin 5,
      1 ≤ Module.finrank ℂ (IntertwiningMap (a17 n i).toRepresentation
        (a17 n i).toRepresentation) := by
    intro i
    have : FiniteDimensional ℂ (IntertwiningMap (a17 n i).toRepresentation
        (a17 n i).toRepresentation) := a9 _ _
    obtain ⟨v, hv⟩ : ∃ v : (a17 n i).toSubmodule, v ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (hdim_pos i)
    exact a40 (x := IntertwiningMap.id (a17 n i).toRepresentation)
      fun h0 => hv (congrArg (fun f : IntertwiningMap _ _ => f v) h0)
  let uPlusToMinus : IntertwiningMap (a19 n).toRepresentation
      (a21 n).toRepresentation := {
    toLinearMap := {
      toFun := fun f =>
        let a : Fin n → ℂ := fun i => a5 f.1 i / ((n - 2 : ℕ) : ℂ)
        ⟨fun p => a p.fst - a p.snd, a37.mpr ⟨a, by
          rcases a33.mp f.2 with ⟨b, hb0, hb⟩
          have hfeq : f.1 = fun q => b q.fst + b q.snd := funext hb
          have hrow : ∀ i, a i = b i := fun i => by
            dsimp only [a]; rw [hfeq, a23 (by omega) hb0, mul_div_cancel_left₀ _ hnm2]
          simp_rw [hrow]; exact hb0, fun _ => rfl⟩⟩
      map_add' := fun f g => Subtype.ext <| funext fun p => by
        change a5 (f.1 + g.1) p.fst / ((n - 2 : ℕ) : ℂ) -
            a5 (f.1 + g.1) p.snd / ((n - 2 : ℕ) : ℂ) =
          (a5 f.1 p.fst / ((n - 2 : ℕ) : ℂ) - a5 f.1 p.snd / ((n - 2 : ℕ) : ℂ)) +
          (a5 g.1 p.fst / ((n - 2 : ℕ) : ℂ) - a5 g.1 p.snd / ((n - 2 : ℕ) : ℂ))
        rw [a79, a79]; ring
      map_smul' := fun r f => Subtype.ext <| funext fun p => by
        change a5 (r • f.1) p.fst / ((n - 2 : ℕ) : ℂ) -
            a5 (r • f.1) p.snd / ((n - 2 : ℕ) : ℂ) =
          r * (a5 f.1 p.fst / ((n - 2 : ℕ) : ℂ) - a5 f.1 p.snd / ((n - 2 : ℕ) : ℂ))
        rw [a67, a67]; ring }
    isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext <| funext fun p => by
      change a5 (a20 (alternatingGroup (Fin n)) (PairNe n) g f.1) p.fst / ((n - 2 : ℕ) : ℂ) -
          a5 (a20 (alternatingGroup (Fin n)) (PairNe n) g f.1) p.snd / ((n - 2 : ℕ) : ℂ) =
        a5 f.1 (g⁻¹ • p.fst) / ((n - 2 : ℕ) : ℂ) -
        a5 f.1 (g⁻¹ • p.snd) / ((n - 2 : ℕ) : ℂ)
      rw [a44, a44] }
  let uMinusToPlus : IntertwiningMap (a21 n).toRepresentation
      (a19 n).toRepresentation := {
    toLinearMap := {
      toFun := fun f =>
        let a : Fin n → ℂ := fun i => a5 f.1 i / (n : ℂ)
        ⟨fun p => a p.fst + a p.snd, a33.mpr ⟨a, by
          rcases a37.mp f.2 with ⟨b, hb0, hb⟩
          have hfeq : f.1 = fun q => b q.fst - b q.snd := funext hb
          have hrow : ∀ i, a i = b i := fun i => by
            dsimp only [a]; rw [hfeq, a30 hb0, mul_div_cancel_left₀ _ hn0]
          simp_rw [hrow]; exact hb0, fun _ => rfl⟩⟩
      map_add' := fun f g => Subtype.ext <| funext fun p => by
        change a5 (f.1 + g.1) p.fst / (n : ℂ) + a5 (f.1 + g.1) p.snd / (n : ℂ) =
          (a5 f.1 p.fst / (n : ℂ) + a5 f.1 p.snd / (n : ℂ)) +
          (a5 g.1 p.fst / (n : ℂ) + a5 g.1 p.snd / (n : ℂ))
        rw [a79, a79]; ring
      map_smul' := fun r f => Subtype.ext <| funext fun p => by
        change a5 (r • f.1) p.fst / (n : ℂ) + a5 (r • f.1) p.snd / (n : ℂ) =
          r * (a5 f.1 p.fst / (n : ℂ) + a5 f.1 p.snd / (n : ℂ))
        rw [a67, a67]; ring }
    isIntertwining' := fun g => LinearMap.ext fun f => Subtype.ext <| funext fun p => by
      change a5 (a20 (alternatingGroup (Fin n)) (PairNe n) g f.1) p.fst / (n : ℂ) +
          a5 (a20 (alternatingGroup (Fin n)) (PairNe n) g f.1) p.snd / (n : ℂ) =
        a5 f.1 (g⁻¹ • p.fst) / (n : ℂ) + a5 f.1 (g⁻¹ • p.snd) / (n : ℂ)
      rw [a44, a44] }
  have hcomp_id : ∀ f : (a19 n).toSubmodule, uMinusToPlus (uPlusToMinus f) = f := by
    intro f
    rcases a33.mp f.2 with ⟨b, hb0, hb⟩
    have hfeq : f.1 = fun q => b q.fst + b q.snd := funext hb
    have h1 : (uPlusToMinus f).1 = fun q => b q.fst - b q.snd := funext fun q => by
      change a5 f.1 q.fst / ((n - 2 : ℕ) : ℂ) - a5 f.1 q.snd / ((n - 2 : ℕ) : ℂ) =
        b q.fst - b q.snd
      rw [hfeq, a23 (by omega) hb0, a23 (by omega) hb0,
        mul_div_cancel_left₀ _ hnm2, mul_div_cancel_left₀ _ hnm2]
    apply Subtype.ext; funext p
    change a5 (uPlusToMinus f).1 p.fst / (n : ℂ) +
        a5 (uPlusToMinus f).1 p.snd / (n : ℂ) = f.1 p
    rw [h1, a30 hb0, a30 hb0,
      mul_div_cancel_left₀ _ hn0, mul_div_cancel_left₀ _ hn0, hb p]
  have hpos12 : 1 ≤ Module.finrank ℂ
      (IntertwiningMap (a19 n).toRepresentation
        (a21 n).toRepresentation) := by
    have : FiniteDimensional ℂ (IntertwiningMap (a19 n).toRepresentation
        (a21 n).toRepresentation) := a9 _ _
    have hpos1 : 0 < Module.finrank ℂ (a19 n).toSubmodule := hdim_pos 1
    obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos1
    exact a40 (x := uPlusToMinus) fun h0 => by
      have hu0 : uPlusToMinus v = 0 :=
        congrArg (fun F : IntertwiningMap (a19 n).toRepresentation
          (a21 n).toRepresentation => F v) h0
      have hv0 := hcomp_id v
      rw [hu0, map_zero] at hv0
      exact hv hv0.symm
  have hpos21 : 1 ≤ Module.finrank ℂ
      (IntertwiningMap (a21 n).toRepresentation
        (a19 n).toRepresentation) := by
    have : FiniteDimensional ℂ (IntertwiningMap (a21 n).toRepresentation
        (a19 n).toRepresentation) := a9 _ _
    have hpos1 : 0 < Module.finrank ℂ (a19 n).toSubmodule := hdim_pos 1
    obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos1
    exact a40 (x := uMinusToPlus) fun h0 => by
      have hu0 : uMinusToPlus (uPlusToMinus v) = 0 :=
        congrArg (fun F : IntertwiningMap (a21 n).toRepresentation
          (a19 n).toRepresentation => F (uPlusToMinus v)) h0
      rw [hcomp_id v] at hu0
      exact hv hu0
  let d : Fin 5 → Fin 5 → ℕ := fun i j =>
    Module.finrank ℂ (IntertwiningMap (a17 n i).toRepresentation
      (a17 n j).toRepresentation)
  have hsum_le : ∑ i : Fin 5, ∑ j : Fin 5, d i j ≤ 7 := hlow.trans hup
  have h7 : d 0 0 + d 1 1 + d 2 2 + d 3 3 + d 4 4 + d 1 2 + d 2 1 ≤ 7 := by
    have hexpand : ∑ i : Fin 5, ∑ j : Fin 5, d i j =
        (d 0 0 + d 0 1 + d 0 2 + d 0 3 + d 0 4) +
        (d 1 0 + d 1 1 + d 1 2 + d 1 3 + d 1 4) +
        (d 2 0 + d 2 1 + d 2 2 + d 2 3 + d 2 4) +
        (d 3 0 + d 3 1 + d 3 2 + d 3 3 + d 3 4) +
        (d 4 0 + d 4 1 + d 4 2 + d 4 3 + d 4 4) := by
      simp [Fin.sum_univ_five]
    omega
  have hd0 : 1 ≤ d 0 0 := hdiag 0
  have hd1 : 1 ≤ d 1 1 := hdiag 1
  have hd2 : 1 ≤ d 2 2 := hdiag 2
  have hd3 : 1 ≤ d 3 3 := hdiag 3
  have hd4 : 1 ≤ d 4 4 := hdiag 4
  have hd12 : 1 ≤ d 1 2 := hpos12
  have hd21 : 1 ≤ d 2 1 := hpos21
  have hdk_eq : d k k = 1 := by
    have h0 : d 0 0 = 1 := by omega
    have h1 : d 1 1 = 1 := by omega
    have h2 : d 2 2 = 1 := by omega
    have h3 : d 3 3 = 1 := by omega
    have h4 : d 4 4 = 1 := by omega
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact a63 _ hdk_eq
lemma a122 {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V)
    (hirr : ρ.IsIrreducible)
    (hgt : 1 < Module.finrank ℂ V) (hlt : Module.finrank ℂ V < n - 1)
    {v : V} (hv : v ∈ a34 ρ (a8 (Nat.sub_le n 2)).range) :
    v = 0 := by
  by_contra hv0
  set H₂ := (a8 (Nat.sub_le n 2)).range
  let a : Fin n := ⟨n - 2, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  let p₀ : PairNe n := ⟨a, b, hab⟩
  have hH₂_mem : ∀ g : alternatingGroup (Fin n), g ∈ H₂ ↔ g • a = a ∧ g • b = b := by
    intro g
    rw [a47]
    constructor
    · intro h; exact ⟨h a (by dsimp [a]; omega), h b (by dsimp [b]; omega)⟩
    · rintro ⟨ha, hb⟩ i hi
      have hcases : i = a ∨ i = b := by
        have : i.val = n - 2 ∨ i.val = n - 1 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rcases hcases with rfl | rfl
      · exact ha
      · exact hb
  choose g_el hg_el using fun p : PairNe n => a82 (by omega) a b p.fst p.snd hab p.ne
  have hrel : ∀ (g : alternatingGroup (Fin n)) (p : PairNe n),
      ρ g (ρ (g_el p) v) = ρ (g_el (g • p)) v := by
    intro g p
    have hmem : (g_el (g • p))⁻¹ * (g * g_el p) ∈ H₂ := by
      rw [hH₂_mem]
      constructor
      · rw [mul_smul, mul_smul, (hg_el p).1, inv_smul_eq_iff, (hg_el (g • p)).1]; rfl
      · rw [mul_smul, mul_smul, (hg_el p).2, inv_smul_eq_iff, (hg_el (g • p)).2]; rfl
    have hfix := hv _ hmem
    have h1 := congrArg (ρ (g_el (g • p))) hfix
    have h2 : ρ (g_el (g • p)) (ρ ((g_el (g • p))⁻¹ * (g * g_el p)) v) = ρ g (ρ (g_el p) v) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul, Module.End.mul_apply]
    exact h2.symm.trans h1
  let Ψ : IntertwiningMap (a20 (alternatingGroup (Fin n)) (PairNe n)) ρ := {
    toLinearMap := {
      toFun := fun f => ∑ p : PairNe n, f p • ρ (g_el p) v
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [smul_smul, Finset.smul_sum] }
    isIntertwining' := fun g => LinearMap.ext fun f => by
      change ∑ p : PairNe n, f (g⁻¹ • p) • ρ (g_el p) v =
        ρ g (∑ p : PairNe n, f p • ρ (g_el p) v)
      rw [map_sum]
      simp_rw [map_smul, hrel g]
      have heq := Equiv.sum_comp (MulAction.toPerm g)
        (fun p => f (g⁻¹ • p) • ρ (g_el p) v)
      rw [← heq]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [MulAction.toPerm_apply, inv_smul_smul] }
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hev := congrArg (fun F : IntertwiningMap _ _ => F (Pi.single p₀ 1)) h0
    have hsingle : Ψ (Pi.single p₀ 1) = ρ (g_el p₀) v := by
      change ∑ p : PairNe n, (Pi.single p₀ (1 : ℂ) : PairNe n → ℂ) p • ρ (g_el p) v = _
      rw [Finset.sum_eq_single p₀]
      · simp
      · intro p _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ p₀)).elim
    have hgp0 : g_el p₀ ∈ H₂ := (hH₂_mem _).mpr (hg_el p₀)
    rw [hsingle, hv _ hgp0] at hev
    exact hv0 hev
  have hex_k : ∃ k : Fin 5, Ψ.comp (a26 (a17 n k)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΨ_ne
    apply IntertwiningMap.ext; apply LinearMap.ext; intro f
    have hsplit := (a150 (n := n) (by omega) f).symm
    change Ψ f = 0
    rw [hsplit, map_add, map_add, map_add, map_add]
    have hc : ∀ k : Fin 5, Ψ (a87 (by omega) k f).1 = 0 := fun k =>
      congrArg (fun F : IntertwiningMap (a17 n k).toRepresentation ρ =>
        F (a87 (by omega) k f)) (hall k)
    have c0 : Ψ (a18 n f).1 = 0 := hc 0
    have c1 : Ψ (a12 (by omega) f).1 = 0 := hc 1
    have c2 : Ψ (a16 n f).1 = 0 := hc 2
    have c3 : Ψ (a49 (by omega) f).1 = 0 := hc 3
    have c4 : Ψ (a53 (by omega) f).1 = 0 := hc 4
    rw [c0, c1, c2, c3, c4]; simp
  obtain ⟨k, hk_ne⟩ := hex_k
  have hk_irr : (a17 n k).toRepresentation.IsIrreducible :=
    a109 hn k
  have hbij : Function.Bijective (Ψ.comp (a26 (a17 n k))) :=
    (Representation.IsIrreducible.bijective_or_eq_zero _).resolve_right hk_ne
  have hdim_eq : Module.finrank ℂ (a17 n k).toSubmodule = Module.finrank ℂ V :=
    (LinearEquiv.ofBijective (Ψ.comp (a26 (a17 n k))).toLinearMap hbij).finrank_eq
  have hdims := a83 (n := n) (by omega)
  fin_cases k
  · change Module.finrank ℂ (a46 n).toSubmodule = Module.finrank ℂ V at hdim_eq
    rw [a76 (by omega)] at hdim_eq; omega
  · change Module.finrank ℂ (a19 n).toSubmodule = Module.finrank ℂ V at hdim_eq
    rw [a77 (by omega)] at hdim_eq; omega
  · change Module.finrank ℂ (a21 n).toSubmodule = Module.finrank ℂ V at hdim_eq
    rw [a72 (by omega)] at hdim_eq; omega
  · change Module.finrank ℂ (a54 n).toSubmodule = Module.finrank ℂ V at hdim_eq
    have hnn : 2 * (n - 1) + 2 * n ≤ n * (n - 1) := by
      have : 5 ≤ n - 1 := by omega
      nlinarith
    omega
  · change Module.finrank ℂ (a52 n).toSubmodule = Module.finrank ℂ V at hdim_eq
    have hnn : 2 * (n - 1) + 2 * (n - 1) ≤ n * (n - 1) := by
      have : 5 ≤ n - 1 := by omega
      nlinarith
    omega
lemma a43 {n : ℕ} (hn : 5 ≤ n) :
    IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn)
def a45 {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    alternatingGroup (Fin n) :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    rw [mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]; decide⟩
def a48 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) :
    alternatingGroup (Fin n) :=
  a45 a b b c hab hbc
lemma a28 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a48 a b c hab hbc).1 a = b := by
  change Equiv.swap a b (Equiv.swap b c a) = b
  rw [Equiv.swap_apply_of_ne_of_ne hab hca.symm, Equiv.swap_apply_left]
lemma a29 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a48 a b c hab hbc).1 b = c := by
  change Equiv.swap a b (Equiv.swap b c b) = c
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
lemma a36 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) :
    (a48 a b c hab hbc).1 c = a := by
  change Equiv.swap a b (Equiv.swap b c c) = a
  rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
lemma a27 {n : ℕ} {a b c x : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) :
    (a48 a b c hab hbc).1 x = x := by
  change Equiv.swap a b (Equiv.swap b c x) = x
  rw [Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb]
lemma a91 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (a48 a b c hab hbc) ^ 3 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro x
  rw [pow_succ, pow_two]
  change (a48 a b c hab hbc).1 ((a48 a b c hab hbc).1 ((a48 a b c hab hbc).1 x)) = x
  by_cases ha : x = a
  · subst ha; rw [a28 hab hbc hca, a29 hab hbc hca, a36 hab hbc]
  · by_cases hb : x = b
    · subst hb; rw [a29 hab hbc hca, a36 hab hbc, a28 hab hbc hca]
    · by_cases hc : x = c
      · subst hc; rw [a36 hab hbc, a28 hab hbc hca, a29 hab hbc hca]
      · rw [a27 hab hbc ha hb hc, a27 hab hbc ha hb hc,
          a27 hab hbc ha hb hc]
lemma a114 {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    a48 a b c hab hbc ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : alternatingGroup (Fin n) => g.1 a) h
  rw [a28 hab hbc hca] at h1
  exact hab.symm h1
lemma a126 {n : ℕ} (hn : 5 ≤ n)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (h12 : a₁ ≠ b₁) (h23 : b₁ ≠ c₁) (h31 : c₁ ≠ a₁)
    (k12 : a₂ ≠ b₂) (k23 : b₂ ≠ c₂) (k31 : c₂ ≠ a₂) :
    ∃ u : alternatingGroup (Fin n),
      u * a48 a₁ b₁ c₁ h12 h23 * u⁻¹ = a48 a₂ b₂ c₂ k12 k23 := by
  obtain ⟨u, hu1, hu2, hu3⟩ :=
    a59 hn a₁ b₁ c₁ a₂ b₂ c₂ h12 h31.symm h23 k12 k31.symm k23
  refine ⟨u, Subtype.ext <| Equiv.ext fun x => ?_⟩
  change u.1 ((a48 a₁ b₁ c₁ h12 h23).1 (u⁻¹.1 x)) = (a48 a₂ b₂ c₂ k12 k23).1 x
  have hu1' : u.1 a₁ = a₂ := hu1
  have hu2' : u.1 b₁ = b₂ := hu2
  have hu3' : u.1 c₁ = c₂ := hu3
  have hi1 : u⁻¹.1 a₂ = a₁ := by rw [← hu1']; exact Equiv.symm_apply_apply u.1 a₁
  have hi2 : u⁻¹.1 b₂ = b₁ := by rw [← hu2']; exact Equiv.symm_apply_apply u.1 b₁
  have hi3 : u⁻¹.1 c₂ = c₁ := by rw [← hu3']; exact Equiv.symm_apply_apply u.1 c₁
  by_cases ha : x = a₂
  · subst ha; rw [hi1, a28 h12 h23 h31, hu2', a28 k12 k23 k31]
  · by_cases hb : x = b₂
    · subst hb; rw [hi2, a29 h12 h23 h31, hu3', a29 k12 k23 k31]
    · by_cases hc : x = c₂
      · subst hc; rw [hi3, a36 h12 h23, hu1', a36 k12 k23]
      · have hxa : u⁻¹.1 x ≠ a₁ := fun h => ha (by rw [← hu1', ← h]; exact (Equiv.apply_symm_apply u.1 x).symm)
        have hxb : u⁻¹.1 x ≠ b₁ := fun h => hb (by rw [← hu2', ← h]; exact (Equiv.apply_symm_apply u.1 x).symm)
        have hxc : u⁻¹.1 x ≠ c₁ := fun h => hc (by rw [← hu3', ← h]; exact (Equiv.apply_symm_apply u.1 x).symm)
        rw [a27 h12 h23 hxa hxb hxc, a27 k12 k23 ha hb hc]
        exact Equiv.apply_symm_apply u.1 x
lemma a60 {n : ℕ} {a b c d e : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (hde : d ≠ e)
    (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) :
    a45 a b d e hab hde * a48 a b c hab hbc =
      (a48 a b c hab hbc) ^ 2 * a45 a b d e hab hde := by
  have hs_a : (a45 a b d e hab hde).1 a = b := by
    change Equiv.swap a b (Equiv.swap d e a) = b
    rw [Equiv.swap_apply_of_ne_of_ne had hae, Equiv.swap_apply_left]
  have hs_b : (a45 a b d e hab hde).1 b = a := by
    change Equiv.swap a b (Equiv.swap d e b) = a
    rw [Equiv.swap_apply_of_ne_of_ne hbd hbe, Equiv.swap_apply_right]
  have hs_c : (a45 a b d e hab hde).1 c = c := by
    change Equiv.swap a b (Equiv.swap d e c) = c
    rw [Equiv.swap_apply_of_ne_of_ne hcd hce, Equiv.swap_apply_of_ne_of_ne hca hbc.symm]
  apply Subtype.ext; apply Equiv.ext; intro x
  rw [pow_two]
  change (a45 a b d e hab hde).1 ((a48 a b c hab hbc).1 x) =
    (a48 a b c hab hbc).1 ((a48 a b c hab hbc).1 ((a45 a b d e hab hde).1 x))
  by_cases ha : x = a
  · subst ha
    rw [a28 hab hbc hca, hs_b, hs_a, a29 hab hbc hca,
      a36 hab hbc]
  · by_cases hb : x = b
    · subst hb
      rw [a29 hab hbc hca, hs_c, hs_b, a28 hab hbc hca,
        a29 hab hbc hca]
    · by_cases hc : x = c
      · subst hc
        rw [a36 hab hbc, hs_a, hs_c, a36 hab hbc,
          a28 hab hbc hca]
      · rw [a27 hab hbc ha hb hc]
        have hsx_a : (a45 a b d e hab hde).1 x ≠ a := fun h => by
          have := (a45 a b d e hab hde).1.injective (h.trans hs_b.symm); exact hb this
        have hsx_b : (a45 a b d e hab hde).1 x ≠ b := fun h => by
          have := (a45 a b d e hab hde).1.injective (h.trans hs_a.symm); exact ha this
        have hsx_c : (a45 a b d e hab hde).1 x ≠ c := fun h => by
          have := (a45 a b d e hab hde).1.injective (h.trans hs_c.symm); exact hc this
        rw [a27 hab hbc hsx_a hsx_b hsx_c,
          a27 hab hbc hsx_a hsx_b hsx_c]
lemma a141 {n : ℕ} (hn : 4 ≤ n) :
    ∃ x y : alternatingGroup (Fin n), x * y ≠ y * x := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  let f3 : Fin n := ⟨3, by omega⟩
  have h01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have h12 : f1 ≠ f2 := by simp [f1, f2, Fin.ext_iff]
  have h20 : f2 ≠ f0 := by simp [f2, f0, Fin.ext_iff]
  have h13 : f1 ≠ f3 := by simp [f1, f3, Fin.ext_iff]
  have h30 : f3 ≠ f0 := by simp [f3, f0, Fin.ext_iff]
  have h23 : f2 ≠ f3 := by simp [f2, f3, Fin.ext_iff]
  refine ⟨a48 f0 f1 f2 h01 h12, a48 f0 f1 f3 h01 h13, fun h => ?_⟩
  have h0 := congrArg (fun g : alternatingGroup (Fin n) => g.1 f0) h
  change (a48 f0 f1 f2 h01 h12).1 ((a48 f0 f1 f3 h01 h13).1 f0) =
    (a48 f0 f1 f3 h01 h13).1 ((a48 f0 f1 f2 h01 h12).1 f0) at h0
  rw [a28 h01 h13 h30, a29 h01 h12 h20,
    a28 h01 h12 h20, a29 h01 h13 h30] at h0
  exact h23 h0
def a51 : alternatingGroup (Fin 4) := a45 0 1 2 3 (by decide) (by decide)
def a58 : alternatingGroup (Fin 4) := a45 0 2 1 3 (by decide) (by decide)
def a131 : alternatingGroup (Fin 4) := a51 * a58
def a4_c : alternatingGroup (Fin 4) := a48 0 1 2 (by decide) (by decide)
lemma a165 :
    a51 * a51 = 1 ∧ a58 * a58 = 1 ∧ a51 * a58 = a58 * a51 ∧
    a4_c ^ 3 = 1 ∧ a4_c * a51 = a131 * a4_c ∧ a4_c * a131 = a58 * a4_c ∧
    a4_c * a58 = a51 * a4_c ∧ a51 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · exact a91 (by decide) (by decide) (by decide)
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · apply Subtype.ext; ext x; fin_cases x <;> decide
  · intro h
    have h0 := congrArg (fun g : alternatingGroup (Fin 4) => g.1 0) h
    exact absurd h0 (by decide)
lemma a156 (g : alternatingGroup (Fin 4)) :
    g ∈ Subgroup.closure ({a51, a58, a4_c} : Set (alternatingGroup (Fin 4))) := by
  set S := Subgroup.closure ({a51, a58, a4_c} : Set (alternatingGroup (Fin 4)))
  have ha1 : a51 ∈ S := Subgroup.subset_closure (by simp)
  have ha2 : a58 ∈ S := Subgroup.subset_closure (by simp)
  have hc : a4_c ∈ S := Subgroup.subset_closure (by simp)
  have ha3 : a131 ∈ S := S.mul_mem ha1 ha2
  have hex_v : ∃ v : alternatingGroup (Fin 4), v ∈ S ∧ v.1 3 = g.1 3 := by
    generalize h3 : g.1 3 = j
    fin_cases j
    · exact ⟨a131, ha3, by decide⟩
    · exact ⟨a58, ha2, by decide⟩
    · exact ⟨a51, ha1, by decide⟩
    · exact ⟨1, S.one_mem, by decide⟩
  obtain ⟨v, hvS, hv3⟩ := hex_v
  set h := v⁻¹ * g
  have hh3 : h.1 3 = 3 := by
    change v.1.symm (g.1 3) = 3
    rw [← hv3]; exact Equiv.symm_apply_apply v.1 3
  have hh0_ne3 : h.1 0 ≠ 3 := fun heq => by
    have := h.1.injective (heq.trans hh3.symm)
    exact absurd this (by decide)
  have hex_k : ∃ k : ℕ, (a4_c ^ k).1 0 = h.1 0 ∧ (a4_c ^ k).1 3 = 3 := by
    generalize h0 : h.1 0 = j
    fin_cases j
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact (hh0_ne3 h0).elim
  obtain ⟨k, hk0, hk3⟩ := hex_k
  set u := (a4_c ^ k)⁻¹ * h
  have hu0 : u.1 0 = 0 := by
    change (a4_c ^ k).1.symm (h.1 0) = 0
    rw [← hk0]; exact Equiv.symm_apply_apply (a4_c ^ k).1 0
  have hu3 : u.1 3 = 3 := by
    change (a4_c ^ k).1.symm (h.1 3) = 3
    conv_lhs => rw [hh3, ← hk3]
    exact Equiv.symm_apply_apply (a4_c ^ k).1 3
  have hu_one : u = 1 := by
    have hu1_cases : u.1 1 = 1 ∨ u.1 1 = 2 := by
      generalize h1 : u.1 1 = j
      fin_cases j
      · exfalso; exact absurd (u.1.injective (h1.trans hu0.symm)) (by decide)
      · left; rfl
      · right; rfl
      · exfalso; exact absurd (u.1.injective (h1.trans hu3.symm)) (by decide)
    have hu2_cases : u.1 2 = 1 ∨ u.1 2 = 2 := by
      generalize h2 : u.1 2 = j
      fin_cases j
      · exfalso; exact absurd (u.1.injective (h2.trans hu0.symm)) (by decide)
      · left; rfl
      · right; rfl
      · exfalso; exact absurd (u.1.injective (h2.trans hu3.symm)) (by decide)
    rcases hu1_cases with hu1 | hu1
    · have hu2 : u.1 2 = 2 := by
        rcases hu2_cases with h2 | h2
        · exfalso; exact absurd (u.1.injective (h2.trans hu1.symm)) (by decide)
        · exact h2
      apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x
      · exact hu0
      · exact hu1
      · exact hu2
      · exact hu3
    · exfalso
      have hu2 : u.1 2 = 1 := by
        rcases hu2_cases with h2 | h2
        · exact h2
        · exfalso; exact absurd (u.1.injective (h2.trans hu1.symm)) (by decide)
      have heq_swap : u.1 = Equiv.swap (1 : Fin 4) 2 := by
        apply Equiv.ext; intro x; fin_cases x
        · change u.1 0 = Equiv.swap (1 : Fin 4) 2 0; rw [hu0]; decide
        · simpa using hu1
        · simpa using hu2
        · change u.1 3 = Equiv.swap (1 : Fin 4) 2 3; rw [hu3]; decide
      have hsign : Equiv.Perm.sign u.1 = 1 := mem_alternatingGroup.mp u.2
      rw [heq_swap, Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)] at hsign
      exact absurd hsign (by decide)
  have hg_eq : g = v * a4_c ^ k := by
    have h1 : (a4_c ^ k)⁻¹ * (v⁻¹ * g) = 1 := hu_one
    calc g = v * (a4_c ^ k * ((a4_c ^ k)⁻¹ * (v⁻¹ * g))) := by group
      _ = v * (a4_c ^ k * 1) := by rw [h1]
      _ = v * a4_c ^ k := by rw [mul_one]
  rw [hg_eq]
  exact S.mul_mem hvS (S.pow_mem hc k)
lemma a98 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (alternatingGroup (Fin 4)) V) {v : V}
    (h1 : σ a51 v = v) (h2 : σ a58 v = v) (hc : σ a4_c v = v) :
    ∀ g : alternatingGroup (Fin 4), σ g v = v := by
  let K : Subgroup (alternatingGroup (Fin 4)) := {
    carrier := {g | σ g v = v}
    one_mem' := by simp
    mul_mem' := fun {x y} hx hy => by
      change σ (x * y) v = v
      rw [map_mul, Module.End.mul_apply, hy, hx]
    inv_mem' := fun {x} hx => by
      change σ x⁻¹ v = v
      have := congrArg (σ x⁻¹) hx
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
      exact this.symm }
  have hle : Subgroup.closure ({a51, a58, a4_c} : Set (alternatingGroup (Fin 4))) ≤ K := by
    rw [Subgroup.closure_le]
    rintro g (rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact hc
  intro g
  exact hle (a156 g)
def a10 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2
lemma a96 : a10 ^ 2 + a10 + 1 = 0 := by
  unfold a10
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  ring_nf
  rw [Complex.I_sq, h3]
  ring
lemma a38 : a10 ^ 3 = 1 := by
  have h := a96
  linear_combination (a10 - 1) * h
lemma a153 : a10.re = -1 / 2 := by
  unfold a10
  simp [Complex.div_ofNat_re, Complex.add_re, Complex.mul_re]
lemma a162 : (a10 ^ 2).re = -1 / 2 := by
  have h : a10 ^ 2 = -a10 - 1 := by linear_combination a96
  rw [h, Complex.sub_re, Complex.neg_re, Complex.one_re, a153]
  ring
lemma a160 : a10 ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [a153, Complex.one_re] at this
  linarith
lemma a136 : a10 ≠ a10 ^ 2 := by
  intro h
  have h0 : a10 * (a10 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h0 with h1 | h1
  · have := a38; rw [h1] at this; norm_num at this
  · exact a160 (sub_eq_zero.mp h1)
lemma a119 {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = a10 ∨ z = a10 ^ 2 := by
  have hfac : (z - 1) * (z - a10) * (z - a10 ^ 2) = 0 := by
    have h1 := a96
    have h2 := a38
    linear_combination hz - (z - 1) * z * h1 + (z - 1) * h2
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; left; exact sub_eq_zero.mp h2
  · right; right; exact sub_eq_zero.mp h3
lemma a145 {α β : ℂ} (hα : α ^ 3 = 1) (hβ : β ^ 3 = 1) (hsum : α + β = 2) :
    α = 1 ∧ β = 1 := by
  have hre : α.re + β.re = 2 := by
    have := congrArg Complex.re hsum
    simpa [Complex.add_re] using this
  rcases a119 hα with rfl | rfl | rfl <;>
    rcases a119 hβ with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  all_goals
    simp only [Complex.one_re, a153, a162] at hre
    linarith
lemma a68 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P A : Module.End ℂ V) (hP : P * P = P) :
    LinearMap.trace ℂ V (P * A) =
      LinearMap.trace ℂ (LinearMap.range P)
        (P.rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range P).subtype) := by
  have hPAP : LinearMap.trace ℂ V (P * A) = LinearMap.trace ℂ V (P * A * P) := by
    calc LinearMap.trace ℂ V (P * A)
        = LinearMap.trace ℂ V (P * (P * A)) := by rw [← mul_assoc, hP]
      _ = LinearMap.trace ℂ V ((P * A) * P) := LinearMap.trace_mul_comm ℂ P (P * A)
  have hcomp : P * A * P =
      (LinearMap.range P).subtype ∘ₗ
        ((P.rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range P).subtype) ∘ₗ P.rangeRestrict) := by
    ext v; rfl
  have hri : P.rangeRestrict ∘ₗ (LinearMap.range P).subtype = LinearMap.id := by
    ext ⟨v, x, rfl⟩
    exact congrArg (fun f : Module.End ℂ V => f x) hP
  rw [hPAP, hcomp, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hri, LinearMap.comp_id]
lemma a32 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : Module.End ℂ V) (hP : P * P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have h := a68 P 1 hP
  rw [mul_one] at h
  have hri : P.rangeRestrict ∘ₗ (1 : Module.End ℂ V) ∘ₗ (LinearMap.range P).subtype =
      LinearMap.id := by
    ext ⟨v, x, rfl⟩
    exact congrArg (fun f : Module.End ℂ V => f x) hP
  rw [h, hri, LinearMap.trace_id]
lemma a31 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {P A : Module.End ℂ V} (hP : P * P = P) (h0 : P * A * P = 0) :
    LinearMap.trace ℂ V (P * A) = 0 := by
  calc LinearMap.trace ℂ V (P * A)
      = LinearMap.trace ℂ V (P * (P * A)) := by rw [← mul_assoc, hP]
    _ = LinearMap.trace ℂ V ((P * A) * P) := LinearMap.trace_mul_comm ℂ P (P * A)
    _ = 0 := by rw [h0, map_zero]
lemma a81 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {P A : Module.End ℂ V} {c : ℂ} (hP : P * P = P)
    (hA : ∀ v ∈ LinearMap.range P, A v = c • v) :
    LinearMap.trace ℂ V (P * A) = c * (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hPAP : P * A * P = c • P := by
    ext v
    change P (A (P v)) = c • P v
    rw [hA (P v) ⟨v, rfl⟩, map_smul]
    exact congrArg (c • ·) (congrArg (fun f : Module.End ℂ V => f v) hP)
  calc LinearMap.trace ℂ V (P * A)
      = LinearMap.trace ℂ V (P * (P * A)) := by rw [← mul_assoc, hP]
    _ = LinearMap.trace ℂ V ((P * A) * P) := LinearMap.trace_mul_comm ℂ P (P * A)
    _ = c * (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
        rw [hPAP, map_smul, smul_eq_mul, a32 P hP]
lemma a128 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (u g : G) :
    LinearMap.trace ℂ V (ρ (u * g * u⁻¹)) = LinearMap.trace ℂ V (ρ g) := by
  rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm ℂ, ← mul_assoc, ← map_mul ρ, ← map_mul ρ,
    inv_mul_cancel, one_mul]
lemma a22 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {P : Module.End ℂ V} (h : Module.finrank ℂ (LinearMap.range P) = 0) :
    P = 0 := by
  have hbot : LinearMap.range P = ⊥ := (Submodule.finrank_eq_zero (R := ℂ)).mp h
  ext v
  have hv : P v ∈ (⊥ : Submodule ℂ V) := by rw [← hbot]; exact ⟨v, rfl⟩
  exact hv
def a25 {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) :
    Module.End ℂ V :=
  ((1 : ℂ) / 3) • (1 + T + T ^ 2)
def a14 {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) :
    Module.End ℂ V :=
  ((1 : ℂ) / 3) • (1 + a10 ^ 2 • T + a10 • T ^ 2)
def a11 {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) :
    Module.End ℂ V :=
  ((1 : ℂ) / 3) • (1 + a10 • T + a10 ^ 2 • T ^ 2)
lemma a115 {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) :
    a25 T + a14 T + a11 T = 1 := by
  have hw := a96
  ext v
  simp only [a25, a14, a11, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  have h1 : ((1 : ℂ) / 3) • (v + T v + (T ^ 2) v) +
      ((1 : ℂ) / 3) • (v + a10 ^ 2 • T v + a10 • (T ^ 2) v) +
      ((1 : ℂ) / 3) • (v + a10 • T v + a10 ^ 2 • (T ^ 2) v) =
      (((1 : ℂ) / 3) * (1 + 1 + 1)) • v +
      (((1 : ℂ) / 3) * (1 + a10 ^ 2 + a10)) • T v +
      (((1 : ℂ) / 3) * (1 + a10 + a10 ^ 2)) • (T ^ 2) v := by
    module
  rw [h1]
  have c1 : ((1 : ℂ) / 3) * (1 + 1 + 1) = 1 := by norm_num
  have c2 : ((1 : ℂ) / 3) * (1 + a10 ^ 2 + a10) = 0 := by linear_combination hw / 3
  have c3 : ((1 : ℂ) / 3) * (1 + a10 + a10 ^ 2) = 0 := by linear_combination hw / 3
  rw [c1, c2, c3, one_smul, zero_smul, zero_smul, add_zero, add_zero]
lemma a130 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) :
    T * a25 T = a25 T ∧ a25 T * T = a25 T := by
  have hT3 : T * T ^ 2 = 1 := by rw [← pow_succ', hT]
  have hT3' : T ^ 2 * T = 1 := by rw [← pow_succ, hT]
  have hT2 : T * T = T ^ 2 := (sq T).symm
  constructor
  · simp only [a25, Algebra.mul_smul_comm, mul_add, mul_one, hT2, hT3]
    congr 1; abel
  · simp only [a25, Algebra.smul_mul_assoc, add_mul, one_mul, hT2, hT3']
    congr 1; abel
lemma a143 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) :
    T * a14 T = a10 • a14 T ∧ a14 T * T = a10 • a14 T := by
  have hT3 : T * T ^ 2 = 1 := by rw [← pow_succ', hT]
  have hT3' : T ^ 2 * T = 1 := by rw [← pow_succ, hT]
  have hT2 : T * T = T ^ 2 := (sq T).symm
  have hw3 : a10 * a10 ^ 2 = 1 := by linear_combination a38
  have hw2 : a10 * a10 = a10 ^ 2 := (sq a10).symm
  constructor
  · simp only [a14, Algebra.mul_smul_comm, mul_add, mul_one, hT2, hT3]
    rw [smul_comm a10 ((1 : ℂ) / 3)]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, hw3, hw2, one_smul]
    abel
  · simp only [a14, Algebra.smul_mul_assoc, add_mul, one_mul, hT2, hT3']
    rw [smul_comm a10 ((1 : ℂ) / 3)]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, hw3, hw2, one_smul]
    abel
lemma a134 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) :
    T * a11 T = a10 ^ 2 • a11 T ∧ a11 T * T = a10 ^ 2 • a11 T := by
  have hT3 : T * T ^ 2 = 1 := by rw [← pow_succ', hT]
  have hT3' : T ^ 2 * T = 1 := by rw [← pow_succ, hT]
  have hT2 : T * T = T ^ 2 := (sq T).symm
  have hw3 : a10 ^ 2 * a10 = 1 := by linear_combination a38
  have hw4 : a10 ^ 2 * a10 ^ 2 = a10 := by linear_combination a10 * a38
  constructor
  · simp only [a11, Algebra.mul_smul_comm, mul_add, mul_one, hT2, hT3]
    rw [smul_comm (a10 ^ 2) ((1 : ℂ) / 3)]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, hw3, hw4, one_smul]
    abel
  · simp only [a11, Algebra.smul_mul_assoc, add_mul, one_mul, hT2, hT3']
    rw [smul_comm (a10 ^ 2) ((1 : ℂ) / 3)]
    congr 1
    rw [smul_add, smul_add, smul_smul, smul_smul, hw3, hw4, one_smul]
    abel
lemma a101 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) :
    a25 T * a25 T = a25 T ∧
    a14 T * a14 T = a14 T ∧
    a11 T * a11 T = a11 T := by
  have h1 := (a130 hT).1
  have hw := (a143 hT).1
  have hw2 := (a134 hT).1
  have h1_sq : T ^ 2 * a25 T = a25 T := by rw [sq, mul_assoc, h1, h1]
  have hw_sq : T ^ 2 * a14 T = a10 ^ 2 • a14 T := by
    rw [sq, mul_assoc, hw, Algebra.mul_smul_comm, hw, smul_smul, sq]
  have hw2_sq : T ^ 2 * a11 T = a10 • a11 T := by
    rw [sq, mul_assoc, hw2, Algebra.mul_smul_comm, hw2, smul_smul]
    have h4 : a10 ^ 2 * a10 ^ 2 = a10 := by linear_combination a10 * a38
    rw [h4]
  have hcw : a10 ^ 2 * a10 = 1 := by linear_combination a38
  have hcw' : a10 * a10 ^ 2 = 1 := by linear_combination a38
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => arg 1; rw [a25]
    rw [Algebra.smul_mul_assoc, add_mul, add_mul, one_mul, h1, h1_sq]
    ext v; simp; module
  · conv_lhs => arg 1; rw [a14]
    rw [Algebra.smul_mul_assoc, add_mul, add_mul, one_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hw, hw_sq, smul_smul, smul_smul, hcw, hcw',
      one_smul]
    ext v; simp; module
  · conv_lhs => arg 1; rw [a11]
    rw [Algebra.smul_mul_assoc, add_mul, add_mul, one_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hw2, hw2_sq, smul_smul, smul_smul, hcw', hcw,
      one_smul]
    ext v; simp; module
lemma a85 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) (v : V) :
    v ∈ LinearMap.range (a25 T) ↔ T v = v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f : Module.End ℂ V => f x) (a130 hT).1
  · intro hv
    refine ⟨v, ?_⟩
    have hv2 : (T ^ 2) v = v := by rw [sq, Module.End.mul_apply, hv, hv]
    simp only [a25, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hv, hv2]
    module
lemma a42 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) (v : V) :
    v ∈ LinearMap.range (a14 T) ↔ T v = a10 • v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f : Module.End ℂ V => f x) (a143 hT).1
  · intro hv
    refine ⟨v, ?_⟩
    have hv2 : (T ^ 2) v = a10 ^ 2 • v := by
      rw [sq, Module.End.mul_apply, hv, map_smul, hv, smul_smul, sq]
    have hcw : a10 ^ 2 * a10 = 1 := by linear_combination a38
    have hcw' : a10 * a10 ^ 2 = 1 := by linear_combination a38
    simp only [a14, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hv, hv2,
      smul_smul, hcw, hcw', one_smul]
    module
lemma a39 {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) (v : V) :
    v ∈ LinearMap.range (a11 T) ↔ T v = a10 ^ 2 • v := by
  constructor
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f : Module.End ℂ V => f x) (a134 hT).1
  · intro hv
    refine ⟨v, ?_⟩
    have hv2 : (T ^ 2) v = a10 • v := by
      rw [sq, Module.End.mul_apply, hv, map_smul, hv, smul_smul]
      have h4 : a10 ^ 2 * a10 ^ 2 = a10 := by linear_combination a10 * a38
      rw [h4]
    have hcw : a10 ^ 2 * a10 = 1 := by linear_combination a38
    have hcw' : a10 * a10 ^ 2 = 1 := by linear_combination a38
    simp only [a11, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hv, hv2,
      smul_smul, hcw, hcw', one_smul]
    module
lemma a104 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} (hT : T ^ 3 = 1) :
    Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.range (a25 T)) +
      Module.finrank ℂ (LinearMap.range (a14 T)) +
      Module.finrank ℂ (LinearMap.range (a11 T)) := by
  have hid := a101 hT
  have htr : LinearMap.trace ℂ V (a25 T + a14 T + a11 T) =
      LinearMap.trace ℂ V 1 := congrArg (LinearMap.trace ℂ V) (a115 T)
  rw [map_add, map_add, a32 _ hid.1, a32 _ hid.2.1,
    a32 _ hid.2.2, LinearMap.trace_one] at htr
  exact_mod_cast htr.symm
lemma a94 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T S S_inv : Module.End ℂ V} (hT : T ^ 3 = 1)
    (hSS : S * S_inv = 1) (hSS' : S_inv * S = 1) (hST : S * T = T ^ 2 * S) :
    (∀ v ∈ LinearMap.range (a14 T), S v ∈ LinearMap.range (a11 T)) ∧
    (∀ v ∈ LinearMap.range (a11 T), S_inv v ∈ LinearMap.range (a14 T)) ∧
    Module.finrank ℂ (LinearMap.range (a14 T)) =
      Module.finrank ℂ (LinearMap.range (a11 T)) ∧
    (T ≠ 1 → 1 ≤ Module.finrank ℂ (LinearMap.range (a14 T))) ∧
    LinearMap.trace ℂ V T =
      (Module.finrank ℂ (LinearMap.range (a25 T)) : ℂ) -
        (Module.finrank ℂ (LinearMap.range (a14 T)) : ℂ) := by
  have hTS : T * S = S * T ^ 2 := by
    have h1 : T * (S * T) = T * (T ^ 2 * S) := congrArg (T * ·) hST
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', hT, one_mul] at h1
    calc T * S = (T * S) * 1 := (mul_one _).symm
      _ = (T * S) * (T * T ^ 2) := by rw [← pow_succ', hT]
      _ = (T * S * T) * T ^ 2 := by simp only [mul_assoc]
      _ = S * T ^ 2 := by rw [h1]
  have hTSinv : T * S_inv = S_inv * T ^ 2 := by
    calc T * S_inv = 1 * (T * S_inv) := (one_mul _).symm
      _ = (S_inv * S) * (T * S_inv) := by rw [hSS']
      _ = S_inv * ((S * T) * S_inv) := by simp only [mul_assoc]
      _ = S_inv * ((T ^ 2 * S) * S_inv) := by rw [hST]
      _ = S_inv * (T ^ 2 * (S * S_inv)) := by simp only [mul_assoc]
      _ = S_inv * T ^ 2 := by rw [hSS, mul_one]
  have hS_map : ∀ v ∈ LinearMap.range (a14 T), S v ∈ LinearMap.range (a11 T) := by
    intro v hv
    rw [a42 hT] at hv
    rw [a39 hT]
    have hv2 : (T ^ 2) v = a10 ^ 2 • v := by
      rw [sq, Module.End.mul_apply, hv, map_smul, hv, smul_smul, sq]
    calc T (S v) = (T * S) v := rfl
      _ = (S * T ^ 2) v := by rw [hTS]
      _ = S ((T ^ 2) v) := rfl
      _ = a10 ^ 2 • S v := by rw [hv2, map_smul]
  have hSinv_map : ∀ v ∈ LinearMap.range (a11 T), S_inv v ∈ LinearMap.range (a14 T) := by
    intro v hv
    rw [a39 hT] at hv
    rw [a42 hT]
    have hv2 : (T ^ 2) v = a10 • v := by
      rw [sq, Module.End.mul_apply, hv, map_smul, hv, smul_smul]
      have h4 : a10 ^ 2 * a10 ^ 2 = a10 := by linear_combination a10 * a38
      rw [h4]
    calc T (S_inv v) = (T * S_inv) v := rfl
      _ = (S_inv * T ^ 2) v := by rw [hTSinv]
      _ = S_inv ((T ^ 2) v) := rfl
      _ = a10 • S_inv v := by rw [hv2, map_smul]
  let e : LinearMap.range (a14 T) ≃ₗ[ℂ] LinearMap.range (a11 T) := {
    toFun := fun x => ⟨S x.1, hS_map x.1 x.2⟩
    map_add' := fun _ _ => Subtype.ext (map_add S _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul S _ _)
    invFun := fun y => ⟨S_inv y.1, hSinv_map y.1 y.2⟩
    left_inv := fun x => Subtype.ext (congrArg (fun f : Module.End ℂ V => f x.1) hSS')
    right_inv := fun y => Subtype.ext (congrArg (fun f : Module.End ℂ V => f y.1) hSS) }
  have hdim_eq : Module.finrank ℂ (LinearMap.range (a14 T)) =
      Module.finrank ℂ (LinearMap.range (a11 T)) := e.finrank_eq
  have hne1 : T ≠ 1 → 1 ≤ Module.finrank ℂ (LinearMap.range (a14 T)) := by
    intro hT1
    by_contra hlt
    have hw0 : Module.finrank ℂ (LinearMap.range (a14 T)) = 0 := by omega
    have hw20 : Module.finrank ℂ (LinearMap.range (a11 T)) = 0 := by omega
    have hPw : a14 T = 0 := a22 hw0
    have hPw2 : a11 T = 0 := a22 hw20
    have hP1 : a25 T = 1 := by
      have hs := a115 T
      rw [hPw, hPw2, add_zero, add_zero] at hs
      exact hs
    apply hT1
    calc T = T * 1 := (mul_one T).symm
      _ = T * a25 T := by rw [hP1]
      _ = a25 T := (a130 hT).1
      _ = 1 := hP1
  have htr : LinearMap.trace ℂ V T =
      (Module.finrank ℂ (LinearMap.range (a25 T)) : ℂ) -
        (Module.finrank ℂ (LinearMap.range (a14 T)) : ℂ) := by
    have hid := a101 hT
    have hTeq : T = a25 T + a10 • a14 T + a10 ^ 2 • a11 T := by
      calc T = T * 1 := (mul_one T).symm
        _ = T * (a25 T + a14 T + a11 T) := by rw [a115 T]
        _ = T * a25 T + T * a14 T + T * a11 T := by simp only [mul_add]
        _ = a25 T + a10 • a14 T + a10 ^ 2 • a11 T := by
            rw [(a130 hT).1, (a143 hT).1, (a134 hT).1]
    conv_lhs => rw [hTeq]
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      a32 _ hid.1, a32 _ hid.2.1, a32 _ hid.2.2, hdim_eq]
    have hw := a96
    linear_combination (Module.finrank ℂ (LinearMap.range (a11 T)) : ℂ) * hw
  exact ⟨hS_map, hSinv_map, hdim_eq, hne1, htr⟩
lemma a89 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T A : Module.End ℂ V} (hT : T ^ 3 = 1) (hAT : A * T = T * A) :
    (∀ v ∈ LinearMap.range (a25 T), A v ∈ LinearMap.range (a25 T)) ∧
    (∀ v ∈ LinearMap.range (a14 T), A v ∈ LinearMap.range (a14 T)) ∧
    (∀ v ∈ LinearMap.range (a11 T), A v ∈ LinearMap.range (a11 T)) ∧
    LinearMap.trace ℂ V A =
      LinearMap.trace ℂ (LinearMap.range (a25 T))
        ((a25 T).rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range (a25 T)).subtype) +
      LinearMap.trace ℂ (LinearMap.range (a14 T))
        ((a14 T).rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range (a14 T)).subtype) +
      LinearMap.trace ℂ (LinearMap.range (a11 T))
        ((a11 T).rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range (a11 T)).subtype) := by
  have h1 : ∀ v ∈ LinearMap.range (a25 T), A v ∈ LinearMap.range (a25 T) := by
    intro v hv
    rw [a85 hT] at hv ⊢
    calc T (A v) = (T * A) v := rfl
      _ = (A * T) v := by rw [← hAT]
      _ = A (T v) := rfl
      _ = A v := by rw [hv]
  have hw : ∀ v ∈ LinearMap.range (a14 T), A v ∈ LinearMap.range (a14 T) := by
    intro v hv
    rw [a42 hT] at hv ⊢
    calc T (A v) = (T * A) v := rfl
      _ = (A * T) v := by rw [← hAT]
      _ = A (T v) := rfl
      _ = a10 • A v := by rw [hv, map_smul]
  have hw2 : ∀ v ∈ LinearMap.range (a11 T), A v ∈ LinearMap.range (a11 T) := by
    intro v hv
    rw [a39 hT] at hv ⊢
    calc T (A v) = (T * A) v := rfl
      _ = (A * T) v := by rw [← hAT]
      _ = A (T v) := rfl
      _ = a10 ^ 2 • A v := by rw [hv, map_smul]
  have hid := a101 hT
  have htr : LinearMap.trace ℂ V A =
      LinearMap.trace ℂ V (a25 T * A) +
      LinearMap.trace ℂ V (a14 T * A) +
      LinearMap.trace ℂ V (a11 T * A) := by
    conv_lhs => rw [← one_mul A, ← a115 T, add_mul, add_mul, map_add, map_add]
  rw [a68 _ _ hid.1, a68 _ _ hid.2.1,
    a68 _ _ hid.2.2] at htr
  exact ⟨h1, hw, hw2, htr⟩
lemma a144 {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {A₁ A₂ A₃ C : Module.End ℂ W}
    (hA1 : A₁ * A₁ = 1) (hA2 : A₂ * A₂ = 1) (hA12 : A₁ * A₂ = A₂ * A₁) (hA3 : A₃ = A₁ * A₂)
    (hC3 : C ^ 3 = 1)
    (hCA1 : C * A₁ = A₃ * C) (hCA3 : C * A₃ = A₂ * C) (hCA2 : C * A₂ = A₁ * C) :
    let Q₀₀ : Module.End ℂ W := ((1 : ℂ) / 4) • (1 + A₁ + A₂ + A₃)
    (∃ k : ℕ, Module.finrank ℂ W = Module.finrank ℂ (LinearMap.range Q₀₀) + 3 * k ∧
      ((A₁ ≠ 1 ∨ A₂ ≠ 1) → 1 ≤ k)) ∧
    (∀ v : W, v ∈ LinearMap.range Q₀₀ ↔ A₁ v = v ∧ A₂ v = v) ∧
    (Module.finrank ℂ (LinearMap.range Q₀₀) = 0 → LinearMap.trace ℂ W C = 0) ∧
    (Module.finrank ℂ (LinearMap.range Q₀₀) = 1 →
      ∃ c : ℂ, c ^ 3 = 1 ∧ (∀ v ∈ LinearMap.range Q₀₀, C v = c • v) ∧
        LinearMap.trace ℂ W C = c ∧ LinearMap.trace ℂ W (C ^ 2) = c ^ 2) := by
  intro Q₀₀
  let Q₁₀ : Module.End ℂ W := ((1 : ℂ) / 4) • (1 + A₁ - A₂ - A₃)
  let Q₀₁ : Module.End ℂ W := ((1 : ℂ) / 4) • (1 - A₁ + A₂ - A₃)
  let Q₁₁ : Module.End ℂ W := ((1 : ℂ) / 4) • (1 - A₁ - A₂ + A₃)
  have hA3_1 : A₁ * A₃ = A₂ := by rw [hA3, ← mul_assoc, hA1, one_mul]
  have hA3_2 : A₂ * A₃ = A₁ := by rw [hA3, ← mul_assoc, ← hA12, mul_assoc, hA2, mul_one]
  have hA3_3 : A₃ * A₃ = 1 := by
    rw [hA3, mul_assoc, ← mul_assoc A₂ A₁ A₂, ← hA12, mul_assoc A₁ A₂ A₂, hA2, mul_one, hA1]
  have hA3_1' : A₃ * A₁ = A₂ := by rw [hA3, mul_assoc, ← hA12, ← mul_assoc, hA1, one_mul]
  have hA3_2' : A₃ * A₂ = A₁ := by rw [hA3, mul_assoc, hA2, mul_one]
  have hA21 : A₂ * A₁ = A₃ := hA12.symm.trans hA3.symm
  have hsum : Q₀₀ + Q₁₀ + Q₀₁ + Q₁₁ = 1 := by
    ext v
    simp only [Q₀₀, Q₁₀, Q₀₁, Q₁₁, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply]
    module
  have hQ00_mul : A₁ * Q₀₀ = Q₀₀ ∧ A₂ * Q₀₀ = Q₀₀ ∧ A₃ * Q₀₀ = Q₀₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Q₀₀, Algebra.mul_smul_comm, mul_add, mul_one, hA1, ← hA3, hA3_1]; congr 1; abel
    · simp only [Q₀₀, Algebra.mul_smul_comm, mul_add, mul_one, hA21, hA2, hA3_2]; congr 1; abel
    · simp only [Q₀₀, Algebra.mul_smul_comm, mul_add, mul_one, hA3_1', hA3_2', hA3_3]; congr 1; abel
  have hQ10_mul : A₁ * Q₁₀ = Q₁₀ ∧ A₂ * Q₁₀ = -Q₁₀ ∧ A₃ * Q₁₀ = -Q₁₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Q₁₀, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA1, ← hA3, hA3_1]
      congr 1; abel
    · simp only [Q₁₀, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA21, hA2, hA3_2, ← smul_neg]
      congr 1; abel
    · simp only [Q₁₀, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA3_1', hA3_2', hA3_3,
        ← smul_neg]
      congr 1; abel
  have hQ01_mul : A₁ * Q₀₁ = -Q₀₁ ∧ A₂ * Q₀₁ = Q₀₁ ∧ A₃ * Q₀₁ = -Q₀₁ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Q₀₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA1, ← hA3, hA3_1,
        ← smul_neg]
      congr 1; abel
    · simp only [Q₀₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA21, hA2, hA3_2]
      congr 1; abel
    · simp only [Q₀₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA3_1', hA3_2', hA3_3,
        ← smul_neg]
      congr 1; abel
  have hQ11_mul : A₁ * Q₁₁ = -Q₁₁ ∧ A₂ * Q₁₁ = -Q₁₁ ∧ A₃ * Q₁₁ = Q₁₁ := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [Q₁₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA1, ← hA3, hA3_1,
        ← smul_neg]
      congr 1; abel
    · simp only [Q₁₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA21, hA2, hA3_2,
        ← smul_neg]
      congr 1; abel
    · simp only [Q₁₁, Algebra.mul_smul_comm, mul_add, mul_sub, mul_one, hA3_1', hA3_2', hA3_3]
      congr 1; abel
  have hid00 : Q₀₀ * Q₀₀ = Q₀₀ := by
    conv_lhs => arg 1; rw [show Q₀₀ = ((1 : ℂ) / 4) • (1 + A₁ + A₂ + A₃) from rfl]
    rw [Algebra.smul_mul_assoc, add_mul, add_mul, add_mul, one_mul,
      hQ00_mul.1, hQ00_mul.2.1, hQ00_mul.2.2]
    ext v; simp; module
  have hid10 : Q₁₀ * Q₁₀ = Q₁₀ := by
    conv_lhs => arg 1; rw [show Q₁₀ = ((1 : ℂ) / 4) • (1 + A₁ - A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, sub_mul, add_mul, one_mul,
      hQ10_mul.1, hQ10_mul.2.1, hQ10_mul.2.2]
    ext v; simp; module
  have hid01 : Q₀₁ * Q₀₁ = Q₀₁ := by
    conv_lhs => arg 1; rw [show Q₀₁ = ((1 : ℂ) / 4) • (1 - A₁ + A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, add_mul, sub_mul, one_mul,
      hQ01_mul.1, hQ01_mul.2.1, hQ01_mul.2.2]
    ext v; simp; module
  have hid11 : Q₁₁ * Q₁₁ = Q₁₁ := by
    conv_lhs => arg 1; rw [show Q₁₁ = ((1 : ℂ) / 4) • (1 - A₁ - A₂ + A₃) from rfl]
    rw [Algebra.smul_mul_assoc, add_mul, sub_mul, sub_mul, one_mul,
      hQ11_mul.1, hQ11_mul.2.1, hQ11_mul.2.2]
    ext v; simp; module
  have h10_11 : Q₁₀ * Q₁₁ = 0 := by
    conv_lhs => arg 1; rw [show Q₁₀ = ((1 : ℂ) / 4) • (1 + A₁ - A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, sub_mul, add_mul, one_mul,
      hQ11_mul.1, hQ11_mul.2.1, hQ11_mul.2.2]
    ext v; simp
  have h11_01 : Q₁₁ * Q₀₁ = 0 := by
    conv_lhs => arg 1; rw [show Q₁₁ = ((1 : ℂ) / 4) • (1 - A₁ - A₂ + A₃) from rfl]
    rw [Algebra.smul_mul_assoc, add_mul, sub_mul, sub_mul, one_mul,
      hQ01_mul.1, hQ01_mul.2.1, hQ01_mul.2.2]
    ext v; simp
  have h01_10 : Q₀₁ * Q₁₀ = 0 := by
    conv_lhs => arg 1; rw [show Q₀₁ = ((1 : ℂ) / 4) • (1 - A₁ + A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, add_mul, sub_mul, one_mul,
      hQ10_mul.1, hQ10_mul.2.1, hQ10_mul.2.2]
    ext v; simp
  have h10_01 : Q₁₀ * Q₀₁ = 0 := by
    conv_lhs => arg 1; rw [show Q₁₀ = ((1 : ℂ) / 4) • (1 + A₁ - A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, sub_mul, add_mul, one_mul,
      hQ01_mul.1, hQ01_mul.2.1, hQ01_mul.2.2]
    ext v; simp
  have h11_10 : Q₁₁ * Q₁₀ = 0 := by
    conv_lhs => arg 1; rw [show Q₁₁ = ((1 : ℂ) / 4) • (1 - A₁ - A₂ + A₃) from rfl]
    rw [Algebra.smul_mul_assoc, add_mul, sub_mul, sub_mul, one_mul,
      hQ10_mul.1, hQ10_mul.2.1, hQ10_mul.2.2]
    ext v; simp
  have h01_11 : Q₀₁ * Q₁₁ = 0 := by
    conv_lhs => arg 1; rw [show Q₀₁ = ((1 : ℂ) / 4) • (1 - A₁ + A₂ - A₃) from rfl]
    rw [Algebra.smul_mul_assoc, sub_mul, add_mul, sub_mul, one_mul,
      hQ11_mul.1, hQ11_mul.2.1, hQ11_mul.2.2]
    ext v; simp
  have hCQ00 : C * Q₀₀ = Q₀₀ * C := by
    simp only [Q₀₀, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one,
      one_mul, hCA1, hCA2, hCA3]
    congr 1; abel
  have hCQ10 : C * Q₁₀ = Q₁₁ * C := by
    simp only [Q₁₀, Q₁₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, mul_sub, add_mul,
      sub_mul, mul_one, one_mul, hCA1, hCA2, hCA3]
    congr 1; abel
  have hCQ11 : C * Q₁₁ = Q₀₁ * C := by
    simp only [Q₁₁, Q₀₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, mul_sub, add_mul,
      sub_mul, mul_one, one_mul, hCA1, hCA2, hCA3]
    congr 1; abel
  have hCQ01 : C * Q₀₁ = Q₁₀ * C := by
    simp only [Q₀₁, Q₁₀, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, mul_sub, add_mul,
      sub_mul, mul_one, one_mul, hCA1, hCA2, hCA3]
    congr 1; abel
  have hC2_C : C ^ 2 * C = 1 := by rw [← pow_succ, hC3]
  have hC_C2 : C * C ^ 2 = 1 := by rw [← pow_succ', hC3]
  have hC2Q10 : C ^ 2 * Q₁₀ = Q₀₁ * C ^ 2 := by
    rw [sq, mul_assoc, hCQ10, ← mul_assoc, hCQ11, mul_assoc]
  have hC2Q11 : C ^ 2 * Q₁₁ = Q₁₀ * C ^ 2 := by
    rw [sq, mul_assoc, hCQ11, ← mul_assoc, hCQ01, mul_assoc]
  have hC2Q01 : C ^ 2 * Q₀₁ = Q₁₁ * C ^ 2 := by
    rw [sq, mul_assoc, hCQ01, ← mul_assoc, hCQ10, mul_assoc]
  let e10_11 : LinearMap.range Q₁₀ ≃ₗ[ℂ] LinearMap.range Q₁₁ := {
    toFun := fun y => ⟨C y.1, by
      rcases y.2 with ⟨x, hx⟩
      exact ⟨C x, by rw [← hx]; exact (congrArg (fun f : Module.End ℂ W => f x) hCQ10).symm⟩⟩
    map_add' := fun _ _ => Subtype.ext (map_add C _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul C _ _)
    invFun := fun y => ⟨(C ^ 2) y.1, by
      rcases y.2 with ⟨x, hx⟩
      exact ⟨(C ^ 2) x, by rw [← hx]; exact (congrArg (fun f : Module.End ℂ W => f x) hC2Q11).symm⟩⟩
    left_inv := fun x => Subtype.ext (congrArg (fun f : Module.End ℂ W => f x.1) hC2_C)
    right_inv := fun y => Subtype.ext (congrArg (fun f : Module.End ℂ W => f y.1) hC_C2) }
  let e11_01 : LinearMap.range Q₁₁ ≃ₗ[ℂ] LinearMap.range Q₀₁ := {
    toFun := fun y => ⟨C y.1, by
      rcases y.2 with ⟨x, hx⟩
      exact ⟨C x, by rw [← hx]; exact (congrArg (fun f : Module.End ℂ W => f x) hCQ11).symm⟩⟩
    map_add' := fun _ _ => Subtype.ext (map_add C _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul C _ _)
    invFun := fun y => ⟨(C ^ 2) y.1, by
      rcases y.2 with ⟨x, hx⟩
      exact ⟨(C ^ 2) x, by rw [← hx]; exact (congrArg (fun f : Module.End ℂ W => f x) hC2Q01).symm⟩⟩
    left_inv := fun x => Subtype.ext (congrArg (fun f : Module.End ℂ W => f x.1) hC2_C)
    right_inv := fun y => Subtype.ext (congrArg (fun f : Module.End ℂ W => f y.1) hC_C2) }
  have hd1 : Module.finrank ℂ (LinearMap.range Q₁₀) = Module.finrank ℂ (LinearMap.range Q₁₁) :=
    e10_11.finrank_eq
  have hd2 : Module.finrank ℂ (LinearMap.range Q₁₁) = Module.finrank ℂ (LinearMap.range Q₀₁) :=
    e11_01.finrank_eq
  have hdim_sum : Module.finrank ℂ W =
      Module.finrank ℂ (LinearMap.range Q₀₀) + 3 * Module.finrank ℂ (LinearMap.range Q₁₀) := by
    have htr := congrArg (LinearMap.trace ℂ W) hsum
    rw [map_add, map_add, map_add, a32 _ hid00, a32 _ hid10,
      a32 _ hid01, a32 _ hid11, LinearMap.trace_one, ← hd2, ← hd1] at htr
    have hnat : Module.finrank ℂ (LinearMap.range Q₀₀) +
        Module.finrank ℂ (LinearMap.range Q₁₀) +
        Module.finrank ℂ (LinearMap.range Q₁₀) +
        Module.finrank ℂ (LinearMap.range Q₁₀) = Module.finrank ℂ W := by
      exact_mod_cast htr
    omega
  have hmem00 : ∀ v : W, v ∈ LinearMap.range Q₀₀ ↔ A₁ v = v ∧ A₂ v = v := by
    intro v
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨congrArg (fun f : Module.End ℂ W => f x) hQ00_mul.1,
        congrArg (fun f : Module.End ℂ W => f x) hQ00_mul.2.1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨v, ?_⟩
      have h3 : A₃ v = v := by rw [hA3, Module.End.mul_apply, h2, h1]
      simp only [Q₀₀, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, h1, h2, h3]
      module
  have hnt_ge1 : (A₁ ≠ 1 ∨ A₂ ≠ 1) → 1 ≤ Module.finrank ℂ (LinearMap.range Q₁₀) := by
    intro hne
    by_contra hlt
    have hk0 : Module.finrank ℂ (LinearMap.range Q₁₀) = 0 := by omega
    have hq10 : Q₁₀ = 0 := a22 hk0
    have hq11 : Q₁₁ = 0 := a22 (by omega)
    have hq01 : Q₀₁ = 0 := a22 (by omega)
    have hq00 : Q₀₀ = 1 := by
      have hs := hsum
      rw [hq10, hq01, hq11, add_zero, add_zero, add_zero] at hs
      exact hs
    rcases hne with h1 | h2
    · apply h1
      calc A₁ = A₁ * Q₀₀ := by rw [hq00, mul_one]
        _ = Q₀₀ := hQ00_mul.1
        _ = 1 := hq00
    · apply h2
      calc A₂ = A₂ * Q₀₀ := by rw [hq00, mul_one]
        _ = Q₀₀ := hQ00_mul.2.1
        _ = 1 := hq00
  have htrC : LinearMap.trace ℂ W C = LinearMap.trace ℂ W (Q₀₀ * C) := by
    have hsplit : LinearMap.trace ℂ W C =
        LinearMap.trace ℂ W (Q₀₀ * C) + LinearMap.trace ℂ W (Q₁₀ * C) +
        LinearMap.trace ℂ W (Q₀₁ * C) + LinearMap.trace ℂ W (Q₁₁ * C) := by
      conv_lhs => rw [← one_mul C, ← hsum, add_mul, add_mul, add_mul, map_add, map_add, map_add]
    have z10 : LinearMap.trace ℂ W (Q₁₀ * C) = 0 :=
      a31 hid10 (by rw [mul_assoc, hCQ10, ← mul_assoc, h10_11, zero_mul])
    have z01 : LinearMap.trace ℂ W (Q₀₁ * C) = 0 :=
      a31 hid01 (by rw [mul_assoc, hCQ01, ← mul_assoc, h01_10, zero_mul])
    have z11 : LinearMap.trace ℂ W (Q₁₁ * C) = 0 :=
      a31 hid11 (by rw [mul_assoc, hCQ11, ← mul_assoc, h11_01, zero_mul])
    rw [hsplit, z10, z01, z11, add_zero, add_zero, add_zero]
  have htrC2 : LinearMap.trace ℂ W (C ^ 2) = LinearMap.trace ℂ W (Q₀₀ * C ^ 2) := by
    have hsplit : LinearMap.trace ℂ W (C ^ 2) =
        LinearMap.trace ℂ W (Q₀₀ * C ^ 2) + LinearMap.trace ℂ W (Q₁₀ * C ^ 2) +
        LinearMap.trace ℂ W (Q₀₁ * C ^ 2) + LinearMap.trace ℂ W (Q₁₁ * C ^ 2) := by
      conv_lhs =>
        rw [← one_mul (C ^ 2), ← hsum, add_mul, add_mul, add_mul, map_add, map_add, map_add]
    have z10 : LinearMap.trace ℂ W (Q₁₀ * C ^ 2) = 0 :=
      a31 hid10 (by rw [mul_assoc, hC2Q10, ← mul_assoc, h10_01, zero_mul])
    have z01 : LinearMap.trace ℂ W (Q₀₁ * C ^ 2) = 0 :=
      a31 hid01 (by rw [mul_assoc, hC2Q01, ← mul_assoc, h01_11, zero_mul])
    have z11 : LinearMap.trace ℂ W (Q₁₁ * C ^ 2) = 0 :=
      a31 hid11 (by rw [mul_assoc, hC2Q11, ← mul_assoc, h11_10, zero_mul])
    rw [hsplit, z10, z01, z11, add_zero, add_zero, add_zero]
  refine ⟨⟨Module.finrank ℂ (LinearMap.range Q₁₀), hdim_sum, hnt_ge1⟩, hmem00, ?_, ?_⟩
  · intro h0
    rw [htrC, a22 h0, zero_mul, map_zero]
  · intro h1
    obtain ⟨v₀, hv₀⟩ : ∃ v : LinearMap.range Q₀₀, v ≠ 0 :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
    have hspan : ∀ v : LinearMap.range Q₀₀, ∃ t : ℂ, t • v₀ = v :=
      (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp h1
    have hCv0_mem : C v₀.1 ∈ LinearMap.range Q₀₀ := by
      rcases v₀.2 with ⟨x, hx⟩
      exact ⟨C x, by rw [← hx]; exact (congrArg (fun f : Module.End ℂ W => f x) hCQ00).symm⟩
    obtain ⟨c, hc⟩ := hspan ⟨C v₀.1, hCv0_mem⟩
    have hc_val : C v₀.1 = c • v₀.1 := (congrArg Subtype.val hc).symm
    have hC_all : ∀ v ∈ LinearMap.range Q₀₀, C v = c • v := by
      intro v hv
      obtain ⟨t, ht⟩ := hspan ⟨v, hv⟩
      have htv : v = t • v₀.1 := (congrArg Subtype.val ht).symm
      rw [htv, map_smul, hc_val, smul_smul, smul_smul, mul_comm]
    have hC2_all : ∀ v ∈ LinearMap.range Q₀₀, (C ^ 2) v = c ^ 2 • v := by
      intro v hv
      rw [sq, Module.End.mul_apply, hC_all v hv, map_smul, hC_all v hv, smul_smul, sq]
    have hc3 : c ^ 3 = 1 := by
      have hv3 : (C ^ 3) v₀.1 = c ^ 3 • v₀.1 := by
        rw [pow_succ, Module.End.mul_apply, hC_all v₀.1 v₀.2, map_smul, hC2_all v₀.1 v₀.2,
          smul_smul]
        congr 1; ring
      rw [hC3, Module.End.one_apply] at hv3
      have h0 : (c ^ 3 - 1) • v₀.1 = 0 := by rw [sub_smul, one_smul, ← hv3, sub_self]
      rcases smul_eq_zero.mp h0 with h | h
      · exact sub_eq_zero.mp h
      · exact (hv₀ (Subtype.ext h)).elim
    refine ⟨c, hc3, hC_all, ?_, ?_⟩
    · rw [htrC, a81 hid00 hC_all, h1]; simp
    · rw [htrC2, a81 hid00 hC2_all, h1]; simp
lemma a154 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y T T_inv : Module.End ℂ V}
    (hX : X ^ 3 = 1) (hY : Y ^ 3 = 1) (hXY : X * Y = Y * X)
    (hTT : T * T_inv = 1) (hTT' : T_inv * T = 1)
    (hTX : T * X = Y * T) (hTY : T * Y = X ^ 2 * T) (hXne : X ≠ 1) :
    4 ≤ Module.finrank ℂ V := by
  let PX : Fin 3 → Module.End ℂ V
    | ⟨0, _⟩ => a25 X
    | ⟨1, _⟩ => a14 X
    | ⟨2, _⟩ => a11 X
  let PY : Fin 3 → Module.End ℂ V
    | ⟨0, _⟩ => a25 Y
    | ⟨1, _⟩ => a14 Y
    | ⟨2, _⟩ => a11 Y
  let eig : Fin 3 → ℂ
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => a10
    | ⟨2, _⟩ => a10 ^ 2
  have hPX_sum : PX 0 + PX 1 + PX 2 = 1 := a115 X
  have hPY_sum : PY 0 + PY 1 + PY 2 = 1 := a115 Y
  have hPX_id : ∀ a : Fin 3, PX a * PX a = PX a := by
    have h := a101 hX
    intro a; fin_cases a
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hPY_id : ∀ b : Fin 3, PY b * PY b = PY b := by
    have h := a101 hY
    intro b; fin_cases b
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hX2Y : X ^ 2 * Y = Y * X ^ 2 := by
    rw [sq, mul_assoc, hXY, ← mul_assoc, hXY, mul_assoc]
  have hXY2 : X * Y ^ 2 = Y ^ 2 * X := by
    rw [sq, ← mul_assoc, hXY, mul_assoc, hXY, ← mul_assoc]
  have hX2Y2 : X ^ 2 * Y ^ 2 = Y ^ 2 * X ^ 2 := by
    rw [sq, mul_assoc, hXY2, ← mul_assoc, hXY2, mul_assoc]
  have hcomm : ∀ a b : Fin 3, PX a * PY b = PY b * PX a := by
    intro a b
    fin_cases a <;> fin_cases b <;>
    · simp only [PX, PY, a25, a14, a11, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        mul_add, add_mul, mul_one, one_mul, hXY, hX2Y, hXY2, hX2Y2, smul_add, smul_smul]
      ext v
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      module
  let R : Fin 3 → Fin 3 → Module.End ℂ V := fun a b => PX a * PY b
  have hR_id : ∀ a b : Fin 3, R a b * R a b = R a b := fun a b => by
    calc (PX a * PY b) * (PX a * PY b)
        = PX a * (PY b * PX a) * PY b := by simp only [mul_assoc]
      _ = (PX a * PX a) * (PY b * PY b) := by rw [← hcomm a b]; simp only [mul_assoc]
      _ = PX a * PY b := by rw [hPX_id a, hPY_id b]
  have hR_sum : ∑ a : Fin 3, ∑ b : Fin 3, R a b = 1 := by
    have h1 : ∀ a : Fin 3, ∑ b : Fin 3, R a b = PX a := fun a => by
      simp only [Fin.sum_univ_three, R, ← mul_add, hPY_sum, mul_one]
    simp_rw [h1, Fin.sum_univ_three]
    exact hPX_sum
  have hR_mem : ∀ (a b : Fin 3) (v : V),
      v ∈ LinearMap.range (R a b) ↔ X v = eig a • v ∧ Y v = eig b • v := by
    intro a b v
    have hPX_mem : ∀ (a' : Fin 3) (u : V), u ∈ LinearMap.range (PX a') ↔ X u = eig a' • u := by
      intro a' u; fin_cases a'
      · simpa [PX, eig] using a85 hX u
      · exact a42 hX u
      · exact a39 hX u
    have hPY_mem : ∀ (b' : Fin 3) (u : V), u ∈ LinearMap.range (PY b') ↔ Y u = eig b' • u := by
      intro b' u; fin_cases b'
      · simpa [PY, eig] using a85 hY u
      · exact a42 hY u
      · exact a39 hY u
    constructor
    · rintro ⟨x, rfl⟩
      constructor
      · exact (hPX_mem a _).mp ⟨PY b x, rfl⟩
      · exact (hPY_mem b _).mp ⟨PX a x, congrArg (fun f : Module.End ℂ V => f x) (hcomm a b).symm⟩
    · rintro ⟨hvX, hvY⟩
      have hPx : PX a v = v := by
        rcases (hPX_mem a v).mpr hvX with ⟨x, hx⟩
        rw [← hx]; exact congrArg (fun f : Module.End ℂ V => f x) (hPX_id a)
      have hPy : PY b v = v := by
        rcases (hPY_mem b v).mpr hvY with ⟨y, hy⟩
        rw [← hy]; exact congrArg (fun f : Module.End ℂ V => f y) (hPY_id b)
      exact ⟨v, by change PX a (PY b v) = v; rw [hPy, hPx]⟩
  have hXT : X * T = T * Y ^ 2 := by
    have h1 : X * (T * Y) = X * (X ^ 2 * T) := congrArg (X * ·) hTY
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', hX, one_mul] at h1
    calc X * T = (X * T) * 1 := (mul_one _).symm
      _ = (X * T) * (Y * Y ^ 2) := by rw [← pow_succ', hY]
      _ = (X * T * Y) * Y ^ 2 := by simp only [mul_assoc]
      _ = T * Y ^ 2 := by rw [h1]
  have hYT : Y * T = T * X := hTX.symm
  have hXTinv : X * T_inv = T_inv * Y := by
    calc X * T_inv = (T_inv * T) * (X * T_inv) := by rw [hTT', one_mul]
      _ = T_inv * ((T * X) * T_inv) := by simp only [mul_assoc]
      _ = T_inv * ((Y * T) * T_inv) := by rw [hTX]
      _ = T_inv * (Y * (T * T_inv)) := by simp only [mul_assoc]
      _ = T_inv * Y := by rw [hTT, mul_one]
  have hYTinv : Y * T_inv = T_inv * X ^ 2 := by
    calc Y * T_inv = (T_inv * T) * (Y * T_inv) := by rw [hTT', one_mul]
      _ = T_inv * ((T * Y) * T_inv) := by simp only [mul_assoc]
      _ = T_inv * ((X ^ 2 * T) * T_inv) := by rw [hTY]
      _ = T_inv * (X ^ 2 * (T * T_inv)) := by simp only [mul_assoc]
      _ = T_inv * X ^ 2 := by rw [hTT, mul_one]
  have heig_sq : ∀ b : Fin 3, eig b ^ 2 = eig (-b) := by
    have h4 : (a10 ^ 2) ^ 2 = a10 := by linear_combination a10 * a38
    have hn1 : -(1 : Fin 3) = 2 := by decide
    have hn2 : -(2 : Fin 3) = 1 := by decide
    intro b; fin_cases b
    · simp [eig]
    · change eig 1 ^ 2 = eig (-(1 : Fin 3)); rw [hn1]
    · change eig 2 ^ 2 = eig (-(2 : Fin 3)); rw [hn2]; exact h4
  have hT_equiv : ∀ a b : Fin 3,
      Module.finrank ℂ (LinearMap.range (R a b)) =
        Module.finrank ℂ (LinearMap.range (R (-b) a)) := by
    intro a b
    have hT_map : ∀ v ∈ LinearMap.range (R a b), T v ∈ LinearMap.range (R (-b) a) := by
      intro v hv
      rcases (hR_mem a b v).mp hv with ⟨hvX, hvY⟩
      rw [hR_mem]
      have hvY2 : (Y ^ 2) v = eig (-b) • v := by
        rw [sq, Module.End.mul_apply, hvY, map_smul, hvY, smul_smul, ← sq, heig_sq b]
      constructor
      · calc X (T v) = (X * T) v := rfl
          _ = (T * Y ^ 2) v := by rw [hXT]
          _ = T ((Y ^ 2) v) := rfl
          _ = eig (-b) • T v := by rw [hvY2, map_smul]
      · calc Y (T v) = (Y * T) v := rfl
          _ = (T * X) v := by rw [hYT]
          _ = T (X v) := rfl
          _ = eig a • T v := by rw [hvX, map_smul]
    have hTinv_map : ∀ v ∈ LinearMap.range (R (-b) a), T_inv v ∈ LinearMap.range (R a b) := by
      intro v hv
      rcases (hR_mem (-b) a v).mp hv with ⟨hvX, hvY⟩
      rw [hR_mem]
      have hvX2 : (X ^ 2) v = eig b • v := by
        rw [sq, Module.End.mul_apply, hvX, map_smul, hvX, smul_smul, ← sq, heig_sq (-b), neg_neg]
      constructor
      · calc X (T_inv v) = (X * T_inv) v := rfl
          _ = (T_inv * Y) v := by rw [hXTinv]
          _ = T_inv (Y v) := rfl
          _ = eig a • T_inv v := by rw [hvY, map_smul]
      · calc Y (T_inv v) = (Y * T_inv) v := rfl
          _ = (T_inv * X ^ 2) v := by rw [hYTinv]
          _ = T_inv ((X ^ 2) v) := rfl
          _ = eig b • T_inv v := by rw [hvX2, map_smul]
    let e : LinearMap.range (R a b) ≃ₗ[ℂ] LinearMap.range (R (-b) a) := {
      toFun := fun x => ⟨T x.1, hT_map x.1 x.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add T _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul T _ _)
      invFun := fun y => ⟨T_inv y.1, hTinv_map y.1 y.2⟩
      left_inv := fun x => Subtype.ext (congrArg (fun f : Module.End ℂ V => f x.1) hTT')
      right_inv := fun y => Subtype.ext (congrArg (fun f : Module.End ℂ V => f y.1) hTT) }
    exact e.finrank_eq
  let d : Fin 3 → Fin 3 → ℕ := fun a b => Module.finrank ℂ (LinearMap.range (R a b))
  have hsum_dim : ∑ a : Fin 3, ∑ b : Fin 3, d a b = Module.finrank ℂ V := by
    have htr := congrArg (LinearMap.trace ℂ V) hR_sum
    simp only [map_sum, LinearMap.trace_one] at htr
    have hterm : ∀ a b : Fin 3, LinearMap.trace ℂ V (R a b) = (d a b : ℂ) :=
      fun a b => a32 (R a b) (hR_id a b)
    simp_rw [hterm] at htr
    exact_mod_cast htr
  have ho1_1 : d 1 0 = d 0 1 := hT_equiv 1 0
  have ho1_2 : d 0 1 = d 2 0 := hT_equiv 0 1
  have ho1_3 : d 2 0 = d 0 2 := hT_equiv 2 0
  have ho2_1 : d 1 1 = d 2 1 := hT_equiv 1 1
  have ho2_2 : d 2 1 = d 2 2 := hT_equiv 2 1
  have ho2_3 : d 2 2 = d 1 2 := hT_equiv 2 2
  have htot : Module.finrank ℂ V = d 0 0 + 4 * d 1 0 + 4 * d 1 1 := by
    simp only [Fin.sum_univ_three] at hsum_dim
    omega
  by_contra hlt
  have h10_0 : d 1 0 = 0 := by omega
  have h11_0 : d 1 1 = 0 := by omega
  have hR_zero : ∀ a b : Fin 3, (a ≠ 0 ∨ b ≠ 0) → R a b = 0 := by
    have z01 : d 0 1 = 0 := by omega
    have z02 : d 0 2 = 0 := by omega
    have z10 : d 1 0 = 0 := by omega
    have z11 : d 1 1 = 0 := by omega
    have z12 : d 1 2 = 0 := by omega
    have z20 : d 2 0 = 0 := by omega
    have z21 : d 2 1 = 0 := by omega
    have z22 : d 2 2 = 0 := by omega
    intro a b hab
    apply a22
    change d a b = 0
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact z01
    · exact z02
    · exact z10
    · exact z11
    · exact z12
    · exact z20
    · exact z21
    · exact z22
  have hR00 : R 0 0 = 1 := by
    have hs := hR_sum
    simp only [Fin.sum_univ_three] at hs
    rw [hR_zero 0 1 (by decide), hR_zero 0 2 (by decide),
      hR_zero 1 0 (by decide), hR_zero 1 1 (by decide), hR_zero 1 2 (by decide),
      hR_zero 2 0 (by decide), hR_zero 2 1 (by decide), hR_zero 2 2 (by decide)] at hs
    simpa using hs
  apply hXne
  ext v
  have hv : v ∈ LinearMap.range (R 0 0) := ⟨v, by rw [hR00]; rfl⟩
  have hvX := ((hR_mem 0 0 v).mp hv).1
  simpa [eig] using hvX
lemma a132 {n : ℕ} (hn : 7 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V)
    (hirr : ρ.IsIrreducible)
    (hgt : 1 < Module.finrank ℂ V) (hlt : Module.finrank ℂ V < n - 1)
    (hfix : 2 ≤ Module.finrank ℂ (a34 ρ (a8 (Nat.sub_le n 3)).range)) :
    False := by
  let m := n - 2
  have hm : 4 ≤ m := by omega
  have hm_le : m ≤ n := Nat.sub_le n 2
  have hm1_eq : m - 1 = n - 3 := by omega
  let σ : Representation ℂ (alternatingGroup (Fin m)) V := ρ.comp (a8 hm_le)
  have hsub_le : a34 ρ (a8 (Nat.sub_le n 3)).range ≤
      a34 σ (a8 (Nat.sub_le m 1)).range := by
    intro v hv
    rintro _ ⟨g, rfl⟩
    change ρ (a8 hm_le (a8 (Nat.sub_le m 1) g)) v = v
    have hmem : a8 hm_le (a8 (Nat.sub_le m 1) g) ∈
        (a8 (Nat.sub_le n 3)).range := by
      rw [a47]
      intro i hi
      by_cases him : i.val < m
      · rw [a56 hm_le _ i him]
        have hi' : m - 1 ≤ (⟨i.val, him⟩ : Fin m).val := by dsimp; omega
        rw [a13 (Nat.sub_le m 1) g ⟨i.val, him⟩ hi']
        exact Fin.ext rfl
      · rw [a13 hm_le _ i (by omega)]
    exact hv _ hmem
  have hfix_σ : 2 ≤ Module.finrank ℂ (a34 σ (a8 (Nat.sub_le m 1)).range) :=
    hfix.trans (Submodule.finrank_mono hsub_le)
  have hdim_σ : Module.finrank ℂ V < 2 * (m - 1) := by omega
  obtain ⟨w, hw0, hwfix⟩ := a102 hm σ hfix_σ hdim_σ
  have hw_mem : w ∈ a34 ρ (a8 (Nat.sub_le n 2)).range := by
    rintro _ ⟨g, rfl⟩
    exact hwfix g
  exact hw0 (a122 (by omega) ρ hirr hgt hlt hw_mem)
lemma a41 {n : ℕ} (hn : 7 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V)
    (hirr : ρ.IsIrreducible)
    (hgt : 1 < Module.finrank ℂ V) (hlt : Module.finrank ℂ V < n - 1) :
    let a : Fin n := ⟨n - 3, by omega⟩
    let b : Fin n := ⟨n - 2, by omega⟩
    let c : Fin n := ⟨n - 1, by omega⟩
    let g := a48 a b c (by simp [a, b, Fin.ext_iff]; omega) (by simp [b, c, Fin.ext_iff]; omega)
    ∃ h : alternatingGroup (Fin (n - 3)),
      ∃ v ∈ LinearMap.range (a14 (ρ g)),
        ρ (a8 (Nat.sub_le n 3) h) v ≠ v := by
  intro a b c g
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
  have hca : c ≠ a := by simp [c, a, Fin.ext_iff]; omega
  let d : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨1, by omega⟩
  have hde : d ≠ e := by simp [d, e, Fin.ext_iff]
  let s := a45 a b d e hab hde
  have hg3 : g ^ 3 = 1 := a91 hab hbc hca
  have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
  have hsg : s * g = g ^ 2 * s := a60 hab hbc hca hde
    (by simp [a, d, Fin.ext_iff]; omega) (by simp [a, e, Fin.ext_iff]; omega)
    (by simp [b, d, Fin.ext_iff]; omega) (by simp [b, e, Fin.ext_iff]; omega)
    (by simp [c, d, Fin.ext_iff]; omega) (by simp [c, e, Fin.ext_iff]; omega)
  have hST : ρ s * ρ g = (ρ g) ^ 2 * ρ s := by
    rw [← map_mul, hsg, map_mul, map_pow]
  have hSS : ρ s * ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hSS' : ρ s⁻¹ * ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hconj := a94 hT3 hSS hSS' hST
  have : IsSimpleGroup (alternatingGroup (Fin n)) := a43 (by omega)
  have hfaith : Function.Injective ρ := a35 ρ hirr hgt
  have hρg_ne : ρ g ≠ 1 := fun h1 => a114 hab hbc hca (hfaith (h1.trans (map_one ρ).symm))
  have hdim_w : 1 ≤ Module.finrank ℂ (LinearMap.range (a14 (ρ g))) := hconj.2.2.2.1 hρg_ne
  have hdim_w2 : 1 ≤ Module.finrank ℂ (LinearMap.range (a11 (ρ g))) := by
    rw [← hconj.2.2.1]; exact hdim_w
  by_contra htriv
  push Not at htriv
  have hs_norm : ∀ h : alternatingGroup (Fin (n - 3)),
      s⁻¹ * a8 (Nat.sub_le n 3) h * s ∈ (a8 (Nat.sub_le n 3)).range := by
    intro h
    rw [a47]
    intro i hi
    have hsi_ge : n - 3 ≤ (s.1 i).val := by
      change n - 3 ≤ (Equiv.swap a b (Equiv.swap d e i)).val
      have hid : i ≠ d := by intro heq; subst heq; dsimp [d] at hi; omega
      have hie : i ≠ e := by intro heq; subst heq; dsimp [e] at hi; omega
      rw [Equiv.swap_apply_of_ne_of_ne hid hie]
      by_cases hia : i = a
      · subst hia; rw [Equiv.swap_apply_left]; dsimp [b]; omega
      · by_cases hib : i = b
        · subst hib; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hi
    change s⁻¹.1 ((a8 (Nat.sub_le n 3) h).1 (s.1 i)) = i
    rw [a13 (Nat.sub_le n 3) h (s.1 i) hsi_ge]
    exact Equiv.symm_apply_apply s.1 i
  have hw_le : LinearMap.range (a14 (ρ g)) ≤
      a34 ρ (a8 (Nat.sub_le n 3)).range := by
    intro v hv
    rintro _ ⟨h, rfl⟩
    exact htriv h v hv
  have hw2_le : LinearMap.range (a11 (ρ g)) ≤
      a34 ρ (a8 (Nat.sub_le n 3)).range := by
    intro v hv
    rintro _ ⟨h, rfl⟩
    obtain ⟨h', hh'⟩ := hs_norm h
    have hv' : ρ s⁻¹ v ∈ LinearMap.range (a14 (ρ g)) := hconj.2.1 v hv
    have hfix' : ρ (a8 (Nat.sub_le n 3) h') (ρ s⁻¹ v) = ρ s⁻¹ v := htriv h' _ hv'
    calc ρ (a8 (Nat.sub_le n 3) h) v
        = ρ s (ρ (s⁻¹ * a8 (Nat.sub_le n 3) h * s) (ρ s⁻¹ v)) := by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
            congr 1; group
      _ = ρ s (ρ (a8 (Nat.sub_le n 3) h') (ρ s⁻¹ v)) := by rw [← hh']
      _ = ρ s (ρ s⁻¹ v) := by rw [hfix']
      _ = v := congrArg (fun f : Module.End ℂ V => f v) hSS
  have hinf : LinearMap.range (a14 (ρ g)) ⊓ LinearMap.range (a11 (ρ g)) = ⊥ := by
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
    rw [a42 hT3] at h1
    rw [a39 hT3] at h2
    have h0 : (a10 - a10 ^ 2) • v = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) a136
    · exact h
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (a14 (ρ g))) (LinearMap.range (a11 (ρ g)))
  rw [hinf, finrank_bot, add_zero] at hsup
  have hle_fix : Module.finrank ℂ ((LinearMap.range (a14 (ρ g)) ⊔
      LinearMap.range (a11 (ρ g)) : Submodule ℂ V)) ≤
      Module.finrank ℂ (a34 ρ (a8 (Nat.sub_le n 3)).range) :=
    Submodule.finrank_mono (sup_le hw_le hw2_le)
  exact a132 hn ρ hirr hgt hlt (by omega)
lemma a69 {m n : ℕ} (hmn : m ≤ n)
    (h : alternatingGroup (Fin m))
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (ha : m ≤ a.val) (hb : m ≤ b.val) (hc : m ≤ c.val) :
    a8 hmn h * a48 a b c hab hbc = a48 a b c hab hbc * a8 hmn h := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change (a8 hmn h).1 ((a48 a b c hab hbc).1 x) =
    (a48 a b c hab hbc).1 ((a8 hmn h).1 x)
  by_cases hxa : x = a
  · subst x
    rw [a28 hab hbc hca, a13 hmn h b hb,
      a13 hmn h a ha, a28 hab hbc hca]
  · by_cases hxb : x = b
    · subst x
      rw [a29 hab hbc hca, a13 hmn h c hc,
        a13 hmn h b hb, a29 hab hbc hca]
    · by_cases hxc : x = c
      · subst x
        rw [a36 hab hbc, a13 hmn h a ha,
          a13 hmn h c hc, a36 hab hbc]
      · rw [a27 hab hbc hxa hxb hxc]
        have hfx_a : (a8 hmn h).1 x ≠ a := fun heq => by
          have := (a8 hmn h).1.injective (heq.trans (a13 hmn h a ha).symm)
          exact hxa this
        have hfx_b : (a8 hmn h).1 x ≠ b := fun heq => by
          have := (a8 hmn h).1.injective (heq.trans (a13 hmn h b hb).symm)
          exact hxb this
        have hfx_c : (a8 hmn h).1 x ≠ c := fun heq => by
          have := (a8 hmn h).1.injective (heq.trans (a13 hmn h c hc).symm)
          exact hxc this
        rw [a27 hab hbc hfx_a hfx_b hfx_c]
lemma a106 {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (h1 : Module.finrank ℂ W = 1)
    {C : Module.End ℂ W} (hC3 : C ^ 3 = 1) :
    ∃ c : ℂ, c ^ 3 = 1 ∧ (∀ v : W, C v = c • v) ∧ LinearMap.trace ℂ W C = c := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : W, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
  have hspan : ∀ v : W, ∃ t : ℂ, t • v₀ = v := (finrank_eq_one_iff_of_nonzero' v₀ hv₀).mp h1
  obtain ⟨c, hc⟩ := hspan (C v₀)
  have hCall : ∀ v : W, C v = c • v := fun v => by
    obtain ⟨t, rfl⟩ := hspan v
    rw [map_smul, ← hc, smul_smul, smul_smul, mul_comm]
  have hc3 : c ^ 3 = 1 := by
    have hv3 : (C ^ 3) v₀ = c ^ 3 • v₀ := by
      rw [pow_succ, pow_two, Module.End.mul_apply, Module.End.mul_apply,
        hCall, hCall, hCall, smul_smul, smul_smul]
      congr 1; ring
    rw [hC3, Module.End.one_apply] at hv3
    have h0 : (c ^ 3 - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← hv3, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact (hv₀ h).elim
  have hCeq : C = c • (1 : Module.End ℂ W) := by
    ext v; simp [hCall v]
  refine ⟨c, hc3, hCall, ?_⟩
  rw [hCeq, map_smul, smul_eq_mul, LinearMap.trace_one, h1]; simp
lemma a127 {n : ℕ} (hn : 4 ≤ n) :
    a8 hn a4_c = a48 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) := by
  apply Subtype.ext; apply Equiv.ext; intro i
  by_cases hi : i.val < 4
  · rw [a56 hn a4_c i hi]
    have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [show (⟨i.val, hi⟩ : Fin 4) = 0 from Fin.ext h0,
          show i = ⟨0, by omega⟩ from Fin.ext h0,
          a28 _ _ (by simp [Fin.ext_iff])]
      apply Fin.ext; change (a4_c.1 0).val = 1; decide
    · rw [show (⟨i.val, hi⟩ : Fin 4) = 1 from Fin.ext h1,
          show i = ⟨1, by omega⟩ from Fin.ext h1,
          a29 _ _ (by simp [Fin.ext_iff])]
      apply Fin.ext; change (a4_c.1 1).val = 2; decide
    · rw [show (⟨i.val, hi⟩ : Fin 4) = 2 from Fin.ext h2,
          show i = ⟨2, by omega⟩ from Fin.ext h2,
          a36]
      apply Fin.ext; change (a4_c.1 2).val = 0; decide
    · rw [show (⟨i.val, hi⟩ : Fin 4) = 3 from Fin.ext h3,
          show i = ⟨3, by omega⟩ from Fin.ext h3,
          a27 _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      apply Fin.ext; change (a4_c.1 3).val = 3; decide
  · rw [a13 hn a4_c i (by omega)]
    rw [a27 _ _ (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)]
def a92 {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (φ : H →* G) {g : G} (hg : g ^ 3 = 1)
    (hcomm : ∀ h : H, φ h * g = g * φ h) :
    Subrepresentation (ρ.comp φ) where
  toSubmodule := LinearMap.range (a25 (ρ g))
  apply_mem_toSubmodule := fun h v hv => by
    have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg, map_one]
    have hAT : ρ (φ h) * ρ g = ρ g * ρ (φ h) := by rw [← map_mul, hcomm h, map_mul]
    exact (a89 hT3 hAT).1 v hv
def a84 {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (φ : H →* G) {g : G} (hg : g ^ 3 = 1)
    (hcomm : ∀ h : H, φ h * g = g * φ h) :
    Subrepresentation (ρ.comp φ) where
  toSubmodule := LinearMap.range (a14 (ρ g))
  apply_mem_toSubmodule := fun h v hv => by
    have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg, map_one]
    have hAT : ρ (φ h) * ρ g = ρ g * ρ (φ h) := by rw [← map_mul, hcomm h, map_mul]
    exact (a89 hT3 hAT).2.1 v hv
def a86 {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (φ : H →* G) {g : G} (hg : g ^ 3 = 1)
    (hcomm : ∀ h : H, φ h * g = g * φ h) :
    Subrepresentation (ρ.comp φ) where
  toSubmodule := LinearMap.range (a11 (ρ g))
  apply_mem_toSubmodule := fun h v hv => by
    have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg, map_one]
    have hAT : ρ (φ h) * ρ g = ρ g * ρ (φ h) := by rw [← map_mul, hcomm h, map_mul]
    exact (a89 hT3 hAT).2.2.1 v hv
lemma a107 {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (φ : H →* G) {g : G} (hg : g ^ 3 = 1)
    (hcomm : ∀ h : H, φ h * g = g * φ h) (h : H) :
    LinearMap.trace ℂ V (ρ (φ h)) =
      LinearMap.trace ℂ (a92 ρ φ hg hcomm).toSubmodule
        ((a92 ρ φ hg hcomm).toRepresentation h) +
      LinearMap.trace ℂ (a84 ρ φ hg hcomm).toSubmodule
        ((a84 ρ φ hg hcomm).toRepresentation h) +
      LinearMap.trace ℂ (a86 ρ φ hg hcomm).toSubmodule
        ((a86 ρ φ hg hcomm).toRepresentation h) := by
  have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg, map_one]
  have hid := a101 hT3
  have hAT : ρ (φ h) * ρ g = ρ g * ρ (φ h) := by rw [← map_mul, hcomm h, map_mul]
  have htr := (a89 hT3 hAT).2.2.2
  have eq1 : (a25 (ρ g)).rangeRestrict ∘ₗ ρ (φ h) ∘ₗ (LinearMap.range (a25 (ρ g))).subtype =
      (a92 ρ φ hg hcomm).toRepresentation h := by
    ext v
    have hv : ρ (φ h) v.1 ∈ LinearMap.range (a25 (ρ g)) :=
      (a92 ρ φ hg hcomm).apply_mem_toSubmodule h v.2
    rcases hv with ⟨y, hy⟩
    change a25 (ρ g) (ρ (φ h) v.1) = ρ (φ h) v.1
    rw [← hy]
    exact congrArg (fun f : Module.End ℂ V => f y) hid.1
  have eqw : (a14 (ρ g)).rangeRestrict ∘ₗ ρ (φ h) ∘ₗ (LinearMap.range (a14 (ρ g))).subtype =
      (a84 ρ φ hg hcomm).toRepresentation h := by
    ext v
    have hv : ρ (φ h) v.1 ∈ LinearMap.range (a14 (ρ g)) :=
      (a84 ρ φ hg hcomm).apply_mem_toSubmodule h v.2
    rcases hv with ⟨y, hy⟩
    change a14 (ρ g) (ρ (φ h) v.1) = ρ (φ h) v.1
    rw [← hy]
    exact congrArg (fun f : Module.End ℂ V => f y) hid.2.1
  have eqw2 : (a11 (ρ g)).rangeRestrict ∘ₗ ρ (φ h) ∘ₗ
      (LinearMap.range (a11 (ρ g))).subtype =
      (a86 ρ φ hg hcomm).toRepresentation h := by
    ext v
    have hv : ρ (φ h) v.1 ∈ LinearMap.range (a11 (ρ g)) :=
      (a86 ρ φ hg hcomm).apply_mem_toSubmodule h v.2
    rcases hv with ⟨y, hy⟩
    change a11 (ρ g) (ρ (φ h) v.1) = ρ (φ h) v.1
    rw [← hy]
    exact congrArg (fun f : Module.End ℂ V => f y) hid.2.2
  rw [htr, eq1, eqw, eqw2]; rfl
lemma a159 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 6)) V)
    (hirr : ρ.IsIrreducible) (hgt : 1 < Module.finrank ℂ V) :
    5 ≤ Module.finrank ℂ V := by
  by_contra hlt
  push Not at hlt
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := a43 (by omega)
  have hfaith : Function.Injective ρ := a35 ρ hirr hgt
  let x : alternatingGroup (Fin 6) := a48 0 1 2 (by decide) (by decide)
  let y : alternatingGroup (Fin 6) := a48 3 4 5 (by decide) (by decide)
  let τ : alternatingGroup (Fin 6) :=
    a45 0 3 1 5 (by decide) (by decide) * a45 1 2 1 4 (by decide) (by decide)
  have hx3 : x ^ 3 = 1 := a91 (by decide) (by decide) (by decide)
  have hy3 : y ^ 3 = 1 := a91 (by decide) (by decide) (by decide)
  have hxy : x * y = y * x := by
    apply Subtype.ext; apply Equiv.ext; intro i; fin_cases i <;> decide
  have hτx : τ * x = y * τ := by
    apply Subtype.ext; apply Equiv.ext; intro i; fin_cases i <;> decide
  have hτy : τ * y = x ^ 2 * τ := by
    apply Subtype.ext; apply Equiv.ext; intro i; rw [pow_two]; fin_cases i <;> decide
  have hX3 : (ρ x) ^ 3 = 1 := by rw [← map_pow, hx3, map_one]
  have hY3 : (ρ y) ^ 3 = 1 := by rw [← map_pow, hy3, map_one]
  have hXY : ρ x * ρ y = ρ y * ρ x := by rw [← map_mul, hxy, map_mul]
  have hTT : ρ τ * ρ τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hTT' : ρ τ⁻¹ * ρ τ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hTX : ρ τ * ρ x = ρ y * ρ τ := by rw [← map_mul, hτx, map_mul]
  have hTY : ρ τ * ρ y = (ρ x) ^ 2 * ρ τ := by rw [← map_mul, hτy, map_mul, map_pow]
  have hXne : ρ x ≠ 1 := fun h1 =>
    a114 (by decide) (by decide) (by decide) (hfaith (h1.trans (map_one ρ).symm))
  have hge4 : 4 ≤ Module.finrank ℂ V := a154 hX3 hY3 hXY hTT hTT' hTX hTY hXne
  have hdim4 : Module.finrank ℂ V = 4 := by omega
  let φ : alternatingGroup (Fin 4) →* alternatingGroup (Fin 6) := a8 (show 4 ≤ 6 by omega)
  have hr := a165
  have hA1 : ρ (φ a51) * ρ (φ a51) = 1 := by rw [← map_mul, ← map_mul, hr.1, map_one, map_one]
  have hA2 : ρ (φ a58) * ρ (φ a58) = 1 := by rw [← map_mul, ← map_mul, hr.2.1, map_one, map_one]
  have hA12 : ρ (φ a51) * ρ (φ a58) = ρ (φ a58) * ρ (φ a51) := by
    rw [← map_mul, ← map_mul, hr.2.2.1, map_mul, map_mul]
  have hA3 : ρ (φ a131) = ρ (φ a51) * ρ (φ a58) := by
    change ρ (φ (a51 * a58)) = _; rw [map_mul, map_mul]
  have hC3 : (ρ (φ a4_c)) ^ 3 = 1 := by rw [← map_pow, ← map_pow, hr.2.2.2.1, map_one, map_one]
  have hCA1 : ρ (φ a4_c) * ρ (φ a51) = ρ (φ a131) * ρ (φ a4_c) := by
    rw [← map_mul, ← map_mul, hr.2.2.2.2.1, map_mul, map_mul]
  have hCA3 : ρ (φ a4_c) * ρ (φ a131) = ρ (φ a58) * ρ (φ a4_c) := by
    rw [← map_mul, ← map_mul, hr.2.2.2.2.2.1, map_mul, map_mul]
  have hCA2 : ρ (φ a4_c) * ρ (φ a58) = ρ (φ a51) * ρ (φ a4_c) := by
    rw [← map_mul, ← map_mul, hr.2.2.2.2.2.2.1, map_mul, map_mul]
  have hA1_ne : ρ (φ a51) ≠ 1 := fun h1 =>
    hr.2.2.2.2.2.2.2 (a75 _ (hfaith (h1.trans (map_one ρ).symm) |>.trans (map_one φ).symm))
  have hv4 := a144 hA1 hA2 hA12 hA3 hC3 hCA1 hCA3 hCA2
  set Q₀₀ : Module.End ℂ V := ((1 : ℂ) / 4) • (1 + ρ (φ a51) + ρ (φ a58) + ρ (φ a131))
  obtain ⟨k, hk_sum, hk_ge⟩ := hv4.1
  have hk1 : 1 ≤ k := hk_ge (Or.inl hA1_ne)
  have hQ1 : Module.finrank ℂ (LinearMap.range Q₀₀) = 1 := by omega
  obtain ⟨c, hc3, hC_all, htrC, htrC2⟩ := hv4.2.2.2 hQ1
  let s : alternatingGroup (Fin 6) := a45 0 1 4 5 (by decide) (by decide)
  have hs_conj : s * φ a4_c * s⁻¹ = (φ a4_c) ^ 2 := by
    have hφc : φ a4_c = x := a127 (n := 6) (by omega)
    rw [hφc]
    have hsx : s * x = x ^ 2 * s := a60 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [hsx, mul_inv_cancel_right]
  have htr_eq : LinearMap.trace ℂ V ((ρ (φ a4_c)) ^ 2) = LinearMap.trace ℂ V (ρ (φ a4_c)) := by
    rw [← map_pow, ← hs_conj, a128]
  rw [htrC, htrC2] at htr_eq
  have hc1 : c = 1 := by
    rcases a119 hc3 with rfl | rfl | rfl
    · rfl
    · exact (a136 htr_eq.symm).elim
    · have h4 : (a10 ^ 2) ^ 2 = a10 := by linear_combination a10 * a38
      rw [h4] at htr_eq
      exact (a136 htr_eq).elim
  obtain ⟨v₀, hv₀⟩ : ∃ v : LinearMap.range Q₀₀, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
  have hv12 := (hv4.2.1 v₀.1).mp v₀.2
  have hvc : ρ (φ a4_c) v₀.1 = v₀.1 := by rw [hC_all v₀.1 v₀.2, hc1, one_smul]
  have hv_all : ∀ g : alternatingGroup (Fin 4), ρ (φ g) v₀.1 = v₀.1 :=
    a98 (ρ.comp φ) hv12.1 hv12.2 hvc
  have hv_mem : v₀.1 ∈ a34 ρ (a8 (Nat.sub_le 6 2)).range := by
    rintro _ ⟨g, rfl⟩
    exact hv_all g
  exact hv₀ (Subtype.ext (a122 (n := 6) (by omega) ρ hirr hgt hlt hv_mem))
lemma a167 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 7)) V)
    (hirr : ρ.IsIrreducible) (hgt : 1 < Module.finrank ℂ V) :
    6 ≤ Module.finrank ℂ V := by
  by_contra hlt
  push Not at hlt
  have : IsSimpleGroup (alternatingGroup (Fin 7)) := a43 (by omega)
  have hfaith : Function.Injective ρ := a35 ρ hirr hgt
  have hdim5 : Module.finrank ℂ V = 5 := by
    let φ₆ : alternatingGroup (Fin 6) →* alternatingGroup (Fin 7) := a8 (show 6 ≤ 7 by omega)
    let ρ₆ : Representation ℂ (alternatingGroup (Fin 6)) V := ρ.comp φ₆
    have hρ₆_nt : ∃ g : alternatingGroup (Fin 6), ρ₆ g ≠ 1 := by
      refine ⟨a48 0 1 2 (by decide) (by decide), fun h1 => ?_⟩
      exact a114 (by decide) (by decide) (by decide)
        (a75 _ (hfaith (h1.trans (map_one ρ).symm) |>.trans (map_one φ₆).symm))
    obtain ⟨U, hUirr, gU, hgU⟩ := a61 ρ₆ hρ₆_nt
    have hUdim_gt1 : 1 < Module.finrank ℂ U.toSubmodule := by
      have hne0 : Module.finrank ℂ U.toSubmodule ≠ 0 := by
        intro h0
        have hbot : U.toSubmodule = ⊥ := (Submodule.finrank_eq_zero (R := ℂ)).mp h0
        apply hgU; ext v
        have hv0 : v.1 = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact v.2
        have hgv0 : (U.toRepresentation gU v).1 = 0 := by
          rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact (U.toRepresentation gU v).2
        exact hgv0.trans hv0.symm
      have hne1 : Module.finrank ℂ U.toSubmodule ≠ 1 := by
        intro h1
        have : IsSimpleGroup (alternatingGroup (Fin 6)) := a43 (by omega)
        exact hgU (a65 (a141 (by omega))
          U.toRepresentation h1 gU)
      omega
    have hge5 : 5 ≤ Module.finrank ℂ U.toSubmodule := a159 U.toRepresentation hUirr hUdim_gt1
    have hleV : Module.finrank ℂ U.toSubmodule ≤ Module.finrank ℂ V := Submodule.finrank_le _
    omega
  let g : alternatingGroup (Fin 7) := a48 4 5 6 (by decide) (by decide)
  let s : alternatingGroup (Fin 7) := a45 4 5 0 1 (by decide) (by decide)
  have hg3 : g ^ 3 = 1 := a91 (by decide) (by decide) (by decide)
  have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
  have hsg : s * g = g ^ 2 * s := a60 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hST : ρ s * ρ g = (ρ g) ^ 2 * ρ s := by rw [← map_mul, hsg, map_mul, map_pow]
  have hSS : ρ s * ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hSS' : ρ s⁻¹ * ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hconj := a94 hT3 hSS hSS' hST
  have hρg_ne : ρ g ≠ 1 := fun h1 =>
    a114 (by decide) (by decide) (by decide) (hfaith (h1.trans (map_one ρ).symm))
  have hdw_ge1 : 1 ≤ Module.finrank ℂ (LinearMap.range (a14 (ρ g))) := hconj.2.2.2.1 hρg_ne
  have hsum5 : Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.range (a25 (ρ g))) +
      Module.finrank ℂ (LinearMap.range (a14 (ρ g))) +
      Module.finrank ℂ (LinearMap.range (a11 (ρ g))) := a104 hT3
  let φ₄ : alternatingGroup (Fin 4) →* alternatingGroup (Fin 7) := a8 (show 4 ≤ 7 by omega)
  have hcomm : ∀ h : alternatingGroup (Fin 4), φ₄ h * g = g * φ₄ h := fun h =>
    a69 (show 4 ≤ 7 by omega) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let W₁ := a92 ρ φ₄ hg3 hcomm
  let Ww := a84 ρ φ₄ hg3 hcomm
  let Ww2 := a86 ρ φ₄ hg3 hcomm
  have hr := a165
  have htriv_v4_of_le2 : ∀ (U : Subrepresentation (ρ.comp φ₄)),
      Module.finrank ℂ U.toSubmodule ≤ 2 →
      U.toRepresentation a51 = 1 ∧ U.toRepresentation a58 = 1 := by
    intro U hU2
    have hA1 : U.toRepresentation a51 * U.toRepresentation a51 = 1 := by
      rw [← map_mul, hr.1, map_one]
    have hA2 : U.toRepresentation a58 * U.toRepresentation a58 = 1 := by
      rw [← map_mul, hr.2.1, map_one]
    have hA12 : U.toRepresentation a51 * U.toRepresentation a58 =
        U.toRepresentation a58 * U.toRepresentation a51 := by
      rw [← map_mul, hr.2.2.1, map_mul]
    have hA3 : U.toRepresentation a131 = U.toRepresentation a51 * U.toRepresentation a58 := by
      change U.toRepresentation (a51 * a58) = _; rw [map_mul]
    have hC3 : (U.toRepresentation a4_c) ^ 3 = 1 := by rw [← map_pow, hr.2.2.2.1, map_one]
    have hCA1 : U.toRepresentation a4_c * U.toRepresentation a51 =
        U.toRepresentation a131 * U.toRepresentation a4_c := by
      rw [← map_mul, hr.2.2.2.2.1, map_mul]
    have hCA3 : U.toRepresentation a4_c * U.toRepresentation a131 =
        U.toRepresentation a58 * U.toRepresentation a4_c := by
      rw [← map_mul, hr.2.2.2.2.2.1, map_mul]
    have hCA2 : U.toRepresentation a4_c * U.toRepresentation a58 =
        U.toRepresentation a51 * U.toRepresentation a4_c := by
      rw [← map_mul, hr.2.2.2.2.2.2.1, map_mul]
    obtain ⟨k, hk_sum, hk_ge⟩ := (a144 hA1 hA2 hA12 hA3 hC3 hCA1 hCA3 hCA2).1
    by_contra hnot
    rw [not_and_or] at hnot
    have hk1 := hk_ge hnot
    omega
  have hWw_v4 := htriv_v4_of_le2 Ww (by change Module.finrank ℂ (LinearMap.range (a14 (ρ g))) ≤ 2; omega)
  have hWw2_v4 := htriv_v4_of_le2 Ww2 (by change Module.finrank ℂ (LinearMap.range (a11 (ρ g))) ≤ 2; omega)
  have hW1_a1_ne : W₁.toRepresentation a51 ≠ 1 := by
    intro h1
    have ha1_ne : ρ (φ₄ a51) ≠ 1 := fun h =>
      hr.2.2.2.2.2.2.2 (a75 _ (hfaith (h.trans (map_one ρ).symm) |>.trans (map_one φ₄).symm))
    apply ha1_ne; ext v
    have hvsplit : v = a25 (ρ g) v + a14 (ρ g) v + a11 (ρ g) v := by
      have h := congrArg (fun f : Module.End ℂ V => f v) (a115 (ρ g)).symm
      simpa using h
    have fix1 : ρ (φ₄ a51) (a25 (ρ g) v) = a25 (ρ g) v :=
      congrArg (fun f : Module.End ℂ W₁.toSubmodule => (f ⟨a25 (ρ g) v, ⟨v, rfl⟩⟩).1) h1
    have fixw : ρ (φ₄ a51) (a14 (ρ g) v) = a14 (ρ g) v :=
      congrArg (fun f : Module.End ℂ Ww.toSubmodule => (f ⟨a14 (ρ g) v, ⟨v, rfl⟩⟩).1) hWw_v4.1
    have fixw2 : ρ (φ₄ a51) (a11 (ρ g) v) = a11 (ρ g) v :=
      congrArg (fun f : Module.End ℂ Ww2.toSubmodule => (f ⟨a11 (ρ g) v, ⟨v, rfl⟩⟩).1) hWw2_v4.1
    conv_lhs => rw [hvsplit]
    rw [map_add, map_add, fix1, fixw, fixw2, ← hvsplit]; rfl
  have hA1_1 : W₁.toRepresentation a51 * W₁.toRepresentation a51 = 1 := by
    rw [← map_mul, hr.1, map_one]
  have hA2_1 : W₁.toRepresentation a58 * W₁.toRepresentation a58 = 1 := by
    rw [← map_mul, hr.2.1, map_one]
  have hA12_1 : W₁.toRepresentation a51 * W₁.toRepresentation a58 =
      W₁.toRepresentation a58 * W₁.toRepresentation a51 := by
    rw [← map_mul, hr.2.2.1, map_mul]
  have hA3_1 : W₁.toRepresentation a131 = W₁.toRepresentation a51 * W₁.toRepresentation a58 := by
    change W₁.toRepresentation (a51 * a58) = _; rw [map_mul]
  have hC3_1 : (W₁.toRepresentation a4_c) ^ 3 = 1 := by rw [← map_pow, hr.2.2.2.1, map_one]
  have hCA1_1 : W₁.toRepresentation a4_c * W₁.toRepresentation a51 =
      W₁.toRepresentation a131 * W₁.toRepresentation a4_c := by
    rw [← map_mul, hr.2.2.2.2.1, map_mul]
  have hCA3_1 : W₁.toRepresentation a4_c * W₁.toRepresentation a131 =
      W₁.toRepresentation a58 * W₁.toRepresentation a4_c := by
    rw [← map_mul, hr.2.2.2.2.2.1, map_mul]
  have hCA2_1 : W₁.toRepresentation a4_c * W₁.toRepresentation a58 =
      W₁.toRepresentation a51 * W₁.toRepresentation a4_c := by
    rw [← map_mul, hr.2.2.2.2.2.2.1, map_mul]
  have hv4_1 := a144 hA1_1 hA2_1 hA12_1 hA3_1 hC3_1 hCA1_1 hCA3_1 hCA2_1
  obtain ⟨k₁, hk1_sum, hk1_ge⟩ := hv4_1.1
  have hk1_pos : 1 ≤ k₁ := hk1_ge (Or.inl hW1_a1_ne)
  have hdim_W1 : Module.finrank ℂ (LinearMap.range (a25 (ρ g))) = 3 := by
    change Module.finrank ℂ W₁.toSubmodule = 3
    have : Module.finrank ℂ W₁.toSubmodule = Module.finrank ℂ (LinearMap.range (a25 (ρ g))) := rfl
    omega
  have hdim_Ww : Module.finrank ℂ (LinearMap.range (a14 (ρ g))) = 1 := by omega
  have hdim_Ww2 : Module.finrank ℂ (LinearMap.range (a11 (ρ g))) = 1 := by omega
  have hQ00_zero : Module.finrank ℂ (LinearMap.range
      (((1 : ℂ) / 4) • (1 + W₁.toRepresentation a51 + W₁.toRepresentation a58 +
        W₁.toRepresentation a131))) = 0 := by
    change Module.finrank ℂ W₁.toSubmodule = 3 at hdim_W1
    omega
  have htr1 : LinearMap.trace ℂ W₁.toSubmodule (W₁.toRepresentation a4_c) = 0 :=
    hv4_1.2.2.1 hQ00_zero
  have hdim_Ww' : Module.finrank ℂ Ww.toSubmodule = 1 := hdim_Ww
  have hdim_Ww2' : Module.finrank ℂ Ww2.toSubmodule = 1 := hdim_Ww2
  obtain ⟨α, hα3, hα_all, htrw⟩ := a106 hdim_Ww'
    (C := Ww.toRepresentation a4_c) (by rw [← map_pow, hr.2.2.2.1, map_one])
  obtain ⟨β, hβ3, _, htrw2⟩ := a106 hdim_Ww2'
    (C := Ww2.toRepresentation a4_c) (by rw [← map_pow, hr.2.2.2.1, map_one])
  have htr_c : LinearMap.trace ℂ V (ρ (φ₄ a4_c)) = α + β := by
    rw [a107 ρ φ₄ hg3 hcomm a4_c, htr1, htrw, htrw2, zero_add]
  have htr_g : LinearMap.trace ℂ V (ρ g) = 2 := by
    rw [hconj.2.2.2.2, hdim_W1, hdim_Ww]; norm_num
  have hφc_eq : φ₄ a4_c = a48 (0 : Fin 7) 1 2 (by decide) (by decide) :=
    a127 (n := 7) (by omega)
  obtain ⟨u, hu⟩ := a126 (n := 7) (by omega)
    (a₁ := 0) (b₁ := 1) (c₁ := 2) (a₂ := 4) (b₂ := 5) (c₂ := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htr_eq : LinearMap.trace ℂ V (ρ (φ₄ a4_c)) = LinearMap.trace ℂ V (ρ g) := by
    have hu' : u * φ₄ a4_c * u⁻¹ = g := by rw [hφc_eq]; exact hu
    rw [← hu', a128]
  rw [htr_c, htr_g] at htr_eq
  have hα1 : α = 1 := (a145 hα3 hβ3 htr_eq).1
  obtain ⟨h, v, hv, hne⟩ := a41 (n := 7) (by omega) ρ hirr hgt hlt
  have hv_mem : v ∈ Ww.toSubmodule := hv
  have hfix1 : ρ (φ₄ a51) v = v :=
    congrArg (fun f : Module.End ℂ Ww.toSubmodule => (f ⟨v, hv_mem⟩).1) hWw_v4.1
  have hfix2 : ρ (φ₄ a58) v = v :=
    congrArg (fun f : Module.End ℂ Ww.toSubmodule => (f ⟨v, hv_mem⟩).1) hWw_v4.2
  have hfixc : ρ (φ₄ a4_c) v = v := by
    have h := congrArg Subtype.val (hα_all ⟨v, hv_mem⟩)
    rw [hα1, one_smul] at h
    exact h
  exact hne (a98 (ρ.comp φ₄) hfix1 hfix2 hfixc h)
lemma a166 {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 8)) V)
    (hirr : ρ.IsIrreducible) (hgt : 1 < Module.finrank ℂ V) :
    7 ≤ Module.finrank ℂ V := by
  by_contra hlt
  push Not at hlt
  have : IsSimpleGroup (alternatingGroup (Fin 8)) := a43 (by omega)
  have hfaith : Function.Injective ρ := a35 ρ hirr hgt
  let g : alternatingGroup (Fin 8) := a48 5 6 7 (by decide) (by decide)
  let s : alternatingGroup (Fin 8) := a45 5 6 0 1 (by decide) (by decide)
  have hg3 : g ^ 3 = 1 := a91 (by decide) (by decide) (by decide)
  have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
  have hsg : s * g = g ^ 2 * s := a60 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hST : ρ s * ρ g = (ρ g) ^ 2 * ρ s := by rw [← map_mul, hsg, map_mul, map_pow]
  have hSS : ρ s * ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hSS' : ρ s⁻¹ * ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hconj := a94 hT3 hSS hSS' hST
  have hsum : Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.range (a25 (ρ g))) +
      Module.finrank ℂ (LinearMap.range (a14 (ρ g))) +
      Module.finrank ℂ (LinearMap.range (a11 (ρ g))) := a104 hT3
  let φ₅ : alternatingGroup (Fin 5) →* alternatingGroup (Fin 8) := a8 (show 5 ≤ 8 by omega)
  have hcomm5 : ∀ h : alternatingGroup (Fin 5), φ₅ h * g = g * φ₅ h := fun h =>
    a69 (show 5 ≤ 8 by omega) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  let W₁ := a92 ρ φ₅ hg3 hcomm5
  let Ww := a84 ρ φ₅ hg3 hcomm5
  let Ww2 := a86 ρ φ₅ hg3 hcomm5
  obtain ⟨h₀, v₀, hv₀, hne₀⟩ :=
    a41 (n := 8) (by omega) ρ hirr hgt hlt
  have hWw_nt : Ww.toRepresentation h₀ ≠ 1 := fun h1 =>
    hne₀ (congrArg (fun f : Module.End ℂ Ww.toSubmodule => (f ⟨v₀, hv₀⟩).1) h1)
  have hWw_inj : Function.Injective Ww.toRepresentation := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := a43 (by omega)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker Ww.toRepresentation) with
      hbot | htop
    · exact hbot
    · exfalso
      have : h₀ ∈ MonoidHom.ker Ww.toRepresentation := by rw [htop]; trivial
      exact hWw_nt this
  have hWw2_nt : ∃ h : alternatingGroup (Fin 5), Ww2.toRepresentation h ≠ 1 := by
    have hs_norm : s * φ₅ h₀ * s⁻¹ ∈ φ₅.range := by
      rw [a47]
      intro i hi
      have hsi_ge : 5 ≤ (s⁻¹.1 i).val := by
        change 5 ≤ ((Equiv.swap (5 : Fin 8) 6 * Equiv.swap (0 : Fin 8) 1)⁻¹ i).val
        have hsw : ∀ a b : Fin 8, (Equiv.swap a b)⁻¹ = Equiv.swap a b := Equiv.symm_swap
        rw [mul_inv_rev, hsw, hsw]
        change 5 ≤ (Equiv.swap (0 : Fin 8) 1 (Equiv.swap (5 : Fin 8) 6 i)).val
        by_cases hi5 : i = 5
        · subst hi5
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
          decide
        · by_cases hi6 : i = 6
          · subst hi6
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
            decide
          · rw [Equiv.swap_apply_of_ne_of_ne hi5 hi6,
              Equiv.swap_apply_of_ne_of_ne (by intro h; subst h; omega) (by intro h; subst h; omega)]
            exact hi
      change s.1 ((φ₅ h₀).1 (s⁻¹.1 i)) = i
      rw [a13 (show 5 ≤ 8 by omega) h₀ (s⁻¹.1 i) hsi_ge]
      exact Equiv.apply_symm_apply s.1 i
    obtain ⟨h₁, hh₁⟩ := hs_norm
    refine ⟨h₁, fun h1 => hne₀ ?_⟩
    have hv' : ρ s v₀ ∈ Ww2.toSubmodule := hconj.1 v₀ hv₀
    have hfix' : ρ (φ₅ h₁) (ρ s v₀) = ρ s v₀ :=
      congrArg (fun f : Module.End ℂ Ww2.toSubmodule => (f ⟨ρ s v₀, hv'⟩).1) h1
    calc ρ (φ₅ h₀) v₀
        = ρ s⁻¹ (ρ (s * φ₅ h₀ * s⁻¹) (ρ s v₀)) := by
            have hgrp : s⁻¹ * (s * φ₅ h₀ * s⁻¹) * s = φ₅ h₀ := by
              rw [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hgrp]
      _ = ρ s⁻¹ (ρ (φ₅ h₁) (ρ s v₀)) := by rw [← hh₁]
      _ = ρ s⁻¹ (ρ s v₀) := by rw [hfix']
      _ = v₀ := congrArg (fun f : Module.End ℂ V => f v₀) hSS'
  have hWw2_inj : Function.Injective Ww2.toRepresentation := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := a43 (by omega)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker Ww2.toRepresentation) with
      hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨h, hh⟩ := hWw2_nt
      have : h ∈ MonoidHom.ker Ww2.toRepresentation := by rw [htop]; trivial
      exact hh this
  let ι45 : alternatingGroup (Fin 4) →* alternatingGroup (Fin 5) := a8 (show 4 ≤ 5 by omega)
  have hr := a165
  have htr_zero_of_inj : ∀ (U : Subrepresentation (ρ.comp φ₅)),
      Function.Injective U.toRepresentation →
      Module.finrank ℂ U.toSubmodule ≤ 3 →
      3 ≤ Module.finrank ℂ U.toSubmodule ∧
        LinearMap.trace ℂ U.toSubmodule (U.toRepresentation (ι45 a4_c)) = 0 := by
    intro U hUinj hUle
    let σ : Representation ℂ (alternatingGroup (Fin 4)) U.toSubmodule :=
      U.toRepresentation.comp ι45
    have hA1 : σ a51 * σ a51 = 1 := by rw [← map_mul, hr.1, map_one]
    have hA2 : σ a58 * σ a58 = 1 := by rw [← map_mul, hr.2.1, map_one]
    have hA12 : σ a51 * σ a58 = σ a58 * σ a51 := by rw [← map_mul, hr.2.2.1, map_mul]
    have hA3 : σ a131 = σ a51 * σ a58 := by change σ (a51 * a58) = _; rw [map_mul]
    have hC3 : (σ a4_c) ^ 3 = 1 := by rw [← map_pow, hr.2.2.2.1, map_one]
    have hCA1 : σ a4_c * σ a51 = σ a131 * σ a4_c := by rw [← map_mul, hr.2.2.2.2.1, map_mul]
    have hCA3 : σ a4_c * σ a131 = σ a58 * σ a4_c := by rw [← map_mul, hr.2.2.2.2.2.1, map_mul]
    have hCA2 : σ a4_c * σ a58 = σ a51 * σ a4_c := by rw [← map_mul, hr.2.2.2.2.2.2.1, map_mul]
    have hA1_ne : σ a51 ≠ 1 := fun h1 =>
      hr.2.2.2.2.2.2.2 (a75 _ (hUinj (h1.trans (map_one _).symm) |>.trans (map_one ι45).symm))
    have hv4 := a144 hA1 hA2 hA12 hA3 hC3 hCA1 hCA3 hCA2
    obtain ⟨k, hk_sum, hk_ge⟩ := hv4.1
    have hk1 := hk_ge (Or.inl hA1_ne)
    have hQ0 : Module.finrank ℂ (LinearMap.range
        (((1 : ℂ) / 4) • (1 + σ a51 + σ a58 + σ a131))) = 0 := by omega
    exact ⟨by omega, hv4.2.2.1 hQ0⟩
  have hWw_le3 : Module.finrank ℂ Ww.toSubmodule ≤ 3 := by
    change Module.finrank ℂ (LinearMap.range (a14 (ρ g))) ≤ 3; omega
  have hWw2_le3 : Module.finrank ℂ Ww2.toSubmodule ≤ 3 := by
    change Module.finrank ℂ (LinearMap.range (a11 (ρ g))) ≤ 3; omega
  have hres_w := htr_zero_of_inj Ww hWw_inj hWw_le3
  have hres_w2 := htr_zero_of_inj Ww2 hWw2_inj hWw2_le3
  have hdim_Ww : Module.finrank ℂ (LinearMap.range (a14 (ρ g))) = 3 := by
    have := hres_w.1; change 3 ≤ Module.finrank ℂ (LinearMap.range (a14 (ρ g))) at this; omega
  have hdim_W1 : Module.finrank ℂ (LinearMap.range (a25 (ρ g))) = 0 := by omega
  have htr1 : LinearMap.trace ℂ W₁.toSubmodule (W₁.toRepresentation (ι45 a4_c)) = 0 := by
    have hbot : W₁.toSubmodule = ⊥ := (Submodule.finrank_eq_zero (R := ℂ)).mp hdim_W1
    have h0 : W₁.toRepresentation (ι45 a4_c) = 0 := by
      ext v
      have : (W₁.toRepresentation (ι45 a4_c) v).1 = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hbot]
        exact (W₁.toRepresentation (ι45 a4_c) v).2
      exact this
    rw [h0, map_zero]
  have htr_c : LinearMap.trace ℂ V (ρ (φ₅ (ι45 a4_c))) = 0 := by
    rw [a107 ρ φ₅ hg3 hcomm5 (ι45 a4_c), htr1, hres_w.2, hres_w2.2]
    ring
  have htr_g : LinearMap.trace ℂ V (ρ g) = -3 := by
    rw [hconj.2.2.2.2, hdim_W1, hdim_Ww]; norm_num
  have hφc_eq : φ₅ (ι45 a4_c) = a48 (0 : Fin 8) 1 2 (by decide) (by decide) := by
    have hcomp : φ₅ (ι45 a4_c) = a8 (show 4 ≤ 8 by omega) a4_c :=
      congrArg (fun f : alternatingGroup (Fin 4) →* alternatingGroup (Fin 8) => f a4_c)
        (a157 (show 4 ≤ 5 by omega) (show 5 ≤ 8 by omega))
    rw [hcomp]
    exact a127 (n := 8) (by omega)
  obtain ⟨u, hu⟩ := a126 (n := 8) (by omega)
    (a₁ := 0) (b₁ := 1) (c₁ := 2) (a₂ := 5) (b₂ := 6) (c₂ := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htr_eq : LinearMap.trace ℂ V (ρ (φ₅ (ι45 a4_c))) = LinearMap.trace ℂ V (ρ g) := by
    have hu' : u * φ₅ (ι45 a4_c) * u⁻¹ = g := by rw [hφc_eq]; exact hu
    rw [← hu', a128]
  rw [htr_c, htr_g] at htr_eq
  norm_num at htr_eq
lemma a129 (n : ℕ) (hn : 6 ≤ n) :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (alternatingGroup (Fin n)) V),
      ρ.IsIrreducible → 1 < Module.finrank ℂ V → n - 1 ≤ Module.finrank ℂ V := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hirr hgt
    by_cases h6 : n = 6
    · subst h6; exact a159 ρ hirr hgt
    by_cases h7 : n = 7
    · subst h7; exact a167 ρ hirr hgt
    by_cases h8 : n = 8
    · subst h8; exact a166 ρ hirr hgt
    have hn9 : 9 ≤ n := by omega
    by_contra hlt
    push Not at hlt
    let a : Fin n := ⟨n - 3, by omega⟩
    let b : Fin n := ⟨n - 2, by omega⟩
    let c : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
    have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]; omega
    have hca : c ≠ a := by simp [c, a, Fin.ext_iff]; omega
    let g : alternatingGroup (Fin n) := a48 a b c hab hbc
    let d : Fin n := ⟨0, by omega⟩
    let e : Fin n := ⟨1, by omega⟩
    have hde : d ≠ e := by simp [d, e, Fin.ext_iff]
    let s : alternatingGroup (Fin n) := a45 a b d e hab hde
    have hg3 : g ^ 3 = 1 := a91 hab hbc hca
    have hT3 : (ρ g) ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
    have hsg : s * g = g ^ 2 * s := a60 hab hbc hca hde
      (by simp [a, d, Fin.ext_iff]; omega) (by simp [a, e, Fin.ext_iff]; omega)
      (by simp [b, d, Fin.ext_iff]; omega) (by simp [b, e, Fin.ext_iff]; omega)
      (by simp [c, d, Fin.ext_iff]; omega) (by simp [c, e, Fin.ext_iff]; omega)
    have hST : ρ s * ρ g = (ρ g) ^ 2 * ρ s := by rw [← map_mul, hsg, map_mul, map_pow]
    have hSS : ρ s * ρ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hSS' : ρ s⁻¹ * ρ s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hconj := a94 hT3 hSS hSS' hST
    have hsum := a104 hT3
    let φ : alternatingGroup (Fin (n - 3)) →* alternatingGroup (Fin n) :=
      a8 (Nat.sub_le n 3)
    have hcomm : ∀ h : alternatingGroup (Fin (n - 3)), φ h * g = g * φ h := fun h =>
      a69 (Nat.sub_le n 3) h hab hbc hca
        (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [c]; omega)
    let Ww := a84 ρ φ hg3 hcomm
    obtain ⟨h₀, v₀, hv₀, hne₀⟩ :=
      a41 (by omega) ρ hirr hgt hlt
    have hWw_nt : ∃ h : alternatingGroup (Fin (n - 3)), Ww.toRepresentation h ≠ 1 :=
      ⟨h₀, fun h1 => hne₀ (congrArg (fun f : Module.End ℂ Ww.toSubmodule => (f ⟨v₀, hv₀⟩).1) h1)⟩
    obtain ⟨U, hUirr, gU, hgU⟩ := a61 Ww.toRepresentation hWw_nt
    have hUdim_gt1 : 1 < Module.finrank ℂ U.toSubmodule := by
      have hne0 : Module.finrank ℂ U.toSubmodule ≠ 0 := by
        intro h0
        have hbot : U.toSubmodule = ⊥ := (Submodule.finrank_eq_zero (R := ℂ)).mp h0
        apply hgU; ext v
        have hv0 : v.1 = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact v.2
        have hgv0 : (U.toRepresentation gU v).1 = 0 := by
          rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact (U.toRepresentation gU v).2
        exact congrArg Subtype.val (hgv0.trans hv0.symm)
      have hne1 : Module.finrank ℂ U.toSubmodule ≠ 1 := by
        intro h1
        have : IsSimpleGroup (alternatingGroup (Fin (n - 3))) := a43 (by omega)
        exact hgU (a65 (a141 (by omega))
          U.toRepresentation h1 gU)
      omega
    have hge_ih : (n - 3) - 1 ≤ Module.finrank ℂ U.toSubmodule :=
      ih (n - 3) (by omega) (by omega) U.toRepresentation hUirr hUdim_gt1
    have hU_le_Ww : Module.finrank ℂ U.toSubmodule ≤ Module.finrank ℂ Ww.toSubmodule :=
      Submodule.finrank_le _
    have hWw_eq : Module.finrank ℂ Ww.toSubmodule =
        Module.finrank ℂ (LinearMap.range (a14 (ρ g))) := rfl
    have h2w_le : 2 * Module.finrank ℂ (LinearMap.range (a14 (ρ g))) ≤ Module.finrank ℂ V := by
      omega
    omega
theorem alternating_not_sylow_of_seven_le (n : ℕ) (hn : 7 ≤ n) :
    ¬ HasSylowDegrees (alternatingGroup (Fin n)) := by
  intro hsylow
  obtain ⟨p, hp1, hplt, hdeg⟩ := a123 hn hsylow
  obtain ⟨ρ, hirr⟩ := a124 hdeg
  have hdim : Module.finrank ℂ (Fin p → ℂ) = p := by simp
  have hge := a129 n (by omega) ρ hirr (by omega)
  omega
end
end MO232254_A

namespace MO232254_B
open Representation Module
abbrev HasDegree (G : Type) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ (g : G) (v : Fin d → ℂ), v ∈ W → ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤
section RepPrelude
lemma b145 (G : Type*) [Finite G] [Nonempty G] :
    NeZero (Nat.card G : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
lemma b33 {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (f : IntertwiningMap ρ σ) (g : G) (v : V) :
    f (ρ g v) = σ g (f v) :=
  IntertwiningMap.isIntertwining ρ σ f g v
lemma b29 {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (g : G) (v : V) :
    e (ρ g v) = σ g (e v) :=
  IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
lemma b15 {G : Type} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    HasDegree G (Module.finrank ℂ V) := by
  have hnt : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have hbot : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v
      simp [Subsingleton.elim v 0]
    exact bot_ne_top hbot
  have hd : 0 < Module.finrank ℂ V := Module.finrank_pos
  refine ⟨hd, ?_⟩
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g => e.conj (ρ g)
      map_one' := by
        ext v
        simp
      map_mul' := fun g₁ g₂ => by
        ext v
        simp }
  refine ⟨ρ', fun W hW => ?_⟩
  let S : Subrepresentation ρ :=
    { toSubmodule := W.comap e.toLinearMap
      apply_mem_toSubmodule := fun g v hv => by
        have h1 := hW g (e v) hv
        simpa [ρ', LinearEquiv.conj_apply] using h1 }
  rcases eq_bot_or_eq_top S with hS | hS
  · left
    have hS' : W.comap e.toLinearMap = ⊥ := congrArg Subrepresentation.toSubmodule hS
    ext w
    have hmem : e.symm w ∈ W.comap e.toLinearMap ↔ e.symm w ∈ (⊥ : Submodule ℂ V) := by
      rw [hS']
    simpa using hmem
  · right
    have hS' : W.comap e.toLinearMap = ⊤ := congrArg Subrepresentation.toSubmodule hS
    ext w
    have hmem : e.symm w ∈ W.comap e.toLinearMap ↔ e.symm w ∈ (⊤ : Submodule ℂ V) := by
      rw [hS']
    simpa using hmem
lemma b123 {G : Type} [Group G] {d : ℕ} (hd : HasDegree G d) :
    ∃ ρ : Representation ℂ G (Fin d → ℂ), ρ.IsIrreducible := by
  rcases hd with ⟨hdpos, ρ, hρ⟩
  refine ⟨ρ, ?_⟩
  have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have hv : (fun _ : Fin d => (1 : ℂ)) ∈ (⊤ : Subrepresentation ρ) := trivial
    rw [← h] at hv
    have hv' : (fun _ : Fin d => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin d → ℂ)) := hv
    rw [Submodule.mem_bot] at hv'
    exact one_ne_zero (congrFun hv' ⟨0, hdpos⟩)
  have : Nontrivial (Subrepresentation ρ) := ⟨⟨⊥, ⊤, hne⟩⟩
  exact
    { eq_bot_or_eq_top := fun S => by
        rcases hρ S.toSubmodule (fun g v hv => S.apply_mem_toSubmodule g hv) with h | h
        · left; exact Subrepresentation.toSubmodule_injective h
        · right; exact Subrepresentation.toSubmodule_injective h }
lemma b104 {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) [hρ : ρ.IsIrreducible] : σ.IsIrreducible := by
  let oi : Subrepresentation σ ≃o Subrepresentation ρ :=
    { toFun := fun S =>
        { toSubmodule := S.toSubmodule.comap e.toLinearMap
          apply_mem_toSubmodule := fun g v hv => by
            change e (ρ g v) ∈ S.toSubmodule
            rw [b29 e g v]
            exact S.apply_mem_toSubmodule g hv }
      invFun := fun T =>
        { toSubmodule := T.toSubmodule.comap e.symm.toLinearMap
          apply_mem_toSubmodule := fun g w hw => by
            change e.symm (σ g w) ∈ T.toSubmodule
            rw [b29 e.symm g w]
            exact T.apply_mem_toSubmodule g hw }
      left_inv := fun S => by
        apply Subrepresentation.toSubmodule_injective
        ext w
        change e (e.symm w) ∈ S.toSubmodule ↔ w ∈ S.toSubmodule
        rw [e.apply_symm_apply]
      right_inv := fun T => by
        apply Subrepresentation.toSubmodule_injective
        ext v
        change e.symm (e v) ∈ T.toSubmodule ↔ v ∈ T.toSubmodule
        rw [e.symm_apply_apply]
      map_rel_iff' := fun {S₁ S₂} => by
        constructor
        · intro h w hw
          have h1 : e.symm w ∈ S₁.toSubmodule.comap e.toLinearMap := by
            change e (e.symm w) ∈ S₁.toSubmodule
            rw [e.apply_symm_apply]
            exact hw
          have h2 := h h1
          change e (e.symm w) ∈ S₂.toSubmodule at h2
          rwa [e.apply_symm_apply] at h2
        · intro h v hv
          exact h hv }
  exact oi.isSimpleOrder_iff.mpr hρ
def b9 {G V₁ V₂ W : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    {σ : Representation ℂ G W} (e : ρ₁.Equiv ρ₂) :
    IntertwiningMap ρ₁ σ ≃ₗ[ℂ] IntertwiningMap ρ₂ σ where
  toFun f := f.comp e.symm.toIntertwiningMap
  invFun g := g.comp e.toIntertwiningMap
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
def b11 {G V W₁ W₂ : Type*} [Group G]
    [AddCommMonoid V] [Module ℂ V] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    {ρ : Representation ℂ G V} {σ₁ : Representation ℂ G W₁}
    {σ₂ : Representation ℂ G W₂} (e : σ₁.Equiv σ₂) :
    IntertwiningMap ρ σ₁ ≃ₗ[ℂ] IntertwiningMap ρ σ₂ where
  toFun f := e.toIntertwiningMap.comp f
  invFun g := e.symm.toIntertwiningMap.comp g
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
noncomputable def b147 {G V W₁ W₂ : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W₁] [Module ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂]
    (ρ : Representation ℂ G V) (σ₁ : Representation ℂ G W₁) (σ₂ : Representation ℂ G W₂) :
    IntertwiningMap ρ (σ₁.prod σ₂) ≃ₗ[ℂ]
      IntertwiningMap ρ σ₁ × IntertwiningMap ρ σ₂ where
  toFun f := ((IntertwiningMap.fst ℂ σ₁ σ₂).comp f, (IntertwiningMap.snd ℂ σ₁ σ₂).comp f)
  invFun p := IntertwiningMap.prod p.1 p.2
  map_add' f₁ f₂ := by
    ext x <;> simp
  map_smul' c f := by
    ext x <;> simp
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    ext <;> rfl
  right_inv p := by
    ext x <;> simp
lemma b107 {G V W₁ W₂ : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
    [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ : Representation ℂ G V) (σ₁ : Representation ℂ G W₁) (σ₂ : Representation ℂ G W₂) :
    Module.finrank ℂ (IntertwiningMap ρ (σ₁.prod σ₂)) =
      Module.finrank ℂ (IntertwiningMap ρ σ₁) + Module.finrank ℂ (IntertwiningMap ρ σ₂) := by
  rw [(b147 ρ σ₁ σ₂).finrank_eq, Module.finrank_prod]
noncomputable def b124 {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {S T : Subrepresentation ρ} (h : IsCompl S T) :
    (S.toRepresentation.prod T.toRepresentation).Equiv ρ :=
  let h' : IsCompl S.toSubmodule T.toSubmodule :=
    { disjoint := by
        rw [disjoint_iff]
        exact congrArg Subrepresentation.toSubmodule h.disjoint.eq_bot
      codisjoint := by
        rw [codisjoint_iff]
        exact congrArg Subrepresentation.toSubmodule h.codisjoint.eq_top }
  Representation.Equiv.mk (Submodule.prodEquivOfIsCompl S.toSubmodule T.toSubmodule h') fun g => by
    apply LinearMap.ext
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    change ρ g x + ρ g y = ρ g (x + y)
    rw [map_add]
lemma b108 {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (S : Subrepresentation ρ) :
    ∃ T : Subrepresentation ρ, IsCompl S T := by
  have : NeZero (Nat.card G : ℂ) := b145 G
  exact exists_isCompl S
def b49 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (S : Subrepresentation ρ) :
    IntertwiningMap S.toRepresentation ρ where
  toLinearMap := S.toSubmodule.subtype
  isIntertwining' _ := rfl
lemma b98 {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (S : Subrepresentation ρ) :
    ∃ π : IntertwiningMap ρ S.toRepresentation,
      π.comp (b49 S) = IntertwiningMap.id S.toRepresentation := by
  obtain ⟨T, hST⟩ := b108 ρ S
  let e := b124 hST
  refine ⟨(IntertwiningMap.fst ℂ S.toRepresentation T.toRepresentation).comp
    e.symm.toIntertwiningMap, ?_⟩
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  have hx : e (x, 0) = b49 S x := by
    change (x : V) + (0 : V) = (x : V)
    rw [add_zero]
  change (e.symm (b49 S x)).1 = x
  rw [← hx, e.symm_apply_apply]
def b99 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (B : Subrepresentation ρ)
    (T : Subrepresentation B.toRepresentation) : Subrepresentation ρ where
  toSubmodule := T.toSubmodule.map B.toSubmodule.subtype
  apply_mem_toSubmodule g := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨B.toRepresentation g v, T.apply_mem_toSubmodule g hv, rfl⟩
noncomputable def b101 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (B : Subrepresentation ρ)
    (T : Subrepresentation B.toRepresentation) :
    T.toRepresentation.Equiv (b99 B T).toRepresentation :=
  let f : T.toSubmodule →ₗ[ℂ] (b99 B T).toSubmodule :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      have h1 : x.1.1 = y.1.1 := congrArg (fun a : (b99 B T).toSubmodule => a.1) h
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨w, ⟨v, hv, rfl⟩⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  Representation.Equiv.mk (LinearEquiv.ofBijective f hbij) fun g => by
    apply LinearMap.ext
    intro x
    rfl
lemma b120 {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hpos : 0 < Module.finrank ℂ V) :
    ∃ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Subrepresentation ρ, S ≠ ⊥ ∧ Module.finrank ℂ S.toSubmodule = n := by
    refine ⟨Module.finrank ℂ V, ⊤, ?_, finrank_top ℂ V⟩
    intro h
    have hsub : (⊤ : Submodule ℂ V) = ⊥ := congrArg Subrepresentation.toSubmodule h
    have h0 : Module.finrank ℂ (⊤ : Submodule ℂ V) = 0 := by rw [hsub]; exact finrank_bot ℂ V
    rw [finrank_top] at h0
    omega
  let n₀ := Nat.find hex
  obtain ⟨S, hS_ne, hS_dim⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  have hS_pos : 0 < Module.finrank ℂ S.toSubmodule := by
    by_contra h0
    have h0' : Module.finrank ℂ S.toSubmodule = 0 := by omega
    have hbot : S.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h0'
    exact hS_ne (Subrepresentation.toSubmodule_injective hbot)
  have hne : (⊥ : Subrepresentation S.toRepresentation) ≠ ⊤ := by
    intro h
    have hsub : (⊥ : Submodule ℂ S.toSubmodule) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have h0 : Module.finrank ℂ (⊤ : Submodule ℂ S.toSubmodule) = 0 := by
      rw [← hsub]; exact finrank_bot ℂ S.toSubmodule
    rw [finrank_top] at h0
    omega
  have : Nontrivial (Subrepresentation S.toRepresentation) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine { eq_bot_or_eq_top := fun T => ?_ }
  by_cases hT : T = ⊥
  · left; exact hT
  · right
    let L := b99 S T
    have hL_le : L.toSubmodule ≤ S.toSubmodule := by
      rintro _ ⟨v, _, rfl⟩
      exact v.2
    have hL_ne : L ≠ ⊥ := by
      intro hL
      apply hT
      apply Subrepresentation.toSubmodule_injective
      ext x
      constructor
      · intro hx
        have hmem : (x : V) ∈ L.toSubmodule := ⟨x, hx, rfl⟩
        rw [congrArg Subrepresentation.toSubmodule hL] at hmem
        have hmem' : (x : V) ∈ (⊥ : Submodule ℂ V) := hmem
        rw [Submodule.mem_bot] at hmem'
        change x ∈ (⊥ : Submodule ℂ S.toSubmodule)
        rw [Submodule.mem_bot]
        exact Subtype.ext hmem'
      · intro hx
        have hx' : x ∈ (⊥ : Submodule ℂ S.toSubmodule) := hx
        rw [Submodule.mem_bot] at hx'
        rw [hx']
        exact T.toSubmodule.zero_mem
    have hL_dim_ge : Module.finrank ℂ S.toSubmodule ≤ Module.finrank ℂ L.toSubmodule := by
      rw [hS_dim]
      exact Nat.find_min' hex ⟨L, hL_ne, rfl⟩
    have hL_dim_le : Module.finrank ℂ L.toSubmodule ≤ Module.finrank ℂ S.toSubmodule :=
      Submodule.finrank_mono hL_le
    have hL_eq_S : L.toSubmodule = S.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hL_le (le_antisymm hL_dim_le hL_dim_ge)
    apply Subrepresentation.toSubmodule_injective
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : (x : V) ∈ L.toSubmodule := hL_eq_S.symm ▸ x.2
      rcases hx with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
def b135 {G ι : Type*} [Group G] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) : Representation ℂ G (∀ i, V i) where
  toFun g :=
    { toFun := fun v i => ρ i g (v i)
      map_add' := fun v₁ v₂ => by ext i; simp
      map_smul' := fun c v => by ext i; simp }
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp
def b168 {G ι W : Type*} [Group G] {V : ι → Type*}
    [AddCommGroup W] [Module ℂ W] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : Representation ℂ G W) (ρ : ∀ i, Representation ℂ G (V i)) :
    IntertwiningMap σ (b135 ρ) ≃ₗ[ℂ] ∀ i, IntertwiningMap σ (ρ i) where
  toFun f i :=
    { toFun := fun w => f w i
      map_add' := fun w₁ w₂ => by simp
      map_smul' := fun c w => by simp
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro w
        exact congrFun (b33 f g w) i }
  invFun F :=
    { toFun := fun w i => F i w
      map_add' := fun w₁ w₂ => by ext i; simp
      map_smul' := fun c w => by ext i; simp
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro w
        ext i
        exact b33 (F i) g w }
  map_add' _ _ := by ext i w; rfl
  map_smul' _ _ := by ext i w; rfl
  left_inv _ := by ext w i; rfl
  right_inv _ := by ext i w; rfl
noncomputable def b169 {G ι W : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [AddCommGroup W] [Module ℂ W]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (σ : Representation ℂ G W) :
    IntertwiningMap (b135 ρ) σ ≃ₗ[ℂ] ∀ i, IntertwiningMap (ρ i) σ where
  toFun f i :=
    { toFun := fun v => f (Pi.single i v)
      map_add' := fun v₁ v₂ => by rw [Pi.single_add, map_add]
      map_smul' := fun c v => by simp [Pi.single_smul, map_smul]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        have hs : b135 ρ g (Pi.single i v) = Pi.single i (ρ i g v) := by
          ext j
          by_cases h : j = i
          · subst h; simp [b135]
          · simp [b135, h]
        change f (Pi.single i (ρ i g v)) = σ g (f (Pi.single i v))
        rw [← hs]
        exact b33 f g (Pi.single i v) }
  invFun F :=
    { toFun := fun v => ∑ i : ι, F i (v i)
      map_add' := fun v₁ v₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        simp [b135, map_sum, b33] }
  map_add' _ _ := by ext i v; rfl
  map_smul' _ _ := by ext i v; rfl
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v = ∑ i : ι, Pi.single i (v i) := by
      ext j
      simp
    change ∑ i : ι, f (Pi.single i (v i)) = f v
    conv_rhs => rw [hv]
    rw [map_sum]
  right_inv F := by
    ext i v
    change (∑ j : ι, F j (Pi.single i v j)) = F i v
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
lemma b47 {G ι W : Type*} [Group G] [Fintype ι]
    {V : ι → Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (σ : Representation ℂ G W) (ρ : ∀ i, Representation ℂ G (V i)) :
    Module.finrank ℂ (IntertwiningMap σ (b135 ρ)) =
      ∑ i : ι, Module.finrank ℂ (IntertwiningMap σ (ρ i)) := by
  rw [(b168 σ ρ).finrank_eq, Module.finrank_pi_fintype]
lemma b81 {G ι W : Type*} [Group G] [Fintype ι]
    {V : ι → Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (σ : Representation ℂ G W) :
    Module.finrank ℂ (IntertwiningMap (b135 ρ) σ) =
      ∑ i : ι, Module.finrank ℂ (IntertwiningMap (ρ i) σ) := by
  classical
  rw [(b169 ρ σ).finrank_eq, Module.finrank_pi_fintype]
lemma b91 {G : Type*} [Group G] [Finite G] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ (m : ℕ) (S : Fin m → Subrepresentation ρ),
        (∀ i, (S i).toRepresentation.IsIrreducible) ∧
        Nonempty (ρ.Equiv (b135 (fun i => (S i).toRepresentation))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ ρ hdim
    by_cases hn : n = 0
    · refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ⟨?_⟩⟩
      have : Subsingleton V := (Module.finrank_zero_iff (R := ℂ)).mp (hdim.trans hn)
      exact Representation.Equiv.mk
        { toFun := fun _ i => Fin.elim0 i
          invFun := fun _ => 0
          map_add' := fun _ _ => by ext i; exact Fin.elim0 i
          map_smul' := fun _ _ => by ext i; exact Fin.elim0 i
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => by ext i; exact Fin.elim0 i }
        fun g => by apply LinearMap.ext; intro v; ext i; exact Fin.elim0 i
    · have hpos : 0 < Module.finrank ℂ V := by omega
      obtain ⟨A, hA⟩ := b120 ρ hpos
      obtain ⟨B, hAB⟩ := b108 ρ A
      let eAB := b124 hAB
      have hdim_eq : Module.finrank ℂ A.toSubmodule + Module.finrank ℂ B.toSubmodule = n := by
        rw [← hdim, ← eAB.toLinearEquiv.finrank_eq, Module.finrank_prod]
      have hA_pos : 0 < Module.finrank ℂ A.toSubmodule := by
        by_contra h0
        have : Subsingleton A.toSubmodule :=
          (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
        have hbot : (⊥ : Subrepresentation A.toRepresentation) = ⊤ := by
          ext x
          simp [Subsingleton.elim x 0]
        exact bot_ne_top hbot
      have hB_lt : Module.finrank ℂ B.toSubmodule < n := by omega
      obtain ⟨m, T, hT_irred, ⟨eB⟩⟩ := ih _ hB_lt B.toRepresentation rfl
      let S : Fin (m + 1) → Subrepresentation ρ :=
        Fin.cons A (fun j => b99 B (T j))
      have hS_irred : ∀ i : Fin (m + 1), (S i).toRepresentation.IsIrreducible := by
        intro i
        refine Fin.cases ?_ ?_ i
        · exact hA
        · intro j
          have := hT_irred j
          exact b104 (b101 B (T j))
      let eLift : (b135 (fun j => (T j).toRepresentation)).Equiv
          (b135 (fun j => (b99 B (T j)).toRepresentation)) :=
        Representation.Equiv.mk
          { toFun := fun v j => b101 B (T j) (v j)
            invFun := fun v j => (b101 B (T j)).symm (v j)
            map_add' := fun _ _ => by ext j; simp
            map_smul' := fun _ _ => by ext j; simp
            left_inv := fun v => by ext j; simp
            right_inv := fun v => by ext j; simp }
          fun g => by
            apply LinearMap.ext
            intro v
            ext j
            exact congrArg Subtype.val (b29 (b101 B (T j)) g (v j))
      let eB' := eB.trans eLift
      let eCons : (A.toRepresentation.prod
          (b135 (fun j => (b99 B (T j)).toRepresentation))).Equiv
          (b135 (fun i => (S i).toRepresentation)) :=
        Representation.Equiv.mk
          { toFun := fun p => Fin.cons (α := fun i => (S i).toSubmodule) p.1 p.2
            invFun := fun f => (f 0, fun j => f j.succ)
            map_add' := fun p₁ p₂ => by
              ext i
              refine Fin.cases ?_ ?_ i
              · rfl
              · intro j; rfl
            map_smul' := fun c p => by
              ext i
              refine Fin.cases ?_ ?_ i
              · rfl
              · intro j; rfl
            left_inv := fun p => by
              ext
              · rfl
              · rfl
            right_inv := fun f => by
              ext i
              refine Fin.cases ?_ ?_ i
              · rfl
              · intro j; rfl }
          fun g => by
            apply LinearMap.ext
            intro p
            ext i
            refine Fin.cases ?_ ?_ i
            · rfl
            · intro j; rfl
      let eProd : (A.toRepresentation.prod B.toRepresentation).Equiv
          (A.toRepresentation.prod
            (b135 (fun j => (b99 B (T j)).toRepresentation))) :=
        Representation.Equiv.mk
          ((LinearEquiv.refl ℂ A.toSubmodule).prodCongr eB'.toLinearEquiv) fun g => by
            apply LinearMap.ext
            rintro ⟨a, b⟩
            apply Prod.ext
            · rfl
            · exact b29 eB' g b
      exact ⟨m + 1, S, hS_irred, ⟨(eAB.symm.trans eProd).trans eCons⟩⟩
def b48 (G : Type*) [Group G] : Representation ℂ G (G → ℂ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]
def b131 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) :
    IntertwiningMap ρ (b48 G) ≃ₗ[ℂ] Module.Dual ℂ V where
  toFun Φ :=
    { toFun := fun v => Φ v 1
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  invFun φ :=
    { toFun := fun v x => φ (ρ x⁻¹ v)
      map_add' := fun v₁ v₂ => by ext x; simp
      map_smul' := fun c v => by ext x; simp
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro v
        ext x
        change φ (ρ x⁻¹ (ρ g v)) = φ (ρ (g⁻¹ * x)⁻¹ v)
        rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl
  left_inv Φ := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    ext x
    have h := congrFun (b33 Φ x⁻¹ v) 1
    simpa [b48] using h
  right_inv φ := by
    ext v
    simp
lemma b53 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Module.finrank ℂ (IntertwiningMap ρ (b48 G)) = Module.finrank ℂ V := by
  rw [(b131 ρ).finrank_eq, Subspace.dual_finrank_eq]
lemma b116 (G : Type*) [Group G] [Fintype G] :
    ∃ (m : ℕ) (S : Fin m → Subrepresentation (b48 G)),
      (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      Nonempty ((b48 G).Equiv (b135 (fun i => (S i).toRepresentation))) :=
  b91 (Module.finrank ℂ (G → ℂ)) (b48 G) rfl
noncomputable def b64 (G : Type*) [Group G] [Fintype G] : ℕ :=
  (b116 G).choose
noncomputable def b12 (G : Type*) [Group G] [Fintype G] :
    Fin (b64 G) → Subrepresentation (b48 G) :=
  (b116 G).choose_spec.choose
lemma b67 (G : Type*) [Group G] [Fintype G]
    (j : Fin (b64 G)) : (b12 G j).toRepresentation.IsIrreducible :=
  (b116 G).choose_spec.choose_spec.1 j
noncomputable def b160 (G : Type*) [Group G] [Fintype G] :
    (b48 G).Equiv (b135 (fun j => (b12 G j).toRepresentation)) :=
  Classical.choice (b116 G).choose_spec.choose_spec.2
noncomputable def b140 (G : Type*) [Group G] [Fintype G]
    (j : Fin (b64 G)) : Fin (b64 G) :=
  letI := Classical.decPred
    (fun j' : Fin (b64 G) =>
      Nonempty ((b12 G j).toRepresentation.Equiv
        (b12 G j').toRepresentation))
  (Finset.univ.filter (fun j' =>
    Nonempty ((b12 G j).toRepresentation.Equiv
      (b12 G j').toRepresentation))).min'
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨Representation.Equiv.refl _⟩⟩⟩
lemma b127 (G : Type*) [Group G] [Fintype G]
    (j : Fin (b64 G)) :
    Nonempty ((b12 G j).toRepresentation.Equiv
      (b12 G (b140 G j)).toRepresentation) := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun j' =>
      Nonempty ((b12 G j).toRepresentation.Equiv
        (b12 G j').toRepresentation)))
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨Representation.Equiv.refl _⟩⟩⟩
  exact (Finset.mem_filter.mp hmem).2
lemma b153 {G : Type*} [Group G] [Fintype G]
    {j₁ j₂ : Fin (b64 G)}
    (h : Nonempty ((b12 G j₁).toRepresentation.Equiv
      (b12 G j₂).toRepresentation)) :
    b140 G j₁ = b140 G j₂ := by
  classical
  rcases h with ⟨e⟩
  have hset :
      Finset.univ.filter (fun j' =>
        Nonempty ((b12 G j₁).toRepresentation.Equiv
          (b12 G j').toRepresentation)) =
      Finset.univ.filter (fun j' =>
        Nonempty ((b12 G j₂).toRepresentation.Equiv
          (b12 G j').toRepresentation)) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e'⟩ => ⟨e.symm.trans e'⟩, fun ⟨e'⟩ => ⟨e.trans e'⟩⟩
  unfold b140
  congr 1
noncomputable def b94 (G : Type*) [Group G] [Fintype G] :
    Finset (Fin (b64 G)) :=
  Finset.univ.image (b140 G)
noncomputable def b1 (G : Type*) [Group G] [Fintype G] : ℕ :=
  (b94 G).card
noncomputable def b0 (G : Type*) [Group G] [Fintype G]
    (k : Fin (b1 G)) : Subrepresentation (b48 G) :=
  b12 G ((b94 G).equivFin.symm k).1
instance irrepSub_isIrreducible (G : Type*) [Group G] [Fintype G]
    (k : Fin (b1 G)) : (b0 G k).toRepresentation.IsIrreducible :=
  b67 G _
lemma b74 {G : Type*} [Group G] [Fintype G]
    {k₁ k₂ : Fin (b1 G)} (hne : k₁ ≠ k₂) :
    IsEmpty ((b0 G k₁).toRepresentation.Equiv (b0 G k₂).toRepresentation) := by
  refine ⟨fun e => hne ?_⟩
  let a₁ := (b94 G).equivFin.symm k₁
  let a₂ := (b94 G).equivFin.symm k₂
  rcases Finset.mem_image.mp a₁.2 with ⟨j₁, _, hj₁⟩
  rcases Finset.mem_image.mp a₂.2 with ⟨j₂, _, hj₂⟩
  have he₁ := b127 G j₁
  have he₂ := b127 G j₂
  rw [hj₁] at he₁
  rw [hj₂] at he₂
  have hj : Nonempty ((b12 G j₁).toRepresentation.Equiv
      (b12 G j₂).toRepresentation) :=
    ⟨(Classical.choice he₁).trans (e.trans (Classical.choice he₂).symm)⟩
  have ha : a₁.1 = a₂.1 := by
    rw [← hj₁, ← hj₂]
    exact b153 hj
  exact (b94 G).equivFin.symm.injective (Subtype.ext ha)
lemma b2 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    ∃! k : Fin (b1 G), Nonempty (ρ.Equiv (b0 G k).toRepresentation) := by
  have hpos : 0 < Module.finrank ℂ (IntertwiningMap ρ (b48 G)) := by
    rw [b53]
    by_contra h0
    have : Subsingleton V := (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
    have hbot : (⊥ : Subrepresentation ρ) = ⊤ := by
      ext v; simp [Subsingleton.elim v 0]
    exact bot_ne_top hbot
  rw [(b11 (b160 G)).finrank_eq,
    b47] at hpos
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hnt : Nontrivial (IntertwiningMap ρ (b12 G j).toRepresentation) :=
    (Module.finrank_pos_iff (R := ℂ)).mp (Nat.pos_of_ne_zero hj)
  obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap ρ (b12 G j).toRepresentation)
  have := b67 G j
  have hbij : Function.Bijective f :=
    (IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  let e₁ : ρ.Equiv (b12 G j).toRepresentation := f.ofBijective hbij
  let e₂ := Classical.choice (b127 G j)
  let c : b94 G := ⟨b140 G j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let k : Fin (b1 G) := (b94 G).equivFin c
  have hk : b0 G k = b12 G (b140 G j) := by
    simp [b0, k, c]
  refine ⟨k, ⟨e₁.trans (hk.symm ▸ e₂)⟩, fun k' ⟨e'⟩ => ?_⟩
  by_contra hne
  have he : Nonempty ((b0 G k').toRepresentation.Equiv (b0 G k).toRepresentation) :=
    ⟨e'.symm.trans (e₁.trans (hk.symm ▸ e₂))⟩
  exact (b74 hne).false (Classical.choice he)
noncomputable def mult (G : Type*) [Group G] [Fintype G]
    (k : Fin (b1 G)) {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ G V) : ℕ :=
  Module.finrank ℂ (IntertwiningMap (b0 G k).toRepresentation ρ)
lemma b139 {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : ρ.Equiv σ) (k : Fin (b1 G)) :
    mult G k ρ = mult G k σ :=
  (b11 e).finrank_eq
lemma b184 (G : Type*) [Group G] [Fintype G] (k k₀ : Fin (b1 G)) :
    mult G k (b0 G k₀).toRepresentation = if k = k₀ then 1 else 0 := by
  by_cases h : k = k₀
  · subst h
    simp [mult, IsIrreducible.finrank_intertwiningMap_self]
  · have := b74 h
    simp [mult, h, Module.finrank_zero_of_subsingleton]
lemma b58 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {k₀ : Fin (b1 G)} (e : ρ.Equiv (b0 G k₀).toRepresentation)
    (k : Fin (b1 G)) :
    mult G k ρ = if k = k₀ then 1 else 0 := by
  rw [b139 e, b184]
lemma b66 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    Module.finrank ℂ V =
      ∑ k : Fin (b1 G), mult G k ρ * Module.finrank ℂ (b0 G k).toSubmodule := by
  obtain ⟨m, S, hS, ⟨e⟩⟩ := b91 (Module.finrank ℂ V) ρ rfl
  let idx : Fin m → Fin (b1 G) := fun i =>
    have := hS i
    (b2 (S i).toRepresentation).choose
  have hidx : ∀ i, Nonempty ((S i).toRepresentation.Equiv (b0 G (idx i)).toRepresentation) :=
    fun i => by
      have := hS i
      exact (b2 (S i).toRepresentation).choose_spec.1
  have hmult : ∀ k, mult G k ρ = ∑ i : Fin m, if k = idx i then 1 else 0 := by
    intro k
    rw [b139 e, mult, b47]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact b58 (Classical.choice (hidx i)) k
  calc
    Module.finrank ℂ V
      = ∑ i : Fin m, Module.finrank ℂ (S i).toSubmodule := by
          rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    _ = ∑ i : Fin m, Module.finrank ℂ (b0 G (idx i)).toSubmodule := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (Classical.choice (hidx i)).toLinearEquiv.finrank_eq
    _ = ∑ i : Fin m, ∑ k : Fin (b1 G),
          (if k = idx i then 1 else 0) * Module.finrank ℂ (b0 G k).toSubmodule := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
    _ = ∑ k : Fin (b1 G),
          (∑ i : Fin m, if k = idx i then 1 else 0) * Module.finrank ℂ (b0 G k).toSubmodule := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ k : Fin (b1 G), mult G k ρ * Module.finrank ℂ (b0 G k).toSubmodule := by
          refine Finset.sum_congr rfl fun k _ => by rw [hmult k]
lemma b5 {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Module.finrank ℂ (IntertwiningMap ρ σ) =
      ∑ k : Fin (b1 G), mult G k ρ * mult G k σ := by
  obtain ⟨m, S, hS, ⟨e⟩⟩ := b91 (Module.finrank ℂ V) ρ rfl
  let idx : Fin m → Fin (b1 G) := fun i =>
    have := hS i
    (b2 (S i).toRepresentation).choose
  have hidx : ∀ i, Nonempty ((S i).toRepresentation.Equiv (b0 G (idx i)).toRepresentation) :=
    fun i => by
      have := hS i
      exact (b2 (S i).toRepresentation).choose_spec.1
  have hmult : ∀ k, mult G k ρ = ∑ i : Fin m, if k = idx i then 1 else 0 := by
    intro k
    rw [b139 e, mult, b47]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact b58 (Classical.choice (hidx i)) k
  calc
    Module.finrank ℂ (IntertwiningMap ρ σ)
      = ∑ i : Fin m, Module.finrank ℂ (IntertwiningMap (S i).toRepresentation σ) := by
          rw [(b9 e).finrank_eq, b81]
    _ = ∑ i : Fin m, mult G (idx i) σ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (b9 (Classical.choice (hidx i))).finrank_eq
    _ = ∑ i : Fin m, ∑ k : Fin (b1 G), (if k = idx i then 1 else 0) * mult G k σ := by
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = ∑ k : Fin (b1 G),
          (∑ i : Fin m, if k = idx i then 1 else 0) * mult G k σ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = ∑ k : Fin (b1 G), mult G k ρ * mult G k σ := by
          refine Finset.sum_congr rfl fun k _ => by rw [hmult k]
lemma b25 {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Module.finrank ℂ (IntertwiningMap ρ σ) = Module.finrank ℂ (IntertwiningMap σ ρ) := by
  rw [b5, b5]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
lemma b65 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ Module.finrank ℂ (IntertwiningMap ρ ρ) = 1 := by
  constructor
  · intro h
    exact IsIrreducible.finrank_intertwiningMap_self ρ
  · intro h1
    rw [b5] at h1
    have hpos : ∑ k : Fin (b1 G), mult G k ρ * mult G k ρ ≠ 0 := by omega
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    have hm_pos : 0 < mult G k₀ ρ := by
      by_contra h0
      have : mult G k₀ ρ = 0 := by omega
      simp [this] at hk₀
    have hle : mult G k₀ ρ * mult G k₀ ρ ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => mult G k ρ * mult G k ρ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
    have hm1 : mult G k₀ ρ = 1 := by nlinarith
    have hother : ∀ k : Fin (b1 G), k ≠ k₀ → mult G k ρ = 0 := by
      intro k hk
      have hsum := Finset.add_sum_erase _ (fun j => mult G j ρ * mult G j ρ) (Finset.mem_univ k₀)
      rw [h1, hm1] at hsum
      have hzero : ∑ j ∈ Finset.univ.erase k₀, mult G j ρ * mult G j ρ = 0 := by omega
      have hkj : mult G k ρ * mult G k ρ = 0 :=
        (Finset.sum_eq_zero_iff.mp hzero) k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      exact mul_self_eq_zero.mp hkj
    have hdim : Module.finrank ℂ V = Module.finrank ℂ (b0 G k₀).toSubmodule := by
      rw [b66 ρ, Finset.sum_eq_single k₀]
      · simp [hm1]
      · intro k _ hk
        rw [hother k hk, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    have hnt : Nontrivial (IntertwiningMap (b0 G k₀).toRepresentation ρ) :=
      (Module.finrank_pos_iff (R := ℂ)).mp (show 0 < mult G k₀ ρ by omega)
    obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap (b0 G k₀).toRepresentation ρ)
    have hinj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
    have hbij : Function.Bijective f :=
      ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm |>.mp hinj⟩
    exact b104 (f.ofBijective hbij)
lemma b96 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h2 : Module.finrank ℂ (IntertwiningMap ρ ρ) = 2) :
    ∃ k₁ k₂ : Fin (b1 G), k₁ ≠ k₂ ∧
      ∀ k : Fin (b1 G),
        mult G k ρ = (if k = k₁ then 1 else 0) + (if k = k₂ then 1 else 0) := by
  rw [b5] at h2
  have hle1 : ∀ k, mult G k ρ ≤ 1 := by
    intro k
    have hle : mult G k ρ * mult G k ρ ≤ 2 := by
      rw [← h2]
      exact Finset.single_le_sum (f := fun j => mult G j ρ * mult G j ρ)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    nlinarith
  have hsq : ∀ k, mult G k ρ * mult G k ρ = mult G k ρ := by
    intro k
    have := hle1 k
    interval_cases mult G k ρ <;> rfl
  have hsum : ∑ k : Fin (b1 G), mult G k ρ = 2 := by
    simpa [hsq] using h2
  have hne0 : ∑ k : Fin (b1 G), mult G k ρ ≠ 0 := by omega
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
  have hm₁ : mult G k₁ ρ = 1 := by have := hle1 k₁; omega
  have herase1 : ∑ k ∈ Finset.univ.erase k₁, mult G k ρ = 1 := by
    have := Finset.add_sum_erase _ (fun k => mult G k ρ) (Finset.mem_univ k₁)
    omega
  have herase1_ne : ∑ k ∈ Finset.univ.erase k₁, mult G k ρ ≠ 0 := by omega
  obtain ⟨k₂, hk₂_mem, hk₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero herase1_ne
  have hne : k₁ ≠ k₂ := (Finset.mem_erase.mp hk₂_mem).1.symm
  have hm₂ : mult G k₂ ρ = 1 := by have := hle1 k₂; omega
  have hrest : ∀ k, k ≠ k₁ → k ≠ k₂ → mult G k ρ = 0 := by
    intro k hne1 hne2
    have h0 : ∑ j ∈ (Finset.univ.erase k₁).erase k₂, mult G j ρ = 0 := by
      have := Finset.add_sum_erase (Finset.univ.erase k₁) (fun j => mult G j ρ) hk₂_mem
      omega
    exact (Finset.sum_eq_zero_iff.mp h0) k
      (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, Finset.mem_univ k⟩⟩)
  refine ⟨k₁, k₂, hne, fun k => ?_⟩
  by_cases h1 : k = k₁
  · subst h1; simp [hm₁, hne]
  · by_cases h2' : k = k₂
    · subst h2'; simp [hm₂, hne.symm]
    · simp [h1, h2', hrest k h1 h2']
lemma b146 (G : Type*) [Group G] [Fintype G] (k : Fin (b1 G)) :
    mult G k (b48 G) = Module.finrank ℂ (b0 G k).toSubmodule :=
  b53 _
lemma b112 (G : Type*) [Group G] [Fintype G] :
    Fintype.card G =
      ∑ k : Fin (b1 G),
        Module.finrank ℂ (b0 G k).toSubmodule *
          Module.finrank ℂ (b0 G k).toSubmodule := by
  have h := b66 (b48 G)
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, b146] at h
  exact h
noncomputable def b85 (G : Type*) [Group G] :
    Submodule ℂ (IntertwiningMap (b48 G) (b48 G)) where
  carrier := {z | ∀ T : IntertwiningMap (b48 G) (b48 G), z * T = T * z}
  zero_mem' T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    simp
  add_mem' {z₁ z₂} h₁ h₂ T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    have e1 := congrArg (fun S : IntertwiningMap (b48 G) (b48 G) => S f) (h₁ T)
    have e2 := congrArg (fun S : IntertwiningMap (b48 G) (b48 G) => S f) (h₂ T)
    change z₁ (T f) + z₂ (T f) = T (z₁ f + z₂ f)
    rw [map_add]
    exact congrArg₂ (· + ·) e1 e2
  smul_mem' c {z} hz T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    have e := congrArg (fun S : IntertwiningMap (b48 G) (b48 G) => S f) (hz T)
    change c • z (T f) = T (c • z f)
    rw [map_smul]
    exact congrArg (c • ·) e
lemma b137 (G : Type*) [Group G] [Fintype G] :
    Module.finrank ℂ (b85 G) ≤ b1 G := by
  let π : ∀ k : Fin (b1 G),
      IntertwiningMap (b48 G) (b0 G k).toRepresentation :=
    fun k => (b98 (b48 G) (b0 G k)).choose
  have hπ : ∀ k, (π k).comp (b49 (b0 G k)) =
      IntertwiningMap.id (b0 G k).toRepresentation :=
    fun k => (b98 (b48 G) (b0 G k)).choose_spec
  let scalEquiv : ∀ k : Fin (b1 G),
      ℂ ≃ₗ[ℂ] IntertwiningMap (b0 G k).toRepresentation (b0 G k).toRepresentation :=
    fun k => LinearEquiv.ofBijective
      (Algebra.linearMap ℂ
        (IntertwiningMap (b0 G k).toRepresentation (b0 G k).toRepresentation))
      (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed)
  let Λ : b85 G →ₗ[ℂ] (Fin (b1 G) → ℂ) :=
    { toFun := fun z k =>
        (scalEquiv k).symm ((π k).comp (z.1.comp (b49 (b0 G k))))
      map_add' := fun z₁ z₂ => by
        ext k
        have hcomp :
            (π k).comp ((z₁.1 + z₂.1).comp (b49 (b0 G k))) =
            (π k).comp (z₁.1.comp (b49 (b0 G k))) +
            (π k).comp (z₂.1.comp (b49 (b0 G k))) := by
          apply IntertwiningMap.ext; apply LinearMap.ext; intro v; simp [map_add]
        simp [hcomp]
      map_smul' := fun c z => by
        ext k
        have hcomp :
            (π k).comp ((c • z.1).comp (b49 (b0 G k))) =
            c • ((π k).comp (z.1.comp (b49 (b0 G k)))) := by
          apply IntertwiningMap.ext; apply LinearMap.ext; intro v; simp [map_smul]
        simp [hcomp] }
  have hΛ_inj : Function.Injective Λ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hkz : ∀ k : Fin (b1 G),
        (π k).comp (z.1.comp (b49 (b0 G k))) = 0 := by
      intro k
      have hk0 : Λ z k = 0 := congrFun hz k
      exact (scalEquiv k).symm.injective (by simpa [Λ] using hk0)
    have hkill : ∀ (k : Fin (b1 G))
        (f : IntertwiningMap (b0 G k).toRepresentation (b48 G))
        (v : (b0 G k).toSubmodule),
        z.1 (f v) = 0 := by
      intro k f v
      let T : IntertwiningMap (b48 G) (b48 G) := f.comp (π k)
      have hcomm := congrArg
        (fun S : IntertwiningMap (b48 G) (b48 G) => S (b49 (b0 G k) v))
        (z.2 T)
      have hπv : π k (b49 (b0 G k) v) = v := by
        have := congrArg (fun S : IntertwiningMap _ _ => S v) (hπ k)
        simpa using this
      have hz0 : π k (z.1 (b49 (b0 G k) v)) = 0 := by
        have := congrArg (fun S : IntertwiningMap _ _ => S v) (hkz k)
        simpa using this
      change z.1 (f (π k (b49 (b0 G k) v))) =
        f (π k (z.1 (b49 (b0 G k) v))) at hcomm
      rw [hπv, hz0, map_zero] at hcomm
      exact hcomm
    apply Subtype.ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    let eR := b160 G
    have hw : w = ∑ j : Fin (b64 G), eR.symm (Pi.single j (eR w j)) := by
      have h1 : eR w = ∑ j : Fin (b64 G), Pi.single j (eR w j) := by
        ext j; simp
      calc
        w = eR.symm (eR w) := (eR.symm_apply_apply w).symm
        _ = eR.symm (∑ j, Pi.single j (eR w j)) := congrArg eR.symm h1
        _ = ∑ j, eR.symm (Pi.single j (eR w j)) := map_sum eR.symm _ _
    change z.1 w = 0
    rw [hw, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := b67 G j
    obtain ⟨k, ⟨ej⟩, _⟩ := b2 (b12 G j).toRepresentation
    let fj : IntertwiningMap (b0 G k).toRepresentation (b48 G) :=
      { toFun := fun v => eR.symm (Pi.single j (ej.symm v))
        map_add' := fun v₁ v₂ => by rw [map_add, Pi.single_add, map_add]
        map_smul' := fun c v => by simp [map_smul, Pi.single_smul]
        isIntertwining' := fun g => by
          apply LinearMap.ext
          intro v
          have h1 : b135 (fun i => (b12 G i).toRepresentation) g
              (Pi.single j (ej.symm v)) =
              Pi.single j ((b12 G j).toRepresentation g (ej.symm v)) := by
            ext i
            by_cases hi : i = j
            · subst hi; simp [b135]
            · simp [b135, hi]
          have h2 : (b12 G j).toRepresentation g (ej.symm v) =
              ej.symm ((b0 G k).toRepresentation g v) :=
            (b29 ej.symm g v).symm
          have h3 := b29 eR.symm g (Pi.single j (ej.symm v))
          change eR.symm (Pi.single j (ej.symm ((b0 G k).toRepresentation g v))) =
            b48 G g (eR.symm (Pi.single j (ej.symm v)))
          rw [← h2, ← h1]
          exact h3 }
    have hval : eR.symm (Pi.single j (eR w j)) = fj (ej (eR w j)) := by
      simp [fj]
    rw [hval]
    exact hkill k fj (ej (eR w j))
  calc
    Module.finrank ℂ (b85 G)
      ≤ Module.finrank ℂ (Fin (b1 G) → ℂ) := LinearMap.finrank_le_finrank_of_injective hΛ_inj
    _ = b1 G := by simp
lemma b89 {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (x : Fin m → G) (hx : ∀ i j, IsConj (x i) (x j) → i = j) :
    m ≤ b1 G := by
  classical
  let conjSet : G → Finset G := fun a => Finset.univ.filter (fun y => IsConj a y)
  let Zop : G → IntertwiningMap (b48 G) (b48 G) := fun a =>
    { toFun := fun f g => ∑ y ∈ conjSet a, f (g * y)
      map_add' := fun f₁ f₂ => by ext g; simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by ext g; simp [Finset.mul_sum]
      isIntertwining' := fun h => by
        apply LinearMap.ext
        intro f
        ext g
        change ∑ y ∈ conjSet a, f (h⁻¹ * (g * y)) = ∑ y ∈ conjSet a, f (h⁻¹ * g * y)
        simp_rw [mul_assoc] }
  have hZ_center : ∀ a : G, Zop a ∈ b85 G := by
    intro a T
    let δ : G → G → ℂ := fun h t => if t = h then 1 else 0
    have hreg_δ : ∀ h : G, b48 G h (δ 1) = δ h := by
      intro h
      ext t
      simp only [b48, δ]
      change (if h⁻¹ * t = 1 then (1 : ℂ) else 0) = if t = h then 1 else 0
      by_cases ht : t = h
      · subst ht; simp
      · have hne : h⁻¹ * t ≠ 1 := fun h1 => ht (by rw [← mul_one h, ← h1, mul_inv_cancel_left])
        simp [ht, hne]
    have hT_formula : ∀ (f : G → ℂ) (g : G),
        T f g = ∑ u : G, f (g * u⁻¹) * T (δ 1) u := by
      intro f g
      have hf : f = ∑ h : G, f h • δ h := by
        ext t
        simp [δ, Finset.sum_apply]
      have hTf : T f = ∑ h : G, f h • b48 G h (T (δ 1)) := by
        conv_lhs => rw [hf]
        rw [map_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [map_smul, ← hreg_δ h, b33]
      rw [hTf]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      let e : G ≃ G :=
        { toFun := fun h => h⁻¹ * g
          invFun := fun u => g * u⁻¹
          left_inv := fun h => by group
          right_inv := fun u => by group }
      refine Fintype.sum_equiv e _ _ fun h => ?_
      change f h * T (δ 1) (h⁻¹ * g) = f (g * (h⁻¹ * g)⁻¹) * T (δ 1) (h⁻¹ * g)
      congr 2
      group
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    ext g
    change ∑ y ∈ conjSet a, T f (g * y) = T (Zop a f) g
    rw [hT_formula (Zop a f) g]
    have hlhs : ∑ y ∈ conjSet a, T f (g * y) =
        ∑ y ∈ conjSet a, ∑ u : G, f (g * y * u⁻¹) * T (δ 1) u :=
      Finset.sum_congr rfl fun y _ => hT_formula f (g * y)
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    change ∑ y ∈ conjSet a, f (g * y * u⁻¹) * T (δ 1) u =
      (∑ y ∈ conjSet a, f (g * u⁻¹ * y)) * T (δ 1) u
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun y _ => u * y * u⁻¹) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, hy.2.trans ?_⟩
      exact isConj_iff.mpr ⟨u, rfl⟩
    · intro y₁ _ y₂ _ h
      have h1 : u * y₁ = u * y₂ := mul_right_cancel h
      exact mul_left_cancel h1
    · intro z hz
      refine ⟨u⁻¹ * z * u, ?_, by group⟩
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, hz.2.trans ?_⟩
      exact isConj_iff.mpr ⟨u⁻¹, by group⟩
    · intro y _
      congr 2
      group
  let v : Fin m → b85 G := fun i => ⟨Zop (x i), hZ_center (x i)⟩
  have hv_lin : LinearIndependent ℂ v := by
    intro l₁ l₂ hl
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype l₁ (fun i a => a • v i) (fun i => zero_smul ℂ (v i)),
      Finsupp.sum_fintype l₂ (fun i a => a • v i) (fun i => zero_smul ℂ (v i))] at hl
    ext j
    let δ1 : G → ℂ := fun t => if t = 1 then 1 else 0
    have heval := congrFun (congrArg (fun z : b85 G => z.1 δ1) hl) (x j)⁻¹
    have hsum_val : ∀ l : Fin m →₀ ℂ, (∑ i : Fin m, l i • v i).1 δ1 (x j)⁻¹ =
        ∑ i : Fin m, l i * (∑ y ∈ conjSet (x i), δ1 ((x j)⁻¹ * y)) := by
      intro l
      have hcoe : (∑ i : Fin m, l i • v i).1 = ∑ i : Fin m, l i • (v i).1 := by
        simp
      rw [hcoe, IntertwiningMap.sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v, Zop]
    rw [hsum_val l₁, hsum_val l₂] at heval
    have hinner : ∀ i : Fin m,
        (∑ y ∈ conjSet (x i), δ1 ((x j)⁻¹ * y)) = if i = j then 1 else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, Finset.sum_eq_single (x i)]
        · simp [δ1]
        · intro y _ hy
          have hne : (x i)⁻¹ * y ≠ 1 := fun h => hy (by rw [← mul_one (x i), ← h, mul_inv_cancel_left])
          simp [δ1, hne]
        · intro hmem
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsConj.refl _⟩) hmem
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : (x j)⁻¹ * y ≠ 1 := by
          intro h1
          have hyx : y = x j := by rw [← mul_one (x j), ← h1, mul_inv_cancel_left]
          rw [Finset.mem_filter, hyx] at hy
          exact hij (hx i j hy.2)
        simp [δ1, hne]
    simp_rw [hinner] at heval
    simpa using heval
  calc
    m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Module.finrank ℂ (b85 G) := hv_lin.fintype_card_le_finrank
    _ ≤ b1 G := b137 G
def b27 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) : Submodule ℂ (G → V) where
  carrier := {f : G → V | ∀ (h : H) (g : G), f ((h : G) * g) = ρ h (f g)}
  zero_mem' h g := by simp
  add_mem' {f₁ f₂} h₁ h₂ h g := by simp [h₁ h g, h₂ h g]
  smul_mem' c {f} hf h g := by simp [hf h g]
def b8 {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) :
    Representation ℂ G (b27 H ρ) where
  toFun g :=
    { toFun := fun f =>
        ⟨fun x => f.1 (x * g), fun h x => by
          change f.1 ((h : G) * x * g) = ρ h (f.1 (x * g))
          rw [mul_assoc]
          exact f.2 h (x * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]
def b177 {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (H : Subgroup G) (σ : Representation ℂ G W) (ρ : Representation ℂ H V) :
    IntertwiningMap σ (b8 H ρ) ≃ₗ[ℂ] IntertwiningMap (σ.comp H.subtype) ρ where
  toFun T :=
    { toFun := fun w => (T w).1 1
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      isIntertwining' := fun h => by
        apply LinearMap.ext
        intro w
        have h1 := congrArg (fun f : b27 H ρ => f.1 1) (b33 T (h : G) w)
        have h2 := (T w).2 h 1
        change (T (σ (h : G) w)).1 1 = ρ h ((T w).1 1)
        rw [h1]
        change (T w).1 (1 * (h : G)) = ρ h ((T w).1 1)
        rw [one_mul, ← mul_one (h : G)]
        exact h2 }
  invFun S :=
    { toFun := fun w =>
        ⟨fun g => S (σ g w), fun h g => by
          change S (σ ((h : G) * g) w) = ρ h (S (σ g w))
          rw [map_mul, Module.End.mul_apply]
          exact b33 S h (σ g w)⟩
      map_add' := fun _ _ => by ext g; simp
      map_smul' := fun _ _ => by ext g; simp
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro w
        ext x
        change S (σ x (σ g w)) = S (σ (x * g) w)
        rw [map_mul, Module.End.mul_apply] }
  map_add' _ _ := by ext w; rfl
  map_smul' _ _ := by ext w; rfl
  left_inv T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    ext g
    have h := congrArg (fun f : b27 H ρ => f.1 1) (b33 T g w)
    simpa [b8] using h
  right_inv S := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro w
    simp
lemma b143 {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) (ρ : Representation ℂ H V) :
    Module.finrank ℂ (b27 H ρ) = H.index * Module.finrank ℂ V := by
  classical
  have hmem : ∀ x : G, x * (Quotient.out (QuotientGroup.mk (s := H) x⁻¹)) ∈ H := by
    intro x
    have hq : QuotientGroup.mk (s := H) (Quotient.out (QuotientGroup.mk (s := H) x⁻¹)) =
        QuotientGroup.mk (s := H) x⁻¹ := Quotient.out_eq _
    have hrel := QuotientGroup.eq.mp hq.symm
    simpa [inv_inv] using hrel
  let e : b27 H ρ ≃ₗ[ℂ] ((G ⧸ H) → V) :=
    { toFun := fun f q => f.1 (Quotient.out q)⁻¹
      invFun := fun φ =>
        ⟨fun x =>
          let q := QuotientGroup.mk (s := H) x⁻¹
          ρ ⟨x * Quotient.out q, hmem x⟩ (φ q),
          fun h x => by
            have hq_eq : QuotientGroup.mk (s := H) ((h : G) * x)⁻¹ =
                QuotientGroup.mk (s := H) x⁻¹ := by
              rw [QuotientGroup.eq]
              have : ((h : G) * x)⁻¹⁻¹ * x⁻¹ = (h : G) := by group
              rw [this]
              exact h.2
            have hsub :
                (⟨(h : G) * x * Quotient.out (QuotientGroup.mk (s := H) ((h : G) * x)⁻¹),
                  hmem ((h : G) * x)⟩ : H) =
                h * ⟨x * Quotient.out (QuotientGroup.mk (s := H) x⁻¹), hmem x⟩ := by
              apply Subtype.ext
              simp only [Subgroup.coe_mul, mul_assoc]
              rw [hq_eq]
            change ρ ⟨(h : G) * x * Quotient.out (QuotientGroup.mk (s := H) ((h : G) * x)⁻¹),
                hmem ((h : G) * x)⟩
                (φ (QuotientGroup.mk (s := H) ((h : G) * x)⁻¹)) =
              ρ h (ρ ⟨x * Quotient.out (QuotientGroup.mk (s := H) x⁻¹), hmem x⟩
                (φ (QuotientGroup.mk (s := H) x⁻¹)))
            rw [hsub, map_mul, Module.End.mul_apply, hq_eq]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        ext x
        let q := QuotientGroup.mk (s := H) x⁻¹
        have h := f.2 ⟨x * Quotient.out q, hmem x⟩ (Quotient.out q)⁻¹
        simpa [q, mul_assoc] using h.symm
      right_inv := fun φ => by
        ext q
        have hq : QuotientGroup.mk (s := H) (Quotient.out q)⁻¹⁻¹ = q := by
          rw [inv_inv]
          exact Quotient.out_eq q
        have h1 : (⟨(Quotient.out q)⁻¹ *
            Quotient.out (QuotientGroup.mk (s := H) (Quotient.out q)⁻¹⁻¹),
            hmem (Quotient.out q)⁻¹⟩ : H) = 1 := by
          apply Subtype.ext
          change (Quotient.out q)⁻¹ *
            Quotient.out (QuotientGroup.mk (s := H) (Quotient.out q)⁻¹⁻¹) = 1
          rw [hq, inv_mul_cancel]
        change ρ ⟨(Quotient.out q)⁻¹ *
            Quotient.out (QuotientGroup.mk (s := H) (Quotient.out q)⁻¹⁻¹),
            hmem (Quotient.out q)⁻¹⟩
            (φ (QuotientGroup.mk (s := H) (Quotient.out q)⁻¹⁻¹)) = φ q
        rw [h1, map_one, hq]
        rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Subgroup.index]
lemma b10 {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (H : Subgroup G) (σ : Representation ℂ G W) (ρ : Representation ℂ H V) :
    Module.finrank ℂ (IntertwiningMap σ (b8 H ρ)) =
      Module.finrank ℂ (IntertwiningMap (σ.comp H.subtype) ρ) :=
  (b177 H σ ρ).finrank_eq
lemma b103 {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (H : Subgroup G) (ρ : Representation ℂ H V) (σ : Representation ℂ G W) :
    Module.finrank ℂ (IntertwiningMap (b8 H ρ) σ) =
      Module.finrank ℂ (IntertwiningMap ρ (σ.comp H.subtype)) := by
  classical
  rw [b25, b10, b25]
def b31 {G : Type*} [Group G] (χ : G →* ℂˣ) : Representation ℂ G ℂ where
  toFun g := (χ g : ℂ) • LinearMap.id
  map_one' := by apply LinearMap.ext; intro v; simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
      Module.End.mul_apply]
    ring
lemma b36 {G : Type*} [Group G] (χ : G →* ℂˣ) :
    (b31 χ).IsIrreducible := by
  have hne : (⊥ : Subrepresentation (b31 χ)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation (b31 χ)) := trivial
    rw [← h] at h1
    have h1' : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := h1
    rw [Submodule.mem_bot] at h1'
    exact one_ne_zero h1'
  have : Nontrivial (Subrepresentation (b31 χ)) := ⟨⟨⊥, ⊤, hne⟩⟩
  refine { eq_bot_or_eq_top := fun S => ?_ }
  by_cases hS : S.toSubmodule = ⊥
  · left; exact Subrepresentation.toSubmodule_injective hS
  · right
    apply Subrepresentation.toSubmodule_injective
    have hdim_pos : 0 < Module.finrank ℂ S.toSubmodule := by
      by_contra h0
      exact hS (Submodule.finrank_eq_zero.mp (by omega))
    have hdim_le : Module.finrank ℂ S.toSubmodule ≤ 1 := by
      have := Submodule.finrank_le S.toSubmodule
      simpa using this
    exact Submodule.eq_top_of_finrank_eq (by simp; omega)
lemma b87 {G : Type*} [Group G] (χ₁ χ₂ : G →* ℂˣ) :
    Nonempty ((b31 χ₁).Equiv (b31 χ₂)) ↔ χ₁ = χ₂ := by
  constructor
  · rintro ⟨e⟩
    ext g
    have h := b29 e g 1
    change e ((χ₁ g : ℂ) • (1 : ℂ)) = (χ₂ g : ℂ) • e 1 at h
    rw [map_smul, smul_eq_mul, smul_eq_mul] at h
    have he1 : e 1 ≠ 0 := by
      intro h0
      exact one_ne_zero (e.injective (h0.trans (map_zero e).symm))
    exact mul_right_cancel₀ he1 h
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩
lemma b50 {G : Type*} [Group G] [Fintype G]
    (χ₁ χ₂ : G →* ℂˣ) :
    Module.finrank ℂ (IntertwiningMap (b31 χ₁) (b31 χ₂)) =
      if χ₁ = χ₂ then 1 else 0 := by
  have := b36 χ₁
  have := b36 χ₂
  by_cases h : χ₁ = χ₂
  · subst h
    simp [IsIrreducible.finrank_intertwiningMap_self]
  · have : IsEmpty ((b31 χ₁).Equiv (b31 χ₂)) :=
      ⟨fun e => h ((b87 χ₁ χ₂).mp ⟨e⟩)⟩
    simp [h, Module.finrank_zero_of_subsingleton]
lemma b35 {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (h1 : Module.finrank ℂ V = 1) :
    ∃ χ : G →* ℂˣ, Nonempty (ρ.Equiv (b31 χ)) := by
  have hpos : 0 < Module.finrank ℂ V := by omega
  obtain ⟨v₀, hv₀⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hpos
  let e : ℂ ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ V v₀)
      (by
        have hinj : Function.Injective (LinearMap.toSpanSingleton ℂ V v₀) := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          exact (smul_eq_zero.mp hc).resolve_right hv₀
        exact ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by simp [h1]) |>.mp hinj⟩)
  let c : G → ℂ := fun g => e.symm (ρ g v₀)
  have hc_mul : ∀ g₁ g₂ : G, c (g₁ * g₂) = c g₁ * c g₂ := by
    intro g₁ g₂
    have h1' : e (c g₂) = ρ g₂ v₀ := e.apply_symm_apply _
    have h2' : e (c g₁) = ρ g₁ v₀ := e.apply_symm_apply _
    have h3 : ρ (g₁ * g₂) v₀ = (c g₁ * c g₂) • v₀ := by
      rw [map_mul, Module.End.mul_apply, ← h1']
      change ρ g₁ (c g₂ • v₀) = _
      rw [map_smul, ← h2']
      change c g₂ • (c g₁ • v₀) = _
      rw [smul_smul, mul_comm]
    apply e.injective
    rw [e.apply_symm_apply]
    exact h3
  have hc_one : c 1 = 1 := by
    apply e.injective
    rw [e.apply_symm_apply, map_one]
    change v₀ = (1 : ℂ) • v₀
    rw [one_smul]
  let χ : G →* ℂˣ :=
    { toFun := fun g =>
        Units.mk0 (c g) (by
          intro h0
          have := hc_mul g g⁻¹
          rw [mul_inv_cancel, hc_one, h0, zero_mul] at this
          exact one_ne_zero this)
      map_one' := Units.ext hc_one
      map_mul' := fun g₁ g₂ => Units.ext (hc_mul g₁ g₂) }
  refine ⟨χ, ⟨Representation.Equiv.mk e.symm fun g => ?_⟩⟩
  apply LinearMap.ext
  intro v
  obtain ⟨a, rfl⟩ := e.surjective v
  have hga : ρ g (e a) = e (a * c g) := by
    change ρ g (a • v₀) = (a * c g) • v₀
    rw [map_smul]
    have hcg : ρ g v₀ = c g • v₀ := (e.apply_symm_apply _).symm
    rw [hcg, smul_smul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hga, LinearEquiv.symm_apply_apply,
    b31, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul, χ, Units.val_mk0]
  ring
noncomputable def b7 (A : Type*) [CommGroup A] [Fintype A] :
    (A →* ℂˣ) ≃ Fin (b1 A) :=
  let toF : (A →* ℂˣ) → Fin (b1 A) := fun χ =>
    have := b36 χ
    (b2 (b31 χ)).choose
  have htoF : ∀ χ, Nonempty ((b31 χ).Equiv (b0 A (toF χ)).toRepresentation) :=
    fun χ => by
      have := b36 χ
      exact (b2 (b31 χ)).choose_spec.1
  have hinj : Function.Injective toF := by
    intro χ₁ χ₂ h
    have e₁ := Classical.choice (htoF χ₁)
    have e₂ := Classical.choice (htoF χ₂)
    rw [h] at e₁
    exact (b87 χ₁ χ₂).mp ⟨e₁.trans e₂.symm⟩
  have hsurj : Function.Surjective toF := by
    intro k
    have h1 : Module.finrank ℂ (b0 A k).toSubmodule = 1 :=
      IsIrreducible.finrank_eq_one_of_isMulCommutative (b0 A k).toRepresentation
    obtain ⟨χ, ⟨e⟩⟩ := b35 (b0 A k).toRepresentation h1
    refine ⟨χ, ?_⟩
    have := b36 χ
    exact ((b2 (b31 χ)).choose_spec.2 k ⟨e.symm⟩).symm
  Equiv.ofBijective toF ⟨hinj, hsurj⟩
lemma b162 (A : Type*) [CommGroup A] [Fintype A] :
    b1 A = Fintype.card A := by
  have h := b112 A
  have h1 : ∀ k : Fin (b1 A), Module.finrank ℂ (b0 A k).toSubmodule = 1 :=
    fun k => IsIrreducible.finrank_eq_one_of_isMulCommutative (b0 A k).toRepresentation
  simp [h1] at h
  exact h.symm
lemma b38 (A : Type*) [CommGroup A] [Fintype A] :
    Nat.card (A →* ℂˣ) = Fintype.card A := by
  rw [Nat.card_congr (b7 A), Nat.card_fin, b162]
lemma b40 (T : Type*) [CommGroup T] [Fintype T]
    [IsCyclic T] (heven : Even (Fintype.card T)) :
    ∃ χ : T →* ℂˣ, χ ≠ 1 ∧ χ = χ⁻¹ := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := T)
  have hord : orderOf g = Fintype.card T :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hex : ∀ t : T, ∃ m : ℕ, g ^ m = t := by
    intro t
    obtain ⟨z, rfl⟩ := hg t
    have hpos : 0 < (orderOf g : ℤ) := by
      rw [hord]
      exact Int.natCast_pos.mpr Fintype.card_pos
    let r : ℤ := z % (orderOf g : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg z hpos.ne'
    refine ⟨r.toNat, ?_⟩
    have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    rw [← zpow_natCast, hcast]
    have hdiv : z = (orderOf g : ℤ) * (z / (orderOf g : ℤ)) + r := (Int.mul_ediv_add_emod z _).symm
    dsimp only
    conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]
  let χ : T →* ℂˣ :=
    { toFun := fun t => (-1 : ℂˣ) ^ (hex t).choose
      map_one' := by
        have hm := (hex 1).choose_spec
        have hdvd : Fintype.card T ∣ (hex 1).choose := by
          rw [← hord]
          exact orderOf_dvd_of_pow_eq_one hm
        obtain ⟨k, hk⟩ := heven
        have h2 : 2 ∣ (hex 1).choose := dvd_trans ⟨k, by omega⟩ hdvd
        obtain ⟨r, hr⟩ := h2
        rw [hr, pow_mul]
        norm_num
      map_mul' := fun t₁ t₂ => by
        let m₁ := (hex t₁).choose
        let m₂ := (hex t₂).choose
        let m₁₂ := (hex (t₁ * t₂)).choose
        have hm₁ : g ^ m₁ = t₁ := (hex t₁).choose_spec
        have hm₂ : g ^ m₂ = t₂ := (hex t₂).choose_spec
        have hm₁₂ : g ^ m₁₂ = t₁ * t₂ := (hex (t₁ * t₂)).choose_spec
        have hpow : g ^ m₁₂ = g ^ (m₁ + m₂) := by rw [pow_add, hm₁, hm₂, hm₁₂]
        have hmod : m₁₂ ≡ m₁ + m₂ [MOD orderOf g] := (pow_eq_pow_iff_modEq).mp hpow
        rw [hord] at hmod
        obtain ⟨k, hk⟩ := heven
        have h2mod : m₁₂ ≡ m₁ + m₂ [MOD 2] := hmod.of_dvd ⟨k, by omega⟩
        change (-1 : ℂˣ) ^ m₁₂ = (-1 : ℂˣ) ^ m₁ * (-1 : ℂˣ) ^ m₂
        rw [← pow_add]
        have heq : m₁₂ % 2 = (m₁ + m₂) % 2 := h2mod
        have hneg : ∀ a : ℕ, (-1 : ℂˣ) ^ a = (-1 : ℂˣ) ^ (a % 2) := by
          intro a
          conv_lhs => rw [← Nat.div_add_mod a 2]
          rw [pow_add, pow_mul]
          norm_num
        rw [hneg m₁₂, hneg (m₁ + m₂), heq] }
  have hχg : χ g = -1 := by
    have hm := (hex g).choose_spec
    have hpow : g ^ (hex g).choose = g ^ 1 := by simpa using hm
    have hmod : (hex g).choose ≡ 1 [MOD Fintype.card T] := by
      rw [← hord]
      exact (pow_eq_pow_iff_modEq).mp hpow
    obtain ⟨k, hk⟩ := heven
    have h2mod : (hex g).choose ≡ 1 [MOD 2] := hmod.of_dvd ⟨k, by omega⟩
    have hneg : ∀ a : ℕ, (-1 : ℂˣ) ^ a = (-1 : ℂˣ) ^ (a % 2) := by
      intro a
      conv_lhs => rw [← Nat.div_add_mod a 2]
      rw [pow_add, pow_mul]
      norm_num
    change (-1 : ℂˣ) ^ (hex g).choose = -1
    rw [hneg]
    have : (hex g).choose % 2 = 1 % 2 := h2mod
    rw [this]
    norm_num
  refine ⟨χ, ?_, ?_⟩
  · intro h1
    have hval : (-1 : ℂ) = 1 := by
      have := congrArg (fun f : T →* ℂˣ => (f g : ℂ)) h1
      simpa [hχg] using this
    norm_num at hval
  · ext t
    change (((-1 : ℂˣ) ^ (hex t).choose : ℂˣ) : ℂ) =
      (((((-1 : ℂˣ) ^ (hex t).choose)⁻¹ : ℂˣ)) : ℂ)
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val]
    have hsq : ((-1 : ℂ) ^ (hex t).choose) * ((-1 : ℂ) ^ (hex t).choose) = 1 := by
      rw [← mul_pow]
      norm_num
    exact eq_inv_of_mul_eq_one_left hsq
lemma b39 (T : Type*) [CommGroup T] [Fintype T] [IsCyclic T] :
    letI : Fintype (T →* ℂˣ) := Fintype.ofEquiv _ (b7 T).symm
    (Finset.univ.filter (fun χ : T →* ℂˣ => χ = χ⁻¹)).card =
      if Even (Fintype.card T) then 2 else 1 := by
  classical
  let _ : Fintype (T →* ℂˣ) := Fintype.ofEquiv _ (b7 T).symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := T)
  have hord : orderOf g = Fintype.card T :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hdet : ∀ χ₁ χ₂ : T →* ℂˣ, χ₁ g = χ₂ g → χ₁ = χ₂ := by
    intro χ₁ χ₂ h
    ext t
    obtain ⟨m, rfl⟩ := hg t
    simp [h]
  have hval_pm : ∀ χ : T →* ℂˣ, χ = χ⁻¹ → χ g = 1 ∨ χ g = -1 := by
    intro χ hχ
    have h1 : (χ g : ℂ) = (χ g : ℂ)⁻¹ := by
      have := congrArg (fun f : T →* ℂˣ => (f g : ℂ)) hχ
      simpa using this
    have hsq : (χ g : ℂ) ^ 2 = 1 := by
      rw [sq]
      exact mul_eq_one_iff_eq_inv₀ (Units.ne_zero _) |>.mpr h1
    rcases sq_eq_one_iff.mp hsq with h | h
    · left; exact Units.ext h
    · right; exact Units.ext h
  split_ifs with heven
  · obtain ⟨χ₀, hχ₀_ne, hχ₀_inv⟩ := b40 T heven
    have hχ₀_g : χ₀ g = -1 := by
      rcases hval_pm χ₀ hχ₀_inv with h1 | hm1
      · exfalso
        exact hχ₀_ne (hdet χ₀ 1 (by simpa using h1))
      · exact hm1
    have hset : Finset.univ.filter (fun χ : T →* ℂˣ => χ = χ⁻¹) = {1, χ₀} := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hχ
        rcases hval_pm χ hχ with h1 | hm1
        · left; exact hdet χ 1 (by simpa using h1)
        · right; exact hdet χ χ₀ (hm1.trans hχ₀_g.symm)
      · rintro (rfl | rfl)
        · ext t; simp
        · exact hχ₀_inv
    rw [hset, Finset.card_pair hχ₀_ne.symm]
  · have hset : Finset.univ.filter (fun χ : T →* ℂˣ => χ = χ⁻¹) = {1} := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hχ
        rcases hval_pm χ hχ with h1 | hm1
        · exact hdet χ 1 (by simpa using h1)
        · exfalso
          have hp : (χ g : ℂ) ^ Fintype.card T = 1 := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hord, pow_orderOf_eq_one, map_one]
            rfl
          rw [hm1] at hp
          have hodd : Odd (Fintype.card T) := Nat.not_even_iff_odd.mp heven
          have hneg : (-1 : ℂ) ^ Fintype.card T = -1 := Odd.neg_one_pow hodd
          simp [hneg] at hp
          norm_num at hp
      · rintro rfl
        ext t; simp
    rw [hset, Finset.card_singleton]
end RepPrelude
section PSL2Structure
abbrev SL2 (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2) F
abbrev PSL2 (F : Type) [Field F] := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F
abbrev b43 {F : Type} [Field F] : SL2 F →* PSL2 F :=
  QuotientGroup.mk' (Subgroup.center (SL2 F))
def mat2 {F : Type} (a b c d : F) : Matrix (Fin 2) (Fin 2) F :=
  ![![a, b], ![c, d]]
@[simp] lemma mat2_00 {F : Type} (a b c d : F) : mat2 a b c d 0 0 = a := rfl
@[simp] lemma mat2_01 {F : Type} (a b c d : F) : mat2 a b c d 0 1 = b := rfl
@[simp] lemma mat2_10 {F : Type} (a b c d : F) : mat2 a b c d 1 0 = c := rfl
@[simp] lemma mat2_11 {F : Type} (a b c d : F) : mat2 a b c d 1 1 = d := rfl
lemma b70 {F : Type} (M : Matrix (Fin 2) (Fin 2) F) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
lemma b69 {F : Type} [CommRing F] (a b c d : F) :
    (mat2 a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl
lemma b59 {F : Type} [CommRing F] (a b c d e f g h : F) :
    mat2 a b c d * mat2 e f g h =
      mat2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl
lemma b195 {F : Type} [Zero F] [One F] :
    (1 : Matrix (Fin 2) (Fin 2) F) = mat2 1 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
lemma b118 {F : Type} [AddCommMonoid F] (a b c d : F) :
    Matrix.trace (mat2 a b c d) = a + d := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, mat2]
lemma b32 (F : Type) [Field F] [Fintype F] :
    Even (Fintype.card F) ↔ (-1 : F) = 1 := by
  obtain ⟨p, hp_char, n, hp_prime, hcard⟩ := FiniteField.card' F
  have h1 : Even (Fintype.card F) ↔ p = 2 := by
    rw [hcard, Nat.even_pow' n.ne_zero, Nat.Prime.even_iff hp_prime]
  have h2 : (-1 : F) = 1 ↔ p = 2 := by
    have htwo : (-1 : F) = 1 ↔ (2 : F) = 0 := by
      constructor
      · intro h
        calc
          (2 : F) = 1 + 1 := one_add_one_eq_two.symm
          _ = -1 + 1 := congrArg (· + 1) h.symm
          _ = 0 := neg_add_cancel 1
      · intro h
        have h1' : (1 : F) + 1 = 0 := by rwa [one_add_one_eq_two]
        exact eq_neg_of_add_eq_zero_left h1' |>.symm
    rw [htwo, show (2 : F) = ((2 : ℕ) : F) by norm_num, CharP.cast_eq_zero_iff F p 2]
    constructor
    · intro hd
      exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp_prime.ne_one
    · rintro rfl
      exact dvd_refl 2
  exact h1.trans h2.symm
def b76 (F : Type) [Field F] : SL2 F :=
  ⟨mat2 (-1) 0 0 (-1), by simp [b69]⟩
lemma b56 {F : Type} [Field F] {A : SL2 F} :
    A ∈ Subgroup.center (SL2 F) ↔ A = 1 ∨ A = b76 F := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hsc⟩
    rcases sq_eq_one_iff.mp hr with rfl | rfl
    · left
      apply Subtype.ext
      rw [← hsc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    · right
      apply Subtype.ext
      rw [← hsc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b76, mat2, Matrix.scalar_apply]
  · rintro (rfl | rfl)
    · refine ⟨1, by norm_num, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
    · refine ⟨-1, by norm_num, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [b76, mat2, Matrix.scalar_apply]
lemma b95 (F : Type) [Field F] :
    b76 F = 1 ↔ (-1 : F) = 1 := by
  constructor
  · intro h
    have := congrArg (fun A : SL2 F => A.1 0 0) h
    simpa [b76] using this
  · intro h
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b76, mat2, h]
lemma b170 (F : Type) [Field F] [Fintype F] :
    Nat.card (Subgroup.center (SL2 F)) = if Even (Fintype.card F) then 1 else 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card (Subgroup.center (SL2 F)) =
      (Finset.univ.filter (fun A : SL2 F => A ∈ Subgroup.center (SL2 F))).card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  have hset : Finset.univ.filter (fun A : SL2 F => A ∈ Subgroup.center (SL2 F)) =
      {1, b76 F} := by
    ext A
    simp [b56]
  rw [hset]
  split_ifs with heven
  · have h1 : b76 F = 1 := (b95 F).mpr ((b32 F).mp heven)
    simp [h1]
  · have hne : (1 : SL2 F) ≠ b76 F := fun h =>
      heven ((b32 F).mpr ((b95 F).mp h.symm))
    exact Finset.card_pair hne
lemma b188 (F : Type) [Field F] [Fintype F] :
    Nat.card (SL2 F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  classical
  let e : SL2 F ≃ {p : F × F // p ≠ (0, 0)} × F :=
    { toFun := fun A =>
        (⟨(A.1 0 0, A.1 1 0), by
          intro h0
          have h00 : A.1 0 0 = 0 := congrArg Prod.fst h0
          have h10 : A.1 1 0 = 0 := congrArg Prod.snd h0
          have hd := A.2
          rw [b70 A.1, b69, h00, h10] at hd
          simp at hd⟩,
        if A.1 0 0 = 0 then A.1 1 1 else A.1 0 1)
      invFun := fun ⟨⟨⟨a, c⟩, hp⟩, t⟩ =>
        if ha : a = 0 then
          have hc : c ≠ 0 := fun hc => hp (Prod.ext ha hc)
          ⟨mat2 a (-c⁻¹) c t, by rw [b69, ha]; field_simp [hc]; ring⟩
        else
          ⟨mat2 a t c ((1 + t * c) * a⁻¹), by rw [b69]; field_simp [ha]; ring⟩
      left_inv := fun A => by
        apply Matrix.SpecialLinearGroup.ext
        have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
          have := A.2
          rwa [b70 A.1, b69] at this
        intro i j
        dsimp only
        by_cases ha : A.1 0 0 = 0
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hc : A.1 1 0 ≠ 0 := by
            intro hc; rw [ha, hc] at hd; simp at hd
          have hb : A.1 0 1 = -(A.1 1 0)⁻¹ := by
            rw [ha, zero_mul, zero_sub] at hd
            apply mul_right_cancel₀ hc
            rw [neg_mul, inv_mul_cancel₀ hc]
            exact neg_eq_iff_eq_neg.mp hd
          fin_cases i <;> fin_cases j <;> simp [mat2, ha, hb]
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hd' : A.1 1 1 = (1 + A.1 0 1 * A.1 1 0) * (A.1 0 0)⁻¹ := by
            apply mul_left_cancel₀ ha
            field_simp [ha]
            linear_combination hd
          fin_cases i <;> fin_cases j <;> simp [mat2, hd']
      right_inv := fun ⟨⟨⟨a, c⟩, hp⟩, t⟩ => by
        dsimp only
        by_cases ha : a = 0
        · simp only [ha, ↓reduceDIte, mat2_00, mat2_10, mat2_11, ↓reduceIte]
        · simp only [ha, ↓reduceDIte, mat2_00, mat2_10, mat2_01, ↓reduceIte] }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod]
  have hcol : Fintype.card {p : F × F // p ≠ (0, 0)} = Fintype.card F * Fintype.card F - 1 := by
    have h1 : Fintype.card {p : F × F // p = (0, 0)} = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, Fintype.card_prod, h1]
  rw [hcol]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  zify [hq, show 1 ≤ Fintype.card F * Fintype.card F by nlinarith,
    show 1 ≤ Fintype.card F by omega]
  ring
theorem card_psl2 (F : Type) [Field F] [Fintype F] :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
      if Even (Fintype.card F) then
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1)
      else
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2 := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 F))
  rw [b188, b170] at hlag
  split_ifs with heven
  · rw [if_pos heven, mul_one] at hlag
    exact hlag.symm
  · rw [if_neg heven] at hlag
    exact Nat.eq_div_of_mul_eq_left (by norm_num) hlag.symm
lemma b93 {F : Type} [Field F] {A B : SL2 F}
    (h : (A : Matrix (Fin 2) (Fin 2) F) = B) : A = B :=
  Matrix.SpecialLinearGroup.ext A B fun i j => congrFun (congrFun h i) j
def uSL {F : Type} [Field F] (x : F) : SL2 F :=
  ⟨mat2 1 x 0 1, by simp [b69]⟩
lemma b192 {F : Type} [Field F] : uSL (0 : F) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl
lemma b196 {F : Type} [Field F] (x y : F) : uSL (x + y) = uSL x * uSL y := by
  apply b93
  change mat2 1 (x + y) 0 1 = mat2 1 x 0 1 * mat2 1 y 0 1
  rw [b59]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, add_comm]
def uHom (F : Type) [Field F] : Multiplicative F →* PSL2 F where
  toFun x := b43 (uSL (Multiplicative.toAdd x))
  map_one' := by
    change b43 (uSL (0 : F)) = 1
    rw [b192, map_one]
  map_mul' x y := by
    change b43 (uSL (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      b43 (uSL (Multiplicative.toAdd x)) * b43 (uSL (Multiplicative.toAdd y))
    rw [b196, map_mul]
lemma b178 (F : Type) [Field F] : Function.Injective (uHom F) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hmem : uSL (Multiplicative.toAdd x) ∈ Subgroup.center (SL2 F) :=
    (QuotientGroup.eq_one_iff _).mp hx
  rcases b56.mp hmem with h1 | hm1
  · have h01 := congrArg (fun A : SL2 F => A.1 0 1) h1
    change Multiplicative.toAdd x = 0 at h01
    exact Multiplicative.toAdd.injective h01
  · have h01 := congrArg (fun A : SL2 F => A.1 0 1) hm1
    change Multiplicative.toAdd x = 0 at h01
    exact Multiplicative.toAdd.injective h01
def pslU (F : Type) [Field F] : Subgroup (PSL2 F) := (uHom F).range
noncomputable def b176 (F : Type) [Field F] : Multiplicative F ≃* pslU F :=
  MulEquiv.ofBijective (uHom F).rangeRestrict
    ⟨fun _ _ h => b178 F (congrArg Subtype.val h), (uHom F).rangeRestrict_surjective⟩
instance pslU_commGroup (F : Type) [Field F] : CommGroup (pslU F) :=
  { (inferInstance : Group (pslU F)) with
    mul_comm := fun a b => by
      obtain ⟨_, rfl⟩ := (b176 F).surjective a
      obtain ⟨_, rfl⟩ := (b176 F).surjective b
      rw [← map_mul, ← map_mul, mul_comm] }
lemma b151 (F : Type) [Field F] [Fintype F] :
    Nat.card (pslU F) = Fintype.card F := by
  rw [← Nat.card_congr (b176 F).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd]
def dSL {F : Type} [Field F] (a : Fˣ) : SL2 F :=
  ⟨mat2 (a : F) 0 0 (a⁻¹ : Fˣ), by simp [b69]⟩
lemma b181 {F : Type} [Field F] : dSL (1 : Fˣ) = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [dSL, mat2]
lemma b191 {F : Type} [Field F] (a b : Fˣ) : dSL (a * b) = dSL a * dSL b := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change mat2 ((a * b : Fˣ) : F) 0 0 (((a * b)⁻¹ : Fˣ) : F) i j =
    (mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F) * mat2 (b : F) 0 0 ((b⁻¹ : Fˣ) : F)) i j
  rw [b59]
  fin_cases i <;> fin_cases j <;> simp [mat2, mul_comm]
def dHom (F : Type) [Field F] : Fˣ →* PSL2 F where
  toFun a := b43 (dSL a)
  map_one' := by
    change b43 (dSL 1) = 1
    rw [b181, map_one]
  map_mul' a b := by
    change b43 (dSL (a * b)) = b43 (dSL a) * b43 (dSL b)
    rw [b191, map_mul]
lemma b148 {F : Type} [Field F] (a : Fˣ) :
    dHom F a = 1 ↔ a = 1 ∨ a = -1 := by
  change (dSL a : PSL2 F) = 1 ↔ a = 1 ∨ a = -1
  rw [QuotientGroup.eq_one_iff, b56]
  constructor
  · rintro (h | h)
    · left
      have h00 := congrArg (fun A : SL2 F => A.1 0 0) h
      exact Units.ext h00
    · right
      have h00 := congrArg (fun A : SL2 F => A.1 0 0) h
      exact Units.ext h00
  · rintro (rfl | rfl)
    · left; exact b181
    · right
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [dSL, b76, mat2]
def pslT (F : Type) [Field F] : Subgroup (PSL2 F) := (dHom F).range
instance pslT_commGroup (F : Type) [Field F] : CommGroup (pslT F) :=
  { (inferInstance : Group (pslT F)) with
    mul_comm := fun a b => by
      obtain ⟨x, hx⟩ := a.2
      obtain ⟨y, hy⟩ := b.2
      apply Subtype.ext
      change (a : PSL2 F) * (b : PSL2 F) = (b : PSL2 F) * (a : PSL2 F)
      rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm] }
instance pslT_isCyclic (F : Type) [Field F] [Fintype F] : IsCyclic (pslT F) :=
  isCyclic_of_surjective (dHom F).rangeRestrict (dHom F).rangeRestrict_surjective
lemma b60 (F : Type) [Field F] [Fintype F] :
    Nat.card (pslT F) =
      if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2 := by
  classical
  have heq : Nat.card (pslT F) * Nat.card (dHom F).ker = Nat.card Fˣ := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (dHom F).ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange (dHom F)).toEquiv
    change Nat.card (dHom F).range * Nat.card (dHom F).ker = Nat.card Fˣ
    rw [← h2]
    exact h1.symm
  have hunits : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hker : Nat.card (dHom F).ker = if Even (Fintype.card F) then 1 else 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hset : Finset.univ.filter (fun a : Fˣ => a ∈ (dHom F).ker) = {1, -1} := by
      ext a
      simp [MonoidHom.mem_ker, b148]
    rw [hset]
    split_ifs with heven
    · have h1 : (-1 : Fˣ) = 1 := Units.ext ((b32 F).mp heven)
      simp [h1]
    · have hne : (1 : Fˣ) ≠ -1 := fun h =>
        heven ((b32 F).mpr (congrArg Units.val h.symm))
      exact Finset.card_pair hne
  rw [hunits, hker] at heq
  split_ifs with heven
  · rw [if_pos heven, mul_one] at heq; exact heq
  · rw [if_neg heven] at heq; omega
def bSL (F : Type) [Field F] : Subgroup (SL2 F) where
  carrier := {A : SL2 F | A.1 1 0 = 0}
  one_mem' := rfl
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
    simp
  inv_mem' {A} hA := by
    have hA' : A.1 1 0 = 0 := hA
    change (Matrix.adjugate A.1) 1 0 = 0
    rw [Matrix.adjugate_fin_two]
    simp [hA']
def pslB (F : Type) [Field F] : Subgroup (PSL2 F) :=
  (bSL F).map (b43 (F := F))
lemma b180 (F : Type) [Field F] : Subgroup.center (SL2 F) ≤ bSL F := by
  intro A hA
  rcases b56.mp hA with rfl | rfl <;> rfl
lemma b55 {F : Type} [Field F] (A : SL2 F) :
    b43 A ∈ pslB F ↔ A.1 1 0 = 0 := by
  constructor
  · rintro ⟨B, hB, hAB⟩
    have hker : B⁻¹ * A ∈ Subgroup.center (SL2 F) :=
      (QuotientGroup.eq).mp hAB
    have hmem : A ∈ bSL F := by
      have := (bSL F).mul_mem hB (b180 F hker)
      simpa using this
    exact hmem
  · intro hA
    exact ⟨A, hA, rfl⟩
lemma b83 (F : Type) [Field F] : pslU F ≤ pslB F := by
  rintro _ ⟨x, rfl⟩
  exact (b55 _).mpr rfl
lemma b13 (F : Type) [Field F] : pslT F ≤ pslB F := by
  rintro _ ⟨a, rfl⟩
  exact (b55 _).mpr rfl
lemma b185 {F : Type} [Field F] (a : Fˣ) (x : F) :
    dSL a * uSL x * (dSL a)⁻¹ = uSL ((a : F) ^ 2 * x) := by
  have hinv : (dSL a)⁻¹ = dSL a⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, ← b191, mul_inv_cancel, b181]
  rw [hinv]
  apply b93
  change mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F) * mat2 1 x 0 1 *
      mat2 ((a⁻¹ : Fˣ) : F) 0 0 ((a⁻¹⁻¹ : Fˣ) : F) =
    mat2 1 ((a : F) ^ 2 * x) 0 1
  rw [b59, b59]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [mat2]
  · simp [mat2]; ring
  · simp [mat2]
  · simp [mat2]
lemma b159 {F : Type} [Field F] (a : Fˣ) (x : Multiplicative F) :
    dHom F a * uHom F x * (dHom F a)⁻¹ =
      uHom F (Multiplicative.ofAdd ((a : F) ^ 2 * Multiplicative.toAdd x)) := by
  change b43 (dSL a) * b43 (uSL (Multiplicative.toAdd x)) * (b43 (dSL a))⁻¹ =
    b43 (uSL ((a : F) ^ 2 * Multiplicative.toAdd x))
  rw [← map_inv, ← map_mul, ← map_mul, b185]
lemma b171 (F : Type) [Field F] {g : PSL2 F}
    (hu : g ∈ pslU F) (ht : g ∈ pslT F) : g = 1 := by
  rcases hu with ⟨x, rfl⟩
  rcases ht with ⟨a, ha⟩
  have hker : (dSL a)⁻¹ * uSL (Multiplicative.toAdd x) ∈ Subgroup.center (SL2 F) :=
    (QuotientGroup.eq).mp ha
  have hinv : (dSL a)⁻¹ = dSL a⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, ← b191, mul_inv_cancel, b181]
  rw [hinv] at hker
  have h01 : ((dSL a⁻¹ * uSL (Multiplicative.toAdd x) : SL2 F).1) 0 1 =
      ((a⁻¹ : Fˣ) : F) * Multiplicative.toAdd x := by
    change (mat2 ((a⁻¹ : Fˣ) : F) 0 0 ((a⁻¹⁻¹ : Fˣ) : F) * mat2 1 (Multiplicative.toAdd x) 0 1) 0 1 = _
    rw [b59]
    simp
  have hx0 : ((a⁻¹ : Fˣ) : F) * Multiplicative.toAdd x = 0 := by
    rcases b56.mp hker with h1 | hm1
    · rw [← h01]; exact congrArg (fun M : SL2 F => M.1 0 1) h1
    · rw [← h01]; exact congrArg (fun M : SL2 F => M.1 0 1) hm1
  have hx : Multiplicative.toAdd x = 0 :=
    (mul_eq_zero.mp hx0).resolve_left (Units.ne_zero _)
  change b43 (uSL (Multiplicative.toAdd x)) = 1
  rw [hx, b192, map_one]
lemma b166 {F : Type} [Field F] {b : PSL2 F} (hb : b ∈ pslB F) :
    ∃ u ∈ pslU F, ∃ t ∈ pslT F, b = u * t := by
  rcases hb with ⟨A, hA, rfl⟩
  have hd : A.1 0 0 * A.1 1 1 = 1 := by
    have := A.2
    rw [b70 A.1, b69, hA] at this
    simpa using this
  have ha0 : A.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  let a : Fˣ := Units.mk0 (A.1 0 0) ha0
  have ha_inv : ((a⁻¹ : Fˣ) : F) = A.1 1 1 := by
    apply mul_left_cancel₀ ha0
    have h1 : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := a.mul_inv
    simpa [a] using h1.trans hd.symm
  have hA_eq : A = uSL (A.1 0 1 * A.1 0 0) * dSL a := by
    apply Subtype.ext
    rw [b70 A.1, hA]
    change mat2 (A.1 0 0) (A.1 0 1) 0 (A.1 1 1) =
      mat2 1 (A.1 0 1 * A.1 0 0) 0 1 * mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F)
    rw [b59, ha_inv]
    simp only [one_mul, mul_zero, add_zero, zero_mul, zero_add]
    congr 1
    rw [mul_assoc, hd, mul_one]
  refine ⟨uHom F (Multiplicative.ofAdd (A.1 0 1 * A.1 0 0)), ⟨_, rfl⟩,
    dHom F a, ⟨a, rfl⟩, ?_⟩
  change b43 A = b43 (uSL (A.1 0 1 * A.1 0 0)) * b43 (dSL a)
  rw [← map_mul, ← hA_eq]
noncomputable def b3 (F : Type) [Field F] : pslU F × pslT F ≃ pslB F :=
  Equiv.ofBijective
    (fun p => ⟨p.1.1 * p.2.1, (pslB F).mul_mem (b83 F p.1.2) (b13 F p.2.2)⟩)
    (by
      constructor
      · rintro ⟨u₁, t₁⟩ ⟨u₂, t₂⟩ h
        have h1 : (u₁ : PSL2 F) * t₁ = (u₂ : PSL2 F) * t₂ := congrArg Subtype.val h
        have hu : (u₂ : PSL2 F)⁻¹ * u₁ = (t₂ : PSL2 F) * (t₁ : PSL2 F)⁻¹ := by
          calc
            (u₂ : PSL2 F)⁻¹ * u₁ = (u₂ : PSL2 F)⁻¹ * ((u₁ : PSL2 F) * t₁) * (t₁ : PSL2 F)⁻¹ := by group
            _ = (u₂ : PSL2 F)⁻¹ * ((u₂ : PSL2 F) * t₂) * (t₁ : PSL2 F)⁻¹ := by rw [h1]
            _ = (t₂ : PSL2 F) * (t₁ : PSL2 F)⁻¹ := by group
        have hmemU : (u₂ : PSL2 F)⁻¹ * u₁ ∈ pslU F := (pslU F).mul_mem ((pslU F).inv_mem u₂.2) u₁.2
        have hmemT : (u₂ : PSL2 F)⁻¹ * u₁ ∈ pslT F := by
          rw [hu]; exact (pslT F).mul_mem t₂.2 ((pslT F).inv_mem t₁.2)
        have h1' : (u₂ : PSL2 F)⁻¹ * u₁ = 1 := b171 F hmemU hmemT
        have hu_eq : u₁ = u₂ := Subtype.ext (inv_mul_eq_one.mp h1').symm
        have ht_eq : t₁ = t₂ := by
          rw [h1'] at hu
          exact Subtype.ext (mul_inv_eq_one.mp hu.symm).symm
        exact Prod.ext hu_eq ht_eq
      · intro b
        obtain ⟨u, hu, t, ht, hbt⟩ := b166 b.2
        exact ⟨(⟨u, hu⟩, ⟨t, ht⟩), Subtype.ext hbt.symm⟩)
lemma b173 (F : Type) [Field F] [Fintype F] :
    Nat.card (pslB F) = Nat.card (pslU F) * Nat.card (pslT F) := by
  rw [← Nat.card_congr (b3 F), Nat.card_prod]
lemma b193 (F : Type) [Field F] [Fintype F] :
    (pslB F).index = Fintype.card F + 1 := by
  have hlag := Subgroup.index_mul_card (pslB F)
  rw [b173, b151, b60, card_psl2] at hlag
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  split_ifs at hlag with heven
  · have hpos : 0 < Fintype.card F * (Fintype.card F - 1) := by
      have : 1 ≤ Fintype.card F - 1 := by omega
      positivity
    have hmul : (pslB F).index * (Fintype.card F * (Fintype.card F - 1)) =
        (Fintype.card F + 1) * (Fintype.card F * (Fintype.card F - 1)) := by
      rw [hlag]; ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  · have hodd : Odd (Fintype.card F) := Nat.not_even_iff_odd.mp heven
    obtain ⟨k, hk⟩ := hodd
    have hk_pos : 1 ≤ k := by omega
    have hdiv1 : (Fintype.card F - 1) / 2 = k := by omega
    have hdiv2 : Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2 =
        (Fintype.card F + 1) * (Fintype.card F * k) := by
      have : Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) =
          2 * ((Fintype.card F + 1) * (Fintype.card F * k)) := by
        rw [hk]; simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hdiv1, hdiv2] at hlag
    have hpos : 0 < Fintype.card F * k := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos hlag
abbrev b18 (F : Type) [Field F] : Subgroup (pslB F) := (pslU F).subgroupOf (pslB F)
abbrev b73 (F : Type) [Field F] : Subgroup (pslB F) := (pslT F).subgroupOf (pslB F)
lemma b79 {F : Type} [Field F] (b : pslB F) (u : pslU F) :
    (b : PSL2 F) * (u : PSL2 F) * (b : PSL2 F)⁻¹ ∈ pslU F := by
  obtain ⟨u₀, hu₀, t₀, ht₀, hb⟩ := b166 b.2
  rcases ht₀ with ⟨a, rfl⟩
  rcases u.2 with ⟨x, hx⟩
  rw [hb, ← hx]
  have h1 : u₀ * dHom F a * uHom F x * (u₀ * dHom F a)⁻¹ =
      u₀ * (dHom F a * uHom F x * (dHom F a)⁻¹) * u₀⁻¹ := by group
  rw [h1, b159]
  exact (pslU F).mul_mem ((pslU F).mul_mem hu₀ ⟨_, rfl⟩) ((pslU F).inv_mem hu₀)
instance pslUB_normal (F : Type) [Field F] : (b18 F).Normal where
  conj_mem n hn g := b79 g ⟨n.1, hn⟩
noncomputable def b128 (F : Type) [Field F] : pslB F →* pslT F where
  toFun b := ((b3 F).symm b).2
  map_one' := by
    have h1 : b3 F (1, 1) = 1 := Subtype.ext (mul_one 1)
    have h2 : (b3 F).symm 1 = (1, 1) := (b3 F).symm_apply_eq.mpr h1.symm
    rw [h2]
  map_mul' b₁ b₂ := by
    let p₁ := (b3 F).symm b₁
    let p₂ := (b3 F).symm b₂
    have hb₁ : (b₁ : PSL2 F) = (p₁.1 : PSL2 F) * p₁.2 :=
      congrArg Subtype.val ((b3 F).apply_symm_apply b₁).symm
    have hb₂ : (b₂ : PSL2 F) = (p₂.1 : PSL2 F) * p₂.2 :=
      congrArg Subtype.val ((b3 F).apply_symm_apply b₂).symm
    have hconj : (p₁.2 : PSL2 F) * p₂.1 * (p₁.2 : PSL2 F)⁻¹ ∈ pslU F :=
      b79 ⟨p₁.2.1, b13 F p₁.2.2⟩ p₂.1
    let u' : pslU F := ⟨(p₁.1 : PSL2 F) * ((p₁.2 : PSL2 F) * p₂.1 * (p₁.2 : PSL2 F)⁻¹),
      (pslU F).mul_mem p₁.1.2 hconj⟩
    have hmul : b3 F (u', p₁.2 * p₂.2) = b₁ * b₂ := by
      apply Subtype.ext
      change (u' : PSL2 F) * ((p₁.2 : PSL2 F) * p₂.2) = (b₁ : PSL2 F) * b₂
      rw [hb₁, hb₂]
      change (p₁.1 : PSL2 F) * ((p₁.2 : PSL2 F) * p₂.1 * (p₁.2 : PSL2 F)⁻¹) *
          ((p₁.2 : PSL2 F) * p₂.2) =
        (p₁.1 : PSL2 F) * p₁.2 * ((p₂.1 : PSL2 F) * p₂.2)
      group
    have hsym := (b3 F).symm_apply_eq.mpr hmul.symm
    change ((b3 F).symm (b₁ * b₂)).2 = p₁.2 * p₂.2
    rw [hsym]
lemma b144 {F : Type} [Field F] (u : pslU F) (t : pslT F) :
    b128 F (b3 F (u, t)) = t := by
  change ((b3 F).symm (b3 F (u, t))).2 = t
  rw [Equiv.symm_apply_apply]
lemma b194 {F : Type} [Field F] (u : pslU F) :
    b128 F ⟨u.1, b83 F u.2⟩ = 1 := by
  have h : (⟨u.1, b83 F u.2⟩ : pslB F) = b3 F (u, 1) :=
    Subtype.ext (mul_one u.1).symm
  rw [h, b144]
lemma b187 {F : Type} [Field F] (t : pslT F) :
    b128 F ⟨t.1, b13 F t.2⟩ = t := by
  have h : (⟨t.1, b13 F t.2⟩ : pslB F) = b3 F (1, t) :=
    Subtype.ext (one_mul t.1).symm
  rw [h, b144]
def wSL (F : Type) [Field F] : SL2 F :=
  ⟨mat2 0 (-1) 1 0, by simp [b69]⟩
def pslW (F : Type) [Field F] : PSL2 F := b43 (wSL F)
lemma b172 (F : Type) [Field F] : pslW F ∉ pslB F := by
  rw [pslW, b55]
  change (1 : F) ≠ 0
  exact one_ne_zero
def b197 (F : Type) [Field F] : SL2 F :=
  ⟨mat2 0 1 (-1) 0, by simp [b69]⟩
lemma b182 (F : Type) [Field F] : (wSL F)⁻¹ = b197 F := by
  rw [inv_eq_iff_mul_eq_one]
  apply b93
  change mat2 0 (-1) 1 0 * mat2 0 1 (-1) 0 = (1 : Matrix (Fin 2) (Fin 2) F)
  rw [b59, b195]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2]
lemma b179 {F : Type} [Field F] (a : Fˣ) :
    pslW F * dHom F a * (pslW F)⁻¹ = (dHom F a)⁻¹ := by
  rw [← map_inv]
  change b43 (wSL F) * b43 (dSL a) * (b43 (wSL F))⁻¹ = b43 (dSL a⁻¹)
  rw [← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [b182]
  apply Subtype.ext
  change mat2 0 (-1) 1 0 * mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F) * mat2 0 1 (-1) 0 =
    mat2 ((a⁻¹ : Fˣ) : F) 0 0 ((a⁻¹⁻¹ : Fˣ) : F)
  rw [b59, b59]
  simp
lemma b189 {F : Type} [Field F] {t : PSL2 F} (ht : t ∈ pslT F) :
    pslW F * t * (pslW F)⁻¹ = t⁻¹ := by
  rcases ht with ⟨a, rfl⟩
  exact b179 a
lemma b154 {F : Type} [Field F] {b : PSL2 F}
    (hb : b ∈ pslB F) (hwb : pslW F * b * (pslW F)⁻¹ ∈ pslB F) :
    b ∈ pslT F := by
  rcases hb with ⟨A, hA, rfl⟩
  have h1 : pslW F * b43 A * (pslW F)⁻¹ = b43 (wSL F * A * (wSL F)⁻¹) := by
    simp [pslW]
  rw [h1, b55] at hwb
  have h10 : (wSL F * A * (wSL F)⁻¹).1 1 0 = -A.1 0 1 := by
    have hM : ((wSL F * A * (wSL F)⁻¹ : SL2 F) : Matrix (Fin 2) (Fin 2) F) =
        mat2 0 (-1) 1 0 * mat2 (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1) * mat2 0 1 (-1) 0 := by
      rw [b182]
      change mat2 0 (-1) 1 0 * A.1 * mat2 0 1 (-1) 0 = _
      rw [← b70 A.1]
    have hM10 := congrFun (congrFun hM 1) 0
    rw [b59, b59] at hM10
    simpa [mat2, hA] using hM10
  have h01 : A.1 0 1 = 0 := neg_eq_zero.mp (h10.symm.trans hwb)
  have hd : A.1 0 0 * A.1 1 1 = 1 := by
    have := A.2
    rw [b70 A.1, b69, hA] at this
    simpa using this
  have ha0 : A.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  let a : Fˣ := Units.mk0 (A.1 0 0) ha0
  have ha_inv : ((a⁻¹ : Fˣ) : F) = A.1 1 1 := by
    apply mul_left_cancel₀ ha0
    have hmul : (a : F) * ((a⁻¹ : Fˣ) : F) = 1 := a.mul_inv
    simpa [a] using hmul.trans hd.symm
  refine ⟨a, ?_⟩
  change b43 (dSL a) = b43 A
  congr 1
  apply Subtype.ext
  rw [b70 A.1, hA, h01]
  change mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F) = mat2 (A.1 0 0) 0 0 (A.1 1 1)
  rw [ha_inv]
  rfl
lemma b86 {F : Type} [Field F] (g : PSL2 F) :
    g ∈ pslB F ∨ ∃ b₁ ∈ pslB F, ∃ b₂ ∈ pslB F, g = b₁ * pslW F * b₂ := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
  by_cases hc : A.1 1 0 = 0
  · left
    exact (b55 A).mpr hc
  · right
    let a := A.1 0 0
    let b := A.1 0 1
    let c := A.1 1 0
    let d := A.1 1 1
    have hd : a * d - b * c = 1 := by
      have := A.2
      rwa [b70 A.1, b69] at this
    have hc' : c ≠ 0 := hc
    let B₁ : SL2 F := ⟨mat2 1 (a * c⁻¹) 0 1, by simp [b69]⟩
    let B₂ : SL2 F := ⟨mat2 c d 0 c⁻¹, by rw [b69, mul_inv_cancel₀ hc']; ring⟩
    have hprod : A = B₁ * wSL F * B₂ := by
      apply b93
      change A.1 = mat2 1 (a * c⁻¹) 0 1 * mat2 0 (-1) 1 0 * mat2 c d 0 c⁻¹
      rw [b59, b59]
      ext i j
      fin_cases i <;> fin_cases j
      · change a = (1 * 0 + a * c⁻¹ * 1) * c + (1 * -1 + a * c⁻¹ * 0) * 0
        simp only [one_mul, mul_one, mul_zero, add_zero, zero_add]
        exact (inv_mul_cancel_right₀ hc' a).symm
      · change b = (1 * 0 + a * c⁻¹ * 1) * d + (1 * -1 + a * c⁻¹ * 0) * c⁻¹
        simp only [one_mul, mul_one, mul_zero, add_zero, zero_add]
        field_simp [hc']
        linear_combination -hd
      · change c = (0 * 0 + 1 * 1) * c + (0 * -1 + 1 * 0) * 0
        ring
      · change d = (0 * 0 + 1 * 1) * d + (0 * -1 + 1 * 0) * c⁻¹
        ring
    refine ⟨b43 B₁, (b55 B₁).mpr rfl,
      b43 B₂, (b55 B₂).mpr rfl, ?_⟩
    change b43 A = b43 B₁ * b43 (wSL F) * b43 B₂
    rw [← map_mul, ← map_mul, hprod]
lemma b134 {F : Type} [Field F] (N : Subgroup (PSL2 F))
    [N.Normal] (hU : pslU F ≤ N) : N = ⊤ := by
  let lSL : F → SL2 F := fun y => ⟨mat2 1 0 y 1, by simp [b69]⟩
  have hL : ∀ y : F, b43 (lSL y) ∈ N := by
    intro y
    have hmem : pslW F * uHom F (Multiplicative.ofAdd (-y)) * (pslW F)⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem ‹_› _ (hU ⟨_, rfl⟩) (pslW F)
    have heq : pslW F * uHom F (Multiplicative.ofAdd (-y)) * (pslW F)⁻¹ =
        b43 (lSL y) := by
      change b43 (wSL F) * b43 (uSL (-y)) * (b43 (wSL F))⁻¹ = b43 (lSL y)
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [b182]
      apply b93
      change mat2 0 (-1) 1 0 * mat2 1 (-y) 0 1 * mat2 0 1 (-1) 0 = mat2 1 0 y 1
      rw [b59, b59]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2]
    rwa [← heq]
  have hw_mem : pslW F ∈ N := by
    have hprod : uSL (-1 : F) * lSL 1 * uSL (-1 : F) = wSL F := by
      apply b93
      change mat2 1 (-1) 0 1 * mat2 1 0 1 1 * mat2 1 (-1) 0 1 = mat2 0 (-1) 1 0
      rw [b59, b59]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2]
    have hmem : uHom F (Multiplicative.ofAdd (-1)) * b43 (lSL 1) *
        uHom F (Multiplicative.ofAdd (-1)) ∈ N :=
      N.mul_mem (N.mul_mem (hU ⟨_, rfl⟩) (hL 1)) (hU ⟨_, rfl⟩)
    have heq : uHom F (Multiplicative.ofAdd (-1)) * b43 (lSL 1) *
        uHom F (Multiplicative.ofAdd (-1)) = pslW F := by
      change b43 (uSL (-1)) * b43 (lSL 1) * b43 (uSL (-1)) = b43 (wSL F)
      rw [← map_mul, ← map_mul, hprod]
    rwa [← heq]
  have hT : pslT F ≤ N := by
    rintro _ ⟨a, rfl⟩
    have hprod : uSL (-(a : F)) * lSL ((a⁻¹ : Fˣ) : F) * uSL (-(a : F)) * (wSL F)⁻¹ = dSL a := by
      rw [b182]
      apply b93
      change mat2 1 (-(a : F)) 0 1 * mat2 1 0 ((a⁻¹ : Fˣ) : F) 1 *
          mat2 1 (-(a : F)) 0 1 * mat2 0 1 (-1) 0 =
        mat2 (a : F) 0 0 ((a⁻¹ : Fˣ) : F)
      rw [b59, b59, b59]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2]
    have hmem : uHom F (Multiplicative.ofAdd (-(a : F))) * b43 (lSL ((a⁻¹ : Fˣ) : F)) *
        uHom F (Multiplicative.ofAdd (-(a : F))) * (pslW F)⁻¹ ∈ N :=
      N.mul_mem (N.mul_mem (N.mul_mem (hU ⟨_, rfl⟩) (hL _)) (hU ⟨_, rfl⟩)) (N.inv_mem hw_mem)
    have heq : uHom F (Multiplicative.ofAdd (-(a : F))) * b43 (lSL ((a⁻¹ : Fˣ) : F)) *
        uHom F (Multiplicative.ofAdd (-(a : F))) * (pslW F)⁻¹ = dHom F a := by
      change b43 (uSL (-(a : F))) * b43 (lSL ((a⁻¹ : Fˣ) : F)) *
        b43 (uSL (-(a : F))) * (b43 (wSL F))⁻¹ = b43 (dSL a)
      rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, hprod]
    rwa [← heq]
  have hB : pslB F ≤ N := by
    intro b hb
    obtain ⟨u, hu, t, ht, rfl⟩ := b166 hb
    exact N.mul_mem (hU hu) (hT ht)
  rw [eq_top_iff]
  intro g _
  rcases b86 g with hb | ⟨b₁, hb₁, b₂, hb₂, rfl⟩
  · exact hB hb
  · exact N.mul_mem (N.mul_mem (hB hb₁) hw_mem) (hB hb₂)
lemma b119 {F : Type} [Field F] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (PSL2 F) V)
    (hU : ∀ u : pslU F, ρ u = 1) (g : PSL2 F) : ρ g = 1 := by
  let N : Subgroup (PSL2 F) :=
    { carrier := {x : PSL2 F | ρ x = 1}
      one_mem' := map_one ρ
      mul_mem' := fun {x y} hx hy => by change ρ (x * y) = 1; rw [map_mul, hx, hy, mul_one]
      inv_mem' := fun {x} hx => by
        change ρ x⁻¹ = 1
        have h1 : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        rwa [hx, mul_one] at h1 }
  have hN_norm : N.Normal :=
    { conj_mem := fun n hn x => by
        change ρ (x * n * x⁻¹) = 1
        have hn' : ρ n = 1 := hn
        rw [map_mul, map_mul, hn', mul_one, ← map_mul, mul_inv_cancel, map_one] }
  have hN_top : N = ⊤ := b134 N (fun u hu => hU ⟨u, hu⟩)
  have hg : g ∈ N := hN_top.symm ▸ trivial
  exact hg
def b149 (F : Type) [Field F] : b73 F →* pslB F where
  toFun t := ⟨(t.1 : PSL2 F)⁻¹, (pslB F).inv_mem t.1.2⟩
  map_one' := Subtype.ext inv_one
  map_mul' t₁ t₂ := by
    apply Subtype.ext
    change ((t₁.1 : PSL2 F) * t₂.1)⁻¹ = (t₁.1 : PSL2 F)⁻¹ * (t₂.1 : PSL2 F)⁻¹
    have hcomm : (t₁.1 : PSL2 F) * t₂.1 = (t₂.1 : PSL2 F) * t₁.1 :=
      congrArg Subtype.val (mul_comm (⟨t₁.1.1, t₁.2⟩ : pslT F) ⟨t₂.1.1, t₂.2⟩)
    rw [hcomm, mul_inv_rev]
lemma b186 {F : Type} [Field F] (t : b73 F) :
    ((b149 F t : pslB F) : PSL2 F) = pslW F * (t.1 : PSL2 F) * (pslW F)⁻¹ :=
  (b189 t.2).symm
noncomputable def b174 {F : Type} [Field F] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (pslB F) V) :
    Representation.Equiv ((b8 (pslB F) ρ).comp (pslB F).subtype)
      (ρ.prod (b8 (b73 F) (ρ.comp (b149 F)))) := by
  classical
  have hwb_not_mem : ∀ b : pslB F, pslW F * (b : PSL2 F) ∉ pslB F := by
    intro b h
    have hw : pslW F = pslW F * (b : PSL2 F) * (b : PSL2 F)⁻¹ := by group
    exact b172 F (hw ▸ (pslB F).mul_mem h ((pslB F).inv_mem b.2))
  have hwell : ∀ (φ : b27 (b73 F) (ρ.comp (b149 F)))
      (b₁ b₂ b₁' b₂' : pslB F),
      (b₁ : PSL2 F) * pslW F * b₂ = (b₁' : PSL2 F) * pslW F * b₂' →
      ρ b₁ (φ.1 b₂) = ρ b₁' (φ.1 b₂') := by
    intro φ b₁ b₂ b₁' b₂' heq
    have hconj_eq : pslW F * ((b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹) * (pslW F)⁻¹ =
        (b₁' : PSL2 F)⁻¹ * b₁ := by
      have h1 : (b₁' : PSL2 F)⁻¹ * b₁ * pslW F = pslW F * (b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹ := by
        calc
          (b₁' : PSL2 F)⁻¹ * b₁ * pslW F
            = (b₁' : PSL2 F)⁻¹ * ((b₁ : PSL2 F) * pslW F * b₂) * (b₂ : PSL2 F)⁻¹ := by group
          _ = (b₁' : PSL2 F)⁻¹ * ((b₁' : PSL2 F) * pslW F * b₂') * (b₂ : PSL2 F)⁻¹ := by rw [heq]
          _ = pslW F * (b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹ := by group
      calc
        pslW F * ((b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹) * (pslW F)⁻¹
          = (pslW F * (b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹) * (pslW F)⁻¹ := by group
        _ = ((b₁' : PSL2 F)⁻¹ * b₁ * pslW F) * (pslW F)⁻¹ := by rw [h1]
        _ = (b₁' : PSL2 F)⁻¹ * b₁ := by group
    have ht_mem : ((b₂' * b₂⁻¹ : pslB F) : PSL2 F) ∈ pslT F := by
      apply b154 (b₂' * b₂⁻¹).2
      change pslW F * ((b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹) * (pslW F)⁻¹ ∈ pslB F
      rw [hconj_eq]
      exact (pslB F).mul_mem ((pslB F).inv_mem b₁'.2) b₁.2
    let t : b73 F := ⟨b₂' * b₂⁻¹, ht_mem⟩
    have hb₂' : b₂' = (t : pslB F) * b₂ := by
      apply Subtype.ext
      change (b₂' : PSL2 F) = (b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹ * b₂
      group
    have hb₁ : b₁ = b₁' * b149 F t := by
      apply Subtype.ext
      change (b₁ : PSL2 F) = (b₁' : PSL2 F) * ((b149 F t : pslB F) : PSL2 F)
      rw [b186]
      change (b₁ : PSL2 F) = (b₁' : PSL2 F) *
        (pslW F * ((b₂' : PSL2 F) * (b₂ : PSL2 F)⁻¹) * (pslW F)⁻¹)
      rw [hconj_eq]
      group
    rw [hb₁, hb₂', φ.2 t b₂, map_mul, Module.End.mul_apply]
    rfl
  let fwd : b27 (pslB F) ρ →ₗ[ℂ] V × b27 (b73 F) (ρ.comp (b149 F)) :=
    { toFun := fun f =>
        (f.1 1,
         ⟨fun b => f.1 (pslW F * (b : PSL2 F)), fun t b => by
            change f.1 (pslW F * ((t.1 : PSL2 F) * b)) = ρ (b149 F t) (f.1 (pslW F * b))
            have hmul : pslW F * ((t.1 : PSL2 F) * b) =
                ((b149 F t : pslB F) : PSL2 F) * (pslW F * b) := by
              rw [b186]; group
            rw [hmul]
            exact f.2 (b149 F t) (pslW F * b)⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invF : V × b27 (b73 F) (ρ.comp (b149 F)) → b27 (pslB F) ρ :=
    fun ⟨v, φ⟩ =>
      ⟨fun x =>
        if hx : x ∈ pslB F then ρ ⟨x, hx⟩ v
        else
          have hex : ∃ b₁ ∈ pslB F, ∃ b₂ ∈ pslB F, x = b₁ * pslW F * b₂ :=
            (b86 x).resolve_left hx
          let b₁ : pslB F := ⟨hex.choose, hex.choose_spec.1⟩
          let b₂ : pslB F := ⟨hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1⟩
          ρ b₁ (φ.1 b₂),
        fun h x => by
          by_cases hx : x ∈ pslB F
          · have hhx : (h : PSL2 F) * x ∈ pslB F := (pslB F).mul_mem h.2 hx
            simp only [hx, hhx, ↓reduceDIte]
            have hsub : (⟨(h : PSL2 F) * x, hhx⟩ : pslB F) = h * ⟨x, hx⟩ := rfl
            rw [hsub, map_mul, Module.End.mul_apply]
          · have hhx : (h : PSL2 F) * x ∉ pslB F := fun hmem =>
              hx (by
                have : x = (h : PSL2 F)⁻¹ * ((h : PSL2 F) * x) := by group
                rw [this]
                exact (pslB F).mul_mem ((pslB F).inv_mem h.2) hmem)
            simp only [hx, hhx, ↓reduceDIte]
            set hex₁ := (b86 x).resolve_left hx
            set hex₂ := (b86 ((h : PSL2 F) * x)).resolve_left hhx
            let b₁ : pslB F := ⟨hex₁.choose, hex₁.choose_spec.1⟩
            let b₂ : pslB F := ⟨hex₁.choose_spec.2.choose, hex₁.choose_spec.2.choose_spec.1⟩
            let b₁' : pslB F := ⟨hex₂.choose, hex₂.choose_spec.1⟩
            let b₂' : pslB F := ⟨hex₂.choose_spec.2.choose, hex₂.choose_spec.2.choose_spec.1⟩
            have heq₁ : x = (b₁ : PSL2 F) * pslW F * b₂ := hex₁.choose_spec.2.choose_spec.2
            have heq₂ : (h : PSL2 F) * x = (b₁' : PSL2 F) * pslW F * b₂' :=
              hex₂.choose_spec.2.choose_spec.2
            have hcomb : (b₁' : PSL2 F) * pslW F * b₂' = ((h * b₁ : pslB F) : PSL2 F) * pslW F * b₂ := by
              rw [← heq₂, heq₁]
              change (h : PSL2 F) * ((b₁ : PSL2 F) * pslW F * b₂) =
                (h : PSL2 F) * b₁ * pslW F * b₂
              group
            change ρ b₁' (φ.1 b₂') = ρ h (ρ b₁ (φ.1 b₂))
            rw [hwell φ b₁' b₂' (h * b₁) b₂ hcomb, map_mul, Module.End.mul_apply]⟩
  have hleft : Function.LeftInverse invF fwd := by
    intro f
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ pslB F
    · change (if hx' : x ∈ pslB F then ρ ⟨x, hx'⟩ (f.1 1) else _) = f.1 x
      rw [dif_pos hx]
      have h2 := f.2 ⟨x, hx⟩ 1
      simpa using h2.symm
    · change (if hx' : x ∈ pslB F then _ else _) = f.1 x
      rw [dif_neg hx]
      set hex := (b86 x).resolve_left hx
      let b₁ : pslB F := ⟨hex.choose, hex.choose_spec.1⟩
      let b₂ : pslB F := ⟨hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1⟩
      have heq : x = (b₁ : PSL2 F) * pslW F * b₂ := hex.choose_spec.2.choose_spec.2
      change ρ b₁ (f.1 (pslW F * b₂)) = f.1 x
      rw [heq, mul_assoc]
      exact (f.2 b₁ (pslW F * b₂)).symm
  have hright : Function.RightInverse invF fwd := by
    rintro ⟨v, φ⟩
    apply Prod.ext
    · change (if hx : (1 : PSL2 F) ∈ pslB F then ρ ⟨1, hx⟩ v else _) = v
      rw [dif_pos (pslB F).one_mem]
      exact congrArg (fun T : Module.End ℂ V => T v) (map_one ρ)
    · apply Subtype.ext
      ext b
      have hnb : pslW F * (b : PSL2 F) ∉ pslB F := hwb_not_mem b
      change (if hx : pslW F * (b : PSL2 F) ∈ pslB F then _ else _) = φ.1 b
      rw [dif_neg hnb]
      set hex := (b86 (pslW F * (b : PSL2 F))).resolve_left hnb
      let b₁ : pslB F := ⟨hex.choose, hex.choose_spec.1⟩
      let b₂ : pslB F := ⟨hex.choose_spec.2.choose, hex.choose_spec.2.choose_spec.1⟩
      have heq : (b₁ : PSL2 F) * pslW F * b₂ = ((1 : pslB F) : PSL2 F) * pslW F * b := by
        rw [← hex.choose_spec.2.choose_spec.2]
        simp
      change ρ b₁ (φ.1 b₂) = φ.1 b
      rw [hwell φ b₁ b₂ 1 b heq, map_one]
      rfl
  exact Representation.Equiv.mk (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩)
    fun b₀ => by
      apply LinearMap.ext
      intro f
      apply Prod.ext
      · change f.1 (1 * (b₀ : PSL2 F)) = ρ b₀ (f.1 1)
        rw [one_mul, ← mul_one (b₀ : PSL2 F)]
        exact f.2 b₀ 1
      · apply Subtype.ext
        ext b
        change f.1 (pslW F * (b : PSL2 F) * b₀) = f.1 (pslW F * ((b : PSL2 F) * b₀))
        rw [mul_assoc]
lemma b71 {F : Type} [Field F] [Fintype F]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ (pslB F) V₁) (ρ₂ : Representation ℂ (pslB F) V₂) :
    Module.finrank ℂ (IntertwiningMap (b8 (pslB F) ρ₁) (b8 (pslB F) ρ₂)) =
      Module.finrank ℂ (IntertwiningMap ρ₁ ρ₂) +
      Module.finrank ℂ (IntertwiningMap (ρ₁.comp (b149 F)) (ρ₂.comp (b73 F).subtype)) := by
  classical
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (b73 F) := Fintype.ofFinite (b73 F)
  rw [b10, b25,
    (b11 (b174 ρ₁)).finrank_eq,
    b107,
    b25 ρ₂ ρ₁,
    b10]
  congr 1
  exact b25 _ _
end PSL2Structure
section BorelIrreps
def b21 (F : Type) [Field F] : b18 F ≃* pslU F where
  toFun u := ⟨u.1.1, u.2⟩
  invFun u := ⟨⟨u.1, b83 F u.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
def b20 (F : Type) [Field F] : b73 F ≃* pslT F where
  toFun t := ⟨t.1.1, t.2⟩
  invFun t := ⟨⟨t.1, b13 F t.2⟩, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
instance pslUB_commGroup (F : Type) [Field F] : CommGroup (b18 F) :=
  { (inferInstance : Group (b18 F)) with
    mul_comm := fun a b =>
      (b21 F).injective (by
        rw [map_mul, map_mul, mul_comm]) }
instance pslTB_commGroup (F : Type) [Field F] : CommGroup (b73 F) :=
  { (inferInstance : Group (b73 F)) with
    mul_comm := fun a b =>
      (b20 F).injective (by
        rw [map_mul, map_mul, mul_comm]) }
lemma b141 (F : Type) [Field F] [Fintype F] :
    Nat.card (b18 F) = Fintype.card F := by
  rw [Nat.card_congr (b21 F).toEquiv, b151]
lemma b183 (F : Type) [Field F] [Fintype F] :
    Nat.card (b73 F) = Nat.card (pslT F) :=
  Nat.card_congr (b20 F).toEquiv
lemma b190 (F : Type) [Field F] [Fintype F] :
    (b18 F).index = Nat.card (pslT F) := by
  have hlag := Subgroup.index_mul_card (b18 F)
  rw [b141, b173, b151, mul_comm (Fintype.card F)] at hlag
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hlag
noncomputable def b6 {F : Type} [Field F] (χ : pslT F →* ℂˣ) :
    Representation ℂ (pslB F) ℂ :=
  b31 (χ.comp (b128 F))
lemma b23 {F : Type} [Field F] (χ : pslT F →* ℂˣ) :
    (b6 χ).IsIrreducible :=
  b36 _
lemma b102 {F : Type} [Field F] (χ₁ χ₂ : pslT F →* ℂˣ) :
    Nonempty ((b6 χ₁).Equiv (b6 χ₂)) ↔ χ₁ = χ₂ := by
  rw [b6, b6, b87]
  constructor
  · intro h
    ext t
    have ht := congrArg (fun f : pslB F →* ℂˣ => (f ⟨t.1, b13 F t.2⟩ : ℂ)) h
    simpa [b187] using ht
  · rintro rfl; rfl
open Classical in
lemma b77 {F : Type} [Field F] [Fintype F]
    (χ₁ χ₂ : pslT F →* ℂˣ) :
    Module.finrank ℂ (IntertwiningMap (b6 χ₁) (b6 χ₂)) =
      if χ₁ = χ₂ then 1 else 0 := by
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  have h1 := b50 (χ₁.comp (b128 F)) (χ₂.comp (b128 F))
  change Module.finrank ℂ (IntertwiningMap (b31 (χ₁.comp (b128 F))) (b31 (χ₂.comp (b128 F)))) = _
  rw [h1]
  have hiff : χ₁.comp (b128 F) = χ₂.comp (b128 F) ↔ χ₁ = χ₂ := by
    rw [← b87, ← b102]
    rfl
  simp [hiff]
lemma b161 {F : Type} [Field F] (χ : pslT F →* ℂˣ) :
    (b6 χ).comp (b73 F).subtype = b31 (χ.comp (b20 F).toMonoidHom) := by
  apply MonoidHom.ext; intro t
  apply LinearMap.ext; intro v
  change (χ (b128 F t.1) : ℂ) • v = (χ (b20 F t) : ℂ) • v
  have ht : b128 F t.1 = b20 F t := b187 (b20 F t)
  rw [ht]
lemma b167 {F : Type} [Field F] (χ : pslT F →* ℂˣ) :
    (b6 χ).comp (b149 F) = b31 (χ⁻¹.comp (b20 F).toMonoidHom) := by
  apply MonoidHom.ext; intro t
  apply LinearMap.ext; intro v
  change (χ (b128 F (b149 F t)) : ℂ) • v = ((χ⁻¹ (b20 F t) : ℂˣ) : ℂ) • v
  let t' : pslT F := (b20 F t)⁻¹
  have hcw : b149 F t = ⟨t'.1, b13 F t'.2⟩ := rfl
  rw [hcw, b187 t']
  change (χ (b20 F t)⁻¹ : ℂ) • v = ((χ⁻¹ (b20 F t) : ℂˣ) : ℂ) • v
  rw [map_inv]
  rfl
open Classical in
lemma b24 {F : Type} [Field F] [Fintype F]
    (χ₁ χ₂ : pslT F →* ℂˣ) :
    Module.finrank ℂ
      (IntertwiningMap (b8 (pslB F) (b6 χ₁)) (b8 (pslB F) (b6 χ₂))) =
      (if χ₁ = χ₂ then 1 else 0) + (if χ₁ = χ₂⁻¹ then 1 else 0) := by
  let _ : Fintype (b73 F) := Fintype.ofFinite (b73 F)
  rw [b71, b77,
    b167, b161]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : χ₁ = χ₂ <;> simp [h]
  · have h2 := b50
      (χ₁⁻¹.comp (b20 F).toMonoidHom) (χ₂.comp (b20 F).toMonoidHom)
    rw [h2]
    have hiff : χ₁⁻¹.comp (b20 F).toMonoidHom = χ₂.comp (b20 F).toMonoidHom ↔
        χ₁ = χ₂⁻¹ := by
      constructor
      · intro h
        have h1 : χ₁⁻¹ = χ₂ := by
          ext t
          have := congrArg (fun f : b73 F →* ℂˣ => (f ((b20 F).symm t) : ℂ)) h
          simpa using this
        ext t
        rw [← h1]
        simp
      · rintro rfl
        ext t
        simp
    by_cases hc : χ₁ = χ₂⁻¹
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
def b117 {F : Type} [Field F] (t : pslT F) : b18 F →* b18 F where
  toFun u :=
    ⟨⟨(t : PSL2 F) * (u.1 : PSL2 F) * (t : PSL2 F)⁻¹,
      b83 F (b79 ⟨t.1, b13 F t.2⟩ ⟨u.1.1, u.2⟩)⟩,
     b79 ⟨t.1, b13 F t.2⟩ ⟨u.1.1, u.2⟩⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    change (t : PSL2 F) * 1 * (t : PSL2 F)⁻¹ = 1
    group
  map_mul' u₁ u₂ := by
    apply Subtype.ext; apply Subtype.ext
    change (t : PSL2 F) * ((u₁.1 : PSL2 F) * u₂.1) * (t : PSL2 F)⁻¹ =
      (t : PSL2 F) * (u₁.1 : PSL2 F) * (t : PSL2 F)⁻¹ *
        ((t : PSL2 F) * (u₂.1 : PSL2 F) * (t : PSL2 F)⁻¹)
    group
def b16 {F : Type} [Field F] (t : pslT F) (ψ : b18 F →* ℂˣ) : b18 F →* ℂˣ :=
  ψ.comp (b117 t)
lemma b97 {F : Type} [Field F] (ψ : b18 F →* ℂˣ) :
    b16 (1 : pslT F) ψ = ψ := by
  ext u
  change (ψ ⟨⟨(1 : PSL2 F) * (u.1 : PSL2 F) * (1 : PSL2 F)⁻¹, _⟩, _⟩ : ℂ) = (ψ u : ℂ)
  have heq : (⟨⟨(1 : PSL2 F) * (u.1 : PSL2 F) * (1 : PSL2 F)⁻¹,
      b83 F (b79 ⟨1, b13 F (pslT F).one_mem⟩ ⟨u.1.1, u.2⟩)⟩,
      b79 ⟨1, b13 F (pslT F).one_mem⟩ ⟨u.1.1, u.2⟩⟩ : b18 F) = u := by
    apply Subtype.ext; apply Subtype.ext; simp
  rw [heq]
lemma b150 {F : Type} [Field F] (t₁ t₂ : pslT F) (ψ : b18 F →* ℂˣ) :
    b16 (t₁ * t₂) ψ = b16 t₂ (b16 t₁ ψ) := by
  ext u
  change (ψ (b117 (t₁ * t₂) u) : ℂ) = (ψ (b117 t₁ (b117 t₂ u)) : ℂ)
  congr 2
  apply Subtype.ext; apply Subtype.ext
  change ((t₁ : PSL2 F) * t₂) * (u.1 : PSL2 F) * ((t₁ : PSL2 F) * t₂)⁻¹ =
    (t₁ : PSL2 F) * ((t₂ : PSL2 F) * (u.1 : PSL2 F) * (t₂ : PSL2 F)⁻¹) * (t₁ : PSL2 F)⁻¹
  group
lemma b84 {F : Type} [Field F] (t : pslT F) (ψ : b18 F →* ℂˣ) :
    b16 t⁻¹ (b16 t ψ) = ψ := by
  rw [← b150, mul_inv_cancel, b97]
lemma b121 {F : Type} [Field F] (t : pslT F) {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    b16 t ψ ≠ 1 := by
  intro h
  apply hψ
  have h1 := congrArg (b16 t⁻¹) h
  rw [b84] at h1
  ext u
  rw [h1]
  rfl
lemma b155 {F : Type} [Field F] {t : pslT F} {ψ : b18 F →* ℂˣ}
    (hψ : ψ ≠ 1) (ht : b16 t ψ = ψ) : t = 1 := by
  obtain ⟨a, ha⟩ := t.2
  by_cases ha2 : (a : F) ^ 2 = 1
  · apply Subtype.ext
    change (t : PSL2 F) = 1
    rw [← ha, b148]
    rcases sq_eq_one_iff.mp ha2 with h | h
    · left; exact Units.ext h
    · right; exact Units.ext h
  · exfalso
    have hsub : (a : F) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr ha2
    apply hψ
    ext u
    obtain ⟨y, hy⟩ := u.2
    let x : F := ((a : F) ^ 2 - 1)⁻¹ * Multiplicative.toAdd y
    let ux : b18 F :=
      ⟨⟨uHom F (Multiplicative.ofAdd x), b83 F ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩
    have hconj : b117 t ux * ux⁻¹ = u := by
      apply Subtype.ext; apply Subtype.ext
      have hy' : (u.1 : PSL2 F) = uHom F y := hy.symm
      change (t : PSL2 F) * uHom F (Multiplicative.ofAdd x) * (t : PSL2 F)⁻¹ *
          (uHom F (Multiplicative.ofAdd x))⁻¹ = (u.1 : PSL2 F)
      rw [← ha, b159, ← map_inv, ← map_mul, hy']
      congr 1
      apply Multiplicative.toAdd.injective
      change (a : F) ^ 2 * x + (-x) = Multiplicative.toAdd y
      have hmul : (a : F) ^ 2 * x + (-x) = ((a : F) ^ 2 - 1) * x := by ring
      rw [hmul]
      simp only [x]
      rw [← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
    have hval : ψ (b117 t ux) = ψ ux := by
      have := congrArg (fun f : b18 F →* ℂˣ => f ux) ht
      exact this
    have hu1 : ψ u = 1 := by
      rw [← hconj, map_mul, map_inv, hval, mul_inv_cancel]
    simp [hu1]
lemma b51 {F : Type} [Field F] {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    Function.Injective (fun t : pslT F => b16 t ψ) := by
  intro t₁ t₂ h
  dsimp only at h
  have h1 : b16 (t₁ * t₂⁻¹) ψ = ψ := by
    rw [b150, h, b84]
  have h2 : t₁ * t₂⁻¹ = 1 := b155 hψ h1
  exact mul_inv_eq_one.mp h2
def b4 {F : Type} [Field F] (ψ : b18 F →* ℂˣ) :
    Representation ℂ (pslB F) (b27 (b18 F) (b31 ψ)) :=
  b8 (b18 F) (b31 ψ)
lemma b129 {F : Type} [Field F] [Fintype F] (ψ : b18 F →* ℂˣ) :
    Module.finrank ℂ (b27 (b18 F) (b31 ψ)) = Nat.card (pslT F) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  rw [b143, b190, Module.finrank_self, mul_one]
noncomputable def b126 {F : Type} [Field F] (ψ : b18 F →* ℂˣ) :
    Representation.Equiv ((b4 ψ).comp (b18 F).subtype)
      (b135 (fun t : pslT F => b31 (b16 t ψ))) := by
  let fwd : b27 (b18 F) (b31 ψ) →ₗ[ℂ] (pslT F → ℂ) :=
    { toFun := fun f t => f.1 ⟨t.1, b13 F t.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invF : (pslT F → ℂ) → b27 (b18 F) (b31 ψ) := fun φ =>
    ⟨fun b =>
      let p := (b3 F).symm b
      (ψ ((b21 F).symm p.1) : ℂ) * φ p.2,
     fun u b => by
      let p := (b3 F).symm b
      have hb : b = b3 F p := ((b3 F).apply_symm_apply b).symm
      have hub : (u : pslB F) * b = b3 F (b21 F u * p.1, p.2) := by
        apply Subtype.ext
        have hb' := congrArg Subtype.val hb
        change (u.1 : PSL2 F) * (b : PSL2 F) = ((u.1 : PSL2 F) * p.1) * p.2
        rw [hb']
        change (u.1 : PSL2 F) * ((p.1 : PSL2 F) * p.2) = (u.1 : PSL2 F) * p.1 * p.2
        group
      have hsym : (b3 F).symm ((u : pslB F) * b) = (b21 F u * p.1, p.2) := by
        rw [hub, Equiv.symm_apply_apply]
      change (ψ ((b21 F).symm ((b3 F).symm ((u : pslB F) * b)).1) : ℂ) *
          φ ((b3 F).symm ((u : pslB F) * b)).2 =
        (ψ u : ℂ) • ((ψ ((b21 F).symm p.1) : ℂ) * φ p.2)
      rw [hsym]
      simp only [map_mul, MulEquiv.symm_apply_apply, Units.val_mul, smul_eq_mul, mul_assoc]⟩
  have hleft : Function.LeftInverse invF fwd := by
    intro f
    apply Subtype.ext
    ext b
    let p := (b3 F).symm b
    have hb : b = ((b21 F).symm p.1 : pslB F) * ⟨p.2.1, b13 F p.2.2⟩ := by
      have h1 := ((b3 F).apply_symm_apply b).symm
      exact h1
    change (ψ ((b21 F).symm p.1) : ℂ) * f.1 ⟨p.2.1, b13 F p.2.2⟩ = f.1 b
    conv_rhs => rw [hb]
    have h2 := f.2 ((b21 F).symm p.1) ⟨p.2.1, b13 F p.2.2⟩
    simpa [b31, smul_eq_mul] using h2.symm
  have hright : Function.RightInverse invF fwd := by
    intro φ
    ext t
    have ht : (⟨t.1, b13 F t.2⟩ : pslB F) = b3 F (1, t) :=
      Subtype.ext (one_mul t.1).symm
    change (ψ ((b21 F).symm ((b3 F).symm ⟨t.1, b13 F t.2⟩).1) : ℂ) *
        φ ((b3 F).symm ⟨t.1, b13 F t.2⟩).2 = φ t
    rw [ht, Equiv.symm_apply_apply]
    simp
  exact Representation.Equiv.mk (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩)
    fun u => by
      apply LinearMap.ext
      intro f
      ext t
      change f.1 (⟨t.1, b13 F t.2⟩ * (u : pslB F)) =
        (ψ (b117 t u) : ℂ) * f.1 ⟨t.1, b13 F t.2⟩
      have hmul : (⟨t.1, b13 F t.2⟩ : pslB F) * (u : pslB F) =
          (b117 t u : pslB F) * ⟨t.1, b13 F t.2⟩ := by
        apply Subtype.ext
        change (t : PSL2 F) * (u.1 : PSL2 F) =
          ((t : PSL2 F) * (u.1 : PSL2 F) * (t : PSL2 F)⁻¹) * (t : PSL2 F)
        group
      rw [hmul]
      have h2 := f.2 (b117 t u) ⟨t.1, b13 F t.2⟩
      simpa [b31, smul_eq_mul] using h2
open Classical in
lemma b54 {F : Type} [Field F] [Fintype F]
    (ψ₁ ψ₂ : b18 F →* ℂˣ) (hψ₁ : ψ₁ ≠ 1) :
    Module.finrank ℂ (IntertwiningMap (b4 ψ₁) (b4 ψ₂)) =
      if ∃ t : pslT F, b16 t ψ₁ = ψ₂ then 1 else 0 := by
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (b18 F) := Fintype.ofFinite (b18 F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  rw [show b4 ψ₂ = b8 (b18 F) (b31 ψ₂) from rfl,
    b10,
    (b9 (b126 ψ₁)).finrank_eq,
    b81]
  simp_rw [b50]
  split_ifs with hex
  · obtain ⟨t₀, ht₀⟩ := hex
    rw [Finset.sum_eq_single t₀]
    · simp [ht₀]
    · intro t _ hne
      have hneq : b16 t ψ₁ ≠ ψ₂ := fun h => hne (b51 hψ₁ (h.trans ht₀.symm))
      simp [hneq]
    · intro hmem; exact absurd (Finset.mem_univ t₀) hmem
  · refine Finset.sum_eq_zero fun t _ => ?_
    have hneq : b16 t ψ₁ ≠ ψ₂ := fun h => hex ⟨t, h⟩
    simp [hneq]
lemma b42 {F : Type} [Field F] [Fintype F]
    {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    (b4 ψ).IsIrreducible := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  rw [b65, b54 ψ ψ hψ]
  rw [if_pos ⟨1, b97 ψ⟩]
lemma b63 {F : Type} [Field F] [Fintype F]
    {ψ₁ ψ₂ : b18 F →* ℂˣ} (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1) :
    Nonempty ((b4 ψ₁).Equiv (b4 ψ₂)) ↔ ∃ t : pslT F, b16 t ψ₁ = ψ₂ := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  have := b42 hψ₁
  have := b42 hψ₂
  constructor
  · rintro ⟨e⟩
    have h1 : Module.finrank ℂ (IntertwiningMap (b4 ψ₁) (b4 ψ₂)) = 1 := by
      rw [(b11 e.symm).finrank_eq]
      exact IsIrreducible.finrank_intertwiningMap_self _
    rw [b54 ψ₁ ψ₂ hψ₁] at h1
    by_contra hno
    rw [if_neg hno] at h1
    omega
  · intro hex
    have hpos : 0 < Module.finrank ℂ (IntertwiningMap (b4 ψ₁) (b4 ψ₂)) := by
      rw [b54 ψ₁ ψ₂ hψ₁, if_pos hex]
      norm_num
    have hnt : Nontrivial (IntertwiningMap (b4 ψ₁) (b4 ψ₂)) :=
      (Module.finrank_pos_iff (R := ℂ)).mp hpos
    obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap (b4 ψ₁) (b4 ψ₂))
    exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right hf)⟩
lemma b22 {F : Type} [Field F] [Fintype F]
    (χ : pslT F →* ℂˣ) {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    Module.finrank ℂ (IntertwiningMap (b6 χ) (b4 ψ)) = 0 := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (b18 F) := Fintype.ofFinite (b18 F)
  rw [b4, b10]
  have hres : (b6 χ).comp (b18 F).subtype = b31 (1 : b18 F →* ℂˣ) := by
    apply MonoidHom.ext; intro u
    apply LinearMap.ext; intro v
    change (χ (b128 F u.1) : ℂ) • v = (1 : ℂ) • v
    have hu : b128 F u.1 = 1 := b194 (b21 F u)
    rw [hu, map_one]
    rfl
  rw [hres, b50]
  simp [hψ.symm]
noncomputable def b46 {F : Type} [Field F] (ψ : b18 F →* ℂˣ) :
    Representation.Equiv ((b4 ψ).comp (b73 F).subtype) (b48 (b73 F)) := by
  let fwd : b27 (b18 F) (b31 ψ) →ₗ[ℂ] (b73 F → ℂ) :=
    { toFun := fun f t => f.1 (t⁻¹ : b73 F).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let invF : (b73 F → ℂ) → b27 (b18 F) (b31 ψ) := fun φ =>
    ⟨fun b =>
      let p := (b3 F).symm b
      (ψ ((b21 F).symm p.1) : ℂ) * φ ((b20 F).symm p.2)⁻¹,
     fun u b => by
      let p := (b3 F).symm b
      have hb : b = b3 F p := ((b3 F).apply_symm_apply b).symm
      have hub : (u : pslB F) * b = b3 F (b21 F u * p.1, p.2) := by
        apply Subtype.ext
        have hb' := congrArg Subtype.val hb
        change (u.1 : PSL2 F) * (b : PSL2 F) = ((u.1 : PSL2 F) * p.1) * p.2
        rw [hb']
        change (u.1 : PSL2 F) * ((p.1 : PSL2 F) * p.2) = (u.1 : PSL2 F) * p.1 * p.2
        group
      have hsym : (b3 F).symm ((u : pslB F) * b) = (b21 F u * p.1, p.2) := by
        rw [hub, Equiv.symm_apply_apply]
      change (ψ ((b21 F).symm ((b3 F).symm ((u : pslB F) * b)).1) : ℂ) *
          φ ((b20 F).symm ((b3 F).symm ((u : pslB F) * b)).2)⁻¹ =
        (ψ u : ℂ) • ((ψ ((b21 F).symm p.1) : ℂ) * φ ((b20 F).symm p.2)⁻¹)
      rw [hsym]
      simp only [map_mul, MulEquiv.symm_apply_apply, Units.val_mul, smul_eq_mul, mul_assoc]⟩
  have hleft : Function.LeftInverse invF fwd := by
    intro f
    apply Subtype.ext
    ext b
    let p := (b3 F).symm b
    have hb : b = ((b21 F).symm p.1 : pslB F) * (((b20 F).symm p.2)⁻¹⁻¹ : b73 F).1 := by
      rw [inv_inv]
      exact ((b3 F).apply_symm_apply b).symm
    change (ψ ((b21 F).symm p.1) : ℂ) * f.1 (((b20 F).symm p.2)⁻¹⁻¹ : b73 F).1 = f.1 b
    conv_rhs => rw [hb]
    have h2 := f.2 ((b21 F).symm p.1) (((b20 F).symm p.2)⁻¹⁻¹ : b73 F).1
    simpa [b31, smul_eq_mul] using h2.symm
  have hright : Function.RightInverse invF fwd := by
    intro φ
    ext t
    have ht : (t⁻¹ : b73 F).1 = b3 F (1, b20 F t⁻¹) :=
      Subtype.ext (one_mul _).symm
    change (ψ ((b21 F).symm ((b3 F).symm (t⁻¹ : b73 F).1).1) : ℂ) *
        φ ((b20 F).symm ((b3 F).symm (t⁻¹ : b73 F).1).2)⁻¹ = φ t
    rw [ht, Equiv.symm_apply_apply]
    simp
  exact Representation.Equiv.mk (LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩)
    fun s => by
      apply LinearMap.ext
      intro f
      ext t
      change f.1 ((t⁻¹ : b73 F).1 * s.1) = f.1 ((s⁻¹ * t)⁻¹ : b73 F).1
      refine congrArg f.1 (Subtype.ext ?_)
      change (t.1 : PSL2 F)⁻¹ * (s.1 : PSL2 F) = ((s.1 : PSL2 F)⁻¹ * t.1)⁻¹
      group
noncomputable def b113 {F : Type} [Field F] (ψ : b18 F →* ℂˣ) :
    Representation.Equiv ((b4 ψ).comp (b149 F)) (b48 (b73 F)) := by
  let e1 : Representation.Equiv ((b4 ψ).comp (b149 F))
      ((b48 (b73 F)).comp (MulEquiv.inv (b73 F)).toMonoidHom) :=
    Representation.Equiv.mk (b46 ψ).toLinearEquiv fun s => by
      have hcw : b149 F s = (b73 F).subtype s⁻¹ := rfl
      simpa [hcw] using (b46 ψ).isIntertwining' s⁻¹
  let e2 : Representation.Equiv ((b48 (b73 F)).comp (MulEquiv.inv (b73 F)).toMonoidHom)
      (b48 (b73 F)) :=
    Representation.Equiv.mk
      { toFun := fun φ t => φ t⁻¹
        invFun := fun φ t => φ t⁻¹
        left_inv := fun φ => by ext t; simp
        right_inv := fun φ => by ext t; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun s => by
        apply LinearMap.ext
        intro φ
        ext t
        change φ ((s⁻¹)⁻¹ * t⁻¹) = φ (s⁻¹ * t)⁻¹
        congr 1
        rw [inv_inv, mul_inv_rev, inv_inv, mul_comm]
  exact e1.trans e2
open Classical in
lemma b19 {F : Type} [Field F] [Fintype F]
    (ψ₁ ψ₂ : b18 F →* ℂˣ) (hψ₁ : ψ₁ ≠ 1) :
    Module.finrank ℂ
      (IntertwiningMap (b8 (pslB F) (b4 ψ₁)) (b8 (pslB F) (b4 ψ₂))) =
      (if ∃ t : pslT F, b16 t ψ₁ = ψ₂ then 1 else 0) + Nat.card (pslT F) := by
  let _ : Fintype (b73 F) := Fintype.ofFinite (b73 F)
  rw [b71, b54 ψ₁ ψ₂ hψ₁]
  congr 1
  rw [(b9 (b113 ψ₁)).finrank_eq,
    (b11 (b46 ψ₂)).finrank_eq,
    b53, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, b183]
lemma b30 {F : Type} [Field F] [Fintype F]
    (χ : pslT F →* ℂˣ) {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    Module.finrank ℂ
      (IntertwiningMap (b8 (pslB F) (b6 χ)) (b8 (pslB F) (b4 ψ))) = 1 := by
  classical
  let _ : Fintype (b73 F) := Fintype.ofFinite (b73 F)
  rw [b71, b22 χ hψ, zero_add,
    (b11 (b46 ψ)).finrank_eq,
    b53, Module.finrank_self]
lemma b130 (F : Type) [Field F] [Fintype F] (heven : Even (Fintype.card F)) :
    ∃ ψ₀ : b18 F →* ℂˣ, ψ₀ ≠ 1 ∧
      ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 → ∃ t : pslT F, b16 t ψ₀ = ψ := by
  classical
  let _ : Fintype (b18 F) := Fintype.ofFinite (b18 F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (b18 F →* ℂˣ) := Fintype.ofEquiv _ (b7 (b18 F)).symm
  have hcardU : Fintype.card (b18 F →* ℂˣ) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, b38,
      ← Nat.card_eq_fintype_card, b141]
  let nontriv : Finset (b18 F →* ℂˣ) := Finset.univ.erase 1
  have hnontriv_card : nontriv.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hne : nontriv.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ψ₀, hψ₀_mem⟩ := hne
  have hψ₀ : ψ₀ ≠ 1 := (Finset.mem_erase.mp hψ₀_mem).1
  let orb : Finset (b18 F →* ℂˣ) := Finset.univ.image (fun t : pslT F => b16 t ψ₀)
  have horb_sub : orb ⊆ nontriv := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨t, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨b121 t hψ₀, Finset.mem_univ _⟩
  have horb_card : orb.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ (b51 hψ₀),
      Finset.card_univ, ← Nat.card_eq_fintype_card, b60, if_pos heven]
  have horb_eq : orb = nontriv := Finset.eq_of_subset_of_card_le horb_sub (by omega)
  refine ⟨ψ₀, hψ₀, fun ψ hψ => ?_⟩
  have hmem : ψ ∈ orb := horb_eq ▸ Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  exact ⟨t, ht⟩
lemma b62 (F : Type) [Field F] [Fintype F] (hodd : Odd (Fintype.card F)) :
    ∃ ψ₁ ψ₂ : b18 F →* ℂˣ, ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧
      (∀ t : pslT F, b16 t ψ₁ ≠ ψ₂) ∧
      (∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
        (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ)) := by
  classical
  let _ : Fintype (b18 F) := Fintype.ofFinite (b18 F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (b18 F →* ℂˣ) := Fintype.ofEquiv _ (b7 (b18 F)).symm
  have hnot_even : ¬ Even (Fintype.card F) := Nat.not_even_iff_odd.mpr hodd
  have hcardU : Fintype.card (b18 F →* ℂˣ) = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, b38,
      ← Nat.card_eq_fintype_card, b141]
  let nontriv : Finset (b18 F →* ℂˣ) := Finset.univ.erase 1
  have hnontriv_card : nontriv.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardU]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := hodd
  have hm_pos : 1 ≤ m := by omega
  have hcardT : Fintype.card (pslT F) = m := by
    rw [← Nat.card_eq_fintype_card, b60, if_neg hnot_even]
    omega
  obtain ⟨ψ₁, hψ₁_mem⟩ := Finset.card_pos.mp (show 0 < nontriv.card by omega)
  have hψ₁ : ψ₁ ≠ 1 := (Finset.mem_erase.mp hψ₁_mem).1
  let orb₁ : Finset (b18 F →* ℂˣ) := Finset.univ.image (fun t : pslT F => b16 t ψ₁)
  have horb₁_sub : orb₁ ⊆ nontriv := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨t, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨b121 t hψ₁, Finset.mem_univ _⟩
  have horb₁_card : orb₁.card = m := by
    rw [Finset.card_image_of_injective _ (b51 hψ₁),
      Finset.card_univ, hcardT]
  have hdiff_card : (nontriv \ orb₁).card = m := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr horb₁_sub, hnontriv_card, horb₁_card]
    omega
  obtain ⟨ψ₂, hψ₂_mem⟩ := Finset.card_pos.mp (show 0 < (nontriv \ orb₁).card by omega)
  have hψ₂_nt : ψ₂ ∈ nontriv := (Finset.mem_sdiff.mp hψ₂_mem).1
  have hψ₂_n1 : ψ₂ ∉ orb₁ := (Finset.mem_sdiff.mp hψ₂_mem).2
  have hψ₂ : ψ₂ ≠ 1 := (Finset.mem_erase.mp hψ₂_nt).1
  have hdisj_elem : ∀ t : pslT F, b16 t ψ₁ ≠ ψ₂ := fun t h =>
    hψ₂_n1 (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
  let orb₂ : Finset (b18 F →* ℂˣ) := Finset.univ.image (fun t : pslT F => b16 t ψ₂)
  have horb₂_sub : orb₂ ⊆ nontriv := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨t, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨b121 t hψ₂, Finset.mem_univ _⟩
  have horb₂_card : orb₂.card = m := by
    rw [Finset.card_image_of_injective _ (b51 hψ₂),
      Finset.card_univ, hcardT]
  have hdisj : Disjoint orb₁ orb₂ := by
    rw [Finset.disjoint_left]
    intro ψ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, h12⟩
    have hconj : b16 (t₁ * t₂⁻¹) ψ₁ = ψ₂ := by
      rw [b150, ← h12, b84]
    exact hdisj_elem (t₁ * t₂⁻¹) hconj
  have hunion_eq : orb₁ ∪ orb₂ = nontriv := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset horb₁_sub horb₂_sub) ?_
    rw [Finset.card_union_of_disjoint hdisj, horb₁_card, horb₂_card, hnontriv_card]
    omega
  refine ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj_elem, fun ψ hψ => ?_⟩
  have hmem : ψ ∈ orb₁ ∪ orb₂ := hunion_eq ▸ Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hmem with h1 | h2
  · left
    rcases Finset.mem_image.mp h1 with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · right
    rcases Finset.mem_image.mp h2 with ⟨t, _, ht⟩
    exact ⟨t, ht⟩
def b105 {F : Type} [Field F] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (pslB F) V) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v : V | ∀ u : b18 F, ρ u v = v}
      zero_mem' := fun u => map_zero _
      add_mem' := fun {v₁ v₂} h₁ h₂ u => by change ρ u (v₁ + v₂) = v₁ + v₂; rw [map_add, h₁ u, h₂ u]
      smul_mem' := fun c {v} hv u => by change ρ u (c • v) = c • v; rw [map_smul, hv u] }
  apply_mem_toSubmodule b v hv u := by
    have hconj_mem : b⁻¹ * (u : pslB F) * b ∈ b18 F := by
      simpa using Subgroup.Normal.conj_mem (pslUB_normal F) u.1 u.2 b⁻¹
    let u' : b18 F := ⟨b⁻¹ * (u : pslB F) * b, hconj_mem⟩
    have hcomm : (u : pslB F) * b = b * (u' : pslB F) := by
      change (u : pslB F) * b = b * (b⁻¹ * (u : pslB F) * b)
      group
    change ρ u (ρ b v) = ρ b v
    rw [← Module.End.mul_apply, ← map_mul, hcomm, map_mul, Module.End.mul_apply, hv u']
lemma b72 {F : Type} [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (pslB F) V) [ρ.IsIrreducible] :
    (∃ χ : pslT F →* ℂˣ, Nonempty (ρ.Equiv (b6 χ))) ∨
    (∃ ψ : b18 F →* ℂˣ, ψ ≠ 1 ∧ Nonempty (ρ.Equiv (b4 ψ))) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (b18 F) := Fintype.ofFinite (b18 F)
  rcases eq_bot_or_eq_top (b105 ρ) with hbot | htop
  · right
    have hne_bot : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    have hV_pos : 0 < Module.finrank ℂ V := by
      by_contra h0
      have hsub : Subsingleton V := (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
      apply hne_bot
      apply Subrepresentation.toSubmodule_injective
      ext v
      simp [Subsingleton.elim v 0]
    obtain ⟨S, hS_irred⟩ := b120 (ρ.comp (b18 F).subtype) hV_pos
    have hS1 : Module.finrank ℂ S.toSubmodule = 1 :=
      IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
    obtain ⟨ψ, ⟨eS⟩⟩ := b35 S.toRepresentation hS1
    have hψ_ne : ψ ≠ 1 := by
      intro h1
      have hSpos : 0 < Module.finrank ℂ S.toSubmodule := by omega
      obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hSpos
      have hv_inv : v.1 ∈ b105 ρ := by
        intro u
        have heq := b29 eS u v
        have hact : S.toRepresentation u v = v := by
          apply eS.injective
          change eS (S.toRepresentation u v) = eS v
          rw [heq]
          change (ψ u : ℂ) • eS v = eS v
          have hψu : ψ u = 1 := by rw [h1]; rfl
          rw [hψu]
          simp
        exact congrArg Subtype.val hact
      rw [hbot] at hv_inv
      have hv0 : v.1 ∈ (⊥ : Submodule ℂ V) := hv_inv
      rw [Submodule.mem_bot] at hv0
      exact hv (Subtype.ext hv0)
    have h_hom_pos : 0 < Module.finrank ℂ (IntertwiningMap (b31 ψ) (ρ.comp (b18 F).subtype)) := by
      apply (Module.finrank_pos_iff (R := ℂ)).mpr
      let f : IntertwiningMap (b31 ψ) (ρ.comp (b18 F).subtype) :=
        (b49 S).comp eS.symm.toIntertwiningMap
      refine ⟨⟨f, 0, fun hf => ?_⟩⟩
      have h1 : f 1 = 0 := congrArg (fun T : IntertwiningMap _ _ => T 1) hf
      have hne1 : eS.symm (1 : ℂ) ≠ 0 := by
        intro h0
        exact one_ne_zero (eS.symm.injective (h0.trans (map_zero eS.symm).symm))
      exact hne1 (Subtype.ext h1)
    have h_ind_pos : 0 < Module.finrank ℂ (IntertwiningMap (b4 ψ) ρ) := by
      rw [b4, b103]
      exact h_hom_pos
    have hnt : Nontrivial (IntertwiningMap (b4 ψ) ρ) :=
      (Module.finrank_pos_iff (R := ℂ)).mp h_ind_pos
    obtain ⟨g, hg⟩ := exists_ne (0 : IntertwiningMap (b4 ψ) ρ)
    have := b42 hψ_ne
    exact ⟨ψ, hψ_ne, ⟨(g.ofBijective ((IsIrreducible.bijective_or_eq_zero g).resolve_right hg)).symm⟩⟩
  · left
    have htriv : ∀ (u : b18 F) (v : V), ρ u v = v := by
      intro u v
      have hv : v ∈ b105 ρ := htop.symm ▸ trivial
      exact hv u
    let ρT : Representation ℂ (pslT F) V :=
      { toFun := fun t => ρ ⟨t.1, b13 F t.2⟩
        map_one' := map_one ρ
        map_mul' := fun t₁ t₂ => map_mul ρ ⟨t₁.1, b13 F t₁.2⟩ ⟨t₂.1, b13 F t₂.2⟩ }
    have hfactor : ∀ (b : pslB F) (v : V), ρ b v = ρT (b128 F b) v := by
      intro b v
      let p := (b3 F).symm b
      have hb : b = ((b21 F).symm p.1 : pslB F) * ⟨p.2.1, b13 F p.2.2⟩ :=
        ((b3 F).apply_symm_apply b).symm
      have hp2 : b128 F b = p.2 := rfl
      rw [hp2]
      conv_lhs => rw [hb]
      rw [map_mul, Module.End.mul_apply, htriv]
      rfl
    have hρT_irred : ρT.IsIrreducible := by
      have hne_bot : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
      have hne_botT : (⊥ : Subrepresentation ρT) ≠ ⊤ := by
        intro h
        apply hne_bot
        have h' : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
        exact Subrepresentation.toSubmodule_injective h'
      have : Nontrivial (Subrepresentation ρT) := ⟨⟨⊥, ⊤, hne_botT⟩⟩
      refine { eq_bot_or_eq_top := fun S => ?_ }
      let SB : Subrepresentation ρ :=
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun b v hv => by
            rw [hfactor b v]
            exact S.apply_mem_toSubmodule (b128 F b) hv }
      rcases eq_bot_or_eq_top SB with h | h
      · left
        have h' : S.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
        exact Subrepresentation.toSubmodule_injective h'
      · right
        have h' : S.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule h
        exact Subrepresentation.toSubmodule_injective h'
    have h1 : Module.finrank ℂ V = 1 :=
      IsIrreducible.finrank_eq_one_of_isMulCommutative ρT
    obtain ⟨χ, ⟨eT⟩⟩ := b35 ρT h1
    refine ⟨χ, ⟨Representation.Equiv.mk eT.toLinearEquiv fun b => ?_⟩⟩
    apply LinearMap.ext
    intro v
    change eT (ρ b v) = b6 χ b (eT v)
    rw [hfactor b v]
    exact b29 eT (b128 F b) v
lemma b133 {F : Type} [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) {ψ₀ : b18 F →* ℂˣ} (hψ₀ : ψ₀ ≠ 1)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 → ∃ t : pslT F, b16 t ψ₀ = ψ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (pslB F) V) :
    letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
    letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
    Module.finrank ℂ V =
      (∑ χ : pslT F →* ℂˣ, Module.finrank ℂ (IntertwiningMap (b6 χ) ρ)) +
        Module.finrank ℂ (IntertwiningMap (b4 ψ₀) ρ) * (Fintype.card F - 1) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  let idxInf : (pslT F →* ℂˣ) → Fin (b1 (pslB F)) := fun χ =>
    have := b23 χ
    (b2 (b6 χ)).choose
  have hidxInf : ∀ χ, Nonempty ((b6 χ).Equiv (b0 (pslB F) (idxInf χ)).toRepresentation) :=
    fun χ => by
      have := b23 χ
      exact (b2 (b6 χ)).choose_spec.1
  have := b42 hψ₀
  let idxPsi : Fin (b1 (pslB F)) := (b2 (b4 ψ₀)).choose
  have hidxPsi : Nonempty ((b4 ψ₀).Equiv (b0 (pslB F) idxPsi).toRepresentation) :=
    (b2 (b4 ψ₀)).choose_spec.1
  let f : (pslT F →* ℂˣ) ⊕ Unit → Fin (b1 (pslB F)) :=
    Sum.elim idxInf (fun _ => idxPsi)
  have hf_inj : Function.Injective f := by
    rintro (χ₁ | ⟨⟩) (χ₂ | ⟨⟩) h
    · have e₁ := Classical.choice (hidxInf χ₁)
      have e₂ := Classical.choice (hidxInf χ₂)
      change idxInf χ₁ = idxInf χ₂ at h
      rw [h] at e₁
      exact congrArg Sum.inl ((b102 χ₁ χ₂).mp ⟨e₁.trans e₂.symm⟩)
    · exfalso
      have e₁ := Classical.choice (hidxInf χ₁)
      have e₂ := Classical.choice hidxPsi
      change idxInf χ₁ = idxPsi at h
      rw [h] at e₁
      have h0 := b22 χ₁ hψ₀
      have h1 : Module.finrank ℂ (IntertwiningMap (b6 χ₁) (b4 ψ₀)) = 1 := by
        rw [(b11 (e₁.trans e₂.symm).symm).finrank_eq]
        have := b23 χ₁
        exact IsIrreducible.finrank_intertwiningMap_self _
      omega
    · exfalso
      have e₁ := Classical.choice (hidxInf χ₂)
      have e₂ := Classical.choice hidxPsi
      change idxPsi = idxInf χ₂ at h
      rw [h] at e₂
      have h0 := b22 χ₂ hψ₀
      have h1 : Module.finrank ℂ (IntertwiningMap (b6 χ₂) (b4 ψ₀)) = 1 := by
        rw [(b11 (e₁.trans e₂.symm).symm).finrank_eq]
        have := b23 χ₂
        exact IsIrreducible.finrank_intertwiningMap_self _
      omega
    · rfl
  have hf_surj : Function.Surjective f := by
    intro k
    rcases b72 (b0 (pslB F) k).toRepresentation with
      ⟨χ, ⟨e⟩⟩ | ⟨ψ, hψ, ⟨e⟩⟩
    · refine ⟨Sum.inl χ, ?_⟩
      have := b23 χ
      exact ((b2 (b6 χ)).choose_spec.2 k ⟨e.symm⟩).symm
    · refine ⟨Sum.inr (), ?_⟩
      have eψ : (b4 ψ₀).Equiv (b4 ψ) :=
        Classical.choice ((b63 hψ₀ hψ).mpr (horb ψ hψ))
      exact ((b2 (b4 ψ₀)).choose_spec.2 k ⟨eψ.trans e.symm⟩).symm
  let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [b66 ρ, ← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun χ _ => ?_
    have heqv : eqv (Sum.inl χ) = idxInf χ := rfl
    rw [heqv]
    have e := Classical.choice (hidxInf χ)
    have hmult : mult (pslB F) (idxInf χ) ρ =
        Module.finrank ℂ (IntertwiningMap (b6 χ) ρ) :=
      (b9 e).finrank_eq.symm
    have hdim : Module.finrank ℂ (b0 (pslB F) (idxInf χ)).toSubmodule = 1 := by
      rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    rw [hmult, hdim, mul_one]
  · rw [Fintype.sum_unique]
    have heqv : eqv (Sum.inr PUnit.unit) = idxPsi := rfl
    rw [heqv]
    have e := Classical.choice hidxPsi
    have hmult : mult (pslB F) idxPsi ρ =
        Module.finrank ℂ (IntertwiningMap (b4 ψ₀) ρ) :=
      (b9 e).finrank_eq.symm
    have hdim : Module.finrank ℂ (b0 (pslB F) idxPsi).toSubmodule =
        Fintype.card F - 1 := by
      rw [← e.toLinearEquiv.finrank_eq, b129, b60, if_pos heven]
    rw [hmult, hdim]
lemma b92 {F : Type} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {ψ₁ ψ₂ : b18 F →* ℂˣ} (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hdisj : ∀ t : pslT F, b16 t ψ₁ ≠ ψ₂)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
      (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ))
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (pslB F) V) :
    letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
    letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
    Module.finrank ℂ V =
      (∑ χ : pslT F →* ℂˣ, Module.finrank ℂ (IntertwiningMap (b6 χ) ρ)) +
        (Module.finrank ℂ (IntertwiningMap (b4 ψ₁) ρ) +
          Module.finrank ℂ (IntertwiningMap (b4 ψ₂) ρ)) * ((Fintype.card F - 1) / 2) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  have hnot_even : ¬ Even (Fintype.card F) := Nat.not_even_iff_odd.mpr hodd
  let idxInf : (pslT F →* ℂˣ) → Fin (b1 (pslB F)) := fun χ =>
    have := b23 χ
    (b2 (b6 χ)).choose
  have hidxInf : ∀ χ, Nonempty ((b6 χ).Equiv (b0 (pslB F) (idxInf χ)).toRepresentation) :=
    fun χ => by
      have := b23 χ
      exact (b2 (b6 χ)).choose_spec.1
  have := b42 hψ₁
  have := b42 hψ₂
  let idxPsi₁ : Fin (b1 (pslB F)) := (b2 (b4 ψ₁)).choose
  have hidxPsi₁ : Nonempty ((b4 ψ₁).Equiv (b0 (pslB F) idxPsi₁).toRepresentation) :=
    (b2 (b4 ψ₁)).choose_spec.1
  let idxPsi₂ : Fin (b1 (pslB F)) := (b2 (b4 ψ₂)).choose
  have hidxPsi₂ : Nonempty ((b4 ψ₂).Equiv (b0 (pslB F) idxPsi₂).toRepresentation) :=
    (b2 (b4 ψ₂)).choose_spec.1
  let f : (pslT F →* ℂˣ) ⊕ Bool → Fin (b1 (pslB F)) :=
    Sum.elim idxInf (fun b => if b then idxPsi₂ else idxPsi₁)
  have hnot_iso_inf : ∀ (χ : pslT F →* ℂˣ) {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1),
      IsEmpty ((b6 χ).Equiv (b4 ψ)) := by
    intro χ ψ hψ
    refine ⟨fun e => ?_⟩
    have h0 := b22 χ hψ
    have h1 : Module.finrank ℂ (IntertwiningMap (b6 χ) (b4 ψ)) = 1 := by
      rw [(b11 e.symm).finrank_eq]
      have := b23 χ
      exact IsIrreducible.finrank_intertwiningMap_self _
    omega
  have hf_inj : Function.Injective f := by
    rintro (χ₁ | b₁) (χ₂ | b₂) h
    · have e₁ := Classical.choice (hidxInf χ₁)
      have e₂ := Classical.choice (hidxInf χ₂)
      change idxInf χ₁ = idxInf χ₂ at h
      rw [h] at e₁
      exact congrArg Sum.inl ((b102 χ₁ χ₂).mp ⟨e₁.trans e₂.symm⟩)
    · exfalso
      cases b₂
      · have e₁ := Classical.choice (hidxInf χ₁)
        have e₂ := Classical.choice hidxPsi₁
        change idxInf χ₁ = idxPsi₁ at h
        rw [h] at e₁
        exact (hnot_iso_inf χ₁ hψ₁).false (e₁.trans e₂.symm)
      · have e₁ := Classical.choice (hidxInf χ₁)
        have e₂ := Classical.choice hidxPsi₂
        change idxInf χ₁ = idxPsi₂ at h
        rw [h] at e₁
        exact (hnot_iso_inf χ₁ hψ₂).false (e₁.trans e₂.symm)
    · exfalso
      cases b₁
      · have e₁ := Classical.choice (hidxInf χ₂)
        have e₂ := Classical.choice hidxPsi₁
        change idxPsi₁ = idxInf χ₂ at h
        rw [h] at e₂
        exact (hnot_iso_inf χ₂ hψ₁).false (e₁.trans e₂.symm)
      · have e₁ := Classical.choice (hidxInf χ₂)
        have e₂ := Classical.choice hidxPsi₂
        change idxPsi₂ = idxInf χ₂ at h
        rw [h] at e₂
        exact (hnot_iso_inf χ₂ hψ₂).false (e₁.trans e₂.symm)
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have e₁ := Classical.choice hidxPsi₁
        have e₂ := Classical.choice hidxPsi₂
        change idxPsi₁ = idxPsi₂ at h
        rw [h] at e₁
        obtain ⟨t, ht⟩ := (b63 hψ₁ hψ₂).mp ⟨e₁.trans e₂.symm⟩
        exact hdisj t ht
      · exfalso
        have e₁ := Classical.choice hidxPsi₁
        have e₂ := Classical.choice hidxPsi₂
        change idxPsi₂ = idxPsi₁ at h
        rw [h] at e₂
        obtain ⟨t, ht⟩ := (b63 hψ₁ hψ₂).mp ⟨e₁.trans e₂.symm⟩
        exact hdisj t ht
      · rfl
  have hf_surj : Function.Surjective f := by
    intro k
    rcases b72 (b0 (pslB F) k).toRepresentation with
      ⟨χ, ⟨e⟩⟩ | ⟨ψ, hψ, ⟨e⟩⟩
    · refine ⟨Sum.inl χ, ?_⟩
      have := b23 χ
      exact ((b2 (b6 χ)).choose_spec.2 k ⟨e.symm⟩).symm
    · rcases horb ψ hψ with h1 | h2
      · refine ⟨Sum.inr false, ?_⟩
        have eψ : (b4 ψ₁).Equiv (b4 ψ) :=
          Classical.choice ((b63 hψ₁ hψ).mpr h1)
        exact ((b2 (b4 ψ₁)).choose_spec.2 k ⟨eψ.trans e.symm⟩).symm
      · refine ⟨Sum.inr true, ?_⟩
        have eψ : (b4 ψ₂).Equiv (b4 ψ) :=
          Classical.choice ((b63 hψ₂ hψ).mpr h2)
        exact ((b2 (b4 ψ₂)).choose_spec.2 k ⟨eψ.trans e.symm⟩).symm
  let eqv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  rw [b66 ρ, ← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_sum_type,
    Fintype.sum_bool, add_comm (mult (pslB F) (eqv (Sum.inr true)) ρ * _)]
  congr 1
  · refine Finset.sum_congr rfl fun χ _ => ?_
    have heqv : eqv (Sum.inl χ) = idxInf χ := rfl
    rw [heqv]
    have e := Classical.choice (hidxInf χ)
    have hmult : mult (pslB F) (idxInf χ) ρ =
        Module.finrank ℂ (IntertwiningMap (b6 χ) ρ) :=
      (b9 e).finrank_eq.symm
    have hdim : Module.finrank ℂ (b0 (pslB F) (idxInf χ)).toSubmodule = 1 := by
      rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
    rw [hmult, hdim, mul_one]
  · have heqv₁ : eqv (Sum.inr false) = idxPsi₁ := rfl
    have heqv₂ : eqv (Sum.inr true) = idxPsi₂ := rfl
    rw [heqv₁, heqv₂]
    have e₁ := Classical.choice hidxPsi₁
    have e₂ := Classical.choice hidxPsi₂
    have hmult₁ : mult (pslB F) idxPsi₁ ρ =
        Module.finrank ℂ (IntertwiningMap (b4 ψ₁) ρ) :=
      (b9 e₁).finrank_eq.symm
    have hmult₂ : mult (pslB F) idxPsi₂ ρ =
        Module.finrank ℂ (IntertwiningMap (b4 ψ₂) ρ) :=
      (b9 e₂).finrank_eq.symm
    have hdim₁ : Module.finrank ℂ (b0 (pslB F) idxPsi₁).toSubmodule =
        (Fintype.card F - 1) / 2 := by
      rw [← e₁.toLinearEquiv.finrank_eq, b129, b60, if_neg hnot_even]
    have hdim₂ : Module.finrank ℂ (b0 (pslB F) idxPsi₂).toSubmodule =
        (Fintype.card F - 1) / 2 := by
      rw [← e₂.toLinearEquiv.finrank_eq, b129, b60, if_neg hnot_even]
    rw [hmult₁, hmult₂, hdim₁, hdim₂, add_mul]
end BorelIrreps
section PrincipalSeries
def b138 (F : Type) [Field F] : Representation ℂ (PSL2 F) ℂ :=
  b31 (1 : PSL2 F →* ℂˣ)
lemma b111 (F : Type) [Field F] : (b138 F).IsIrreducible :=
  b36 1
lemma b136 (F : Type) [Field F] :
    (b138 F).comp (pslB F).subtype = b6 (1 : pslT F →* ℂˣ) := by
  apply MonoidHom.ext; intro b
  apply LinearMap.ext; intro v
  rfl
open Classical in
lemma b57 {F : Type} [Field F] [Fintype F]
    (χ : pslT F →* ℂˣ) :
    Module.finrank ℂ (IntertwiningMap (b138 F) (b8 (pslB F) (b6 χ))) =
      if χ = 1 then 1 else 0 := by
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  rw [b10, b136, b77]
  by_cases h : χ = 1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]
lemma b82 {F : Type} [Field F] [Fintype F]
    {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    Module.finrank ℂ (IntertwiningMap (b138 F) (b8 (pslB F) (b4 ψ))) = 0 := by
  classical
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  rw [b10, b136, b22 1 hψ]
lemma b109 {F : Type} [Field F] [Fintype F] (χ : pslT F →* ℂˣ) :
    Module.finrank ℂ (b27 (pslB F) (b6 χ)) = Fintype.card F + 1 := by
  classical
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  rw [b143, b193, Module.finrank_self, mul_one]
lemma b122 {F : Type} [Field F] [Fintype F] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (PSL2 F) V) [ρ.IsIrreducible]
    (hno : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
      Module.finrank ℂ (IntertwiningMap (b4 ψ) (ρ.comp (pslB F).subtype)) = 0) :
    Nonempty (ρ.Equiv (b138 F)) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  have hU_triv : ∀ u : pslU F, ρ u = 1 := by
    obtain ⟨m, S, hS, ⟨e⟩⟩ := b91 (Module.finrank ℂ V) (ρ.comp (pslB F).subtype) rfl
    have hS_triv : ∀ (i : Fin m) (u : b18 F) (x : (S i).toSubmodule),
        (S i).toRepresentation u x = x := by
      intro i u x
      have := hS i
      rcases b72 (S i).toRepresentation with ⟨χ, ⟨ei⟩⟩ | ⟨ψ, hψ, ⟨ei⟩⟩
      · apply ei.injective
        change ei ((S i).toRepresentation u x) = ei x
        rw [b29 ei]
        change (χ (b128 F u.1) : ℂ) • ei x = ei x
        have hu : b128 F u.1 = 1 := b194 (b21 F u)
        rw [hu, map_one]
        simp
      · exfalso
        have hpos : 0 < Module.finrank ℂ (IntertwiningMap (b4 ψ) (ρ.comp (pslB F).subtype)) := by
          rw [(b11 e).finrank_eq, b47]
          have hi : 0 < Module.finrank ℂ (IntertwiningMap (b4 ψ) (S i).toRepresentation) := by
            rw [(b11 ei).finrank_eq]
            have := b42 hψ
            rw [IsIrreducible.finrank_intertwiningMap_self]
            norm_num
          exact lt_of_lt_of_le hi
            (Finset.single_le_sum (f := fun j => Module.finrank ℂ
              (IntertwiningMap (b4 ψ) (S j).toRepresentation))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        have h0 := hno ψ hψ
        omega
    intro u
    let uB : b18 F := (b21 F).symm u
    apply LinearMap.ext
    intro v
    change ρ u v = v
    have hact : (ρ.comp (pslB F).subtype) uB.1 v = v := by
      apply e.injective
      change e ((ρ.comp (pslB F).subtype) uB.1 v) = e v
      rw [b29 e]
      funext i
      exact hS_triv i uB (e v i)
    exact hact
  have hG_triv : ∀ g : PSL2 F, ρ g = 1 := b119 ρ hU_triv
  have hV_pos : 0 < Module.finrank ℂ V := by
    by_contra h0
    have hsub : Subsingleton V := (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
    have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    apply hne
    apply Subrepresentation.toSubmodule_injective
    ext v
    simp [Subsingleton.elim v 0]
  obtain ⟨v₀, hv₀⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hV_pos
  let S0 : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ {v₀}
      apply_mem_toSubmodule := fun g v hv => by
        rw [hG_triv g]
        exact hv }
  have hS0_ne : S0 ≠ ⊥ := by
    intro h
    have hmem : v₀ ∈ S0.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
    have hbot : S0.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv₀ hmem
  have hS0_top : S0 = ⊤ := (eq_bot_or_eq_top S0).resolve_left hS0_ne
  have htop_span : Submodule.span ℂ ({v₀} : Set V) = ⊤ :=
    congrArg Subrepresentation.toSubmodule hS0_top
  have hdim1 : Module.finrank ℂ V = 1 := by
    have h1 : Module.finrank ℂ (Submodule.span ℂ ({v₀} : Set V)) = 1 :=
      finrank_span_singleton hv₀
    rw [htop_span, finrank_top] at h1
    exact h1
  obtain ⟨η, ⟨eη⟩⟩ := b35 ρ hdim1
  have hη1 : η = 1 := by
    ext g
    have heq := b29 eη g v₀
    rw [hG_triv g] at heq
    change eη v₀ = (η g : ℂ) • eη v₀ at heq
    have hne0 : eη v₀ ≠ 0 := fun h0 => hv₀ (eη.injective (h0.trans (map_zero eη).symm))
    have hval : (η g : ℂ) = 1 := by
      apply mul_right_cancel₀ hne0
      simpa [smul_eq_mul] using heq.symm
    exact hval
  rw [hη1] at eη
  exact ⟨eη⟩
noncomputable def b44 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    Fin (b1 (PSL2 F)) :=
  have := b111 F
  (b2 (b138 F)).choose
lemma b142 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    Nonempty ((b138 F).Equiv (b0 (PSL2 F) (b44 F)).toRepresentation) := by
  have := b111 F
  exact (b2 (b138 F)).choose_spec.1
lemma b100 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    Module.finrank ℂ (b0 (PSL2 F) (b44 F)).toSubmodule = 1 := by
  have e := Classical.choice (b142 F)
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
open Classical in
lemma b68 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (χ : pslT F →* ℂˣ) :
    mult (PSL2 F) (b44 F) (b8 (pslB F) (b6 χ)) = if χ = 1 then 1 else 0 := by
  have e := Classical.choice (b142 F)
  rw [mult, (b9 e.symm).finrank_eq, b57]
  by_cases h : χ = 1 <;> simp [h]
lemma b26 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    {ψ : b18 F →* ℂˣ} (hψ : ψ ≠ 1) :
    mult (PSL2 F) (b44 F) (b8 (pslB F) (b4 ψ)) = 0 := by
  have e := Classical.choice (b142 F)
  rw [mult, (b9 e.symm).finrank_eq, b82 hψ]
lemma b28 {F : Type} [Field F] [Fintype F] [Fintype (PSL2 F)]
    (k : Fin (b1 (PSL2 F))) (χ : pslT F →* ℂˣ) :
    mult (PSL2 F) k (b8 (pslB F) (b6 χ)) =
      Module.finrank ℂ
        (IntertwiningMap (b6 χ) ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  rw [mult, b10, b25]
lemma b14 {F : Type} [Field F] [Fintype F] [Fintype (PSL2 F)]
    (k : Fin (b1 (PSL2 F))) (ψ : b18 F →* ℂˣ) :
    mult (PSL2 F) k (b8 (pslB F) (b4 ψ)) =
      Module.finrank ℂ
        (IntertwiningMap (b4 ψ) ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)) := by
  classical
  let _ : Fintype (pslB F) := Fintype.ofFinite (pslB F)
  rw [mult, b10, b25]
lemma b90 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    ∃ kSt : Fin (b1 (PSL2 F)), kSt ≠ b44 F ∧
      (∀ k, mult (PSL2 F) k (b8 (pslB F) (b6 1)) =
        (if k = b44 F then 1 else 0) + (if k = kSt then 1 else 0)) ∧
      Module.finrank ℂ (b0 (PSL2 F) kSt).toSubmodule = Fintype.card F ∧
      (∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
        mult (PSL2 F) kSt (b8 (pslB F) (b4 ψ)) = 1) := by
  have h2 : Module.finrank ℂ
      (IntertwiningMap (b8 (pslB F) (b6 (1 : pslT F →* ℂˣ)))
        (b8 (pslB F) (b6 1))) = 2 := by
    rw [b24]
    have h11 : (1 : pslT F →* ℂˣ) = (1 : pslT F →* ℂˣ)⁻¹ := by ext t; simp
    rw [if_pos rfl, if_pos h11]
  obtain ⟨k₁, k₂, hne, hsplit⟩ := b96 _ h2
  have htriv1 : mult (PSL2 F) (b44 F) (b8 (pslB F) (b6 1)) = 1 := by
    rw [b68]
    simp
  have hmem : b44 F = k₁ ∨ b44 F = k₂ := by
    have h := hsplit (b44 F)
    rw [htriv1] at h
    by_contra hno
    push Not at hno
    simp [hno.1, hno.2] at h
  obtain ⟨kSt, hkSt_ne, hkSt_split⟩ :
      ∃ kSt : Fin (b1 (PSL2 F)), kSt ≠ b44 F ∧
        ∀ k, mult (PSL2 F) k (b8 (pslB F) (b6 1)) =
          (if k = b44 F then 1 else 0) + (if k = kSt then 1 else 0) := by
    rcases hmem with h1 | h2'
    · refine ⟨k₂, h1 ▸ hne.symm, fun k => ?_⟩
      rw [hsplit k, h1]
    · refine ⟨k₁, h2' ▸ hne, fun k => ?_⟩
      rw [hsplit k, h2', add_comm]
  have hdim : Module.finrank ℂ (b0 (PSL2 F) kSt).toSubmodule = Fintype.card F := by
    have hsum := b66 (b8 (pslB F) (b6 (1 : pslT F →* ℂˣ)))
    rw [b109] at hsum
    simp only [hkSt_split, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b100] at hsum
    omega
  have hpsi : ∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
      mult (PSL2 F) kSt (b8 (pslB F) (b4 ψ)) = 1 := by
    intro ψ hψ
    have h1 := b30 (1 : pslT F →* ℂˣ) hψ
    rw [b5 (W := b27 (pslB F) (b4 ψ))] at h1
    simp only [hkSt_split, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, b26 F hψ, zero_add] at h1
    exact h1
  exact ⟨kSt, hkSt_ne, hkSt_split, hdim, hpsi⟩
theorem psl2_hasDegree_q (F : Type) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (Fintype.card F) := by
  have _ := hq
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  obtain ⟨kSt, _, _, hdim, _⟩ := b90 F
  rw [← hdim]
  exact b15 (b0 (PSL2 F) kSt).toRepresentation
lemma b45 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (χ : pslT F →* ℂˣ) (hχ : χ ≠ χ⁻¹) :
    (b8 (pslB F) (b6 χ)).IsIrreducible ∧
      ∃ kχ : Fin (b1 (PSL2 F)),
        Nonempty ((b8 (pslB F) (b6 χ)).Equiv (b0 (PSL2 F) kχ).toRepresentation) ∧
        Module.finrank ℂ (b0 (PSL2 F) kχ).toSubmodule = Fintype.card F + 1 ∧
        (∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
          mult (PSL2 F) kχ (b8 (pslB F) (b4 ψ)) = 1) := by
  have hirred : (b8 (pslB F) (b6 χ)).IsIrreducible := by
    rw [b65, b24]
    simp [hχ]
  obtain ⟨kχ, ⟨e⟩, _⟩ := b2 (b8 (pslB F) (b6 χ))
  have hdim : Module.finrank ℂ (b0 (PSL2 F) kχ).toSubmodule = Fintype.card F + 1 := by
    rw [← e.toLinearEquiv.finrank_eq, b109]
  have hpsi : ∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
      mult (PSL2 F) kχ (b8 (pslB F) (b4 ψ)) = 1 := by
    intro ψ hψ
    rw [mult, (b9 e.symm).finrank_eq,
      b30 χ hψ]
  exact ⟨hirred, kχ, ⟨e⟩, hdim, hpsi⟩
lemma b61 (F : Type) [Field F] [Fintype F] :
    Even (Nat.card (pslT F)) ↔ Fintype.card F % 4 = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [b60]
  split_ifs with heven
  · obtain ⟨m, hm⟩ := heven
    constructor
    · rintro ⟨r, hr⟩; omega
    · intro hmod; omega
  · have hodd : Odd (Fintype.card F) := Nat.not_even_iff_odd.mp heven
    obtain ⟨m, hm⟩ := hodd
    have hdiv : (Fintype.card F - 1) / 2 = m := by omega
    rw [hdiv]
    constructor
    · rintro ⟨r, hr⟩; omega
    · intro hmod; exact ⟨m / 2, by omega⟩
lemma b88 (F : Type) [Field F] [Fintype F]
    (h3 : 3 ≤ Nat.card (pslT F)) :
    ∃ χ : pslT F →* ℂˣ, χ ≠ χ⁻¹ := by
  classical
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  have hcard : Fintype.card (pslT F →* ℂˣ) = Nat.card (pslT F) := by
    rw [← Nat.card_eq_fintype_card, b38, ← Nat.card_eq_fintype_card]
  have hself := b39 (pslT F)
  have hle : (Finset.univ.filter (fun χ : pslT F →* ℂˣ => χ = χ⁻¹)).card ≤ 2 := by
    rw [hself]
    split_ifs <;> omega
  have hlt : (Finset.univ.filter (fun χ : pslT F →* ℂˣ => χ = χ⁻¹)).card <
      (Finset.univ : Finset (pslT F →* ℂˣ)).card := by
    rw [Finset.card_univ, hcard]; omega
  obtain ⟨χ, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨χ, fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
theorem psl2_hasDegree_q_add_one (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ({4, 7, 8} : Finset ℕ)) :
    HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (Fintype.card F + 1) := by
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  have h3 : 3 ≤ Nat.card (pslT F) := by
    rw [b60]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h4 | h7 | h8
    · rw [h4]; norm_num
    · rw [h7]; norm_num
    · rw [h8]; norm_num
  obtain ⟨χ, hχ⟩ := b88 F h3
  obtain ⟨_, kχ, _, hdim, _⟩ := b45 F χ hχ
  rw [← hdim]
  exact b15 (b0 (PSL2 F) kχ).toRepresentation
lemma b37 (F : Type) [Field F] [Fintype F]
    {χ₀ : pslT F →* ℂˣ} (hχ₀_ne : χ₀ ≠ 1) (hχ₀_inv : χ₀ = χ₀⁻¹) :
    Even (Nat.card (pslT F)) := by
  classical
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  have hself := b39 (pslT F)
  have hsub : ({1, χ₀} : Finset (pslT F →* ℂˣ)) ⊆
      Finset.univ.filter (fun χ : pslT F →* ℂˣ => χ = χ⁻¹) := by
    intro χ hχ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hχ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hχ with rfl | rfl
    · ext t; simp
    · exact hχ₀_inv
  have h2 : 2 ≤ (Finset.univ.filter (fun χ : pslT F →* ℂˣ => χ = χ⁻¹)).card := by
    calc
      2 = ({1, χ₀} : Finset (pslT F →* ℂˣ)).card := (Finset.card_pair hχ₀_ne.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  rw [hself] at h2
  rw [Nat.card_eq_fintype_card]
  by_contra hne
  rw [if_neg hne] at h2
  omega
lemma b80 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    {χ₀ : pslT F →* ℂˣ} (hχ₀_ne : χ₀ ≠ 1) (hχ₀_inv : χ₀ = χ₀⁻¹)
    {ψ₁ ψ₂ : b18 F →* ℂˣ} (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hdisj : ∀ t : pslT F, b16 t ψ₁ ≠ ψ₂)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
      (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ)) :
    ∃ k₁ k₂ : Fin (b1 (PSL2 F)), k₁ ≠ k₂ ∧
      (∀ k, mult (PSL2 F) k (b8 (pslB F) (b6 χ₀)) =
        (if k = k₁ then 1 else 0) + (if k = k₂ then 1 else 0)) ∧
      Module.finrank ℂ (b0 (PSL2 F) k₁).toSubmodule = (Fintype.card F + 1) / 2 ∧
      Module.finrank ℂ (b0 (PSL2 F) k₂).toSubmodule = (Fintype.card F + 1) / 2 ∧
      mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₁)) = 1 ∧
      mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₂)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₂)) = 1 ∧
      mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₂)) = 1 ∧
      mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₂)) = 1 := by
  classical
  have hmod4 : Fintype.card F % 4 = 1 :=
    (b61 F).mp (b37 F hχ₀_ne hχ₀_inv)
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  have h2 : Module.finrank ℂ
      (IntertwiningMap (b8 (pslB F) (b6 χ₀)) (b8 (pslB F) (b6 χ₀))) = 2 := by
    rw [b24, if_pos rfl, if_pos hχ₀_inv]
  obtain ⟨k₁, k₂, hne, hsplit⟩ := b96 _ h2
  have hsum_psi : ∀ {ψ : b18 F →* ℂˣ}, ψ ≠ 1 →
      mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ)) = 1 := by
    intro ψ hψ
    have h1 := b30 χ₀ hψ
    rw [b5 (W := b27 (pslB F) (b4 ψ))] at h1
    simp only [hsplit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  have hpsi1 := hsum_psi hψ₁
  have hpsi2 := hsum_psi hψ₂
  have hnot_triv : ∀ i ∈ ({k₁, k₂} : Finset (Fin (b1 (PSL2 F)))),
      ¬ Nonempty ((b0 (PSL2 F) i).toRepresentation.Equiv (b138 F)) := by
    intro i hi ⟨e⟩
    have hm1 : mult (PSL2 F) i (b8 (pslB F) (b6 χ₀)) = 1 := by
      rw [hsplit i]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hne]
      · simp [hne.symm]
    have hm0 : mult (PSL2 F) i (b8 (pslB F) (b6 χ₀)) = 0 := by
      rw [mult, (b9 e).finrank_eq,
        b57, if_neg hχ₀_ne]
    omega
  have hge1 : ∀ i ∈ ({k₁, k₂} : Finset (Fin (b1 (PSL2 F)))),
      1 ≤ mult (PSL2 F) i (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) i (b8 (pslB F) (b4 ψ₂)) := by
    intro i hi
    by_contra h0
    have ha0 : mult (PSL2 F) i (b8 (pslB F) (b4 ψ₁)) = 0 := by omega
    have hb0 : mult (PSL2 F) i (b8 (pslB F) (b4 ψ₂)) = 0 := by omega
    apply hnot_triv i hi
    apply b122
    intro ψ hψ
    rcases horb ψ hψ with h1 | h2'
    · have eψ : (b4 ψ₁).Equiv (b4 ψ) :=
        Classical.choice ((b63 hψ₁ hψ).mpr h1)
      rw [← (b9 eψ).finrank_eq, ← b14]
      exact ha0
    · have eψ : (b4 ψ₂).Equiv (b4 ψ) :=
        Classical.choice ((b63 hψ₂ hψ).mpr h2')
      rw [← (b9 eψ).finrank_eq, ← b14]
      exact hb0
  have h1_ge := hge1 k₁ (by simp)
  have h2_ge := hge1 k₂ (by simp)
  have hab1 : mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₁)) +
      mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₂)) = 1 := by omega
  have hab2 : mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₁)) +
      mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₂)) = 1 := by omega
  have hsum_inf : ∀ i ∈ ({k₁, k₂} : Finset (Fin (b1 (PSL2 F)))),
      letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
      letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
      (∑ η : pslT F →* ℂˣ,
        Module.finrank ℂ
          (IntertwiningMap (b6 η) ((b0 (PSL2 F) i).toRepresentation.comp (pslB F).subtype))) = 1 := by
    intro i hi
    let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
    let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
    have hη_zero : ∀ η : pslT F →* ℂˣ, η ≠ χ₀ →
        mult (PSL2 F) i (b8 (pslB F) (b6 η)) = 0 := by
      intro η hη
      have h0 : Module.finrank ℂ
          (IntertwiningMap (b8 (pslB F) (b6 χ₀)) (b8 (pslB F) (b6 η))) = 0 := by
        rw [b24]
        have hne1 : χ₀ ≠ η := hη.symm
        have hne2 : χ₀ ≠ η⁻¹ := by
          intro h
          apply hη
          ext t
          have ht := congrArg (fun f : pslT F →* ℂˣ => (f t : ℂ)) (hχ₀_inv.symm.trans h)
          change (η t : ℂ) = (χ₀ t : ℂ)
          have h1 := congrArg (fun f : pslT F →* ℂˣ => (f t : ℂ)) h
          have h2 := congrArg (fun f : pslT F →* ℂˣ => (f t : ℂ)) hχ₀_inv
          simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at h1 h2
          rw [h2, h1, inv_inv]
        simp [hne1, hne2]
      rw [b5] at h0
      simp only [hsplit, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> omega
    rw [Finset.sum_eq_single χ₀]
    · rw [← b28, hsplit i]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [hne]
      · simp [hne.symm]
    · intro η _ hη
      rw [← b28]
      exact hη_zero η hη
    · intro hmem; exact absurd (Finset.mem_univ χ₀) hmem
  have hdim1 : Module.finrank ℂ (b0 (PSL2 F) k₁).toSubmodule = (Fintype.card F + 1) / 2 := by
    have h := b92 hodd hψ₁ hψ₂ hdisj horb
      ((b0 (PSL2 F) k₁).toRepresentation.comp (pslB F).subtype)
    rw [hsum_inf k₁ (by simp), ← b14, ← b14, hab1] at h
    omega
  have hdim2 : Module.finrank ℂ (b0 (PSL2 F) k₂).toSubmodule = (Fintype.card F + 1) / 2 := by
    have h := b92 hodd hψ₁ hψ₂ hdisj horb
      ((b0 (PSL2 F) k₂).toRepresentation.comp (pslB F).subtype)
    rw [hsum_inf k₂ (by simp), ← b14, ← b14, hab2] at h
    omega
  exact ⟨k₁, k₂, hne, hsplit, hdim1, hdim2, hpsi1, hpsi2, hab1, hab2⟩
theorem psl2_hasDegree_half_q_add_one (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ({5, 9, 17} : Finset ℕ)) :
    HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ((Fintype.card F + 1) / 2) := by
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  have hmod4 : Fintype.card F % 4 = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h <;> omega
  have hevenT : Even (Fintype.card (pslT F)) := by
    rw [← Nat.card_eq_fintype_card]
    exact (b61 F).mpr hmod4
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  obtain ⟨χ₀, hχ₀_ne, hχ₀_inv⟩ := b40 (pslT F) hevenT
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb⟩ := b62 F hodd
  obtain ⟨k₁, _, _, _, hdim1, _⟩ :=
    b80 F hχ₀_ne hχ₀_inv hψ₁ hψ₂ hdisj horb
  rw [← hdim1]
  exact b15 (b0 (PSL2 F) k₁).toRepresentation
theorem psl2_degree_dichotomy (F : Type) [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) (d : ℕ)
    (hd : HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) d) :
    let q := Fintype.card F
    d = 1 ∨ d = q ∨ d = q + 1 ∨
      (q % 4 = 1 ∧ d = (q + 1) / 2) ∨
      (Even q ∧ (q - 1) ∣ d) ∨
      (Odd q ∧ ((q - 1) / 2) ∣ d) := by
  have _ := hq
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  obtain ⟨ρ, hρ_irred⟩ := b123 hd
  obtain ⟨k, ⟨ek⟩, _⟩ := b2 ρ
  have hd_eq : d = Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule := by
    rw [← ek.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp
  by_cases hnc : ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ))
  · obtain ⟨χ, hχ_pos⟩ := hnc
    by_cases h1 : χ = 1
    · subst h1
      obtain ⟨kSt, _, hsplit, hdimSt, _⟩ := b90 F
      have hk := hsplit k
      by_cases hkt : k = b44 F
      · left; rw [hd_eq, hkt, b100]
      · by_cases hks : k = kSt
        · right; left; rw [hd_eq, hks, hdimSt]
        · exfalso; simp [hkt, hks] at hk; omega
    · by_cases hinv : χ = χ⁻¹
      · right; right; right; left
        have hmod4 : Fintype.card F % 4 = 1 :=
          (b61 F).mp (b37 F h1 hinv)
        have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
        obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb⟩ := b62 F hodd
        obtain ⟨k₁, k₂, _, hsplit, hdim1, hdim2, _⟩ :=
          b80 F h1 hinv hψ₁ hψ₂ hdisj horb
        have hk := hsplit k
        refine ⟨hmod4, ?_⟩
        by_cases hk1 : k = k₁
        · rw [hd_eq, hk1, hdim1]
        · by_cases hk2 : k = k₂
          · rw [hd_eq, hk2, hdim2]
          · exfalso; simp [hk1, hk2] at hk; omega
      · right; right; left
        obtain ⟨hI_irred, kχ, ⟨eχ⟩, hdimχ, _⟩ := b45 F χ hinv
        have hm : mult (PSL2 F) k (b8 (pslB F) (b6 χ)) = if k = kχ then 1 else 0 :=
          b58 eχ k
        by_cases hkk : k = kχ
        · rw [hd_eq, hkk, hdimχ]
        · exfalso; simp [hkk] at hm; omega
  · push Not at hnc
    have hzero : ∀ χ : pslT F →* ℂˣ,
        Module.finrank ℂ
          (IntertwiningMap (b6 χ)
            ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)) = 0 := by
      intro χ
      rw [← b28]
      exact Nat.eq_zero_of_le_zero (hnc χ)
    rcases Nat.even_or_odd (Fintype.card F) with heven | hodd
    · right; right; right; right; left
      obtain ⟨ψ₀, hψ₀, horb⟩ := b130 F heven
      have h := b133 heven hψ₀ horb
        ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)
      have hsum0 :
          (letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
           letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
           ∑ χ : pslT F →* ℂˣ,
             Module.finrank ℂ
               (IntertwiningMap (b6 χ)
                 ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype))) = 0 := by
        exact Finset.sum_eq_zero fun χ _ => hzero χ
      rw [hsum0, zero_add] at h
      refine ⟨heven, ?_⟩
      rw [hd_eq, h]
      exact dvd_mul_left _ _
    · right; right; right; right; right
      obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb⟩ := b62 F hodd
      have h := b92 hodd hψ₁ hψ₂ hdisj horb
        ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)
      have hsum0 :
          (letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
           letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
           ∑ χ : pslT F →* ℂˣ,
             Module.finrank ℂ
               (IntertwiningMap (b6 χ)
                 ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype))) = 0 := by
        exact Finset.sum_eq_zero fun χ _ => hzero χ
      rw [hsum0, zero_add] at h
      refine ⟨hodd, ?_⟩
      rw [hd_eq, h]
      exact dvd_mul_left _ _
end PrincipalSeries
section CuspidalExistence
lemma b125 {F : Type} [Field F] (P A : SL2 F) :
    Matrix.trace (P * A * P⁻¹ : SL2 F).1 = Matrix.trace A.1 := by
  have h : ((P * A * P⁻¹ : SL2 F) : Matrix (Fin 2) (Fin 2) F) = P.1 * A.1 * (P⁻¹ : SL2 F).1 := rfl
  rw [h, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hinv : ((P⁻¹ : SL2 F) : Matrix (Fin 2) (Fin 2) F) * P.1 = 1 := by
    change ((P⁻¹ * P : SL2 F) : Matrix (Fin 2) (Fin 2) F) = 1
    rw [inv_mul_cancel]
    rfl
  rw [hinv, Matrix.one_mul]
lemma b175 {F : Type} [Field F] (A : SL2 F) :
    ((A * b76 F : SL2 F) : Matrix (Fin 2) (Fin 2) F) = -A.1 := by
  change A.1 * mat2 (-1) 0 0 (-1) = -A.1
  rw [b70 A.1, b59]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2] <;> rfl
lemma b156 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (heven : Even (Fintype.card F)) :
    Fintype.card F + 1 ≤ b1 (PSL2 F) := by
  have hneg1 : (-1 : F) = 1 := (b32 F).mp heven
  have hpsl_inj : Function.Injective (b43 (F := F)) := by
    rw [injective_iff_map_eq_one]
    intro A hA
    have hmem : A ∈ Subgroup.center (SL2 F) := (QuotientGroup.eq_one_iff _).mp hA
    rcases b56.mp hmem with rfl | rfl
    · rfl
    · exact (b95 F).mpr hneg1
  let M : F → SL2 F := fun t => ⟨mat2 0 1 1 t, by rw [b69]; simp [hneg1]⟩
  let f : Option F → PSL2 F
    | none => 1
    | some t => b43 (M t)
  have hf_nc : ∀ a b : Option F, IsConj (f a) (f b) → a = b := by
    intro a b h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    obtain ⟨P, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some t =>
        exfalso
        have h1 : b43 (P * 1 * P⁻¹) = b43 (M t) := by
          simpa [f] using hg
        have heq : (1 : SL2 F) = M t := by
          have := hpsl_inj h1
          simpa using this
        have h00 := congrArg (fun X : SL2 F => X.1 0 0) heq
        exact one_ne_zero h00
    | some t₁ =>
      cases b with
      | none =>
        exfalso
        have h1 : b43 (P * M t₁ * P⁻¹) = b43 1 := by
          simpa [f] using hg
        have heq : P * M t₁ * P⁻¹ = 1 := hpsl_inj h1
        have hM1 : M t₁ = 1 := by
          calc
            M t₁ = P⁻¹ * (P * M t₁ * P⁻¹) * P := by group
            _ = P⁻¹ * 1 * P := by rw [heq]
            _ = 1 := by group
        have h00 := congrArg (fun X : SL2 F => X.1 0 0) hM1
        exact zero_ne_one h00
      | some t₂ =>
        have h1 : b43 (P * M t₁ * P⁻¹) = b43 (M t₂) := by
          simpa [f] using hg
        have heq : P * M t₁ * P⁻¹ = M t₂ := hpsl_inj h1
        have htr : Matrix.trace (M t₁).1 = Matrix.trace (M t₂).1 := by
          rw [← b125 P (M t₁), heq]
        have h1' : Matrix.trace (M t₁).1 = t₁ := by
          change Matrix.trace (mat2 0 1 1 t₁) = t₁
          rw [b118, zero_add]
        have h2' : Matrix.trace (M t₂).1 = t₂ := by
          change Matrix.trace (mat2 0 1 1 t₂) = t₂
          rw [b118, zero_add]
        rw [h1', h2'] at htr
        exact congrArg some htr
  let e : Fin (Fintype.card (Option F)) ≃ Option F := (Fintype.equivFin (Option F)).symm
  have hle := b89 (fun i => f (e i)) (fun i j hij => e.injective (hf_nc _ _ hij))
  simpa [Fintype.card_option] using hle
lemma b164 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (_hodd : Odd (Fintype.card F)) :
    1 + (Fintype.card F + 1) / 2 ≤ b1 (PSL2 F) := by
  classical
  let sqSet : Finset F := Finset.univ.image (fun t : F => t ^ 2)
  have h0_mem : (0 : F) ∈ sqSet := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by ring⟩
  have hcard_sq : Fintype.card F + 1 ≤ 2 * sqSet.card := by
    have hfib : (Finset.univ : Finset F).card =
        ∑ a ∈ sqSet, (Finset.univ.filter (fun t : F => t ^ 2 = a)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun t : F => t ^ 2)
        (fun t _ => Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
    rw [Finset.card_univ, ← Finset.add_sum_erase _ _ h0_mem] at hfib
    have h0_fib : (Finset.univ.filter (fun t : F => t ^ 2 = 0)).card = 1 := by
      have hset : Finset.univ.filter (fun t : F => t ^ 2 = 0) = {0} := by
        ext t
        simp
      rw [hset, Finset.card_singleton]
    have hle2 : ∀ a ∈ sqSet.erase 0,
        (Finset.univ.filter (fun t : F => t ^ 2 = a)).card ≤ 2 := by
      intro a ha
      obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ha)
      have hsub : Finset.univ.filter (fun t : F => t ^ 2 = t₀ ^ 2) ⊆ {t₀, -t₀} := by
        intro t ht
        have hsq : t ^ 2 = t₀ ^ 2 := (Finset.mem_filter.mp ht).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      calc
        (Finset.univ.filter (fun t : F => t ^ 2 = t₀ ^ 2)).card
          ≤ ({t₀, -t₀} : Finset F).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hsum_le : ∑ a ∈ sqSet.erase 0, (Finset.univ.filter (fun t : F => t ^ 2 = a)).card ≤
        (sqSet.erase 0).card * 2 := by
      calc
        ∑ a ∈ sqSet.erase 0, (Finset.univ.filter (fun t : F => t ^ 2 = a)).card
          ≤ ∑ _a ∈ sqSet.erase 0, 2 := Finset.sum_le_sum hle2
        _ = (sqSet.erase 0).card * 2 := by simp
    rw [Finset.card_erase_of_mem h0_mem] at hsum_le
    have hpos : 1 ≤ sqSet.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega
  let M : F → SL2 F := fun t => ⟨mat2 0 (-1) 1 t, by simp [b69]⟩
  let root : sqSet → F := fun a => (Finset.mem_image.mp a.2).choose
  have hroot : ∀ a : sqSet, (root a) ^ 2 = a.1 := fun a =>
    (Finset.mem_image.mp a.2).choose_spec.2
  let f : Option sqSet → PSL2 F
    | none => 1
    | some a => b43 (M (root a))
  have hconj_sl2 : ∀ A B : SL2 F, IsConj (b43 A) (b43 B) →
      ∃ P : SL2 F, B = P * A * P⁻¹ ∨ B = (P * A * P⁻¹) * b76 F := by
    intro A B h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    obtain ⟨P, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
    have h1 : b43 (P * A * P⁻¹) = b43 B := by simpa using hg
    have hmem : (P * A * P⁻¹)⁻¹ * B ∈ Subgroup.center (SL2 F) := (QuotientGroup.eq).mp h1
    refine ⟨P, ?_⟩
    rcases b56.mp hmem with h1' | hm1
    · left
      calc
        B = (P * A * P⁻¹) * ((P * A * P⁻¹)⁻¹ * B) := by group
        _ = (P * A * P⁻¹) * 1 := by rw [h1']
        _ = P * A * P⁻¹ := mul_one _
    · right
      calc
        B = (P * A * P⁻¹) * ((P * A * P⁻¹)⁻¹ * B) := by group
        _ = (P * A * P⁻¹) * b76 F := by rw [hm1]
  have hf_nc : ∀ u v : Option sqSet, IsConj (f u) (f v) → u = v := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some a =>
        exfalso
        obtain ⟨P, hB | hB⟩ := hconj_sl2 1 (M (root a)) (by simpa [f] using h)
        · have h1 : M (root a) = 1 := by simpa using hB
          have h10 := congrArg (fun X : SL2 F => X.1 1 0) h1
          exact one_ne_zero h10
        · have h1 : M (root a) = b76 F := by simpa using hB
          have h10 := congrArg (fun X : SL2 F => X.1 1 0) h1
          exact one_ne_zero h10
    | some a =>
      cases v with
      | none =>
        exfalso
        obtain ⟨P, hB | hB⟩ := hconj_sl2 1 (M (root a)) (by simpa [f] using h.symm)
        · have h1 : M (root a) = 1 := by simpa using hB
          have h10 := congrArg (fun X : SL2 F => X.1 1 0) h1
          exact one_ne_zero h10
        · have h1 : M (root a) = b76 F := by simpa using hB
          have h10 := congrArg (fun X : SL2 F => X.1 1 0) h1
          exact one_ne_zero h10
      | some b =>
        obtain ⟨P, hB | hB⟩ := hconj_sl2 (M (root a)) (M (root b)) (by simpa [f] using h)
        · have htr : Matrix.trace (M (root b)).1 = Matrix.trace (M (root a)).1 := by
            rw [hB, b125]
          have htr_a : Matrix.trace (M (root a)).1 = root a := by
            change Matrix.trace (mat2 0 (-1) 1 (root a)) = root a
            rw [b118, zero_add]
          have htr_b : Matrix.trace (M (root b)).1 = root b := by
            change Matrix.trace (mat2 0 (-1) 1 (root b)) = root b
            rw [b118, zero_add]
          rw [htr_a, htr_b] at htr
          have hsq : (a : F) = b := by rw [← hroot a, ← hroot b, htr]
          exact congrArg some (Subtype.ext hsq)
        · have htr : Matrix.trace (M (root b)).1 = -Matrix.trace (M (root a)).1 := by
            rw [hB, b175, Matrix.trace_neg, b125]
          have htr_a : Matrix.trace (M (root a)).1 = root a := by
            change Matrix.trace (mat2 0 (-1) 1 (root a)) = root a
            rw [b118, zero_add]
          have htr_b : Matrix.trace (M (root b)).1 = root b := by
            change Matrix.trace (mat2 0 (-1) 1 (root b)) = root b
            rw [b118, zero_add]
          rw [htr_a, htr_b] at htr
          have hsq : (b : F) = a := by
            rw [← hroot a, ← hroot b, htr, neg_sq]
          exact congrArg some (Subtype.ext hsq.symm)
  let e : Fin (Fintype.card (Option sqSet)) ≃ Option sqSet := (Fintype.equivFin (Option sqSet)).symm
  have hle := b89 (fun i => f (e i)) (fun i j hij => e.injective (hf_nc _ _ hij))
  rw [Fintype.card_option, Fintype.card_coe] at hle
  omega
open Classical in
noncomputable def b34 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    Finset (Fin (b1 (PSL2 F))) :=
  Finset.univ.filter (fun k => ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)))
open Classical in
noncomputable def b17 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    Finset (Fin (b1 (PSL2 F))) :=
  Finset.univ.filter (fun k => ¬ ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)))
lemma b52 {F : Type} [Field F] [Fintype F] [Fintype (PSL2 F)]
    {k : Fin (b1 (PSL2 F))} :
    k ∈ b34 F ↔ ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)) := by
  classical
  simp [b34]
lemma b165 {F : Type} [Field F] [Fintype F] [Fintype (PSL2 F)]
    {k : Fin (b1 (PSL2 F))} :
    k ∈ b17 F ↔ ¬ ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)) := by
  classical
  simp [b17]
lemma b41 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (g : Fin (b1 (PSL2 F)) → ℕ) :
    (∑ k ∈ b34 F, g k) + (∑ k ∈ b17 F, g k) = ∑ k : Fin (b1 (PSL2 F)), g k := by
  classical
  have h := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (b1 (PSL2 F)))))
    (p := fun k => ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)))
    g
  have h1 : b34 F = Finset.univ.filter (fun k =>
      ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ))) := by
    ext k; simp [b52]
  have h2 : b17 F = Finset.univ.filter (fun k =>
      ¬ ∃ χ : pslT F →* ℂˣ, 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ))) := by
    ext k; simp [b165]
  rw [h1, h2]
  exact h
lemma b110 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    (b34 F).card + (b17 F).card = b1 (PSL2 F) := by
  have h := b41 F (fun _ => 1)
  simpa using h
lemma b106 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (heven : Even (Fintype.card F)) {ψ₀ : b18 F →* ℂˣ} (hψ₀ : ψ₀ ≠ 1)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 → ∃ t : pslT F, b16 t ψ₀ = ψ)
    {k : Fin (b1 (PSL2 F))} (hk : k ∈ b17 F) :
    Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule =
      mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀)) * (Fintype.card F - 1) := by
  have hnc : ∀ χ : pslT F →* ℂˣ, mult (PSL2 F) k (b8 (pslB F) (b6 χ)) = 0 := by
    intro χ
    have hnot := b165.mp hk
    by_contra hne
    exact hnot ⟨χ, Nat.pos_of_ne_zero hne⟩
  have h := b133 heven hψ₀ horb
    ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)
  have hsum0 :
      (letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
       letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
       ∑ χ : pslT F →* ℂˣ,
         Module.finrank ℂ
           (IntertwiningMap (b6 χ)
             ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype))) = 0 := by
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← b28]
    exact hnc χ
  rw [hsum0, zero_add, ← b14] at h
  exact h
lemma b78 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (hodd : Odd (Fintype.card F)) {ψ₁ ψ₂ : b18 F →* ℂˣ} (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hdisj : ∀ t : pslT F, b16 t ψ₁ ≠ ψ₂)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
      (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ))
    {k : Fin (b1 (PSL2 F))} (hk : k ∈ b17 F) :
    Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule =
      (mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₂))) * ((Fintype.card F - 1) / 2) := by
  have hnc : ∀ χ : pslT F →* ℂˣ, mult (PSL2 F) k (b8 (pslB F) (b6 χ)) = 0 := by
    intro χ
    have hnot := b165.mp hk
    by_contra hne
    exact hnot ⟨χ, Nat.pos_of_ne_zero hne⟩
  have h := b92 hodd hψ₁ hψ₂ hdisj horb
    ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype)
  have hsum0 :
      (letI : Fintype (pslT F) := Fintype.ofFinite (pslT F)
       letI : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
       ∑ χ : pslT F →* ℂˣ,
         Module.finrank ℂ
           (IntertwiningMap (b6 χ)
             ((b0 (PSL2 F) k).toRepresentation.comp (pslB F).subtype))) = 0 := by
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [← b28]
    exact hnc χ
  rw [hsum0, zero_add, ← b14, ← b14] at h
  exact h
lemma b114 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (k : Fin (b1 (PSL2 F))) :
    0 < Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule := by
  by_contra h0
  have hsub : Subsingleton (b0 (PSL2 F) k).toSubmodule :=
    (Module.finrank_zero_iff (R := ℂ)).mp (by omega)
  have hne : (⊥ : Subrepresentation (b0 (PSL2 F) k).toRepresentation) ≠ ⊤ := bot_ne_top
  apply hne
  apply Subrepresentation.toSubmodule_injective
  ext v
  simp [Subsingleton.elim v 0]
lemma b157 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)] :
    ∃ reg : Finset (Fin (b1 (PSL2 F))),
      (2 * reg.card =
        Nat.card (pslT F) - (if Even (Nat.card (pslT F)) then 2 else 1)) ∧
      (∀ k ∈ reg, Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F + 1) ∧
      (∀ k ∈ reg, k ∈ b34 F) ∧
      (∀ k ∈ reg, ∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ)) = 1) ∧
      (∀ (k : Fin (b1 (PSL2 F))) (χ : pslT F →* ℂˣ),
        χ ≠ χ⁻¹ → 0 < mult (PSL2 F) k (b8 (pslB F) (b6 χ)) → k ∈ reg) := by
  classical
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  let regChars : Finset (pslT F →* ℂˣ) := Finset.univ.filter (fun χ : pslT F →* ℂˣ => χ ≠ χ⁻¹)
  let idxReg : (pslT F →* ℂˣ) → Fin (b1 (PSL2 F)) := fun χ =>
    if h : χ ≠ χ⁻¹ then (b45 F χ h).2.choose else b44 F
  have hidx_spec : ∀ (χ : pslT F →* ℂˣ) (h : χ ≠ χ⁻¹),
      Nonempty ((b8 (pslB F) (b6 χ)).Equiv (b0 (PSL2 F) (idxReg χ)).toRepresentation) ∧
      Module.finrank ℂ (b0 (PSL2 F) (idxReg χ)).toSubmodule = Fintype.card F + 1 ∧
      (∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
        mult (PSL2 F) (idxReg χ) (b8 (pslB F) (b4 ψ)) = 1) := by
    intro χ h
    have hEq : idxReg χ = (b45 F χ h).2.choose := dif_pos h
    rw [hEq]
    exact (b45 F χ h).2.choose_spec
  let reg : Finset (Fin (b1 (PSL2 F))) := regChars.image idxReg
  have hinv_ne : ∀ {χ : pslT F →* ℂˣ}, χ ≠ χ⁻¹ → χ⁻¹ ≠ χ⁻¹⁻¹ := by
    intro χ h h'
    apply h
    ext t
    have ht := congrArg (fun f : pslT F →* ℂˣ => (f t : ℂ)) h'
    change (χ t : ℂ) = ((χ⁻¹ t : ℂˣ) : ℂ)
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] at ht ⊢
    rw [inv_inv] at ht
    exact ht.symm
  have hsame_iff : ∀ χ₁ ∈ regChars, ∀ χ₂ ∈ regChars,
      idxReg χ₁ = idxReg χ₂ ↔ χ₁ = χ₂ ∨ χ₁ = χ₂⁻¹ := by
    intro χ₁ h1 χ₂ h2
    have hne1 : χ₁ ≠ χ₁⁻¹ := (Finset.mem_filter.mp h1).2
    have hne2 : χ₂ ≠ χ₂⁻¹ := (Finset.mem_filter.mp h2).2
    have e₁ := Classical.choice (hidx_spec χ₁ hne1).1
    have e₂ := Classical.choice (hidx_spec χ₂ hne2).1
    have hhom := b24 χ₁ χ₂
    constructor
    · intro heq
      rw [heq] at e₁
      have hpos : 0 < Module.finrank ℂ
          (IntertwiningMap (b8 (pslB F) (b6 χ₁)) (b8 (pslB F) (b6 χ₂))) := by
        rw [(b9 e₁).finrank_eq, (b11 e₂).finrank_eq,
          IsIrreducible.finrank_intertwiningMap_self]
        norm_num
      rw [hhom] at hpos
      by_contra hno
      push Not at hno
      rw [if_neg hno.1, if_neg hno.2] at hpos
      omega
    · intro hor
      have hpos : 0 < Module.finrank ℂ
          (IntertwiningMap (b8 (pslB F) (b6 χ₁)) (b8 (pslB F) (b6 χ₂))) := by
        rw [hhom]
        rcases hor with rfl | rfl
        · rw [if_pos rfl]; omega
        · rw [if_pos rfl]; omega
      have hpos' : 0 < Module.finrank ℂ
          (IntertwiningMap (b0 (PSL2 F) (idxReg χ₁)).toRepresentation
            (b0 (PSL2 F) (idxReg χ₂)).toRepresentation) := by
        rwa [← (b11 e₂).finrank_eq, ← (b9 e₁).finrank_eq]
      by_contra hneq
      have := b74 hneq
      rw [Module.finrank_zero_of_subsingleton] at hpos'
      omega
  have hfib_card : ∀ k ∈ reg, (regChars.filter (fun χ => idxReg χ = k)).card = 2 := by
    intro k hk
    obtain ⟨χ, hχ_mem, rfl⟩ := Finset.mem_image.mp hk
    have hχ_ne : χ ≠ χ⁻¹ := (Finset.mem_filter.mp hχ_mem).2
    have hset : regChars.filter (fun η => idxReg η = idxReg χ) = {χ, χ⁻¹} := by
      ext η
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hη, heq⟩
        exact (hsame_iff η hη χ hχ_mem).mp heq
      · rintro (rfl | rfl)
        · exact ⟨hχ_mem, rfl⟩
        · have hinv_mem : χ⁻¹ ∈ regChars :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_ne hχ_ne⟩
          refine ⟨hinv_mem, (hsame_iff χ⁻¹ hinv_mem χ hχ_mem).mpr (Or.inr rfl)⟩
    rw [hset, Finset.card_pair hχ_ne]
  have hreg_mul : 2 * reg.card = regChars.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := regChars) (t := reg) (f := idxReg)
      (fun χ hχ => Finset.mem_image.mpr ⟨χ, hχ, rfl⟩)
    rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
    exact hfib.symm
  have hregChars_card : regChars.card =
      Nat.card (pslT F) - (if Even (Nat.card (pslT F)) then 2 else 1) := by
    have htot := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (pslT F →* ℂˣ)))
      (p := fun χ : pslT F →* ℂˣ => χ = χ⁻¹) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at htot
    have hself := b39 (pslT F)
    have hcardT : Fintype.card (pslT F →* ℂˣ) = Nat.card (pslT F) := by
      rw [← Nat.card_eq_fintype_card, b38, ← Nat.card_eq_fintype_card]
    have hcardT' : Fintype.card (pslT F) = Nat.card (pslT F) := (Nat.card_eq_fintype_card).symm
    have hreg_eq : (Finset.univ.filter (fun χ : pslT F →* ℂˣ => ¬ χ = χ⁻¹)).card = regChars.card := by
      congr 1
    rw [hcardT, hself, hcardT', hreg_eq] at htot
    omega
  refine ⟨reg, hreg_mul.trans hregChars_card, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hk
    exact (hidx_spec χ (Finset.mem_filter.mp hχ).2).2.1
  · intro k hk
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hk
    have hχ_ne : χ ≠ χ⁻¹ := (Finset.mem_filter.mp hχ).2
    have e := Classical.choice (hidx_spec χ hχ_ne).1
    refine b52.mpr ⟨χ, ?_⟩
    rw [b58 e]
    simp
  · intro k hk ψ hψ
    obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hk
    exact (hidx_spec χ (Finset.mem_filter.mp hχ).2).2.2 ψ hψ
  · intro k χ hχ hpos
    have e := Classical.choice (hidx_spec χ hχ).1
    have hm : mult (PSL2 F) k (b8 (pslB F) (b6 χ)) = if k = idxReg χ then 1 else 0 :=
      b58 e k
    have hkeq : k = idxReg χ := by
      by_contra hne
      rw [if_neg hne] at hm
      omega
    rw [hkeq]
    exact Finset.mem_image.mpr ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩, rfl⟩
lemma b115 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (hoddT : ¬ Even (Nat.card (pslT F))) :
    ∃ (kSt : Fin (b1 (PSL2 F))) (reg : Finset (Fin (b1 (PSL2 F)))),
      2 * reg.card = Nat.card (pslT F) - 1 ∧
      b34 F = insert (b44 F) (insert kSt reg) ∧
      b44 F ∉ insert kSt reg ∧
      kSt ∉ reg ∧
      (∀ (ψ : b18 F →* ℂˣ), ψ ≠ 1 →
        mult (PSL2 F) kSt (b8 (pslB F) (b4 ψ)) = 1 ∧
        ∀ k ∈ reg, mult (PSL2 F) k (b8 (pslB F) (b4 ψ)) = 1) := by
  classical
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  obtain ⟨kSt, hkSt_ne, hkSt_split, hdimSt, hpsiSt⟩ := b90 F
  obtain ⟨reg, hreg_card, hreg_dim, hreg_nc, hreg_psi, hreg_mem⟩ := b157 F
  rw [if_neg hoddT] at hreg_card
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hkSt_not_reg : kSt ∉ reg := by
    intro hmem
    have h1 := hreg_dim kSt hmem
    omega
  have htriv_not : b44 F ∉ insert kSt reg := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact hkSt_ne h1.symm
    · have h1 := hreg_dim (b44 F) h2
      have h0 := b100 F
      omega
  have hself_eq_one : ∀ χ : pslT F →* ℂˣ, χ = χ⁻¹ → χ = 1 := by
    intro χ hχ
    by_contra hne
    exact hoddT (b37 F hne hχ)
  have hnc_eq : b34 F = insert (b44 F) (insert kSt reg) := by
    ext k
    simp only [Finset.mem_insert]
    constructor
    · intro hk
      obtain ⟨χ, hχ_pos⟩ := b52.mp hk
      by_cases hinv : χ = χ⁻¹
      · have h1 : χ = 1 := hself_eq_one χ hinv
        subst h1
        have hsp := hkSt_split k
        by_cases hkt : k = b44 F
        · exact Or.inl hkt
        · by_cases hks : k = kSt
          · exact Or.inr (Or.inl hks)
          · exfalso; simp [hkt, hks] at hsp; omega
      · exact Or.inr (Or.inr (hreg_mem k χ hinv hχ_pos))
    · rintro (h | h | hmem)
      · refine b52.mpr ⟨1, ?_⟩
        rw [h, b68, if_pos rfl]
        norm_num
      · refine b52.mpr ⟨1, ?_⟩
        rw [h, hkSt_split kSt, if_neg hkSt_ne, if_pos rfl]
        norm_num
      · exact hreg_nc k hmem
  exact ⟨kSt, reg, hreg_card, hnc_eq, htriv_not, hkSt_not_reg,
    fun ψ hψ => ⟨hpsiSt ψ hψ, fun k hk => hreg_psi k hk ψ hψ⟩⟩
lemma b152 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (hevenT : Even (Nat.card (pslT F)))
    {ψ₁ ψ₂ : b18 F →* ℂˣ} (hψ₁ : ψ₁ ≠ 1) (hψ₂ : ψ₂ ≠ 1)
    (hdisj : ∀ t : pslT F, b16 t ψ₁ ≠ ψ₂)
    (horb : ∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
      (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ)) :
    ∃ (kSt k₁ k₂ : Fin (b1 (PSL2 F))) (reg : Finset (Fin (b1 (PSL2 F)))),
      2 * reg.card = Nat.card (pslT F) - 2 ∧
      b34 F = insert (b44 F) (insert kSt (insert k₁ (insert k₂ reg))) ∧
      b44 F ∉ insert kSt (insert k₁ (insert k₂ reg)) ∧
      kSt ∉ insert k₁ (insert k₂ reg) ∧
      k₁ ∉ insert k₂ reg ∧
      k₂ ∉ reg ∧
      (mult (PSL2 F) kSt (b8 (pslB F) (b4 ψ₁)) = 1 ∧
       mult (PSL2 F) kSt (b8 (pslB F) (b4 ψ₂)) = 1) ∧
      (∀ k ∈ reg,
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁)) = 1 ∧
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₂)) = 1) ∧
      (mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₁)) = 1 ∧
       mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₂)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₂)) = 1 ∧
       mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₁ (b8 (pslB F) (b4 ψ₂)) = 1 ∧
       mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₁)) +
        mult (PSL2 F) k₂ (b8 (pslB F) (b4 ψ₂)) = 1) := by
  classical
  let _ : Fintype (pslT F) := Fintype.ofFinite (pslT F)
  let _ : Fintype (pslT F →* ℂˣ) := Fintype.ofEquiv _ (b7 (pslT F)).symm
  have hmod4 : Fintype.card F % 4 = 1 := (b61 F).mp hevenT
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq5 : 5 ≤ Fintype.card F := by omega
  have hevenT' : Even (Fintype.card (pslT F)) := by
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨χ₀, hχ₀_ne, hχ₀_inv⟩ := b40 (pslT F) hevenT'
  have hself_eq : ∀ χ : pslT F →* ℂˣ, χ = χ⁻¹ → χ = 1 ∨ χ = χ₀ := by
    intro χ hχ
    have hself := b39 (pslT F)
    rw [if_pos hevenT'] at hself
    have hsub : ({1, χ₀} : Finset (pslT F →* ℂˣ)) ⊆
        Finset.univ.filter (fun η : pslT F →* ℂˣ => η = η⁻¹) := by
      intro η hη
      simp only [Finset.mem_insert, Finset.mem_singleton] at hη
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hη with rfl | rfl
      · ext t; simp
      · exact hχ₀_inv
    have hcard_pair : ({1, χ₀} : Finset (pslT F →* ℂˣ)).card = 2 := Finset.card_pair hχ₀_ne.symm
    have heq_set : ({1, χ₀} : Finset (pslT F →* ℂˣ)) =
        Finset.univ.filter (fun η : pslT F →* ℂˣ => η = η⁻¹) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : χ ∈ ({1, χ₀} : Finset (pslT F →* ℂˣ)) :=
      heq_set.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩
    simpa using hmem
  obtain ⟨kSt, hkSt_ne, hkSt_split, hdimSt, hpsiSt⟩ := b90 F
  obtain ⟨k₁, k₂, hk12_ne, hk0_split, hdim1, hdim2, hp1, hp2, hab1, hab2⟩ :=
    b80 F hχ₀_ne hχ₀_inv hψ₁ hψ₂ hdisj horb
  obtain ⟨reg, hreg_card, hreg_dim, hreg_nc, hreg_psi, hreg_mem⟩ := b157 F
  rw [if_pos hevenT] at hreg_card
  have hk2_not : k₂ ∉ reg := by
    intro h; have := hreg_dim k₂ h; omega
  have hk1_not : k₁ ∉ insert k₂ reg := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h2
    · exact hk12_ne rfl
    · have := hreg_dim k₁ h2; omega
  have hkSt_not : kSt ∉ insert k₁ (insert k₂ reg) := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · omega
      · have := hreg_dim kSt h2; omega
  have htriv_not : b44 F ∉ insert kSt (insert k₁ (insert k₂ reg)) := by
    have h0 := b100 F
    intro h
    rcases Finset.mem_insert.mp h with h1 | h1
    · exact hkSt_ne h1.symm
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · rw [h2] at h0; omega
      · rcases Finset.mem_insert.mp h2 with h3 | h3
        · rw [h3] at h0; omega
        · have := hreg_dim (b44 F) h3; omega
  have hnc_eq : b34 F = insert (b44 F) (insert kSt (insert k₁ (insert k₂ reg))) := by
    ext k
    simp only [Finset.mem_insert]
    constructor
    · intro hk
      obtain ⟨χ, hχ_pos⟩ := b52.mp hk
      by_cases hinv : χ = χ⁻¹
      · rcases hself_eq χ hinv with rfl | rfl
        · have hsp := hkSt_split k
          by_cases hkt : k = b44 F
          · exact Or.inl hkt
          · by_cases hks : k = kSt
            · exact Or.inr (Or.inl hks)
            · exfalso; simp [hkt, hks] at hsp; omega
        · have hsp := hk0_split k
          by_cases hk1 : k = k₁
          · exact Or.inr (Or.inr (Or.inl hk1))
          · by_cases hk2 : k = k₂
            · exact Or.inr (Or.inr (Or.inr (Or.inl hk2)))
            · exfalso; simp [hk1, hk2] at hsp; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hreg_mem k χ hinv hχ_pos))))
    · rintro (h | h | h | h | hmem)
      · refine b52.mpr ⟨1, ?_⟩
        rw [h, b68, if_pos rfl]; norm_num
      · refine b52.mpr ⟨1, ?_⟩
        rw [h, hkSt_split kSt, if_neg hkSt_ne, if_pos rfl]; norm_num
      · refine b52.mpr ⟨χ₀, ?_⟩
        rw [h, hk0_split k₁, if_pos rfl, if_neg hk12_ne]; norm_num
      · refine b52.mpr ⟨χ₀, ?_⟩
        rw [h, hk0_split k₂, if_neg hk12_ne.symm, if_pos rfl]; norm_num
      · exact hreg_nc k hmem
  exact ⟨kSt, k₁, k₂, reg, hreg_card, hnc_eq, htriv_not, hkSt_not, hk1_not, hk2_not,
    ⟨hpsiSt ψ₁ hψ₁, hpsiSt ψ₂ hψ₂⟩,
    fun k hk => ⟨hreg_psi k hk ψ₁ hψ₁, hreg_psi k hk ψ₂ hψ₂⟩,
    ⟨hp1, hp2, hab1, hab2⟩⟩
lemma b163 {a₁ a₂ b₁ b₂ : ℕ}
    (h1 : a₁ + a₂ = 1) (h2 : b₁ + b₂ = 1) (h3 : a₁ + b₁ = 1) (h4 : a₂ + b₂ = 1) :
    a₁ * a₁ + a₂ * a₂ = 1 ∧ b₁ * b₁ + b₂ * b₂ = 1 ∧ a₁ * b₁ + a₂ * b₂ = 0 := by
  have ha1 : a₁ = 0 ∨ a₁ = 1 := by omega
  rcases ha1 with rfl | rfl
  · have ha2 : a₂ = 1 := by omega
    have hb1 : b₁ = 1 := by omega
    have hb2 : b₂ = 0 := by omega
    subst ha2; subst hb1; subst hb2; norm_num
  · have ha2 : a₂ = 0 := by omega
    have hb1 : b₁ = 0 := by omega
    have hb2 : b₂ = 1 := by omega
    subst ha2; subst hb1; subst hb2; norm_num
lemma b132 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (heven : Even (Fintype.card F)) :
    ∃ (ψ₀ : b18 F →* ℂˣ), ψ₀ ≠ 1 ∧
      (∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 → ∃ t : pslT F, b16 t ψ₀ = ψ) ∧
      (∑ k ∈ b17 F,
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀)) *
          mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀))) = Fintype.card F / 2 ∧
      (b34 F).card = 1 + Fintype.card F / 2 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardT : Nat.card (pslT F) = Fintype.card F - 1 := by rw [b60, if_pos heven]
  have hoddT : ¬ Even (Nat.card (pslT F)) := by
    rw [hcardT]
    obtain ⟨r, hr⟩ := heven
    rintro ⟨s, hs⟩
    omega
  obtain ⟨ψ₀, hψ₀, horb⟩ := b130 F heven
  obtain ⟨kSt, reg, hreg_card, hnc_eq, htriv_not, hkSt_not, hpsi_nc⟩ :=
    b115 F hoddT
  let m : Fin (b1 (PSL2 F)) → ℕ :=
    fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀))
  have htot : ∑ k : Fin (b1 (PSL2 F)), m k * m k = Fintype.card F := by
    have h := b19 ψ₀ ψ₀ hψ₀
    rw [b5 (V := b27 (pslB F) (b4 ψ₀))
      (W := b27 (pslB F) (b4 ψ₀)),
      if_pos ⟨1, b97 ψ₀⟩, hcardT] at h
    change ∑ k : Fin (b1 (PSL2 F)), m k * m k = 1 + (Fintype.card F - 1) at h
    omega
  have hnc_sum : ∑ k ∈ b34 F, m k * m k = 1 + reg.card := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not]
    have h0 : m (b44 F) = 0 := b26 F hψ₀
    have h1 : m kSt = 1 := (hpsi_nc ψ₀ hψ₀).1
    have hr : ∑ k ∈ reg, m k * m k = reg.card := by
      calc
        ∑ k ∈ reg, m k * m k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hmk : m k = 1 := (hpsi_nc ψ₀ hψ₀).2 k hk
            rw [hmk]
        _ = reg.card := by simp
    rw [h0, h1, hr]
    omega
  have hreg_eq : reg.card = Fintype.card F / 2 - 1 := by
    obtain ⟨r, hr⟩ := heven
    omega
  have hcusp_sum : ∑ k ∈ b17 F, m k * m k = Fintype.card F / 2 := by
    have h := b41 F (fun k => m k * m k)
    obtain ⟨r, hr⟩ := heven
    omega
  have hnc_card : (b34 F).card = 1 + Fintype.card F / 2 := by
    rw [hnc_eq, Finset.card_insert_of_notMem htriv_not, Finset.card_insert_of_notMem hkSt_not]
    obtain ⟨r, hr⟩ := heven
    omega
  exact ⟨ψ₀, hψ₀, horb, hcusp_sum, hnc_card⟩
lemma b158 (x y : ℕ) :
    2 * (x * y) ≤ x * x + y * y ∧ (2 * (x * y) = x * x + y * y → x = y) := by
  rcases le_total x y with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨by nlinarith, fun he => ?_⟩
    have hc : c * c = 0 := by nlinarith
    simp_all
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨by nlinarith, fun he => ?_⟩
    have hc : c * c = 0 := by nlinarith
    simp_all
lemma b75 (F : Type) [Field F] [Fintype F] [Fintype (PSL2 F)]
    (hmod4 : Fintype.card F % 4 = 1) :
    ∃ (ψ₁ ψ₂ : b18 F →* ℂˣ), ψ₁ ≠ 1 ∧ ψ₂ ≠ 1 ∧
      (∀ t : pslT F, b16 t ψ₁ ≠ ψ₂) ∧
      (∀ ψ : b18 F →* ℂˣ, ψ ≠ 1 →
        (∃ t : pslT F, b16 t ψ₁ = ψ) ∨ (∃ t : pslT F, b16 t ψ₂ = ψ)) ∧
      (∑ k ∈ b17 F,
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁)) *
          mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))) = (Fintype.card F - 1) / 4 ∧
      (∀ k ∈ b17 F,
        mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁)) =
          mult (PSL2 F) k (b8 (pslB F) (b4 ψ₂))) ∧
      (b34 F).card = 3 + (Fintype.card F - 1) / 4 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq5 : 5 ≤ Fintype.card F := by omega
  have hodd : Odd (Fintype.card F) := ⟨Fintype.card F / 2, by omega⟩
  have hnot_even : ¬ Even (Fintype.card F) := Nat.not_even_iff_odd.mpr hodd
  have hcardT : Nat.card (pslT F) = (Fintype.card F - 1) / 2 := by
    rw [b60, if_neg hnot_even]
  have hevenT : Even (Nat.card (pslT F)) := (b61 F).mpr hmod4
  have hq_div : (Fintype.card F - 1) / 2 = (Fintype.card F - 1) / 4 + (Fintype.card F - 1) / 4 := by
    omega
  have h1sub : 1 + ((Fintype.card F - 1) / 4 - 1) = (Fintype.card F - 1) / 4 := by omega
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb⟩ := b62 F hodd
  obtain ⟨kSt, k₁, k₂, reg, hreg_card, hnc_eq, htriv_not, hkSt_not, hk1_not, hk2_not,
    hpsiSt, hpsiReg, hp1, hp2, hab1, hab2⟩ :=
    b152 F hevenT hψ₁ hψ₂ hdisj horb
  have hreg_eq : reg.card = (Fintype.card F - 1) / 4 - 1 := by omega
  have hnc_card : (b34 F).card = 3 + (Fintype.card F - 1) / 4 := by
    rw [hnc_eq, Finset.card_insert_of_notMem htriv_not, Finset.card_insert_of_notMem hkSt_not,
      Finset.card_insert_of_notMem hk1_not, Finset.card_insert_of_notMem hk2_not]
    omega
  let a : Fin (b1 (PSL2 F)) → ℕ :=
    fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))
  let b : Fin (b1 (PSL2 F)) → ℕ :=
    fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₂))
  have htot_a : ∑ k : Fin (b1 (PSL2 F)), a k * a k = 1 + (Fintype.card F - 1) / 2 := by
    have h := b19 ψ₁ ψ₁ hψ₁
    rw [b5 (V := b27 (pslB F) (b4 ψ₁))
      (W := b27 (pslB F) (b4 ψ₁)),
      if_pos ⟨1, b97 ψ₁⟩, hcardT] at h
    exact h
  have htot_b : ∑ k : Fin (b1 (PSL2 F)), b k * b k = 1 + (Fintype.card F - 1) / 2 := by
    have h := b19 ψ₂ ψ₂ hψ₂
    rw [b5 (V := b27 (pslB F) (b4 ψ₂))
      (W := b27 (pslB F) (b4 ψ₂)),
      if_pos ⟨1, b97 ψ₂⟩, hcardT] at h
    exact h
  have htot_ab : ∑ k : Fin (b1 (PSL2 F)), a k * b k = (Fintype.card F - 1) / 2 := by
    have h := b19 ψ₁ ψ₂ hψ₁
    rw [b5 (V := b27 (pslB F) (b4 ψ₁))
      (W := b27 (pslB F) (b4 ψ₂)),
      if_neg (by rintro ⟨t, ht⟩; exact hdisj t ht), hcardT, zero_add] at h
    exact h
  obtain ⟨hk12_sq_a, hk12_sq_b, hk12_ab⟩ := b163 hp1 hp2 hab1 hab2
  have hsa : a k₁ * a k₁ + a k₂ * a k₂ = 1 := hk12_sq_a
  have hsb : b k₁ * b k₁ + b k₂ * b k₂ = 1 := hk12_sq_b
  have hsab : a k₁ * b k₁ + a k₂ * b k₂ = 0 := hk12_ab
  have hnc_a : ∑ k ∈ b34 F, a k * a k = 1 + (Fintype.card F - 1) / 4 := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not,
      Finset.sum_insert hk1_not, Finset.sum_insert hk2_not]
    have h0 : a (b44 F) = 0 := b26 F hψ₁
    have h1 : a kSt = 1 := hpsiSt.1
    have hr : ∑ k ∈ reg, a k * a k = reg.card := by
      calc
        ∑ k ∈ reg, a k * a k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hak : a k = 1 := (hpsiReg k hk).1
            rw [hak]
        _ = reg.card := by simp
    rw [h0, h1, hr]
    change 0 * 0 + (1 * 1 + (a k₁ * a k₁ + (a k₂ * a k₂ + reg.card))) = _
    rw [← add_assoc (a k₁ * a k₁), hsa, hreg_eq]
    simp only [zero_mul, one_mul, zero_add, h1sub]
  have hnc_b : ∑ k ∈ b34 F, b k * b k = 1 + (Fintype.card F - 1) / 4 := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not,
      Finset.sum_insert hk1_not, Finset.sum_insert hk2_not]
    have h0 : b (b44 F) = 0 := b26 F hψ₂
    have h1 : b kSt = 1 := hpsiSt.2
    have hr : ∑ k ∈ reg, b k * b k = reg.card := by
      calc
        ∑ k ∈ reg, b k * b k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hbk : b k = 1 := (hpsiReg k hk).2
            rw [hbk]
        _ = reg.card := by simp
    rw [h0, h1, hr]
    change 0 * 0 + (1 * 1 + (b k₁ * b k₁ + (b k₂ * b k₂ + reg.card))) = _
    rw [← add_assoc (b k₁ * b k₁), hsb, hreg_eq]
    simp only [zero_mul, one_mul, zero_add, h1sub]
  have hnc_ab : ∑ k ∈ b34 F, a k * b k = (Fintype.card F - 1) / 4 := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not,
      Finset.sum_insert hk1_not, Finset.sum_insert hk2_not]
    have h0 : a (b44 F) = 0 := b26 F hψ₁
    have h1 : a kSt = 1 := hpsiSt.1
    have h2 : b kSt = 1 := hpsiSt.2
    have hr : ∑ k ∈ reg, a k * b k = reg.card := by
      calc
        ∑ k ∈ reg, a k * b k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hak : a k = 1 := (hpsiReg k hk).1
            have hbk : b k = 1 := (hpsiReg k hk).2
            rw [hak, hbk]
        _ = reg.card := by simp
    rw [h0, h1, h2, hr]
    change 0 * b (b44 F) + (1 * 1 + (a k₁ * b k₁ + (a k₂ * b k₂ + reg.card))) = _
    rw [← add_assoc (a k₁ * b k₁), hsab, hreg_eq]
    simp only [zero_mul, one_mul, zero_add, h1sub]
  have hca : ∑ k ∈ b17 F, a k * a k = (Fintype.card F - 1) / 4 := by
    have h := b41 F (fun k => a k * a k)
    rw [hnc_a, htot_a, hq_div, ← add_assoc] at h
    exact Nat.add_left_cancel h
  have hcb : ∑ k ∈ b17 F, b k * b k = (Fintype.card F - 1) / 4 := by
    have h := b41 F (fun k => b k * b k)
    rw [hnc_b, htot_b, hq_div, ← add_assoc] at h
    exact Nat.add_left_cancel h
  have hcab : ∑ k ∈ b17 F, a k * b k = (Fintype.card F - 1) / 4 := by
    have h := b41 F (fun k => a k * b k)
    rw [hnc_ab, htot_ab, hq_div] at h
    exact Nat.add_left_cancel h
  have hab_eq : ∀ k ∈ b17 F, a k = b k := by
    have hle : ∀ k ∈ b17 F, 2 * (a k * b k) ≤ a k * a k + b k * b k :=
      fun k _ => (b158 (a k) (b k)).1
    have hsum : ∑ k ∈ b17 F, 2 * (a k * b k) = ∑ k ∈ b17 F, (a k * a k + b k * b k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hca, hcb, hcab, two_mul]
    intro k hk
    exact (b158 (a k) (b k)).2 ((Finset.sum_eq_sum_iff_of_le hle).mp hsum k hk)
  exact ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb, hca, hab_eq, hnc_card⟩
theorem psl2_hasDegree_q_sub_one (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ({4, 5, 8, 9, 17} : Finset ℕ)) :
    HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) (Fintype.card F - 1) := by
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h4 | h5 | h8 | h9 | h17
  ·
    have heven : Even (Fintype.card F) := by rw [h4]; exact ⟨2, rfl⟩
    obtain ⟨ψ₀, hψ₀, horb, hcusp_sum, _⟩ := b132 F heven
    let m : Fin (b1 (PSL2 F)) → ℕ :=
      fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀))
    have hsum2 : ∑ k ∈ b17 F, m k * m k = 2 := by rw [h4] at hcusp_sum; exact hcusp_sum
    obtain ⟨k, hk, hmk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ b17 F, m k * m k ≠ 0 by omega)
    have hle : m k * m k ≤ 2 := by
      rw [← hsum2]
      exact Finset.single_le_sum (f := fun j => m j * m j) (fun _ _ => Nat.zero_le _) hk
    have hmk1 : m k = 1 := by
      have hpos : 0 < m k := Nat.pos_of_ne_zero (fun h => hmk_ne (by simp [h]))
      nlinarith
    have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F - 1 := by
      rw [b106 F heven hψ₀ horb hk]
      change m k * (Fintype.card F - 1) = Fintype.card F - 1
      rw [hmk1, one_mul]
    rw [← hdim]
    exact b15 (b0 (PSL2 F) k).toRepresentation
  ·
    have hodd : Odd (Fintype.card F) := by rw [h5]; exact ⟨2, rfl⟩
    obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb, hca, hab_eq, _⟩ :=
      b75 F (by omega)
    let a : Fin (b1 (PSL2 F)) → ℕ :=
      fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))
    have hsum1 : ∑ k ∈ b17 F, a k * a k = 1 := by rw [h5] at hca; exact hca
    obtain ⟨k, hk, hak_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ b17 F, a k * a k ≠ 0 by omega)
    have hle : a k * a k ≤ 1 := by
      rw [← hsum1]
      exact Finset.single_le_sum (f := fun j => a j * a j) (fun _ _ => Nat.zero_le _) hk
    have hak1 : a k = 1 := by
      have hpos : 0 < a k := Nat.pos_of_ne_zero (fun h => hak_ne (by simp [h]))
      nlinarith
    have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F - 1 := by
      rw [b78 F hodd hψ₁ hψ₂ hdisj horb hk, ← hab_eq k hk]
      change (a k + a k) * ((Fintype.card F - 1) / 2) = Fintype.card F - 1
      rw [hak1, h5]
    rw [← hdim]
    exact b15 (b0 (PSL2 F) k).toRepresentation
  ·
    have heven : Even (Fintype.card F) := by rw [h8]; exact ⟨4, rfl⟩
    obtain ⟨ψ₀, hψ₀, horb, hcusp_sum, hnc_card⟩ := b132 F heven
    let m : Fin (b1 (PSL2 F)) → ℕ :=
      fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₀))
    have hsum4 : ∑ k ∈ b17 F, m k * m k = 4 := by rw [h8] at hcusp_sum; exact hcusp_sum
    have hge9 : 9 ≤ b1 (PSL2 F) := by
      have := b156 F heven; omega
    have hcusp_card : 4 ≤ (b17 F).card := by
      have := b110 F; omega
    have hmk_pos : ∀ k ∈ b17 F, 1 ≤ m k := by
      intro k hk
      have hpos := b114 F k
      rw [b106 F heven hψ₀ horb hk] at hpos
      change 0 < m k * (Fintype.card F - 1) at hpos
      by_contra h0
      have hm0 : m k = 0 := by omega
      simp [hm0] at hpos
    have hex1 : ∃ k ∈ b17 F, m k = 1 := by
      by_contra hno
      push Not at hno
      have hge4 : ∀ k ∈ b17 F, 4 ≤ m k * m k := by
        intro k hk
        have h1 := hmk_pos k hk
        have hne := hno k hk
        have h2 : 2 ≤ m k := by omega
        nlinarith
      have hsum_ge : 4 * (b17 F).card ≤ ∑ k ∈ b17 F, m k * m k := by
        calc
          4 * (b17 F).card = ∑ _k ∈ b17 F, 4 := by simp [mul_comm]
          _ ≤ ∑ k ∈ b17 F, m k * m k := Finset.sum_le_sum hge4
      omega
    obtain ⟨k, hk, hmk1⟩ := hex1
    have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F - 1 := by
      rw [b106 F heven hψ₀ horb hk]
      change m k * (Fintype.card F - 1) = Fintype.card F - 1
      rw [hmk1, one_mul]
    rw [← hdim]
    exact b15 (b0 (PSL2 F) k).toRepresentation
  ·
    have hodd : Odd (Fintype.card F) := by rw [h9]; exact ⟨4, rfl⟩
    obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb, hca, hab_eq, _⟩ :=
      b75 F (by omega)
    let a : Fin (b1 (PSL2 F)) → ℕ :=
      fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))
    have hsum2 : ∑ k ∈ b17 F, a k * a k = 2 := by rw [h9] at hca; exact hca
    obtain ⟨k, hk, hak_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ k ∈ b17 F, a k * a k ≠ 0 by omega)
    have hle : a k * a k ≤ 2 := by
      rw [← hsum2]
      exact Finset.single_le_sum (f := fun j => a j * a j) (fun _ _ => Nat.zero_le _) hk
    have hak1 : a k = 1 := by
      have hpos : 0 < a k := Nat.pos_of_ne_zero (fun h => hak_ne (by simp [h]))
      nlinarith
    have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F - 1 := by
      rw [b78 F hodd hψ₁ hψ₂ hdisj horb hk, ← hab_eq k hk]
      change (a k + a k) * ((Fintype.card F - 1) / 2) = Fintype.card F - 1
      rw [hak1, h9]
    rw [← hdim]
    exact b15 (b0 (PSL2 F) k).toRepresentation
  ·
    have hodd : Odd (Fintype.card F) := by rw [h17]; exact ⟨8, rfl⟩
    obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb, hca, hab_eq, hnc_card⟩ :=
      b75 F (by omega)
    let a : Fin (b1 (PSL2 F)) → ℕ :=
      fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))
    have hsum4 : ∑ k ∈ b17 F, a k * a k = 4 := by rw [h17] at hca; exact hca
    have hge10 : 10 ≤ b1 (PSL2 F) := by
      have := b164 F hodd; omega
    have hcusp_card : 3 ≤ (b17 F).card := by
      have := b110 F; omega
    have hak_pos : ∀ k ∈ b17 F, 1 ≤ a k := by
      intro k hk
      have hpos := b114 F k
      rw [b78 F hodd hψ₁ hψ₂ hdisj horb hk, ← hab_eq k hk] at hpos
      change 0 < (a k + a k) * ((Fintype.card F - 1) / 2) at hpos
      by_contra h0
      have ha0 : a k = 0 := by omega
      simp [ha0] at hpos
    have hex1 : ∃ k ∈ b17 F, a k = 1 := by
      by_contra hno
      push Not at hno
      have hge4 : ∀ k ∈ b17 F, 4 ≤ a k * a k := by
        intro k hk
        have h1 := hak_pos k hk
        have hne := hno k hk
        have h2 : 2 ≤ a k := by omega
        nlinarith
      have hsum_ge : 4 * (b17 F).card ≤ ∑ k ∈ b17 F, a k * a k := by
        calc
          4 * (b17 F).card = ∑ _k ∈ b17 F, 4 := by simp [mul_comm]
          _ ≤ ∑ k ∈ b17 F, a k * a k := Finset.sum_le_sum hge4
      omega
    obtain ⟨k, hk, hak1⟩ := hex1
    have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = Fintype.card F - 1 := by
      rw [b78 F hodd hψ₁ hψ₂ hdisj horb hk, ← hab_eq k hk]
      change (a k + a k) * ((Fintype.card F - 1) / 2) = Fintype.card F - 1
      rw [hak1, h17]
    rw [← hdim]
    exact b15 (b0 (PSL2 F) k).toRepresentation
theorem psl2_hasDegree_three_of_seven (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F = 7) :
    HasDegree (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) 3 := by
  let _ : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  have hodd : Odd (Fintype.card F) := by rw [hq]; exact ⟨3, rfl⟩
  have hnot_even : ¬ Even (Fintype.card F) := Nat.not_even_iff_odd.mpr hodd
  have hcardT : Nat.card (pslT F) = 3 := by rw [b60, if_neg hnot_even, hq]
  have hoddT : ¬ Even (Nat.card (pslT F)) := by rw [hcardT]; decide
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, hdisj, horb⟩ := b62 F hodd
  obtain ⟨kSt, reg, hreg_card, hnc_eq, htriv_not, hkSt_not, hpsi_nc⟩ :=
    b115 F hoddT
  let a : Fin (b1 (PSL2 F)) → ℕ :=
    fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₁))
  let b : Fin (b1 (PSL2 F)) → ℕ :=
    fun k => mult (PSL2 F) k (b8 (pslB F) (b4 ψ₂))
  have htot_a : ∑ k : Fin (b1 (PSL2 F)), a k * a k = 4 := by
    have h := b19 ψ₁ ψ₁ hψ₁
    rw [b5 (V := b27 (pslB F) (b4 ψ₁))
      (W := b27 (pslB F) (b4 ψ₁)),
      if_pos ⟨1, b97 ψ₁⟩, hcardT] at h
    exact h
  have htot_ab : ∑ k : Fin (b1 (PSL2 F)), a k * b k = 3 := by
    have h := b19 ψ₁ ψ₂ hψ₁
    rw [b5 (V := b27 (pslB F) (b4 ψ₁))
      (W := b27 (pslB F) (b4 ψ₂)),
      if_neg (by rintro ⟨t, ht⟩; exact hdisj t ht), hcardT] at h
    exact h
  have hnc_a : ∑ k ∈ b34 F, a k * a k = 2 := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not]
    have h0 : a (b44 F) = 0 := b26 F hψ₁
    have h1 : a kSt = 1 := (hpsi_nc ψ₁ hψ₁).1
    have hr : ∑ k ∈ reg, a k * a k = reg.card := by
      calc
        ∑ k ∈ reg, a k * a k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hak : a k = 1 := (hpsi_nc ψ₁ hψ₁).2 k hk
            rw [hak]
        _ = reg.card := by simp
    rw [h0, h1, hr]; omega
  have hnc_ab : ∑ k ∈ b34 F, a k * b k = 2 := by
    rw [hnc_eq, Finset.sum_insert htriv_not, Finset.sum_insert hkSt_not]
    have h0 : a (b44 F) = 0 := b26 F hψ₁
    have h1 : a kSt = 1 := (hpsi_nc ψ₁ hψ₁).1
    have h2 : b kSt = 1 := (hpsi_nc ψ₂ hψ₂).1
    have hr : ∑ k ∈ reg, a k * b k = reg.card := by
      calc
        ∑ k ∈ reg, a k * b k = ∑ _k ∈ reg, 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hak : a k = 1 := (hpsi_nc ψ₁ hψ₁).2 k hk
            have hbk : b k = 1 := (hpsi_nc ψ₂ hψ₂).2 k hk
            rw [hak, hbk]
        _ = reg.card := by simp
    rw [h0, h1, h2, hr]; omega
  have hca : ∑ k ∈ b17 F, a k * a k = 2 := by
    have := b41 F (fun k => a k * a k); omega
  have hcab : ∑ k ∈ b17 F, a k * b k = 1 := by
    have := b41 F (fun k => a k * b k); omega
  have ha_le1 : ∀ k ∈ b17 F, a k ≤ 1 := by
    intro k hk
    have hle : a k * a k ≤ 2 := by
      rw [← hca]
      exact Finset.single_le_sum (f := fun j => a j * a j) (fun _ _ => Nat.zero_le _) hk
    nlinarith
  have hsum_a : ∑ k ∈ b17 F, a k = 2 := by
    calc
      ∑ k ∈ b17 F, a k = ∑ k ∈ b17 F, a k * a k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have := ha_le1 k hk
        interval_cases a k <;> rfl
      _ = 2 := hca
  have hex : ∃ k ∈ b17 F, a k = 1 ∧ b k = 0 := by
    by_contra hno
    push Not at hno
    have hle : ∀ k ∈ b17 F, a k ≤ a k * b k := by
      intro k hk
      have h1 := ha_le1 k hk
      interval_cases ha : a k
      · simp
      · have hne0 : b k ≠ 0 := hno k hk ha
        have hb1 : 1 ≤ b k := Nat.pos_of_ne_zero hne0
        omega
    have hsum_le : ∑ k ∈ b17 F, a k ≤ ∑ k ∈ b17 F, a k * b k :=
      Finset.sum_le_sum hle
    omega
  obtain ⟨k, hk, ha1, hb0⟩ := hex
  have hdim : Module.finrank ℂ (b0 (PSL2 F) k).toSubmodule = 3 := by
    rw [b78 F hodd hψ₁ hψ₂ hdisj horb hk]
    change (a k + b k) * ((Fintype.card F - 1) / 2) = 3
    rw [ha1, hb0, hq]
  rw [← hdim]
  exact b15 (b0 (PSL2 F) k).toRepresentation
end CuspidalExistence
end MO232254_B

namespace MO232254_C
def psl2_order (q : ℕ) : ℕ :=
  if Even q then q * (q - 1) * (q + 1) else q * (q - 1) * (q + 1) / 2
def AllowedDeg (q d : ℕ) : Prop :=
  d = 1 ∨ d = q ∨ d = q + 1 ∨
    (q % 4 = 1 ∧ d = (q + 1) / 2) ∨
    (Even q ∧ (q - 1) ∣ d) ∨
    (Odd q ∧ ((q - 1) / 2) ∣ d)
lemma c11 (m : ℕ) : 3 ^ (2 * m + 1) % 8 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 3 ^ (2 * (m + 1) + 1) = 3 ^ (2 * m + 1) * 9 := by ring
    rw [h, Nat.mul_mod, ih]
lemma c10 {k c : ℕ} (hk : 3 ≤ k) (h : 2 ^ k + 1 = 3 ^ c) :
    k = 3 := by
  have h8 : 8 ∣ 2 ^ k := by
    have : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
    simpa using this
  have hmod : 3 ^ c % 8 = 1 := by
    rw [← h]
    obtain ⟨t, ht⟩ := h8
    omega
  have hc_even : c % 2 = 0 := by
    by_contra hc_odd
    have h1 : c = 2 * (c / 2) + 1 := by omega
    rw [h1, c11] at hmod
    omega
  set m := c / 2
  have hcm : c = 2 * m := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hcm, hm_zero] at h
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have h3m : 3 ≤ 3 ^ m := by
    calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm_pos
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ k := by
    have hsq : 3 ^ c = 3 ^ m * 3 ^ m := by rw [hcm, two_mul, pow_add]
    have h1 : 1 ≤ 3 ^ m := by omega
    zify [h1] at h ⊢
    have hsqZ : (3 ^ c : ℤ) = (3 ^ m : ℤ) * (3 ^ m : ℤ) := by exact_mod_cast hsq
    linarith
  have hd1 : (3 ^ m - 1) ∣ 2 ^ k := ⟨3 ^ m + 1, hfac.symm⟩
  have hd2 : (3 ^ m + 1) ∣ 2 ^ k := ⟨3 ^ m - 1, by rw [mul_comm, hfac]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
  have hij : 2 ^ j = 2 ^ i + 2 := by omega
  have hi_le : i ≤ 1 := by
    by_contra hi2
    have h4i : 4 ∣ 2 ^ i := by
      have : 2 ^ 2 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hj2 : 2 ≤ j := by
      by_contra hjlt
      have hj_le : j ≤ 1 := by omega
      have hle : 2 ^ j ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hj_le
      have hge : 2 ^ 2 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h4j : 4 ∣ 2 ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := Nat.pow_dvd_pow 2 hj2
      simpa using this
    obtain ⟨u, hu⟩ := h4i
    obtain ⟨v, hv⟩ := h4j
    omega
  have hi_eq : i = 1 := by
    have h2i_ge : 2 ≤ 2 ^ i := by omega
    interval_cases i <;> omega
  have h3m_eq : 3 ^ m = 3 ^ 1 := by
    rw [hi_eq] at hi
    norm_num at hi ⊢
    omega
  have hm_eq : m = 1 := Nat.pow_right_injective (by omega : 2 ≤ 3) h3m_eq
  have h2k : 2 ^ k = 2 ^ 3 := by
    rw [hcm, hm_eq] at h
    norm_num at h ⊢
    omega
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) h2k
lemma c9 {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) : ¬ IsPrimePow (a * b) := by
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, _, hpk⟩ := hpp
  have hda : a ∣ p ^ k := ⟨b, hpk⟩
  have hdb : b ∣ p ^ k := ⟨a, by rw [hpk, mul_comm]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp hda
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hdb
  have hi_pos : i ≠ 0 := by
    rintro rfl
    simp at hi
    omega
  have hj_pos : j ≠ 0 := by
    rintro rfl
    simp at hj
    omega
  have hpa : p ∣ a := hi ▸ dvd_pow_self p hi_pos
  have hpb : p ∣ b := hj ▸ dvd_pow_self p hj_pos
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
lemma c3 {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsPrimePow (2 ^ (2 * m) - 1) := by
  have h2m : 4 ≤ 2 ^ m := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hfac : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    have hsq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
    have h1 : 1 ≤ 2 ^ m := by omega
    have h2 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow (2 * m) 2 (by omega)
    zify [h1, h2]
    have hsqZ : (2 ^ (2 * m) : ℤ) = (2 ^ m : ℤ) * (2 ^ m : ℤ) := by exact_mod_cast hsq
    linarith
  have hcop : Nat.Coprime (2 ^ m - 1) (2 ^ m + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd (2 ^ m - 1) (2 ^ m + 1)
    have hg1 : g ∣ 2 ^ m - 1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ 2 ^ m + 1 := Nat.gcd_dvd_right _ _
    have hg_two : g ∣ 2 := by
      have heq : (2 ^ m - 1) + 2 = 2 ^ m + 1 := by omega
      rw [← heq] at hg2
      exact (Nat.dvd_add_right hg1).mp hg2
    have h2_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have hg_not_two : ¬ 2 ∣ g := by
      intro h2g
      have h2sub : 2 ∣ 2 ^ m - 1 := dvd_trans h2g hg1
      obtain ⟨u, hu⟩ := h2_pow
      obtain ⟨v, hv⟩ := h2sub
      omega
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by omega) hg_two
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    interval_cases g
    · rfl
    · exact absurd dvd_rfl hg_not_two
  rw [hfac]
  exact c9 (by omega) (by omega) hcop
lemma c12 (m : ℕ) : 2 ^ (2 * m + 1) % 3 = 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 2 ^ (2 * (m + 1) + 1) = 2 ^ (2 * m + 1) * 4 := by ring
    rw [h, Nat.mul_mod, ih]
lemma c4 {k : ℕ} (hk : 5 ≤ k) (hodd : Odd k) :
    ¬ IsPrimePow (2 ^ k + 1) := by
  obtain ⟨m, rfl⟩ := hodd
  have h3 : 3 ∣ 2 ^ (2 * m + 1) + 1 := by
    have hmod := c12 m
    omega
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, c, hp, _, hpc⟩ := hpp
  have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (hpc ▸ h3)
  have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p).symm
  subst hp3
  have hk3 : 2 * m + 1 = 3 := c10 (by omega) hpc.symm
  omega
lemma c5 {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (hp : p.Prime) (hpa : p ∣ a) :
    (a * b).factorization p = a.factorization p := by
  have hnb : ¬ p ∣ b := by
    intro hpb
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnb, add_zero]
lemma c2 {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) (hp : p.Prime) (hpb : p ∣ b) :
    (a * b).factorization p = b.factorization p := by
  rw [mul_comm]
  exact c5 hb ha hcop.symm hp hpb
lemma c0 {a p : ℕ} (ha : a ≠ 0) (hp : p.Prime) (hpa : p ∣ a) :
    let d := p ^ a.factorization p
    d ∣ a ∧ 1 < d ∧ d ≤ a ∧ p ∣ d ∧ IsPrimePow d := by
  intro d
  have hpos : 0 < a.factorization p := hp.factorization_pos_of_dvd ha hpa
  have hd_dvd : d ∣ a := Nat.ordProj_dvd a p
  have hp_dvd : p ∣ d := dvd_pow_self p (by omega)
  have hd_le : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd_dvd
  have hd_gt : 1 < d := by
    have h2 : 2 ≤ p := hp.two_le
    have hpow : p ^ 1 ≤ p ^ a.factorization p := Nat.pow_le_pow_right (by omega) hpos
    rw [pow_one] at hpow
    omega
  have hd_pp : IsPrimePow d := hp.isPrimePow.pow (by omega)
  exact ⟨hd_dvd, hd_gt, hd_le, hp_dvd, hd_pp⟩
lemma c7 {q : ℕ} (hq : 1 ≤ q) : Nat.Coprime q (q - 1) := by
  have h : q = (q - 1) + 1 := by omega
  conv_lhs => rw [h]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
lemma c8 (q : ℕ) : Nat.Coprime q (q + 1) := by
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
lemma c6 {a b : ℕ} (ha : 0 < a) (hodd : a % 2 = 1)
    (hdvd2 : ∀ g, g ∣ a → g ∣ b → g ∣ 2) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd a b
  have hg1 : g ∣ a := Nat.gcd_dvd_left a b
  have hg2 : g ∣ b := Nat.gcd_dvd_right a b
  have hgtwo : g ∣ 2 := hdvd2 g hg1 hg2
  have hnot2 : ¬ 2 ∣ g := by
    intro h2g
    have h2a : 2 ∣ a := dvd_trans h2g hg1
    obtain ⟨k, hk⟩ := h2a
    omega
  have hgle : g ≤ 2 := Nat.le_of_dvd (by omega) hgtwo
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  interval_cases g
  · rfl
  · exact absurd dvd_rfl hnot2
theorem psl2_sylow_arith_imp (q : ℕ) (hq : 4 ≤ q) (hpp : IsPrimePow q)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ psl2_order q →
           AllowedDeg q (p ^ (psl2_order q).factorization p)) :
    q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ) := by
  rcases Nat.even_or_odd q with heven | hodd
  ·
    have hord : psl2_order q = q * (q - 1) * (q + 1) := by
      simp [psl2_order, heven]
    have hq_pow2 : ∃ a, 2 ≤ a ∧ q = 2 ^ a := by
      have hpp' := hpp
      rw [isPrimePow_nat_iff] at hpp'
      obtain ⟨r, a, hr, _, hra⟩ := hpp'
      have h2q : 2 ∣ r ^ a := by
        rw [hra]
        exact even_iff_two_dvd.mp heven
      have h2r : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow h2q
      have hr2 : r = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h2r).symm
      subst hr2
      have ha2 : 2 ≤ a := by
        by_contra halt
        have ha_le : a ≤ 1 := by omega
        have hle : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) ha_le
        omega
      exact ⟨a, ha2, hra.symm⟩
    obtain ⟨a, ha2, hqa⟩ := hq_pow2
    have hq_mod4 : q % 4 = 0 := by
      have h4 : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha2
      rw [← hqa] at h4
      obtain ⟨t, ht⟩ := h4
      omega
    have hnot_odd : ¬ Odd q := Nat.not_odd_iff_even.mpr heven
    have hcop_qm : Nat.Coprime q (q - 1) := c7 (by omega)
    have hcop_qp : Nat.Coprime q (q + 1) := c8 q
    have hcop_mp : Nat.Coprime (q - 1) (q + 1) := by
      refine c6 (by omega) (by omega) (fun g hg1 hg2 => ?_)
      have heq : (q - 1) + 2 = q + 1 := by omega
      rw [← heq] at hg2
      exact (Nat.dvd_add_right hg1).mp hg2
    have hpp_sub : IsPrimePow (q - 1) := by
      set p := (q - 1).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ q - 1 := Nat.minFac_dvd (q - 1)
      have hp_ord : p ∣ psl2_order q := by
        rw [hord]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm q) (q + 1)
      have hfac_eq : (psl2_order q).factorization p = (q - 1).factorization p := by
        rw [hord]
        have h1 : (q * (q - 1) * (q + 1)).factorization p = (q * (q - 1)).factorization p :=
          c5 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
            (hcop_qp.mul_left hcop_mp) hp (dvd_mul_of_dvd_right hpm q)
        rw [h1]
        exact c2 (by omega) (by omega) hcop_qm hp hpm
      have hallow := h p hp hp_ord
      rw [hfac_eq] at hallow
      obtain ⟨hd_dvd, hd_gt, hd_le, _, hd_pp⟩ :=
        c0 (by omega : q - 1 ≠ 0) hp hpm
      set d := p ^ (q - 1).factorization p
      have hqm_dvd : (q - 1) ∣ d := by
        rcases hallow with h1 | h2 | h3 | ⟨h4, _⟩ | ⟨_, h5⟩ | ⟨h6, _⟩
        · omega
        · omega
        · omega
        · omega
        · exact h5
        · exact absurd h6 hnot_odd
      have hd_eq : d = q - 1 := Nat.dvd_antisymm hd_dvd hqm_dvd
      exact hd_eq ▸ hd_pp
    have hpp_add : IsPrimePow (q + 1) := by
      set p := (q + 1).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpp1 : p ∣ q + 1 := Nat.minFac_dvd (q + 1)
      have hp_ord : p ∣ psl2_order q := by
        rw [hord]
        exact dvd_mul_of_dvd_right hpp1 (q * (q - 1))
      have hfac_eq : (psl2_order q).factorization p = (q + 1).factorization p := by
        rw [hord]
        exact c2 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
          (hcop_qp.mul_left hcop_mp) hp hpp1
      have hallow := h p hp hp_ord
      rw [hfac_eq] at hallow
      obtain ⟨hd_dvd, hd_gt, hd_le, _, hd_pp⟩ :=
        c0 (by omega : q + 1 ≠ 0) hp hpp1
      set d := p ^ (q + 1).factorization p
      have hcop_dq : Nat.Coprime d q := (hcop_qp.symm.coprime_dvd_left hd_dvd)
      have hcop_dm : Nat.Coprime d (q - 1) := (hcop_mp.symm.coprime_dvd_left hd_dvd)
      have hd_eq : d = q + 1 := by
        rcases hallow with h1 | h2 | h3 | ⟨h4, _⟩ | ⟨_, h5⟩ | ⟨h6, _⟩
        · omega
        · have : q ∣ 1 := by
            rw [h2] at hcop_dq
            exact hcop_dq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl dvd_rfl
          have : q ≤ 1 := Nat.le_of_dvd (by omega) this
          omega
        · exact h3
        · omega
        · have h1dvd : (q - 1) ∣ d.gcd (q - 1) := Nat.dvd_gcd h5 dvd_rfl
          rw [hcop_dm.gcd_eq_one] at h1dvd
          have : q - 1 ≤ 1 := Nat.le_of_dvd (by omega) h1dvd
          omega
        · exact absurd h6 hnot_odd
      exact hd_eq ▸ hd_pp
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · obtain ⟨m, hm⟩ := ha_even
      have ha_eq : a = 2 * m := by omega
      have hm_lt : m < 2 := by
        by_contra hm2
        have hnot := c3 (by omega : 2 ≤ m)
        rw [hqa, ha_eq] at hpp_sub
        exact hnot hpp_sub
      have hm1 : m = 1 := by omega
      have hq4 : q = 4 := by rw [hqa, ha_eq, hm1]; norm_num
      simp [hq4]
    · have ha_lt : a < 5 := by
        by_contra ha5
        have hnot := c4 (by omega : 5 ≤ a) ha_odd
        rw [hqa] at hpp_add
        exact hnot hpp_add
      obtain ⟨m, hm⟩ := ha_odd
      have ha3 : a = 3 := by omega
      have hq8 : q = 8 := by rw [hqa, ha3]; norm_num
      simp [hq8]
  ·
    have hnot_even : ¬ Even q := Nat.not_even_iff_odd.mpr hodd
    have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod4_cases : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod4_cases with hmod1 | hmod3
    ·
      have hq5 : 5 ≤ q := by omega
      have hord : psl2_order q = q * (q - 1) * ((q + 1) / 2) := by
        simp only [psl2_order, if_neg hnot_even]
        have h2 : 2 ∣ q + 1 := by omega
        exact Nat.mul_div_assoc (q * (q - 1)) h2
      have hcop_qm : Nat.Coprime q (q - 1) := c7 (by omega)
      have hcop_qp : Nat.Coprime q (q + 1) := c8 q
      have hdiv_dvd : (q + 1) / 2 ∣ q + 1 := ⟨2, by omega⟩
      have hcop_qh : Nat.Coprime q ((q + 1) / 2) := hcop_qp.coprime_dvd_right hdiv_dvd
      have hcop_mh : Nat.Coprime (q - 1) ((q + 1) / 2) := by
        refine (c6 (a := (q + 1) / 2) (b := q - 1)
          (by omega) (by omega) (fun g hg1 hg2 => ?_)).symm
        have hg_qp : g ∣ q + 1 := dvd_trans hg1 hdiv_dvd
        have heq : (q - 1) + 2 = q + 1 := by omega
        rw [← heq] at hg_qp
        exact (Nat.dvd_add_right hg2).mp hg_qp
      have h2_qm : 2 ∣ q - 1 := by omega
      have h2_ord : 2 ∣ psl2_order q := by
        rw [hord]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2_qm q) ((q + 1) / 2)
      have hfac2 : (psl2_order q).factorization 2 = (q - 1).factorization 2 := by
        rw [hord]
        have h1 : (q * (q - 1) * ((q + 1) / 2)).factorization 2 = (q * (q - 1)).factorization 2 :=
          c5 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
            (hcop_qh.mul_left hcop_mh) Nat.prime_two (dvd_mul_of_dvd_right h2_qm q)
        rw [h1]
        exact c2 (by omega) (by omega) hcop_qm Nat.prime_two h2_qm
      have hallow2 := h 2 Nat.prime_two h2_ord
      rw [hfac2] at hallow2
      obtain ⟨hd2_dvd, hd2_gt, hd2_le, h2_d2, _⟩ :=
        c0 (by omega : q - 1 ≠ 0) Nat.prime_two h2_qm
      set d2 := 2 ^ (q - 1).factorization 2
      have hhalf_dvd : ((q - 1) / 2) ∣ d2 := by
        rcases hallow2 with h1 | h2 | h3 | ⟨_, h4⟩ | ⟨h5, _⟩ | ⟨_, h6⟩
        · omega
        · omega
        · omega
        · obtain ⟨t, ht⟩ := h2_d2
          omega
        · exact absurd h5 hnot_even
        · exact h6
      obtain ⟨b', _, hb'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hhalf_dvd
      have hq_eq : q = 2 ^ (b' + 1) + 1 := by
        have : q - 1 = 2 * ((q - 1) / 2) := by omega
        rw [hb'] at this
        rw [pow_succ']
        omega
      have hb'_pos : 1 ≤ b' := by
        by_contra hb0
        have : b' = 0 := by omega
        rw [this] at hq_eq
        omega
      have hhalf_add : (q + 1) / 2 = 2 ^ b' + 1 := by
        rw [hq_eq, pow_succ']
        omega
      have hpp_half : IsPrimePow (2 ^ b' + 1) := by
        set p := ((q + 1) / 2).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hph : p ∣ (q + 1) / 2 := Nat.minFac_dvd ((q + 1) / 2)
        have hp_ord : p ∣ psl2_order q := by
          rw [hord]
          exact dvd_mul_of_dvd_right hph (q * (q - 1))
        have hfac_p : (psl2_order q).factorization p = ((q + 1) / 2).factorization p := by
          rw [hord]
          exact c2 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
            (hcop_qh.mul_left hcop_mh) hp hph
        have hallowp := h p hp hp_ord
        rw [hfac_p] at hallowp
        obtain ⟨hd_dvd, hd_gt, hd_le, _, hd_pp⟩ :=
          c0 (by omega : (q + 1) / 2 ≠ 0) hp hph
        set d := p ^ ((q + 1) / 2).factorization p
        have hcop_dm : Nat.Coprime d ((q - 1) / 2) := by
          have hsub_dvd : (q - 1) / 2 ∣ q - 1 := ⟨2, by omega⟩
          exact (hcop_mh.symm.coprime_dvd_left hd_dvd).coprime_dvd_right hsub_dvd
        have hd_eq : d = (q + 1) / 2 := by
          rcases hallowp with h1 | h2 | h3 | ⟨_, h4⟩ | ⟨h5, _⟩ | ⟨_, h6⟩
          · omega
          · omega
          · omega
          · exact h4
          · exact absurd h5 hnot_even
          · have h1dvd : ((q - 1) / 2) ∣ d.gcd ((q - 1) / 2) := Nat.dvd_gcd h6 dvd_rfl
            rw [hcop_dm.gcd_eq_one] at h1dvd
            have : (q - 1) / 2 ≤ 1 := Nat.le_of_dvd (by omega) h1dvd
            omega
        rw [← hhalf_add, ← hd_eq]
        exact hd_pp
      have hb'_lt : b' < 4 := by
        by_contra hb4
        rcases Nat.even_or_odd b' with hb_even | hb_odd
        · have hodd_succ : Odd (b' + 1) := hb_even.add_one
          have hnot := c4 (by omega : 5 ≤ b' + 1) hodd_succ
          rw [hq_eq] at hpp
          exact hnot hpp
        · obtain ⟨t, ht⟩ := hb_odd
          have h5 : 5 ≤ b' := by omega
          have hnot := c4 h5 ⟨t, ht⟩
          exact hnot hpp_half
      interval_cases b'
      · have : q = 5 := by omega
        simp [this]
      · have : q = 9 := by omega
        simp [this]
      · have : q = 17 := by omega
        simp [this]
    ·
      have hq7 : 7 ≤ q := by omega
      have hord : psl2_order q = q * ((q - 1) / 2) * (q + 1) := by
        simp only [psl2_order, if_neg hnot_even]
        have h2 : q - 1 = 2 * ((q - 1) / 2) := by omega
        have hmul : q * (q - 1) * (q + 1) = (q * ((q - 1) / 2) * (q + 1)) * 2 := by
          conv_lhs => rw [h2]
          ring
        rw [hmul, Nat.mul_div_cancel _ (by omega)]
      have hcop_qm : Nat.Coprime q (q - 1) := c7 (by omega)
      have hcop_qp : Nat.Coprime q (q + 1) := c8 q
      have hsub_dvd : (q - 1) / 2 ∣ q - 1 := ⟨2, by omega⟩
      have hcop_qh : Nat.Coprime q ((q - 1) / 2) := hcop_qm.coprime_dvd_right hsub_dvd
      have hcop_hp : Nat.Coprime ((q - 1) / 2) (q + 1) := by
        refine c6 (by omega) (by omega) (fun g hg1 hg2 => ?_)
        have hg_qm : g ∣ q - 1 := dvd_trans hg1 hsub_dvd
        have heq : (q - 1) + 2 = q + 1 := by omega
        rw [← heq] at hg2
        exact (Nat.dvd_add_right hg_qm).mp hg2
      have h2_qp : 2 ∣ q + 1 := by omega
      have h2_ord : 2 ∣ psl2_order q := by
        rw [hord]
        exact dvd_mul_of_dvd_right h2_qp (q * ((q - 1) / 2))
      have hfac2 : (psl2_order q).factorization 2 = (q + 1).factorization 2 := by
        rw [hord]
        exact c2 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
          (hcop_qp.mul_left hcop_hp) Nat.prime_two h2_qp
      have hallow2 := h 2 Nat.prime_two h2_ord
      rw [hfac2] at hallow2
      obtain ⟨hd2_dvd, hd2_gt, _, h2_d2, _⟩ :=
        c0 (by omega : q + 1 ≠ 0) Nat.prime_two h2_qp
      set b := (q + 1).factorization 2
      set d2 := 2 ^ b
      have hcop_d2h : Nat.Coprime d2 ((q - 1) / 2) := hcop_hp.symm.coprime_dvd_left hd2_dvd
      have hqp_eq : q + 1 = 2 ^ b := by
        rcases hallow2 with h1 | h2 | h3 | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h6⟩
        · omega
        · obtain ⟨t, ht⟩ := h2_d2
          omega
        · exact h3.symm
        · omega
        · exact absurd h5 hnot_even
        · have h1dvd : ((q - 1) / 2) ∣ d2.gcd ((q - 1) / 2) := Nat.dvd_gcd h6 dvd_rfl
          rw [hcop_d2h.gcd_eq_one] at h1dvd
          have : (q - 1) / 2 ≤ 1 := Nat.le_of_dvd (by omega) h1dvd
          omega
      have hb3 : 3 ≤ b := by
        by_contra hblt
        have hb_le : b ≤ 2 := by omega
        have hle : 2 ^ b ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hb_le
        omega
      set b' := b - 1
      have hb_eq : b = b' + 1 := by omega
      have hb'_ge : 2 ≤ b' := by omega
      have hq_eq : q = 2 ^ (b' + 1) - 1 := by
        rw [← hb_eq]
        omega
      have hhalf_sub : (q - 1) / 2 = 2 ^ b' - 1 := by
        have h1 : q + 1 = 2 * 2 ^ b' := by rw [hqp_eq, hb_eq, pow_succ']
        have hpos : 1 ≤ 2 ^ b' := Nat.one_le_pow b' 2 (by omega)
        omega
      have hpp_half : IsPrimePow (2 ^ b' - 1) := by
        set p := ((q - 1) / 2).minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hph : p ∣ (q - 1) / 2 := Nat.minFac_dvd ((q - 1) / 2)
        have hp_ord : p ∣ psl2_order q := by
          rw [hord]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hph q) (q + 1)
        have hfac_p : (psl2_order q).factorization p = ((q - 1) / 2).factorization p := by
          rw [hord]
          have h1 : (q * ((q - 1) / 2) * (q + 1)).factorization p =
              (q * ((q - 1) / 2)).factorization p :=
            c5 (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
              (hcop_qp.mul_left hcop_hp) hp (dvd_mul_of_dvd_right hph q)
          rw [h1]
          exact c2 (by omega) (by omega) hcop_qh hp hph
        have hallowp := h p hp hp_ord
        rw [hfac_p] at hallowp
        obtain ⟨hd_dvd, hd_gt, hd_le, _, hd_pp⟩ :=
          c0 (by omega : (q - 1) / 2 ≠ 0) hp hph
        set d := p ^ ((q - 1) / 2).factorization p
        have hhalf_dvd : ((q - 1) / 2) ∣ d := by
          rcases hallowp with h1 | h2 | h3 | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h6⟩
          · omega
          · omega
          · omega
          · omega
          · exact absurd h5 hnot_even
          · exact h6
        have hd_eq : d = (q - 1) / 2 := Nat.dvd_antisymm hd_dvd hhalf_dvd
        rw [← hhalf_sub, ← hd_eq]
        exact hd_pp
      have hb'_eq : b' = 2 := by
        by_contra hb_ne
        have hb'_ge3 : 3 ≤ b' := by omega
        rcases Nat.even_or_odd b' with hb_even | hb_odd
        · obtain ⟨m, hm⟩ := hb_even
          have hbm : b' = 2 * m := by omega
          have hnot := c3 (by omega : 2 ≤ m)
          rw [hbm] at hpp_half
          exact hnot hpp_half
        · obtain ⟨m, hm⟩ := hb_odd
          have hbm : b' + 1 = 2 * (m + 1) := by omega
          have hnot := c3 (by omega : 2 ≤ m + 1)
          rw [hq_eq, hbm] at hpp
          exact hnot hpp
      have hq7_eq : q = 7 := by
        rw [hq_eq, hb'_eq]
        norm_num
      simp [hq7_eq]
lemma c1 {N p p1 p2 p3 e1 e2 e3 : ℕ}
    (hN : N = p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hp : p.Prime) (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hdvd : p ∣ N) :
    p ^ N.factorization p = p1 ^ e1 ∨
    p ^ N.factorization p = p2 ^ e2 ∨
    p ^ N.factorization p = p3 ^ e3 := by
  subst hN
  have h1ne : p1 ^ e1 ≠ 0 := pow_ne_zero e1 hp1.ne_zero
  have h2ne : p2 ^ e2 ≠ 0 := pow_ne_zero e2 hp2.ne_zero
  have h3ne : p3 ^ e3 ≠ 0 := pow_ne_zero e3 hp3.ne_zero
  have hfac : ∀ r, (p1 ^ e1 * p2 ^ e2 * p3 ^ e3).factorization r =
      Finsupp.single p1 e1 r + Finsupp.single p2 e2 r + Finsupp.single p3 e3 r := by
    intro r
    rw [Nat.factorization_mul (mul_ne_zero h1ne h2ne) h3ne,
      Nat.factorization_mul h1ne h2ne]
    simp [hp1.factorization_pow, hp2.factorization_pow, hp3.factorization_pow]
  have hp_cases : p = p1 ∨ p = p2 ∨ p = p3 := by
    rcases hp.dvd_mul.mp hdvd with h12dvd | h3dvd
    · rcases hp.dvd_mul.mp h12dvd with h1dvd | h2dvd
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp1).mp (hp.dvd_of_dvd_pow h1dvd))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hp2).mp (hp.dvd_of_dvd_pow h2dvd)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hp3).mp (hp.dvd_of_dvd_pow h3dvd)))
  rcases hp_cases with rfl | rfl | rfl
  · left
    rw [hfac p]
    simp [h12, h13]
  · right
    left
    rw [hfac p]
    simp [h12.symm, h23]
  · right
    right
    rw [hfac p]
    simp [h13.symm, h23.symm]
theorem psl2_sylow_arith_suff (q : ℕ) (hq : q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ))
    (p : ℕ) (hp : Nat.Prime p) (hdvd : p ∣ psl2_order q) :
    let d := p ^ (psl2_order q).factorization p
    d = q ∨
    (q ∈ ({4, 7, 8} : Finset ℕ) ∧ d = q + 1) ∨
    (q ∈ ({5, 9, 17} : Finset ℕ) ∧ d = (q + 1) / 2) ∨
    (q ∈ ({4, 5, 8, 9, 17} : Finset ℕ) ∧ d = q - 1) ∨
    (q = 7 ∧ d = 3) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · have hord : psl2_order 4 = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
  · have hord : psl2_order 5 = 2 ^ 2 * 3 ^ 1 * 5 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
  · have hord : psl2_order 7 = 2 ^ 3 * 3 ^ 1 * 7 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
  · have hord : psl2_order 8 = 2 ^ 3 * 3 ^ 2 * 7 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
  · have hord : psl2_order 9 = 2 ^ 3 * 3 ^ 2 * 5 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
  · have hord : psl2_order 17 = 2 ^ 4 * 3 ^ 2 * 17 ^ 1 := by
      unfold psl2_order
      norm_num
    rcases c1 hord hp (by norm_num) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) hdvd with hd | hd | hd <;> simp [hd]
end MO232254_C

namespace MO232254_D
abbrev HasDegree (G : Type) [Group G] (d : ℕ) : Prop :=
  0 < d ∧ ∃ ρ : Representation ℂ G (Fin d → ℂ),
    ∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ (g : G) (v : Fin d → ℂ), v ∈ W → ρ g v ∈ W) →
      W = ⊥ ∨ W = ⊤
abbrev HasSylowDegrees (G : Type) [Group G] : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ Nat.card G →
    HasDegree G (p ^ (Nat.card G).factorization p)
theorem hasSylowDegrees_of_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (hG : HasSylowDegrees G) : HasSylowDegrees H := by
  have hcard : Nat.card H = Nat.card G := Nat.card_congr e.toEquiv.symm
  intro p hp hdvd
  rw [hcard] at hdvd ⊢
  obtain ⟨hd, ρ, hirr⟩ := hG p hp hdvd
  refine ⟨hd, ρ.comp e.symm.toMonoidHom, fun W hW => ?_⟩
  apply hirr W
  intro g v hv
  have h := hW (e g) v hv
  simpa using h
def d63 {F : Type*} [Field F] [DecidableEq F] :
    Matrix.SpecialLinearGroup (Fin 2) F ≃ { p : F × F // p ≠ (0, 0) } × F where
  toFun g :=
    (⟨(g.1 0 0, g.1 1 0), by
        intro h
        have h0 : g.1 0 0 = 0 := congrArg Prod.fst h
        have h1 : g.1 1 0 = 0 := congrArg Prod.snd h
        have hdet := g.2
        rw [Matrix.det_fin_two, h0, h1] at hdet
        simp at hdet⟩,
      if g.1 0 0 ≠ 0 then g.1 0 1 else g.1 1 1)
  invFun p :=
    ⟨if p.1.1.1 ≠ 0 then
        !![p.1.1.1, p.2; p.1.1.2, (1 + p.2 * p.1.1.2) / p.1.1.1]
      else
        !![0, -p.1.1.2⁻¹; p.1.1.2, p.2], by
      split_ifs with ha
      · rw [Matrix.det_fin_two_of]
        field_simp [ha]
        ring
      · have hc : p.1.1.2 ≠ 0 := by
          intro hc
          apply p.1.2
          exact Prod.ext (not_not.mp ha) hc
        rw [Matrix.det_fin_two_of]
        simp [inv_mul_cancel₀ hc]⟩
  left_inv g := by
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    apply Subtype.ext
    ext i j
    dsimp only
    split_ifs with ha
    · fin_cases i <;> fin_cases j <;> simp
      field_simp [ha]
      linear_combination -hdet
    · push Not at ha
      have hdet' : -(g.1 0 1 * g.1 1 0) = 1 := by simpa [ha] using hdet
      have hc : g.1 1 0 ≠ 0 := by
        intro hc
        rw [hc, mul_zero, neg_zero] at hdet'
        exact zero_ne_one hdet'
      fin_cases i <;> fin_cases j <;> simp [ha]
      field_simp [hc]
      linear_combination hdet'
  right_inv p := by
    rcases p with ⟨⟨⟨a, c⟩, hac⟩, t⟩
    by_cases ha : a ≠ 0
    · simp [ha]
    · push Not at ha
      simp [ha]
lemma d39 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = (Fintype.card F ^ 2 - 1) * Fintype.card F := by
  rw [Nat.card_congr (d63 (F := F)), Nat.card_eq_fintype_card, Fintype.card_prod]
  congr 1
  simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, sq]
lemma d14
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* Equiv.Perm α)
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    Equiv.Perm.sign (φ g) = 1 := by
  let s : Matrix.SpecialLinearGroup (Fin 2) F →* ℤˣ := Equiv.Perm.sign.comp φ
  have hle : commutator (Matrix.SpecialLinearGroup (Fin 2) F) ≤ s.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change s (x * y * x⁻¹ * y⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (s x) (s y), mul_inv_cancel_right, mul_inv_cancel]
  have htop : commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
    Matrix.SL2.commutator_eq_top ha hasq
  rw [htop] at hle
  exact hle (Subgroup.mem_top g)
def d25
    {F : Type*} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* Equiv.Perm α) :
    Matrix.SpecialLinearGroup (Fin 2) F →* alternatingGroup α where
  toFun g := ⟨φ g, Equiv.Perm.mem_alternatingGroup.mpr
    (d14 ha hasq φ g)⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' g h := Subtype.ext (map_mul φ g h)
structure F4 where
  a : ZMod 2
  b : ZMod 2
  deriving DecidableEq
def d58 : F4 ≃ ZMod 2 × ZMod 2 where
  toFun x := (x.a, x.b)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype F4 := Fintype.ofEquiv (ZMod 2 × ZMod 2) d58.symm
lemma d50 : Fintype.card F4 = 4 := by
  rw [Fintype.card_congr d58, Fintype.card_prod, ZMod.card]
instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Sub F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul F4 := ⟨fun x y =>
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv F4 := ⟨fun x => ⟨x.a + x.b, x.b⟩⟩
instance : Field F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _
def d12 {F : Type*} [Field F] [DecidableEq F] (a b c d : F) :
    Option F → Option F
  | none => if c = 0 then none else some (a / c)
  | some x => if c * x + d = 0 then none else some ((a * x + b) / (c * x + d))
lemma d44 {F : Type*} [Field F] [DecidableEq F]
    (a b c d e f k l : F) (hdet_h : e * l - f * k = 1) (z : Option F) :
    d12 (a * e + b * k) (a * f + b * l) (c * e + d * k) (c * f + d * l) z =
      d12 a b c d (d12 e f k l z) := by
  cases z with
  | none =>
    simp only [d12]
    by_cases hk : k = 0
    · have he : e ≠ 0 := by
        intro he
        rw [he, hk] at hdet_h
        simp at hdet_h
      simp only [hk, ↓reduceIte, mul_zero, add_zero]
      by_cases hc : c = 0
      · simp [hc]
      · have hce : c * e ≠ 0 := mul_ne_zero hc he
        simp only [hce, hc, ↓reduceIte, Option.some.injEq]
        field_simp [hc, he]
    · simp only [hk, ↓reduceIte]
      have hden : c * (e / k) + d = (c * e + d * k) / k := by field_simp [hk]
      have hnum : a * (e / k) + b = (a * e + b * k) / k := by field_simp [hk]
      rw [hden, hnum]
      by_cases hcedk : c * e + d * k = 0
      · simp [hcedk]
      · have hcedk' : (c * e + d * k) / k ≠ 0 := div_ne_zero hcedk hk
        simp only [hcedk, hcedk', ↓reduceIte, Option.some.injEq]
        field_simp [hk, hcedk]
  | some x =>
    set u := e * x + f
    set v := k * x + l
    have huv_eq : (a * e + b * k) * x + (a * f + b * l) = a * u + b * v := by ring
    have huv_den : (c * e + d * k) * x + (c * f + d * l) = c * u + d * v := by ring
    have hu' : e * x + f = u := rfl
    have hv' : k * x + l = v := rfl
    simp only [d12]
    rw [huv_eq, huv_den, hu', hv']
    by_cases hv : v = 0
    · have hu : u ≠ 0 := by
        intro hu
        have : -k * u + e * v = 1 := by linear_combination hdet_h
        rw [hu, hv] at this
        simp at this
      simp only [hv, ↓reduceIte, mul_zero, add_zero]
      by_cases hc : c = 0
      · simp [hc]
      · have hcu : c * u ≠ 0 := mul_ne_zero hc hu
        simp only [hcu, hc, ↓reduceIte, Option.some.injEq]
        field_simp [hc, hu]
    · simp only [hv, ↓reduceIte]
      have hden : c * (u / v) + d = (c * u + d * v) / v := by field_simp [hv]
      have hnum : a * (u / v) + b = (a * u + b * v) / v := by field_simp [hv]
      rw [hden, hnum]
      by_cases hcd : c * u + d * v = 0
      · simp [hcd]
      · have hcd' : (c * u + d * v) / v ≠ 0 := div_ne_zero hcd hv
        simp only [hcd, hcd', ↓reduceIte, Option.some.injEq]
        field_simp [hv, hcd]
def d9 {F : Type*} [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) (z : Option F) : Option F :=
  d12 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) z
lemma d27 {F : Type*} [Field F] [DecidableEq F] (z : Option F) :
    d9 (1 : Matrix.SpecialLinearGroup (Fin 2) F) z = z := by
  cases z with
  | none => simp [d9, d12]
  | some x => simp [d9, d12]
lemma d26 {F : Type*} [Field F] [DecidableEq F]
    (g h : Matrix.SpecialLinearGroup (Fin 2) F) (z : Option F) :
    d9 (g * h) z = d9 g (d9 h z) := by
  have hdet_h : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
    have := h.2
    rwa [Matrix.det_fin_two] at this
  have h00 : (g * h).1 0 0 = g.1 0 0 * h.1 0 0 + g.1 0 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (g * h).1 0 1 = g.1 0 0 * h.1 0 1 + g.1 0 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (g * h).1 1 0 = g.1 1 0 * h.1 0 0 + g.1 1 1 * h.1 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (g * h).1 1 1 = g.1 1 0 * h.1 0 1 + g.1 1 1 * h.1 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold d9
  rw [h00, h01, h10, h11]
  exact d44 _ _ _ _ _ _ _ _ hdet_h z
def d57 {F : Type*} [Field F] [DecidableEq F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) : Equiv.Perm (Option F) where
  toFun := d9 g
  invFun := d9 g⁻¹
  left_inv x := by rw [← d26, inv_mul_cancel, d27]
  right_inv x := by rw [← d26, mul_inv_cancel, d27]
def d47 {F : Type*} [Field F] [DecidableEq F] :
    Matrix.SpecialLinearGroup (Fin 2) F →* Equiv.Perm (Option F) where
  toFun := d57
  map_one' := Equiv.ext d27
  map_mul' g h := Equiv.ext (d26 g h)
lemma d28 :
    Function.Injective (d47 (F := F4)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hact : ∀ z : Option F4, d9 g z = z := fun z =>
    Equiv.Perm.congr_fun hg z
  have hnone := hact none
  have hc : g.1 1 0 = 0 := by
    by_contra hc
    simp [d9, d12, hc] at hnone
  have hdet := g.2
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
  have hd : g.1 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hzero := hact (some 0)
  have hb : g.1 0 1 = 0 := by
    simp [d9, d12, hc, hd] at hzero
    exact hzero
  have hone := hact (some 1)
  have had : g.1 0 0 = g.1 1 1 := by
    simp [d9, d12, hc, hb, hd] at hone
    exact (div_eq_one_iff_eq hd).mp hone
  have ha2 : g.1 0 0 ^ 2 = 1 := by
    rw [← had] at hdet
    rw [sq]
    exact hdet
  have hsq_eq_one : ∀ x : F4, x ^ 2 = 1 → x = 1 := by decide
  have ha1 : g.1 0 0 = 1 := hsq_eq_one _ ha2
  have hd1 : g.1 1 1 = 1 := had.symm.trans ha1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
lemma d30 :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F4) = ⊥ := by
  ext g
  rw [Subgroup.mem_bot, Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hsc⟩
    have hsq : ∀ x : F4, x ^ 2 = 1 → x = 1 := by decide
    have hr1 : r = 1 := hsq r hr
    subst hr1
    ext i j
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F4 => M i j) hsc.symm
    fin_cases i <;> fin_cases j <;> simpa using this
  · rintro rfl
    exact ⟨1, one_pow 2, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
theorem exists_f4_iso_a5 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4 ∧
      Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F ≃* alternatingGroup (Fin 5)) := by
  refine ⟨F4, inferInstance, inferInstance, d50, ?_⟩
  have hw : (⟨0, 1⟩ : F4) ≠ 0 := by decide
  have hw2 : (⟨0, 1⟩ : F4) ^ 2 ≠ 1 := by decide
  let φ : Matrix.SpecialLinearGroup (Fin 2) F4 →* alternatingGroup (Option F4) :=
    d25 hw hw2 (d47 (F := F4))
  have hφ_inj : Function.Injective φ := fun x y hxy =>
    d28 (congrArg Subtype.val hxy)
  have hcardOpt : Fintype.card (Option F4) = Fintype.card (Fin 5) := by
    rw [Fintype.card_option, d50, Fintype.card_fin]
  let eOpt : Option F4 ≃ Fin 5 := Fintype.equivOfCardEq hcardOpt
  let ψ1 : Matrix.SpecialLinearGroup (Fin 2) F4 →* alternatingGroup (Fin 5) :=
    eOpt.altCongrHom.toMonoidHom.comp φ
  have hψ1_inj : Function.Injective ψ1 :=
    eOpt.altCongrHom.injective.comp hφ_inj
  let eBot : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F4 ≃*
      Matrix.SpecialLinearGroup (Fin 2) F4 :=
    (QuotientGroup.quotientMulEquivOfEq d30).trans
      (QuotientGroup.quotientBot)
  let ψ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F4 →* alternatingGroup (Fin 5) :=
    ψ1.comp eBot.toMonoidHom
  have hψ_inj : Function.Injective ψ := hψ1_inj.comp eBot.injective
  have hcard_lhs : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F4) = 60 := by
    rw [Nat.card_congr eBot.toEquiv, d39, d50]
    decide
  have hcard_rhs : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hψ_bij : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_lhs.trans hcard_rhs.symm⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq
lemma F9.mk_ext {x y : F9} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  congr
def d59 : F9 ≃ ZMod 3 × ZMod 3 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype F9 := Fintype.ofEquiv (ZMod 3 × ZMod 3) d59.symm
lemma d61 : Fintype.card F9 = 9 := by
  rw [Fintype.card_congr d59, Fintype.card_prod, ZMod.card]
instance : Zero F9 := ⟨⟨0, 0⟩⟩
instance : One F9 := ⟨⟨1, 0⟩⟩
instance : Add F9 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F9 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F9 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F9 := ⟨fun x y =>
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Inv F9 := ⟨fun x =>
  let n := x.re * x.re + x.im * x.im
  ⟨x.re * n, -x.im * n⟩⟩
@[simp] private lemma F9.zero_re : (0 : F9).re = 0 := rfl
@[simp] private lemma F9.zero_im : (0 : F9).im = 0 := rfl
@[simp] private lemma F9.one_re : (1 : F9).re = 1 := rfl
@[simp] private lemma F9.one_im : (1 : F9).im = 0 := rfl
@[simp] private lemma F9.add_re (x y : F9) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma F9.add_im (x y : F9) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma F9.neg_re (x : F9) : (-x).re = -x.re := rfl
@[simp] private lemma F9.neg_im (x : F9) : (-x).im = -x.im := rfl
@[simp] private lemma F9.sub_re (x y : F9) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma F9.sub_im (x y : F9) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma F9.mul_re (x y : F9) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma F9.mul_im (x y : F9) : (x * y).im = x.re * y.im + x.im * y.re := rfl
instance : Field F9 where
  add_assoc a b c := by apply F9.mk_ext <;> simp <;> ring
  zero_add a := by apply F9.mk_ext <;> simp
  add_zero a := by apply F9.mk_ext <;> simp
  add_comm a b := by apply F9.mk_ext <;> simp <;> ring
  neg_add_cancel a := by apply F9.mk_ext <;> simp
  mul_assoc a b c := by apply F9.mk_ext <;> simp <;> ring
  one_mul a := by apply F9.mk_ext <;> simp
  mul_one a := by apply F9.mk_ext <;> simp
  mul_comm a b := by apply F9.mk_ext <;> simp <;> ring
  left_distrib a b c := by apply F9.mk_ext <;> simp <;> ring
  right_distrib a b c := by apply F9.mk_ext <;> simp <;> ring
  zero_mul a := by apply F9.mk_ext <;> simp
  mul_zero a := by apply F9.mk_ext <;> simp
  sub_eq_add_neg a b := by apply F9.mk_ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  qsmul := _
def d62 (x : F9) : F9 := ⟨x.re, -x.im⟩
@[simp] private lemma conjF9_re (x : F9) : (d62 x).re = x.re := rfl
@[simp] private lemma conjF9_im (x : F9) : (d62 x).im = -x.im := rfl
abbrev d11 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
def keyH (t : d11) : ℕ :=
  t.1.val * 27 + t.2.1.val * 9 + t.2.2.1.val * 3 + t.2.2.2.val
lemma d40 : Function.Injective keyH := by
  rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ h
  simp only [keyH] at h
  have ha1 := ZMod.val_lt a1
  have hb1 := ZMod.val_lt b1
  have hc1 := ZMod.val_lt c1
  have hd1 := ZMod.val_lt d1
  have ha2 := ZMod.val_lt a2
  have hb2 := ZMod.val_lt b2
  have hc2 := ZMod.val_lt c2
  have hd2 := ZMod.val_lt d2
  have ha : a1 = a2 := ZMod.val_injective 3 (by omega)
  have hb : b1 = b2 := ZMod.val_injective 3 (by omega)
  have hc : c1 = c2 := ZMod.val_injective 3 (by omega)
  have hd : d1 = d2 := ZMod.val_injective 3 (by omega)
  subst ha; subst hb; subst hc; subst hd; rfl
def d41 (t : d11) : d11 :=
  if keyH t ≤ keyH (-t) then t else -t
lemma d60 (t : d11) : d41 (-t) = d41 t := by
  simp only [d41, neg_neg]
  by_cases heq : keyH t = keyH (-t)
  · have ht : t = -t := d40 heq
    simp [← ht]
  · by_cases hle : keyH t ≤ keyH (-t)
    · have hgt : ¬ keyH (-t) ≤ keyH t := by omega
      simp [hle, hgt]
    · have hlt : keyH (-t) ≤ keyH t := by omega
      simp [hle, hlt]
lemma d18 (t : d11) : d41 t = t ∨ d41 t = -t := by
  unfold d41
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
def d6 (t : d11) : Matrix (Fin 2) (Fin 2) F9 :=
  !![⟨t.1, 0⟩, ⟨t.2.2.1, t.2.2.2⟩; ⟨t.2.2.1, -t.2.2.2⟩, ⟨t.2.1, 0⟩]
def d8 (M : Matrix (Fin 2) (Fin 2) F9) : d11 :=
  ((M 0 0).re, (M 1 1).re, (M 0 1).re, (M 0 1).im)
def d0 (A : Matrix (Fin 2) (Fin 2) F9) : Matrix (Fin 2) (Fin 2) F9 :=
  Matrix.of fun i j => d62 (A j i)
def actH (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) : d11 :=
  d8 (g.1 * d6 t * d0 g.1)
lemma d3 (t : d11) : d8 (d6 t) = t := rfl
lemma d5 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) :
    d6 (actH g t) = g.1 * d6 t * d0 g.1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply F9.mk_ext <;> simp [actH, d6, d8, d0, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring)
lemma d33 : d0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> (apply F9.mk_ext <;> simp [d0])
lemma d32 (A B : Matrix (Fin 2) (Fin 2) F9) :
    d0 (A * B) = d0 B * d0 A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply F9.mk_ext <;> simp [d0, Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
lemma d64 (t : d11) :
    actH (1 : Matrix.SpecialLinearGroup (Fin 2) F9) t = t := by
  rw [← d3 (actH 1 t), d5]
  simp [d33, d3]
lemma d51 (g h : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) :
    actH (g * h) t = actH g (actH h t) := by
  rw [← d3 (actH (g * h) t), ← d3 (actH g (actH h t))]
  apply congrArg d8
  rw [d5, d5, d5, Matrix.SpecialLinearGroup.coe_mul,
    d32]
  simp only [Matrix.mul_assoc]
lemma d34 (t : d11) : d6 (-t) = -d6 t := by
  ext i j
  fin_cases i <;> fin_cases j <;> (apply F9.mk_ext <;> simp [d6])
lemma d36 (t₁ t₂ : d11) : d6 (t₁ + t₂) = d6 t₁ + d6 t₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> (apply F9.mk_ext <;> simp [d6] <;> ring)
lemma d29 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) :
    actH g (-t) = -actH g t := by
  rw [← d3 (actH g (-t)), ← d3 (-actH g t)]
  congr 1
  rw [d5, d34, d34, d5]
  simp
lemma d46 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t₁ t₂ : d11) :
    actH g (t₁ + t₂) = actH g t₁ + actH g t₂ := by
  rw [← d3 (actH g (t₁ + t₂)),
    ← d3 (actH g t₁ + actH g t₂)]
  congr 1
  rw [d5, d36, d36, d5, d5]
  simp [Matrix.mul_add, Matrix.add_mul]
lemma d53 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t₁ t₂ : d11) :
    actH g (t₁ - t₂) = actH g t₁ - actH g t₂ := by
  rw [sub_eq_add_neg, d46, d29, ← sub_eq_add_neg]
def actL (g : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) : d11 :=
  d41 (actH g t)
lemma d54 {t : d11} (ht : d41 t = t) :
    actL (1 : Matrix.SpecialLinearGroup (Fin 2) F9) t = t := by
  simp [actL, d64, ht]
lemma d52 (g h : Matrix.SpecialLinearGroup (Fin 2) F9) (t : d11) :
    actL (g * h) t = actL g (actL h t) := by
  simp only [actL]
  rcases d18 (actH h t) with hpos | hneg
  · rw [hpos, d51]
  · rw [hneg, d29, d60, d51]
def d19 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (A : Finset d11) : Finset d11 :=
  A.image (actL g)
lemma d37 {A : Finset d11} (hA : ∀ t ∈ A, d41 t = t) :
    d19 (1 : Matrix.SpecialLinearGroup (Fin 2) F9) A = A := by
  ext x
  simp only [d19, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [d54 (hA t ht)]
  · intro hx
    exact ⟨x, hx, d54 (hA x hx)⟩
lemma d38 (g h : Matrix.SpecialLinearGroup (Fin 2) F9) (A : Finset d11) :
    d19 (g * h) A = d19 g (d19 h A) := by
  ext x
  simp only [d19, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨actL h t, ⟨t, ht, rfl⟩, (d52 g h t).symm⟩
  · rintro ⟨y, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, d52 g h t⟩
def d15 : Fin 6 → Finset d11
  | 0 => {(0,0,0,1), (0,1,0,1), (1,0,0,1), (1,1,1,1), (1,1,2,1)}
  | 1 => {(0,0,0,1), (0,1,0,2), (1,0,0,2), (1,1,1,2), (1,1,2,2)}
  | 2 => {(0,0,1,0), (0,1,1,0), (1,0,1,0), (1,1,1,1), (1,1,1,2)}
  | 3 => {(0,0,1,0), (0,1,2,0), (1,0,2,0), (1,1,2,1), (1,1,2,2)}
  | 4 => {(0,1,0,1), (0,1,0,2), (1,0,1,0), (1,0,2,0), (1,2,0,0)}
  | 5 => {(0,1,1,0), (0,1,2,0), (1,0,0,1), (1,0,0,2), (1,2,0,0)}
lemma d24 : ∀ k : Fin 6, ∀ t ∈ d15 k, d41 t = t := by decide
lemma d21 : Function.Injective d15 := by decide
def u1F9 : Matrix.SpecialLinearGroup (Fin 2) F9 :=
  ⟨!![1, 1; 0, 1], by decide⟩
def uiF9 : Matrix.SpecialLinearGroup (Fin 2) F9 :=
  ⟨!![1, ⟨0, 1⟩; 0, 1], by decide⟩
def wF9 : Matrix.SpecialLinearGroup (Fin 2) F9 :=
  ⟨!![0, -1; 1, 0], by decide⟩
def d66 : Equiv.Perm (Fin 6) where
  toFun := ![0, 1, 3, 4, 2, 5]
  invFun := ![0, 1, 4, 2, 3, 5]
  left_inv := by decide
  right_inv := by decide
def d65 : Equiv.Perm (Fin 6) where
  toFun := ![1, 5, 2, 3, 4, 0]
  invFun := ![5, 0, 2, 3, 4, 1]
  left_inv := by decide
  right_inv := by decide
def d67 : Equiv.Perm (Fin 6) where
  toFun := ![0, 1, 3, 2, 5, 4]
  invFun := ![0, 1, 3, 2, 5, 4]
  left_inv := by decide
  right_inv := by decide
lemma d48 : ∀ k : Fin 6, d19 u1F9 (d15 k) = d15 (d66 k) := by decide
lemma d49 : ∀ k : Fin 6, d19 uiF9 (d15 k) = d15 (d65 k) := by decide
lemma d55 : ∀ k : Fin 6, d19 wF9 (d15 k) = d15 (d67 k) := by decide
def d16 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F9) where
  carrier := { g | ∃ σ : Equiv.Perm (Fin 6), ∀ k : Fin 6, d19 g (d15 k) = d15 (σ k) }
  one_mem' := ⟨1, fun k => d37 (d24 k)⟩
  mul_mem' := by
    rintro g h ⟨σg, hσg⟩ ⟨σh, hσh⟩
    refine ⟨σg * σh, fun k => ?_⟩
    rw [d38, hσh, hσg]
    rfl
  inv_mem' := by
    rintro g ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun k => ?_⟩
    have h1 := d38 g⁻¹ g (d15 (σ⁻¹ k))
    rw [inv_mul_cancel, d37 (d24 (σ⁻¹ k)), hσ] at h1
    simpa using h1.symm
lemma d17 :
    u1F9 = Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F9) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u1F9, Matrix.SpecialLinearGroup.transvection_coe]
lemma d20 :
    uiF9 = Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (⟨0, 1⟩ : F9) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uiF9, Matrix.SpecialLinearGroup.transvection_coe]
lemma d22 (c : F9) :
    Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c =
      wF9 * Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-c) * wF9⁻¹ := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.SpecialLinearGroup.transvection_coe]
  have hu : (1 : Matrix (Fin 2) (Fin 2) F9) + Matrix.single 0 1 (-c) = !![1, -c; 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hl : (1 : Matrix (Fin 2) (Fin 2) F9) + Matrix.single 1 0 c = !![1, 0; c, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hu, hl]
  have hw : wF9.1 = !![0, -1; 1, 0] := rfl
  have hwinv : (⟨![![wF9.1 1 1, -wF9.1 0 1], ![-wF9.1 1 0, wF9.1 0 0]],
      Matrix.SpecialLinearGroup.SL2_inv_expl_det wF9⟩ :
      Matrix.SpecialLinearGroup (Fin 2) F9).1 = !![0, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [wF9]
  rw [hwinv, hw, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
lemma d42 (g : Matrix.SpecialLinearGroup (Fin 2) F9) : g ∈ d16 := by
  have hu1 : u1F9 ∈ d16 := ⟨d66, d48⟩
  have hui : uiF9 ∈ d16 := ⟨d65, d49⟩
  have hw : wF9 ∈ d16 := ⟨d67, d55⟩
  have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hupper : ∀ c : F9,
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c ∈ d16 := by
    rintro ⟨a, b⟩
    have hsplit : (⟨a, b⟩ : F9) = (⟨a, 0⟩ : F9) + ⟨0, b⟩ := by apply F9.mk_ext <;> simp
    rw [hsplit, Matrix.SpecialLinearGroup.transvection_add]
    refine d16.mul_mem ?_ ?_
    · rcases hz3 a with rfl | rfl | rfl
      · change Matrix.SpecialLinearGroup.transvection zero_ne_one (0 : F9) ∈ d16
        rw [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        exact d16.one_mem
      · change Matrix.SpecialLinearGroup.transvection zero_ne_one (1 : F9) ∈ d16
        rw [← d17]
        exact hu1
      · have h2 : (⟨2, 0⟩ : F9) = -1 := by decide
        rw [h2, ← Matrix.SpecialLinearGroup.transvection_inv, ← d17]
        exact d16.inv_mem hu1
    · rcases hz3 b with rfl | rfl | rfl
      · change Matrix.SpecialLinearGroup.transvection zero_ne_one (0 : F9) ∈ d16
        rw [Matrix.SpecialLinearGroup.transvection_coeff_zero]
        exact d16.one_mem
      · rw [← d20]
        exact hui
      · have h2 : (⟨0, 2⟩ : F9) = -(⟨0, 1⟩ : F9) := by decide
        rw [h2, ← Matrix.SpecialLinearGroup.transvection_inv, ← d20]
        exact d16.inv_mem hui
  have hlower : ∀ c : F9,
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c ∈ d16 := by
    intro c
    rw [d22]
    exact d16.mul_mem (d16.mul_mem hw (hupper (-c))) (d16.inv_mem hw)
  refine Matrix.SL2.transvection_induction (P := (· ∈ d16)) ?_ (fun _ _ => d16.mul_mem) g
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hupper c
  · exact hlower c
  · exact absurd rfl hij
noncomputable def d43 (g : Matrix.SpecialLinearGroup (Fin 2) F9) :
    Equiv.Perm (Fin 6) :=
  Classical.choose (d42 g)
lemma d13 (g : Matrix.SpecialLinearGroup (Fin 2) F9) (k : Fin 6) :
    d19 g (d15 k) = d15 (d43 g k) :=
  Classical.choose_spec (d42 g) k
noncomputable def d56 :
    Matrix.SpecialLinearGroup (Fin 2) F9 →* Equiv.Perm (Fin 6) where
  toFun := d43
  map_one' := by
    refine Equiv.ext fun k => ?_
    apply d21
    rw [← d13, d37 (d24 k)]
    rfl
  map_mul' g h := by
    refine Equiv.ext fun k => ?_
    apply d21
    rw [← d13, d38, d13, d13]
    rfl
def d10 : Matrix.SpecialLinearGroup (Fin 2) F9 :=
  ⟨!![-1, 0; 0, -1], by decide⟩
lemma d7 (g : Matrix.SpecialLinearGroup (Fin 2) F9) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9) ↔ g = 1 ∨ g = d10 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  constructor
  · rintro ⟨r, hr, hsc⟩
    have hsq : ∀ x : F9, x ^ 2 = 1 → x = 1 ∨ x = -1 := by decide
    rcases hsq r hr with rfl | rfl
    · left
      ext i j
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F9 => M i j) hsc.symm
      fin_cases i <;> fin_cases j <;> simpa using this
    · right
      ext i j
      have := congrArg (fun M : Matrix (Fin 2) (Fin 2) F9 => M i j) hsc.symm
      fin_cases i <;> fin_cases j <;> simpa [d10] using this
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    · exact ⟨-1, by decide, by ext i j; fin_cases i <;> fin_cases j <;> simp [d10]⟩
lemma d35 :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9)) = 2 := by
  have hne : (1 : Matrix.SpecialLinearGroup (Fin 2) F9) ≠ d10 := by
    intro h
    have := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) F9 => M.1 0 0) h
    revert this
    decide
  let e : Bool ≃ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9) :=
    { toFun := fun b =>
        if b then ⟨1, (d7 1).mpr (Or.inl rfl)⟩
        else ⟨d10, (d7 d10).mpr (Or.inr rfl)⟩
      invFun := fun z => decide (z.1 = 1)
      left_inv := fun b => by
        cases b
        · simp [hne.symm]
        · simp
      right_inv := fun z => by
        rcases (d7 z.1).mp z.2 with hz | hz
        · apply Subtype.ext
          simp [hz]
        · apply Subtype.ext
          simp [hz, hne.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
lemma d45 (t : d11) : actH d10 t = t := by
  rw [← d3 (actH d10 t), d5]
  have h1 : d10.1 = -(1 : Matrix (Fin 2) (Fin 2) F9) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d10]
  have h2 : d0 d10.1 = -(1 : Matrix (Fin 2) (Fin 2) F9) := by
    ext i j; fin_cases i <;> fin_cases j <;> (apply F9.mk_ext <;> simp [d0, d10])
  rw [h2, h1]
  simp [d3]
lemma d23
    {g : Matrix.SpecialLinearGroup (Fin 2) F9}
    (hg : g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9)) :
    d56 g = 1 := by
  rcases (d7 g).mp hg with rfl | rfl
  · exact map_one d56
  · refine Equiv.ext fun k => ?_
    apply d21
    change d15 (d43 d10 k) = d15 ((1 : Equiv.Perm (Fin 6)) k)
    rw [← d13]
    have hact : d19 d10 (d15 k) = d15 k := by
      ext x
      simp only [d19, Finset.mem_image, actL, d45]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rwa [d24 k t ht]
      · intro hx
        exact ⟨x, hx, d24 k x hx⟩
    simpa using hact
lemma d4
    {g : Matrix.SpecialLinearGroup (Fin 2) F9}
    (hg : ∀ k : Fin 6, d19 g (d15 k) = d15 k)
    {k l : Fin 6} {t : d11}
    (hinter : d15 k ∩ d15 l = {t}) :
    actH g t = t ∨ actH g t = -t := by
  have ht_mem : t ∈ d15 k ∩ d15 l := by rw [hinter]; exact Finset.mem_singleton_self t
  rw [Finset.mem_inter] at ht_mem
  have h1 : actL g t ∈ d15 k := by
    rw [← hg k]
    exact Finset.mem_image_of_mem (actL g) ht_mem.1
  have h2 : actL g t ∈ d15 l := by
    rw [← hg l]
    exact Finset.mem_image_of_mem (actL g) ht_mem.2
  have h3 : actL g t ∈ d15 k ∩ d15 l := Finset.mem_inter.mpr ⟨h1, h2⟩
  rw [hinter, Finset.mem_singleton] at h3
  rcases d18 (actH g t) with hpos | hneg
  · left; exact hpos.symm.trans h3
  · right
    have h4 : -actH g t = t := hneg.symm.trans h3
    exact neg_eq_iff_eq_neg.mp h4
lemma d31
    {g : Matrix.SpecialLinearGroup (Fin 2) F9} (hg : d56 g = 1) :
    g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9) := by
  have hfix : ∀ k : Fin 6, d19 g (d15 k) = d15 k := by
    intro k
    have := d13 g k
    change d19 g (d15 k) = d15 (d56 g k) at this
    simpa [hg] using this
  have ht1 : actH g (0, 0, 0, 1) = (0, 0, 0, 1) ∨ actH g (0, 0, 0, 1) = -(0, 0, 0, 1) :=
    d4 hfix (k := 0) (l := 1) (by decide)
  have ht4 : actH g (0, 1, 0, 1) = (0, 1, 0, 1) ∨ actH g (0, 1, 0, 1) = -(0, 1, 0, 1) :=
    d4 hfix (k := 0) (l := 4) (by decide)
  have ht4' : actH g (0, 1, 0, 2) = (0, 1, 0, 2) ∨ actH g (0, 1, 0, 2) = -(0, 1, 0, 2) :=
    d4 hfix (k := 1) (l := 4) (by decide)
  have ht5 : actH g (1, 0, 0, 1) = (1, 0, 0, 1) ∨ actH g (1, 0, 0, 1) = -(1, 0, 0, 1) :=
    d4 hfix (k := 0) (l := 5) (by decide)
  have ht5' : actH g (1, 0, 0, 2) = (1, 0, 0, 2) ∨ actH g (1, 0, 0, 2) = -(1, 0, 0, 2) :=
    d4 hfix (k := 1) (l := 5) (by decide)
  have ht6 : actH g (1, 1, 1, 1) = (1, 1, 1, 1) ∨ actH g (1, 1, 1, 1) = -(1, 1, 1, 1) :=
    d4 hfix (k := 0) (l := 2) (by decide)
  have hE11 : actH g (0, 1, 0, 0) = (0, 1, 0, 0) ∨ actH g (0, 1, 0, 0) = -(0, 1, 0, 0) := by
    have hsub_eq : ((0, 1, 0, 1) : d11) - (0, 1, 0, 2) = -((0, 0, 0, 1) : d11) := by decide
    have hadd_eq : ((0, 1, 0, 1) : d11) + (0, 1, 0, 2) = -((0, 1, 0, 0) : d11) := by decide
    have hsub := d53 g (0, 1, 0, 1) (0, 1, 0, 2)
    rw [hsub_eq, d29] at hsub
    have hadd := d46 g (0, 1, 0, 1) (0, 1, 0, 2)
    rw [hadd_eq, d29] at hadd
    rcases ht4 with h4 | h4 <;> rcases ht4' with h4' | h4' <;> rcases ht1 with h1 | h1
    · left
      rw [h4, h4'] at hadd
      have hneg : -actH g (0, 1, 0, 0) = -((0, 1, 0, 0) : d11) :=
        hadd.trans (by decide)
      exact neg_inj.mp hneg
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · exfalso; rw [h4, h4', h1] at hsub; revert hsub; decide
    · right
      rw [h4, h4'] at hadd
      have hneg : -actH g (0, 1, 0, 0) = (0, 1, 0, 0) :=
        hadd.trans (by decide)
      exact neg_eq_iff_eq_neg.mp hneg
  have hE00 : actH g (1, 0, 0, 0) = (1, 0, 0, 0) ∨ actH g (1, 0, 0, 0) = -(1, 0, 0, 0) := by
    have hsub_eq : ((1, 0, 0, 1) : d11) - (1, 0, 0, 2) = -((0, 0, 0, 1) : d11) := by decide
    have hadd_eq : ((1, 0, 0, 1) : d11) + (1, 0, 0, 2) = -((1, 0, 0, 0) : d11) := by decide
    have hsub := d53 g (1, 0, 0, 1) (1, 0, 0, 2)
    rw [hsub_eq, d29] at hsub
    have hadd := d46 g (1, 0, 0, 1) (1, 0, 0, 2)
    rw [hadd_eq, d29] at hadd
    rcases ht5 with h5 | h5 <;> rcases ht5' with h5' | h5' <;> rcases ht1 with h1 | h1
    · left
      rw [h5, h5'] at hadd
      have hneg : -actH g (1, 0, 0, 0) = -((1, 0, 0, 0) : d11) :=
        hadd.trans (by decide)
      exact neg_inj.mp hneg
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · exfalso; rw [h5, h5', h1] at hsub; revert hsub; decide
    · right
      rw [h5, h5'] at hadd
      have hneg : -actH g (1, 0, 0, 0) = (1, 0, 0, 0) :=
        hadd.trans (by decide)
      exact neg_eq_iff_eq_neg.mp hneg
  have hnorm_zero : ∀ x : F9, x.re * x.re + x.im * x.im = 0 → x = 0 := by decide
  have hb : g.1 0 1 = 0 := by
    have h1 : (actH g (0, 1, 0, 0)).1 = 0 := by
      rcases hE11 with h | h
      · rw [h]
      · rw [h]; rfl
    have h2 : (actH g (0, 1, 0, 0)).1 =
        (g.1 0 1).re * (g.1 0 1).re + (g.1 0 1).im * (g.1 0 1).im := by
      simp [actH, d6, d8, d0, Matrix.mul_apply, Fin.sum_univ_two]
    exact hnorm_zero (g.1 0 1) (h2.symm.trans h1)
  have hc : g.1 1 0 = 0 := by
    have h1 : (actH g (1, 0, 0, 0)).2.1 = 0 := by
      rcases hE00 with h | h
      · rw [h]
      · rw [h]; rfl
    have h2 : (actH g (1, 0, 0, 0)).2.1 =
        (g.1 1 0).re * (g.1 1 0).re + (g.1 1 0).im * (g.1 1 0).im := by
      simp [actH, d6, d8, d0, Matrix.mul_apply, Fin.sum_univ_two]
    exact hnorm_zero (g.1 1 0) (h2.symm.trans h1)
  have hdet := g.2
  rw [Matrix.det_fin_two, hb, hc, zero_mul, sub_zero] at hdet
  have ha_ne : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
  have hdiag_t6 : ∀ a : F9, a ≠ 0 →
      (d8 (!![a, 0; 0, a⁻¹] * d6 (1, 1, 1, 1) *
        d0 !![a, 0; 0, a⁻¹]) = (1, 1, 1, 1) ∨
       d8 (!![a, 0; 0, a⁻¹] * d6 (1, 1, 1, 1) *
        d0 !![a, 0; 0, a⁻¹]) = -(1, 1, 1, 1)) →
      a = 1 ∨ a = -1 := by decide
  have hg_mat : g.1 = !![g.1 0 0, 0; 0, (g.1 0 0)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, hd_eq]
  have ht6' : d8 (!![g.1 0 0, 0; 0, (g.1 0 0)⁻¹] * d6 (1, 1, 1, 1) *
      d0 !![g.1 0 0, 0; 0, (g.1 0 0)⁻¹]) = (1, 1, 1, 1) ∨
      d8 (!![g.1 0 0, 0; 0, (g.1 0 0)⁻¹] * d6 (1, 1, 1, 1) *
      d0 !![g.1 0 0, 0; 0, (g.1 0 0)⁻¹]) = -(1, 1, 1, 1) := by
    rw [actH, hg_mat] at ht6
    exact ht6
  rw [d7]
  rcases hdiag_t6 (g.1 0 0) ha_ne ht6' with ha1 | ham1
  · left
    ext i j
    have hd1 : g.1 1 1 = 1 := by rw [hd_eq, ha1, inv_one]
    fin_cases i <;> fin_cases j <;> simp [ha1, hb, hc, hd1]
  · right
    ext i j
    have hdm1 : g.1 1 1 = -1 := by rw [hd_eq, ham1, inv_neg, inv_one]
    fin_cases i <;> fin_cases j <;> simp [ham1, hb, hc, hdm1, d10]
theorem exists_f9_iso_a6 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 9 ∧
      Nonempty (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F ≃* alternatingGroup (Fin 6)) := by
  refine ⟨F9, inferInstance, inferInstance, d61, ?_⟩
  have hi : (⟨0, 1⟩ : F9) ≠ 0 := by decide
  have hi2 : (⟨0, 1⟩ : F9) ^ 2 ≠ 1 := by decide
  let φAlt : Matrix.SpecialLinearGroup (Fin 2) F9 →* alternatingGroup (Fin 6) :=
    d25 hi hi2 d56
  have hcenter_le : Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9) ≤ φAlt.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    exact Subtype.ext (d23 hg)
  let ψ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F9 →* alternatingGroup (Fin 6) :=
    QuotientGroup.lift (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9)) φAlt hcenter_le
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    refine QuotientGroup.induction_on q (fun g hg => ?_) hq
    have hg1 : d56 g = 1 := congrArg Subtype.val hg
    rw [QuotientGroup.eq_one_iff]
    exact d31 hg1
  have hcard_sl : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F9) = 720 := by
    rw [d39, d61]
    decide
  have hcard_lhs : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F9) = 360 := by
    have hmul := Subgroup.index_mul_card
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9))
    rw [d35, hcard_sl] at hmul
    change (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F9)).index = 360
    omega
  have hcard_rhs : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hψ_bij : Function.Bijective ψ :=
    (Nat.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_lhs.trans hcard_rhs.symm⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩
end MO232254_D

theorem OMA.solution : type_of% @OMA.S_mo_232254.main := by
  have hpsl : ∀ (F : Type) [Field F] [Fintype F],
      let q := Fintype.card F
      4 ≤ q →
      (OMA.S_mo_232254.HasSylowDegrees (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ↔
        q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)) := by
    intro F _ _ q hq
    constructor
    · intro hsylow
      have hpp : IsPrimePow q := FiniteField.isPrimePow_card F
      have hord : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
          MO232254_C.psl2_order q := MO232254_B.card_psl2 F
      apply MO232254_C.psl2_sylow_arith_imp q hq hpp
      intro p hp hdvd
      have hdvd' : p ∣ Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) := hord.symm ▸ hdvd
      have hdeg := hsylow p hp hdvd'
      rw [hord] at hdeg
      exact MO232254_B.psl2_degree_dichotomy F hq _ hdeg
    · intro hmem p hp hdvd
      have hord : Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) =
          MO232254_C.psl2_order q := MO232254_B.card_psl2 F
      rw [hord] at hdvd ⊢
      rcases MO232254_C.psl2_sylow_arith_suff q hmem p hp hdvd with
        h | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hm, h⟩ | ⟨hq7, h⟩
      · rw [h]; exact MO232254_B.psl2_hasDegree_q F hq
      · rw [h]; exact MO232254_B.psl2_hasDegree_q_add_one F hm
      · rw [h]; exact MO232254_B.psl2_hasDegree_half_q_add_one F hm
      · rw [h]; exact MO232254_B.psl2_hasDegree_q_sub_one F hm
      · rw [h]; exact MO232254_B.psl2_hasDegree_three_of_seven F hq7
  refine ⟨?_, hpsl⟩
  intro n hn
  constructor
  · intro hsylow
    by_contra hne
    have h7 : 7 ≤ n := by omega
    exact MO232254_A.alternating_not_sylow_of_seven_le n h7 hsylow
  · rintro (rfl | rfl)
    · obtain ⟨F, _, _, hcard, ⟨e⟩⟩ := MO232254_D.exists_f4_iso_a5
      exact MO232254_D.hasSylowDegrees_of_mulEquiv e
        ((hpsl F (by omega)).2 (by rw [hcard]; decide))
    · obtain ⟨F, _, _, hcard, ⟨e⟩⟩ := MO232254_D.exists_f9_iso_a6
      exact MO232254_D.hasSylowDegrees_of_mulEquiv e
        ((hpsl F (by omega)).2 (by rw [hcard]; decide))
