import OMAStatements.S_mo_419631

open OMA.S_mo_419631
open Equiv Finset
open scoped BigOperators

namespace OMA.P_mo_419631

theorem lengths_coprime (r K : ℕ) (hK : r.factorial ∣ K) :
    Pairwise (fun i j : Fin r => Nat.Coprime (K*(i.val+1)+1) (K*(j.val+1)+1)) := by
  intro i j hij
  wlog h : i.val < j.val generalizing i j
  · exact (this hij.symm (by omega)).symm
  let a := K*(i.val+1)+1
  let b := K*(j.val+1)+1
  let g := Nat.gcd a b
  have ha : g ∣ a := Nat.gcd_dvd_left _ _
  have hb : g ∣ b := Nat.gcd_dvd_right _ _
  have he : (j.val+1)*a = (i.val+1)*b + (j.val-i.val) := by
    let t := j.val-i.val
    change (j.val+1)*(K*(i.val+1)+1) = (i.val+1)*(K*(j.val+1)+1) + t
    have hh : j.val = i.val + t := by dsimp [t]; omega
    rw [hh]
    ring
  have hd : g ∣ j.val-i.val := by
    have h₁ := dvd_mul_of_dvd_right ha (j.val+1)
    have h₂ := dvd_mul_of_dvd_right hb (i.val+1)
    rw [he] at h₁
    exact (Nat.dvd_add_iff_right h₂).mpr h₁
  have hk : g ∣ K := hd.trans ((Nat.dvd_factorial (by omega) (by omega)).trans hK)
  have h1 : g ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hk (i.val+1))).mpr ha
  exact Nat.dvd_one.mp h1

theorem finite_growth {G : Type} [Group G] [Finite G] (g : Fin 3 → G) :
    PolynomialGrowth g := by
  refine ⟨Nat.card G, 0, fun R => ⟨Set.toFinite _, ?_⟩⟩
  simpa using Nat.card_le_card_of_injective (fun x : wordBall g R => (x : G)) Subtype.val_injective

theorem example_group {X : Type} [Fintype X] (c p : Equiv.Perm X) (x : X)
    (hc : ∀ y : X, ∃ k : ℕ, (c^k) x = y)
    (C d M : ℕ) (hM : M ≤ Nat.card X)
    (h : ∀ (G : Type) [Group G] [Group.ResiduallyFinite G] (g : Fin 3 → G),
      Subgroup.closure (Set.range g) = ⊤ → PolynomialGrowth g →
      ∀ (H : Subgroup G), H.FiniteIndex → M ≤ H.index → ∀ φ : G ≃* G,
        ∃ n : ℕ, 0 < n ∧ n ≤ C * H.index ^ d ∧ H.map (φ ^ n).toMonoidHom = H) :
    ∃ n : ℕ, 0 < n ∧ n ≤ C * (Nat.card X)^d ∧ p^n = 1 := by
  classical
  let A := Equiv.Perm X → Equiv.Perm X
  let f : Fin 3 → A := ![fun _ => c, fun _ => p, fun t => t]
  let G := Subgroup.closure (Set.range f)
  let g : Fin 3 → G := fun i => ⟨f i, Subgroup.subset_closure ⟨i,rfl⟩⟩
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [← Subgroup.closure_preimage_eq_top (Set.range f)]
    congr 1
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨i, Subtype.ext hi⟩
  let T : A ≃* A :=
    { toFun := fun a t => a (p*t)
      invFun := fun a t => a (p⁻¹*t)
      left_inv := by intro a; funext t; simp [mul_assoc]
      right_inv := by intro a; funext t; simp [mul_assoc]
      map_mul' := by intros; rfl }
  have hp : ∀ a : G, T a.val ∈ G := by
    have hh : G ≤ G.comap T.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (g 0).property
      · exact (g 1).property
      · exact G.mul_mem (g 1).property (g 2).property
    exact fun a => hh a.property
  have hq : ∀ a : G, T.symm a.val ∈ G := by
    have hh : G ≤ G.comap T.symm.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (g 0).property
      · exact (g 1).property
      · exact G.mul_mem (G.inv_mem (g 1).property) (g 2).property
    exact fun a => hh a.property
  let φ : G ≃* G :=
    { toFun := fun a => ⟨T a.val, hp a⟩
      invFun := fun a => ⟨T.symm a.val,hq a⟩
      left_inv := fun a => Subtype.ext (T.left_inv a)
      right_inv := fun a => Subtype.ext (T.right_inv a)
      map_mul' := fun a b => Subtype.ext (T.map_mul a b) }
  have hpow (n : ℕ) (a : G) (t : Equiv.Perm X) :
      ((φ^n) a).val t = a.val (p^n*t) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change ((φ^n) a).val (p*t) = a.val (p^(n+1)*t)
      rw [ih, pow_succ, mul_assoc]
  letI : MulAction G X :=
    { smul := fun a y => a.val 1 y
      one_smul := by intro y; rfl
      mul_smul := by intros; rfl }
  letI : MulAction.IsPretransitive G X :=
    ⟨fun y z => by
      obtain ⟨k,hk⟩ := hc y
      obtain ⟨l,hl⟩ := hc z
      refine ⟨g 0 ^ l * (g 0 ^ k)⁻¹, ?_⟩
      change ((c^l) * (c^k)⁻¹) y = z
      rw [Equiv.Perm.mul_apply, ← hk]
      simp [hl]⟩
  let H := MulAction.stabilizer G x
  have hi : H.index = Nat.card X := MulAction.index_stabilizer_of_transitive G x
  obtain ⟨n, hn, hb, he⟩ := h G g hg (finite_growth g) H inferInstance (hi ▸ hM) φ
  refine ⟨n, hn, hi ▸ hb, ?_⟩
  ext y
  obtain ⟨k,hk⟩ := hc y
  let a : G := (g 0 ^ k)⁻¹ * g 2 * g 0 ^ k
  have ha : a ∈ H := by
    change ((c^k)⁻¹ * 1 * c^k) x = x
    simp
  have hh : (φ^n) a ∈ H := by
    rw [← he]
    exact ⟨a,ha,rfl⟩
  change ((φ^n) a).val 1 x = x at hh
  rw [hpow, mul_one] at hh
  change ((c^k)⁻¹ * p^n * c^k) x = x at hh
  simp only [Equiv.Perm.mul_apply, hk] at hh
  have hh' := congrArg (fun z => (c^k) z) hh
  simpa [hk] using hh'

end OMA.P_mo_419631

open OMA.P_mo_419631

theorem OMA.solution : type_of% @OMA.S_mo_419631.main := by
  classical
  rintro ⟨C,d,M,h⟩
  let r := d+1
  let B := r*(r+1)
  let K := (C*B^d+M+1)*r.factorial
  have hK : C*B^d+M < K := by
    have hf : 1 ≤ r.factorial := Nat.factorial_pos r
    have hm := Nat.mul_le_mul_left (C*B^d+M+1) hf
    simp only [mul_one] at hm
    dsimp [K]
    omega
  let L : Fin r → ℕ := fun i => K*(i.val+1)+1
  letI (i : Fin r) : NeZero (L i) := ⟨by dsimp [L]; omega⟩
  let X := Σ i : Fin r, ZMod (L i)
  let x : X := ⟨⟨0,by dsimp [r]; omega⟩,0⟩
  let p : Equiv.Perm X := Equiv.Perm.sigmaCongrRightHom _ (fun i => Equiv.addRight (1 : ZMod (L i)))
  obtain ⟨c,hc,_⟩ := (Finset.univ : Finset X).exists_cycleOn
  have ht : ∀ y : X, ∃ k : ℕ, (c^k) x = y := by
    intro y
    obtain ⟨k,_,hk⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
    exact ⟨k,hk⟩
  have hcard : Nat.card X = ∑ i : Fin r, L i := by
    simp [X, Nat.card_eq_fintype_card, ZMod.card]
  have hKL (i : Fin r) : K ≤ L i := by dsimp [L]; nlinarith
  have hlow : M ≤ Nat.card X := by
    rw [hcard]
    exact (by omega : M ≤ K).trans ((hKL x.1).trans (Finset.single_le_sum (fun i _ => Nat.zero_le (L i)) (Finset.mem_univ x.1)))
  have hu : Nat.card X ≤ K*B := by
    rw [hcard]
    calc
      _ ≤ ∑ _i : Fin r, K*(r+1) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := i.isLt
        dsimp [L]
        have hm := Nat.mul_le_mul_left K (show i.val+1 ≤ r by omega)
        have hk : 1 ≤ K := by omega
        rw [show K*(r+1) = K*r+K by ring]
        omega
      _ = _ := by simp [B, mul_left_comm, mul_comm, mul_assoc]
  obtain ⟨n,hn,hb,hp⟩ := example_group c p x ht C d M hlow h
  have hdiv (i : Fin r) : L i ∣ n := by
    have hh : (fun i : Fin r => Equiv.addRight (1 : ZMod (L i)))^n = 1 := by
      apply Equiv.Perm.sigmaCongrRightHom_injective
      rw [map_pow, map_one]
      exact hp
    have he := congrFun hh i
    have hr (m : ℕ) (z : ZMod (L i)) : ((Equiv.addRight (1 : ZMod (L i)))^m) z = z + m := by
      induction m generalizing z with
      | zero => simp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]
    have hzero := Equiv.congr_fun he 0
    simpa [hr, ZMod.natCast_eq_zero_iff] using hzero
  have hprod : (∏ i : Fin r, L i) ∣ n := by
    apply Fintype.prod_dvd_of_isRelPrime
    · intro i j hij
      exact Nat.coprime_iff_isRelPrime.mp (lengths_coprime r K (dvd_mul_left _ _) hij)
    · exact hdiv
  have hpow : K^(d+1) ≤ n := by
    calc
      K^(d+1) = ∏ _i : Fin r, K := by simp [r]
      _ ≤ ∏ i : Fin r, L i := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hKL i)
      _ ≤ n := Nat.le_of_dvd hn hprod
  have hb' : n ≤ C*(K*B)^d := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
  rw [mul_pow] at hb'
  rw [pow_succ] at hpow
  have hkpos : 0 < K^d := pow_pos (by omega) _
  nlinarith
