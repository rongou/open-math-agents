import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @Eloitor

/-
# Minimal nonabelian images in the odd-order matching problem

Instead of stopping at the second derived quotient, choose an image of
least order in which the two marks still fail to commute. Its derived
subgroup lies in every nontrivial normal subgroup. In the solvable case
this forces elementary abelian structure. If the abelianization is cyclic,
a lift of a generator gives a cyclic complement and every element outside
the kernel acts without nontrivial fixed points. Thus the cyclic geometry
only needs to be checked for these split groups. The crossed homomorphism
argument in move_lifts lets us freely choose one noncommuting pair above
each pair of generating residues. Precomposing a certificate with the
resulting automorphism gives the required marked quotient.

The odd-order input is localized by strong induction and Burnside transfer.
A minimal obstruction is simple, has solvable proper subgroups and has
noncyclic Sylow subgroups at the smallest prime. It fails the normalizer
test at every prime divisor of its order.

The matching argument uses the reductions of JamesSlash and the team,
Halldon's equal-arm descent (note 48826), and the prime-plane certificates
and quantitative induction of PR 19598. The short cyclic certificates in
the sibling proof of that reduction's H1 apply to a larger class than H2.
For that route, generating_lifts supplies both marks and their generation
proof from the two residues. The certificate is still an input here.
The odd-order theorem is due to Feit and Thompson, Pacific J. Math. 13
(1963), 775–1029.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

open SimpleGraph

/-- A local form of the remaining odd-order obstruction. Only simple groups
whose proper subgroups are solvable need to be considered. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
    (∀ L : Subgroup S, L ≠ ⊤ → Group.IsSolvable L) →
    (∀ P : Sylow (Nat.card S).minFac S, ¬ IsCyclic P) →
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S,
      Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S)

/-- Short equal arms for a minimal nonabelian image with a cyclic complement
acting freely on the nonzero elements of the elementary abelian kernel.
Only one choice of noncommuting lifts per generating pair of residues is
needed. The two residues may coincide or one may be trivial. -/
def H2 : Prop :=
  ∀ (M : Type) [Group M] [Finite M], Odd (Nat.card M) →
    ¬ IsMulCommutative M → IsMulCommutative (commutator M) → IsCyclic (Abelianization M) →
    (∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N) →
    (∃ p : ℕ, p.Prime ∧ ∀ x ∈ commutator M, x ^ p = 1) →
    (∃ t : M, (Subgroup.zpowers t).IsComplement' (commutator M)) →
    (∀ x : M, x ∉ commutator M → ∀ y ∈ commutator M, Commute x y → y = 1) →
    ∀ α β : Abelianization M, Subgroup.closure ({α,β} : Set (Abelianization M)) = ⊤ →
    ∃ a b : M, Abelianization.of a = α ∧ Abelianization.of b = β ∧ ¬ Commute a b ∧
    ∃ (Q : Type) (_ : Group Q) (_ : Nontrivial Q) (π : M →* Q), Function.Surjective π ∧
      ∃ j : ℕ, 1≤j ∧ j≤4 ∧
        ∃ (s t : Bool × Q) (p : Fin 3 → ℕ → Bool × Q), s≠t ∧
          (∀ c,p c 0=s) ∧ (∀ c,p c (2^j)=t) ∧
          (∀ c i,i<2^j → (SimpleGraph.fromRel (fun u v : Bool × Q =>
            u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*π a ∨ v.2=u.2*π b))).Adj (p c i) (p c (i+1))) ∧
          (∀ c i,0 < i → i<2^j → p c i≠s ∧ p c i≠t) ∧
          (∀ c e i k,0 < i → i<2^j → 0 < k → k<2^j → p c i=p e k → c=e ∧ i=k)

/-- Burnside transfer rules out a Sylow subgroup central in its normalizer. -/
lemma transfer_obstruction {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (nc : ¬ IsMulCommutative S) (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card S)
    (P : Sylow p S) :
    ¬ Subgroup.normalizer (P : Set S) ≤ Subgroup.centralizer (P : Set S) := by
  intro central
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (Sylow p S) := Finite.of_injective
    (fun Q : Sylow p S => (Q.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))
  let K := (MonoidHom.transferSylow P central).ker
  have comp : K.IsComplement' P := MonoidHom.ker_transferSylow_isComplement' P central
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance with bot | top
  · rw [bot,Subgroup.isComplement'_bot_left] at comp
    apply nc
    apply IsMulCommutative.of_comm
    intro x y
    have mem (z : S) : z ∈ P := by change z ∈ P.toSubgroup; rw [comp]; trivial
    exact central (Subgroup.le_normalizer (mem y)) x (mem x)
  · have nd : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P central
    rw [top,Subgroup.card_top] at nd
    exact nd hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R2.lean#L900-L932 (via LTS Wiki)
theorem odd_solvable (localTest : H1) (A : Type) [Group A] [Finite A]
    (odd : Odd (Nat.card A)) : Group.IsSolvable A := by
  classical
  have go (n : ℕ) : ∀ (G : Type) [Group G] [Finite G], Nat.card G = n →
      Odd (Nat.card G) → Group.IsSolvable G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G _ _ size oddG
      cases subsingleton_or_nontrivial G with
      | inl triv => exact inferInstance
      | inr nontriv =>
        by_cases simple : IsSimpleGroup G
        · by_cases comm : IsMulCommutative G
          · exact Group.isSolvable_of_comm comm.is_comm.comm
          have proper (L : Subgroup G) (ne : L ≠ ⊤) : Group.IsSolvable L := by
            have smaller : Nat.card L < n := by
              rw [← size, ← L.index_mul_card]
              exact lt_mul_of_one_lt_left Nat.card_pos (L.one_lt_index_of_ne_top ne)
            exact ih _ smaller L rfl (oddG.of_dvd_nat L.card_subgroup_dvd_card)
          have noncyclic (P : Sylow (Nat.card G).minFac G) (cyclic : IsCyclic P) : False :=
            transfer_obstruction comm _ (Nat.minFac_prime Finite.one_lt_card.ne')
              (Nat.minFac_dvd _) P (cyclic.normalizer_le_centralizer rfl)
          obtain ⟨p,hp,hd,P,central⟩ := localTest G oddG proper noncyclic
          exact (transfer_obstruction comm p hp hd P central).elim
        obtain ⟨H,normal,properBot,properTop⟩ :
            ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H ≠ ⊤ := by
          by_contra! all
          exact simple ⟨fun H hH => or_iff_not_imp_left.mpr (all H hH)⟩
        let _ := normal
        have nH : Nontrivial H := H.nontrivial_iff_ne_bot.mpr properBot
        have hi : 1 < H.index := H.one_lt_index_of_ne_top properTop
        have hc : 1 < Nat.card H := Finite.one_lt_card
        have mul := H.index_mul_card
        have sublt : Nat.card H < n := by
          rw [←size,←mul]
          simpa using Nat.mul_lt_mul_of_pos_right hi (by omega : 0 < Nat.card H)
        have qlt : Nat.card (G ⧸ H) < n := by
          change H.index < n
          rw [←size,←mul]
          simpa using Nat.mul_lt_mul_of_pos_left hc (by omega : 0 < H.index)
        exact (Group.isSolvable_iff_subgroup_quotient H).mpr
          ⟨ih _ sublt H rfl (oddG.of_dvd_nat H.card_subgroup_dvd_card),
           ih _ qlt (G ⧸ H) rfl (oddG.of_dvd_nat H.card_quotient_dvd_card)⟩
  exact go _ A rfl odd

/-- Pass to a smallest nonabelian image. Every nontrivial normal subgroup of
this image contains the entire commutator subgroup. -/
lemma minimal_image (G : Type) [Group G] [Finite G] (h : ¬ IsMulCommutative G) :
    ∃ (M : Type) (_ : Group M) (f : G →* M), Function.Surjective f ∧
      ¬ IsMulCommutative M ∧ ∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N := by
  classical
  let P (n : ℕ) := ∃ (M : Type) (_ : Group M) (f : G →* M),
    Function.Surjective f ∧ ¬ IsMulCommutative M ∧ Nat.card M = n
  have ex : ∃ n, P n := ⟨_, G, inferInstance, MonoidHom.id G, Function.surjective_id, h, rfl⟩
  obtain ⟨M, inst, f, onto, nc, size⟩ := Nat.find_spec ex
  have : Finite M := Finite.of_surjective f onto
  refine ⟨M, inst, f, onto, nc, ?_⟩
  intro N normal ne
  let q := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr ne
  have smaller : Nat.card (M ⧸ N) < Nat.find ex := by
    change N.index < _
    rw [← size, ← N.index_mul_card]
    exact lt_mul_of_one_lt_right (show 0 < N.index from Nat.card_pos) Finite.one_lt_card
  have ab : IsMulCommutative (M ⧸ N) := by
    by_contra hn
    exact Nat.find_min ex smaller ⟨_, inferInstance, q.comp f, sur.comp onto, hn, rfl⟩
  have killed : (commutator M).map q = ⊥ :=
    (map_derivedSeries_eq sur 1).trans ((commutator_eq_bot_iff _).mpr ab)
  exact ((Subgroup.map_eq_bot_iff _).mp killed).trans (QuotientGroup.ker_mk' N).le

/-- For a solvable minimal image the derived subgroup is elementary abelian.
The elements killed by a prime dividing its order give a normal subgroup. -/
lemma elementary {M : Type} [Group M] [Finite M] [Group.IsSolvable M]
    (nc : ¬ IsMulCommutative M)
    (least : ∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N) :
    IsMulCommutative (commutator M) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ x ∈ commutator M, x ^ p = 1 := by
  classical
  let D := commutator M
  have ne : D ≠ ⊥ := fun h => nc ((commutator_eq_bot_iff M).mp h)
  have ab : IsMulCommutative D := by
    apply Subgroup.commutator_self_eq_bot_iff.mp
    by_contra h
    exact (Group.IsSolvable.commutator_lt_of_ne_bot ne).not_ge (least _ inferInstance h)
  have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr ne
  let _ := Fintype.ofFinite D
  let p := (Fintype.card D).minFac
  have hp : p.Prime := Nat.minFac_prime Fintype.one_lt_card.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := D) p (Nat.minFac_dvd _)
  let T : Subgroup M := {
    carrier := {x | x ∈ D ∧ x ^ p = 1}
    one_mem' := ⟨D.one_mem, one_pow _⟩
    mul_mem' := by
      rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
      have c : Commute x y := congrArg Subtype.val
        (ab.is_comm.comm (⟨x,hx⟩ : D) (⟨y,hy⟩ : D))
      exact ⟨D.mul_mem hx hy, by rw [c.mul_pow, ex, ey, one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx, ex⟩
      exact ⟨D.inv_mem hx, by rw [inv_pow, ex, inv_one]⟩ }
  have normal : T.Normal := by
    constructor
    rintro x ⟨hx, ex⟩ g
    exact ⟨(inferInstance : D.Normal).conj_mem _ hx _, by rw [conj_pow, ex, mul_one, mul_inv_cancel]⟩
  have nt : T ≠ ⊥ := by
    have hu' : (u : M) ∈ T := ⟨u.property, by
      have e : u ^ p = 1 := hu ▸ pow_orderOf_eq_one u
      exact congrArg Subtype.val e⟩
    intro ht
    rw [ht, Subgroup.mem_bot] at hu'
    have one : u = 1 := Subtype.ext hu'
    rw [one, orderOf_one] at hu
    exact hp.ne_one hu.symm
  exact ⟨ab,p,hp,fun _ hx => (show _ ∈ T from least T normal nt hx).2⟩

set_option maxHeartbeats 800000 in
/-- A generator modulo D lifts to a cyclic complement. Every element
outside D acts without nonidentity fixed points on D. -/
lemma split_free {M : Type} [Group M] [IsCyclic (Abelianization M)]
    (nc : ¬ IsMulCommutative M)
    (least : ∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N)
    (ab : IsMulCommutative (commutator M)) :
    (∃ t : M, (Subgroup.zpowers t).IsComplement' (commutator M)) ∧
    ∀ x : M, x ∉ commutator M → ∀ y ∈ commutator M, Commute x y → y = 1 := by
  let D := commutator M
  let q : M →* Abelianization M := Abelianization.of
  have ker : q.ker = D := Abelianization.ker_of M
  have dcomm {x y : M} (hx : x ∈ D) (hy : y ∈ D) : Commute x y :=
    congrArg Subtype.val (ab.is_comm.comm (⟨x,hx⟩ : D) (⟨y,hy⟩ : D))
  have central : Subgroup.center M = ⊥ := by
    by_contra h
    exact nc (q.isMulCommutative_of_isCyclic_of_ker_le_center
      (ker.le.trans (least _ inferInstance h)))
  obtain ⟨z,hz⟩ := IsCyclic.exists_generator (α := Abelianization M)
  have onto : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨t,rfl⟩ := onto z
  have rep (x : M) : ∃ n : ℤ, ∃ d ∈ D, x = t^n * d := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hz (q x))
    refine ⟨n,(t^n)⁻¹*x,?_,by group⟩
    rw [← ker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hn, inv_mul_cancel]
  have noPower (n : ℤ) (h : ∀ d ∈ D, Commute (t^n) d) : t^n = 1 := by
    have mem : t^n ∈ Subgroup.center M := by
      apply Subgroup.mem_center_iff.mpr
      intro g
      obtain ⟨k,d,hd,rfl⟩ := rep g
      exact (((Commute.refl t).zpow_left k |>.zpow_right n).mul_left (h d hd).symm).eq
    rwa [central, Subgroup.mem_bot] at mem
  constructor
  · refine ⟨t,Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
    · apply Subgroup.disjoint_def.mpr
      intro x hx dx
      obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact noPower n (fun _ hd => dcomm dx hd)
    · apply Set.eq_univ_of_forall
      intro g
      obtain ⟨n,d,hd,rfl⟩ := rep g
      exact ⟨t^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩,d,hd,rfl⟩
  intro x hx y hy c
  let F := D ⊓ Subgroup.centralizer ({x} : Set M)
  have normal : F.Normal := by
    constructor
    rintro u ⟨hu,fix⟩ g
    refine ⟨(inferInstance : D.Normal).conj_mem _ hu _, ?_⟩
    have moved : g⁻¹*x*g*x⁻¹ ∈ D := by
      rw [← ker, MonoidHom.mem_ker]
      simp only [map_mul,map_inv]
      rw [mul_comm (q g)⁻¹, mul_assoc (q x), inv_mul_cancel, mul_one, mul_inv_cancel]
    have ux : Commute u x := Subgroup.mem_centralizer_singleton_iff.mp fix
    have key : Commute u (g⁻¹*x*g) := by
      simpa only [inv_mul_cancel_right] using (dcomm hu moved).mul_right ux
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    calc
      _ = g * (u * (g⁻¹*x*g)) * g⁻¹ := by group
      _ = _ := by rw [key.eq]; group
  by_contra h
  have nf : F ≠ ⊥ := by
    have mem : y ∈ F := ⟨hy,Subgroup.mem_centralizer_singleton_iff.mpr c.symm.eq⟩
    intro e
    rw [e,Subgroup.mem_bot] at mem
    exact h mem
  obtain ⟨n,d,hd,rfl⟩ := rep x
  have triv : t^n = 1 := by
    apply noPower
    intro u hu
    have comm : Commute u (t^n*d) :=
      Subgroup.mem_centralizer_singleton_iff.mp (least F normal nf hu).2
    simpa only [mul_inv_cancel_right] using (comm.mul_right (dcomm hu hd).inv_right).symm
  exact hx (by rwa [triv,one_mul])

open scoped commutatorElement

set_option maxHeartbeats 1500000 in
/-- In a finite metabelian group whose derived subgroup lies in every
nontrivial normal subgroup, any two noncommuting lifts of the same ordered
pair of residues are related by an automorphism. The lifts need not generate.

Use crossed homomorphisms into the derived subgroup D. Those vanishing at
one mark can attain every value of D at the other mark, since the attainable
values form a normal subgroup containing the commutator of the marks. -/
theorem move_lifts {M : Type} [Group M] [Finite M]
    (ab : IsMulCommutative (commutator M))
    (least : ∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N)
    (a b u v : M) (nc : ¬ Commute a b) (nc' : ¬ Commute u v)
    (hu : Abelianization.of u = Abelianization.of a)
    (hv : Abelianization.of v = Abelianization.of b) :
    ∃ e : M ≃* M, e a = u ∧ e b = v := by
  let D := commutator M
  have conjD (g : M) {x : M} (h : x ∈ D) : MulAut.conj g x ∈ D :=
    (inferInstance : D.Normal).conj_mem _ h _
  have cm {x y : M} (hx : x ∈ D) (hy : y ∈ D) : x*y = y*x :=
    congrArg Subtype.val (ab.is_comm.comm (⟨x,hx⟩ : D) (⟨y,hy⟩ : D))
  have bracket (x y : M) : ⁅x,y⁆ ∈ D :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have switch (g x : M) {d : M} (hd : d ∈ D) :
      MulAut.conj g (MulAut.conj x d) = MulAut.conj x (MulAut.conj g d) := by
    have e := cm (bracket g x) (conjD x (conjD g hd))
    simp only [MulAut.conj_apply,commutatorElement_def] at e ⊢
    calc
      _ = (g*x*g⁻¹*x⁻¹) * (x*(g*d*g⁻¹)*x⁻¹) * (g*x*g⁻¹*x⁻¹)⁻¹ := by group
      _ = _ := by rw [e]; group
  let Z (z : M → M) := (∀ x, z x ∈ D) ∧ ∀ x y, z (x*y) = z x * MulAut.conj x (z y)
  have mult {z w : M → M} (hz : Z z) (hw : Z w) : Z (fun x => z x * w x) := by
    refine ⟨fun x => D.mul_mem (hz.1 x) (hw.1 x), ?_⟩
    intro x y
    dsimp only
    rw [hz.2, hw.2, map_mul, mul_assoc, ← mul_assoc (MulAut.conj x (z y)),
      cm (conjD x (hz.1 y)) (hw.1 x)]
    simp only [mul_assoc]
  have reach (x y : M) (ne : ¬ Commute x y) (d : M) (hd : d ∈ D) :
      ∃ z, Z z ∧ z x = 1 ∧ z y = d := by
    let T : Subgroup M := {
      carrier := {d | ∃ z, Z z ∧ z x = 1 ∧ z y = d}
      one_mem' := ⟨fun _ => 1, ⟨fun _ => D.one_mem, by intros; simp⟩, rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨z,hz,hx,rfl⟩ ⟨w,hw,hx',rfl⟩
        exact ⟨_,mult hz hw,by simp [hx,hx'],rfl⟩
      inv_mem' := by
        rintro _ ⟨z,hz,hx,rfl⟩
        refine ⟨fun i => (z i)⁻¹, ⟨fun i => D.inv_mem (hz.1 i), ?_⟩, by simp [hx], rfl⟩
        intro i j
        dsimp only
        rw [hz.2, cm (hz.1 i) (conjD i (hz.1 j)), mul_inv_rev, map_inv] }
    have normal : T.Normal := by
      constructor
      rintro _ ⟨z,hz,hx,rfl⟩ g
      refine ⟨fun i => MulAut.conj g (z i), ⟨fun i => conjD g (hz.1 i), ?_⟩,
        by simp [hx], rfl⟩
      intro i j
      dsimp only
      rw [hz.2, map_mul, switch g i (hz.1 j)]
    have nt : T ≠ ⊥ := by
      have m : ⁅x,y⁆ ∈ T := by
        refine ⟨fun i => ⁅x,i⁆, ⟨bracket x,?_⟩,commutatorElement_self x,rfl⟩
        intro i j
        simp only [commutatorElement_mul_right_eq_mul_conj, MulAut.conj_apply, mul_assoc]
      intro h
      rw [h,Subgroup.mem_bot] at m
      exact ne (commutatorElement_eq_one_iff_commute.mp m)
    exact least T normal nt hd
  have delta (x y : M) (h : Abelianization.of x = Abelianization.of y) : x*y⁻¹ ∈ D := by
    change x*y⁻¹ ∈ commutator M
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨z,hz,zb,za⟩ := reach b a (fun h => nc h.symm) _ (delta u a hu)
  obtain ⟨w,hw,wa,wb⟩ := reach a b nc _ (delta v b hv)
  let c (x : M) := z x * w x
  have hc : Z c := mult hz hw
  let f : M →* M := MonoidHom.mk' (fun x => c x * x) (by
    intro x y
    rw [hc.2, MulAut.conj_apply]
    group)
  have fa : f a = u := by change c a * a = u; simp [c,za,wa]
  have fb : f b = v := by change c b * b = v; simp [c,zb,wb]
  have inj : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    by_contra h
    have eq : f ⁅a,b⁆ = 1 := least f.ker inferInstance h (bracket a b)
    rw [map_commutatorElement,fa,fb] at eq
    exact nc' (commutatorElement_eq_one_iff_commute.mp eq)
  exact ⟨MulEquiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩, fa, fb⟩

set_option maxHeartbeats 1000000 in
/-- The generating residues in H2 always lift to a generating pair. This
allows the cyclic certificates for generated metabelian markings to be used
directly. The images of arbitrary lifts generate modulo D. If necessary
multiply one lift by a nonidentity element of D to break commutation. -/
theorem generating_lifts {M : Type} [Group M]
    (nc : ¬ IsMulCommutative M) (ab : IsMulCommutative (commutator M))
    (least : ∀ N : Subgroup M, N.Normal → N ≠ ⊥ → commutator M ≤ N)
    (free : ∀ x : M, x ∉ commutator M → ∀ y ∈ commutator M, Commute x y → y = 1)
    (α β : Abelianization M) (gen : Subgroup.closure ({α,β} : Set (Abelianization M)) = ⊤) :
    ∃ a b : M, Abelianization.of a = α ∧ Abelianization.of b = β ∧
      ¬ Commute a b ∧ Subgroup.closure ({a,b} : Set M) = ⊤ := by
  let D := commutator M
  let q : M →* Abelianization M := Abelianization.of
  have ker : q.ker = D := Abelianization.ker_of M
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have cm {x y : M} (hx : x ∈ D) (hy : y ∈ D) : Commute x y :=
    congrArg Subtype.val (ab.is_comm.comm (⟨x,hx⟩ : D) (⟨y,hy⟩ : D))
  have lift (a b : M) (ha : q a = α) (hb : q b = β) (g : M) :
      ∃ l ∈ Subgroup.closure ({a,b} : Set M), ∃ d ∈ D, g = l*d := by
    have full : (Subgroup.closure ({a,b} : Set M)).map q = ⊤ := by
      rw [MonoidHom.map_closure, Set.image_pair, ha, hb, gen]
    obtain ⟨l,hl,e⟩ := show q g ∈ (Subgroup.closure ({a,b} : Set M)).map q by rw [full]; trivial
    refine ⟨l,hl,l⁻¹*g,?_,by group⟩
    rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  have changePair : ∃ a b, q a = α ∧ q b = β ∧ ¬ Commute a b := by
    obtain ⟨a,ha⟩ := sur α
    obtain ⟨b,hb⟩ := sur β
    by_cases c : Commute a b
    · have ne : D ≠ ⊥ := fun h => nc ((commutator_eq_bot_iff M).mp h)
      have : Nontrivial D := D.nontrivial_iff_ne_bot.mpr ne
      obtain ⟨d,hd⟩ := exists_ne (1 : D)
      have qd : q d = 1 := MonoidHom.mem_ker.mp (ker.symm ▸ d.property)
      have changeOne {x y : M} (hx : x ∉ D) (h : Commute x y) : ¬ Commute x (y*d) := by
        intro h'
        apply hd
        apply Subtype.ext
        apply free x hx d d.property
        simpa using h.inv_right.mul_right h'
      by_cases ad : a ∈ D
      · have bd : b ∉ D := by
          intro h
          have sub : Subgroup.closure ({a,b} : Set M) ≤ D := by
            rw [Subgroup.closure_le]
            intro z hz
            simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
            rcases hz with rfl|rfl <;> assumption
          have all (g : M) : g ∈ D := by
            obtain ⟨l,hl,u,hu,rfl⟩ := lift a b ha hb g
            exact D.mul_mem (sub hl) hu
          exact nc (IsMulCommutative.of_comm fun x y => (cm (all x) (all y)).eq)
        exact ⟨a*d,b,by rw [map_mul,qd,mul_one,ha],hb,fun h => changeOne bd c.symm h.symm⟩
      · exact ⟨a,b*d,ha,by rw [map_mul,qd,mul_one,hb],changeOne ad c⟩
    · exact ⟨a,b,ha,hb,c⟩
  obtain ⟨a,b,ha,hb,c⟩ := changePair
  let L := Subgroup.closure ({a,b} : Set M)
  have normal : (D ⊓ L).Normal := by
    constructor
    rintro u ⟨hu,lu⟩ g
    refine ⟨(inferInstance : D.Normal).conj_mem _ hu _, ?_⟩
    obtain ⟨l,hl,d,hd,rfl⟩ := lift a b ha hb g
    rw [mul_assoc l d u, (cm hd hu).eq, mul_inv_rev, ← mul_assoc, mul_assoc l (u*d), mul_inv_cancel_right]
    exact L.mul_mem (L.mul_mem hl lu) (L.inv_mem hl)
  have ne : D ⊓ L ≠ ⊥ := by
    have mem : ⁅a,b⁆ ∈ D ⊓ L := by
      have al : a ∈ L := Subgroup.subset_closure (by simp)
      have bl : b ∈ L := Subgroup.subset_closure (by simp)
      exact ⟨Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),
        L.mul_mem (L.mul_mem (L.mul_mem al bl) (L.inv_mem al)) (L.inv_mem bl)⟩
    intro e
    rw [e,Subgroup.mem_bot] at mem
    exact c (commutatorElement_eq_one_iff_commute.mp mem)
  refine ⟨a,b,ha,hb,c,top_unique ?_⟩
  intro g _
  obtain ⟨l,hl,d,hd,rfl⟩ := lift a b ha hb g
  exact L.mul_mem hl (least _ normal ne hd).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R2.lean#L51-L446 (via LTS Wiki)
section RegularMatching

private theorem adj_mod {n : ℕ} (hn : 2≤n) (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j.val = (i.val+1)%n ∨ i.val = (j.val+1)%n := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  simp only [Fin.ext_iff,Fin.val_add,Fin.val_one,add_comm 1]
  tauto

private theorem cycle_from_period {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (p : ℕ → V) (stepEdge : ∀ k,G.Adj (p k) (p (k+1))) (last : p m=p 0)
    (distinct : ∀ i j, i < m → j < m → p i=p j → i=j) : cycleGraph m ⊑ G := by
  have along (i j : Fin m) (h : j.val=(i.val+1)%m) : G.Adj (p i.val) (p j.val) := by
    rw [h]
    by_cases hk : i.val+1 < m
    · rw [Nat.mod_eq_of_lt hk]; exact stepEdge _
    · have eq : i.val+1=m := by omega
      rw [eq,Nat.mod_self,←last,←congrArg p eq]; exact stepEdge _
  exact ⟨⟨⟨fun i => p i.val,fun {i j} h =>
    ((adj_mod hm i j).mp h).elim (along i j) (fun k => (along j i k).symm)⟩,
    fun i j h => Fin.ext (distinct i j i.isLt j.isLt h)⟩⟩

set_option maxHeartbeats 2500000 in
/-- Halldon's equal-arm descent. The three transports determine the same
subgroup before any cycle in that subgroup is chosen. -/
private theorem quotient_lengths {A F : Type} [Group A] [Group F]
    (π₀ : A →* F) (a₀ b₀ : A) (onto₀ : Function.Surjective π₀) {n₀ : ℕ} (pos₀ : 0 < n₀)
    (certificate : ∃ (s t : Bool × F) (p : Fin 3 → ℕ → Bool × F), s≠t ∧
      (∀ c,p c 0=s) ∧ (∀ c,p c (n₀)=t) ∧
      (∀ c i,i<n₀ → (SimpleGraph.fromRel (fun u v : Bool × F => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*(π₀ a₀) ∨ v.2=u.2*(π₀ b₀)))).Adj (p c i) (p c (i+1))) ∧
      (∀ c i,0 < i → i<n₀ → p c i≠s ∧ p c i≠t) ∧
      (∀ c e i k,0 < i → i<n₀ → 0 < k → k<n₀ → p c i=p e k → c=e ∧ i=k)) :
    cycleGraph (2*n₀) ⊑ (SimpleGraph.fromRel (fun u v : Bool × A => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*a₀ ∨ v.2=u.2*b₀))) ∨
    ∃ (H : Subgroup π₀.ker) (s t : H),s≠1 ∧ t≠1 ∧ s≠t ∧
      Subgroup.closure ({s,t} : Set H)=⊤ ∧ ∀ n : ℕ,3≤n → cycleGraph n ⊑ (SimpleGraph.fromRel (fun u v : Bool × H => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*s ∨ v.2=u.2*t))) →
        cycleGraph (n₀*n) ⊑ (SimpleGraph.fromRel (fun u v : Bool × A => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*a₀ ∨ v.2=u.2*b₀))) := by
  classical
  let rightMatching {K : Type} [Group K] (s t : K) : SimpleGraph (Bool × K) :=
    SimpleGraph.fromRel fun u v => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*s ∨ v.2=u.2*t)
  have rightMatching_adj {K : Type} [Group K] (a b x y : K) :
      (rightMatching a b).Adj (false,x) (true,y) ↔ y=x ∨ y=x*a ∨ y=x*b := by
    simp [rightMatching,SimpleGraph.fromRel_adj]
  let shift {G : Type} [Group G] (t : G) (u : Bool × G) : Bool × G := (u.1,t*u.2)
  let project {G Q : Type} [Group G] [Group Q] (π : G →* Q) (u : Bool × G) : Bool × Q := (u.1,π u.2)
  have shift_adj {G : Type} [Group G] (a b t : G) {u v : Bool × G} (h : (rightMatching a b).Adj u v) :
      (rightMatching a b).Adj (shift t u) (shift t v) := by
    have forward (x y : G) (f : (rightMatching a b).Adj (false,x) (true,y)) :
        (rightMatching a b).Adj (false,t*x) (true,t*y) := by
      rw [rightMatching_adj] at f ⊢
      rcases f with eq | eq | eq
      · exact .inl (congrArg (t*·) eq)
      · exact .inr (.inl (by simp only [eq,mul_assoc]))
      · exact .inr (.inr (by simp only [eq,mul_assoc]))
    obtain ⟨s,x⟩ := u
    obtain ⟨r,y⟩ := v
    cases s <;> cases r
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
    · exact forward x y h
    · exact (forward y x h.symm).symm
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
  have shift_shift {G : Type} [Group G] (u v : G) (p : Bool × G) : shift u (shift v p)=shift (u*v) p := by
    simp [shift,mul_assoc]
  let index (n : ℕ) (hn : 0 < n) (k : ℕ) : Fin n := ⟨k%n,Nat.mod_lt _ hn⟩
  let next {n : ℕ} (hn : 0 < n) (i : Fin n) := index n hn (i.val+1)
  have next_index {n : ℕ} (hn : 0 < n) (k : ℕ) :
      next hn (index n hn k)=index n hn (k+1) := Fin.ext (Nat.mod_add_mod k n 1)
  have blocks {V : Type} (G : SimpleGraph V) {d n : ℕ} (hd : 0 < d) (hn : 2≤n)
      (p : Fin n → ℕ → V) (step : ∀ i k,k<d → G.Adj (p i k) (p i (k+1)))
      (link : ∀ i,p i d=p (next (by omega) i) 0)
      (unique : ∀ i j k t,k<d → t<d → p i k=p j t → i=j ∧ k=t) :
      cycleGraph (n*d) ⊑ G := by
    let hn' : 0 < n := by omega
    let f (k : ℕ) := p (index n hn' (k/d)) (k%d)
    have atBlock (q r : ℕ) (hr : r<d) : f (d*q+r)=p (index n hn' q) r := by
      simp only [f,Nat.mul_add_div hd,Nat.div_eq_of_lt hr,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    apply cycle_from_period G (n*d) (by nlinarith) f
    · intro k
      let q := k/d
      let r := k%d
      have hr : r<d := Nat.mod_lt _ hd
      have rep : d*q+r=k := Nat.div_add_mod _ _
      change G.Adj (p (index n hn' q) r) (f (k+1))
      have edge := step (index n hn' q) r hr
      by_cases inside : r+1<d
      · rw [show k+1=d*q+(r+1) by omega,atBlock _ _ inside]
        exact edge
      · have last : r+1=d := by omega
        have eq : k+1=d*(q+1)+0 := by rw [Nat.mul_add]; omega
        rw [eq,atBlock _ _ hd,← next_index hn' q,← link,← last]
        exact edge
    · simp [f,index,Nat.mul_div_cancel _ hd]
    · intro i j hi hj eq
      obtain ⟨hb,hr⟩ := unique _ _ _ _ (Nat.mod_lt i hd) (Nat.mod_lt j hd) eq
      have hq : i/d=j/d := by
        simpa only [index,Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr hi),
          Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr hj)] using congrArg Fin.val hb
      exact (Nat.div_add_mod i d).symm.trans
        ((congrArg₂ (fun q r => d*q+r) hq hr).trans (Nat.div_add_mod j d))
  let Subdivision {X E V : Type} (B : SimpleGraph V) (d : ℕ) (l r : E → X) : Prop :=
    ∃ (vertex : X ↪ V) (arm : E → ℕ → V),
      (∀ e,arm e 0=vertex (l e)) ∧ (∀ e,arm e d=vertex (r e)) ∧
      (∀ e i,i<d → B.Adj (arm e i) (arm e (i+1))) ∧
      (∀ e i,0 < i → i<d → ∀ x,arm e i≠vertex x) ∧
      (∀ e f i j,0 < i → i<d → 0 < j → j<d → arm e i=arm f j → e=f ∧ i=j)
  have polygon {X E V : Type} {G : SimpleGraph V} {d : ℕ} {l r : E → X} (S : Subdivision G d l r) (hd : 0 < d) {n : ℕ} (hn : 2≤n)
      (v : Fin n → X) (vi : Function.Injective v) (z : Fin n → E) (zi : Function.Injective z)
      (covers : ∀ i,(v i=l (z i) ∧ v (next (by omega) i)=r (z i)) ∨
        (v i=r (z i) ∧ v (next (by omega) i)=l (z i))) :
      cycleGraph (n*d) ⊑ G := by
    obtain ⟨subvertex,subarm,subhead,sublast,substep,subavoid,subdistinct⟩ := S
    classical
    let dir (i : Fin n) := decide (v i=l (z i) ∧ v (next (by omega) i)=r (z i))
    let atPos (i : Fin n) (k : ℕ) := if dir i then k else d-k
    let p (i : Fin n) (k : ℕ) := subarm (z i) (atPos i k)
    have ends (i : Fin n) : p i 0=subvertex (v i) ∧ p i d=subvertex (v (next (by omega) i)) := by
      by_cases h : v i=l (z i) ∧ v (next (by omega) i)=r (z i)
      · have e : dir i=true := decide_eq_true h
        simp [p,atPos,e,subhead,sublast,h.1,h.2]
      · have e : dir i=false := decide_eq_false h
        obtain ⟨a,b⟩ := (covers i).resolve_left h
        simp [p,atPos,e,subhead,sublast,a,b]
    refine blocks G hd hn p ?_ ?_ ?_
    · intro i k hk
      by_cases h : dir i=true
      · simpa only [p,atPos,h,if_true] using substep (z i) k hk
      · have edge := (substep (z i) (d-(k+1)) (by omega)).symm
        rw [show d-(k+1)+1=d-k by omega] at edge
        simpa only [p,atPos,if_neg h] using edge
    · intro i
      exact (ends i).2.trans (ends _).1.symm
    · intro i j k t hk ht eq
      have interior (i : Fin n) {j : ℕ} (pos : 0 < j) (lt : j<d) : 0 < atPos i j ∧ atPos i j<d := by
        dsimp [atPos]
        split <;> omega
      by_cases k0 : k=0 <;> by_cases t0 : t=0
      · subst k; subst t
        rw [(ends i).1,(ends j).1] at eq
        exact ⟨vi (subvertex.injective eq),rfl⟩
      · subst k
        rw [(ends i).1] at eq
        obtain ⟨lo,hi⟩ := interior j (by omega : 0 < t) ht
        exact (subavoid (z j) (atPos j t) lo hi (v i) eq.symm).elim
      · subst t
        rw [(ends j).1] at eq
        obtain ⟨lo,hi⟩ := interior i (by omega : 0 < k) hk
        exact (subavoid (z i) (atPos i k) lo hi (v j) eq).elim
      · obtain ⟨a,b⟩ := interior i (by omega : 0 < k) hk
        obtain ⟨c,e⟩ := interior j (by omega : 0 < t) ht
        obtain ⟨edge,offset⟩ := subdistinct (z i) (z j) _ _ a b c e eq
        obtain rfl := zi edge
        refine ⟨rfl,?_⟩
        dsimp only [atPos] at offset
        split at offset <;> omega
  have cycle {X E V : Type} {G : SimpleGraph V} {d : ℕ} {l r : E → X} (S : Subdivision G d l r) (hd : 0 < d) (B : SimpleGraph X)
      (covers : ∀ x y,B.Adj x y → ∃ z,(x=l z ∧ y=r z) ∨ (x=r z ∧ y=l z))
      {n : ℕ} (hn : 3≤n) (cycle : cycleGraph n ⊑ B) : cycleGraph (n*d) ⊑ G := by
    classical
    obtain ⟨f⟩ := cycle
    let nx := next (show 0 < n by omega)
    have edges (i : Fin n) := covers (f i) (f (nx i))
      (f.toHom.map_adj ((adj_mod (by omega) i (nx i)).mpr (.inl rfl)))
    choose z hz using edges
    have inc (i : Fin n) : (nx i).val=i.val+1 ∨ (nx i).val=0 ∧ i.val+1=n := by
      by_cases hi : i.val+1<n
      · exact .inl (Nat.mod_eq_of_lt hi)
      · have h : i.val+1=n := by omega
        exact .inr ⟨by simp [nx,next,index,h],h⟩
    have notflip (i : Fin n) : nx (nx i) ≠ i := by
      intro eq
      have ev := congrArg Fin.val eq
      rcases inc i with h|h <;> rcases inc (nx i) with t|t <;> omega
    apply polygon S hd (by omega : 2≤n) f f.injective z _ hz
    intro i j eq
    have x := hz i
    have y := hz j
    rw [eq] at x
    have alt : f i=f j ∨ (f (nx i)=f j ∧ f (nx j)=f i) := by
      rcases x with x|x <;> rcases y with y|y
      · exact .inl (x.1.trans y.1.symm)
      · exact .inr ⟨x.2.trans y.1.symm,y.2.trans x.1.symm⟩
      · exact .inr ⟨x.2.trans y.1.symm,y.2.trans x.1.symm⟩
      · exact .inl (x.1.trans y.1.symm)
    rcases alt with same|⟨sj,si⟩
    · exact f.injective same
    · have e1 := f.injective sj
      have e2 := f.injective si
      exact (notflip i ((congrArg nx e1).trans e2)).elim
  have parallel {X E V : Type} {G : SimpleGraph V} {d : ℕ} {l r : E → X} (S : Subdivision G d l r) (hd : 0 < d) {e f : E}
      (ne : e≠f) (left : l e=l f) (right : r e=r f) (ends : l e≠r e) :
      cycleGraph (2*d) ⊑ G := by
    let v : Fin 2 → X := ![l e,r e]
    let z : Fin 2 → E := ![e,f]
    apply polygon S hd (by decide : 2≤2) v _ z _
    · intro i
      fin_cases i
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨right,left⟩
    · intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ends eq).elim | exact (ends eq.symm).elim
    · intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  let leftEnd {K : Type} (e : K × Fin 3) : Bool × K := (false,e.1)
  let rightEnd {K : Type} [Group K] (D : Fin 3 → K) (e : K × Fin 3) : Bool × K := (true,e.1*D e.2)
  have cover {K : Type} [Group K] {a b : K} (D : Fin 3 → K) (zero : D 0=1) (one : D 1=a) (two : D 2=b)
      (u v : Bool × K) (h : (rightMatching a b).Adj u v) :
      ∃ e,(u=leftEnd e ∧ v=rightEnd D e) ∨ (u=rightEnd D e ∧ v=leftEnd e) := by
    have forward (x y : K) (adj : (rightMatching a b).Adj (false,x) (true,y)) :
        ∃ i : Fin 3,y=x*D i := by
      rcases (rightMatching_adj _ _ _ _).mp adj with e|e|e
      · exact ⟨0,by simpa only [zero,mul_one] using e⟩
      · exact ⟨1,one.symm ▸ e⟩
      · exact ⟨2,two.symm ▸ e⟩
    obtain ⟨s,x⟩ := u; obtain ⟨t,y⟩ := v
    cases s <;> cases t
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
    · obtain ⟨i,eq⟩ := forward x y h
      exact ⟨(x,i),.inl ⟨rfl,Prod.ext rfl eq⟩⟩
    · obtain ⟨i,eq⟩ := forward y x h.symm
      exact ⟨(y,i),.inr ⟨Prod.ext rfl eq,rfl⟩⟩
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
  have subgroup_incl {K : Type} [Group K] (H : Subgroup K) (a b : H) :
      rightMatching a b ⊑ rightMatching a.val b.val := by
    let inc (v : Bool × H) : Bool × K := (v.1,v.2.val)
    have forward (x y : H) (adj : (rightMatching a b).Adj (false,x) (true,y)) :
        (rightMatching a.val b.val).Adj (false,x.val) (true,y.val) := by
      rw [rightMatching_adj] at adj ⊢
      rcases adj with e|e|e
      · exact .inl (congrArg Subtype.val e)
      · exact .inr (.inl (congrArg Subtype.val e))
      · exact .inr (.inr (congrArg Subtype.val e))
    refine ⟨⟨⟨inc,?_⟩,?_⟩⟩
    · intro ⟨s,x⟩ ⟨t,y⟩ h
      cases s <;> cases t
      · simp [rightMatching,SimpleGraph.fromRel_adj] at h
      · exact forward x y h
      · exact (forward y x h.symm).symm
      · simp [rightMatching,SimpleGraph.fromRel_adj] at h
    · intro x y eq
      exact Prod.ext (congrArg (fun v : Bool × K => v.1) eq)
        (Subtype.ext (congrArg (fun v : Bool × K => v.2) eq))
  let Lengths (K : Type) [Group K] {V : Type} (B : SimpleGraph V) (d : ℕ) : Prop :=
    cycleGraph (2*d) ⊑ B ∨ ∃ (H : Subgroup K) (a b : H),
      a≠1 ∧ b≠1 ∧ a≠b ∧ Subgroup.closure ({a,b} : Set H)=⊤ ∧
      ∀ n : ℕ,3≤n → cycleGraph n ⊑ rightMatching a b → cycleGraph (d*n) ⊑ B
  have subdivision_lengths {K : Type} [Group K] {V : Type} (B : SimpleGraph V) {d : ℕ} (hd : 0 < d) (D : Fin 3 → K)
      (zero : D 0=1) (S : Subdivision B d leftEnd (rightEnd D)) : Lengths K B d := by
    classical
    by_cases di : Function.Injective D
    · let H := Subgroup.closure ({D 1,D 2} : Set K)
      let a : H := ⟨D 1,Subgroup.subset_closure (by simp)⟩
      let b : H := ⟨D 2,Subgroup.subset_closure (by simp)⟩
      have a1 : a≠1 := fun h => (by decide : (1:Fin 3)≠0) (di ((congrArg Subtype.val h).trans zero.symm))
      have b1 : b≠1 := fun h => (by decide : (2:Fin 3)≠0) (di ((congrArg Subtype.val h).trans zero.symm))
      have ab : a≠b := fun h => (by decide : (1:Fin 3)≠2) (di (congrArg Subtype.val h))
      have pair : H.subtype ⁻¹' ({D 1,D 2} : Set K)=({a,b} : Set H) := by
        ext z
        change (z.val=D 1 ∨ z.val=D 2) ↔ z=a ∨ z=b
        exact or_congr (show z.val=a.val ↔ z=a from Subtype.ext_iff.symm)
          (show z.val=b.val ↔ z=b from Subtype.ext_iff.symm)
      have gen := Subgroup.closure_preimage_eq_top ({D 1,D 2} : Set K)
      rw [show (Subgroup.closure ({D 1,D 2} : Set K)).subtype ⁻¹' ({D 1,D 2} : Set K)=
        ({a,b} : Set H) from pair] at gen
      refine .inr ⟨H,a,b,a1,b1,ab,gen,?_⟩
      intro n hn cyc
      rw [Nat.mul_comm d n]
      exact cycle S hd (rightMatching (D 1) (D 2)) (cover D zero rfl rfl) hn
        (cyc.trans (subgroup_incl H a b))
    · obtain ⟨c,e,same,ne⟩ := Function.not_injective_iff.mp di
      let p : K × Fin 3 := (1,c)
      let q : K × Fin 3 := (1,e)
      have edge : p≠q := fun h => ne (congrArg Prod.snd h)
      have right : rightEnd D p=rightEnd D q := by simp [p,q,rightEnd,same]
      have cyc := parallel S hd edge (show leftEnd p=leftEnd q by rfl) right
        (show leftEnd p≠rightEnd D p from fun h => Bool.false_ne_true (congrArg Prod.fst h))
      exact .inl cyc
  have project_shift {G Q : Type} [Group G] [Group Q] (π : G →* Q) (t : π.ker) (v : Bool × G) :
      project π (shift t.val v)=project π v := by simp [project,shift,show π t.val=1 from t.property]
  have color {G Q : Type} [Group G] [Group Q] (π : G →* Q) (a b : G) (x y : Q)
      (h : (rightMatching (π a) (π b)).Adj (false,x) (true,y)) :
      ∃ d : G, y=x*π d ∧ ∀ z : G,(rightMatching a b).Adj (false,z) (true,z*d) := by
    rcases (rightMatching_adj _ _ _ _).mp h with eq | eq | eq
    · exact ⟨1,by simpa only [map_one,mul_one] using eq,fun z =>
        (rightMatching_adj _ _ _ _).mpr (Or.inl (mul_one z))⟩
    · exact ⟨a,eq,fun _ => (rightMatching_adj _ _ _ _).mpr (Or.inr (Or.inl rfl))⟩
    · exact ⟨b,eq,fun _ => (rightMatching_adj _ _ _ _).mpr (Or.inr (Or.inr rfl))⟩
  have step {G Q : Type} [Group G] [Group Q] (π : G →* Q) (a b : G) {u v : Bool × Q}
      (h : (rightMatching (π a) (π b)).Adj u v) :
      ∃ d : G, v.2=u.2*π d ∧ ∀ z : G,(rightMatching a b).Adj (u.1,z) (v.1,z*d) := by
    obtain ⟨s,x⟩ := u
    obtain ⟨t,y⟩ := v
    cases s <;> cases t
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
    · exact color π a b x y h
    · obtain ⟨d,eq,adj⟩ := color π a b y x h.symm
      refine ⟨d⁻¹,?_,fun z => ?_⟩
      · change y=x*π d⁻¹
        simp only [map_inv,eq,mul_inv_cancel_right]
      · exact (by simpa only [inv_mul_cancel_right] using (adj (z*d⁻¹)).symm)
    · simp [rightMatching,SimpleGraph.fromRel_adj] at h
  obtain ⟨src,dst,arm,ends,head,last,steps,avoid,distinct⟩ := certificate
  have paths : ∃ path : Fin 3 → ℕ → Bool × A,(∀ c,path c 0=path 0 0) ∧
        (∀ c i,i≤n₀ → project π₀ (path c i)=arm c i) ∧
        ∀ c i,i<n₀ → (rightMatching a₀ b₀).Adj (path c i) (path c (i+1)) := by
    classical
    obtain ⟨x,hx⟩ := onto₀ src.2
    have move (c : Fin 3) (i : ℕ) (hi : i<n₀) := step π₀ a₀ b₀ (steps c i hi)
    let delta (c : Fin 3) (i : ℕ) := if h : i<n₀ then (move c i h).choose else 1
    have ok (c : Fin 3) (i : ℕ) (hi : i<n₀) :
        (arm c (i+1)).2=(arm c i).2*π₀ (delta c i) ∧
        ∀ g : A,(rightMatching a₀ b₀).Adj ((arm c i).1,g) ((arm c (i+1)).1,g*delta c i) := by
      simpa only [delta,dif_pos hi] using (move c i hi).choose_spec
    let pos (c : Fin 3) : ℕ → A := Nat.rec x (fun i old => old*delta c i)
    let path (c : Fin 3) (i : ℕ) : Bool × A := ((arm c i).1,pos c i)
    have proj (c : Fin 3) (i : ℕ) (hi : i≤n₀) : π₀ (pos c i)=(arm c i).2 := by
      induction i with
      | zero => exact hx.trans (congrArg Prod.snd (head c).symm)
      | succ i ih =>
        change π₀ (pos c i * delta c i)=(arm c (i+1)).2
        rw [map_mul,ih (by omega),(ok c i (by omega)).1]
    refine ⟨path,?_,?_,?_⟩
    · intro c
      exact Prod.ext (congrArg (fun v : Bool × F => v.1) ((head c).trans (head 0).symm)) rfl
    · intro c i hi
      exact Prod.ext rfl (proj c i hi)
    · intro c i hi
      exact (ok c i hi).2 _
  obtain ⟨u,root,pr,edge⟩ := paths
  have subdivision : ∃ D : Fin 3 → π₀.ker,D 0=1 ∧ Nonempty (Subdivision (rightMatching a₀ b₀) n₀ leftEnd (rightEnd D)) := by
    let x := u 0 0
    let y := u 0 n₀
    have px : project π₀ x=src := (pr 0 0 (Nat.zero_le _)).trans (head 0)
    have py : project π₀ y=dst := (pr 0 n₀ le_rfl).trans (last 0)
    have pend (c : Fin 3) : project π₀ (u c n₀)=project π₀ y :=
      ((pr c n₀ le_rfl).trans (last c)).trans py.symm
    let D (c : Fin 3) : π₀.ker := ⟨(u c n₀).2*y.2⁻¹,by
      change π₀ ((u c n₀).2*y.2⁻¹)=1
      have same : π₀ (u c n₀).2=π₀ y.2 := congrArg Prod.snd (pend c)
      rw [map_mul,map_inv,same,mul_inv_cancel]⟩
    have D0 : D 0=1 := Subtype.ext (mul_inv_cancel y.2)
    have transportLast (c : Fin 3) : u c n₀=shift (D c).val y := by
      exact Prod.ext (congrArg (fun p : Bool × F => p.1) (pend c))
        (inv_mul_cancel_right (u c n₀).2 y.2).symm
    let w (s : Bool) := if s then y else x
    let v (t : Bool × π₀.ker) := shift t.2.val (w t.1)
    have projV (t : Bool × π₀.ker) : project π₀ (v t)=if t.1 then dst else src := by
      rw [show v t=shift t.2.val (w t.1) from rfl,project_shift]
      cases t.1 <;> simp [w,px,py]
    have injV : Function.Injective v := by
      intro ⟨s,g⟩ ⟨t,h⟩ eq
      have proj := congrArg (project π₀) eq
      rw [projV,projV] at proj
      have st : s=t := by
        cases s <;> cases t <;> first | rfl | exact (ends proj).elim | exact (ends proj.symm).elim
      subst t
      have same : g.val*(w s).2=h.val*(w s).2 := congrArg (fun p : Bool × A => p.2) eq
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel same))
    let route (e : π₀.ker × Fin 3) (i : ℕ) := shift e.1.val (u e.2 i)
    have prRoute (e : π₀.ker × Fin 3) (i : ℕ) (hi : i≤n₀) :
        project π₀ (route e i)=arm e.2 i := (project_shift π₀ e.1 _).trans (pr e.2 i hi)
    refine ⟨D,D0,⟨?_⟩⟩
    refine ⟨⟨v,injV⟩,route,?_,?_,?_,?_,?_⟩
    · intro e
      change shift e.1.val (u e.2 0)=shift e.1.val x
      rw [root]
    · intro e
      change shift e.1.val (u e.2 n₀)=shift (e.1.val*(D e.2).val) y
      rw [transportLast,shift_shift]
    · intro e i hi
      exact shift_adj a₀ b₀ e.1.val (edge e.2 i hi)
    · intro e i lo hi t eq
      have same := congrArg (project π₀) eq
      change project π₀ (route e i)=project π₀ (v t) at same
      rw [prRoute e i (by omega),projV] at same
      obtain ⟨noSrc,noDst⟩ := avoid e.2 i lo hi
      cases h : t.1
      · rw [h] at same; exact noSrc same
      · rw [h] at same; exact noDst same
    · intro ⟨g,c⟩ ⟨h,e⟩ i k lo hi low high eq
      have same := congrArg (project π₀) eq
      rw [prRoute _ _ (by omega),prRoute _ _ (by omega)] at same
      obtain ⟨rfl,rfl⟩ := distinct c e i k lo hi low high same
      have pos : g.val*(u c i).2=h.val*(u c i).2 := congrArg (fun v : Bool × A => v.2) eq
      exact ⟨Prod.ext (Subtype.ext (mul_right_cancel pos)) rfl,rfl⟩
  obtain ⟨D,D0,⟨sub⟩⟩ := subdivision
  exact subdivision_lengths _ pos₀ D D0 sub

private theorem commute_of_generating_pair {M : Type*} [Group M] (a b : M)
    (gen : Subgroup.closure ({a,b} : Set M)=⊤) (comm : Commute a b) : IsMulCommutative M := by
  have pairs (x) (hx : x ∈ ({a,b} : Set M)) (y) (hy : y ∈ ({a,b} : Set M)) : x*y=y*x := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact comm.eq | exact comm.symm.eq
  have full := Subgroup.isMulCommutative_closure pairs
  rw [gen] at full
  exact IsMulCommutative.of_comm fun x y =>
    congrArg Subtype.val (full.is_comm.comm (⟨x,trivial⟩ : (⊤ : Subgroup M)) ⟨y,trivial⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R2.H1.R1.H2.R2.lean#L476-L898 (via LTS Wiki)
section PrimeQuotients
variable {A : Type*} [AddCommGroup A] [Finite A]

private theorem character (a b : A) (gen : AddSubgroup.closure ({a,b} : Set A)=⊤)
    {d p : ℕ} (area : Nat.card A=AddMonoid.exponent A*d) (pd : p∣d) :
    ∃ f : A →+ ZMod p,f a=0 ∧ f b=1 := by
  let H := AddSubgroup.zmultiples a
  let q := QuotientAddGroup.mk' H
  have aq : q a=0 := (QuotientAddGroup.eq_zero_iff a).mpr (AddSubgroup.mem_zmultiples a)
  have generated (y : A ⧸ H) : y ∈ AddSubgroup.zmultiples (q b) := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    obtain ⟨i,j,rep⟩ := AddSubgroup.mem_closure_pair.mp (gen ▸ AddSubgroup.mem_top x)
    change i • a+j • b=x at rep
    rw [← rep,map_add,map_zsmul,map_zsmul,aq,zsmul_zero,zero_add]
    exact ⟨j,rfl⟩
  have card : addOrderOf a * Nat.card (A ⧸ H)=Nat.card A := by
    rw [← show Nat.card H=addOrderOf a from Nat.card_zmultiples a,← H.index_eq_card,H.card_mul_index]
  obtain ⟨u,hu⟩ := AddMonoid.addOrder_dvd_exponent a
  have height : Nat.card (A ⧸ H)=u*d :=
    Nat.eq_of_mul_eq_mul_left (addOrderOf_pos a) (by rw [card,area,hu,Nat.mul_assoc])
  have divides : p∣Nat.card (A ⧸ H) := height ▸ pd.trans (Nat.dvd_mul_left _ _)
  let z := zmodAddEquivOfGenerator generated (rfl : Nat.card (A ⧸ H)=Nat.card (A ⧸ H))
  let reduce := ZMod.castHom divides (ZMod p)
  let f := reduce.toAddMonoidHom.comp (z.symm.toAddMonoidHom.comp q)
  refine ⟨f,?_,?_⟩
  · change reduce (z.symm (q a))=0
    rw [aq,map_zero,map_zero]
  · change reduce (z.symm (q b))=1
    rw [show z.symm (q b)=1 from zmodAddEquivOfGenerator_symm_apply_generator _ _,map_one]

theorem marked_additive (a b : A) (gen : AddSubgroup.closure ({a,b} : Set A)=⊤)
    (nc : ¬IsAddCyclic A) :
    ∃ p : ℕ,p.Prime ∧ p∣Nat.card A ∧
      ∃ f : A →+ ZMod p × ZMod p,Function.Surjective f ∧ f a=(1,0) ∧ f b=(0,1) := by
  obtain ⟨d,area⟩ := (AddGroup.exponent_dvd_nat_card (G:=A))
  have d1 : d≠1 := by
    intro h
    exact nc (IsAddCyclic.of_exponent_eq_card (by simpa only [h,mul_one] using area.symm))
  obtain ⟨p,prime,pd⟩ := Nat.exists_prime_and_dvd d1
  obtain ⟨y,ya,yb⟩ := character a b gen area pd
  obtain ⟨x,xb,xa⟩ := character b a (by simpa only [Set.pair_comm b a] using gen) area pd
  let f := x.prod y
  have fa : f a=(1,0) := Prod.ext xa ya
  have fb : f b=(0,1) := Prod.ext xb yb
  refine ⟨p,prime,area ▸ pd.trans (Nat.dvd_mul_left _ _),f,?_,fa,fb⟩
  rintro ⟨v,w⟩
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective v
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective w
  refine ⟨i • a+j • b,?_⟩
  rw [map_add,map_zsmul,map_zsmul,fa,fb]
  ext <;> simp [zsmul_eq_mul]

theorem marked_commutative {H : Type*} [CommGroup H] [Finite H] (a b : H)
    (gen : Subgroup.closure ({a,b} : Set H)=⊤) (nc : ¬IsCyclic H) :
    ∃ p : ℕ,p.Prime ∧ p∣Nat.card H ∧
      ∃ f : H →* Multiplicative (ZMod p × ZMod p),Function.Surjective f ∧
        f a=Multiplicative.ofAdd (1,0) ∧ f b=Multiplicative.ofAdd (0,1) := by
  have agen : AddSubgroup.closure ({Additive.ofMul a,Additive.ofMul b} : Set (Additive H))=⊤ := by
    apply top_unique
    intro z _
    obtain ⟨i,j,rep⟩ := Subgroup.mem_closure_pair.mp (gen ▸ Subgroup.mem_top z.toMul)
    exact AddSubgroup.mem_closure_pair.mpr ⟨i,j,congrArg Additive.ofMul rep⟩
  obtain ⟨p,prime,div,f,sur,fa,fb⟩ := marked_additive _ _ agen
    (fun h => nc (isAddCyclic_additive_iff.mp h))
  exact ⟨p,prime,div,AddMonoidHom.toMultiplicativeRight f,sur,fa,fb⟩

theorem marked_abelianization {G : Type*} [Group G] [Finite G] (odd : Odd (Nat.card G))
    (a b : G) (gen : Subgroup.closure ({a,b} : Set G)=⊤) (nc : ¬IsCyclic (Abelianization G)) :
    ∃ p : ℕ,p.Prime ∧ Odd p ∧
      ∃ f : G →* Multiplicative (ZMod p × ZMod p),Function.Surjective f ∧
        f a=Multiplicative.ofAdd (1,0) ∧ f b=Multiplicative.ofAdd (0,1) := by
  let q : G →* Abelianization G := Abelianization.of
  have sq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gen' : Subgroup.closure ({q a,q b} : Set (Abelianization G))=⊤ := by
    rw [← Set.image_pair,← MonoidHom.map_closure,gen,← MonoidHom.range_eq_map]
    exact q.range_eq_top_of_surjective sq
  obtain ⟨p,prime,div,f,sur,fa,fb⟩ := marked_commutative _ _ gen' nc
  have oddp := odd.of_dvd_nat (div.trans (commutator G).card_quotient_dvd_card)
  exact ⟨p,prime,oddp,f.comp q,sur.comp sq,fa,fb⟩

end PrimeQuotients

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 65536 in
/-- Explicit marked paths in every odd prime plane (in fact in all odd moduli ≥ 3). -/
private theorem prime_plane {n : ℕ} (odd : Odd n) (hn : 3≤n) :
    ∃ j : ℕ,1≤j ∧ j≤4 ∧ ∃ (s t : Bool × Multiplicative (ZMod n × ZMod n)) (p : Fin 3 → ℕ → Bool × Multiplicative (ZMod n × ZMod n)), s≠t ∧
      (∀ c,p c 0=s) ∧ (∀ c,p c (2^j)=t) ∧
      (∀ c i,i<2^j → (SimpleGraph.fromRel (fun u v : Bool × Multiplicative (ZMod n × ZMod n) => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*(Multiplicative.ofAdd (1,0)) ∨ v.2=u.2*(Multiplicative.ofAdd (0,1))))).Adj (p c i) (p c (i+1))) ∧
      (∀ c i,0 < i → i<2^j → p c i≠s ∧ p c i≠t) ∧
      (∀ c e i k,0 < i → i<2^j → 0 < k → k<2^j → p c i=p e k → c=e ∧ i=k) := by
  let rightMatching {K : Type} [Group K] (s t : K) : SimpleGraph (Bool × K) :=
    SimpleGraph.fromRel fun u v => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*s ∨ v.2=u.2*t)
  have rightMatching_adj {K : Type} [Group K] (a b x y : K) :
      (rightMatching a b).Adj (false,x) (true,y) ↔ y=x ∨ y=x*a ∨ y=x*b := by
    simp [rightMatching,SimpleGraph.fromRel_adj]
  let Site := Bool × ℤ × ℤ
  let Plane (n : ℕ) := Multiplicative (ZMod n × ZMod n)
  let a (n : ℕ) : Plane n := Multiplicative.ofAdd (1,0)
  let b (n : ℕ) : Plane n := Multiplicative.ofAdd (0,1)
  let project (n : ℕ) (p : Site) : Bool × Plane n :=
    (p.1,Multiplicative.ofAdd ((p.2.1 : ZMod n),(p.2.2 : ZMod n)))
  let Table (d : ℕ) := Fin 3 → Fin (d+1) → Site
  let forward (p q : Site) : Prop := p.1=false ∧ q.1=true ∧
    (q.2=p.2 ∨ q.2=(p.2.1+1,p.2.2) ∨ q.2=(p.2.1,p.2.2+1))
  have fedge (n : ℕ) {p q : Site} (h : forward p q) :
      (rightMatching (a n) (b n)).Adj (project n p) (project n q) := by
    rcases p with ⟨ps,x,y⟩
    rcases q with ⟨qs,X,Y⟩
    obtain ⟨rfl,rfl,h⟩ := h
    apply (rightMatching_adj _ _ _ _).2
    rcases h with eq|eq|eq
    · obtain ⟨hx,hy⟩ := Prod.mk.inj eq
      subst X
      subst Y
      exact Or.inl rfl
    · obtain ⟨hx,hy⟩ := Prod.mk.inj eq
      subst X
      subst Y
      apply Or.inr ∘ Or.inl
      change Multiplicative.ofAdd ((↑(x+1):ZMod n),(↑y:ZMod n)) =
        Multiplicative.ofAdd ((↑x:ZMod n)+1,(↑y:ZMod n)+0)
      simp
    · obtain ⟨hx,hy⟩ := Prod.mk.inj eq
      subst X
      subst Y
      right; right
      change Multiplicative.ofAdd ((↑x:ZMod n),(↑(y+1):ZMod n)) =
        Multiplicative.ofAdd ((↑x:ZMod n)+0,(↑y:ZMod n)+1)
      simp
  let verify {d : ℕ} (n : ℕ) (P : Table d) : Prop :=
    let v := fun (c : Fin 3) (i : Fin (d+1)) => project n (P c i)
    (∀ c,v c 0=v 0 0 ∧ v c (Fin.last d)=v 0 (Fin.last d)) ∧
    v 0 0 ≠ v 0 (Fin.last d) ∧
    (∀ (c : Fin 3) (i : Fin d),forward (P c i.castSucc) (P c i.succ) ∨
      forward (P c i.succ) (P c i.castSucc)) ∧
    (∀ (c : Fin 3) (i : Fin (d+1)), 0 < i.val → i.val < d →
      v c i≠v 0 0 ∧ v c i≠v 0 (Fin.last d)) ∧
    (∀ (c e : Fin 3) (i j : Fin (d+1)), 0 < i.val → i.val < d → 0 < j.val → j.val < d →
      v c i=v e j → c=e ∧ i=j)
  let bounded {d : ℕ} (P : Table d) : Prop :=
    ∀ c e i j, (P c i).1=(P e j).1 →
      ((P c i).2.1-(P e j).2.1).natAbs≤5 ∧ ((P c i).2.2-(P e j).2.2).natAbs≤5
  have large {d n : ℕ} (hn : 5<n) {P : Table d} (hb : bounded P) (h : verify 0 P) :
      verify n P := by
    have sample (c e : Fin 3) (i j : Fin (d+1)) : project n (P c i)=project n (P e j) ↔
        project 0 (P c i)=project 0 (P e j) := by
      let p := P c i
      let q := P e j
      have coord (x y : ℤ) (bound : (x-y).natAbs≤5) :
          (x:ZMod n)=(y:ZMod n) ↔ x=y := by
        constructor
        · intro eq
          have dv:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq.symm
          have z:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (show (x-y).natAbs < (n:ℤ).natAbs by simpa using lt_of_le_of_lt bound hn)
          omega
        · rintro rfl; rfl
      have parts (k : ℕ) : project k (P c i)=project k (P e j) ↔
          p.1=q.1 ∧ (p.2.1:ZMod k)=(q.2.1:ZMod k) ∧ (p.2.2:ZMod k)=(q.2.2:ZMod k) := by
        change (p.1,((p.2.1:ZMod k),(p.2.2:ZMod k)))=(q.1,((q.2.1:ZMod k),(q.2.2:ZMod k))) ↔ _
        simp only [Prod.mk.injEq]
      rw [parts,parts]
      by_cases hs : p.1=q.1
      · obtain ⟨hx,hy⟩:=hb c e i j hs
        change (p.2.1-q.2.1).natAbs≤5 at hx
        change (p.2.2-q.2.2).natAbs≤5 at hy
        rw [coord p.2.1 q.2.1 hx,coord p.2.2 q.2.2 hy]
        rfl
      · simp [hs]
    obtain ⟨ends,ne,st,av,dis⟩ := h
    exact ⟨fun c => ⟨(sample ..).mpr (ends c).1,(sample ..).mpr (ends c).2⟩,
      fun z => ne ((sample ..).mp z),st,
      fun c i a l => ⟨fun z => (av c i a l).1 ((sample ..).mp z),
        fun z => (av c i a l).2 ((sample ..).mp z)⟩,
      fun c e i j a l b m z => dis c e i j a l b m ((sample ..).mp z)⟩
  let three : Table 4 :=
    ![![⟨false,0,0⟩,⟨true,0,0⟩,⟨false,-1,0⟩,⟨true,-1,0⟩,⟨false,-1,-1⟩],
      ![⟨false,0,0⟩,⟨true,1,0⟩,⟨false,1,-1⟩,⟨true,2,-1⟩,⟨false,2,-1⟩],
      ![⟨false,0,0⟩,⟨true,0,1⟩,⟨false,0,1⟩,⟨true,0,2⟩,⟨false,-1,2⟩]]
  let five : Table 8 :=
    ![![⟨false,0,0⟩,⟨true,0,0⟩,⟨false,-1,0⟩,⟨true,-1,0⟩,⟨false,-2,0⟩,⟨true,-2,0⟩,⟨false,-2,-1⟩,⟨true,-2,-1⟩,⟨false,-3,-1⟩],
      ![⟨false,0,0⟩,⟨true,1,0⟩,⟨false,1,0⟩,⟨true,1,1⟩,⟨false,1,1⟩,⟨true,2,1⟩,⟨false,2,0⟩,⟨true,2,0⟩,⟨false,2,-1⟩],
      ![⟨false,0,0⟩,⟨true,0,1⟩,⟨false,-1,1⟩,⟨true,-1,2⟩,⟨false,-2,2⟩,⟨true,-2,3⟩,⟨false,-3,3⟩,⟨true,-3,4⟩,⟨false,-3,4⟩]]
  let wide : Table 16 :=
    ![![⟨false,0,0⟩,⟨true,0,0⟩,⟨false,-1,0⟩,⟨true,-1,1⟩,⟨false,-2,1⟩,⟨true,-2,1⟩,⟨false,-2,0⟩,⟨true,-1,0⟩,⟨false,-1,-1⟩,⟨true,0,-1⟩,⟨false,0,-1⟩,⟨true,1,-1⟩,⟨false,1,-2⟩,⟨true,1,-2⟩,⟨false,0,-2⟩,⟨true,0,-2⟩,⟨false,-1,-2⟩],
      ![⟨false,0,0⟩,⟨true,1,0⟩,⟨false,1,0⟩,⟨true,2,0⟩,⟨false,2,-1⟩,⟨true,2,-1⟩,⟨false,2,-2⟩,⟨true,2,-2⟩,⟨false,2,-3⟩,⟨true,2,-3⟩,⟨false,1,-3⟩,⟨true,1,-3⟩,⟨false,0,-3⟩,⟨true,0,-3⟩,⟨false,-1,-3⟩,⟨true,-1,-2⟩,⟨false,-1,-2⟩],
      ![⟨false,0,0⟩,⟨true,0,1⟩,⟨false,0,1⟩,⟨true,0,2⟩,⟨false,-1,2⟩,⟨true,-1,2⟩,⟨false,-2,2⟩,⟨true,-2,2⟩,⟨false,-3,2⟩,⟨true,-3,2⟩,⟨false,-3,1⟩,⟨true,-3,1⟩,⟨false,-3,0⟩,⟨true,-2,0⟩,⟨false,-2,-1⟩,⟨true,-1,-1⟩,⟨false,-1,-2⟩]]
  let Cert {d n : ℕ} := ∃ (s t : Bool × Plane n) (p : Fin 3 → ℕ → Bool × Plane n), s≠t ∧
        (∀ c,p c 0=s) ∧ (∀ c,p c (d)=t) ∧
        (∀ c i,i<d → (rightMatching (a n) (b n)).Adj (p c i) (p c (i+1))) ∧
        (∀ c i,0 < i → i<d → p c i≠s ∧ p c i≠t) ∧
        (∀ c e i k,0 < i → i<d → 0 < k → k<d → p c i=p e k → c=e ∧ i=k)
  have theta {d n : ℕ} {P : Table d} (ok : verify n P) : Cert (d:=d) (n:=n) := by
    obtain ⟨ends,ne,steps,avoids,distinct⟩ := ok
    let idx (i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩
    refine ⟨project n (P 0 0),project n (P 0 (Fin.last d)),
      fun c i => project n (P c (idx i)),ne,?_,?_,?_,?_,?_⟩
    · intro c
      simpa [idx] using (ends c).1
    · intro c
      simpa [idx,Fin.last] using (ends c).2
    · intro c i hi
      let t : Fin d := ⟨i,hi⟩
      have h1 : idx i=t.castSucc := Fin.ext (Nat.min_eq_left (by omega))
      have h2 : idx (i+1)=t.succ := Fin.ext (Nat.min_eq_left (by omega))
      dsimp only
      rw [h1,h2]
      rcases steps c t with f|r
      · exact fedge n f
      · exact (fedge n r).symm
    · intro c i hi hd
      exact avoids c (idx i) (by simp [idx, Nat.min_eq_left hd.le,hi]) (by simp [idx,hd])
    · intro c e i j hi hid hj hjd eq
      obtain ⟨ce,ij⟩ := distinct c e (idx i) (idx j) (by simp [idx,hid.le,hi])
        (by simp [idx,hid]) (by simp [idx,hjd.le,hj]) (by simp [idx,hjd]) eq
      exact ⟨ce,by simpa [idx,hid.le,hjd.le] using congrArg Fin.val ij⟩
  let checkForward (p q : Site) : Decidable (forward p q) := by dsimp only [forward]; infer_instance
  let checkVerify {d : ℕ} (n : ℕ) (P : Table d) : Decidable (verify n P) := by
    let _ : DecidableEq (Multiplicative (ZMod n × ZMod n)) := inferInstanceAs (DecidableEq (ZMod n × ZMod n))
    dsimp only [verify]
    infer_instance
  let checkBounded {d : ℕ} (P : Table d) : Decidable (bounded P) := by dsimp only [bounded]; infer_instance
  have c3 : verify 3 three := by exact of_decide_eq_true rfl
  have c5 : verify 5 five := by exact of_decide_eq_true rfl
  have cwide : verify 0 wide := by exact of_decide_eq_true rfl
  have bwide : bounded wide := by exact of_decide_eq_true rfl
  obtain ⟨k,hk⟩:=odd
  by_cases h3 : n=3
  · rw [h3]; exact ⟨2,by decide,by decide,theta c3⟩
  by_cases h5 : n=5
  · rw [h5]; exact ⟨3,by decide,by decide,theta c5⟩
  exact ⟨4,by decide,by decide,theta (large (by omega) bwide cwide)⟩
private theorem right_to_left {A : Type} [Group A] (a b : A) :
    SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*a ∨ v.2=u.2*b)) ⊑
    SimpleGraph.fromRel (fun u v : Bool × A =>
      u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2)) := by
  let M := SimpleGraph.fromRel (fun u v : Bool × A =>
    u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=a*u.2 ∨ v.2=b*u.2))
  let j (v : Bool × A) : Bool × A := (!v.1,v.2⁻¹)
  have forward (u v : Bool × A)
      (h : u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*a ∨ v.2=u.2*b)) : M.Adj (j v) (j u) := by
    obtain ⟨s,x⟩ := u
    obtain ⟨t,y⟩ := v
    obtain ⟨rfl,rfl,e⟩ := h
    change y=x ∨ y=x*a ∨ y=x*b at e
    refine ⟨by simp [j],.inl ⟨rfl,rfl,?_⟩⟩
    change x⁻¹=y⁻¹ ∨ x⁻¹=a*y⁻¹ ∨ x⁻¹=b*y⁻¹
    rcases e with rfl|rfl|rfl <;> simp
  refine ⟨⟨⟨j,fun {u v} h => h.2.elim (fun e => (forward u v e).symm) (forward v u)⟩,?_⟩⟩
  rintro ⟨s,x⟩ ⟨t,y⟩ e
  exact Prod.ext (by simpa [j] using congrArg Prod.fst e) (by simpa [j] using congrArg Prod.snd e)

private theorem cardBool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide

private theorem kernel_volume {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    (π : G →* Q) (onto : Function.Surjective π) (K : Subgroup π.ker) :
    Nat.card K * Nat.card Q ≤ Nat.card G := by
  calc
    _ ≤ Nat.card π.ker * Nat.card Q :=
      Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    _ = Nat.card G := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π onto).toEquiv,
        ← π.ker.index_eq_card,π.ker.card_mul_index]

private theorem compose {n h q k j : ℕ} (volume : h*q≤n) (small : 25^k≤625*h^4)
    (weight : 25^j≤q^4) : 25^(k+j)≤625*n^4 := by
  rw [pow_add]
  calc
    _ ≤ (625*h^4)*q^4 := Nat.mul_le_mul small weight
    _ = 625*(h*q)^4 := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ 625*n^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left volume 4)

private theorem terminal {n k : ℕ} (used : 2^k≤2*n) (lo : 2≤k) (hi : k≤5) :
    25^k≤625*n^4 := by
  interval_cases k <;> norm_num at used
  · exact (by norm_num : 625 ≤ 625*2^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  · exact (by norm_num : 15625 ≤ 625*4^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  · exact (by norm_num : 390625 ≤ 625*8^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  · exact (by norm_num : 9765625 ≤ 625*16^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))

set_option maxHeartbeats 1500000 in
/-- In every finite odd solvable generated marking the exponent k of the
simple cycle satisfies 25^k ≤ 625 times the fourth power of the group order. -/
theorem solvable_bound (geom : H2) {A : Type} [Group A] [Finite A] [Group.IsSolvable A]
    (oddA : Odd (Nat.card A)) (a₀ b₀ : A) (a₁ : a₀≠1) (b₁ : b₀≠1) (ab₀ : a₀≠b₀)
    (gen₀ : Subgroup.closure ({a₀,b₀} : Set A)=⊤) :
    ∃ k : ℕ,2≤k ∧ 25^k≤625*(Nat.card A)^4 ∧ cycleGraph (2^k) ⊑
      SimpleGraph.fromRel (fun u v : Bool × A => u.1=false ∧ v.1=true ∧
        (v.2=u.2 ∨ v.2=a₀*u.2 ∨ v.2=b₀*u.2)) := by
  let rightMatching {K : Type} [Group K] (s t : K) : SimpleGraph (Bool × K) :=
    SimpleGraph.fromRel fun u v => u.1=false ∧ v.1=true ∧ (v.2=u.2 ∨ v.2=u.2*s ∨ v.2=u.2*t)
  have rightMatching_adj {K : Type} [Group K] (a b x y : K) :
      (rightMatching a b).Adj (false,x) (true,y) ↔ y=x ∨ y=x*a ∨ y=x*b := by
    simp [rightMatching,SimpleGraph.fromRel_adj]
  let Bounded {G : Type} [Group G] (a b : G) : Prop :=
    ∃ k : ℕ, 2≤k ∧ 25^k≤625*(Nat.card G)^4 ∧ cycleGraph (2^k) ⊑ rightMatching a b
  let Theta {V : Type} (B : SimpleGraph V) (d : ℕ) : Prop := ∃ (s t : V) (p : Fin 3 → ℕ → V), s≠t ∧
        (∀ c,p c 0=s) ∧ (∀ c,p c (d)=t) ∧
        (∀ c i,i<d → B.Adj (p c i) (p c (i+1))) ∧
        (∀ c i,0 < i → i<d → p c i≠s ∧ p c i≠t) ∧
        (∀ c e i k,0 < i → i<d → 0 < k → k<d → p c i=p e k → c=e ∧ i=k)
  have vertex_count {V : Type} [Finite V] {B : SimpleGraph V} {d : ℕ}
      (T : Theta B d) (hd : 1 ≤ d) : 2 + 3 * (d-1) ≤ Nat.card V := by
    obtain ⟨src,dst,arm,ends,_,_,_,avoid,distinct⟩ := T
    let idx (i : Fin (d-1)) : ℕ := i.val+1
    have pos (i : Fin (d-1)) : 0 < idx i := by simp [idx]
    have lt (i : Fin (d-1)) : idx i < d := by have := i.isLt; dsimp [idx]; omega
    let site : Bool ⊕ (Fin 3 × Fin (d-1)) → V :=
      Sum.elim (fun b => if b then dst else src) (fun z => arm z.1 (idx z.2))
    have inj : Function.Injective site := by
      rintro (a|⟨c,i⟩) (b|⟨e,j⟩) eq
      · cases a <;> cases b <;> first | rfl | exact (ends eq).elim | exact (ends eq.symm).elim
      · cases a
        · exact ((avoid e (idx j) (pos j) (lt j)).1 eq.symm).elim
        · exact ((avoid e (idx j) (pos j) (lt j)).2 eq.symm).elim
      · cases b
        · exact ((avoid c (idx i) (pos i) (lt i)).1 eq).elim
        · exact ((avoid c (idx i) (pos i) (lt i)).2 eq).elim
      · obtain ⟨rfl,h⟩:=distinct c e _ _ (pos i) (lt i) (pos j) (lt j) eq
        have ij : i=j := Fin.ext (by simpa [idx] using h)
        rw [ij]
    simpa only [Nat.card_sum, Nat.card_prod, cardBool, Nat.card_fin] using
      Nat.card_le_card_of_injective site inj
  have quotient_weight {Q : Type} [Group Q] [Finite Q] {a b : Q} {j : ℕ}
      (T : Theta (rightMatching a b) (2^j)) (hj : 1≤j) (jsmall : j≤4)
      (ho : Odd (Nat.card Q)) : 25^j ≤ Nat.card Q ^ 4 := by
    obtain ⟨k,hk⟩:=ho
    have cap:=vertex_count T (Nat.one_le_pow _ _ (by decide))
    rw [Nat.card_prod,cardBool] at cap
    interval_cases j <;> norm_num at cap ⊢
    · exact (by norm_num : 25 ≤ 3^4).trans (Nat.pow_le_pow_left (by omega) 4)
    · exact (by norm_num : 625 ≤ 7^4).trans (Nat.pow_le_pow_left (by omega) 4)
    · exact (by norm_num : 15625 ≤ 13^4).trans (Nat.pow_le_pow_left (by omega) 4)
    · exact (by norm_num : 390625 ≤ 25^4).trans (Nat.pow_le_pow_left (by omega) 4)
  have kernel_smaller {G Q : Type} [Group G] [Group Q] [Finite G] [Nontrivial Q] (π : G →* Q) (surj : Function.Surjective π) :
      Nat.card π.ker<Nat.card G := by
    by_contra! le
    obtain ⟨q,hq⟩ := exists_ne (1:Q)
    obtain ⟨x,hx⟩ := surj q
    obtain ⟨h,eq⟩ := (Subtype.val_injective.bijective_of_nat_card_le le).2 x
    exact hq (hx ▸ eq ▸ h.property)
  have base {G : Type} [Group G] [Finite G] {a b : G} {k : ℕ}
      (lo : 2≤k) (hi : k≤5) (cycle : cycleGraph (2^k) ⊑ rightMatching a b) : Bounded a b := by
    obtain ⟨f⟩:=cycle
    have size:=Nat.card_le_card_of_injective f f.injective
    rw [Nat.card_fin,Nat.card_prod,show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card]; decide] at size
    exact ⟨k,lo,terminal size lo hi,⟨f⟩⟩
  have commuting_base {G : Type} [Group G] [Finite G] (a b : G)
      (comm : Commute a b) (a1 : a≠1) (b1 : b≠1) (ne : a≠b) : Bounded a b := by
    let p := Equiv.mulRight a
    let q := Equiv.mulRight b
    have sep (x : G) : p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x := by
      change x*a≠x ∧ x*b≠x ∧ x*a≠x*b
      simpa using And.intro a1 (And.intro b1 ne)
    have eq (x : G) : p (q x)=q (p x) := by
      change x*b*a=x*a*b
      rw [mul_assoc,mul_assoc,comm.eq]
    rcases OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1.LocalCommutation.near0 (rightMatching a b) p q sep
      (fun z => (rightMatching_adj a b z _).mpr (.inl rfl))
      (fun z => (rightMatching_adj a b z _).mpr (.inr (.inl rfl)))
      (fun z => (rightMatching_adj a b z _).mpr (.inr (.inr rfl))) 1 (eq _) (eq _) (eq _) (eq _) with h|h|h
    · exact base (k:=2) (by decide) (by decide) h
    · exact base (k:=3) (by decide) (by decide) h
    · exact base (k:=4) (by decide) (by decide) h
  have lift_bound {G Q : Type} [Group G] [Finite G] [Group Q] [Nontrivial Q]
      [Group.IsSolvable G] (odd : Odd (Nat.card G)) (π : G →* Q) (onto : Function.Surjective π)
      (a b : G) {j : ℕ} (hj : 1≤j) (small : j≤4)
      (T : Theta (rightMatching (π a) (π b)) (2^j))
      (ih : ∀ (H : Subgroup π.ker) (s t : H), s≠1 → t≠1 → s≠t →
        Subgroup.closure ({s,t} : Set H)=⊤ → Bounded s t) : Bounded a b := by
    let _ := Finite.of_surjective π onto
    have oddQ : Odd (Nat.card Q) := odd.of_dvd_nat (by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π onto).toEquiv]
      exact π.ker.card_quotient_dvd_card)
    have weight:=quotient_weight T hj small oddQ
    have hd : 2≤2^j := (show 2^1≤2^j from Nat.pow_le_pow_right (by decide) hj)
    rcases quotient_lengths π a b onto (by omega : 0 < 2^j) T with h|⟨H,s,t,s1,t1,st,gen,expand⟩
    · exact base (k:=j+1) (by omega) (by omega) (by rw [Nat.pow_succ,Nat.mul_comm]; exact h)
    · obtain ⟨k,lo,cap,cyc⟩:=ih H s t s1 t1 st gen
      have len : 3≤2^k := (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) lo)
      exact ⟨k+j,by omega,compose (kernel_volume π onto H) cap weight,
        by rw [Nat.pow_add,Nat.mul_comm]; exact expand _ len cyc⟩
  have go (n : ℕ) : ∀ (K : Type) [Group K] [Finite K] [Group.IsSolvable K],
      Nat.card K=n → Odd (Nat.card K) → ∀ s t : K, s≠1 → t≠1 → s≠t →
      Subgroup.closure ({s,t} : Set K)=⊤ → Bounded s t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro K _ _ _ card ho s t s1 t1 st genK
      by_cases ab : Commute s t
      · exact commuting_base s t ab s1 t1 st
      have step {Q : Type} [Group Q] [Nontrivial Q] (π : K →* Q) (onto : Function.Surjective π)
          {j : ℕ} (hj : 1≤j) (hi : j≤4) (T : Theta (rightMatching (π s) (π t)) (2^j)) :
          Bounded s t := by
        apply lift_bound ho π onto s t hj hi T
        intro H
        exact ih (Nat.card H) ((lt_of_le_of_lt
          (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
          (kernel_smaller π onto)).trans_le card.le) H rfl
          (ho.of_dvd_nat (H.card_subgroup_dvd_card.trans π.ker.card_subgroup_dvd_card))
      have nc : ¬ IsMulCommutative K := fun h => ab (h.is_comm.comm s t)
      obtain ⟨M, inst, f, sur, nonab, least⟩ := minimal_image K nc
      have : Finite M := Finite.of_surjective f sur
      have : Group.IsSolvable M := Group.isSolvable_of_surjective sur
      have oddM : Odd (Nat.card M) := ho.of_dvd_nat (by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f sur).toEquiv]
        exact f.ker.card_quotient_dvd_card)
      have gm : Subgroup.closure ({f s, f t} : Set M) = ⊤ := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, genK, ← MonoidHom.range_eq_map]
        exact f.range_eq_top_of_surjective sur
      have comm : ¬ Commute (f s) (f t) :=
        fun h => nonab (commute_of_generating_pair _ _ gm h)
      by_cases cm : IsCyclic (Abelianization M)
      · obtain ⟨abM, torsion⟩ := elementary nonab least
        obtain ⟨split, free⟩ := split_free nonab least abM
        let q : M →* Abelianization M := Abelianization.of
        have genq : Subgroup.closure ({q (f s), q (f t)} : Set (Abelianization M)) = ⊤ := by
          rw [← Set.image_pair, ← MonoidHom.map_closure, gm, ← MonoidHom.range_eq_map]
          exact q.range_eq_top_of_surjective (QuotientGroup.mk'_surjective _)
        obtain ⟨u,v,hu,hv,uv,Q,_,_,π,onto,j,hj,hi,T⟩ :=
          geom M oddM nonab abM cm least torsion split free _ _ genq
        obtain ⟨e,es,et⟩ := move_lifts abM least (f s) (f t) u v comm uv hu hv
        apply step (π.comp (e.toMonoidHom.comp f)) (onto.comp (e.surjective.comp sur)) hj hi
        simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, es, et] using T
      · obtain ⟨p,prime,op,π,onto,fa,fb⟩:=
          marked_abelianization oddM (f s) (f t) gm cm
        have low:=prime.two_le
        have lb : 3≤p := by obtain ⟨l,hl⟩:=op; omega
        let _ : Fact p.Prime := ⟨prime⟩
        obtain ⟨j,hj,hi,T⟩:=prime_plane op lb
        apply step (π.comp f) (onto.comp sur) hj hi
        simpa only [MonoidHom.comp_apply,fa,fb] using T
  obtain ⟨e,lo,cap,cycle⟩ := go (Nat.card A) A rfl oddA a₀ b₀ a₁ b₁ ab₀ gen₀
  exact ⟨e,lo,cap,cycle.trans (right_to_left _ _)⟩

end RegularMatching

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro localTest geometry A _ _ a b gen a1 b1 ab _ _ odd
  have : Group.IsSolvable A := odd_solvable localTest A odd
  obtain ⟨k,lo,_,cycle⟩ := solvable_bound geometry odd a b a1 b1 ab gen
  exact ⟨k,lo,cycle⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
