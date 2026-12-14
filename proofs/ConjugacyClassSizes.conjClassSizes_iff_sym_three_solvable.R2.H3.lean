import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
import Mathlib
/-! Credits: @Narden91 (R2.H2), @CameronTofer (claude-code, codex, m1-carbon) -/
open Subgroup (card_bot card_dvd_of_le card_eq_one card_le_of_le card_map_of_injective card_subgroup_dvd_card card_top center center_le_centralizer centralizer centralizer_eq_top_iff_subset closure_le coe_bot coe_mul coe_one coe_pow commutator_self_eq_bot_iff eq_bot_of_card_eq eq_of_le_of_card_ge eq_top_of_card_eq equivMapOfInjective inclusion index_dvd_of_le index_eq_card index_eq_one index_ker index_map_eq index_mul_card map_commutator map_le_iff_le_comap map_mono map_subtype_le mem_bot mem_center_iff mem_centralizer_iff mem_centralizer_singleton_iff mem_mk mem_subgroupOf mem_sup_left mem_sup_right mem_top mem_zpowers mem_zpowers_iff normal_inf_normal normal_of_index_eq_two normal_subgroupOf normalizer npow_mem_zpowers orderOf_coe orderOf_mk subgroupOfEquivOfLe zpowers zpowers_le)
open Nat (Coprime ModEq card card_coe_set_eq card_congr card_eq_fintype_card card_eq_one_iff_unique card_fin card_le_card_of_injective card_perm card_pos card_prod card_zpowers cast_ne_zero cast_one cast_pow coprime_comm dvd_one dvd_prime eq_one_of_dvd_coprimes find le_of_dvd mem_divisors mem_primeFactors mul_mod pow_le_pow_right prime_five prime_three prime_two strong_induction_on succ_ne_zero)
open QuotientGroup (eq eq_one_iff kerLift kerLift_injective ker_mk' lift lift_mk map mk mk' quotientKerEquivOfSurjective quotientKerEquivRange)
open Subtype (ext ext_iff mk val)
lemma M2{G:Type*}[Group G]{a b c:G}:a*b⁻¹=c↔a=c*b:=mul_inv_eq_iff_eq_mul
lemma M3{G:Type*}[Monoid G]{x:G}{n:ℕ}(h:x^n=1):orderOf x∣n:=orderOf_dvd_of_pow_eq_one h
lemma M4{G:Type*}[Monoid G](x:G):x^orderOf x=1:=pow_orderOf_eq_one x
lemma M5{G:Type*}[Group G](H:Subgroup G):card G=card (G⧸H)*card H:=Subgroup.card_eq_card_quotient_mul_card_subgroup H
lemma M6{G:Type*}[Group G](N:Subgroup G)[N.Normal]:Function.Surjective (mk' N):=QuotientGroup.mk'_surjective N
namespace OMA.N0
open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
section Rationality
abbrev q01 (Q:Type*) [Group Q]:Prop :=
 ∀(x:Q) (k:ℕ),k.Coprime (orderOf x) → IsConj x (x^k)
lemma q1n {G:Type*} [Group G] [Fintype G]
  (h:HasDistinctConjClassSizes G):q01 G :=
 fun x _ hk=>isConj_pow_of_coprime h x hk
lemma q1h {Q:Type*} [Group Q] [Finite Q]
   (hr:q01 Q) (x:Q):IsConj x x⁻¹:=by
 by_cases hx:x=1
 · subst hx;simp
 have z3:0 < orderOf x:=orderOf_pos x;have z2:orderOf x≠1:=mt orderOf_eq_one_iff.mp hx
 have z0:(orderOf x - 1).Coprime (orderOf x):=by
   rw [coprime_comm]
   have z1:orderOf x=(orderOf x - 1)+1:=by omega
   conv_lhs=>rw [z1]
   exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
 have z4:x^(orderOf x - 1)=x⁻¹:=by
   apply mul_right_cancel (b:=x)
   rw [← pow_succ, show orderOf x - 1 + 1 = orderOf x by omega, M4,
     inv_mul_cancel]
 exact z4 ▸ hr x (orderOf x - 1) z0
lemma q1o {Q:Type*} [Group Q] [Finite Q]
   (hr:q01 Q) (K:Subgroup Q) [K.Normal]:q01 (Q⧸K):=by
 classical
 intro q k hk;obtain ⟨x,rfl⟩:=M6 K q;let f:=mk' K;let d:=orderOf (f x);let n:=orderOf x;have z3:0 < d:=orderOf_pos (f x);have z6:0 < n:=orderOf_pos x;have z4:d∣n:=orderOf_map_dvd f x;let S:=n.primeFactors.filter (fun p=>¬ p∣d);let m := ∏ p∈S,p
 have z1:d.Coprime m:=by
   refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
   have zd:=(Finset.mem_filter.mp hp).1;have z7:=(Finset.mem_filter.mp hp).2
   exact (Nat.prime_of_mem_primeFactors zd).coprime_iff_not_dvd.mpr z7 |>.symm
 let r:=Nat.chineseRemainder z1 k 1
 have zj:r.1 ≡ k [MOD d]:=r.2.1;have zk:r.1 ≡ 1 [MOD m]:=r.2.2
 have z2:r.1.Coprime n:=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra z8
   obtain ⟨p,hp,zb⟩:=Nat.exists_prime_and_dvd z8;have zi:p∣r.1:=zb.trans (Nat.gcd_dvd_left _ _);have zg:p∣n:=zb.trans (Nat.gcd_dvd_right _ _)
   by_cases zc:p∣d
   · have ze:p∣k:=(ModEq.dvd_iff (zj.of_dvd zc) dvd_rfl).mp zi
     have z5:p∣k.gcd d:=Nat.dvd_gcd ze zc;rw [hk] at z5;exact hp.not_dvd_one z5
   · have za:p∈S:=Finset.mem_filter.mpr
       ⟨mem_primeFactors.mpr ⟨hp,zg,z6.ne'⟩,zc⟩
     have zf:p∣m:=Finset.dvd_prod_of_mem id za
     have z9:p∣1:=(ModEq.dvd_iff (zk.of_dvd zf) dvd_rfl).mp zi;exact hp.not_dvd_one z9
 have z0:=f.map_isConj (hr x r.1 z2)
 rw [map_pow] at z0;have zh:(f x)^r.1=(f x)^k:=pow_eq_pow_iff_modEq.mpr zj;exact zh ▸ z0
lemma q1i {Q:Type*} [Group Q] [Finite Q]
  (hr:q01 Q) {x y:Q} (z7:zpowers x=zpowers y) :
  IsConj x y:=by
 have z9:y∈zpowers x:=z7 ▸ mem_zpowers y
 have z8:x∈zpowers y:=z7.symm ▸ mem_zpowers x;obtain ⟨i,hi⟩:=z9;have z5:0 < orderOf x:=orderOf_pos x;let k:ℕ:=(i % (orderOf x:ℤ)).toNat
 have z1:x^k=y:=by
  rw [← hi, ← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))]
  exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq i (orderOf x))
 obtain ⟨j,hj⟩:=z8
 have z6:0 < orderOf y:=orderOf_pos y;let l:ℕ:=(j % (orderOf y:ℤ)).toNat
 have z3:y^l=x:=by
  rw [← hj, ← zpow_natCast,Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))]
  exact zpow_eq_zpow_iff_modEq.mpr (Int.mod_modEq j (orderOf y))
 have z2:x^(k*l)=x^1:=by
  rw [pow_mul,z1,z3,pow_one]
 have z4:k*l ≡ 1 [MOD orderOf x]:=pow_eq_pow_iff_modEq.mp z2
 have z0:k.Coprime (orderOf x):=by
  rw [Nat.coprime_iff_gcd_eq_one];apply dvd_one.mp
  have h1:Nat.gcd k (orderOf x)∣k*l :=
   (Nat.gcd_dvd_left k (orderOf x)).trans (dvd_mul_right k l)
  exact (ModEq.dvd_iff (z4.of_dvd (Nat.gcd_dvd_right k (orderOf x))) dvd_rfl).mp h1
 exact z1 ▸ hr x k z0
lemma q1S {Q:Type*} [Group Q] [Finite Q]
  (hr:q01 Q) (x:Q) :
  Function.Surjective (zpowers x).normalizerMonoidHom:=by
 let A:=zpowers x
 let a:A:=⟨x,mem_zpowers x⟩
 have z0 (y:A):∃ i:ℤ,a^i=y:=by
  obtain ⟨i,hi⟩:=y.2;exact ⟨i,ext hi⟩
 intro e
 let z:Q:=e a
 have z2:zpowers z=A:=by
  refine le_antisymm (zpowers_le.mpr (e a).2) ?_
  intro y hy;obtain ⟨i,hi⟩:=z0 (e.symm ⟨y,hy⟩)
  exact ⟨i,congrArg val (show (e a)^i=⟨y,hy⟩ by
   rw [← map_zpow,hi,e.apply_symm_apply])⟩
 obtain ⟨g,hg⟩:=isConj_iff.mp (q1i hr z2.symm)
 have z1:g∈normalizer (A:Set Q):=by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq];change (zpowers x).map (MulAut.conj g).toMonoidHom=A;rw [MonoidHom.map_zpowers];change zpowers (g*x*g⁻¹)=A;rwa [hg]
 refine ⟨⟨g,z1⟩, ?_⟩
 apply MulEquiv.ext
 intro y;obtain ⟨i,rfl⟩:=z0 y;simp only [map_zpow];exact congrArg (fun b:A=>b^i) (ext hg)
lemma q21 {Q:Type*} [Group Q] [Finite Q]
  (hr:q01 Q) (x:Q) :
  orderOf x*(orderOf x).totient∣card Q:=by
 let A:=zpowers x
 let N:=normalizer (A:Set Q);let f:=A.normalizerMonoidHom
 have z0:A.subgroupOf N ≤ f.ker:=by
  change A.subgroupOf N ≤ A.normalizerMonoidHom.ker;rw [Subgroup.normalizerMonoidHom_ker];intro y hy;exact A.le_centralizer hy
 have hi:f.ker.index=(orderOf x).totient:=by
  rw [index_ker,MonoidHom.range_eq_top.mpr (q1S hr x),
   card_top,IsCyclic.card_mulAut,card_zpowers]
 have z1:(orderOf x).totient∣A.index:=by
  rw [← hi];exact (index_dvd_of_le z0).trans (Subgroup.relIndex_dvd_index_of_le A.le_normalizer)
 rw [← A.card_mul_index,card_zpowers]
 exact Nat.mul_dvd_mul_left _ z1
lemma q0j {Q:Type*} [Group Q]
   [Finite Q] (hr:q01 Q) (P:Sylow 2 Q) (A:Subgroup P) [IsCyclic A]
   (hi:A.index=2):card P ≤ 8:=by
 have z1:=A.card_mul_index
 rw [hi] at z1;obtain ⟨x,hx⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=A);obtain ⟨n,hn⟩:=(P.isPGroup'.to_subgroup A).exists_card_eq
 obtain _ | n:=n
 · rw [← z1,hn];decide
 have hd:=q21 hr ((x:P):Q)
 rw [orderOf_coe,orderOf_coe,hx,hn,Nat.totient_prime_pow_succ prime_two,
   show 2 - 1=1 by rfl,Nat.mul_one, ← pow_add] at hd
 have h:=le_of_dvd (card_pos (α:=P)) (P.pow_dvd_card_of_pow_dvd_card hd)
 rw [← z1,hn, ← pow_succ] at h
 have z0:n+1+n ≤ n+1+1:=(Nat.pow_le_pow_iff_right (by decide:1 < 2)).mp h
 have:n ≤ 1:=by omega
 interval_cases n <;> rw [← z1,hn] <;> decide
lemma q0m {P:Type*} [Group P] [Fintype P]
  (hp:IsPGroup 2 P) {x:P} (hP:4 < card P)
  (hc:card (centralizer ({x}:Set P)) ≤ 4) :
  card (center P)=2:=by
 let C:=centralizer ({x}:Set P)
 have:Nontrivial P:=Finite.one_lt_card_iff_nontrivial.mp (by omega)
 have z4:=(center P).one_lt_card_iff_ne_bot.mpr hp.bot_lt_center.ne';have z1:center P ≤ C:=center_le_centralizer _
 have z2:card (center P) < 4:=by
  by_contra! hZ
  have z0:=eq_of_le_of_card_ge z1 (hc.trans hZ);have hx:x∈center P:=z0 ▸ mem_centralizer_singleton_iff.mpr rfl;have z3:C=⊤:=centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hx);change card C ≤ 4 at hc;rw [z3,card_top] at hc;omega
 rcases (hp.to_subgroup (center P)).card_eq_or_dvd with h | h <;> omega
lemma q1v {P : Type*} [Group P] [Fintype P]
   (hZ : card (center P) = 2) (a : P) {d : ℕ} (hd : 0 < d)
   (hq : orderOf (mk' (center P) a) = 4 * d)
   (hN : (zpowers (mk' (center P) a)).Normal) :
   orderOf a = 8 * d := by
 let Z := center P
 let f := mk' Z
 have hs (z : P) (hz : z ∈ Z) : z ^ 2 = 1 := by
   have he := pow_card_eq_one' (x := (⟨z, hz⟩ : Z))
   change card Z = 2 at hZ
   rw [hZ] at he
   exact congrArg val he
 let w := a ^ (2 * d)
 have hw : f w ≠ 1 := by
   intro hw
   change f (a ^ (2 * d)) = 1 at hw
   rw [map_pow] at hw
   have z5 := M3 hw
   rw [show orderOf (f a) = 4 * d from hq] at z5
   have := le_of_dvd (by omega : 0 < 2 * d) z5
   omega
 have hn : a ^ (4 * d) ≠ 1 := by
   intro ha
   have za : w ≠ 1 := fun h => hw (h ▸ f.map_one)
   have zc : w ^ 2 = 1 := by
     change (a ^ (2 * d)) ^ 2 = 1
     rw [← pow_mul, show 2 * d * 2 = 4 * d by omega, ha]
   have zb : orderOf w = 2 := ((dvd_prime prime_two).mp
     (M3 zc)).resolve_left (fun h => za (orderOf_eq_one_iff.mp h))
   have z0 : w ∈ Z := by
     apply mem_center_iff.mpr
     intro g
     have z7 := hN.conj_mem (f a) (mem_zpowers _) (f g)
     obtain ⟨j, hj⟩ := z7
     change f a ^ j = f g * f a * (f g)⁻¹ at hj
     let z := (a ^ j)⁻¹ * (g * a * g⁻¹)
     have hz : z ∈ Z := (eq_one_iff _).mp (by
       change f ((a ^ j)⁻¹ * (g * a * g⁻¹)) = 1
       simp only [map_mul, map_inv, map_zpow, hj, inv_mul_cancel])
     have z1 : g * a * g⁻¹ = a ^ j * z := by dsimp [z]; group
     have z4 : Commute (a ^ j) z := mem_center_iff.mp hz _
     have he : g * w * g⁻¹ = w ^ j := by
       change g * a ^ (2 * d) * g⁻¹ = (a ^ (2 * d)) ^ j
       rw [← conj_pow, z1, z4.mul_pow, pow_mul z, hs z hz, one_pow, mul_one]
       rw [← zpow_natCast (a ^ j), ← zpow_mul, ← zpow_natCast a, ← zpow_mul, mul_comm]
     have z6 : g * w * g⁻¹ ≠ 1 := by
       intro hh
       apply za
       calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
         _ = 1 := by rw [hh]; group
     have hh := eq_one_or_eq_of_mem_of_card_eq_two
       (card_zpowers (a := w) |>.trans zb) (mem_zpowers w) za
       (show g * w * g⁻¹ ∈ zpowers w from ⟨j, he.symm⟩)
     exact M2.mp (hh.resolve_left z6)
   exact hw ((eq_one_iff _).mpr z0)
 have z3 : a ^ (4 * d) ∈ Z := (eq_one_iff _).mp (by
   change f (a ^ (4 * d)) = 1
   rw [map_pow, ← hq]
   exact M4 _)
 have z2 : orderOf a ∣ (4 * d) * 2 := M3 (by
   rw [pow_mul]; exact hs _ z3)
 have z8 := orderOf_map_dvd f a
 rw [show orderOf (f a) = 4 * d from hq] at z8
 obtain ⟨r, hr⟩ := z8
 rw [hr] at z2
 have z9 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 4 * d) z2
 rcases (dvd_prime prime_two).mp z9 with h | h
 · rw [h, mul_one] at hr
   exact False.elim (hn (hr ▸ M4 a))
 · rw [hr, h]; omega
lemma q0R {P:Type*} [Group P] [Fintype P]
   (hP:card P=8) {x:P} (hc:card (centralizer ({x}:Set P)) ≤ 4) :
   ∃ a:P,orderOf a=4:=by
 have z0:∃ y:P,y^2≠1:=by
   by_contra! z2
   have hr (y:P):y⁻¹=y:=inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using z2 y)
   have z3:centralizer ({x}:Set P)=⊤:=top_unique fun y _ =>
     mem_centralizer_singleton_iff.mpr (by
       have he:=hr (x*y)
       rwa [mul_inv_rev,hr y,hr x] at he)
   rw [z3,card_top,hP] at hc
   omega
 obtain ⟨y,hy⟩:=z0
 have hd:=orderOf_dvd_natCard y;rw [hP] at hd;obtain ⟨i,z1,hi⟩:=(Nat.dvd_prime_pow prime_two (m:=3)).mp hd
 interval_cases i
 · have:=M4 y
   simp only [hi,pow_zero,pow_one] at this
   exact False.elim (hy (by simp [this]))
 · exact False.elim (hy (by simpa only [hi,pow_one] using M4 y))
 · exact ⟨y,hi⟩
 · exact ⟨y^2,by rw [orderOf_pow,hi];decide⟩
lemma q0O (n:ℕ) :
   ∀{P:Type*} [Group P] [Fintype P],IsPGroup 2 P → card P=2^(n+3) →
     ∀ x:P,card (centralizer ({x}:Set P)) ≤ 4 →
       ∃ a:P,orderOf a=2^(n+2):=by
 induction n with
 | zero =>
   intro P _ _ _ hP x hc
   exact q0R hP hc
 | succ n ih =>
   intro P _ _ hp hP x hc
   classical
   let Z:=center P;let f:=mk' Z
   have z1:4 < card P:=by
     rw [hP];exact Nat.pow_lt_pow_right (by decide:1 < 2) (by omega:2 < n+1+3)
   have hZ:card Z=2:=q0m hp z1 hc
   let:Fintype (P⧸Z):=Fintype.ofFinite _
   have z2:card (P⧸Z)=2^(n+3):=by
     have he:=M5 Z
     rw [hP,hZ,show n+1+3=(n+3)+1 by omega,pow_succ] at he
     omega
   obtain ⟨q,hq⟩:=ih (hp.to_quotient Z) z2 (f x) ((card_centralizer_quotient_le Z x).trans hc)
   obtain ⟨a,rfl⟩:=M6 Z q
   have hA:(zpowers (f a)).index=2:=by
     have he:=(zpowers (f a)).card_mul_index
     rw [card_zpowers,hq,z2,show n+3=(n+2)+1 by omega,pow_succ] at he
     exact Nat.eq_of_mul_eq_mul_left (by positivity) he
   have z0:orderOf (f a)=4*2^n:=by rw [hq,pow_add];ring
   refine ⟨a, ?_⟩
   have ha := q1v hZ a (by positivity : 0 < 2 ^ n) z0
     (normal_of_index_eq_two hA)
   rw [ha,show n+1+2=n+3 by omega,pow_add];ring
lemma q0k {Q:Type*} [Group Q]
   [Fintype Q] (hr:q01 Q) (P:Sylow 2 Q) (x:P)
   (hc:card (centralizer ({x}:Set P)) ≤ 4):card P ≤ 8:=by
 classical
 obtain ⟨n,hn⟩:=P.isPGroup'.exists_card_eq
 rcases n with _ | _ | _ | n
 · rw [hn];decide
 · rw [hn];decide
 · rw [hn];decide
 obtain ⟨a,ha⟩:=q0O n P.isPGroup' hn x hc
 have hA:(zpowers a).index=2:=by
   have he:=(zpowers a).card_mul_index
   rw [card_zpowers,ha,hn,show n+3=(n+2)+1 by omega,pow_succ] at he
   exact Nat.eq_of_mul_eq_mul_left (by positivity) he
 exact q0j hr P _ hA
lemma q0V {Q : Type*} [Group Q]
   [Fintype Q] (hr : q01 Q) (N : Subgroup Q) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
   {z : Q} (hz : orderOf z = p) (z0 : N ≤ centralizer ({z} : Set Q)) :
   ∃ q : Q ⧸ N, p - 1 ∣ orderOf q := by
 classical
 obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
 rw [card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hu
 let r := (u : ZMod p).val
 have z2 : r.Coprime (orderOf z) := hz ▸ ZMod.val_coe_unit_coprime u
 obtain ⟨g, hg⟩ := isConj_iff.mp (hr z r z2)
 have z5 (i : ℕ) : g ^ i * z * (g ^ i)⁻¹ = z ^ (r ^ i) := by
   induction i with
   | zero => simp
   | succ i ih =>
     calc
       _ = g ^ i * (g * z * g⁻¹) * (g ^ i)⁻¹ := by rw [pow_succ]; group
       _ = (g ^ i * z * (g ^ i)⁻¹) ^ r := by rw [hg, conj_pow]
       _ = _ := by rw [ih, ← pow_mul, pow_succ]
 let q := mk' N g
 refine ⟨q, ?_⟩
 have z3 : g ^ orderOf q ∈ N := (eq_one_iff _).mp (by
   change mk' N (g ^ orderOf q) = 1
   rw [map_pow]
   exact M4 q)
 have z1 := mem_centralizer_singleton_iff.mp (z0 z3)
 have he : z ^ (r ^ orderOf q) = z ^ (1 : ℕ) := by
   rw [← z5, z1, mul_inv_cancel_right, pow_one]
 have z4 := pow_eq_pow_iff_modEq.mp he
 rw [hz] at z4
 rw [← hu]
 apply M3
 apply Units.ext
 simpa only [cast_pow, r, ZMod.natCast_zmod_val, cast_one, Units.val_pow_eq_pow_val,
   Units.val_one] using ((ZMod.natCast_eq_natCast_iff _ _ _).mpr z4)
lemma q2d {Q:Type*} [Group Q] [Fintype Q]
   (hr:q01 Q) {x:Q} (hx:orderOf x=10):16∣card Q:=by
 classical
 let A:=zpowers x;let N:=normalizer (A:Set Q);let a:A:=⟨x,mem_zpowers x⟩
 obtain ⟨b,hb⟩:=isConj_iff.mp (hr x 3 (by rw [hx];decide))
 have z9:zpowers (x^3)=A:=by
   apply le_antisymm (zpowers_le.mpr (npow_mem_zpowers x 3))
   apply zpowers_le.mpr
   have h7:(x^3)^7=x:=by
     rw [← pow_mul, show 3 * 7 = 10 * 2 + 1 by rfl, pow_add, pow_mul,
       show x ^ 10 = 1 from hx ▸ M4 x, one_pow, one_mul, pow_one]
   exact ⟨7,by simpa using h7⟩
 have z4:b∈N:=by
   rw [Subgroup.mem_normalizer_iff_map_conj_eq];change (zpowers x).map (MulAut.conj b).toMonoidHom=A;rw [MonoidHom.map_zpowers];change zpowers (b*x*b⁻¹)=A;rwa [hb]
 let D:=centralizer ({b}:Set Q)⊓N
 let f:=A.normalizerMonoidHom.comp (inclusion (show D ≤ N from inf_le_right));let u:D:=⟨b,mem_centralizer_singleton_iff.mpr rfl,z4⟩;have zg:f u a=a^3:=ext hb
 have z7:(f u)^2≠1:=by
   intro he
   have hu:f u (f u a)=a:=by
     change ((f u)^2) a=a;rw [he];rfl
   rw [zg,map_pow,zg, ← pow_mul] at hu
   have zj:x^9=x:=congrArg val hu
   have zi:x^8=1 :=
     mul_right_cancel (b:=x) (by simpa only [← pow_succ,one_mul] using zj)
   have hd:=M3 zi
   rw [hx] at hd;omega
 have z2:card (MulAut A)=4:=by rw [IsCyclic.card_mulAut,card_zpowers,hx];decide
 have z8:orderOf (f u)=4:=by
   have hd:=orderOf_dvd_natCard (f u);rw [z2] at hd;have hn:¬ orderOf (f u)∣2:=fun hh=>z7 (orderOf_dvd_iff_pow_eq_one.mp hh);have hp:=orderOf_pos (f u)
   have zb:=le_of_dvd (by decide:0 < 4) hd
   interval_cases n:orderOf (f u) <;> omega
 have zc:4∣card f.range:=by
   let v:f.range:=⟨f u,u,rfl⟩;rw [← z8, ← show orderOf v=orderOf (f u) from orderOf_mk _ _];exact orderOf_dvd_natCard v
 let t:=x^5
 have zd:orderOf t=2:=by
   rw [orderOf_pow_of_dvd (by decide:(5:ℕ)≠0) (hx ▸ (by decide:5∣10)),hx]
 have z5:b*t*b⁻¹=t:=by
   have he:=congrArg (fun v:Q=>v^5) hb;simp only [conj_pow, ← pow_mul] at he;have z0:x^(3*5)=x^10*x^5:=pow_add x 10 5;have zh:x^10=1:=hx ▸ M4 x
   simpa only [z0,zh,one_mul] using he
 have ze:t∈A:=npow_mem_zpowers x 5
 let v:D:=⟨t,mem_centralizer_singleton_iff.mpr (M2.mp z5).symm,
   A.le_normalizer ze⟩
 have hv:v∈f.ker:=by
   apply MonoidHom.mem_ker.mpr
   ext z;change t*z.1*t⁻¹=z.1;exact M2.mpr (congrArg val (mul_comm' (⟨t,ze⟩:A) z))
 have za:2∣card f.ker:=by
   have he:=orderOf_dvd_natCard (⟨v,hv⟩:f.ker);rw [orderOf_mk,show orderOf v=orderOf t from orderOf_mk _ _,zd] at he;exact he
 have h8:=Nat.mul_dvd_mul za zc
 rw [← index_ker,f.ker.card_mul_index] at h8
 have z1:=h8.trans
   (card_dvd_of_le (show D ≤ centralizer ({b}:Set Q) from inf_le_left))
 have z3:b^2≠1:=by
   intro he;apply z7;rw [← map_pow];have zf:u^2=1:=ext he;rw [zf,map_one]
 have z6:=two_dvd_conjClassCard_of_isConj_inv (q1h hr b) z3
 rw [← conjClassCard_mk_mul_card_centralizer b];exact Nat.mul_dvd_mul z6 z1
lemma q0z {Q : Type*} [Group Q] [Fintype Q]
   (hr : q01 Q) (K : Subgroup Q) [K.Normal] {x : Q} (hx : orderOf x = 5)
   (hu : orderOf (mk' K x) = 5) : 8 ∣ card (Q ⧸ K) := by
 classical
 let f := mk' K
 let q := f x
 obtain ⟨b, hb⟩ := isConj_iff.mp (hr x 2 (by rw [hx]; decide))
 let c := f b
 have z0 : c * q * c⁻¹ = q ^ 2 := by
   simpa only [map_mul, map_inv, map_pow] using congrArg f hb
 have z5 (i : ℕ) : c ^ i * q * (c ^ i)⁻¹ = q ^ (2 ^ i) := by
   induction i with
   | zero => simp
   | succ i ih =>
     calc
       _ = c ^ i * (c * q * c⁻¹) * (c ^ i)⁻¹ := by rw [pow_succ]; group
       _ = (c ^ i * q * (c ^ i)⁻¹) ^ 2 := by rw [z0, conj_pow]
       _ = _ := by rw [ih, ← pow_mul, pow_succ]
 have he : q ^ (2 ^ orderOf c) = q ^ (1 : ℕ) := by
   rw [← z5, M4]; simp
 have hm := pow_eq_pow_iff_modEq.mp he
 rw [show orderOf q = 5 from hu] at hm
 let v := ZMod.unitOfCoprime 2 (by decide : Coprime 2 5)
 have ho : orderOf v = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
 have hv : v ^ orderOf c = 1 := by
   apply Units.ext
   change (2 : ZMod 5) ^ orderOf c = 1
   simpa only [cast_pow, Nat.cast_ofNat, cast_one] using
     ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hm)
 have z2 := M3 hv
 rw [ho] at z2
 have z3 : IsConj c c⁻¹ := by
   simpa only [map_inv] using f.map_isConj (q1h hr b)
 have z4 := two_dvd_conjClassCard_of_isConj_inv z3 (fun he => by
   have z1 := z2.trans (M3 he)
   omega)
 have hC := card_dvd_of_le (zpowers_le.mpr
   (show c ∈ centralizer ({c} : Set (Q ⧸ K)) from
     mem_centralizer_singleton_iff.mpr rfl))
 rw [card_zpowers] at hC
 exact conjClassCard_mk_mul_card_centralizer c ▸ Nat.mul_dvd_mul z4 (z2.trans hC)
lemma q1f {Q:Type*} [Group Q]
   (hn:∀ q:Q,orderOf q≠10) (A:Subgroup Q) [A.Normal] [IsMulCommutative A]
   (s:Q) (hs:orderOf s=2) (v:A) (hv:v^5=1) :
   MulAut.conjNormal s v=v⁻¹:=by
 let a:MulAut A:=MulAut.conjNormal s
 let w:=v*a v
 have h5:w^5=1:=by
   change (v*a v)^5=1;rw [(show Commute v (a v) from mul_comm' _ _).mul_pow, ← map_pow,hv,map_one,mul_one]
 have z3:a w=w:=by
   have z0:a (a v)=v:=by
     change ((MulAut.conjNormal (H:=A) s*MulAut.conjNormal s:MulAut A)) v=v;rw [← map_mul, ← pow_two, ← hs,M4,map_one];rfl
   change a (v*a v)=v*a v
   rw [map_mul,z0,mul_comm']
 by_contra z1
 have z2:w≠1:=fun h=>z1 (mul_eq_one_iff_inv_eq.mp h).symm
 have ho : orderOf w = 5 := ((dvd_prime (by decide : Nat.Prime 5)).mp
   (M3 h5)).resolve_left fun h => z2 (orderOf_eq_one_iff.mp h)
 have z4:orderOf (w:Q)=5:=(orderOf_coe w).trans ho
 have hc:Commute s (w:Q):=M2.mp (congrArg val z3);apply hn (s*w)
 rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hc (by rw [hs,z4];decide),hs,z4]
lemma q1A {Q:Type*} [Group Q]
   [Fintype Q] [Group.IsSolvable Q] (hr:q01 Q) {t:Q} (ht:orderOf t=2)
   (z8:card (centralizer ({t}:Set Q)) ≤ 4):¬ 5∣card Q:=by
 classical
 intro h5
 have zj:IsPGroup 2 (zpowers t) :=
   IsPGroup.of_card (n:=1) (by rw [card_zpowers,ht,pow_one])
 obtain ⟨P,hP⟩:=zj.exists_le_sylow
 let tP:P:=⟨t,hP (mem_zpowers t)⟩
 have z9:card (centralizer ({tP}:Set P)) ≤ 4:=by
   let z0:centralizer ({tP}:Set P) → centralizer ({t}:Set Q) :=
     fun u=>⟨u.1.1,mem_centralizer_singleton_iff.mpr
       (congrArg val (mem_centralizer_singleton_iff.mp u.2))⟩
   have zb:Function.Injective z0:=fun a b he=>by
     have zs:(z0 a).1=(z0 b).1:=congrArg val he;exact ext (ext zs)
   exact (card_le_card_of_injective z0 zb).trans z8
 have z4:card (P:Subgroup Q) ≤ 8 :=
   q0k hr P tP z9
 have zd:¬ 16∣card Q:=fun h16=>by
   have hd:16∣card (P:Subgroup Q):=P.pow_dvd_card_of_pow_dvd_card (n:=4) h16;have hl:16 ≤ card (P:Subgroup Q):=le_of_dvd card_pos hd;omega
 let:Fact (Nat.Prime 5):=⟨by decide⟩
 obtain ⟨x,hx⟩:=exists_prime_orderOf_dvd_card' (G:=Q) 5 h5
 have zt:x≠1:=fun he=>(by decide:(1:ℕ)≠5) (by simpa only [he,orderOf_one] using hx)
 obtain ⟨i,hi,zf⟩:∃ i,x∈derivedSeries Q i∧x∉derivedSeries Q (i+1):=by
   by_contra! z6
   apply not_isSolvable_of_mem_derivedSeries zt _ inferInstance
   intro j
   induction j with
   | zero=>simp
   | succ j ih=>exact z6 j ih
 let D:=derivedSeries Q i
 let K:=derivedSeries Q (i+1);let f:=mk' K;let u:=f x;let A:=D.map f;have:A.Normal:=(derivedSeries_normal Q i).map f (M6 K)
 have:IsMulCommutative A:=by
   apply commutator_self_eq_bot_iff.mp
   change ⁅D.map f,D.map f⁆ = ⊥;rw [← map_commutator,Subgroup.map_eq_bot_iff]
   exact le_of_eq (by rw [ker_mk'];rfl)
 have hu:orderOf u=5:=by
   have hd:=orderOf_map_dvd f x;rw [hx] at hd
   exact ((dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left fun he =>
     zf ((eq_one_iff _).mp (orderOf_eq_one_iff.mp he))
 have h8:=q0z hr K hx hu
 have z2:8∣card Q:=h8.trans K.card_quotient_dvd_card
 have z3:card (P:Subgroup Q)=8:=by
   have hd:8∣card (P:Subgroup Q):=P.pow_dvd_card_of_pow_dvd_card (n:=3) z2;have hl:8 ≤ card (P:Subgroup Q):=le_of_dvd card_pos hd;omega
 have hk:¬ 2∣card K:=fun hd=>zd
   (M5 K ▸ Nat.mul_dvd_mul h8 hd)
 have:Nontrivial P:=Finite.one_lt_card_iff_nontrivial.mp (z3 ▸ (by decide:1 < 8))
 have z5:=P.isPGroup'.center_nontrivial
 have z1:2∣card (center P) :=
   (P.isPGroup'.to_subgroup (center P)).card_eq_or_dvd.resolve_left
     (fun he=>(not_nontrivial_iff_subsingleton.mpr (card_eq_one_iff_unique.mp he).1) z5)
 obtain ⟨s0,zk⟩:=exists_prime_orderOf_dvd_card' 2 z1
 let s:Q:=(s0.1:Q)
 have hs:orderOf s=2:=by
   change orderOf ((s0.1:P):Q)=2;rw [orderOf_coe,orderOf_coe];exact zk
 have ze:s≠t:=by
   intro he
   have zn:tP∈center P:=by
     have:tP=s0.1:=ext he.symm;rw [this];exact s0.2
   have zp:centralizer ({tP}:Set P)=⊤ :=
     centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr zn)
   rw [zp,card_top,z3] at z9
   omega
 have zl:Commute s t:=(congrArg val (mem_center_iff.mp s0.2 tP)).symm
 have zg:∀ q:Q⧸K,orderOf q≠10:=by
   intro q hq;obtain ⟨w,rfl⟩:=M6 K q;have hd:=orderOf_map_dvd f w;rw [hq] at hd
   exact zd (q2d hr
     (orderOf_pow_orderOf_div (orderOf_pos w).ne' hd))
 have za (y:Q) (hy:orderOf y=2):orderOf (f y)=2:=by
   have hd:=orderOf_map_dvd f y;rw [hy] at hd;apply ((dvd_prime prime_two).mp hd).resolve_left;intro ho;have zu:y∈K:=(eq_one_iff _).mp (orderOf_eq_one_iff.mp ho);have z7:=orderOf_dvd_natCard (⟨y,zu⟩:K);apply hk;rwa [orderOf_mk,hy] at z7
 have zm:orderOf (s*t)=2:=by
   have zh:(s*t)^2=1:=by
     rw [zl.mul_pow, ← hs,M4,hs, ← ht,M4,one_mul]
   refine ((dvd_prime prime_two).mp (M3 zh)).resolve_left ?_
   intro h1;apply ze
   have zo:t⁻¹=t:=inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← ht,M4])
   exact (mul_eq_one_iff_eq_inv.mp (orderOf_eq_one_iff.mp h1)).trans zo
 let v:A:=⟨u,x,hi,rfl⟩
 have zr:v^5=1:=ext (hu ▸ M4 u)
 have zc (y:Q) (hy:orderOf y=2):MulAut.conjNormal (f y) v=v⁻¹ :=
   q1f zg A (f y) (za y hy) v zr
 have zi:=zc (s*t) zm
 rw [map_mul,map_mul,MulAut.mul_apply,zc t ht,map_inv,zc s hs,inv_inv] at zi
 have zq:v^2=1:=by
   rw [pow_two];exact mul_eq_one_iff_eq_inv.mpr zi
 have z7:=M3 (congrArg val zq:u^2=1)
 rw [hu] at z7;omega
end Rationality
section CentralizerTen
private lemma card_centralizer_ne_ten {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
   [Nontrivial G] (h : HasDistinctConjClassSizes G) (z7 : 3600 ∣ card G) (x : G) :
   card (centralizer ({x} : Set G)) ≠ 10 := by
 classical
 intro hc
 have zo : 3600 ≤ card G := le_of_dvd card_pos z7
 have hx1 : x ≠ 1 := by
   rintro rfl
   have z0y : centralizer ({1} : Set G) = ⊤ := by
     rw [centralizer_eq_top_iff_subset]; simp
   rw [z0y, card_top] at hc
   omega
 have hox : orderOf x = 10 := orderOf_eq_of_card_centralizer_eq_mul_primes h hx1
   prime_two (by decide : Nat.Prime 5) (by decide) hc
 let y : G := x ^ 2
 let t : G := x ^ 5
 have hoy : orderOf y = 5 := by
   rw [show y = x ^ 2 from rfl, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
     (hox ▸ (by decide : 2 ∣ 10)), hox]
 have hot : orderOf t = 2 := by
   rw [show t = x ^ 5 from rfl, orderOf_pow_of_dvd (by decide : (5 : ℕ) ≠ 0)
     (hox ▸ (by decide : 5 ∣ 10)), hox]
 have ht2 : t ^ 2 = 1 := hot ▸ M4 t
 have z0x : t⁻¹ = t := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
 have hyt : Commute y t := (Commute.refl x).pow_pow 2 5
 have z0J : x = y ^ 3 * t := by
   change x = (x ^ 2) ^ 3 * x ^ 5
   rw [← pow_mul, ← pow_add, show 2 * 3 + 5 = 10 + 1 by rfl, pow_succ,
     show x ^ 10 = 1 from hox ▸ M4 x, one_mul]
 have z8 : ¬ 4 ∣ card (centralizer ({y} : Set G)) :=
   prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 prime_two
     (by decide : Nat.Prime 5) (by decide) hc
 obtain ⟨g0, zY⟩ := isConj_iff.mp (isConj_pow_of_coprime h y (k := 2) (by rw [hoy]; decide))
 let Cy := centralizer ({y} : Set G)
 have z0w : t ∈ Cy := mem_centralizer_singleton_iff.mpr hyt.eq.symm
 have z02 : g0 * t * g0⁻¹ ∈ Cy := by
   apply mem_centralizer_singleton_iff.mpr
   have h1 : (g0 * t * g0⁻¹) * y ^ 2 = y ^ 2 * (g0 * t * g0⁻¹) := by
     rw [← zY]
     have zK : t * y = y * t := hyt.eq.symm
     calc (g0 * t * g0⁻¹) * (g0 * y * g0⁻¹) = g0 * (t * y) * g0⁻¹ := by group
       _ = g0 * (y * t) * g0⁻¹ := by rw [zK]
       _ = (g0 * y * g0⁻¹) * (g0 * t * g0⁻¹) := by group
   have z0L : (y ^ 2) ^ 3 = y := by
     rw [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
       show y ^ 5 = 1 from hoy ▸ M4 y, one_mul]
   have h2 : Commute (g0 * t * g0⁻¹) ((y ^ 2) ^ 3) := (show Commute _ (y ^ 2) from h1).pow_right 3
   rwa [z0L] at h2
 let tC : Cy := ⟨t, z0w⟩
 let sC : Cy := ⟨g0 * t * g0⁻¹, z02⟩
 have z0h : orderOf tC = 2 := (orderOf_mk _ _).trans hot
 have z0f : orderOf sC = 2 := by
   rw [orderOf_mk]
   have := (MulAut.conj g0).orderOf_eq t
   exact this.trans hot
 have z0n : IsPGroup 2 (zpowers tC) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, z0h, pow_one])
 have z0m : IsPGroup 2 (zpowers sC) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, z0f, pow_one])
 obtain ⟨P1, zw⟩ := z0n.exists_le_sylow
 obtain ⟨P2, zy⟩ := z0m.exists_le_sylow
 have zx : card (P1 : Subgroup Cy) = 2 := by
   obtain ⟨n, hn⟩ := P1.isPGroup'.exists_card_eq
   have hd : 2 ^ n ∣ card Cy := hn ▸ P1.1.card_subgroup_dvd_card
   have zZ : 2 ≤ 2 ^ n := by
     have := card_le_of_le zw
     rwa [card_zpowers, z0h, hn] at this
   have hlt : n < 2 := by
     by_contra! h2
     exact z8 ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
   have : n = 1 := by
     rcases n with _ | n
     · simp at zZ
     · omega
   rw [hn, this, pow_one]
 obtain ⟨cC, zL⟩ := MulAction.exists_smul_eq Cy P2 P1
 have z0r : cC * sC * cC⁻¹ ∈ (P1 : Subgroup Cy) := by
   have z0p : sC ∈ (P2 : Subgroup Cy) := zy (mem_zpowers sC)
   have z0b : cC * sC * cC⁻¹ ∈ ((cC • P2 : Sylow 2 Cy) : Set Cy) := by
     rw [Sylow.coe_smul]
     exact ⟨sC, z0p, rfl⟩
   rwa [zL] at z0b
 have z0s : cC * sC * cC⁻¹ ≠ 1 := by
   intro he
   have : orderOf (cC * sC * cC⁻¹) = 1 := he ▸ orderOf_one
   rw [show cC * sC * cC⁻¹ = MulAut.conj cC sC from rfl, (MulAut.conj cC).orderOf_eq, z0f] at this
   omega
 have z0q : cC * sC * cC⁻¹ = tC :=
   (eq_one_or_eq_of_mem_of_card_eq_two zx (zw (mem_zpowers tC))
     (fun h1 => by rw [h1, orderOf_one] at z0h; omega) z0r).resolve_left z0s
 let g : G := cC.1 * g0
 have hgy : g * y * g⁻¹ = y ^ 2 := by
   have zP : cC.1 * y = y * cC.1 := mem_centralizer_singleton_iff.mp cC.2
   have zQ : cC.1 * y ^ 2 = y ^ 2 * cC.1 := (show Commute cC.1 y from zP).pow_right 2
   calc g * y * g⁻¹ = cC.1 * (g0 * y * g0⁻¹) * cC.1⁻¹ := by dsimp [g]; group
     _ = cC.1 * y ^ 2 * cC.1⁻¹ := by rw [zY]
     _ = y ^ 2 := by rw [zQ, mul_inv_cancel_right]
 have hgt : g * t = t * g := by
   have h1 : g * t * g⁻¹ = t := by
     have h2 := congrArg val z0q
     change cC.1 * (g0 * t * g0⁻¹) * cC.1⁻¹ = t at h2
     calc g * t * g⁻¹ = cC.1 * (g0 * t * g0⁻¹) * cC.1⁻¹ := by dsimp [g]; group
       _ = t := h2
   exact M2.mp h1
 have hy1 : y ≠ 1 := fun he => by rw [he, orderOf_one] at hoy; omega
 obtain ⟨j, hj, hnj⟩ : ∃ j, y ∈ derivedSeries G j ∧ y ∉ derivedSeries G (j + 1) := by
   by_contra! zI
   apply not_isSolvable_of_mem_derivedSeries hy1 _ inferInstance
   intro k
   induction k with
   | zero => simp
   | succ k ih => exact zI k ih
 let D := derivedSeries G j
 let L := derivedSeries G (j + 1)
 let f := mk' L
 let Q := G ⧸ L
 let A := D.map f
 have ze : A.Normal := (derivedSeries_normal G j).map f (M6 L)
 have zd : IsMulCommutative A := by
   apply commutator_self_eq_bot_iff.mp
   change ⁅D.map f, D.map f⁆ = ⊥
   rw [← map_commutator, Subgroup.map_eq_bot_iff]
   exact le_of_eq (by rw [ker_mk']; rfl)
 have zV : f y ∈ A := ⟨y, hj, rfl⟩
 have z0e : orderOf (f y) = 5 := by
   have hd := orderOf_map_dvd f y
   rw [hoy] at hd
   exact ((dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left fun h1 =>
     hnj ((eq_one_iff _).mp (orderOf_eq_one_iff.mp h1))
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 let uA : A := ⟨f y, zV⟩
 have z0o : IsPGroup 5 (zpowers uA) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, orderOf_mk, z0e, pow_one])
 obtain ⟨P5, zz⟩ := z0o.exists_le_sylow
 have zA : (P5 : Subgroup A).Characteristic :=
   P5.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let B : Subgroup Q := (P5 : Subgroup A).map A.subtype
 have zk : B.Normal := inferInstance
 have zi : IsMulCommutative B := inferInstanceAs (IsMulCommutative ((P5 : Subgroup A).map A.subtype))
 have zW : f y ∈ B := ⟨uA, zz (mem_zpowers uA), rfl⟩
 have zf : IsPGroup 5 B := P5.isPGroup'.map A.subtype
 have zT : f t ≠ 1 := by
   intro zS
   have zU : f x = (f y) ^ 3 := by
     have := congrArg f z0J
     simpa [map_mul, map_pow, zS] using this
   have zg : B ≤ centralizer ({f x} : Set Q) := by
     intro b hb
     apply mem_centralizer_singleton_iff.mpr
     rw [zU]
     exact (show Commute b (f y) from setLike_mul_comm hb zW).pow_right 3
   have zh : card B ≤ 10 :=
     (card_le_of_le zg).trans ((card_centralizer_quotient_le L x).trans hc.le)
   have z9 : 5 ∣ card B := by
     have hd := card_dvd_of_le (zpowers_le.mpr zW)
     rwa [card_zpowers, z0e] at hd
   obtain ⟨k, hk⟩ := zf.exists_card_eq
   have hk1 : k = 1 := by
     have hk0 : k ≠ 0 := by
       rintro rfl; rw [hk, pow_zero] at z9; exact (by decide : ¬ 5 ∣ 1) z9
     have z08 : k < 2 := by
       by_contra! zZ
       have : 25 ≤ card B := by
         rw [hk]; exact le_trans (by decide : 25 ≤ 5 ^ 2) (pow_le_pow_right (by decide) zZ)
       omega
     omega
   have zj : card B = 5 := by rw [hk, hk1, pow_one]
   have : IsCyclic B := isCyclic_of_prime_card zj
   have h3 := orderOf_image_dvd_three h f B (by rw [hoy]; decide) zW
   rw [z0e] at h3
   exact (by decide : ¬ 5 ∣ 3) h3
 have z0d : orderOf (f t) = 2 := by
   have hd := orderOf_map_dvd f t
   rw [hot] at hd
   exact ((dvd_prime prime_two).mp hd).resolve_left (mt orderOf_eq_one_iff.mp zT)
 let V : Subgroup Q :=
   { carrier := {b | b ∈ B ∧ b ^ 5 = 1}
     mul_mem' := fun {a b} ha hb => ⟨B.mul_mem ha.1 hb.1, by
       rw [(show Commute a b from setLike_mul_comm ha.1 hb.1).mul_pow, ha.2, hb.2, one_mul]⟩
     one_mem' := ⟨B.one_mem, one_pow 5⟩
     inv_mem' := fun {a} ha => ⟨B.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
 have zH : V.Normal := ⟨fun a ha q => ⟨zk.conj_mem a ha.1 q, by
   rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
 have zG : IsMulCommutative V := ⟨⟨fun a b => ext (setLike_mul_comm a.2.1 b.2.1)⟩⟩
 let : CommGroup V :=
   { (inferInstance : Group V) with
     mul_comm := fun a b => zG.is_comm.comm a b }
 have zX : f y ∈ V := ⟨zW, z0e ▸ M4 (f y)⟩
 let uV : V := ⟨f y, zX⟩
 let z0 : Subgroup V :=
   { carrier := {v | MulAut.conjNormal (H := V) (f t) v = v}
     mul_mem' := fun {a b} ha hb => by change _ = _; rw [map_mul, ha, hb]
     one_mem' := map_one _
     inv_mem' := fun {a} ha => by change _ = _; rw [map_inv, ha] }
 have z0C : uV ∈ z0 := by
   apply ext
   change f t * f y * (f t)⁻¹ = f y
   rw [← map_mul, ← map_inv, ← map_mul, hyt.eq.symm, mul_inv_cancel_right]
 have zl : card z0 = 5 := by
   let z6 : z0 → centralizer ({f x} : Set Q) := fun v =>
     ⟨v.1.1, by
       apply mem_centralizer_singleton_iff.mpr
       have z0F : Commute (v.1 : Q) (f y) := setLike_mul_comm v.1.2.1 zW
       have z0E : Commute (v.1 : Q) (f t) :=
         (M2.mp (congrArg val v.2)).symm
       rw [show f x = (f y) ^ 3 * f t by simpa [map_mul, map_pow] using congrArg f z0J]
       exact (z0F.pow_right 3).mul_right z0E⟩
   have z05 : Function.Injective z6 := fun a b he => by
     have z0G : (z6 a).1 = (z6 b).1 := congrArg val he
     exact ext (ext z0G)
   have z09 : card z0 ≤ 10 :=
     (card_le_card_of_injective z6 z05).trans ((card_centralizer_quotient_le L x).trans hc.le)
   have z0k : IsPGroup 5 z0 := by
     have hpV : IsPGroup 5 V := zf.of_injective (inclusion (fun _ hv => hv.1))
       (Subgroup.inclusion_injective _)
     exact hpV.to_subgroup z0
   have zb : 5 ∣ card z0 := by
     have hd := card_dvd_of_le (zpowers_le.mpr z0C)
     rw [card_zpowers, orderOf_mk, z0e] at hd
     exact hd
   obtain ⟨k, hk⟩ := z0k.exists_card_eq
   have hk0 : k ≠ 0 := by
     rintro rfl; rw [hk, pow_zero] at zb; exact (by decide : ¬ 5 ∣ 1) zb
   have z08 : k < 2 := by
     by_contra! zZ
     have : 25 ≤ card z0 := by
       rw [hk]; exact le_trans (by decide : 25 ≤ 5 ^ 2) (pow_le_pow_right (by decide) zZ)
     omega
   rw [hk, show k = 1 by omega, pow_one]
 have zm : z0 = zpowers uV :=
   (eq_of_le_of_card_ge (zpowers_le.mpr z0C)
     (by rw [card_zpowers, orderOf_mk, z0e, zl])).symm
 let W := Additive V
 let : AddCommGroup W := inferInstanceAs (AddCommGroup (Additive V))
 have za : ∀ w : W, (5 : ℕ) • w = 0 := fun w => by
   change Additive.ofMul ((Additive.toMul w) ^ 5) = Additive.ofMul 1
   exact congrArg Additive.ofMul (ext (Additive.toMul w).2.2)
 let : Module (ZMod 5) W := AddCommGroup.zmodModule za
 let : Module.Free (ZMod 5) W := Module.Free.of_divisionRing (ZMod 5) W
 let : Finite W := inferInstanceAs (Finite V)
 let : Module.Finite (ZMod 5) W := Module.Finite.of_finite
 let z3 (q : Q) : W ≃ₗ[ZMod 5] W :=
   { toFun := fun w => Additive.ofMul (MulAut.conjNormal (H := V) q (Additive.toMul w))
     invFun := fun w => Additive.ofMul (MulAut.conjNormal (H := V) q⁻¹ (Additive.toMul w))
     left_inv := fun w => by
       change Additive.ofMul ((MulAut.conjNormal (H := V) q⁻¹ * MulAut.conjNormal (H := V) q) (Additive.toMul w)) = w
       rw [← map_mul, inv_mul_cancel, map_one]; rfl
     right_inv := fun w => by
       change Additive.ofMul ((MulAut.conjNormal (H := V) q * MulAut.conjNormal (H := V) q⁻¹) (Additive.toMul w)) = w
       rw [← map_mul, mul_inv_cancel, map_one]; rfl
     map_add' := fun a b => by
       change Additive.ofMul (MulAut.conjNormal (H := V) q (Additive.toMul a * Additive.toMul b)) = _
       rw [map_mul]; rfl
     map_smul' := fun r w => by
       have z0t (a : ZMod 5) (z : W) : a • z = a.val • z := by
         conv_lhs => rw [← ZMod.natCast_zmod_val a]
         exact Nat.cast_smul_eq_nsmul (ZMod 5) a.val z
       rw [RingHom.id_apply, z0t, z0t]
       change Additive.ofMul (MulAut.conjNormal (H := V) q ((Additive.toMul w) ^ r.val)) =
         Additive.ofMul ((MulAut.conjNormal (H := V) q (Additive.toMul w)) ^ r.val)
       rw [map_pow] }
 have z4 (q1 q2 : Q) :
     (z3 (q1 * q2)).toLinearMap = (z3 q1).toLinearMap.comp (z3 q2).toLinearMap := by
   apply LinearMap.ext; intro w
   change Additive.ofMul (MulAut.conjNormal (H := V) (q1 * q2) (Additive.toMul w)) =
     Additive.ofMul (MulAut.conjNormal (H := V) q1 (MulAut.conjNormal (H := V) q2 (Additive.toMul w)))
   rw [map_mul]; rfl
 have z5 : (z3 1).toLinearMap = LinearMap.id := by
   apply LinearMap.ext; intro w
   change Additive.ofMul (MulAut.conjNormal (H := V) (1 : Q) (Additive.toMul w)) = w
   rw [map_one]; rfl
 have z0O {q1 q2 : Q} (zO : IsConj q1 q2) :
     LinearMap.trace (ZMod 5) W (z3 q1).toLinearMap =
       LinearMap.trace (ZMod 5) W (z3 q2).toLinearMap := by
   obtain ⟨c, zJ⟩ := isConj_iff.mp zO
   have zN : (z3 q2).toLinearMap = (z3 c).conj (z3 q1).toLinearMap := by
     apply LinearMap.ext; intro w
     change Additive.ofMul (MulAut.conjNormal (H := V) q2 (Additive.toMul w)) =
       Additive.ofMul (MulAut.conjNormal (H := V) c
         (MulAut.conjNormal (H := V) q1 (MulAut.conjNormal (H := V) c⁻¹ (Additive.toMul w))))
     rw [← zJ, map_mul, map_mul]; rfl
   rw [zN, LinearMap.trace_conj']
 let uW : W := Additive.ofMul uV
 have z0D : uW ≠ 0 := fun he => by
   have : uV = 1 := congrArg Additive.toMul he
   have : f y = 1 := congrArg val this
   rw [this, orderOf_one] at z0e
   omega
 let Lt : W →ₗ[ZMod 5] W := (z3 (f t)).toLinearMap
 have zu : Lt.comp Lt = LinearMap.id := by
   rw [← z4, ← pow_two, show (f t) ^ 2 = 1 from z0d ▸ M4 (f t),
     z5]
 let z2 : W →ₗ[ZMod 5] W := (3 : ZMod 5) • (LinearMap.id + Lt)
 have zC (w : W) : Lt (z2 w) = z2 w := by
   have h1 : Lt (Lt w) = w := LinearMap.congr_fun zu w
   change Lt ((3 : ZMod 5) • (w + Lt w)) = (3 : ZMod 5) • (w + Lt w)
   rw [map_smul, map_add, h1, add_comm w (Lt w)]
 have zD (w : W) : ∃ a : ZMod 5, z2 w = a • uW := by
   have z0b : Additive.toMul (z2 w) ∈ z0 := by
     change MulAut.conjNormal (f t) (Additive.toMul (z2 w)) = Additive.toMul (z2 w)
     exact congrArg Additive.toMul (zC w)
   rw [zm] at z0b
   obtain ⟨i, hi⟩ := z0b
   refine ⟨(i : ZMod 5), ?_⟩
   have z0t (a : ZMod 5) : a • uW = Additive.ofMul (uV ^ a.val) := by
     have : a • uW = a.val • uW := by
       conv_lhs => rw [← ZMod.natCast_zmod_val a]
       exact Nat.cast_smul_eq_nsmul (ZMod 5) a.val uW
     rw [this]; rfl
   rw [z0t]
   change Additive.ofMul (Additive.toMul (z2 w)) = Additive.ofMul (uV ^ (i : ZMod 5).val)
   congr 1
   rw [← hi]
   have z0H : ((i : ZMod 5).val : ℤ) = i % 5 := ZMod.val_intCast i
   have zR : i = 5 * (i / 5) + ((i : ZMod 5).val : ℤ) := by omega
   have zc : uV ^ (5 : ℤ) = 1 := by
     rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
     exact ext uV.2.2
   rw [← zpow_natCast]
   conv_lhs => rw [zR]
   dsimp only
   rw [zpow_add, zpow_mul, zc, one_zpow, one_mul]
 have zE : z2 uW = uW := by
   have zv : Lt uW = uW := congrArg Additive.ofMul z0C
   simp only [z2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, zv]
   rw [← two_smul (ZMod 5) uW, smul_smul, show (3 : ZMod 5) * 2 = 1 by decide, one_smul]
 have z0N {a b : ZMod 5} (he : a • uW = b • uW) : a = b := by
   have z0u : (a - b) • uW = 0 := by rw [sub_smul, he, sub_self]
   rcases smul_eq_zero.mp z0u with h0 | h0
   · exact sub_eq_zero.mp h0
   · exact (z0D h0).elim
 let φ_fun (w : W) : ZMod 5 := (zD w).choose
 have hφ_spec (w : W) : z2 w = φ_fun w • uW := (zD w).choose_spec
 let φ : W →ₗ[ZMod 5] ZMod 5 :=
   { toFun := φ_fun
     map_add' := fun a b => z0N (by
       rw [add_smul, ← hφ_spec, ← hφ_spec, ← hφ_spec, map_add])
     map_smul' := fun r a => z0N (by
       rw [RingHom.id_apply, smul_eq_mul, mul_smul, ← hφ_spec, ← hφ_spec, map_smul]) }
 have hφ_uW : φ uW = 1 := z0N (by
   change φ_fun uW • uW = 1 • uW
   rw [← hφ_spec, zE, one_smul])
 have zB : z2 = (LinearMap.toSpanSingleton (ZMod 5) W uW).comp φ := by
   apply LinearMap.ext; intro w
   simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply]
   exact hφ_spec w
 have z0B : LinearMap.trace (ZMod 5) W z2 = 1 := by
   rw [zB]
   have zM := LinearMap.congr_fun (LinearMap.congr_fun
     (LinearMap.trace_comp_comm (ZMod 5) W (ZMod 5))
     (LinearMap.toSpanSingleton (ZMod 5) W uW)) φ
   change LinearMap.trace (ZMod 5) W ((LinearMap.toSpanSingleton (ZMod 5) W uW).comp φ) =
     LinearMap.trace (ZMod 5) (ZMod 5) (φ.comp (LinearMap.toSpanSingleton (ZMod 5) W uW)) at zM
   rw [zM]
   have h1 : (φ.comp (LinearMap.toSpanSingleton (ZMod 5) W uW)) = LinearMap.id := by
     apply LinearMap.ext; intro r
     simp [hφ_uW]
   rw [h1]
   simp
 let Lg : W →ₗ[ZMod 5] W := (z3 (f g)).toLinearMap
 let z1 : W →ₗ[ZMod 5] W := (z3 (f g⁻¹)).toLinearMap
 have zr : Lg uW = (2 : ZMod 5) • uW := by
   have h1 : MulAut.conjNormal (H := V) (f g) uV = uV ^ 2 := by
     apply ext
     change f g * f y * (f g)⁻¹ = (f y) ^ 2
     rw [← map_mul, ← map_inv, ← map_mul, hgy, map_pow]
   have h2 : (2 : ZMod 5) • uW = Additive.ofMul (uV ^ 2) := by
     have : (2 : ZMod 5) • uW = (2 : ℕ) • uW := Nat.cast_smul_eq_nsmul (ZMod 5) 2 uW
     rw [this]; rfl
   rw [h2]; exact congrArg Additive.ofMul h1
 have zt : z1 uW = (3 : ZMod 5) • uW := by
   have z00 : g⁻¹ * y * g = y ^ 3 := by
     have h1 := congrArg (fun z => g⁻¹ * z * g) hgy
     have h2 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
     have h3 : g⁻¹ * y ^ 2 * g = (g⁻¹ * y * g) ^ 2 := by
       calc g⁻¹ * y ^ 2 * g = g⁻¹ * y ^ 2 * (g⁻¹)⁻¹ := by rw [inv_inv]
         _ = (g⁻¹ * y * (g⁻¹)⁻¹) ^ 2 := conj_pow.symm
         _ = (g⁻¹ * y * g) ^ 2 := by rw [inv_inv]
     rw [h2, h3] at h1
     have h5 : (g⁻¹ * y * g) ^ 5 = 1 := by
       calc (g⁻¹ * y * g) ^ 5 = (g⁻¹ * y * (g⁻¹)⁻¹) ^ 5 := by rw [inv_inv]
         _ = g⁻¹ * y ^ 5 * (g⁻¹)⁻¹ := conj_pow
         _ = g⁻¹ * 1 * g := by rw [inv_inv, show y ^ 5 = 1 from hoy ▸ M4 y]
         _ = 1 := by group
     calc g⁻¹ * y * g = (g⁻¹ * y * g) ^ 5 * (g⁻¹ * y * g) := by rw [h5, one_mul]
       _ = (g⁻¹ * y * g) ^ (2 * 3) := by rw [← pow_succ]
       _ = ((g⁻¹ * y * g) ^ 2) ^ 3 := by rw [pow_mul]
       _ = y ^ 3 := by rw [← h1]
   have h1 : MulAut.conjNormal (H := V) (f g⁻¹) uV = uV ^ 3 := by
     apply ext
     change f g⁻¹ * f y * (f g⁻¹)⁻¹ = (f y) ^ 3
     rw [← map_inv, inv_inv, ← map_mul, ← map_mul, z00, map_pow]
   have h2 : (3 : ZMod 5) • uW = Additive.ofMul (uV ^ 3) := by
     have : (3 : ZMod 5) • uW = (3 : ℕ) • uW := Nat.cast_smul_eq_nsmul (ZMod 5) 3 uW
     rw [this]; rfl
   rw [h2]; exact congrArg Additive.ofMul h1
 have zq : Lg.comp z2 = (2 : ZMod 5) • z2 := by
   apply LinearMap.ext; intro w
   simp only [LinearMap.comp_apply, LinearMap.smul_apply, hφ_spec w, map_smul, zr, smul_smul,
     mul_comm]
 have zs : z1.comp z2 = (3 : ZMod 5) • z2 := by
   apply LinearMap.ext; intro w
   simp only [LinearMap.comp_apply, LinearMap.smul_apply, hφ_spec w, map_smul, zt, smul_smul,
     mul_comm]
 have z0z : LinearMap.trace (ZMod 5) W Lg = LinearMap.trace (ZMod 5) W z1 :=
   z0O (f.map_isConj (isConj_inv h g))
 have z03 : (g * t)⁻¹ = g⁻¹ * t := by
   rw [mul_inv_rev, z0x]
   calc t * g⁻¹ = g⁻¹ * (g * t) * g⁻¹ := by group
     _ = g⁻¹ * (t * g) * g⁻¹ := by rw [hgt]
     _ = g⁻¹ * t := by group
 have z0A : LinearMap.trace (ZMod 5) W (Lg.comp Lt) =
     LinearMap.trace (ZMod 5) W (z1.comp Lt) := by
   rw [← z4, ← z4, ← map_mul, ← map_mul, ← z03]
   exact z0O (f.map_isConj (isConj_inv h (g * t)))
 have zp : LinearMap.trace (ZMod 5) W (Lg.comp z2) = 2 := by
   rw [zq, map_smul, z0B, smul_eq_mul, mul_one]
 have zF : LinearMap.trace (ZMod 5) W (z1.comp z2) = 3 := by
   rw [zs, map_smul, z0B, smul_eq_mul, mul_one]
 have zn : LinearMap.trace (ZMod 5) W (Lg.comp z2) =
     LinearMap.trace (ZMod 5) W (z1.comp z2) := by
   have h1 : Lg.comp z2 = (3 : ZMod 5) • (Lg + Lg.comp Lt) := by
     apply LinearMap.ext; intro w; simp [z2, map_smul, map_add]
   have h2 : z1.comp z2 = (3 : ZMod 5) • (z1 + z1.comp Lt) := by
     apply LinearMap.ext; intro w; simp [z2, map_smul, map_add]
   rw [h1, h2, map_smul, map_smul, map_add, map_add, z0z, z0A]
 rw [zp, zF] at zn
 exact (by decide : (2 : ZMod 5) ≠ 3) zn
end CentralizerTen
section GroupTools
lemma q2i {G:Type*} [Group G] (H K:Subgroup G) [H.Normal]
   {x:G} (hx:x∈H⊔K):∃ h∈H,∃ k∈K,x=h*k:=by
 let S:Subgroup G :=
   { carrier:={g | ∃ h∈H,∃ k∈K,g=h*k}
     one_mem':=⟨1,H.one_mem,1,K.one_mem,by simp⟩
     mul_mem':=by
       rintro _ _ ⟨h1,z0,k1,z2,rfl⟩ ⟨h2,z1,k2,z3,rfl⟩
       refine ⟨h1*(k1*h2*k1⁻¹),H.mul_mem z0 (Subgroup.Normal.conj_mem ‹_› h2 z1 k1),
         k1*k2,K.mul_mem z2 z3, ?_⟩
       group
     inv_mem':=by
       rintro _ ⟨h,hh,k,hk,rfl⟩
       refine ⟨k⁻¹*h⁻¹*k, ?_,k⁻¹,K.inv_mem hk,by group⟩
       simpa [inv_inv] using Subgroup.Normal.conj_mem ‹_› h⁻¹ (H.inv_mem hh) k⁻¹ }
 have z4 : H ⊔ K ≤ S := sup_le (fun h hh => ⟨h, hh, 1, K.one_mem, by simp⟩)
   (fun k hk => ⟨1, H.one_mem, k, hk, by simp⟩)
 exact z4 hx
lemma q1P {G:Type*} [Group G] (H K:Subgroup G)
  [hH:H.Normal] [hK:K.Normal]:(H⊔K).Normal:=by
 constructor
 intro x hx g;obtain ⟨h,hh,k,hk,rfl⟩:=q2i H K hx
 have z0:g*(h*k)*g⁻¹=(g*h*g⁻¹)*(g*k*g⁻¹):=by group
 rw [z0]
 exact Subgroup.mul_mem _ (mem_sup_left (hH.conj_mem h hh g))
  (mem_sup_right (hK.conj_mem k hk g))
lemma q0i {G:Type*} [Group G] [Finite G]
   (H K:Subgroup G) [H.Normal] :
   card (H⊔K:Subgroup G)∣card H*card K:=by
 classical
 let M:=H⊔K;let Hm:Subgroup M:=H.subgroupOf M;have:Hm.Normal:=normal_subgroupOf;let q:=mk' Hm;let φ:K →* M⧸Hm:=q.comp (inclusion (le_sup_right:K ≤ M))
 have z5:Function.Surjective φ:=by
   intro y;obtain ⟨m,rfl⟩:=M6 Hm y;obtain ⟨h,hh,k,hk,z4⟩:=q2i H K m.2;refine ⟨⟨k,hk⟩, ?_⟩;change q ⟨k,mem_sup_right hk⟩=q m;apply eq_of_inv_mul_eq_one;rw [← map_inv, ← map_mul]
   have z3:(⟨k,mem_sup_right hk⟩:M)⁻¹*m=⟨k⁻¹*(h*k),by
     rw [← z4];exact M.mul_mem (M.inv_mem (mem_sup_right hk)) m.2⟩ :=
     ext (by simp [z4])
   rw [z3]
   apply (eq_one_iff _).mpr
   change k⁻¹*(h*k)∈H
   have z1:k⁻¹*(h*k)=k⁻¹*h*(k⁻¹)⁻¹:=by group
   rw [z1];exact Subgroup.Normal.conj_mem ‹_› h hh k⁻¹
 have z2:card (M⧸Hm)∣card K:=by
   have h1:=φ.ker.card_mul_index;rw [index_ker,MonoidHom.range_eq_top.mpr z5,card_top] at h1
   exact ⟨card φ.ker,by rw [mul_comm,h1]⟩
 have z0:card Hm=card H:=by
   apply card_congr
   exact
     { toFun:=fun x=>⟨x.1.1,x.2⟩
       invFun:=fun x=>⟨⟨x.1,mem_sup_left x.2⟩,x.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 have hM:=M5 Hm
 rw [z0] at hM;rw [hM,mul_comm];exact Nat.mul_dvd_mul_left _ z2
lemma q1l {G:Type*} [Group G] [Finite G] {p:ℕ} [Fact p.Prime]
  {H K:Subgroup G} [H.Normal] (hH:IsPGroup p H) (hK:IsPGroup p K) :
  IsPGroup p (H⊔K:Subgroup G):=by
 obtain ⟨a,ha⟩:=hH.exists_card_eq
 obtain ⟨b,hb⟩:=hK.exists_card_eq;have hd:=q0i H K;rw [ha,hb, ← pow_add] at hd;obtain ⟨k,_,hk⟩:=(Nat.dvd_prime_pow Fact.out).mp hd;exact IsPGroup.of_card hk
lemma q1U {G:Type*} [Group G] [Finite G] {p:ℕ} (hp:p.Prime)
   {H K:Subgroup G} [H.Normal] (hH:¬ p∣card H) (hK:¬ p∣card K) :
   ¬ p∣card (H⊔K:Subgroup G):=by
 intro hd
 have hm:=hd.trans (q0i H K)
 rcases hp.dvd_mul.mp hm with h1 | h2
 · exact hH h1
 · exact hK h2
private noncomputable def q1F (G:Type*) [Group G] (p:ℕ):Subgroup G :=
 sSup {N:Subgroup G | N.Normal∧IsPGroup p N}
lemma q1J {G:Type*} [Group G] [Finite G] (p:ℕ) [Fact p.Prime] :
   (q1F G p).Normal∧IsPGroup p (q1F G p):=by
 classical
 let S:Finset (Subgroup G):=Set.Finite.toFinset (Set.toFinite {N:Subgroup G | N.Normal∧IsPGroup p N})
 have hS:q1F G p=S.sup id:=by
   change sSup {N:Subgroup G | N.Normal∧IsPGroup p N}=S.sup id
   rw [Finset.sup_id_eq_sSup]
   congr 1
   ext N;simp [S]
 rw [hS]
 have z1:∀ N∈S,N.Normal∧IsPGroup p N:=fun N hN=>by
   simpa [S] using hN
 refine Finset.induction_on S ?_ ?_ z1
 · intro _
   simp only [Finset.sup_empty];exact ⟨inferInstance,IsPGroup.of_bot⟩
 · intro A T z0 ih z2
   rw [Finset.sup_insert,id_eq];have hA:=z2 A (Finset.mem_insert_self A T);have hT:=ih (fun N hN=>z2 N (Finset.mem_insert_of_mem hN));have:A.Normal:=hA.1;have:(T.sup id).Normal:=hT.1;exact ⟨q1P A (T.sup id),q1l hA.2 hT.2⟩
lemma q1H {G:Type*} [Group G] [Finite G] (p:ℕ) [Fact p.Prime] :
 (q1F G p).Normal:=(q1J p).1
lemma q1G {G:Type*} [Group G] [Finite G] (p:ℕ) [Fact p.Prime] :
 IsPGroup p (q1F G p):=(q1J p).2
lemma q1j {G:Type*} [Group G] {p:ℕ} [hp:Fact p.Prime]
  (hG:IsPGroup p G) (g:G):∃ k:ℕ,orderOf g=p^k:=by
 obtain ⟨m,hm⟩:=hG g
 obtain ⟨k,_,hk⟩:=(Nat.dvd_prime_pow hp.out).mp (M3 hm);exact ⟨k,hk⟩
lemma q1t {G:Type*} [Group G] {p:ℕ} {N:Subgroup G}
  (hN:N.Normal) (z0:IsPGroup p N):N ≤ q1F G p :=
 le_sSup ⟨hN,z0⟩
lemma q1I {G:Type*} [Group G] [Finite G] (p:ℕ) [Fact p.Prime] :
   haveI:=q1H (G:=G) p
   q1F (G⧸q1F G p) p=⊥:=by
 classical
 let M:=q1F G p;have:M.Normal:=q1H p;let q:=mk' M;let z1:=q1F (G⧸M) p;have:z1.Normal:=q1H p;have z5:IsPGroup p z1:=q1G p;let z2:=z1.comap q;have z6:z2.Normal:=inferInstance
 have z7:IsPGroup p z2:=by
   have z3:IsPGroup p M:=q1G p;obtain ⟨a,ha⟩:=z3.exists_card_eq;obtain ⟨b,hb⟩:=z5.exists_card_eq;let z0:Subgroup z2:=M.subgroupOf z2;have:z0.Normal:=normal_subgroupOf
   have z4:card z0=card M:=by
     apply card_congr
     exact
       { toFun:=fun x=>⟨x.1.1,x.2⟩
         invFun:=fun x=>⟨⟨x.1,by
           change q x.1∈z1;have zb:q x.1=1:=(eq_one_iff x.1).mpr x.2
           rw [zb];exact z1.one_mem⟩,x.2⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
   let φ:z2 →* z1 :=
     { toFun:=fun x=>⟨q x.1,x.2⟩
       map_one':=ext (map_one q)
       map_mul':=fun x y=>ext (map_mul q x.1 y.1) }
   have zc:Function.Surjective φ:=by
     intro y;obtain ⟨g,hg⟩:=M6 M y.1;refine ⟨⟨g, ?_⟩,ext hg⟩;change q g∈z1;rw [show q g=y.1 from hg];exact y.2
   have z9:φ.ker=z0:=by
     ext x;rw [MonoidHom.mem_ker,ext_iff];exact eq_one_iff x.1
   have z8:card z2=p^(a+b):=by
     have h1:=φ.ker.card_mul_index
     rw [index_ker,MonoidHom.range_eq_top.mpr zc,card_top,
       z9,z4,ha,hb, ← pow_add] at h1
     exact h1.symm
   exact IsPGroup.of_card z8
 have za:z2 ≤ M:=q1t z6 z7
 apply eq_bot_iff.mpr
 intro y hy;obtain ⟨g,rfl⟩:=M6 M y;exact (eq_one_iff g).mpr (za hy)
private noncomputable def q1K (G:Type*) [Group G] (p:ℕ):Subgroup G :=
 sSup {N:Subgroup G | N.Normal∧¬ p∣card N}
lemma q1N {G:Type*} [Group G] [Finite G] {p:ℕ} (hp:p.Prime) :
   (q1K G p).Normal∧¬ p∣card (q1K G p):=by
 classical
 let S:Finset (Subgroup G) :=
   Set.Finite.toFinset (Set.toFinite {N:Subgroup G | N.Normal∧¬ p∣card N})
 have hS:q1K G p=S.sup id:=by
   change sSup {N:Subgroup G | N.Normal∧¬ p∣card N}=S.sup id
   rw [Finset.sup_id_eq_sSup]
   congr 1
   ext N;simp [S]
 rw [hS]
 have z1:∀ N∈S,N.Normal∧¬ p∣card N:=fun N hN=>by
   simpa [S] using hN
 refine Finset.induction_on S ?_ ?_ z1
 · intro _
   simp only [Finset.sup_empty]
   exact ⟨inferInstance,by rw [card_bot];exact hp.not_dvd_one⟩
 · intro A T z0 ih z2
   rw [Finset.sup_insert,id_eq];have hA:=z2 A (Finset.mem_insert_self A T);have hT:=ih (fun N hN=>z2 N (Finset.mem_insert_of_mem hN));have:A.Normal:=hA.1;have:(T.sup id).Normal:=hT.1;exact ⟨q1P A (T.sup id),q1U hp hA.2 hT.2⟩
lemma q1L {G:Type*} [Group G] [Finite G] {p:ℕ} (hp:p.Prime) :
 (q1K G p).Normal:=(q1N hp).1
lemma q1T {G:Type*} [Group G] [Finite G] {p:ℕ} (hp:p.Prime) :
 ¬ p∣card (q1K G p):=(q1N hp).2
lemma q1u {G:Type*} [Group G] {p:ℕ} {N:Subgroup G}
  (hN:N.Normal) (z0:¬ p∣card N):N ≤ q1K G p :=
 le_sSup ⟨hN,z0⟩
lemma q1M {G:Type*} [Group G] [Finite G]
   {p:ℕ} (hp:p.Prime) :
   haveI:=q1L (G:=G) hp
   q1K (G⧸q1K G p) p=⊥:=by
 classical
 let M:=q1K G p;have:M.Normal:=q1L hp;let q:=mk' M;let z1:=q1K (G⧸M) p;have:z1.Normal:=q1L hp;have z4:¬ p∣card z1:=q1T hp;let z2:=z1.comap q;have z5:z2.Normal:=inferInstance
 have z6:¬ p∣card z2:=by
   let z0:Subgroup z2:=M.subgroupOf z2
   have z3:card z0=card M:=by
     apply card_congr
     exact
       { toFun:=fun x=>⟨x.1.1,x.2⟩
         invFun:=fun x=>⟨⟨x.1,by
           change q x.1∈z1;have za:q x.1=1:=(eq_one_iff x.1).mpr x.2
           rw [za];exact z1.one_mem⟩,x.2⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl }
   let φ:z2 →* z1 :=
     { toFun:=fun x=>⟨q x.1,x.2⟩
       map_one':=ext (map_one q)
       map_mul':=fun x y=>ext (map_mul q x.1 y.1) }
   have zb:Function.Surjective φ:=by
     intro y;obtain ⟨g,hg⟩:=M6 M y.1;refine ⟨⟨g, ?_⟩,ext hg⟩;change q g∈z1;rw [show q g=y.1 from hg];exact y.2
   have z8:φ.ker=z0:=by
     ext x;rw [MonoidHom.mem_ker,ext_iff];exact eq_one_iff x.1
   have z7:card z2=card M*card z1:=by
     have h1:=φ.ker.card_mul_index
     rw [index_ker,MonoidHom.range_eq_top.mpr zb,card_top,
       z8,z3] at h1
     exact h1.symm
   rw [z7]
   intro hd
   rcases hp.dvd_mul.mp hd with h1 | h2
   · exact q1T hp h1
   · exact z4 h2
 have z9:z2 ≤ M:=q1u z5 z6
 apply eq_bot_iff.mpr
 intro y hy;obtain ⟨g,rfl⟩:=M6 M y;exact (eq_one_iff g).mpr (z9 hy)
lemma q1c {K : Type*} [Group K] [Finite K]
   (a : MulAut K) (z0 : ∀ k : K, a (a k) = k) (z1 : ∀ k : K, a k = k → k = 1) :
   (∀ k : K, a k = k⁻¹) ∧ (∀ x y : K, x * y = y * x) := by
 let φ : K → K := fun u => u⁻¹ * a u
 have z2 : Function.Injective φ := by
   intro u v z5
   have h1 : v * u⁻¹ = a (v * u⁻¹) := by
     rw [map_mul, map_inv]
     have h2 : u⁻¹ * a u = v⁻¹ * a v := z5
     calc v * u⁻¹ = v * (u⁻¹ * a u) * (a u)⁻¹ := by group
       _ = v * (v⁻¹ * a v) * (a u)⁻¹ := by rw [h2]
       _ = a v * (a u)⁻¹ := by group
   have h2 : v * u⁻¹ = 1 := z1 _ h1.symm
   exact (mul_inv_eq_one.mp h2).symm
 have z4 : Function.Surjective φ := Finite.injective_iff_surjective.mp z2
 have z3 : ∀ k : K, a k = k⁻¹ := by
   intro k
   obtain ⟨u, rfl⟩ := z4 k
   change a (u⁻¹ * a u) = (u⁻¹ * a u)⁻¹
   rw [map_mul, map_inv, z0, mul_inv_rev, inv_inv]
 refine ⟨z3, fun x y => ?_⟩
 have h1 : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
   rw [← z3 (x * y), map_mul, z3 x, z3 y]
 rw [mul_inv_rev] at h1
 have h2 := congrArg Inv.inv h1
 simpa [mul_inv_rev] using h2
lemma q1w {G : Type*} [Group G] [Finite G]
   (N : Subgroup G) [N.Normal] {p : ℕ} [hp : Fact p.Prime]
   (za : ¬ p ∣ card N) {x : G} (hx : orderOf x = p)
   {g : G} (hg : mk' N g ∈ centralizer ({mk' N x} : Set (G ⧸ N))) :
   ∃ n ∈ N, n * g ∈ centralizer ({x} : Set G) := by
 classical
 let q := mk' N
 have zl : q (g * x * g⁻¹) = q x := by
   have hc := mem_centralizer_singleton_iff.mp hg
   change q g * q x = q x * q g at hc
   rw [map_mul, map_mul, map_inv, hc, mul_inv_cancel_right]
 let X := zpowers x
 let H := N ⊔ X
 have z1 : N ⊓ X = ⊥ := by
   apply eq_bot_iff.mpr
   intro a ⟨z7, z8⟩
   have ze : orderOf a ∣ card N := by
     have := orderOf_dvd_natCard (⟨a, z7⟩ : N)
     rwa [orderOf_mk] at this
   have zf : orderOf a ∣ p := by
     have := orderOf_dvd_natCard (⟨a, z8⟩ : X)
     rwa [orderOf_mk, card_zpowers, hx] at this
   rcases (dvd_prime hp.out).mp zf with h1 | zu
   · exact orderOf_eq_one_iff.mp h1
   · exact (za (zu ▸ ze)).elim
 have z0 : card H = card N * p := by
   have zc : card H ∣ card N * p := by
     simpa [X, card_zpowers, hx] using q0i N X
   have z2 : card N ∣ card H := card_dvd_of_le le_sup_left
   have zy : p ∣ card H := by
     have := card_dvd_of_le (le_sup_right : X ≤ H)
     rwa [card_zpowers, hx] at this
   have zb : (card N).Coprime p := (hp.out.coprime_iff_not_dvd.mpr za).symm
   have zd : card N * p ∣ card H := zb.mul_dvd_of_dvd_of_dvd z2 zy
   exact Nat.dvd_antisymm zc zd
 have zk : g * x * g⁻¹ ∈ H := by
   have zg : (g * x * g⁻¹) * x⁻¹ ∈ N := (eq_one_iff _).mp (by
     change q ((g * x * g⁻¹) * x⁻¹) = 1
     rw [map_mul, map_inv, zl, mul_inv_cancel])
   have zh : g * x * g⁻¹ = ((g * x * g⁻¹) * x⁻¹) * x := by group
   rw [zh]
   exact H.mul_mem (mem_sup_left zg) (mem_sup_right (mem_zpowers x))
 let xH : H := ⟨x, mem_sup_right (mem_zpowers x)⟩
 let yH : H := ⟨g * x * g⁻¹, zk⟩
 have zs : orderOf xH = p := (orderOf_mk _ _).trans hx
 have zt : orderOf yH = p := by
   rw [orderOf_mk]
   exact ((MulAut.conj g).orderOf_eq x).trans hx
 have zw : IsPGroup p (zpowers xH) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, zs, pow_one])
 have zx : IsPGroup p (zpowers yH) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, zt, pow_one])
 obtain ⟨P1, z3⟩ := zw.exists_le_sylow
 obtain ⟨P2, z6⟩ := zx.exists_le_sylow
 have z4 : card (P1 : Subgroup H) = p := by
   obtain ⟨k, hk⟩ := P1.isPGroup'.exists_card_eq
   have hd : p ^ k ∣ card N * p := by
     rw [← z0, ← hk]; exact P1.1.card_subgroup_dvd_card
   have zj : p ≤ p ^ k := by
     have := card_le_of_le z3
     rwa [card_zpowers, zs, hk] at this
   have zm : k ≠ 0 := by
     rintro rfl; rw [pow_zero] at zj; exact (hp.out.one_lt.not_ge zj)
   have zn : k < 2 := by
     by_contra! h2
     have zv : p * p ∣ card N * p :=
       (show p * p ∣ p ^ k by rw [← pow_two]; exact pow_dvd_pow p h2).trans hd
     exact za (Nat.dvd_of_mul_dvd_mul_right hp.out.pos zv)
   rw [hk, show k = 1 by omega, pow_one]
 have z5 : (P1 : Subgroup H) = zpowers xH :=
   (eq_of_le_of_card_ge z3 (by rw [card_zpowers, zs, z4])).symm
 obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H P2 P1
 have zD : h * yH * h⁻¹ ∈ zpowers xH := by
   rw [← z5]
   have zC : yH ∈ (P2 : Subgroup H) := z6 (mem_zpowers yH)
   have zo : h * yH * h⁻¹ ∈ ((h • P2 : Sylow p H) : Set H) := by
     rw [Sylow.coe_smul]
     exact ⟨yH, zC, rfl⟩
   rwa [hh] at zo
 obtain ⟨n, zq, z, zE, zr⟩ := q2i N X h.2
 obtain ⟨j, rfl⟩ := zE
 let n' : G := (x ^ j)⁻¹ * n * x ^ j
 have zp : n' ∈ N := by
   simpa [n', inv_inv] using Subgroup.Normal.conj_mem ‹N.Normal› n zq (x ^ j)⁻¹
 have z9 : n' * (g * x * g⁻¹) * n'⁻¹ ∈ X := by
   obtain ⟨i, hi⟩ := zD
   have zB : h.1 * (g * x * g⁻¹) * h.1⁻¹ = x ^ i := (congrArg val hi).symm
   have zh : n' * (g * x * g⁻¹) * n'⁻¹ = (x ^ j)⁻¹ * (h.1 * (g * x * g⁻¹) * h.1⁻¹) * x ^ j := by
     dsimp [n']; rw [zr]; group
   rw [zh, zB]
   have : (x ^ j)⁻¹ * x ^ i * x ^ j = x ^ i := by
     rw [← zpow_neg, ← zpow_add, ← zpow_add]
     congr 1; ring
   rw [this]
   exact ⟨i, rfl⟩
 have zz : q (n' * (g * x * g⁻¹) * n'⁻¹) = q x := by
   have zA : q n' = 1 := (eq_one_iff n').mpr zp
   rw [map_mul, map_mul, map_inv, zA, one_mul, inv_one, mul_one, zl]
 have zi : n' * (g * x * g⁻¹) * n'⁻¹ = x := by
   have zg : (n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹ ∈ N ⊓ X :=
     ⟨(eq_one_iff _).mp (by
       change q ((n' * (g * x * g⁻¹) * n'⁻¹) * x⁻¹) = 1
       rw [map_mul, map_inv, zz, mul_inv_cancel]),
      X.mul_mem z9 (X.inv_mem (mem_zpowers x))⟩
   rw [z1] at zg
   exact mul_inv_eq_one.mp zg
 refine ⟨n', zp, mem_centralizer_singleton_iff.mpr ?_⟩
 have h1 : (n' * g) * x * (n' * g)⁻¹ = x := by
   calc (n' * g) * x * (n' * g)⁻¹ = n' * (g * x * g⁻¹) * n'⁻¹ := by group
     _ = x := zi
 exact M2.mp h1
lemma q08 {G:Type*} [Group G] [Finite G]
   (N:Subgroup G) [N.Normal] {p:ℕ} [Fact p.Prime]
   (z0:¬ p∣card N) {x:G} (hx:orderOf x=p) :
   card (centralizer ({mk' N x}:Set (G⧸N))) *
     card (N⊓centralizer ({x}:Set G):Subgroup G) =
     card (centralizer ({x}:Set G)):=by
 classical
 let q:=mk' N;let Cx:=centralizer ({x}:Set G);let Cq:=centralizer ({q x}:Set (G⧸N))
 let φ:Cx →* Cq :=
   { toFun:=fun c=>⟨q c.1,mem_centralizer_singleton_iff.mpr (by
       have hc:=mem_centralizer_singleton_iff.mp c.2;change q c.1*q x=q x*q c.1
       rw [← map_mul, ← map_mul,hc])⟩
     map_one':=ext (map_one q)
     map_mul':=fun a b=>ext (map_mul q a.1 b.1) }
 have z5:Function.Surjective φ:=by
   intro y;obtain ⟨g,hg⟩:=M6 N y.1;obtain ⟨n,z2,z3⟩:=q1w N z0 hx (hg.symm ▸ y.2);refine ⟨⟨n*g,z3⟩,ext ?_⟩;change q (n*g)=y.1;have z4:q n=1:=(eq_one_iff n).mpr z2;rw [map_mul,z4,one_mul,hg]
 have z1:card φ.ker=card (N⊓Cx:Subgroup G):=by
   apply card_congr
   exact
     { toFun:=fun c=>⟨c.1.1,(eq_one_iff c.1.1).mp (congrArg val c.2),c.1.2⟩
       invFun:=fun c=>⟨⟨c.1,c.2.2⟩,ext ((eq_one_iff c.1).mpr c.2.1)⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 have h1:=φ.ker.card_mul_index
 rw [index_ker,MonoidHom.range_eq_top.mpr z5,card_top,
   z1,mul_comm] at h1
 exact h1
lemma q0N {G:Type*} [Group G] [Finite G]
   [Group.IsSolvable G]:∃ n,derivedSeries G n=⊥:=by
 have z2 (k:ℕ):derivedSeries G (k+1) ≤ derivedSeries G k:=by
   rw [derivedSeries_succ]
   exact Subgroup.commutator_le.mpr fun a ha b hb =>
     (derivedSeries G k).mul_mem
       ((derivedSeries G k).mul_mem ((derivedSeries G k).mul_mem ha hb) ((derivedSeries G k).inv_mem ha))
       ((derivedSeries G k).inv_mem hb)
 have z8:∀ a b,a ≤ b → derivedSeries G b ≤ derivedSeries G a:=by
   intro a b z0
   induction z0 with
   | refl=>exact le_refl _
   | @step m _ ih=>exact (z2 m).trans ih
 by_contra! z1
 have zb:∀ k,card (derivedSeries G (k+1)) < card (derivedSeries G k):=by
   intro k;have z6:=card_le_of_le (z2 k);refine lt_of_le_of_ne z6 fun heq => ?_
   have za:derivedSeries G (k+1)=derivedSeries G k :=
     eq_of_le_of_card_ge (z2 k) heq.ge
   have z4:∀ m,derivedSeries G (k+m)=derivedSeries G k:=by
     intro m
     induction m with
     | zero=>simp
     | succ m ih =>
       rw [Nat.add_succ,derivedSeries_succ,ih, ← derivedSeries_succ,za]
   have:Nontrivial (derivedSeries G k):=(derivedSeries G k).nontrivial_iff_ne_bot.mpr (z1 k)
   obtain ⟨x,zc⟩:=exists_ne (1:derivedSeries G k);apply not_isSolvable_of_mem_derivedSeries (fun h=>zc (ext h)) _ inferInstance;intro m
   by_cases z7:m ≤ k
   · exact z8 m k z7 x.2
   · have : m = k + (m - k) := by omega
     rw [this, z4 (m - k)];exact x.2
 have z5:∀ k,card (derivedSeries G k)+k ≤ card G:=by
   intro k
   induction k with
   | zero=>simp [derivedSeries_zero]
   | succ k ih =>
     have:=zb k
     omega
 have z3:=z5 (card G)
 have z9:0 < card (derivedSeries G (card G)):=card_pos;omega
lemma q0I {G:Type*} [Group G] [Finite G]
  [Group.IsSolvable G] [Nontrivial G] :
  ∃ A:Subgroup G,A.Normal∧IsMulCommutative A∧A≠⊥:=by
 classical
 have z2:∃ n,derivedSeries G n≠⊥∧derivedSeries G (n+1)=⊥:=by
  by_contra! z0
  have z3:∀ k,derivedSeries G k≠⊥:=fun k=>by
   induction k with
   | zero =>
    rw [derivedSeries_zero]
    intro z4;obtain ⟨x,hx⟩:=exists_ne (1:G)
    exact hx (by simpa [z4] using mem_top x)
   | succ k ih=>exact z0 k ih
  obtain ⟨m,hm⟩:=q0N (G:=G)
  exact z3 m hm
 obtain ⟨n,z3,z1⟩:=z2
 refine ⟨derivedSeries G n,derivedSeries_normal G n, ?_,z3⟩
 exact commutator_self_eq_bot_iff.mp z1
lemma q1O {G : Type*} [Group G] (H : Subgroup G) [hH : H.Normal] :
   (centralizer (H : Set G)).Normal := by
 constructor
 intro c hc g
 rw [mem_centralizer_iff]
 intro h hh
 have h1 := mem_centralizer_iff.mp hc (g⁻¹ * h * g) (by
   simpa [inv_inv] using hH.conj_mem h hh g⁻¹)
 calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by group
   _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [h1]
   _ = g * c * g⁻¹ * h := by group
lemma q0g {M:Type*} [Group M]
   [Finite M] [Group.IsSolvable M] (h3:3∣card M) (h9:¬ 9∣card M) :
   haveI:=q1L (G:=M) prime_three
   card (M⧸q1K M 3)∣6:=by
 classical
 let L:=q1K M 3;have:L.Normal:=q1L prime_three;let z1:=M⧸L;have zn:¬ 3∣card L:=q1T prime_three;have zo:=M5 L;have z5:3∣card z1:=(prime_three.dvd_mul.mp (zo ▸ h3)).resolve_right zn;have z9:¬ 9∣card z1:=fun hd=>h9 (zo ▸ dvd_mul_of_dvd_left hd _);have zC:q1K z1 3=⊥:=q1M prime_three
 have:Nontrivial z1:=Finite.one_lt_card_iff_nontrivial.mp (by
   have:=le_of_dvd card_pos z5;omega)
 obtain ⟨A,zb,za,zc⟩:=q0I (G:=z1)
 have z3:3∣card A:=by
   by_contra zP
   have zO:A ≤ q1K z1 3:=q1u zb zP;rw [zC] at zO;exact zc (le_bot_iff.mp zO)
 let:Fact (Nat.Prime 3):=⟨prime_three⟩
 obtain ⟨a0,zA⟩:=exists_prime_orderOf_dvd_card' (G:=A) 3 z3
 have zR:IsPGroup 3 (zpowers a0) :=
   IsPGroup.of_card (n:=1) (by rw [card_zpowers,zA,pow_one])
 obtain ⟨P3,zp⟩:=zR.exists_le_sylow
 have zq:(P3:Subgroup A).Characteristic :=
   P3.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let S3:Subgroup z1:=(P3:Subgroup A).map A.subtype
 have zy:S3.Normal:=inferInstance
 have zv:card S3=3:=by
   have zz:IsPGroup 3 S3:=P3.isPGroup'.map A.subtype;obtain ⟨k,hk⟩:=zz.exists_card_eq
   have z4:3∣card S3:=by
     have:=card_dvd_of_le (map_mono (f:=A.subtype) zp)
     rw [show card ((zpowers a0).map A.subtype)=3 by
       rw [card_congr (equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
         card_zpowers,zA]] at this
     exact this
   have zL:k≠0:=by rintro rfl;rw [hk,pow_zero] at z4;exact (by decide:¬ 3∣1) z4
   have zN:k < 2:=by
     by_contra! h2
     have z8:9∣card S3:=by
       rw [hk];exact (show 3^2∣3^k from pow_dvd_pow 3 h2)
     exact z9 (z8.trans S3.card_subgroup_dvd_card)
   rw [hk,show k=1 by omega,pow_one]
 let z0:=centralizer (S3:Set z1)
 have zl:z0.Normal:=q1O S3
 have zx:S3 ≤ z0:=by
   have zu:IsMulCommutative S3:=inferInstanceAs (IsMulCommutative ((P3:Subgroup A).map A.subtype));intro s hs;rw [mem_centralizer_iff];intro t ht;exact setLike_mul_comm ht hs
 let ψ:z1 →* MulAut S3 :=
   { toFun:=fun g=>MulAut.conjNormal (H:=S3) g
     map_one':=map_one _
     map_mul':=fun g1 g2=>map_mul _ g1 g2 }
 have zMψ:ψ.ker=z0:=by
   ext g
   constructor
   · intro hg
     rw [mem_centralizer_iff];intro s hs
     have h1:MulAut.conjNormal (H:=S3) g ⟨s,hs⟩=⟨s,hs⟩:=by
       change ψ g ⟨s,hs⟩=⟨s,hs⟩;rw [MonoidHom.mem_ker.mp hg];rfl
     exact (M2.mp (congrArg val h1)).symm
   · intro hg
     apply MonoidHom.mem_ker.mpr
     ext s;change g*s.1*g⁻¹=s.1;exact M2.mpr (mem_centralizer_iff.mp hg s.1 s.2).symm
 have zK:z0.index∣2:=by
   rw [← zMψ,index_ker];have zw:IsCyclic S3:=isCyclic_of_prime_card zv
   have zB:card (MulAut S3)=2:=by rw [IsCyclic.card_mulAut,zv];decide
   exact zB ▸ ψ.range.card_subgroup_dvd_card
 let z2:Subgroup z0:=S3.subgroupOf z0
 have zs:card z2=3:=by
   rw [← zv];apply card_congr
   exact
     { toFun:=fun x=>⟨x.1.1,x.2⟩
       invFun:=fun x=>⟨⟨x.1,zx x.2⟩,x.2⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl }
 have zr:z2 ≤ center z0:=by
   intro s hs;apply mem_center_iff.mpr;intro c;exact ext (mem_centralizer_iff.mp c.2 s.1 hs).symm
 have zt:z2.Normal:=⟨fun s hs c=>by
   have zG:=mem_center_iff.mp (zr hs) c
   rwa [zG,mul_inv_cancel_right]⟩
 have zQ:¬ 3∣z2.index:=by
   intro z6
   have z7:9∣card z0:=by
     rw [← z2.card_mul_index,zs];exact Nat.mul_dvd_mul_left 3 z6
   exact z9 (z7.trans z0.card_subgroup_dvd_card)
 have zF:(card z2).Coprime z2.index:=by
   rw [zs];exact prime_three.coprime_iff_not_dvd.mpr zQ
 obtain ⟨B,hB⟩:=Subgroup.exists_right_complement'_of_coprime (N:=z2) zF
 have zi:card B=z2.index:=hB.symm.index_eq_card.symm;have zk:¬ 3∣card B:=zi ▸ zQ
 have zj:∀ c:z0,c∈B↔c^card B=1:=by
   intro c
   constructor
   · intro hc
     exact congrArg val (pow_card_eq_one' (x:=(⟨c,hc⟩:B)))
   · intro hc
     obtain ⟨⟨s,b⟩,zV⟩:=hB.2 c;change s.1*b.1=c at zV;have zE:Commute s.1 b.1:=(mem_center_iff.mp (zr s.2) b.1).symm;have zD:b.1^card B=1:=congrArg val (pow_card_eq_one' (x:=b))
     have zW:s.1^card B=1:=by
       have h1:(s.1*b.1)^card B=1:=zV.symm ▸ hc;rw [zE.mul_pow,zD,mul_one] at h1;exact h1
     have zU:s.1^3=1:=by
       have zS:s^card z2=1:=pow_card_eq_one' (x:=s);rw [zs] at zS;exact congrArg val zS
     have zT:s.1=1:=by
       have zH:orderOf s.1∣3:=M3 zU;have zI:orderOf s.1∣card B:=M3 zW;have hd:orderOf s.1∣Nat.gcd 3 (card B):=Nat.dvd_gcd zH zI;have zJ:Nat.gcd 3 (card B)=1:=prime_three.coprime_iff_not_dvd.mpr zk;rw [zJ] at hd;exact orderOf_eq_one_iff.mp (dvd_one.mp hd)
     rw [← zV,zT,one_mul]
     exact b.2
 let BM:Subgroup z1:=B.map z0.subtype
 have zg:BM.Normal:=by
   constructor
   rintro _ ⟨b,hb,rfl⟩ g;refine ⟨⟨g*b.1*g⁻¹,zl.conj_mem b.1 b.2 g⟩, ?_,rfl⟩;change (⟨g*b.1*g⁻¹,zl.conj_mem b.1 b.2 g⟩:z0)∈B;rw [zj];apply ext;change (g*b.1*g⁻¹)^card B=1
   rw [conj_pow,show b.1^card B=1 from congrArg val ((zj b).mp hb),
     mul_one,mul_inv_cancel]
 have zh:¬ 3∣card BM:=by
   have zf:card BM=card B :=
     card_congr (equivMapOfInjective B z0.subtype Subtype.val_injective).symm.toEquiv
   rwa [zf]
 have ze:BM=⊥:=le_bot_iff.mp ((q1u zg zh).trans_eq zC)
 have zd:card B=1:=by
   have zf:card B=card BM :=
     card_congr (equivMapOfInjective B z0.subtype Subtype.val_injective).toEquiv
   rw [zf,ze,card_bot]
 have zm:card z0=3:=by
   rw [← z2.card_mul_index,zs, ← zi,zd,mul_one]
 rw [← z0.card_mul_index,zm]
 exact Nat.mul_dvd_mul_left 3 zK
lemma q0n {G:Type*} [Group G] [Finite G]
   [Group.IsSolvable G]
   (zS:∀ p:ℕ,p.Prime → p∣card G → p=2∨p=3∨p=5)
   (ze:q1F G 2=⊥) :
   centralizer ((q1F G 3⊔q1F G 5:Subgroup G):Set G) ≤
     q1F G 3⊔q1F G 5:=by
 classical
 let:Fact (Nat.Prime 3):=⟨prime_three⟩
 let:Fact (Nat.Prime 5):=⟨by decide⟩
 let U:=q1F G 3;let V:=q1F G 5;have:U.Normal:=q1H 3;have:V.Normal:=q1H 5;let F:=U⊔V;have:F.Normal:=q1P U V;let C:=centralizer (F:Set G);have:C.Normal:=q1O F
 by_contra zK
 let qF:=mk' F;let z1:=C.map qF;have:z1.Normal:=Subgroup.Normal.map ‹_› qF (M6 F)
 have z8:z1≠⊥:=by
   intro zw;apply zK;intro c hc
   have h1:qF c=1:=by
     have:qF c∈z1:=⟨c,hc,rfl⟩;rwa [zw] at this
   exact (eq_one_iff c).mp h1
 have:Nontrivial z1:=z1.nontrivial_iff_ne_bot.mpr z8
 obtain ⟨A0,_,z4,z5⟩:∃ A0:Subgroup z1,A0.Characteristic∧IsMulCommutative A0∧A0≠⊥:=by
   have zF:∃ n,derivedSeries z1 n≠⊥∧derivedSeries z1 (n+1)=⊥:=by
     by_contra! zv
     have zJ:∀ k,derivedSeries z1 k≠⊥:=fun k=>by
       induction k with
       | zero =>
         rw [derivedSeries_zero]
         intro zZ;obtain ⟨x,hx⟩:=exists_ne (1:z1)
         exact hx (by simpa [zZ] using mem_top x)
       | succ k ih=>exact zv k ih
     obtain ⟨m,hm⟩:=q0N (G:=z1)
     exact zJ m hm
   obtain ⟨n,zJ,zw⟩:=zF
   refine ⟨derivedSeries z1 n,inferInstance, ?_,zJ⟩
   exact commutator_self_eq_bot_iff.mp zw
 let z0:Subgroup (G⧸F):=A0.map z1.subtype
 have:z0.Normal:=inferInstance;have:IsMulCommutative z0:=inferInstanceAs (IsMulCommutative (A0.map z1.subtype))
 have z7:z0≠⊥:=by
   intro hb;apply z5;rw [eq_bot_iff];intro x hx;have:(x:G⧸F)∈z0:=⟨x,hx,rfl⟩;rw [hb] at this;exact ext this
 have z6:1 < card z0:=z0.one_lt_card_iff_ne_bot.mpr z7
 obtain ⟨p,hp,zM⟩:=Nat.exists_prime_and_dvd z6.ne';let:Fact p.Prime:=⟨hp⟩;obtain ⟨a0,zu⟩:=exists_prime_orderOf_dvd_card' (G:=z0) p zM
 have zP:IsPGroup p (zpowers a0) :=
   IsPGroup.of_card (n:=1) (by rw [card_zpowers,zu,pow_one])
 obtain ⟨Pp,zi⟩:=zP.exists_le_sylow
 have zj:(Pp:Subgroup z0).Characteristic :=
   Pp.characteristic_of_normal (Subgroup.normal_of_isMulCommutative _)
 let z3:Subgroup (G⧸F):=(Pp:Subgroup z0).map z0.subtype
 have:z3.Normal:=inferInstance;have zh:IsPGroup p z3:=Pp.isPGroup'.map z0.subtype
 have zg:z3≠⊥:=by
   intro hb;have zI:(a0:G⧸F)∈z3:=⟨a0,zi (mem_zpowers a0),rfl⟩;rw [hb] at zI;have h1:a0=1:=ext zI;rw [h1,orderOf_one] at zu;exact hp.ne_one zu.symm
 have zf:z3 ≤ z1:=by
   rintro _ ⟨a,_,rfl⟩;obtain ⟨c,_,hc⟩:=a.2;change (a:G⧸F)∈z1;rw [← hc];exact c.2
 let D:Subgroup G:=z3.comap qF⊓C
 have:D.Normal:=normal_inf_normal _ _
 have zb:D.map qF=z3:=by
   apply le_antisymm
   · rintro _ ⟨d,hd,rfl⟩;exact hd.1
   · intro y hy
     obtain ⟨c,zx,rfl⟩:=zf hy;exact ⟨c,⟨hy,zx⟩,rfl⟩
 let z2:Subgroup D:=F.subgroupOf D
 have zc:z2 ≤ center D:=by
   intro d hd;apply mem_center_iff.mpr;intro e;exact ext (mem_centralizer_iff.mp e.2.2 d.1 hd).symm
 have zd:∀ a∈z2,∀ b∈z2,a*b=b*a:=fun a ha b _ =>
   (mem_center_iff.mp (zc ha) b).symm
 let R:Subgroup D :=
   { carrier:={d | d∈z2∧(orderOf d).Coprime p}
     one_mem':=⟨z2.one_mem,by simp⟩
     mul_mem':=fun {a b} ha hb=>by
       refine ⟨z2.mul_mem ha.1 hb.1, ?_⟩
       have zy:Commute a b:=zd a ha.1 b hb.1;exact (ha.2.mul_left hb.2).coprime_dvd_left (zy.orderOf_mul_dvd_mul_orderOf)
     inv_mem':=fun {a} ha=>⟨z2.inv_mem ha.1,by rw [orderOf_inv];exact ha.2⟩ }
 have zk:R ≤ center D:=fun r hr=>zc hr.1
 have zn:R.Normal:=⟨fun r hr d=>by
   have zE:=mem_center_iff.mp (zk hr) d
   rwa [zE,mul_inv_cancel_right]⟩
 have zl:(card R).Coprime p:=by
   rw [coprime_comm,hp.coprime_iff_not_dvd];intro zO;obtain ⟨r,hr⟩:=exists_prime_orderOf_dvd_card' (G:=R) p zO;have zz:(orderOf (r:D)).Coprime p:=r.2.2;rw [orderOf_coe,hr] at zz
   have zL:p=1:=by simpa [Coprime] using zz
   exact hp.ne_one zL
 have z9:IsPGroup p (D⧸R):=by
   rw [IsPGroup.iff_orderOf];intro y;obtain ⟨d,rfl⟩:=M6 R y;have zT:qF d.1∈z3:=d.2.1;obtain ⟨k,hk⟩:=zh.exists_card_eq
   have zD:d^p^k∈z2:=by
     change (d^p^k).1∈F;rw [coe_pow];apply (eq_one_iff _).mp;change qF (d.1^p^k)=1;rw [map_pow, ← hk];exact congrArg val (pow_card_eq_one' (x:=(⟨qF d.1,zT⟩:z3)))
   let w:D:=d^p^k
   let r:=(orderOf w).factorization p;have zR:p^r∣orderOf w:=Nat.ordProj_dvd (orderOf w) p;let m:=orderOf w / p^r
   have zH:m.Coprime p:=by
     rw [coprime_comm,hp.coprime_iff_not_dvd];exact Nat.not_dvd_ordCompl hp (orderOf_pos w).ne'
   have hwm:orderOf (w^p^r)=m:=by
     rw [orderOf_pow_of_dvd (pow_ne_zero r hp.ne_zero) zR]
   have hwR:w^p^r∈R:=⟨z2.pow_mem zD _,hwm.symm ▸ zH⟩
   have zQ:(mk' R d)^p^(k+r)=1:=by
     have h1:(mk' R d)^p^(k+r)=mk' R (w^p^r):=by
       rw [pow_add,pow_mul, ← map_pow, ← map_pow]
     rw [h1]
     exact (eq_one_iff _).mpr hwR
   obtain ⟨e,_,he⟩:=(Nat.dvd_prime_pow hp).mp (M3 zQ)
   exact ⟨e,he⟩
 have zm:(card R).Coprime R.index:=by
   obtain ⟨e,he⟩:=z9.exists_card_eq;change (card R).Coprime (card (D⧸R));rw [he];exact zl.pow_right e
 obtain ⟨S,hS⟩:=Subgroup.exists_right_complement'_of_coprime (N:=R) zm
 have zr:card S=R.index:=hS.symm.index_eq_card.symm
 have zt:IsPGroup p S:=by
   obtain ⟨e,he⟩:=z9.exists_card_eq;exact IsPGroup.of_card (zr.trans he)
 have zs:∀ d:D,d∈S↔d^card S=1:=by
   intro d
   constructor
   · intro hd
     exact congrArg val (pow_card_eq_one' (x:=(⟨d,hd⟩:S)))
   · intro hd
     obtain ⟨⟨r,s⟩,zX⟩:=hS.2 d;change r.1*s.1=d at zX;have zy:Commute r.1 s.1:=(mem_center_iff.mp (zk r.2) s.1).symm;have zY:s.1^card S=1:=congrArg val (pow_card_eq_one' (x:=s))
     have zW:r.1^card S=1:=by
       have h1:(r.1*s.1)^card S=1:=zX.symm ▸ hd;rw [zy.mul_pow,zY,mul_one] at h1;exact h1
     have zV:r.1^card R=1:=congrArg val (pow_card_eq_one' (x:=r))
     have zU:r.1=1:=by
       have zB:orderOf r.1∣card R:=M3 zV;have zC:orderOf r.1∣card S:=M3 zW;have zA:orderOf r.1∣Nat.gcd (card R) (card S):=Nat.dvd_gcd zB zC;rw [zr,show Nat.gcd (card R) R.index=1 from zm] at zA;exact orderOf_eq_one_iff.mp (dvd_one.mp zA)
     rw [← zX,zU,one_mul]
     exact s.2
 let SG:Subgroup G:=S.map D.subtype
 have zp:SG.Normal:=by
   constructor
   rintro _ ⟨s,hs,rfl⟩ g;refine ⟨⟨g*s.1*g⁻¹,Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩, ?_,rfl⟩;change (⟨g*s.1*g⁻¹,Subgroup.Normal.conj_mem ‹D.Normal› s.1 s.2 g⟩:D)∈S;rw [zs];apply ext;change (g*s.1*g⁻¹)^card S=1
   rw [conj_pow,show s.1^card S=1 from congrArg val ((zs s).mp hs),
     mul_one,mul_inv_cancel]
 have zq:IsPGroup p SG:=zt.map D.subtype
 have zN:p∣card G :=
   zM.trans (z0.card_subgroup_dvd_card.trans F.card_quotient_dvd_card)
 have zo:SG ≤ F:=by
   rcases zS p hp zN with rfl | rfl | rfl
   · have zG:=q1t zp zq
     rw [ze] at zG;exact le_trans zG bot_le
   · exact (q1t zp zq).trans le_sup_left
   · exact (q1t zp zq).trans le_sup_right
 have za:D ≤ F:=by
   intro d hd;obtain ⟨⟨r,s⟩,zX⟩:=hS.2 ⟨d,hd⟩;have z00:r.1.1*s.1.1=d:=congrArg val zX;rw [← z00];exact F.mul_mem r.2.1 (zo ⟨s.1,s.2,rfl⟩)
 apply zg
 rw [← zb,eq_bot_iff];rintro _ ⟨d,hd,rfl⟩;exact (eq_one_iff d).mpr (za hd)
lemma q1D {H V : Type*} [Group H] [CommGroup V] [Finite V]
   (z9 : ¬ 2 ∣ card V) (act : H →* MulAut V) (zp : Function.Injective act)
   {y e1 : H} (zF : y ^ 3 = 1) (z8 : ∀ v : V, act y v = v → v = 1)
   (zh : e1 ≠ 1) (zi : e1 ^ 2 = 1)
   (za : Commute e1 (y * e1 * y⁻¹))
   (zr : e1 * (y * e1 * y⁻¹) * (y ^ 2 * e1 * (y ^ 2)⁻¹) = 1) : False := by
 let e2 : H := y * e1 * y⁻¹
 let e3 : H := y ^ 2 * e1 * (y ^ 2)⁻¹
 have zl : e2 ^ 2 = 1 := by
   dsimp [e2]; rw [conj_pow, zi, mul_one, mul_inv_cancel]
 have zo : e3 ^ 2 = 1 := by
   dsimp [e3]; rw [conj_pow, zi, mul_one, mul_inv_cancel]
 have zm : e3 = e1 * e2 := by
   have h1 : e1 * e2 * e3 = 1 := zr
   have h2 : e3 = (e1 * e2)⁻¹ := eq_inv_of_mul_eq_one_right h1
   have h3 : (e1 * e2) ^ 2 = 1 := by rw [za.mul_pow, zi, zl, one_mul]
   rw [h2]
   exact inv_eq_of_mul_eq_one_left (by simpa [pow_two] using h3)
 have zb : e1 * e2 = e2 * e1 := za.eq
 have zc : Commute e1 e3 := by rw [zm]; exact Commute.mul_right (Commute.refl e1) za
 have zd : Commute e2 e3 := by rw [zm]; exact Commute.mul_right za.symm (Commute.refl e2)
 have zG : y * e1 * y⁻¹ = e2 := rfl
 have zH : y * e2 * y⁻¹ = e3 := by dsimp [e2, e3]; rw [pow_two]; group
 have zI : y * e3 * y⁻¹ = e1 := by
   dsimp [e3]
   have h1 : y * (y ^ 2 * e1 * (y ^ 2)⁻¹) * y⁻¹ = y ^ 3 * e1 * (y ^ 3)⁻¹ := by
     rw [show y ^ 3 = y * y ^ 2 by rw [pow_succ']]; group
   rw [h1, zF]; group
 have zt (v : V) (hv : v ^ 2 = 1) : v = 1 := by
   have ze := M3 hv
   have zf := orderOf_dvd_natCard v
   rcases (dvd_prime prime_two).mp ze with h1 | h2
   · exact orderOf_eq_one_iff.mp h1
   · exact (z9 (h2 ▸ zf)).elim
 have zg : ∀ v : V, act e3 v = v := by
   intro v
   have h1 (u : V) : u * act e1 u = act e2 u * act e3 u := by
     let u1 : V := u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹
     have z6 (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
     have z7 (a : H) (ha : a ^ 2 = 1) (z : V) : act a (act a z) = z := by
       rw [← z6, ← pow_two, ha, map_one]; rfl
     have z0 (z : V) : act e1 (act e2 z) = act e3 z := by
       rw [← z6, ← zm]
     have z1 (z : V) : act e1 (act e3 z) = act e2 z := by
       rw [← z6, zm, ← mul_assoc, ← pow_two, zi, one_mul]
     have z2 (z : V) : act e2 (act e1 z) = act e3 z := by
       rw [← z6, ← zb, ← zm]
     have z3 (z : V) : act e2 (act e3 z) = act e1 z := by
       have h : e2 * e3 = e1 := by
         calc e2 * e3 = e2 * (e1 * e2) := by rw [zm]
           _ = e2 * (e2 * e1) := by rw [zb]
           _ = e2 ^ 2 * e1 := by rw [← mul_assoc, pow_two]
           _ = e1 := by rw [zl, one_mul]
       rw [← z6, h]
     have z4 (z : V) : act e3 (act e1 z) = act e2 z := by
       rw [← z6, ← zc.eq, zm, ← mul_assoc, ← pow_two, zi, one_mul]
     have z5 (z : V) : act e3 (act e2 z) = act e1 z := by
       rw [← z6, ← zd.eq, z6, z3]
     have zx : act e1 u1 = u1 := by
       dsimp [u1]
       simp only [map_mul, map_inv, z7 e1 zi, z0, z1]
       ac_rfl
     have zy : act e2 u1 = u1⁻¹ := by
       dsimp [u1]
       simp only [map_mul, map_inv, z7 e2 zl, z2, z3, mul_inv_rev, inv_inv]
       ac_rfl
     have zz : act e3 u1 = u1⁻¹ := by
       dsimp [u1]
       simp only [map_mul, map_inv, z7 e3 zo, z4, z5, mul_inv_rev, inv_inv]
       ac_rfl
     have zu : u1 * act y u1 * act (y ^ 2) u1 = 1 := by
       apply z8
       simp only [map_mul, ← z6, show y * y = y ^ 2 from (pow_two y).symm,
         show y * y ^ 2 = y ^ 3 from (pow_succ' y 2).symm, zF, map_one, MulAut.one_apply]
       ac_rfl
     have zJ : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', zF])
     have zE : (y ^ 2)⁻¹ = y := by rw [← zJ, inv_inv]
     have zj : e1 * y = y * e3 := by
       calc e1 * y = y * (y⁻¹ * e1 * y) := by group
         _ = y * (y ^ 2 * e1 * (y ^ 2)⁻¹) := by rw [zJ, zE]
         _ = y * e3 := rfl
     have zk : e1 * y ^ 2 = y ^ 2 * e2 := by
       calc e1 * y ^ 2 = y ^ 2 * ((y ^ 2)⁻¹ * e1 * y ^ 2) := by group
         _ = y ^ 2 * (y * e1 * y⁻¹) := by rw [zE, ← zJ]
         _ = y ^ 2 * e2 := rfl
     have zv : u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹ = 1 := by
       have h0 := congrArg (act e1) zu
       rw [map_one, map_mul, map_mul, zx, ← z6, zj, z6, zz, map_inv,
         ← z6, zk, z6, zy, map_inv] at h0
       exact h0
     have zA : u1 ^ 2 = 1 := by
       have zq : (u1 * act y u1 * act (y ^ 2) u1) *
           (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) = 1 := by
         rw [zu, zv, one_mul]
       rw [pow_two]
       calc u1 * u1
           = (u1 * u1) * (act y u1 * (act y u1)⁻¹) * (act (y ^ 2) u1 * (act (y ^ 2) u1)⁻¹) := by
             rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
         _ = (u1 * act y u1 * act (y ^ 2) u1) * (u1 * (act y u1)⁻¹ * (act (y ^ 2) u1)⁻¹) := by ac_rfl
         _ = 1 := zq
     have zw : u1 = 1 := zt u1 zA
     dsimp [u1] at zw
     calc u * act e1 u
         = (u * act e1 u) * ((act e2 u)⁻¹ * act e2 u) * ((act e3 u)⁻¹ * act e3 u) := by
           rw [inv_mul_cancel, inv_mul_cancel, mul_one, mul_one]
       _ = (u * act e1 u * (act e2 u)⁻¹ * (act e3 u)⁻¹) * (act e2 u * act e3 u) := by ac_rfl
       _ = 1 * (act e2 u * act e3 u) := by rw [zw]
       _ = act e2 u * act e3 u := one_mul _
   have ha := h1 v
   have hb : v * act e2 v = act e3 v * act e1 v := by
     have h0 := congrArg (act y) (h1 (act y⁻¹ v))
     have z6 (a b : H) (z : V) : act (a * b) z = act a (act b z) := by rw [map_mul]; rfl
     rw [map_mul, map_mul, ← z6, ← z6, ← z6, ← z6, ← z6, ← z6,
       ← z6] at h0
     have zC : y * y⁻¹ = 1 := mul_inv_cancel y
     have zD : y * e1 * y⁻¹ = e2 := rfl
     rw [zC, zD, zH, zI, map_one, MulAut.one_apply] at h0
     exact h0
   have zs : (v * (act e3 v)⁻¹) ^ 2 = 1 := by
     have zq : (v * act e1 v) * (v * act e2 v) = (act e2 v * act e3 v) * (act e3 v * act e1 v) := by
       rw [ha, hb]
     have zB : v ^ 2 = (act e3 v) ^ 2 := by
       apply mul_right_cancel (b := act e1 v * act e2 v)
       rw [pow_two, pow_two]
       calc v * v * (act e1 v * act e2 v) = (v * act e1 v) * (v * act e2 v) := by ac_rfl
         _ = (act e2 v * act e3 v) * (act e3 v * act e1 v) := zq
         _ = act e3 v * act e3 v * (act e1 v * act e2 v) := by ac_rfl
     rw [mul_pow, inv_pow, zB, mul_inv_cancel]
   exact (mul_inv_eq_one.mp (zt _ zs)).symm
 have zn : e3 = 1 := zp (by
   ext v
   rw [map_one, MulAut.one_apply]
   exact zg v)
 apply zh
 rw [← zI, zn, mul_one, mul_inv_cancel]
end GroupTools
section CentralizerSix
lemma q1V {G : Type} [Group G] [Fintype G]
   (h : HasDistinctConjClassSizes G) {x y t : G}
   (hc : card (centralizer ({x} : Set G)) = 6)
   (zF : orderOf y = 3) (zD : orderOf t = 2) (hyt : Commute y t)
   (za : centralizer ({x} : Set G) =
     centralizer ({y} : Set G) ⊓ centralizer ({t} : Set G))
   (z3 : ¬ 4 ∣ card (centralizer ({y} : Set G))) :
   ¬ 5 ∣ card (centralizer ({y} : Set G)) := by
 classical
 let Cy := centralizer ({y} : Set G)
 let Cx := centralizer ({x} : Set G)
 have zR : t ^ 2 = 1 := zD ▸ M4 t
 have zY : y ^ 3 = 1 := zF ▸ M4 y
 have zS : t ∈ Cy := mem_centralizer_singleton_iff.mpr hyt.eq.symm
 have z00 : y ∈ Cy := mem_centralizer_singleton_iff.mpr rfl
 let tCy : Cy := ⟨t, zS⟩
 let yCy : Cy := ⟨y, z00⟩
 have zE : orderOf tCy = 2 := (orderOf_mk _ _).trans zD
 have zG : orderOf yCy = 3 := (orderOf_mk _ _).trans zF
 have zH : IsPGroup 2 (zpowers tCy) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, zE, pow_one])
 obtain ⟨P2y, zh⟩ := zH.exists_le_sylow
 have zi : card (P2y : Subgroup Cy) = 2 := by
   obtain ⟨n, hn⟩ := P2y.isPGroup'.exists_card_eq
   have hd : 2 ^ n ∣ card Cy := hn ▸ P2y.1.card_subgroup_dvd_card
   have zr : 2 ≤ 2 ^ n := by
     have := card_le_of_le zh
     rwa [card_zpowers, zE, hn] at this
   have zB : n ≠ 0 := by rintro rfl; simp at zr
   have zC : n < 2 := by
     by_contra! h2
     exact z3 ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
   rw [hn, show n = 1 by omega, pow_one]
 have zT : tCy ≠ 1 := fun he => by rw [he, orderOf_one] at zE; omega
 obtain ⟨Ky, zg, ze, zf⟩ :=
   exists_normal_complement_of_sylow_card_two P2y zi (zh (mem_zpowers tCy)) zT
 have zb : card Cy = card Ky * 2 := by
   have zt : Ky.index = card (P2y : Subgroup Cy) := ze.symm.index_eq_card
   rw [← Ky.card_mul_index, zt, zi]
 have zc : ¬ 2 ∣ card Ky := fun h2 => z3 (by rw [zb]; exact Nat.mul_dvd_mul_right h2 2)
 have z01 : yCy ∈ Ky := by
   rcases zf yCy with ⟨k, hk, rfl | he⟩
   · exact hk
   · exfalso
     have h3 : (k * tCy) ^ 3 = 1 := by rw [← he]; exact ext zY
     let qKy := mk' Ky
     have zK : (qKy tCy) ^ 3 = 1 := by
       have h1 := congrArg qKy h3
       have zL : qKy k = 1 := (eq_one_iff k).mpr hk
       rw [map_pow, map_mul, zL, one_mul, map_one] at h1
       exact h1
     have zJ : (qKy tCy) ^ 2 = 1 := by
       rw [← map_pow, show tCy ^ 2 = 1 from ext zR, map_one]
     have zI : qKy tCy = 1 := by
       calc qKy tCy = (qKy tCy) ^ 3 * ((qKy tCy) ^ 2)⁻¹ := by group
         _ = 1 := by rw [zK, zJ]; group
     have zU : tCy ∈ Ky := (eq_one_iff tCy).mp zI
     have z2 : 2 ∣ card Ky := by
       have := orderOf_dvd_natCard (⟨tCy, zU⟩ : Ky)
       rwa [orderOf_mk, zE] at this
     exact zc z2
 have z9 : ∀ k : Ky, tCy * k.1 * tCy⁻¹ = k.1 → k.1 ∈ zpowers yCy := by
   intro k hk
   let z0 : Subgroup Ky :=
     { carrier := {u | tCy * u.1 * tCy⁻¹ = u.1}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb => by
         change tCy * (a.1 * b.1) * tCy⁻¹ = a.1 * b.1
         calc tCy * (a.1 * b.1) * tCy⁻¹ = (tCy * a.1 * tCy⁻¹) * (tCy * b.1 * tCy⁻¹) := by group
           _ = a.1 * b.1 := by rw [ha, hb]
       inv_mem' := fun {a} ha => by
         change tCy * a.1⁻¹ * tCy⁻¹ = a.1⁻¹
         calc tCy * a.1⁻¹ * tCy⁻¹ = (tCy * a.1 * tCy⁻¹)⁻¹ := by group
           _ = a.1⁻¹ := by rw [ha] }
   have z6 : card z0 ∣ 6 := by
     let φ : z0 →* Cx :=
       { toFun := fun u => ⟨u.1.1.1, by
           dsimp only [Cx]; rw [za]
           exact ⟨u.1.1.2, mem_centralizer_singleton_iff.mpr
             (M2.mp (congrArg val u.2)).symm⟩⟩
         map_one' := rfl, map_mul' := fun _ _ => rfl }
     have zu : Function.Injective φ := fun a b he => by
       have zX : (φ a).1 = (φ b).1 := congrArg val he
       exact ext (ext (ext zX))
     rw [← hc, ← card_congr (Equiv.ofInjective φ zu).symm]
     exact (MonoidHom.range φ).card_subgroup_dvd_card
   have z8 : ¬ 2 ∣ card z0 := fun h2 => zc (h2.trans z0.card_subgroup_dvd_card)
   have z5 : card z0 ∣ 3 :=
     (prime_two.coprime_iff_not_dvd.mpr z8).symm.dvd_of_dvd_mul_left z6
   let yKy : Ky := ⟨yCy, z01⟩
   have zZ : yKy ∈ z0 := ext (M2.mpr hyt.eq.symm)
   have z7 : z0 = zpowers yKy :=
     (eq_of_le_of_card_ge (zpowers_le.mpr zZ) (by
       rw [card_zpowers, orderOf_mk, zG]
       exact le_of_dvd (by decide) z5)).symm
   obtain ⟨i, hi⟩ := (z7 ▸ hk : k ∈ zpowers yKy)
   exact ⟨i, congrArg val hi⟩
 let z1 : Subgroup Ky := zpowers ⟨yCy, z01⟩
 have zj : z1 ≤ center Ky := zpowers_le.mpr (by
   apply mem_center_iff.mpr; intro k
   exact ext (ext (mem_centralizer_singleton_iff.mp k.1.2)))
 have zk : z1.Normal := ⟨fun a ha k => by
   have zw := mem_center_iff.mp (zj ha) k
   rwa [zw, mul_inv_cancel_right]⟩
 have zd : ∀ a b : Ky ⧸ z1, a * b = b * a := by
   let τK : MulAut Ky := MulAut.conjNormal (H := Ky) tCy
   have hτK2 (k : Ky) : τK (τK k) = k := by
     apply ext
     change tCy * (tCy * k.1 * tCy⁻¹) * tCy⁻¹ = k.1
     have h1 : tCy * (tCy * k.1 * tCy⁻¹) * tCy⁻¹ = tCy ^ 2 * k.1 * (tCy ^ 2)⁻¹ := by
       rw [pow_two]; group
     rw [h1, show tCy ^ 2 = 1 from ext zR]; group
   have hτK_Y : ∀ a ∈ z1, τK a = a := by
     rintro a ⟨i, rfl⟩
     rw [map_zpow]; congr 1
     exact ext (ext (M2.mpr hyt.eq.symm))
   let qY := mk' z1
   have zx : z1 ≤ (qY.comp τK.toMonoidHom).ker := fun a ha => by
     change qY (τK a) = 1; rw [hτK_Y a ha]; exact (eq_one_iff a).mpr ha
   let τQ_hom : (Ky ⧸ z1) →* (Ky ⧸ z1) := lift z1 (qY.comp τK.toMonoidHom) zx
   have hτQ2 (u : Ky ⧸ z1) : τQ_hom (τQ_hom u) = u := by
     obtain ⟨k, rfl⟩ := M6 z1 u
     change qY (τK (τK k)) = qY k; rw [hτK2]
   let τQ : MulAut (Ky ⧸ z1) :=
     { toFun := τQ_hom, invFun := τQ_hom, left_inv := hτQ2, right_inv := hτQ2
       map_mul' := τQ_hom.map_mul }
   have zq : ∀ u : Ky ⧸ z1, τQ u = u → u = 1 := by
     intro u hu
     obtain ⟨k, rfl⟩ := M6 z1 u
     have zA : k⁻¹ * τK k ∈ z1 := (eq_one_iff _).mp (by
       change qY (k⁻¹ * τK k) = 1
       rw [map_mul, map_inv, show qY (τK k) = qY k from hu, inv_mul_cancel])
     let z : Ky := k⁻¹ * τK k
     have z08 : τK z = z := hτK_Y z zA
     have zv : τK k = k * z := by dsimp [z]; group
     have hz2 : z ^ 2 = 1 := by
       have h1 : k = τK (τK k) := (hτK2 k).symm
       rw [zv, map_mul, zv, z08, mul_assoc, ← pow_two] at h1
       exact mul_left_cancel (a := k) (by simpa using h1.symm)
     have hz3 : z ^ 3 = 1 := by
       obtain ⟨i, hi⟩ := zA
       dsimp only [z]
       rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
         show (⟨yCy, z01⟩ : Ky) ^ 3 = 1 from ext (ext zY), one_zpow]
     have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
       _ = 1 := by rw [hz3, hz2]; group
     have zp : tCy * k.1 * tCy⁻¹ = k.1 := congrArg val (show τK k = k by rw [zv, hz1, mul_one])
     obtain ⟨i, hi⟩ := z9 k zp
     exact (eq_one_iff k).mpr ⟨i, ext hi⟩
   exact (q1c τQ hτQ2 zq).2
 intro h5
 have z4 : 5 ∣ card Ky := by
   rw [zb] at h5
   exact (prime_five.dvd_mul.mp h5).resolve_right (by decide)
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := Ky) 5 z4
 have zQ (u : Ky) (hu : orderOf u = 5) (k : Ky) : k * u = u * k := by
   let qY := mk' z1
   have zm : qY (k * u * k⁻¹ * u⁻¹) = 1 := by
     rw [map_mul, map_mul, map_mul, map_inv, map_inv, zd (qY k) (qY u)]; group
   have hzY : k * u * k⁻¹ * u⁻¹ ∈ z1 := (eq_one_iff _).mp zm
   let z := k * u * k⁻¹ * u⁻¹
   have zo : Commute u z := mem_center_iff.mp (zj hzY) u
   have zz : k * u * k⁻¹ = u * z := by
     calc k * u * k⁻¹ = z * u := by dsimp [z]; group
       _ = u * z := zo.eq.symm
   have hz5 : z ^ 5 = 1 := by
     have h1 : (k * u * k⁻¹) ^ 5 = 1 := by
       rw [conj_pow, show u ^ 5 = 1 from hu ▸ M4 u, mul_one, mul_inv_cancel]
     rw [zz, zo.mul_pow, show u ^ 5 = 1 from hu ▸ M4 u, one_mul] at h1
     exact h1
   have hz3 : z ^ 3 = 1 := by
     obtain ⟨i, hi⟩ := hzY
     dsimp only [z]
     rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
       show (⟨yCy, z01⟩ : Ky) ^ 3 = 1 from ext (ext zY), one_zpow]
   have hz1 : z = 1 := by
     have hd := Nat.dvd_gcd (M3 hz5) (M3 hz3)
     exact orderOf_eq_one_iff.mp (dvd_one.mp (by simpa using hd))
   exact M2.mp (by rw [zz, hz1, mul_one])
 have zN : orderOf (s.1 ^ 2) = 5 := by
   have ho : orderOf s.1 = 5 := (orderOf_coe s).trans hs
   rw [orderOf_pow, ho]; decide
 have z09 : zpowers s.1 = zpowers (s.1 ^ 2) := by
   apply le_antisymm
   · apply zpowers_le.mpr
     refine ⟨(3 : ℕ), ?_⟩
     dsimp only
     rw [zpow_natCast, ← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
       show s.1 ^ 5 = 1 from (orderOf_coe s).trans hs ▸ M4 s.1, one_mul]
   · exact zpowers_le.mpr (npow_mem_zpowers s.1 2)
 have zn : IsConj s.1 (s.1 ^ 2) :=
   isConj_in_centralizer_of_coprime h (by rw [zF, orderOf_coe, hs]; decide)
     (by rw [zF, zN]; decide) (by rw [centralizer_singleton_eq_of_zpowers_eq z09])
 obtain ⟨g, hg⟩ := isConj_iff.mp zn
 rcases zf g with ⟨k, hk, zs | zs⟩
 · rw [zs] at hg
   have zl : k * s.1 = s.1 * k := congrArg val (zQ s hs ⟨k, hk⟩)
   rw [zl, mul_inv_cancel_right] at hg
   have zM : s.1 = 1 := mul_left_cancel (a := s.1) (by simpa [pow_two] using hg)
   have : orderOf s.1 = 1 := zM ▸ orderOf_one
   rw [orderOf_coe, hs] at this; omega
 · subst zs
   let ts : Ky := ⟨tCy * s.1 * tCy⁻¹, zg.conj_mem s.1 s.2 tCy⟩
   have zW : orderOf ts = 5 := by
     rw [orderOf_mk]
     exact ((MulAut.conj tCy).orderOf_eq s.1).trans ((orderOf_coe s).trans hs)
   have zy : k * ts.1 = ts.1 * k := congrArg val (zQ ts zW ⟨k, hk⟩)
   have zV : tCy * s.1 * tCy⁻¹ = s.1 ^ 2 := by
     calc tCy * s.1 * tCy⁻¹ = ts.1 := rfl
       _ = k * ts.1 * k⁻¹ := by rw [zy, mul_inv_cancel_right]
       _ = (k * tCy) * s.1 * (k * tCy)⁻¹ := by dsimp [ts]; group
       _ = s.1 ^ 2 := hg
   have zP : s.1 = s.1 ^ 4 := by
     calc s.1 = tCy ^ 2 * s.1 * (tCy ^ 2)⁻¹ := by rw [show tCy ^ 2 = 1 from ext zR]; group
       _ = tCy * (tCy * s.1 * tCy⁻¹) * tCy⁻¹ := by rw [pow_two]; group
       _ = tCy * s.1 ^ 2 * tCy⁻¹ := by rw [zV]
       _ = (tCy * s.1 * tCy⁻¹) ^ 2 := (conj_pow).symm
       _ = (s.1 ^ 2) ^ 2 := by rw [zV]
       _ = s.1 ^ 4 := by rw [← pow_mul]
   have zO : s.1 ^ 3 = 1 := mul_left_cancel (a := s.1) (by rw [mul_one, ← pow_succ', ← zP])
   have hd := M3 zO
   rw [orderOf_coe, hs] at hd; omega
lemma q1W {G : Type} [Group G] [Fintype G]
   [Group.IsSolvable G] (h : HasDistinctConjClassSizes G) {x y t : G}
   (hc : card (centralizer ({x} : Set G)) = 6)
   (zC : orderOf y = 3) (zz : orderOf t = 2) (zW : Commute y t)
   (za : centralizer ({x} : Set G) =
     centralizer ({y} : Set G) ⊓ centralizer ({t} : Set G))
   (z5 : ¬ 9 ∣ card (centralizer ({t} : Set G))) :
   ¬ 5 ∣ card (centralizer ({t} : Set G)) := by
 classical
 let Ct := centralizer ({t} : Set G)
 let Cx := centralizer ({x} : Set G)
 have zJ : t ^ 2 = 1 := zz ▸ M4 t
 have zU : y ^ 3 = 1 := zC ▸ M4 y
 have zV : y ∈ Ct := mem_centralizer_singleton_iff.mpr zW.eq
 have zL : t ∈ Ct := mem_centralizer_singleton_iff.mpr rfl
 intro h5
 let yCt : Ct := ⟨y, zV⟩
 let tCt : Ct := ⟨t, zL⟩
 have zD : orderOf yCt = 3 := (orderOf_mk _ _).trans zC
 have zA : orderOf tCt = 2 := (orderOf_mk _ _).trans zz
 have z2 : 3 ∣ card Ct := zD ▸ orderOf_dvd_natCard yCt
 let L := q1K Ct 3
 have : L.Normal := q1L prime_three
 have zb : ¬ 3 ∣ card L := q1T prime_three
 have zc : card (Ct ⧸ L) ∣ 6 :=
   q0g z2 z5
 have z4 : 5 ∣ card L := by
   have hC := M5 L
   rw [hC] at h5
   refine (prime_five.dvd_mul.mp h5).resolve_left fun h5Q => ?_
   exact (by decide : ¬ 5 ∣ 6) (h5Q.trans zc)
 have zM : tCt ∈ center Ct := mem_center_iff.mpr fun c =>
   ext (mem_centralizer_singleton_iff.mp c.2)
 have zN : tCt ∈ L := by
   have zg : (zpowers tCt).Normal := ⟨fun a ha c => by
     obtain ⟨i, rfl⟩ := ha
     rw [(show Commute c tCt from mem_center_iff.mp zM c).zpow_right i, mul_inv_cancel_right]
     exact ⟨i, rfl⟩⟩
   exact q1u zg (by rw [card_zpowers, zA]; decide) (mem_zpowers tCt)
 let TL : Subgroup L := zpowers ⟨tCt, zN⟩
 have zd : TL ≤ center L := zpowers_le.mpr (by
   apply mem_center_iff.mpr; intro l
   exact ext (mem_center_iff.mp zM l.1))
 have zf : TL.Normal := ⟨fun a ha l => by
   have zu := mem_center_iff.mp (zd ha) l
   rwa [zu, mul_inv_cancel_right]⟩
 have ze : card TL = 2 := by rw [card_zpowers, orderOf_mk, zA]
 let αL : MulAut L := MulAut.conjNormal (H := L) yCt
 have hαL3 (l : L) : (αL : L → L)^[3] l = l := by
   apply ext
   change yCt * (yCt * (yCt * l.1 * yCt⁻¹) * yCt⁻¹) * yCt⁻¹ = l.1
   have h1 : yCt * (yCt * (yCt * l.1 * yCt⁻¹) * yCt⁻¹) * yCt⁻¹ = yCt ^ 3 * l.1 * (yCt ^ 3)⁻¹ := by
     rw [pow_succ, pow_two]; group
   rw [h1, show yCt ^ 3 = 1 from ext zU]; group
 have hαL_TL : ∀ a ∈ TL, αL a = a := by
   rintro a ⟨i, rfl⟩
   rw [map_zpow]; congr 1
   exact ext (ext (M2.mpr zW.eq))
 let qT := mk' TL
 have zs : TL ≤ (qT.comp αL.toMonoidHom).ker := fun a ha => by
   change qT (αL a) = 1; rw [hαL_TL a ha]; exact (eq_one_iff a).mpr ha
 let αQ_hom := lift TL (qT.comp αL.toMonoidHom) zs
 have hαQ3_fun : (αQ_hom : (L ⧸ TL) → (L ⧸ TL))^[3] = id := by
   funext u; obtain ⟨l, rfl⟩ := M6 TL u
   change qT (αL (αL (αL l))) = qT l; rw [show αL (αL (αL l)) = l from hαL3 l]
 let αQ : MulAut (L ⧸ TL) :=
   { toFun := αQ_hom, invFun := αQ_hom.comp αQ_hom
     left_inv := fun u => congrFun hαQ3_fun u, right_inv := fun u => congrFun hαQ3_fun u
     map_mul' := αQ_hom.map_mul }
 have hαQ_fpf : MonoidHom.FixedPointFree αQ := by
   intro u hu
   obtain ⟨l, rfl⟩ := M6 TL u
   have zw : l⁻¹ * αL l ∈ TL := (eq_one_iff _).mp (by
     change qT (l⁻¹ * αL l) = 1; rw [map_mul, map_inv, show qT (αL l) = qT l from hu, inv_mul_cancel])
   let z := l⁻¹ * αL l
   have z04 : αL z = z := hαL_TL z zw
   have zt : αL l = l * z := by dsimp [z]; group
   have hz3 : z ^ 3 = 1 := by
     have h1 : l = αL (αL (αL l)) := (hαL3 l).symm
     rw [zt, map_mul, zt, z04, map_mul, map_mul, zt, z04] at h1
     have h2 : l * z * z * z = l * z ^ 3 := by rw [pow_succ, pow_two]; group
     rw [h2] at h1
     exact mul_left_cancel (a := l) (by simpa using h1.symm)
   have hz2 : z ^ 2 = 1 := by
     obtain ⟨i, hi⟩ := zw
     dsimp only [z]
     rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
       show (⟨tCt, zN⟩ : L) ^ 2 = 1 from ext (ext zJ), one_zpow]
   have zZ : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
     _ = 1 := by rw [hz3, hz2]; group
   have zp : yCt * l.1 * yCt⁻¹ = l.1 := congrArg val (show αL l = l by rw [zt, zZ, mul_one])
   let z1 : Subgroup L :=
     { carrier := {w | yCt * w.1 * yCt⁻¹ = w.1}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb => by
         change yCt * (a.1 * b.1) * yCt⁻¹ = a.1 * b.1
         calc yCt * (a.1 * b.1) * yCt⁻¹ = (yCt * a.1 * yCt⁻¹) * (yCt * b.1 * yCt⁻¹) := by group
           _ = a.1 * b.1 := by rw [ha, hb]
       inv_mem' := fun {a} ha => by
         change yCt * a.1⁻¹ * yCt⁻¹ = a.1⁻¹
         calc yCt * a.1⁻¹ * yCt⁻¹ = (yCt * a.1 * yCt⁻¹)⁻¹ := by group
           _ = a.1⁻¹ := by rw [ha] }
   have z7 : card z1 ∣ 6 := by
     let φ : z1 →* Cx :=
       { toFun := fun w => ⟨w.1.1.1, by
           dsimp only [Cx]; rw [za]
           exact ⟨mem_centralizer_singleton_iff.mpr
             (M2.mp (congrArg val w.2)).symm, w.1.1.2⟩⟩
         map_one' := rfl, map_mul' := fun _ _ => rfl }
     have zr : Function.Injective φ := fun a b he => by
       have zP : (φ a).1 = (φ b).1 := congrArg val he
       exact ext (ext (ext zP))
     rw [← hc, ← card_congr (Equiv.ofInjective φ zr).symm]
     exact (MonoidHom.range φ).card_subgroup_dvd_card
   have z9 : ¬ 3 ∣ card z1 := fun h3d => zb (h3d.trans z1.card_subgroup_dvd_card)
   have z6 : card z1 ∣ 2 :=
     (prime_three.coprime_iff_not_dvd.mpr z9).symm.dvd_of_dvd_mul_right z7
   have zK : (⟨tCt, zN⟩ : L) ∈ z1 := ext (M2.mpr zW.eq)
   have z8 : z1 = TL := (eq_of_le_of_card_ge (zpowers_le.mpr zK)
     (by rw [ze]; exact le_of_dvd (by decide) z6)).symm
   exact (eq_one_iff l).mpr (z8 ▸ zp)
 have : Group.IsNilpotent (L ⧸ TL) := isNilpotent_of_fixedPointFree_three αQ hαQ_fpf hαQ3_fun
 have h5Q : 5 ∣ card (L ⧸ TL) := by
   have h1 := M5 TL
   rw [ze] at h1; rw [h1] at z4
   exact (prime_five.dvd_mul.mp z4).resolve_right (by decide)
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 obtain ⟨zbar, z06, z05⟩ := exists_prime_order_in_center_of_nilpotent (K := L ⧸ TL) 5 h5Q
 obtain ⟨z0, zX⟩ := M6 TL zbar
 let z : L := z0 ^ 2
 have zI : qT z = zbar ^ 2 := by change qT (z0 ^ 2) = zbar ^ 2; rw [map_pow, zX]
 have zE : orderOf z = 5 := by
   have zY : z0 ^ 5 ∈ TL := (eq_one_iff _).mp (by
     change qT (z0 ^ 5) = 1; rw [map_pow, zX, ← z05, M4])
   have hz5 : z ^ 5 = 1 := by
     dsimp [z]; rw [← pow_mul, mul_comm, pow_mul]
     obtain ⟨i, hi⟩ := zY
     rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
       show (⟨tCt, zN⟩ : L) ^ 2 = 1 from ext (ext zJ), one_zpow]
   have zy : orderOf (qT z) = 5 := by rw [zI, orderOf_pow, z05]; decide
   have zn := M3 hz5
   have zo := orderOf_map_dvd qT z
   rw [zy] at zo
   exact Nat.dvd_antisymm zn zo
 have z03 : z ∈ center L := by
   apply mem_center_iff.mpr; intro l
   have zh : qT (l * z * l⁻¹ * z⁻¹) = 1 := by
     rw [map_mul, map_mul, map_mul, map_inv, map_inv, zI]
     have zl : qT l * zbar = zbar * qT l := mem_center_iff.mp z06 (qT l)
     have zm : qT l * zbar ^ 2 = zbar ^ 2 * qT l := (show Commute (qT l) zbar from zl).pow_right 2
     rw [zm]; group
   have zT : l * z * l⁻¹ * z⁻¹ ∈ TL := (eq_one_iff _).mp zh
   let w := l * z * l⁻¹ * z⁻¹
   have zj : Commute z w := mem_center_iff.mp (zd zT) z
   have zv : l * z * l⁻¹ = z * w := by
     calc l * z * l⁻¹ = w * z := by dsimp [w]; group
       _ = z * w := zj.eq.symm
   have zS : w ^ 5 = 1 := by
     have h1 : (l * z * l⁻¹) ^ 5 = 1 := by
       rw [conj_pow, show z ^ 5 = 1 from zE ▸ M4 z, mul_one, mul_inv_cancel]
     rw [zv, zj.mul_pow, show z ^ 5 = 1 from zE ▸ M4 z, one_mul] at h1
     exact h1
   have zR : w ^ 2 = 1 := by
     obtain ⟨i, hi⟩ := zT
     dsimp only [w]
     rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
       show (⟨tCt, zN⟩ : L) ^ 2 = 1 from ext (ext zJ), one_zpow]
   have zQ : w = 1 := by
     have hd := Nat.dvd_gcd (M3 zS) (M3 zR)
     exact orderOf_eq_one_iff.mp (dvd_one.mp (by simpa using hd))
   exact M2.mp (by rw [zv, zQ, mul_one])
 have zG : orderOf z.1 = 5 := (orderOf_coe z).trans zE
 have zF : orderOf (z.1 ^ 2) = 5 := by rw [orderOf_pow, zG]; decide
 have z07 : zpowers z.1 = zpowers (z.1 ^ 2) := by
   apply le_antisymm
   · apply zpowers_le.mpr; refine ⟨(3 : ℕ), ?_⟩
     dsimp only
     rw [zpow_natCast, ← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ,
       show z.1 ^ 5 = 1 from zG ▸ M4 z.1, one_mul]
   · exact zpowers_le.mpr (npow_mem_zpowers z.1 2)
 have zk : IsConj z.1 (z.1 ^ 2) :=
   isConj_in_centralizer_of_coprime h (by rw [zz, zG]; decide)
     (by rw [zz, zF]; decide) (by rw [centralizer_singleton_eq_of_zpowers_eq z07])
 obtain ⟨g, hg⟩ := isConj_iff.mp zk
 have z08 (i : ℕ) : g ^ i * z.1 * (g ^ i)⁻¹ = z.1 ^ (2 ^ i) := by
   induction i with
   | zero => simp
   | succ i ih =>
     calc g ^ (i + 1) * z.1 * (g ^ (i + 1))⁻¹
         = g ^ i * (g * z.1 * g⁻¹) * (g ^ i)⁻¹ := by rw [pow_succ]; group
       _ = (g ^ i * z.1 * (g ^ i)⁻¹) ^ 2 := by rw [hg, conj_pow]
       _ = z.1 ^ (2 ^ (i + 1)) := by rw [ih, ← pow_mul, pow_succ]
 let qg := mk' L g
 have zq : g ^ orderOf qg ∈ L := (eq_one_iff _).mp (by
   change mk' L (g ^ orderOf qg) = 1; rw [map_pow]; exact M4 qg)
 have zi : g ^ orderOf qg * z.1 = z.1 * g ^ orderOf qg :=
   congrArg val (mem_center_iff.mp z03 ⟨g ^ orderOf qg, zq⟩)
 have zH : z.1 ^ (2 ^ orderOf qg) = z.1 ^ (1 : ℕ) := by
   rw [← z08, zi, mul_inv_cancel_right, pow_one]
 have zx := pow_eq_pow_iff_modEq.mp zH
 rw [zG] at zx
 let v := ZMod.unitOfCoprime 2 (by decide : Coprime 2 5)
 have zB : orderOf v = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
 have zO : v ^ orderOf qg = 1 := by
   apply Units.ext; change (2 : ZMod 5) ^ orderOf qg = 1
   simpa only [cast_pow, Nat.cast_ofNat, cast_one] using
     ((ZMod.natCast_eq_natCast_iff _ _ _).mpr zx)
 have z3 : 4 ∣ orderOf qg := zB ▸ M3 zO
 exact (by decide : ¬ 4 ∣ 6) ((z3.trans (orderOf_dvd_natCard qg)).trans zc)
lemma q0P {Gbar : Type*} [Group Gbar]
   [Finite Gbar] [Group.IsSolvable Gbar] {ybar tbar : Gbar}
   (zN : orderOf ybar = 3) (zL : orderOf tbar = 2) (z05 : Commute ybar tbar)
   (zf : card (centralizer ({ybar} : Set Gbar) ⊓
     centralizer ({tbar} : Set Gbar) : Subgroup Gbar) = 6)
   (za : ¬ 9 ∣ card (centralizer ({tbar} : Set Gbar)))
   (h5 : 5 ∣ card (centralizer ({tbar} : Set Gbar))) :
   ∃ (Tbar : Subgroup Gbar) (e5 : ℕ), 0 < e5 ∧ card Tbar = 5 ^ e5 ∧
     Tbar ≤ centralizer ({tbar} : Set Gbar) ∧
     ∀ g ∈ centralizer ({tbar} : Set Gbar), ∀ u ∈ Tbar, g * u * g⁻¹ ∈ Tbar := by
 classical
 let z2 := centralizer ({ybar} : Set Gbar)
 let z1 := centralizer ({tbar} : Set Gbar)
 have z04 : ybar ∈ z1 := mem_centralizer_singleton_iff.mpr z05.eq
 have z00 : tbar ∈ z1 := mem_centralizer_singleton_iff.mpr rfl
 let z0c : z1 := ⟨ybar, z04⟩
 let z0a : z1 := ⟨tbar, z00⟩
 have zM : orderOf z0c = 3 := (orderOf_mk _ _).trans zN
 have zK : orderOf z0a = 2 := (orderOf_mk _ _).trans zL
 have z7 : 3 ∣ card z1 := zM ▸ orderOf_dvd_natCard z0c
 let z3 := q1K z1 3
 have : z3.Normal := q1L prime_three
 have zg : ¬ 3 ∣ card z3 := q1T prime_three
 have zl : card (z1 ⧸ z3) ∣ 6 :=
   q0g z7 za
 have z8 : 5 ∣ card z3 := by
   have hC := M5 z3
   rw [hC] at h5
   refine (prime_five.dvd_mul.mp h5).resolve_left fun h5Q => ?_
   exact (by decide : ¬ 5 ∣ 6) (h5Q.trans zl)
 have zZ : z0a ∈ center z1 := mem_center_iff.mpr fun c =>
   ext (mem_centralizer_singleton_iff.mp c.2)
 have zY : z0a ∈ z3 := by
   have zx : (zpowers z0a).Normal := ⟨fun a ha c => by
     obtain ⟨i, rfl⟩ := ha
     rw [(show Commute c z0a from mem_center_iff.mp zZ c).zpow_right i, mul_inv_cancel_right]
     exact ⟨i, rfl⟩⟩
   exact q1u zx (by rw [card_zpowers, zK]; decide) (mem_zpowers z0a)
 let TL : Subgroup z3 := zpowers ⟨z0a, zY⟩
 have zp : TL ≤ center z3 := zpowers_le.mpr (by
   apply mem_center_iff.mpr; intro l
   exact ext (mem_center_iff.mp zZ l.1))
 have zr : TL.Normal := ⟨fun a ha l => by
   have zI := mem_center_iff.mp (zp ha) l
   rwa [zI, mul_inv_cancel_right]⟩
 have zq : card TL = 2 := by rw [card_zpowers, orderOf_mk, zK]
 let αL : MulAut z3 := MulAut.conjNormal (H := z3) z0c
 have hαL3 (l : z3) : (αL : z3 → z3)^[3] l = l := by
   apply ext
   change z0c * (z0c * (z0c * l.1 * z0c⁻¹) * z0c⁻¹) * z0c⁻¹ = l.1
   have h1 : z0c * (z0c * (z0c * l.1 * z0c⁻¹) * z0c⁻¹) * z0c⁻¹ =
       z0c ^ 3 * l.1 * (z0c ^ 3)⁻¹ := by rw [pow_succ, pow_two]; group
   rw [h1, show z0c ^ 3 = 1 from ext (zN ▸ M4 ybar)]; group
 have hαL_TL : ∀ a ∈ TL, αL a = a := by
   rintro a ⟨i, rfl⟩
   rw [map_zpow]; congr 1
   exact ext (ext (M2.mpr z05.eq))
 let qT := mk' TL
 have zG : TL ≤ (qT.comp αL.toMonoidHom).ker := fun a ha => by
   change qT (αL a) = 1; rw [hαL_TL a ha]; exact (eq_one_iff a).mpr ha
 let αQ_hom := lift TL (qT.comp αL.toMonoidHom) zG
 have hαQ3_fun : (αQ_hom : (z3 ⧸ TL) → (z3 ⧸ TL))^[3] = id := by
   funext u; obtain ⟨l, rfl⟩ := M6 TL u
   change qT (αL (αL (αL l))) = qT l; rw [show αL (αL (αL l)) = l from hαL3 l]
 let αQ : MulAut (z3 ⧸ TL) :=
   { toFun := αQ_hom, invFun := αQ_hom.comp αQ_hom
     left_inv := fun u => congrFun hαQ3_fun u, right_inv := fun u => congrFun hαQ3_fun u
     map_mul' := αQ_hom.map_mul }
 have hαQ_fpf : MonoidHom.FixedPointFree αQ := by
   intro u hu
   obtain ⟨l, rfl⟩ := M6 TL u
   have zJ : l⁻¹ * αL l ∈ TL := (eq_one_iff _).mp (by
     change qT (l⁻¹ * αL l) = 1; rw [map_mul, map_inv, show qT (αL l) = qT l from hu, inv_mul_cancel])
   let z := l⁻¹ * αL l
   have z09 : αL z = z := hαL_TL z zJ
   have zH : αL l = l * z := by dsimp [z]; group
   have hz3 : z ^ 3 = 1 := by
     have h1 : l = αL (αL (αL l)) := (hαL3 l).symm
     rw [zH, map_mul, zH, z09, map_mul, map_mul, zH, z09] at h1
     have h2 : l * z * z * z = l * z ^ 3 := by rw [pow_succ, pow_two]; group
     rw [h2] at h1
     exact mul_left_cancel (a := l) (by simpa using h1.symm)
   have hz2 : z ^ 2 = 1 := by
     obtain ⟨i, hi⟩ := zJ
     dsimp only [z]
     rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
       show (⟨z0a, zY⟩ : z3) ^ 2 = 1 from ext (ext (zL ▸ M4 tbar)),
       one_zpow]
   have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
     _ = 1 := by rw [hz3, hz2]; group
   have zC : z0c * l.1 * z0c⁻¹ = l.1 := congrArg val (show αL l = l by rw [zH, hz1, mul_one])
   let z0 : Subgroup z3 :=
     { carrier := {w | z0c * w.1 * z0c⁻¹ = w.1}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb => by
         change z0c * (a.1 * b.1) * z0c⁻¹ = a.1 * b.1
         calc z0c * (a.1 * b.1) * z0c⁻¹ = (z0c * a.1 * z0c⁻¹) * (z0c * b.1 * z0c⁻¹) := by group
           _ = a.1 * b.1 := by rw [ha, hb]
       inv_mem' := fun {a} ha => by
         change z0c * a.1⁻¹ * z0c⁻¹ = a.1⁻¹
         calc z0c * a.1⁻¹ * z0c⁻¹ = (z0c * a.1 * z0c⁻¹)⁻¹ := by group
           _ = a.1⁻¹ := by rw [ha] }
   have zc : card z0 ∣ 6 := by
     let φ : z0 →* (z2 ⊓ z1 : Subgroup Gbar) :=
       { toFun := fun w => ⟨w.1.1.1, mem_centralizer_singleton_iff.mpr
           (M2.mp (congrArg val w.2)).symm, w.1.1.2⟩
         map_one' := rfl, map_mul' := fun _ _ => rfl }
     have zE : Function.Injective φ := fun a b he => by
       have z03 : (φ a).1 = (φ b).1 := congrArg val he
       exact ext (ext (ext z03))
     rw [← zf, ← card_congr (Equiv.ofInjective φ zE).symm]
     exact (MonoidHom.range φ).card_subgroup_dvd_card
   have ze : ¬ 3 ∣ card z0 := fun h3d => zg (h3d.trans z0.card_subgroup_dvd_card)
   have zb : card z0 ∣ 2 :=
     (prime_three.coprime_iff_not_dvd.mpr ze).symm.dvd_of_dvd_mul_right zc
   have zX : (⟨z0a, zY⟩ : z3) ∈ z0 := ext (M2.mpr z05.eq)
   have zd : z0 = TL := (eq_of_le_of_card_ge (zpowers_le.mpr zX)
     (by rw [zq]; exact le_of_dvd (by decide) zb)).symm
   exact (eq_one_iff l).mpr (zd ▸ zC)
 have : Group.IsNilpotent (z3 ⧸ TL) := isNilpotent_of_fixedPointFree_three αQ hαQ_fpf hαQ3_fun
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 obtain ⟨P5Q⟩ := (inferInstance : Nonempty (Sylow 5 (z3 ⧸ TL)))
 have zi : (P5Q : Subgroup (z3 ⧸ TL)).Normal := inferInstance
 let z4 : Subgroup z3 := (P5Q : Subgroup (z3 ⧸ TL)).comap qT
 have : z4.Normal := inferInstance
 let z5 : Subgroup z4 := TL.subgroupOf z4
 have zs : z5 ≤ center z4 := fun a ha =>
   mem_center_iff.mpr fun b => ext (mem_center_iff.mp (zp ha) b.1)
 have zu : z5.Normal := ⟨fun a ha b => by
   have := mem_center_iff.mp (zs ha) b; rwa [this, mul_inv_cancel_right]⟩
 have zt : card z5 = 2 := by
   rw [← zq]; apply card_congr
   exact
     { toFun := fun a => ⟨a.1.1, a.2⟩
       invFun := fun a => ⟨⟨a.1, by
         change qT a.1 ∈ (P5Q : Subgroup _)
         have zQ : qT a.1 = 1 := (eq_one_iff a.1).mpr a.2
         rw [zQ]; exact P5Q.1.one_mem⟩, a.2⟩
       left_inv := fun _ => rfl, right_inv := fun _ => rfl }
 have zj : z5.index = card (P5Q : Subgroup (z3 ⧸ TL)) := by
   let φ : z4 →* (P5Q : Subgroup (z3 ⧸ TL)) :=
     { toFun := fun a => ⟨qT a.1, a.2⟩, map_one' := ext (map_one qT)
       map_mul' := fun a b => ext (map_mul qT a.1 b.1) }
   have zW : Function.Surjective φ := fun b => by
     obtain ⟨l, hl⟩ := M6 TL b.1
     refine ⟨⟨l, ?_⟩, ext hl⟩
     change qT l ∈ (P5Q : Subgroup _); rw [show qT l = b.1 from hl]; exact b.2
   have zF : φ.ker = z5 := by
     ext a; rw [MonoidHom.mem_ker, ext_iff]; exact eq_one_iff a.1
   rw [← zF, index_ker, MonoidHom.range_eq_top.mpr zW, card_top]
 obtain ⟨e5, zA⟩ := P5Q.isPGroup'.exists_card_eq
 have zB : 0 < e5 := by
   by_contra h0
   have h1 : e5 = 0 := by omega
   have h5Q : 5 ∣ card (z3 ⧸ TL) := by
     have z6 := M5 TL
     rw [zq] at z6; rw [z6] at z8
     exact (prime_five.dvd_mul.mp z8).resolve_right (by decide)
   have z9 : 5 ∣ card (P5Q : Subgroup (z3 ⧸ TL)) :=
     P5Q.pow_dvd_card_of_pow_dvd_card (n := 1) (by simpa using h5Q)
   rw [zA, h1, pow_zero] at z9
   exact (by decide : ¬ 5 ∣ 1) z9
 have zz : (card z5).Coprime z5.index := by
   rw [zt, zj, zA]
   exact (by decide : Coprime 2 5).pow_right e5
 obtain ⟨T0, zm⟩ := Subgroup.exists_right_complement'_of_coprime (N := z5) zz
 have zn : card T0 = 5 ^ e5 := zm.symm.index_eq_card.symm.trans (zj.trans zA)
 have zo : ∀ w : z4, w ∈ T0 ↔ w ^ (5 ^ e5) = 1 := by
   intro w
   constructor
   · intro hw; exact congrArg val (zn ▸ pow_card_eq_one' (x := (⟨w, hw⟩ : T0)))
   · intro hw
     obtain ⟨⟨r, s⟩, zU⟩ := zm.2 w
     change r.1 * s.1 = w at zU
     have zy : Commute r.1 s.1 := (mem_center_iff.mp (zs r.2) s.1).symm
     have zV : s.1 ^ (5 ^ e5) = 1 := congrArg val (zn ▸ pow_card_eq_one' (x := s))
     have zT : r.1 ^ (5 ^ e5) = 1 := by
       have := zU.symm ▸ hw; rwa [zy.mul_pow, zV, mul_one] at this
     have zS : r.1 ^ 2 = 1 := congrArg val (zt ▸ pow_card_eq_one' (x := r))
     have zR : r.1 = 1 := by
       have hd := Nat.dvd_gcd (M3 zS) (M3 zT)
       have zD : Nat.gcd 2 (5 ^ e5) = 1 := (by decide : Coprime 2 5).pow_right e5
       rw [zD] at hd; exact orderOf_eq_one_iff.mp (dvd_one.mp hd)
     rw [← zU, zR, one_mul]; exact s.2
 let Tbar : Subgroup Gbar := ((T0.map z4.subtype).map z3.subtype).map z1.subtype
 have zv : card Tbar = 5 ^ e5 := by
   rw [card_congr (equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
     card_congr (equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
     card_congr (equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv,
     zn]
 have zw : Tbar ≤ z1 := by rintro _ ⟨a, _, rfl⟩; exact a.2
 refine ⟨Tbar, e5, zB, zv, zw, fun g hg u hu => ?_⟩
 obtain ⟨_, ⟨_, ⟨uP, huP, rfl⟩, rfl⟩, rfl⟩ := hu
 let gC : z1 := ⟨g, hg⟩
 let uL' : z3 := ⟨gC * uP.1.1 * gC⁻¹, Subgroup.Normal.conj_mem ‹z3.Normal› uP.1.1 uP.1.2 gC⟩
 have z02 : uL' ∈ z4 := by
   change qT uL' ∈ (P5Q : Subgroup (z3 ⧸ TL))
   have ho : orderOf (qT uL') ∣ 5 ^ e5 := by
     apply M3
     rw [← map_pow]
     have zP : uL' ^ (5 ^ e5) = 1 := by
       apply ext
       change (gC * uP.1.1 * gC⁻¹) ^ (5 ^ e5) = 1
       rw [conj_pow]
       have h1 : uP.1.1 ^ (5 ^ e5) = 1 :=
         congrArg (fun v : z4 => v.1.1) ((zo uP).mp huP)
       rw [h1, mul_one, mul_inv_cancel]
     rw [zP, map_one]
   have zO : IsPGroup 5 (zpowers (qT uL')) := by
     obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp ho
     exact IsPGroup.of_card (by rw [card_zpowers, hk])
   obtain ⟨P', zh⟩ := zO.exists_le_sylow
   have zk : P' = P5Q := by
     obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (z3 ⧸ TL) P5Q P'
     rw [← hc, Sylow.smul_eq_of_normal]
   exact zk ▸ zh (mem_zpowers (qT uL'))
 refine ⟨gC * uP.1.1 * gC⁻¹, ⟨uL', ⟨⟨uL', z02⟩, ?_, rfl⟩, rfl⟩, rfl⟩
 change (⟨uL', z02⟩ : z4) ∈ T0
 rw [zo]
 apply ext; apply ext
 change (gC * uP.1.1 * gC⁻¹) ^ (5 ^ e5) = 1
 rw [conj_pow]
 have h1 : uP.1.1 ^ (5 ^ e5) = 1 :=
   congrArg (fun v : z4 => v.1.1) ((zo uP).mp huP)
 rw [h1, mul_one, mul_inv_cancel]
lemma q16 {G : Type*} [Group G] [Finite G]
   (M : Subgroup G) [M.Normal] (zd : IsPGroup 2 M) {y t : G}
   (hoy : orderOf y = 3) (hot : orderOf t = 2) (hyt : Commute y t)
   (zh : M ⊓ centralizer ({y} : Set G) = ⊥)
   (Tbar : Subgroup (G ⧸ M)) {e5 : ℕ} (zR : 0 < e5) (zy : card Tbar = 5 ^ e5)
   (zA : Tbar ≤ centralizer ({mk' M t} : Set (G ⧸ M)))
   (zz : ∀ g ∈ centralizer ({mk' M t} : Set (G ⧸ M)),
     ∀ u ∈ Tbar, g * u * g⁻¹ ∈ Tbar) :
   5 ∣ card (centralizer ({t} : Set G)) := by
 classical
 let q := mk' M
 let z1b := q y
 let z18 := q t
 let z0 := centralizer ({z18} : Set (G ⧸ M))
 have hy3 : y ^ 3 = 1 := hoy ▸ M4 y
 have zk : ¬ 3 ∣ card M := by
   obtain ⟨m, hm⟩ := zd.exists_card_eq; rw [hm]
   intro z9; exact (by decide : ¬ 3 ∣ 2) (prime_three.dvd_of_dvd_pow z9)
 have z0m : orderOf z1b = 3 := by
   have hd := orderOf_map_dvd q y; rw [hoy] at hd
   refine ((dvd_prime prime_three).mp hd).resolve_left fun h1 => ?_
   have hyM : y ∈ M := (eq_one_iff y).mp (orderOf_eq_one_iff.mp h1)
   have hy1 : y = 1 := mem_bot.mp (zh ▸ ⟨hyM, mem_centralizer_singleton_iff.mpr rfl⟩)
   rw [hy1, orderOf_one] at hoy; omega
 have z13 : z1b ∈ z0 := mem_centralizer_singleton_iff.mpr (by
   change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq])
 have z0I : z18 ∈ z0 := mem_centralizer_singleton_iff.mpr rfl
 let M5 : Subgroup G := Tbar.comap q
 let N1 : Subgroup G := M ⊔ zpowers t
 let E : Subgroup G := M5 ⊔ zpowers y ⊔ zpowers t
 have zj : M ≤ M5 := fun m hm => by
   change q m ∈ Tbar; rw [show q m = 1 from (eq_one_iff m).mpr hm]; exact Tbar.one_mem
 have ze : card M5 = card M * 5 ^ e5 := by
   let φ : M5 →* Tbar :=
     { toFun := fun a => ⟨q a.1, a.2⟩, map_one' := ext (map_one q)
       map_mul' := fun a b => ext (map_mul q a.1 b.1) }
   have z0D : Function.Surjective φ := fun b => by
     obtain ⟨g, hg⟩ := M6 M b.1
     refine ⟨⟨g, ?_⟩, ext hg⟩
     change q g ∈ Tbar; rw [show q g = b.1 from hg]; exact b.2
   have z01 : card φ.ker = card M := by
     apply card_congr
     exact
       { toFun := fun a => ⟨a.1.1, (eq_one_iff a.1.1).mp (congrArg val a.2)⟩
         invFun := fun a => ⟨⟨a.1, zj a.2⟩, ext ((eq_one_iff a.1).mpr a.2)⟩
         left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   have h1 := φ.ker.card_mul_index
   rw [z01, index_ker, MonoidHom.range_eq_top.mpr z0D, card_top,
     zy] at h1
   exact h1.symm
 have zc : ∀ e ∈ E, q e ∈ z0 := by
   have hle : E ≤ z0.comap q := sup_le (sup_le (fun a ha => zA ha)
     (zpowers_le.mpr z13)) (zpowers_le.mpr z0I)
   exact fun e he => hle he
 have zf : ∀ e ∈ E, ∀ a ∈ M5, e * a * e⁻¹ ∈ M5 := by
   intro e he a ha
   change q (e * a * e⁻¹) ∈ Tbar
   rw [map_mul, map_mul, map_inv]
   exact zz (q e) (zc e he) (q a) ha
 have zn : ∀ e ∈ E, ∀ a ∈ N1, e * a * e⁻¹ ∈ N1 := by
   intro e he a ha
   have hqa : q a ∈ zpowers z18 := by
     have hle : N1 ≤ (zpowers z18).comap q :=
       sup_le (fun m hm => Subgroup.mem_comap.mpr (by rw [show q m = 1 from (eq_one_iff m).mpr hm]; exact Subgroup.one_mem _))
         (zpowers_le.mpr (mem_zpowers z18))
     exact hle ha
   obtain ⟨i, hi⟩ := hqa
   have z0q : q (e * a * e⁻¹) = z18 ^ i := by
     rw [map_mul, map_mul, map_inv, ← hi]
     have zH : Commute (q e) z18 := mem_centralizer_singleton_iff.mp (zc e he)
     rw [zH.zpow_right i, mul_inv_cancel_right]
   have zQ : (e * a * e⁻¹) * (t ^ i)⁻¹ ∈ M := (eq_one_iff _).mp (by
     change q ((e * a * e⁻¹) * (t ^ i)⁻¹) = 1
     rw [map_mul, map_inv, z0q, map_zpow, mul_inv_cancel])
   have zS : e * a * e⁻¹ = ((e * a * e⁻¹) * (t ^ i)⁻¹) * t ^ i := by group
   rw [zS]
   exact N1.mul_mem (mem_sup_left zQ) (mem_sup_right ⟨i, rfl⟩)
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 obtain ⟨S5_M⟩ := (inferInstance : Nonempty (Sylow 5 M5))
 have zw : card (S5_M : Subgroup M5) = 5 ^ e5 := by
   obtain ⟨k, hk⟩ := S5_M.isPGroup'.exists_card_eq
   have zN : 5 ^ k ∣ card M * 5 ^ e5 := ze ▸ hk ▸ S5_M.1.card_subgroup_dvd_card
   obtain ⟨m2, hm2⟩ := zd.exists_card_eq
   have zO : 5 ^ k ∣ 5 ^ e5 :=
     ((by decide : Coprime 5 2).pow_left k |>.pow_right m2).dvd_of_dvd_mul_left (hm2 ▸ zN)
   have zP : 5 ^ e5 ∣ 5 ^ k :=
     hk ▸ S5_M.pow_dvd_card_of_pow_dvd_card (ze ▸ dvd_mul_left (5 ^ e5) (card M))
   rw [hk]; exact Nat.dvd_antisymm zO zP
 have z5 (S : Sylow 5 M5) (zx : card (S : Subgroup M5) = 5 ^ e5)
     (e : G) (he : e ∈ E) : ∃ m ∈ M, ∀ s ∈ (S : Subgroup M5),
       (m * e) * s.1 * (m * e)⁻¹ ∈ (S : Subgroup M5).map M5.subtype := by
   let z4 : MulAut M5 :=
     { toFun := fun a => ⟨e * a.1 * e⁻¹, zf e he a.1 a.2⟩
       invFun := fun a => ⟨e⁻¹ * a.1 * e, by simpa [inv_inv] using zf e⁻¹ (E.inv_mem he) a.1 a.2⟩
       left_inv := fun a => ext (by change e⁻¹ * (e * a.1 * e⁻¹) * e = a.1; group)
       right_inv := fun a => ext (by change e * (e⁻¹ * a.1 * e) * e⁻¹ = a.1; group)
       map_mul' := fun a b => ext (by change e * (a.1 * b.1) * e⁻¹ = (e * a.1 * e⁻¹) * (e * b.1 * e⁻¹); group) }
   let S' : Sylow 5 M5 := z4 • S
   obtain ⟨a, ha⟩ := MulAction.exists_smul_eq M5 S' S
   have zg : (M.subgroupOf M5) ⊔ (S : Subgroup M5) = ⊤ := by
     apply eq_top_of_card_eq
     have zN : card M ∣ card ((M.subgroupOf M5) ⊔ (S : Subgroup M5) : Subgroup M5) := by
       have h1 : card (M.subgroupOf M5) = card M := by
         apply card_congr
         exact { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, zj u.2⟩, u.2⟩
                 left_inv := fun _ => rfl, right_inv := fun _ => rfl }
       exact h1 ▸ card_dvd_of_le le_sup_left
     have zP : 5 ^ e5 ∣ card ((M.subgroupOf M5) ⊔ (S : Subgroup M5) : Subgroup M5) :=
       zx ▸ card_dvd_of_le le_sup_right
     obtain ⟨m2, hm2⟩ := zd.exists_card_eq
     have zK : (card M).Coprime (5 ^ e5) := by
       rw [hm2]; exact ((by decide : Coprime 2 5).pow_left m2).pow_right e5
     exact Nat.dvd_antisymm (card_subgroup_dvd_card _)
       (ze ▸ zK.mul_dvd_of_dvd_of_dvd zN zP)
   have : (M.subgroupOf M5).Normal := normal_subgroupOf
   obtain ⟨mM, hmM, sS, hsS, hms⟩ := q2i (M.subgroupOf M5) (S : Subgroup M5)
     (zg.symm ▸ mem_top a)
   let m' : M5 := sS⁻¹ * mM * sS
   have hm' : m'.1 ∈ M := by
     have h1 : sS⁻¹ * mM * (sS⁻¹)⁻¹ ∈ M.subgroupOf M5 :=
       Subgroup.Normal.conj_mem ‹(M.subgroupOf M5).Normal› mM hmM sS⁻¹
     rw [inv_inv] at h1
     exact h1
   refine ⟨m'.1, hm', fun s hs => ?_⟩
   have z0f : a * z4 s * a⁻¹ ∈ (S : Subgroup M5) := by
     have h1 : z4 s ∈ (S' : Subgroup M5) := ⟨s, hs, rfl⟩
     have h2 : a * z4 s * a⁻¹ ∈ ((a • S' : Sylow 5 M5) : Set M5) := by
       rw [Sylow.coe_smul]; exact ⟨z4 s, h1, rfl⟩
     rwa [ha] at h2
   have z0g : sS⁻¹ * (a * z4 s * a⁻¹) * sS ∈ (S : Subgroup M5) :=
     S.1.mul_mem (S.1.mul_mem (S.1.inv_mem hsS) z0f) hsS
   refine ⟨sS⁻¹ * (a * z4 s * a⁻¹) * sS, z0g, ?_⟩
   change sS.1⁻¹ * (a.1 * (e * s.1 * e⁻¹) * a.1⁻¹) * sS.1 = (m'.1 * e) * s.1 * (m'.1 * e)⁻¹
   have zF : a.1 = mM.1 * sS.1 := congrArg val hms
   have z05 : m'.1 = sS.1⁻¹ * mM.1 * sS.1 := rfl
   rw [zF, z05]; group
 obtain ⟨m1, hm1, z11⟩ := z5 S5_M zw y (mem_sup_left (mem_sup_right (mem_zpowers y)))
 let y1 : G := m1 * y
 have z0V : y1 ∈ M ⊔ zpowers y :=
   Subgroup.mul_mem _ (mem_sup_left hm1) (mem_sup_right (mem_zpowers y))
 have z0r : q y1 = z1b := by
   dsimp [y1]; rw [map_mul, show q m1 = 1 from (eq_one_iff m1).mpr hm1, one_mul]
 have z7 : 3 ∣ orderOf y1 := by
   have := orderOf_map_dvd q y1; rwa [z0r, z0m] at this
 let y2 : G := y1 ^ (orderOf y1 / 3)
 have z0l : orderOf y2 = 3 := orderOf_pow_orderOf_div (orderOf_pos y1).ne' z7
 have z0W : y2 ∈ M ⊔ zpowers y := Subgroup.pow_mem _ z0V _
 have z0X : ∀ s ∈ (S5_M : Subgroup M5), y2 * s.1 * y2⁻¹ ∈ (S5_M : Subgroup M5).map M5.subtype := by
   have zX (k : ℕ) : ∀ s ∈ (S5_M : Subgroup M5),
       y1 ^ k * s.1 * (y1 ^ k)⁻¹ ∈ (S5_M : Subgroup M5).map M5.subtype := by
     induction k with
     | zero =>
       intro s hs
       rw [pow_zero, inv_one, one_mul, mul_one]
       exact ⟨s, hs, rfl⟩
     | succ k ih =>
       intro s hs
       obtain ⟨s', hs', z0v⟩ := ih s hs
       obtain ⟨s'', z0t, z0u⟩ := z11 s' hs'
       refine ⟨s'', z0t, ?_⟩
       change s''.1 = y1 ^ (k + 1) * s.1 * (y1 ^ (k + 1))⁻¹
       have h1 : s''.1 = y1 * s'.1 * y1⁻¹ := z0u
       have h2 : s'.1 = y1 ^ k * s.1 * (y1 ^ k)⁻¹ := z0v
       rw [h1, h2, pow_succ']; group
   exact zX (orderOf y1 / 3)
 let My : Subgroup G := M ⊔ zpowers y
 have zl : card My = card M * 3 := by
   have zN : card My ∣ card M * 3 := by
     simpa [card_zpowers, hoy] using q0i M (zpowers y)
   have zi : card M ∣ card My := card_dvd_of_le le_sup_left
   have z6 : 3 ∣ card My := by
     have := card_dvd_of_le (le_sup_right : zpowers y ≤ My)
     rwa [card_zpowers, hoy] at this
   exact Nat.dvd_antisymm zN ((prime_three.coprime_iff_not_dvd.mpr zk).symm.mul_dvd_of_dvd_of_dvd zi z6)
 let : Fact (Nat.Prime 3) := ⟨prime_three⟩
 let yMy : My := ⟨y, mem_sup_right (mem_zpowers y)⟩
 let z19 : My := ⟨y2, z0W⟩
 have z0n : IsPGroup 3 (zpowers yMy) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, orderOf_mk, hoy, pow_one])
 have z0o : IsPGroup 3 (zpowers z19) :=
   IsPGroup.of_card (n := 1) (by rw [card_zpowers, orderOf_mk, z0l, pow_one])
 obtain ⟨Py1, zo⟩ := z0n.exists_le_sylow
 obtain ⟨Py2, zr⟩ := z0o.exists_le_sylow
 have zp : card (Py1 : Subgroup My) = 3 := by
   obtain ⟨k, hk⟩ := Py1.isPGroup'.exists_card_eq
   have hd : 3 ^ k ∣ card M * 3 := zl ▸ hk ▸ Py1.1.card_subgroup_dvd_card
   have zT : 3 ≤ 3 ^ k := by
     have := card_le_of_le zo; rwa [card_zpowers, orderOf_mk, hoy, hk] at this
   have zY : k ≠ 0 := by rintro rfl; simp at zT
   have z02 : k < 2 := by
     by_contra! h2
     exact zk (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3)
       ((show 3 * 3 ∣ 3 ^ k by rw [← pow_two]; exact pow_dvd_pow 3 h2).trans hd))
   rw [hk, show k = 1 by omega, pow_one]
 have zq : (Py1 : Subgroup My) = zpowers yMy :=
   (eq_of_le_of_card_ge zo (by rw [card_zpowers, orderOf_mk, hoy, zp])).symm
 obtain ⟨h0, zV⟩ := MulAction.exists_smul_eq My Py2 Py1
 obtain ⟨m0_raw, z07, w0, hw0, z0i⟩ := q2i M (zpowers y) h0.2
 obtain ⟨j0, rfl⟩ := hw0
 let m0 : G := (y ^ j0)⁻¹ * m0_raw * y ^ j0
 have hm0 : m0 ∈ M := by
   simpa [m0, inv_inv] using Subgroup.Normal.conj_mem ‹M.Normal› m0_raw z07 (y ^ j0)⁻¹
 have z08 : m0 * y2 * m0⁻¹ ∈ zpowers y := by
   have zW : h0 * z19 * h0⁻¹ ∈ zpowers yMy := by
     rw [← zq]
     have z0e : h0 * z19 * h0⁻¹ ∈ ((h0 • Py2 : Sylow 3 My) : Set My) := by
       rw [Sylow.coe_smul]; exact ⟨z19, zr (mem_zpowers z19), rfl⟩
     rwa [zV] at z0e
   obtain ⟨i, hi⟩ := zW
   have z0O : h0.1 * y2 * h0.1⁻¹ = y ^ i := (congrArg val hi).symm
   have zS : m0 * y2 * m0⁻¹ = (y ^ j0)⁻¹ * (h0.1 * y2 * h0.1⁻¹) * y ^ j0 := by
     dsimp [m0]; rw [z0i]; group
   rw [zS, z0O]
   have : (y ^ j0)⁻¹ * y ^ i * y ^ j0 = y ^ i := by rw [← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
   rw [this]; exact ⟨i, rfl⟩
 have z09 : zpowers (m0 * y2 * m0⁻¹) = zpowers y := by
   apply eq_of_le_of_card_ge (zpowers_le.mpr z08)
   rw [card_zpowers, card_zpowers, hoy,
     show orderOf (m0 * y2 * m0⁻¹) = orderOf y2 from (MulAut.conj m0).orderOf_eq y2, z0l]
 let z17 : M5 := ⟨m0, zj hm0⟩
 let z1 : Sylow 5 M5 := z17 • S5_M
 have zs : card (z1 : Subgroup M5) = 5 ^ e5 := by
   rw [← zw]
   apply card_congr
   exact ((MulAut.conj z17).toEquiv.subtypeEquiv (fun x => by
     change x ∈ (S5_M : Subgroup M5) ↔ z17 * x * z17⁻¹ ∈ (z1 : Subgroup M5)
     constructor
     · intro hx'; change z17 * x * z17⁻¹ ∈ ((z17 • S5_M : Sylow 5 M5) : Set M5)
       rw [Sylow.coe_smul]; exact ⟨x, hx', rfl⟩
     · intro hx'; change z17 * x * z17⁻¹ ∈ ((z17 • S5_M : Sylow 5 M5) : Set M5) at hx'
       rw [Sylow.coe_smul] at hx'; rcases hx' with ⟨u, hu, z0N⟩
       have : u = x := (MulAut.conj z17).injective z0N
       rwa [← this])).symm
 let z2 : Subgroup G := (z1 : Subgroup M5).map M5.subtype
 have zt : card z2 = 5 ^ e5 := by
   rw [card_congr (equivMapOfInjective _ _ Subtype.val_injective).symm.toEquiv, zs]
 have zv : z2 ≤ M5 := by rintro _ ⟨s, _, rfl⟩; exact s.2
 have z12 : ∀ s ∈ z2, y * s * y⁻¹ ∈ z2 := by
   have zU : ∀ s ∈ z2, (m0 * y2 * m0⁻¹) * s * (m0 * y2 * m0⁻¹)⁻¹ ∈ z2 := by
     rintro _ ⟨s', hs', rfl⟩
     change s' ∈ ((z17 • S5_M : Sylow 5 M5) : Set M5) at hs'
     rw [Sylow.coe_smul] at hs'
     obtain ⟨s0, hs0, rfl⟩ := hs'
     obtain ⟨s1, hs1, z0z⟩ := z0X s0 hs0
     refine ⟨z17 * s1 * z17⁻¹, ?_, ?_⟩
     · change z17 * s1 * z17⁻¹ ∈ ((z17 • S5_M : Sylow 5 M5) : Set M5)
       rw [Sylow.coe_smul]; exact ⟨s1, hs1, rfl⟩
     · change m0 * s1.1 * m0⁻¹ = (m0 * y2 * m0⁻¹) * (m0 * s0.1 * m0⁻¹) * (m0 * y2 * m0⁻¹)⁻¹
       have z0y : s1.1 = y2 * s0.1 * y2⁻¹ := z0z
       rw [z0y]; group
   have z10 : y ∈ zpowers (m0 * y2 * m0⁻¹) := z09.symm ▸ mem_zpowers y
   obtain ⟨i, hi⟩ := z10
   let w := m0 * y2 * m0⁻¹
   have z0Q : ∀ s ∈ z2, w⁻¹ * s * w ∈ z2 := by
     intro s hs
     have za : w ^ 3 = 1 := by
       have : orderOf w = 3 := ((MulAut.conj m0).orderOf_eq y2).trans z0l
       exact this ▸ M4 w
     have hwi : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using za)
     rw [hwi, show w ^ 2 = w * w by rw [pow_two]]
     have h1 := zU s hs
     have h2 := zU (w * s * w⁻¹) h1
     have zS : (w * w) * s * (w * w)⁻¹ = w * (w * s * w⁻¹) * w⁻¹ := by group
     have z0S : (w * w)⁻¹ = w := by rw [← pow_two, ← hwi, inv_inv]
     rw [z0S] at zS
     rwa [← zS] at h2
   have z16 (k : ℤ) : ∀ s ∈ z2, w ^ k * s * (w ^ k)⁻¹ ∈ z2 := by
     induction k using Int.induction_on with
     | zero => intro s hs; simpa using hs
     | succ n ih =>
       intro s hs
       have h1 := zU _ (ih s hs)
       have zS : w ^ (n + 1 : ℤ) * s * (w ^ (n + 1 : ℤ))⁻¹ = w * (w ^ (n : ℤ) * s * (w ^ (n : ℤ))⁻¹) * w⁻¹ := by
         rw [zpow_add_one]; group
       rwa [← zS] at h1
     | pred n ih =>
       intro s hs
       have h1 := z0Q _ (ih s hs)
       have zS : w ^ (-(n : ℤ) - 1) * s * (w ^ (-(n : ℤ) - 1))⁻¹ =
           w⁻¹ * (w ^ (-(n : ℤ)) * s * (w ^ (-(n : ℤ)))⁻¹) * w := by
         rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; group
       rwa [← zS] at h1
   intro s hs; rw [← hi]; exact z16 i s hs
 obtain ⟨m2, hm2, z0G⟩ := z5 z1 zs t (mem_sup_right (mem_zpowers t))
 let t' : G := m2 * t
 have z0E : t' ∈ N1 := N1.mul_mem (mem_sup_left hm2) (mem_sup_right (mem_zpowers t))
 have z0H : q t' = z18 := by
   dsimp [t']; rw [map_mul, show q m2 = 1 from (eq_one_iff m2).mpr hm2, one_mul]
 have z0F : ∀ s ∈ z2, t' * s = s * t' := by
   intro s hs
   have zm : IsPGroup 2 N1 := q1l zd
     (IsPGroup.of_card (n := 1) (by rw [card_zpowers, hot, pow_one]))
   have zI : t' * s * t'⁻¹ * s⁻¹ ∈ N1 ⊓ z2 := by
     refine ⟨?_, ?_⟩
     · have hsE : s ∈ E := mem_sup_left (mem_sup_left (zv hs))
       have h1 : s * t'⁻¹ * s⁻¹ ∈ N1 := zn s hsE t'⁻¹ (N1.inv_mem z0E)
       have zS : t' * s * t'⁻¹ * s⁻¹ = t' * (s * t'⁻¹ * s⁻¹) := by group
       rw [zS]; exact N1.mul_mem z0E h1
     · obtain ⟨sM, hsM, rfl⟩ := hs
       exact z2.mul_mem (z0G sM hsM) (z2.inv_mem ⟨sM, hsM, rfl⟩)
   have zb : IsPGroup 5 z2 := z1.isPGroup'.map M5.subtype
   have zG : N1 ⊓ z2 = ⊥ := by
     apply eq_bot_iff.mpr
     intro a ⟨zD, zE⟩
     obtain ⟨k1, zZ⟩ := q1j zm ⟨a, zD⟩
     obtain ⟨k2, hk2⟩ := q1j zb ⟨a, zE⟩
     rw [orderOf_mk] at zZ hk2
     have zJ : (2 ^ k1).Coprime (5 ^ k2) := ((by decide : Coprime 2 5).pow_left k1).pow_right k2
     have h1 : orderOf a = 1 := by
       have : orderOf a = Nat.gcd (2 ^ k1) (5 ^ k2) := by rw [← zZ, ← hk2, Nat.gcd_self]
       exact this.trans zJ
     exact orderOf_eq_one_iff.mp h1
   rw [zG] at zI
   have h1 : t' * s * t'⁻¹ * s⁻¹ = 1 := zI
   calc t' * s = (t' * s * t'⁻¹ * s⁻¹) * (s * t') := by group
     _ = s * t' := by rw [h1, one_mul]
 let X : Set G := {u | u ∈ N1 ∧ q u = z18 ∧ ∀ s ∈ z2, u * s = s * u}
 have : Fintype X := Fintype.ofFinite X
 let CM : Subgroup M :=
   { carrier := {m | ∀ s ∈ z2, m.1 * s = s * m.1}
     one_mem' := fun s _ => by simp
     mul_mem' := fun {a b} ha hb s hs => by
       change (a.1 * b.1) * s = s * (a.1 * b.1)
       rw [mul_assoc, hb s hs, ← mul_assoc, ha s hs, mul_assoc]
     inv_mem' := fun {a} ha s hs => by
       change a.1⁻¹ * s = s * a.1⁻¹
       calc a.1⁻¹ * s = a.1⁻¹ * (s * a.1) * a.1⁻¹ := by group
         _ = a.1⁻¹ * (a.1 * s) * a.1⁻¹ := by rw [ha s hs]
         _ = s * a.1⁻¹ := by group }
 have zC : card X = card CM := by
   apply card_congr
   exact
     { toFun := fun u => ⟨⟨u.1 * t'⁻¹, (eq_one_iff _).mp (by
         change q (u.1 * t'⁻¹) = 1; rw [map_mul, map_inv, u.2.2.1, z0H, mul_inv_cancel])⟩,
         fun s hs => by
           change (u.1 * t'⁻¹) * s = s * (u.1 * t'⁻¹)
           have hts : t'⁻¹ * s = s * t'⁻¹ := by
             calc t'⁻¹ * s = t'⁻¹ * (s * t') * t'⁻¹ := by group
               _ = t'⁻¹ * (t' * s) * t'⁻¹ := by rw [z0F s hs]
               _ = s * t'⁻¹ := by group
           rw [mul_assoc, hts, ← mul_assoc, u.2.2.2 s hs, mul_assoc]⟩
       invFun := fun m => ⟨m.1.1 * t', N1.mul_mem (mem_sup_left m.1.2) z0E,
         by rw [map_mul, show q m.1.1 = 1 from (eq_one_iff m.1.1).mpr m.1.2, one_mul, z0H],
         fun s hs => by rw [mul_assoc, z0F s hs, ← mul_assoc, m.2 s hs, mul_assoc]⟩
       left_inv := fun u => ext (by group)
       right_inv := fun m => ext (ext (by group)) }
 have zB : ¬ 3 ∣ Fintype.card X := by
   rw [← card_eq_fintype_card, zC]
   obtain ⟨k, hk⟩ := (zd.to_subgroup CM).exists_card_eq; rw [hk]
   intro z8; exact (by decide : ¬ 3 ∣ 2) (prime_three.dvd_of_dvd_pow z8)
 let z3 (u : X) : X := ⟨y * u.1 * y⁻¹,
   zn y (mem_sup_left (mem_sup_right (mem_zpowers y))) u.1 u.2.1,
   by rw [map_mul, map_mul, map_inv, u.2.2.1, show q y * z18 = z18 * q y by
       change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq], mul_inv_cancel_right],
   fun s hs => by
     have hs' : y⁻¹ * s * y ∈ z2 := by
       have hyi : y⁻¹ = y ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hy3)
       rw [hyi, show y ^ 2 = y * y by rw [pow_two]]
       have h1 := z12 s hs
       have h2 := z12 (y * s * y⁻¹) h1
       have zS : (y * y) * s * (y * y)⁻¹ = y * (y * s * y⁻¹) * y⁻¹ := by group
       have h3 : (y * y)⁻¹ = y := by rw [← pow_two, ← hyi, inv_inv]
       rw [h3] at zS; rwa [← zS] at h2
     have zH := u.2.2.2 (y⁻¹ * s * y) hs'
     calc (y * u.1 * y⁻¹) * s = y * (u.1 * (y⁻¹ * s * y)) * y⁻¹ := by group
       _ = y * ((y⁻¹ * s * y) * u.1) * y⁻¹ := by rw [zH]
       _ = s * (y * u.1 * y⁻¹) := by group⟩
 let σ : Equiv.Perm X :=
   { toFun := z3, invFun := fun u => z3 (z3 u)
     left_inv := fun u => ext (by
       change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
       have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
         rw [pow_succ, pow_two]; group
       rw [h1, hy3]; group)
     right_inv := fun u => ext (by
       change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
       have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
         rw [pow_succ, pow_two]; group
       rw [h1, hy3]; group) }
 have hσ3 : σ ^ 3 ^ 1 = 1 := by
   ext u
   change y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = u.1
   have h1 : y * (y * (y * u.1 * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * u.1 * (y ^ 3)⁻¹ := by
     rw [pow_succ, pow_two]; group
   rw [h1, hy3]; group
 obtain ⟨u0, hu0⟩ := Equiv.Perm.exists_fixed_point_of_prime zB hσ3
 have z0M : y * u0.1 * y⁻¹ = u0.1 := congrArg val hu0
 have z0d : u0.1 * t⁻¹ ∈ M ⊓ centralizer ({y} : Set G) := by
   refine ⟨(eq_one_iff _).mp (by
     change q (u0.1 * t⁻¹) = 1; rw [map_mul, map_inv, u0.2.2.1, mul_inv_cancel]),
     mem_centralizer_singleton_iff.mpr ?_⟩
   have zM : u0.1 * y = y * u0.1 := (M2.mp z0M).symm
   have zL : t⁻¹ * y = y * t⁻¹ := by
     calc t⁻¹ * y = t⁻¹ * (y * t) * t⁻¹ := by group
       _ = t⁻¹ * (t * y) * t⁻¹ := by rw [hyt.eq]
       _ = y * t⁻¹ := by group
   rw [mul_assoc, zL, ← mul_assoc, zM, mul_assoc]
 rw [zh] at z0d
 have z0L : u0.1 = t := mul_inv_eq_one.mp z0d
 have zu : z2 ≤ centralizer ({t} : Set G) := fun s hs =>
   mem_centralizer_singleton_iff.mpr (z0L ▸ u0.2.2.2 s hs).symm
 exact (dvd_pow_self 5 zR.ne').trans (zt ▸ card_dvd_of_le zu)
lemma q0W {H : Type*} [Group H] [Finite H]
   (R : Subgroup H) [R.Normal] (z3 : IsPGroup 2 R)
   {tH yH : H} (zR : orderOf tH = 2) (zS : orderOf yH = 3)
   (z00 : tH ∈ center H) (zZ : tH ∈ R)
   (z2 : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ zpowers tH)
   (zQ : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
     Commute e1 (yH * e1 * yH⁻¹) →
     e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False)
   (W : Subgroup R) (za : (⟨tH, zZ⟩ : R) ∈ W) (z9 : 2 < card W)
   (zb : ∀ w ∈ W, (⟨yH * w.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› w.1 w.2 yH⟩ : R) ∈ W) :
   ∃ a ∈ W, a.1 ^ 2 = tH ∧
     let b : H := yH * a.1 * yH⁻¹
     let c : H := yH ^ 2 * a.1 * (yH ^ 2)⁻¹
     a.1 * b * a.1⁻¹ * b⁻¹ = tH ∧ (a.1 * b = c ∨ a.1 * b = c * tH) ∧
     (a.1 * b * c = 1 ∨ a.1 * b * c = tH) ∧
     (∀ w ∈ W, w.1 * a.1 * w.1⁻¹ = a.1 ∨ w.1 * a.1 * w.1⁻¹ = a.1 * tH) ∧
     (∀ w ∈ W, w.1 * b * w.1⁻¹ = b ∨ w.1 * b * w.1⁻¹ = b * tH) := by
 classical
 have zY : tH ^ 2 = 1 := zR ▸ M4 tH
 have hy3 : yH ^ 3 = 1 := zS ▸ M4 yH
 let TW : Subgroup W := zpowers ⟨⟨tH, zZ⟩, za⟩
 have z4 : TW ≤ center W := zpowers_le.mpr (by
   apply mem_center_iff.mpr; intro w
   exact ext (ext (mem_center_iff.mp z00 w.1.1)))
 have z6 : TW.Normal := ⟨fun a ha w => by
   have := mem_center_iff.mp (z4 ha) w; rwa [this, mul_inv_cancel_right]⟩
 have z5 : card TW = 2 := by
   rw [card_zpowers, orderOf_mk, orderOf_mk, zR]
 let z0 := W ⧸ TW
 let qW := mk' TW
 have : Nontrivial z0 := Finite.one_lt_card_iff_nontrivial.mp (by
   change 1 < card (W ⧸ TW)
   have h1 := M5 TW
   rw [z5] at h1; omega)
 have z8 : IsPGroup 2 W := z3.to_subgroup W
 have zc : IsPGroup 2 z0 := z8.to_quotient TW
 have zd : Nontrivial (center z0) := zc.center_nontrivial
 have z1 : 2 ∣ card (center z0) :=
   (zc.to_subgroup (center z0)).card_eq_or_dvd.resolve_left
     (fun h1 => (not_nontrivial_iff_subsingleton.mpr (card_eq_one_iff_unique.mp h1).1) zd)
 obtain ⟨abar0, zs⟩ := exists_prime_orderOf_dvd_card' (G := center z0) 2 z1
 obtain ⟨a, zj⟩ := M6 TW abar0.1
 have zi : a ∉ TW := by
   intro zf
   have h1 : abar0.1 = 1 := zj ▸ (eq_one_iff a).mpr zf
   have h2 : abar0 = 1 := ext h1
   rw [h2, orderOf_one] at zs; omega
 have zk : a ^ 2 ∈ TW := (eq_one_iff _).mp (by
   change qW (a ^ 2) = 1
   rw [map_pow, zj]
   exact congrArg val (zs ▸ M4 abar0))
 let bW : W := ⟨⟨yH * a.1.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 yH⟩, zb a.1 a.2⟩
 let cW : W := ⟨⟨yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› a.1.1 a.1.2 (yH ^ 2)⟩, by
   have h1 := zb bW.1 bW.2
   have zL : yH * (yH * a.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹ := by
     rw [pow_two]; group
   convert h1 using 1; exact ext zL.symm⟩
 have zg : ∀ w : W, w * a * w⁻¹ * a⁻¹ ∈ TW := fun w => (eq_one_iff _).mp (by
   change qW (w * a * w⁻¹ * a⁻¹) = 1
   rw [map_mul, map_mul, map_mul, map_inv, map_inv, zj,
     mem_center_iff.mp abar0.2 (qW w)]; group)
 have zx : ∀ w : W, w * bW * w⁻¹ * bW⁻¹ ∈ TW := fun w => by
   let w0 : W := ⟨⟨yH⁻¹ * w.1.1 * yH, by
     simpa [inv_inv] using Subgroup.Normal.conj_mem ‹R.Normal› w.1.1 w.1.2 yH⁻¹⟩, by
     have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_succ'] using hy3)
     have h1 := zb w.1 w.2
     have h2 := zb _ h1
     have zL : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH⁻¹ * w.1.1 * yH := by
       have h3 : yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹ = yH ^ 2 * w.1.1 * (yH ^ 2)⁻¹ := by rw [pow_two]; group
       rw [h3, ← hyi, inv_inv]
     convert h2 using 1; exact ext zL.symm⟩
   obtain ⟨i, hi⟩ := zg w0
   refine ⟨i, ?_⟩
   apply ext; apply ext
   have z03 := congrArg (fun u : W => yH * u.1.1 * yH⁻¹) hi
   have z01 : yH * tH ^ i * yH⁻¹ = tH ^ i := by
     rw [(show Commute yH tH from mem_center_iff.mp z00 yH).zpow_right i, mul_inv_cancel_right]
   have z04 : yH * (w0.1.1 * a.1.1 * w0.1.1⁻¹ * a.1.1⁻¹) * yH⁻¹ =
       w.1.1 * bW.1.1 * w.1.1⁻¹ * bW.1.1⁻¹ := by dsimp [w0, bW]; group
   simpa [z01, z04] using z03
 have zN : ∀ w : W, yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ ∈ zpowers tH → w ∈ TW := by
   intro w hw
   obtain ⟨i, hi⟩ := hw
   let z := tH ^ i
   have zO : tH ^ i = yH * w.1.1 * yH⁻¹ * w.1.1⁻¹ := hi
   have z05 : yH * w.1.1 * yH⁻¹ = z * w.1.1 := by dsimp [z]; rw [zO]; group
   have z0j : Commute yH z := (show Commute yH tH from mem_center_iff.mp z00 yH).zpow_right i
   have hz3 : z ^ 3 = 1 := by
     have zV (u : H) (hu : yH * u * yH⁻¹ = z * u) : yH * (z * u) * yH⁻¹ = z * (z * u) := by
       calc yH * (z * u) * yH⁻¹ = (yH * z * yH⁻¹) * (yH * u * yH⁻¹) := by group
         _ = z * (z * u) := by rw [z0j.eq, mul_inv_cancel_right, hu]
     have h1 : w.1.1 = z ^ 3 * w.1.1 := by
       calc w.1.1 = yH ^ 3 * w.1.1 * (yH ^ 3)⁻¹ := by rw [hy3]; group
         _ = yH * (yH * (yH * w.1.1 * yH⁻¹) * yH⁻¹) * yH⁻¹ := by rw [pow_succ, pow_two]; group
         _ = yH * (yH * (z * w.1.1) * yH⁻¹) * yH⁻¹ := by rw [z05]
         _ = yH * (z * (z * w.1.1)) * yH⁻¹ := by rw [zV w.1.1 z05]
         _ = (yH * z * yH⁻¹) * (yH * (z * w.1.1) * yH⁻¹) := by group
         _ = z * (z * (z * w.1.1)) := by rw [z0j.eq, mul_inv_cancel_right, zV w.1.1 z05]
         _ = z ^ 3 * w.1.1 := by rw [pow_succ, pow_two]; group
     exact mul_right_cancel (b := w.1.1) (by simpa using h1.symm)
   have hz2 : z ^ 2 = 1 := by
     dsimp [z]; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zY, one_zpow]
   have hz1 : z = 1 := by calc z = z ^ 3 * (z ^ 2)⁻¹ := by group
     _ = 1 := by rw [hz3, hz2]; group
   have zM : yH * w.1.1 * yH⁻¹ = w.1.1 := by rw [z05, hz1, one_mul]
   obtain ⟨j, hj⟩ := z2 w.1.1 w.1.2 zM
   exact ⟨j, ext (ext hj)⟩
 have zt : a * bW * cW ∈ TW := by
   apply zN (a * bW * cW)
   have h1 : yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ = bW.1.1 * cW.1.1 * a.1.1 := by
     have hyc : yH * cW.1.1 * yH⁻¹ = a.1.1 := by
       dsimp [cW]
       have h3 : yH * (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a.1.1 * (yH ^ 3)⁻¹ := by
         rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
       rw [h3, hy3]; group
     have hyb : yH * bW.1.1 * yH⁻¹ = cW.1.1 := by dsimp [bW, cW]; rw [pow_two]; group
     calc yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹
         = (yH * a.1.1 * yH⁻¹) * (yH * bW.1.1 * yH⁻¹) * (yH * cW.1.1 * yH⁻¹) := by group
       _ = bW.1.1 * cW.1.1 * a.1.1 := by rw [hyb, hyc]
   obtain ⟨i, hi⟩ := zg (bW * cW)
   refine ⟨i, ?_⟩
   have z03 : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ = tH ^ i := by
     have h0 := congrArg (fun u : W => u.1.1) hi
     have zL : bW.1.1 * cW.1.1 * a.1.1 * (a.1.1 * bW.1.1 * cW.1.1)⁻¹ =
         (bW.1.1 * cW.1.1) * a.1.1 * (bW.1.1 * cW.1.1)⁻¹ * a.1.1⁻¹ := by group
     rw [zL]; exact h0.symm
   change tH ^ i = yH * (a.1.1 * bW.1.1 * cW.1.1) * yH⁻¹ * (a.1.1 * bW.1.1 * cW.1.1)⁻¹
   rw [h1]; exact z03.symm
 have zP (z : H) (hz : z ∈ zpowers tH) : z = 1 ∨ z = tH :=
   eq_one_or_eq_of_mem_of_card_eq_two (by rw [card_zpowers, zR]) (mem_zpowers tH)
     (fun h1 => by rw [h1, orderOf_one] at zR; omega) hz
 have z7 (w : W) (hw : w ∈ TW) : w.1.1 = 1 ∨ w.1.1 = tH := by
   obtain ⟨i, hi⟩ := hw
   exact zP w.1.1 ⟨i, congrArg (fun u : W => u.1.1) hi⟩
 have zu : a.1.1 * bW.1.1 * cW.1.1 = 1 ∨ a.1.1 * bW.1.1 * cW.1.1 = tH := z7 _ zt
 have zl : a.1.1 ^ 2 = 1 ∨ a.1.1 ^ 2 = tH := z7 _ zk
 have zm : a.1.1 ^ 2 = tH := by
   rcases zl with ze | zv
   · exfalso
     have zw : bW.1.1 ^ 2 = 1 := by dsimp [bW]; rw [conj_pow, ze, mul_one, mul_inv_cancel]
     have zz : cW.1.1 ^ 2 = 1 := by dsimp [cW]; rw [conj_pow, ze, mul_one, mul_inv_cancel]
     have z02 : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using zY)
     have zB : cW.1.1⁻¹ = cW.1.1 := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using zz)
     have zr : (a.1.1 * bW.1.1) ^ 2 = 1 := by
       rcases zu with h1 | ht
       · have zn : a.1.1 * bW.1.1 = cW.1.1 := by
           calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
             _ = cW.1.1 := by rw [h1, one_mul, zB]
         rw [zn, zz]
       · have zn : a.1.1 * bW.1.1 = cW.1.1 * tH := by
           have zD : Commute tH cW.1.1 := (mem_center_iff.mp z00 cW.1.1).symm
           calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
             _ = tH * cW.1.1 := by rw [ht, zB]
             _ = cW.1.1 * tH := zD.eq
         rw [zn, (show Commute cW.1.1 tH from mem_center_iff.mp z00 cW.1.1).mul_pow,
           zz, zY, one_mul]
     have zo : Commute a.1.1 bW.1.1 := by
       have h1 : a.1.1 * bW.1.1 = (a.1.1 * bW.1.1)⁻¹ :=
         (inv_eq_of_mul_eq_one_left (by simpa [pow_two] using zr)).symm
       rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by simpa [pow_two] using zw),
         inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ze)] at h1
       exact h1
     rcases zu with h1 | ht
     · have zh : a.1.1 ≠ 1 := fun h0 => zi (by
         have : a = 1 := ext (ext h0); rw [this]; exact TW.one_mem)
       exact zQ a.1.1 zh ze zo h1
     · let e1 := a.1.1 * tH
       have zI : e1 ≠ 1 := fun h0 => zi (by
         have : a.1.1 = tH := (mul_eq_one_iff_eq_inv.mp h0).trans z02
         exact ⟨1, ext (ext (by simpa using this.symm))⟩)
       have zE : Commute a.1.1 tH := mem_center_iff.mp z00 a.1.1
       have zK : e1 ^ 2 = 1 := by
         dsimp [e1]; rw [zE.mul_pow, ze, zY, one_mul]
       have z0d : yH * e1 * yH⁻¹ = bW.1.1 * tH := by
         dsimp [e1, bW]
         have z0f : yH * tH * yH⁻¹ = tH := M2.mpr (mem_center_iff.mp z00 yH)
         calc yH * (a.1.1 * tH) * yH⁻¹ = (yH * a.1.1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
           _ = bW.1.1 * tH := by rw [z0f]
       have z08 : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = cW.1.1 * tH := by
         dsimp [e1, cW]
         have z09 : yH ^ 2 * tH * (yH ^ 2)⁻¹ = tH :=
           M2.mpr (mem_center_iff.mp z00 (yH ^ 2))
         calc yH ^ 2 * (a.1.1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * a.1.1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
           _ = cW.1.1 * tH := by rw [z09]
       have zH : Commute e1 (yH * e1 * yH⁻¹) := by
         rw [z0d]
         have zF : Commute bW.1.1 tH := mem_center_iff.mp z00 bW.1.1
         change (a.1.1 * tH) * (bW.1.1 * tH) = (bW.1.1 * tH) * (a.1.1 * tH)
         calc a.1.1 * tH * (bW.1.1 * tH) = a.1.1 * (tH * bW.1.1) * tH := by group
           _ = a.1.1 * (bW.1.1 * tH) * tH := by rw [zF.eq.symm]
           _ = (a.1.1 * bW.1.1) * (tH * tH) := by group
           _ = (bW.1.1 * a.1.1) * (tH * tH) := by rw [zo.eq]
           _ = bW.1.1 * (a.1.1 * tH) * tH := by group
           _ = bW.1.1 * (tH * a.1.1) * tH := by rw [zE.eq]
           _ = (bW.1.1 * tH) * (a.1.1 * tH) := by group
       have zJ : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 := by
         rw [z0d, z08]
         have zF : Commute bW.1.1 tH := mem_center_iff.mp z00 bW.1.1
         calc (a.1.1 * tH) * (bW.1.1 * tH) * (cW.1.1 * tH)
             = a.1.1 * (tH * bW.1.1) * tH * (cW.1.1 * tH) := by group
           _ = a.1.1 * (bW.1.1 * tH) * tH * (cW.1.1 * tH) := by rw [zF.eq.symm]
           _ = a.1.1 * bW.1.1 * tH ^ 2 * (cW.1.1 * tH) := by rw [pow_two]; group
           _ = a.1.1 * bW.1.1 * cW.1.1 * tH := by rw [zY]; group
           _ = tH * tH := by rw [ht]
           _ = 1 := by rw [← pow_two, zY]
       exact zQ e1 zI zK zH zJ
   · exact zv
 have zy : bW.1.1 ^ 2 = tH := by
   dsimp [bW]; rw [conj_pow, zm, M2.mpr (mem_center_iff.mp z00 yH)]
 have zA : cW.1.1 ^ 2 = tH := by
   dsimp [cW]; rw [conj_pow, zm, M2.mpr (mem_center_iff.mp z00 (yH ^ 2))]
 have zq : a.1.1 * bW.1.1 = cW.1.1 ∨ a.1.1 * bW.1.1 = cW.1.1 * tH := by
   have zG : Commute cW.1.1 tH := mem_center_iff.mp z00 cW.1.1
   have zB : cW.1.1⁻¹ = cW.1.1 * tH := by
     apply mul_left_cancel (a := cW.1.1)
     rw [mul_inv_cancel, ← mul_assoc, ← pow_two, zA, ← pow_two, zY]
   rcases zu with h1 | ht
   · right
     calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
       _ = cW.1.1 * tH := by rw [h1, one_mul, zB]
   · left
     calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * cW.1.1) * cW.1.1⁻¹ := by group
       _ = tH * (cW.1.1 * tH) := by rw [ht, zB]
       _ = cW.1.1 * (tH * tH) := by rw [← mul_assoc, zG.eq.symm, mul_assoc]
       _ = cW.1.1 := by rw [← pow_two, zY, mul_one]
 have zp : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = tH := by
   rcases z7 _ (zx a) with h1 | ht
   · exfalso
     have zC : Commute a.1.1 bW.1.1 := by
       have h0 : a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹ = 1 := h1
       calc a.1.1 * bW.1.1 = (a.1.1 * bW.1.1 * a.1.1⁻¹ * bW.1.1⁻¹) * (bW.1.1 * a.1.1) := by group
         _ = bW.1.1 * a.1.1 := by rw [h0, one_mul]
     have zT : (a.1.1 * bW.1.1) ^ 2 = 1 := by
       rw [zC.mul_pow, zm, zy, ← pow_two, zY]
     have zU : (a.1.1 * bW.1.1) ^ 2 = tH := by
       rcases zq with h | h
       · rw [h, zA]
       · rw [h, (show Commute cW.1.1 tH from mem_center_iff.mp z00 cW.1.1).mul_pow,
           zA, zY, mul_one]
     have zX : tH = 1 := zU.symm.trans zT
     rw [zX, orderOf_one] at zR; omega
   · exact ht
 have hwa : ∀ w ∈ W, w.1 * a.1.1 * w.1⁻¹ = a.1.1 ∨ w.1 * a.1.1 * w.1⁻¹ = a.1.1 * tH := by
   intro w hw
   rcases z7 _ (zg ⟨w, hw⟩) with h1 | ht
   · left; exact mul_inv_eq_one.mp h1
   · right
     have zE : Commute a.1.1 tH := mem_center_iff.mp z00 a.1.1
     have zW : w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹ = tH := ht
     calc w.1 * a.1.1 * w.1⁻¹ = (w.1 * a.1.1 * w.1⁻¹ * a.1.1⁻¹) * a.1.1 := by group
       _ = tH * a.1.1 := by rw [zW]
       _ = a.1.1 * tH := zE.eq.symm
 have hwb : ∀ w ∈ W, w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 ∨ w.1 * bW.1.1 * w.1⁻¹ = bW.1.1 * tH := by
   intro w hw
   rcases z7 _ (zx ⟨w, hw⟩) with h1 | ht
   · left; exact mul_inv_eq_one.mp h1
   · right
     have zF : Commute bW.1.1 tH := mem_center_iff.mp z00 bW.1.1
     have zW : w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹ = tH := ht
     calc w.1 * bW.1.1 * w.1⁻¹ = (w.1 * bW.1.1 * w.1⁻¹ * bW.1.1⁻¹) * bW.1.1 := by group
       _ = tH * bW.1.1 := by rw [zW]
       _ = bW.1.1 * tH := zF.eq.symm
 exact ⟨a.1, a.2, zm, zp, zq, zu, hwa, hwb⟩
lemma q12 {H : Type*} [Group H] [Fintype H]
   (hrH : q01 H) (R : Subgroup H) [R.Normal] (za : IsPGroup 2 R)
   {tH yH a : H} (z0z : orderOf tH = 2) (z0A : orderOf yH = 3)
   (z0P : tH ∈ center H) (z6 : card (H ⧸ R) ∣ 6)
   (_h3H : 3 ∣ card H) (ze : ¬ 3 ∣ card R)
   (zh : a ∈ R) (zk : a ^ 2 = tH)
   (zl : a * (yH * a * yH⁻¹) * a⁻¹ * (yH * a * yH⁻¹)⁻¹ = tH)
   (zm : a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ ∨
     a * (yH * a * yH⁻¹) = yH ^ 2 * a * (yH ^ 2)⁻¹ * tH)
   (zd : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
     r = yH * a * yH⁻¹ ∨ r = yH * a * yH⁻¹ * tH ∨
     r = a * (yH * a * yH⁻¹) ∨ r = a * (yH * a * yH⁻¹) * tH)
   (zc : card R = 8) : False := by
 classical
 let b : H := yH * a * yH⁻¹
 let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
 let c' : H := a * b
 have ht2 : tH ^ 2 = 1 := z0z ▸ M4 tH
 have z0Q : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at z0z; omega
 have z0R : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
 have hy3 : yH ^ 3 = 1 := z0A ▸ M4 yH
 have zO (u : H) : Commute u tH := mem_center_iff.mp z0P u
 have zr : b ^ 2 = tH := by
   dsimp [b]; rw [conj_pow, zk, M2.mpr (zO yH)]
 have zF : c ^ 2 = tH := by
   dsimp [c]; rw [conj_pow, zk, M2.mpr (zO (yH ^ 2))]
 have zx : c' ^ 2 = tH := by
   rcases zm with h | h
   · change (a * b) ^ 2 = tH; rw [h, zF]
   · change (a * b) ^ 2 = tH; rw [h, (zO c).mul_pow, zF, ht2, mul_one]
 have zs : b * a = c' * tH := by
   dsimp [c']
   have h1 : a * b = tH * (b * a) := by
     calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
       _ = tH * (b * a) := by rw [zl]
   calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
     _ = tH * (a * b) := by rw [← h1]
     _ = (a * b) * tH := (zO (a * b)).eq.symm
 have zn : a * c' = b * tH := by
   dsimp [c']; rw [← mul_assoc, ← pow_two, zk, (zO b).eq.symm]
 have zy : c' * a = b := by
   dsimp [c']; rw [mul_assoc, zs]; dsimp [c']
   rw [← mul_assoc, ← mul_assoc, ← pow_two, zk, (zO b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
 have zu : b * c' = a := by
   calc b * c' = (b * a) * b := by dsimp [c']; group
     _ = (a * b) * (tH * b) := by rw [zs]; dsimp [c']; group
     _ = (a * b) * (b * tH) := by rw [(zO b).eq.symm]
     _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
     _ = a * tH ^ 2 := by rw [zr, pow_two]
     _ = a := by rw [ht2, mul_one]
 have zz : c' * b = a * tH := by
   dsimp [c']; rw [mul_assoc, ← pow_two, zr]
 have z0N (u : H) (hu : u ^ 2 = tH) : (u * tH) ^ 2 = tH := by
   rw [(zO u).mul_pow, hu, ht2, mul_one]
 have zv : b ≠ c' ∧ b ≠ c' * tH := by
   constructor
   · intro zt
     have zj : a = tH := by rw [← zu, zt, ← pow_two, zx]
     rw [zj, ht2] at zk; exact z0Q zk.symm
   · intro zt
     have zj : a = 1 := by
       calc a = b * c' := zu.symm
         _ = (c' * tH) * c' := by rw [zt]
         _ = c' * (c' * tH) := by rw [mul_assoc, (zO c').eq.symm]
         _ = c' ^ 2 * tH := by rw [← mul_assoc, ← pow_two]
         _ = 1 := by rw [zx, ← pow_two, ht2]
     rw [zj, one_pow] at zk; exact z0Q zk.symm
 let qR := mk' R
 have z0B : orderOf (qR yH) = 3 := by
   have hd := orderOf_map_dvd qR yH; rw [z0A] at hd
   refine ((dvd_prime prime_three).mp hd).resolve_left fun h1 => ?_
   have hyR : yH ∈ R := (eq_one_iff yH).mp (orderOf_eq_one_iff.mp h1)
   have z3 : 3 ∣ card R := by
     have := orderOf_dvd_natCard (⟨yH, hyR⟩ : R); rwa [orderOf_mk, z0A] at this
   exact ze z3
 have z2 : 3 ∣ card (H ⧸ R) := z0B ▸ orderOf_dvd_natCard (qR yH)
 have z8 : ¬ ∀ u v : H ⧸ R, u * v = v * u := by
   intro zH
   obtain ⟨w, hw⟩ := isConj_iff.mp (qR.map_isConj (q1h hrH yH))
   rw [zH w (qR yH), mul_inv_cancel_right, map_inv] at hw
   have h2 : (qR yH) ^ 2 = 1 := by rw [pow_two]; exact mul_eq_one_iff_eq_inv.mpr hw
   have hd := M3 h2
   rw [z0B] at hd; omega
 have z7 : card (H ⧸ R) = 6 := by
   have z0D : 0 < card (H ⧸ R) := card_pos
   have hle := le_of_dvd (by decide : 0 < 6) z6
   obtain ⟨k, hk⟩ := z2
   have hk2 : k = 1 ∨ k = 2 := by omega
   rcases hk2 with rfl | rfl
   · exfalso
     have : IsCyclic (H ⧸ R) := isCyclic_of_prime_card (by simpa using hk)
     exact z8 (fun u v => mul_comm' u v)
   · simpa using hk
 have z9 : card H = 48 := by
   rw [M5 R, z7, zc]
 obtain ⟨S, zb⟩ := za.exists_le_sylow
 have zg : card (S : Subgroup H) = 16 := by
   obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
   have zP : 2 ^ k ∣ 48 := z9 ▸ hk ▸ S.1.card_subgroup_dvd_card
   have zQ : 16 ∣ 2 ^ k := hk ▸ S.pow_dvd_card_of_pow_dvd_card (n := 4) (z9 ▸ (by decide : 2 ^ 4 ∣ 48))
   have z0o : 16 ≤ 2 ^ k := le_of_dvd (by positivity) zQ
   have z0q : k < 5 := by
     by_contra! h5
     exact (by decide : ¬ 32 ∣ 48) ((show 2 ^ 5 ∣ 2 ^ k from pow_dvd_pow 2 h5).trans zP)
   have z0a : 4 ≤ k := by
     by_contra! h4
     have : 2 ^ k ≤ 2 ^ 3 := pow_le_pow_right (by decide) (by omega)
     norm_num at this; omega
   rw [hk, show k = 4 by omega]; rfl
 have zU : ∃ g ∈ (S : Subgroup H), g ∉ R := by
   by_contra! zo
   have hle : (S : Subgroup H) ≤ R := zo
   have := card_le_of_le hle
   rw [zg, zc] at this; omega
 obtain ⟨g, hgS, hgR⟩ := zU
 have zY : g ^ 2 ∈ R := by
   have zf : (R.subgroupOf S).index = 2 := by
     have zG : card (R.subgroupOf S) = 8 := by
       rw [← zc]; apply card_congr
       exact { toFun := fun u => ⟨u.1.1, u.2⟩, invFun := fun u => ⟨⟨u.1, zb u.2⟩, u.2⟩
               left_inv := fun _ => rfl, right_inv := fun _ => rfl }
     have h1 := (R.subgroupOf S).card_mul_index
     rw [zG, zg] at h1; omega
   have : (R.subgroupOf S).Normal := normal_of_index_eq_two zf
   have hq2 : (mk' (R.subgroupOf S) ⟨g, hgS⟩) ^ 2 = 1 := by
     have := pow_card_eq_one' (x := mk' (R.subgroupOf S) ⟨g, hgS⟩)
     rwa [show card (S ⧸ R.subgroupOf S) = 2 from zf] at this
   rw [← map_pow] at hq2
   have z0r : (⟨g, hgS⟩ : S) ^ 2 ∈ R.subgroupOf S := (eq_one_iff _).mp hq2
   exact z0r
 have zV : ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
   have z1f (z : H) (z1e : (z ^ 2) ^ 2 = tH) : orderOf z = 8 := by
     have hz4 : z ^ 4 = tH := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, z1e]
     have hz8 : z ^ 8 = 1 := by rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, hz4, ht2]
     have hd := M3 hz8
     obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow prime_two (m := 3)).mp hd
     have hk3 : k = 3 := by
       by_contra hne
       have z0p : k ≤ 2 := by omega
       have zR : orderOf z ∣ 4 := hk ▸ pow_dvd_pow 2 z0p
       have h1 : z ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp zR
       exact z0Q (hz4.symm.trans h1)
     rw [hk, hk3]; rfl
   have zW (zZ : g ^ 2 = 1 ∨ g ^ 2 = tH) :
       ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
     have z0f : qR g * qR yH * (qR g)⁻¹ = (qR yH)⁻¹ := by
       have z0x : orderOf (qR g) = 2 := by
         have h2 : (qR g) ^ 2 = 1 := by rw [← map_pow]; exact (eq_one_iff _).mpr zY
         exact ((dvd_prime prime_two).mp (M3 h2)).resolve_left
           (fun h1 => hgR ((eq_one_iff g).mp (orderOf_eq_one_iff.mp h1)))
       have z15 : (zpowers (qR yH)).index = 2 := by
         have h1 := (zpowers (qR yH)).card_mul_index
         rw [card_zpowers, z0B, z7] at h1; omega
       have z16 : (zpowers (qR yH)).Normal := normal_of_index_eq_two z15
       obtain ⟨i, hi⟩ := z16.conj_mem _ (mem_zpowers _) (qR g)
       let r := (i % 3).toNat
       have z0F : (qR yH) ^ r = qR g * qR yH * (qR g)⁻¹ := by
         rw [← hi, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg i (by decide))]
         exact zpow_eq_zpow_iff_modEq.mpr (by rw [z0B]; exact Int.mod_modEq i 3)
       have z0L : r < 3 := by dsimp [r]; omega
       interval_cases r
       · exfalso; simp only [pow_zero] at z0F
         have : qR yH = 1 := by
           calc qR yH = (qR g)⁻¹ * (qR g * qR yH * (qR g)⁻¹) * qR g := by group
             _ = 1 := by rw [← z0F]; group
         rw [this, orderOf_one] at z0B; omega
       · exfalso; simp only [pow_one] at z0F
         have zI : Commute (qR g) (qR yH) := M2.mp z0F.symm
         have z0S : zpowers (qR yH) ⊔ zpowers (qR g) = ⊤ := by
           apply eq_top_of_card_eq
           have zP : 3 ∣ card (zpowers (qR yH) ⊔ zpowers (qR g) : Subgroup (H ⧸ R)) := by
             have := card_dvd_of_le (le_sup_left : zpowers (qR yH) ≤ zpowers (qR yH) ⊔ zpowers (qR g))
             rwa [card_zpowers, z0B] at this
           have zQ : 2 ∣ card (zpowers (qR yH) ⊔ zpowers (qR g) : Subgroup (H ⧸ R)) := by
             have := card_dvd_of_le (le_sup_right : zpowers (qR g) ≤ zpowers (qR yH) ⊔ zpowers (qR g))
             rwa [card_zpowers, z0x] at this
           rw [z7]
           exact Nat.dvd_antisymm (by rw [← z7]; exact card_subgroup_dvd_card _)
             ((by decide : Coprime 3 2).mul_dvd_of_dvd_of_dvd zP zQ)
         apply z8; intro u v
         obtain ⟨u1, hu1, u2, hu2, rfl⟩ := q2i (zpowers (qR yH)) (zpowers (qR g)) (z0S.symm ▸ mem_top u)
         obtain ⟨v1, hv1, v2, hv2, rfl⟩ := q2i (zpowers (qR yH)) (zpowers (qR g)) (z0S.symm ▸ mem_top v)
         obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
         have zA := zI.zpow_zpow a2 b1
         have zB := zI.symm.zpow_zpow a1 b2
         have zC : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
         have zD : (qR g) ^ a2 * (qR g) ^ b2 = (qR g) ^ b2 * (qR g) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
         calc (qR yH) ^ a1 * (qR g) ^ a2 * ((qR yH) ^ b1 * (qR g) ^ b2)
             = (qR yH) ^ a1 * ((qR g) ^ a2 * (qR yH) ^ b1) * (qR g) ^ b2 := by group
           _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR g) ^ a2) * (qR g) ^ b2 := by rw [zA.eq]
           _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR g) ^ a2 * (qR g) ^ b2) := by group
           _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR g) ^ b2 * (qR g) ^ a2) := by rw [zC, zD]
           _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR g) ^ b2) * (qR g) ^ a2 := by group
           _ = (qR yH) ^ b1 * ((qR g) ^ b2 * (qR yH) ^ a1) * (qR g) ^ a2 := by rw [zB.eq]
           _ = (qR yH) ^ b1 * (qR g) ^ b2 * ((qR yH) ^ a1 * (qR g) ^ a2) := by group
       · rw [← z0F]; apply mul_right_cancel (b := qR yH)
         rw [← pow_succ, show (2 : ℕ) + 1 = 3 by rfl, inv_mul_cancel, ← z0B, M4]
     have z0w : ¬ ((g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH) ∧
         (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH)) := by
       rintro ⟨hga, hgb⟩
       have z0d : (g * yH * g⁻¹) * yH ∈ R := (eq_one_iff _).mp (by
         change qR ((g * yH * g⁻¹) * yH) = 1
         rw [map_mul, map_mul, map_mul, map_inv, z0f, inv_mul_cancel])
       let r0 := (g * yH * g⁻¹) * yH
       have hyi : yH⁻¹ = yH ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy3])
       have z0e : g * yH * g⁻¹ = r0 * yH ^ 2 := by dsimp [r0]; rw [← hyi]; group
       have z10 : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b ∨
           (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = b * tH := by
         have z02 : g⁻¹ * a * g = a ∨ g⁻¹ * a * g = a * tH := by
           rcases hga with h | h
           · left; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹) * g := by rw [h]
               _ = a := by group
           · right; calc g⁻¹ * a * g = g⁻¹ * (g * a * g⁻¹ * tH) * g := by rw [h, mul_assoc a tH tH, ← pow_two, ht2, mul_one]
               _ = a * (g⁻¹ * tH * g) := by group
               _ = a * tH := by rw [show g⁻¹ * tH * g = tH from by rw [(zO g⁻¹).eq, inv_mul_cancel_right]]
         have zT : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = g * (yH * (g⁻¹ * a * g) * yH⁻¹) * g⁻¹ := by group
         rw [zT]
         rcases z02 with h1 | h1
         · rw [h1]; exact hgb
         · rw [h1]
           have z17 : yH * (a * tH) * yH⁻¹ = b * tH := by
             calc yH * (a * tH) * yH⁻¹ = (yH * a * yH⁻¹) * (yH * tH * yH⁻¹) := by group
               _ = b * tH := by rw [M2.mpr (zO yH)]
           rw [z17]
           have hgt : g * tH * g⁻¹ = tH := M2.mpr (zO g)
           rcases hgb with h2 | h2
           · right; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
               _ = b * tH := by rw [h2, hgt]
           · left; calc g * (b * tH) * g⁻¹ = (g * b * g⁻¹) * (g * tH * g⁻¹) := by group
               _ = b * tH * tH := by rw [h2, hgt]
               _ = b := by rw [mul_assoc, ← pow_two, ht2, mul_one]
       have z11 : r0 * c * r0⁻¹ = c' ∨ r0 * c * r0⁻¹ = c' * tH := by
         have zE : c = c' ∨ c = c' * tH := by
           rcases zm with h | h
           · left; exact h.symm
           · right; calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
               _ = c' * tH := by rw [← h]
         have zK (r : H) (hr : r ∈ R) : r * c' * r⁻¹ = c' ∨ r * c' * r⁻¹ = c' * tH := by
           have zL (u : H) (hu : u * c' * u⁻¹ = c' ∨ u * c' * u⁻¹ = c' * tH) :
               (u * tH) * c' * (u * tH)⁻¹ = c' ∨ (u * tH) * c' * (u * tH)⁻¹ = c' * tH := by
             have : (u * tH) * c' * (u * tH)⁻¹ = u * c' * u⁻¹ := by
               calc (u * tH) * c' * (u * tH)⁻¹ = u * (tH * c') * tH⁻¹ * u⁻¹ := by group
                 _ = u * (c' * tH) * tH⁻¹ * u⁻¹ := by rw [(zO c').eq.symm]
                 _ = u * c' * u⁻¹ := by group
             rwa [this]
           have zi : a * c' * a⁻¹ = c' * tH := by
             apply mul_right_cancel (b := a)
             calc a * c' * a⁻¹ * a = a * c' := inv_mul_cancel_right _ _
               _ = b * tH := zn
               _ = c' * a * tH := by rw [zy]
               _ = c' * (a * tH) := mul_assoc _ _ _
               _ = c' * (tH * a) := by rw [(zO a).eq]
               _ = c' * tH * a := (mul_assoc _ _ _).symm
           have zq : b * c' * b⁻¹ = c' * tH := by
             rw [zu]; apply mul_right_cancel (b := b)
             rw [inv_mul_cancel_right, mul_assoc, (zO b).eq.symm, ← mul_assoc, zz,
               mul_assoc, ← pow_two, ht2, mul_one]
           have zw : c' * c' * c'⁻¹ = c' := by group
           rcases zd r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
           · left; group
           · left; exact M2.mpr (zO c').symm
           · right; exact zi
           · exact zL a (Or.inr zi)
           · right; exact zq
           · exact zL b (Or.inr zq)
           · left; exact zw
           · exact zL c' (Or.inl zw)
         rcases zE with h | h
         · rw [h]; exact zK r0 z0d
         · rw [h]
           have hrt : r0 * tH * r0⁻¹ = tH := M2.mpr (zO r0)
           rcases zK r0 z0d with h2 | h2
           · right; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
               _ = c' * tH := by rw [h2, hrt]
           · left; calc r0 * (c' * tH) * r0⁻¹ = (r0 * c' * r0⁻¹) * (r0 * tH * r0⁻¹) := by group
               _ = c' * tH * tH := by rw [h2, hrt]
               _ = c' := by rw [mul_assoc, ← pow_two, ht2, mul_one]
       have z5 : (g * yH * g⁻¹) * a * (g * yH * g⁻¹)⁻¹ = r0 * c * r0⁻¹ := by
         rw [z0e]; dsimp [c]; group
       rw [z5] at z10
       rcases z10 with h1 | h1 <;> rcases z11 with h2 | h2
       · exact zv.1 (h1.symm.trans h2)
       · exact zv.2 (h1.symm.trans h2)
       · exact zv.2 (by calc b = (b * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
           _ = c' * tH := by rw [← h1, h2])
       · exact zv.1 (mul_right_cancel (b := tH) (h1.symm.trans h2))
     have z1g (v w : H) (hvR : v ∈ R) (hgv : g * v * g⁻¹ = w) (hvw : (v * w) ^ 2 = tH) :
         ∃ z : H, z ∉ R ∧ z ^ 2 ∈ R ∧ orderOf z = 8 := by
       refine ⟨v * g, fun hvgR => hgR (by
         have : g = v⁻¹ * (v * g) := by group
         rw [this]; exact R.mul_mem (R.inv_mem hvR) hvgR), ?_, ?_⟩
       · have zT : (v * g) ^ 2 = v * (g * v * g⁻¹) * g ^ 2 := by rw [pow_two]; group
         rw [zT]; exact R.mul_mem (R.mul_mem hvR (Subgroup.Normal.conj_mem ‹R.Normal› v hvR g)) zY
       · apply z1f
         have zT : (v * g) ^ 2 = (v * w) * g ^ 2 := by rw [pow_two, ← hgv]; group
         rw [zT]
         rcases zZ with h1 | ht
         · rw [h1, mul_one, hvw]
         · rw [ht]; exact z0N (v * w) hvw
     have zp : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a zh yH
     by_cases hga : g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a * tH
     · have z08 : ¬ (g * b * g⁻¹ = b ∨ g * b * g⁻¹ = b * tH) := fun hgb => z0w ⟨hga, hgb⟩
       have z07 : g * b * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› b zp g
       have z09 : (g * b * g⁻¹) ^ 2 = tH := by
         rw [conj_pow, zr, M2.mpr (zO g)]
       rcases zd (g * b * g⁻¹) z07 with h | h | h | h | h | h | h | h
       · exfalso; rw [h, one_pow] at z09; exact z0Q z09.symm
       · exfalso; rw [h, ht2] at z09; exact z0Q z09.symm
       · exact z1g b a zp h (by rw [zs]; exact z0N c' zx)
       · exact z1g b (a * tH) zp h (by
           rw [← mul_assoc, zs, mul_assoc, ← pow_two, ht2, mul_one, zx])
       · exact (z08 (Or.inl h)).elim
       · exact (z08 (Or.inr h)).elim
       · exact z1g b c' zp h (by rw [zu, zk])
       · exact z1g b (c' * tH) zp h (by
           rw [← mul_assoc, zu]; exact z0N a zk)
     · have z04 : g * a * g⁻¹ ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a zh g
       have z05 : (g * a * g⁻¹) ^ 2 = tH := by
         rw [conj_pow, zk, M2.mpr (zO g)]
       rcases zd (g * a * g⁻¹) z04 with h | h | h | h | h | h | h | h
       · exfalso; rw [h, one_pow] at z05; exact z0Q z05.symm
       · exfalso; rw [h, ht2] at z05; exact z0Q z05.symm
       · exact (hga (Or.inl h)).elim
       · exact (hga (Or.inr h)).elim
       · exact z1g a b zh h zx
       · exact z1g a (b * tH) zh h (by rw [← mul_assoc]; exact z0N c' zx)
       · exact z1g a c' zh h (by rw [zn]; exact z0N b zr)
       · exact z1g a (c' * tH) zh h (by
           rw [← mul_assoc, zn, mul_assoc, ← pow_two, ht2, mul_one, zr])
   rcases zd (g ^ 2) zY with zX | zX | zX | zX | zX | zX | zX | zX
   · exact zW (Or.inl zX)
   · exact zW (Or.inr zX)
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ zk)⟩
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ z0N a zk)⟩
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ zr)⟩
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ z0N b zr)⟩
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ zx)⟩
   · exact ⟨g, hgR, zY, z1f g (zX.symm ▸ z0N c' zx)⟩
 obtain ⟨z, hzR, z19, hoz⟩ := zV
 have z0y : orderOf (qR z) = 2 := by
   have h2 : (qR z) ^ 2 = 1 := by rw [← map_pow]; exact (eq_one_iff _).mpr z19
   exact ((dvd_prime prime_two).mp (M3 h2)).resolve_left
     (fun h1 => hzR ((eq_one_iff z).mp (orderOf_eq_one_iff.mp h1)))
 have z0v : qR yH * qR z ≠ qR z * qR yH := by
   intro zH
   have zJ : Commute (qR yH) (qR z) := zH
   have z0S : zpowers (qR yH) ⊔ zpowers (qR z) = ⊤ := by
     apply eq_top_of_card_eq
     have zP : 3 ∣ card (zpowers (qR yH) ⊔ zpowers (qR z) : Subgroup (H ⧸ R)) := by
       have := card_dvd_of_le (le_sup_left : zpowers (qR yH) ≤ zpowers (qR yH) ⊔ zpowers (qR z))
       rwa [card_zpowers, z0B] at this
     have zQ : 2 ∣ card (zpowers (qR yH) ⊔ zpowers (qR z) : Subgroup (H ⧸ R)) := by
       have := card_dvd_of_le (le_sup_right : zpowers (qR z) ≤ zpowers (qR yH) ⊔ zpowers (qR z))
       rwa [card_zpowers, z0y] at this
     rw [z7]
     exact Nat.dvd_antisymm (by rw [← z7]; exact card_subgroup_dvd_card _)
       ((by decide : Coprime 3 2).mul_dvd_of_dvd_of_dvd zP zQ)
   have : (zpowers (qR yH)).Normal := normal_of_index_eq_two (by
     have h1 := (zpowers (qR yH)).card_mul_index
     rw [card_zpowers, z0B, z7] at h1; omega)
   apply z8; intro u v
   obtain ⟨u1, hu1, u2, hu2, rfl⟩ := q2i (zpowers (qR yH)) (zpowers (qR z)) (z0S.symm ▸ mem_top u)
   obtain ⟨v1, hv1, v2, hv2, rfl⟩ := q2i (zpowers (qR yH)) (zpowers (qR z)) (z0S.symm ▸ mem_top v)
   obtain ⟨a1, rfl⟩ := hu1; obtain ⟨a2, rfl⟩ := hu2; obtain ⟨b1, rfl⟩ := hv1; obtain ⟨b2, rfl⟩ := hv2
   have zA := zJ.symm.zpow_zpow a2 b1
   have zB := zJ.zpow_zpow a1 b2
   have zC : (qR yH) ^ a1 * (qR yH) ^ b1 = (qR yH) ^ b1 * (qR yH) ^ a1 := by rw [← zpow_add, ← zpow_add, add_comm]
   have zD : (qR z) ^ a2 * (qR z) ^ b2 = (qR z) ^ b2 * (qR z) ^ a2 := by rw [← zpow_add, ← zpow_add, add_comm]
   calc (qR yH) ^ a1 * (qR z) ^ a2 * ((qR yH) ^ b1 * (qR z) ^ b2)
       = (qR yH) ^ a1 * ((qR z) ^ a2 * (qR yH) ^ b1) * (qR z) ^ b2 := by group
     _ = (qR yH) ^ a1 * ((qR yH) ^ b1 * (qR z) ^ a2) * (qR z) ^ b2 := by rw [zA.eq]
     _ = ((qR yH) ^ a1 * (qR yH) ^ b1) * ((qR z) ^ a2 * (qR z) ^ b2) := by group
     _ = ((qR yH) ^ b1 * (qR yH) ^ a1) * ((qR z) ^ b2 * (qR z) ^ a2) := by rw [zC, zD]
     _ = (qR yH) ^ b1 * ((qR yH) ^ a1 * (qR z) ^ b2) * (qR z) ^ a2 := by group
     _ = (qR yH) ^ b1 * ((qR z) ^ b2 * (qR yH) ^ a1) * (qR z) ^ a2 := by rw [zB.eq]
     _ = (qR yH) ^ b1 * (qR z) ^ b2 * ((qR yH) ^ a1 * (qR z) ^ a2) := by group
 have zN : Function.Injective (fun i : Fin 3 => (qR yH) ^ (i : ℕ) * qR z * ((qR yH) ^ (i : ℕ))⁻¹) := by
   intro i j hij
   have z0E (k : ℕ) (hk : (qR yH) ^ k * qR z = qR z * (qR yH) ^ k) (hk1 : k = 1 ∨ k = 2) : False := by
     rcases hk1 with rfl | rfl
     · exact z0v (by simpa using hk)
     · apply z0v
       have h4 : (qR yH) ^ 4 * qR z = qR z * (qR yH) ^ 4 := by
         have := (show Commute ((qR yH) ^ 2) (qR z) from hk).pow_left 2
         simpa [← pow_mul] using this.eq
       have hy4 : (qR yH) ^ 4 = qR yH := by
         rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, ← z0B, M4, one_mul]
       rwa [hy4] at h4
   have z1 (h : qR yH * qR z * (qR yH)⁻¹ = (qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) : False := by
     have h1 : qR yH * qR z * (qR yH)⁻¹ = qR z := by
       calc qR yH * qR z * (qR yH)⁻¹ = (qR yH)⁻¹ * ((qR yH) ^ 2 * qR z * ((qR yH) ^ 2)⁻¹) * qR yH := by rw [pow_two]; group
         _ = (qR yH)⁻¹ * (qR yH * qR z * (qR yH)⁻¹) * qR yH := by rw [← h]
         _ = qR z := by group
     exact z0E 1 (by simpa using M2.mp h1) (Or.inl rfl)
   fin_cases i <;> fin_cases j
   · rfl
   · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
     exact z0E 1 (by simpa using M2.mp hij.symm) (Or.inl rfl)
   · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
     exact z0E 2 (M2.mp hij.symm) (Or.inr rfl)
   · exfalso; simp only [pow_zero, pow_one, inv_one, one_mul, mul_one] at hij
     exact z0E 1 (by simpa using M2.mp hij) (Or.inl rfl)
   · rfl
   · exfalso; simp only [pow_one] at hij; exact z1 hij
   · exfalso; simp only [pow_zero, inv_one, one_mul, mul_one] at hij
     exact z0E 2 (M2.mp hij) (Or.inr rfl)
   · exfalso; simp only [pow_one] at hij; exact z1 hij.symm
   · rfl
 let z0 : Fin 3 × Fin 4 → (ConjClasses.mk z).carrier := fun ⟨i, j⟩ =>
   ⟨yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹, by
     have zM : (2 * (j : ℕ) + 1).Coprime (orderOf z) := by
       rw [hoz]; fin_cases j <;> decide
     have h1 : IsConj z (z ^ (2 * (j : ℕ) + 1)) := hrH z (2 * (j : ℕ) + 1) zM
     have h2 : IsConj (z ^ (2 * (j : ℕ) + 1)) (yH ^ (i : ℕ) * z ^ (2 * (j : ℕ) + 1) * (yH ^ (i : ℕ))⁻¹) :=
       isConj_iff.mpr ⟨yH ^ (i : ℕ), rfl⟩
     exact h1.trans h2⟩
 have zS : Function.Injective z0 := by
   rintro ⟨i1, j1⟩ ⟨i2, j2⟩ he
   have z0Y : yH ^ (i1 : ℕ) * z ^ (2 * (j1 : ℕ) + 1) * (yH ^ (i1 : ℕ))⁻¹ =
       yH ^ (i2 : ℕ) * z ^ (2 * (j2 : ℕ) + 1) * (yH ^ (i2 : ℕ))⁻¹ := congrArg val he
   have z0J (j : Fin 4) : qR (z ^ (2 * (j : ℕ) + 1)) = qR z := by
     rw [pow_succ, pow_mul, map_mul, map_pow, show qR (z ^ 2) = 1 from (eq_one_iff (z ^ 2)).mpr z19,
       one_pow, one_mul]
   have z0I : (qR yH) ^ (i1 : ℕ) * qR z * ((qR yH) ^ (i1 : ℕ))⁻¹ =
       (qR yH) ^ (i2 : ℕ) * qR z * ((qR yH) ^ (i2 : ℕ))⁻¹ := by
     have h0 := congrArg qR z0Y
     simpa only [map_mul, map_inv, map_pow, z0J] using h0
   have hi : i1 = i2 := zN z0I
   subst hi
   have z1d : z ^ (2 * (j1 : ℕ) + 1) = z ^ (2 * (j2 : ℕ) + 1) := by
     have h1 := congrArg (fun u => (yH ^ (i1 : ℕ))⁻¹ * u * yH ^ (i1 : ℕ)) z0Y
     simpa [mul_assoc] using h1
   have z0s := pow_eq_pow_iff_modEq.mp z1d
   rw [hoz] at z0s
   have z0h : 2 * (j1 : ℕ) + 1 < 8 := by omega
   have z0i : 2 * (j2 : ℕ) + 1 < 8 := by omega
   have z0j : 2 * (j1 : ℕ) + 1 = 2 * (j2 : ℕ) + 1 := by
     have := z0s
     rwa [ModEq, Nat.mod_eq_of_lt z0h, Nat.mod_eq_of_lt z0i] at this
   exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
 have z1 : 12 ≤ conjClassCard (ConjClasses.mk z) := by
   have hle := card_le_card_of_injective z0 zS
   rw [card_prod, card_fin, card_fin] at hle
   exact hle
 have z0G := conjClassCard_mk_mul_card_centralizer z
 rw [z9] at z0G
 have z4 : 8 ≤ card (centralizer ({z} : Set H)) := by
   have hd := card_dvd_of_le (zpowers_le.mpr
     (show z ∈ centralizer ({z} : Set H) from mem_centralizer_singleton_iff.mpr rfl))
   rw [card_zpowers, hoz] at hd
   exact le_of_dvd card_pos hd
 have z0t : 12 * 8 ≤ conjClassCard (ConjClasses.mk z) * card (centralizer ({z} : Set H)) :=
   Nat.mul_le_mul z1 z4
 omega
lemma q13 {H : Type*} [Group H] [Fintype H]
   [Group.IsSolvable H] (hrH : q01 H) {tH yH : H}
   (z0J : orderOf tH = 2) (z0K : orderOf yH = 3) (z17 : tH ∈ center H)
   (z8 : 8 ∣ card H) (z9 : ¬ 9 ∣ card H) (z7 : ¬ 5 ∣ card H)
   (zn : ∀ p : ℕ, p.Prime → p ∣ card H → p = 2 ∨ p = 3 ∨ p = 5)
   (zf : card (centralizer ({yH} : Set H)) ∣ 6)
   (z0H : ∀ e1 : H, e1 ≠ 1 → e1 ^ 2 = 1 →
     Commute e1 (yH * e1 * yH⁻¹) →
     e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 → False) : False := by
 classical
 have z4 : 3 ∣ card H := z0K ▸ orderOf_dvd_natCard yH
 let R := q1K H 3
 have : R.Normal := q1L prime_three
 have zy : ¬ 3 ∣ card R := q1T prime_three
 have zl : card (H ⧸ R) ∣ 6 :=
   q0g z4 z9
 have zp : IsPGroup 2 R := by
   apply IsPGroup.iff_card.mpr
   have z0R : ∀ p : ℕ, p.Prime → p ∣ card R → p = 2 := by
     intro p hp hpR
     rcases zn p hp (hpR.trans R.card_subgroup_dvd_card) with rfl | rfl | rfl
     · rfl
     · exact (zy hpR).elim
     · exact (z7 (hpR.trans R.card_subgroup_dvd_card)).elim
   have z0P : ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → p = 2) → ∃ k : ℕ, n = 2 ^ k := by
     intro n
     induction n using strong_induction_on with
     | _ n ih =>
       intro hn hpr
       by_cases h1 : n = 1
       · exact ⟨0, h1⟩
       · have hp2 : n.minFac = 2 := hpr n.minFac (Nat.minFac_prime h1) (Nat.minFac_dvd n)
         have z3 : 2 ∣ n := hp2 ▸ Nat.minFac_dvd n
         obtain ⟨m, rfl⟩ := z3
         have hm0 : m ≠ 0 := by intro h0; subst h0; exact hn rfl
         obtain ⟨k, hk⟩ := ih m (by omega) hm0 (fun p hp hpm => hpr p hp (dvd_mul_of_dvd_right hpm 2))
         exact ⟨k + 1, by rw [hk, pow_succ']⟩
   exact z0P (card R) card_pos.ne' z0R
 have z16 : tH ∈ R := by
   have zA : (zpowers tH).Normal := ⟨fun a ha g => by
     obtain ⟨i, rfl⟩ := ha
     rw [(show Commute g tH from mem_center_iff.mp z17 g).zpow_right i, mul_inv_cancel_right]
     exact ⟨i, rfl⟩⟩
   exact q1u zA (by rw [card_zpowers, z0J]; decide) (mem_zpowers tH)
 have z5 : 4 ∣ card R := by
   have zm := M5 R
   rw [zm] at z8
   have z0G : ¬ 4 ∣ card (H ⧸ R) := fun h4 => (by decide : ¬ 4 ∣ 6) (h4.trans zl)
   obtain ⟨k, hk⟩ := zp.exists_card_eq
   by_contra z6
   have z0B : k < 2 := by by_contra! h2; exact z6 (hk ▸ pow_dvd_pow 2 h2)
   rcases k with _ | k
   · rw [hk, pow_zero, mul_one] at z8; exact z0G ((by decide : 4 ∣ 8).trans z8)
   · have hk1 : k = 0 := by omega
     rw [hk, hk1, zero_add, pow_one] at z8
     exact z0G (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) z8)
 have zg : ∀ r ∈ R, yH * r * yH⁻¹ = r → r ∈ zpowers tH := by
   let z0 : Subgroup R :=
     { carrier := {r | yH * r.1 * yH⁻¹ = r.1}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb => by
         change yH * (a.1 * b.1) * yH⁻¹ = a.1 * b.1
         calc yH * (a.1 * b.1) * yH⁻¹ = (yH * a.1 * yH⁻¹) * (yH * b.1 * yH⁻¹) := by group
           _ = a.1 * b.1 := by rw [ha, hb]
       inv_mem' := fun {a} ha => by
         change yH * a.1⁻¹ * yH⁻¹ = a.1⁻¹
         calc yH * a.1⁻¹ * yH⁻¹ = (yH * a.1 * yH⁻¹)⁻¹ := by group
           _ = a.1⁻¹ := by rw [ha] }
   have zi : card z0 ∣ 6 := by
     let φ : z0 →* centralizer ({yH} : Set H) :=
       { toFun := fun r => ⟨r.1.1, mem_centralizer_singleton_iff.mpr
           (M2.mp r.2).symm⟩
         map_one' := rfl, map_mul' := fun _ _ => rfl }
     have z0t : Function.Injective φ := fun a b he => by
       have z1c : (φ a).1 = (φ b).1 := congrArg val he
       exact ext (ext z1c)
     rw [← card_congr (Equiv.ofInjective φ z0t).symm]
     exact (MonoidHom.range φ).card_subgroup_dvd_card.trans zf
   have zk : ¬ 3 ∣ card z0 := fun h3d => zy (h3d.trans z0.card_subgroup_dvd_card)
   have zh : card z0 ∣ 2 :=
     (prime_three.coprime_iff_not_dvd.mpr zk).symm.dvd_of_dvd_mul_right zi
   have z15 : (⟨tH, z16⟩ : R) ∈ z0 :=
     M2.mpr (mem_center_iff.mp z17 yH)
   have zj : z0 = zpowers (⟨tH, z16⟩ : R) :=
     (eq_of_le_of_card_ge (zpowers_le.mpr z15) (by
       rw [card_zpowers, orderOf_mk, z0J]
       exact le_of_dvd (by decide) zh)).symm
   intro r hr z0p
   obtain ⟨i, hi⟩ := (zj ▸ (z0p : (⟨r, hr⟩ : R) ∈ z0) : (⟨r, hr⟩ : R) ∈ zpowers (⟨tH, z16⟩ : R))
   exact ⟨i, congrArg val hi⟩
 have zs : 2 < card (⊤ : Subgroup R) := by
   rw [card_top]; have := le_of_dvd card_pos z5; omega
 obtain ⟨aR, _, zM, zP, zQ, zS, z0Y, z10⟩ :=
   q0W R zp z0J z0K z17 z16 zg z0H ⊤ (mem_top _) zs
     (fun _ _ => mem_top _)
 let a : H := aR.1
 let b : H := yH * a * yH⁻¹
 let c : H := yH ^ 2 * a * (yH ^ 2)⁻¹
 let c' : H := a * b
 have ht2 : tH ^ 2 = 1 := z0J ▸ M4 tH
 have z18 : tH ≠ 1 := fun h1 => by rw [h1, orderOf_one] at z0J; omega
 have hct (u : H) : Commute u tH := mem_center_iff.mp z17 u
 have zY : b ∈ R := Subgroup.Normal.conj_mem ‹R.Normal› a aR.2 yH
 have z09 : c' ∈ R := R.mul_mem aR.2 zY
 have z00 : b ^ 2 = tH := by
   dsimp [b]; rw [conj_pow, zM, M2.mpr (hct yH)]
 have z0d : c ^ 2 = tH := by
   dsimp [c]; rw [conj_pow, zM, M2.mpr (hct (yH ^ 2))]
 have z0a : c' ^ 2 = tH := by
   rcases zQ with h | h
   · change (a * b) ^ 2 = tH; rw [h, z0d]
   · change (a * b) ^ 2 = tH; rw [h, (hct c).mul_pow, z0d, ht2, mul_one]
 have hba : b * a = c' * tH := by
   dsimp [c']
   have h1 : a * b = tH * (b * a) := by
     calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
       _ = tH * (b * a) := by rw [zP]
   calc b * a = tH * (tH * (b * a)) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
     _ = tH * (a * b) := by rw [← h1]
     _ = (a * b) * tH := (hct (a * b)).eq.symm
 have zT : a * c' = b * tH := by
   dsimp [c']; rw [← mul_assoc, ← pow_two, zM, (hct b).eq.symm]
 have z0b : c' * a = b := by
   dsimp [c']; rw [mul_assoc, hba]; dsimp [c']
   rw [← mul_assoc, ← mul_assoc, ← pow_two, zM, (hct b).eq.symm, mul_assoc, ← pow_two, ht2, mul_one]
 have z05 : b * c' = a := by
   calc b * c' = (b * a) * b := by dsimp [c']; group
     _ = (a * b) * (tH * b) := by rw [hba]; dsimp [c']; group
     _ = (a * b) * (b * tH) := by rw [(hct b).eq.symm]
     _ = a * (b ^ 2 * tH) := by rw [pow_two]; group
     _ = a * tH ^ 2 := by rw [z00, pow_two]
     _ = a := by rw [ht2, mul_one]
 have z0c : c' * b = a * tH := by dsimp [c']; rw [mul_assoc, ← pow_two, z00]
 let C0 : Subgroup R :=
   { carrier := {r | r.1 * a = a * r.1 ∧ r.1 * b = b * r.1}
     one_mem' := ⟨by simp, by simp⟩
     mul_mem' := fun {u v} hu hv => ⟨by
       change (u.1 * v.1) * a = a * (u.1 * v.1)
       rw [mul_assoc, hv.1, ← mul_assoc, hu.1, mul_assoc],
       by change (u.1 * v.1) * b = b * (u.1 * v.1)
          rw [mul_assoc, hv.2, ← mul_assoc, hu.2, mul_assoc]⟩
     inv_mem' := fun {u} hu => ⟨by
       change u.1⁻¹ * a = a * u.1⁻¹
       calc u.1⁻¹ * a = u.1⁻¹ * (a * u.1) * u.1⁻¹ := by group
         _ = u.1⁻¹ * (u.1 * a) * u.1⁻¹ := by rw [hu.1]
         _ = a * u.1⁻¹ := by group,
       by change u.1⁻¹ * b = b * u.1⁻¹
          calc u.1⁻¹ * b = u.1⁻¹ * (b * u.1) * u.1⁻¹ := by group
            _ = u.1⁻¹ * (u.1 * b) * u.1⁻¹ := by rw [hu.2]
            _ = b * u.1⁻¹ := by group⟩ }
 have z14 : (⟨tH, z16⟩ : R) ∈ C0 := ⟨(hct a).eq.symm, (hct b).eq.symm⟩
 have ze : ∀ r ∈ C0, (⟨yH * r.1 * yH⁻¹, Subgroup.Normal.conj_mem ‹R.Normal› r.1 r.2 yH⟩ : R) ∈ C0 := by
   intro r hr
   have z12 : r.1 * c' = c' * r.1 := by
     dsimp [c']; rw [← mul_assoc, hr.1, mul_assoc, hr.2, ← mul_assoc]
   have hrc : r.1 * c = c * r.1 := by
     have zR : c' = c ∨ c' = c * tH := zQ
     rcases zR with h | h
     · rw [← h]; exact z12
     · have z0e : c = c' * tH := by
         calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
           _ = c' * tH := by rw [← h]
       rw [z0e, ← mul_assoc, z12, mul_assoc, (hct r.1).eq, ← mul_assoc]
   have hyc : yH * c * yH⁻¹ = a := by
     dsimp [c]
     have h1 : yH * (yH ^ 2 * a * (yH ^ 2)⁻¹) * yH⁻¹ = yH ^ 3 * a * (yH ^ 3)⁻¹ := by
       rw [show yH ^ 3 = yH * yH ^ 2 by rw [pow_succ']]; group
     rw [h1, show yH ^ 3 = 1 from z0K ▸ M4 yH]; group
   refine ⟨?_, ?_⟩
   · change (yH * r.1 * yH⁻¹) * a = a * (yH * r.1 * yH⁻¹)
     calc (yH * r.1 * yH⁻¹) * a = yH * (r.1 * c) * yH⁻¹ := by rw [← hyc]; group
       _ = yH * (c * r.1) * yH⁻¹ := by rw [hrc]
       _ = a * (yH * r.1 * yH⁻¹) := by rw [← hyc]; group
   · change (yH * r.1 * yH⁻¹) * b = b * (yH * r.1 * yH⁻¹)
     calc (yH * r.1 * yH⁻¹) * b = yH * (r.1 * a) * yH⁻¹ := by dsimp [b]; group
       _ = yH * (a * r.1) * yH⁻¹ := by rw [hr.1]
       _ = b * (yH * r.1 * yH⁻¹) := by dsimp [b]; group
 have zc : card C0 ≤ 2 := by
   by_contra! zb
   obtain ⟨a'R, zD, zI, zJ, _, zK, _, _⟩ :=
     q0W R zp z0J z0K z17 z16 zg z0H C0 z14 zb ze
   let a' : H := a'R.1
   let b' : H := yH * a' * yH⁻¹
   let z1 : H := yH ^ 2 * a' * (yH ^ 2)⁻¹
   have zU : (⟨b', Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 yH⟩ : R) ∈ C0 := ze a'R zD
   have z06 : (⟨z1, Subgroup.Normal.conj_mem ‹R.Normal› a' a'R.2 (yH ^ 2)⟩ : R) ∈ C0 := by
     have h1 := ze _ zU
     have heq : yH * (yH * a' * yH⁻¹) * yH⁻¹ = yH ^ 2 * a' * (yH ^ 2)⁻¹ := by rw [pow_two]; group
     convert h1 using 1; exact ext heq.symm
   have zE : Commute a' a := zD.1
   have zF : Commute a' b := zD.2
   have zV : Commute b' a := zU.1
   have zW : Commute b' b := zU.2
   have z07 : Commute z1 a := z06.1
   have z08 : Commute z1 b := z06.2
   have zG : Commute a' c := by
     have zR : c' = c ∨ c' = c * tH := zQ
     rcases zR with h | h
     · rw [← h]; exact zE.mul_right zF
     · have z0e : c = c' * tH := by
         calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
           _ = c' * tH := by rw [← h]
       rw [z0e]; exact (zE.mul_right zF).mul_right (hct a')
   have zX : Commute b' c := by
     have zR : c' = c ∨ c' = c * tH := zQ
     rcases zR with h | h
     · rw [← h]; exact zV.mul_right zW
     · have z0e : c = c' * tH := by
         calc c = (c * tH) * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
           _ = c' * tH := by rw [← h]
       rw [z0e]; exact (zV.mul_right zW).mul_right (hct b')
   let e1 : H := a * a'
   have z0l : e1 ≠ 1 ∧ e1 ≠ tH := by
     have z0I : a * b ≠ b * a := fun h => by
       rw [hba] at h
       have h' : c' = c' * tH := h
       exact z18 (mul_left_cancel (a := c') (by simpa using h'.symm))
     constructor
     · intro h0
       have zH : a' = a * tH := by
         have : a' = a⁻¹ := eq_inv_of_mul_eq_one_right h0
         rw [this]; apply mul_left_cancel (a := a)
         rw [mul_inv_cancel, ← mul_assoc, ← pow_two, zM, ← pow_two, ht2]
       have z02 : a' * b = b * a' := zF.eq
       rw [zH, mul_assoc, (hct b).eq.symm, ← mul_assoc, ← mul_assoc b a tH] at z02
       exact z0I (mul_right_cancel (b := tH) z02)
     · intro h0
       have zH : a' = a := by
         apply mul_left_cancel (a := a); rw [← pow_two, zM]; exact h0
       exact z0I (zH ▸ zF.eq)
   have z0m : e1 ^ 2 = 1 := by
     dsimp [e1]; rw [zE.symm.mul_pow, zM, zI, ← pow_two, ht2]
   have z1h : yH * e1 * yH⁻¹ = b * b' := by dsimp [e1, b, b']; group
   have z1e : yH ^ 2 * e1 * (yH ^ 2)⁻¹ = c * z1 := by dsimp [e1, c, z1]; group
   have z0k : Commute e1 (yH * e1 * yH⁻¹) := by
     rw [z1h]; dsimp [e1]
     have z02 : b' * a' = a' * b' * tH := by
       have h1 : a' * b' = tH * (b' * a') := by
         calc a' * b' = (a' * b' * a'⁻¹ * b'⁻¹) * (b' * a') := by group
           _ = tH * (b' * a') := by rw [zJ]
       calc b' * a' = tH * (tH * (b' * a')) := by rw [← mul_assoc, ← pow_two, ht2, one_mul]
         _ = tH * (a' * b') := by rw [← h1]
         _ = (a' * b') * tH := (hct (a' * b')).eq.symm
     change (a * a') * (b * b') = (b * b') * (a * a')
     calc (a * a') * (b * b') = a * (a' * b) * b' := by group
       _ = a * (b * a') * b' := by rw [zF.eq]
       _ = (a * b) * (a' * b') := by group
       _ = (b * a * tH) * (b' * a' * tH) := by
         rw [hba, z02]; dsimp [c']
         rw [mul_assoc (a * b) tH tH, ← pow_two, ht2, mul_one,
           mul_assoc (a' * b') tH tH, ← pow_two, ht2, mul_one]
       _ = (b * a) * (b' * a') * (tH * tH) := by
         calc (b * a * tH) * (b' * a' * tH) = (b * a) * (tH * (b' * a')) * tH := by group
           _ = (b * a) * ((b' * a') * tH) * tH := by rw [(hct (b' * a')).eq.symm]
           _ = (b * a) * (b' * a') * (tH * tH) := by group
       _ = b * (a * b') * a' := by rw [← pow_two, ht2, mul_one]; group
       _ = b * (b' * a) * a' := by rw [zV.eq.symm]
       _ = (b * b') * (a * a') := by group
   have z0S : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) =
       (a * b * c) * (a' * b' * z1) := by
     rw [z1h, z1e]; dsimp [e1]
     calc (a * a') * (b * b') * (c * z1) = a * (a' * b) * b' * c * z1 := by group
       _ = a * (b * a') * b' * c * z1 := by rw [zF.eq]
       _ = a * b * a' * (b' * c) * z1 := by group
       _ = a * b * a' * (c * b') * z1 := by rw [zX.eq]
       _ = a * b * (a' * c) * b' * z1 := by group
       _ = a * b * (c * a') * b' * z1 := by rw [zG.eq]
       _ = (a * b * c) * (a' * b' * z1) := by group
   have z0T : e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = 1 ∨
       e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹) = tH := by
     rw [z0S]
     rcases zS with h1 | h1 <;> rcases zK with h2 | h2
     · left; rw [h1, h2, one_mul]
     · right; rw [h1, h2, one_mul]
     · right; rw [h1, h2, mul_one]
     · left; rw [h1, h2, ← pow_two, ht2]
   rcases z0T with hp1 | hpt
   · exact z0H e1 z0l.1 z0m z0k hp1
   · let z2 := e1 * tH
     have z0h : z2 ≠ 1 := fun h0 => z0l.2 (by
       have z19 : tH⁻¹ = tH := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using ht2)
       exact (mul_eq_one_iff_eq_inv.mp h0).trans z19)
     have z0j : z2 ^ 2 = 1 := by dsimp [z2]; rw [(hct e1).mul_pow, z0m, ht2, one_mul]
     have z1i : yH * z2 * yH⁻¹ = (yH * e1 * yH⁻¹) * tH := by
       dsimp [z2]
       calc yH * (e1 * tH) * yH⁻¹ = (yH * e1 * yH⁻¹) * (yH * tH * yH⁻¹) := by group
         _ = (yH * e1 * yH⁻¹) * tH := by rw [M2.mpr (hct yH)]
     have z1f : yH ^ 2 * z2 * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by
       dsimp [z2]
       calc yH ^ 2 * (e1 * tH) * (yH ^ 2)⁻¹ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * (yH ^ 2 * tH * (yH ^ 2)⁻¹) := by group
         _ = (yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH := by rw [M2.mpr (hct (yH ^ 2))]
     have z0g : Commute z2 (yH * z2 * yH⁻¹) := by
       rw [z1i]; dsimp [z2]
       change (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH)
       calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) = e1 * (tH * (yH * e1 * yH⁻¹)) * tH := by group
         _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH := by rw [(hct _).eq.symm]
         _ = (e1 * (yH * e1 * yH⁻¹)) * (tH * tH) := by group
         _ = ((yH * e1 * yH⁻¹) * e1) * (tH * tH) := by rw [z0k.eq]
         _ = (yH * e1 * yH⁻¹) * (e1 * tH) * tH := by group
         _ = (yH * e1 * yH⁻¹) * (tH * e1) * tH := by rw [(hct e1).eq]
         _ = ((yH * e1 * yH⁻¹) * tH) * (e1 * tH) := by group
     have z0i : z2 * (yH * z2 * yH⁻¹) * (yH ^ 2 * z2 * (yH ^ 2)⁻¹) = 1 := by
       rw [z1i, z1f]; dsimp [z2]
       calc (e1 * tH) * ((yH * e1 * yH⁻¹) * tH) * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH)
           = e1 * (tH * (yH * e1 * yH⁻¹)) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by group
         _ = e1 * ((yH * e1 * yH⁻¹) * tH) * tH * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [(hct _).eq.symm]
         _ = e1 * (yH * e1 * yH⁻¹) * tH ^ 2 * ((yH ^ 2 * e1 * (yH ^ 2)⁻¹) * tH) := by rw [pow_two tH]; group
         _ = (e1 * (yH * e1 * yH⁻¹) * (yH ^ 2 * e1 * (yH ^ 2)⁻¹)) * tH := by rw [ht2]; group
         _ = 1 := by rw [hpt, ← pow_two, ht2]
     exact z0H z2 z0h z0j z0g z0i
 have zd (r : R) (hr : r ∈ C0) : r.1 = 1 ∨ r.1 = tH := by
   have za : C0 = zpowers (⟨tH, z16⟩ : R) :=
     (eq_of_le_of_card_ge (zpowers_le.mpr z14) (by
       rw [card_zpowers, orderOf_mk, z0J]; exact zc)).symm
   have z0E : r ∈ zpowers (⟨tH, z16⟩ : R) := za ▸ hr
   obtain ⟨i, hi⟩ := z0E
   exact eq_one_or_eq_of_mem_of_card_eq_two (by rw [card_zpowers, z0J]) (mem_zpowers tH)
     z18 ⟨i, congrArg val hi⟩
 have zr : ∀ r ∈ R, r = 1 ∨ r = tH ∨ r = a ∨ r = a * tH ∨
     r = b ∨ r = b * tH ∨ r = c' ∨ r = c' * tH := by
   intro r hr
   let rR : R := ⟨r, hr⟩
   have zL : b * a * b⁻¹ = a * tH := by
     apply mul_right_cancel (b := b)
     calc b * a * b⁻¹ * b = b * a := inv_mul_cancel_right _ _
       _ = a * b * tH := hba
       _ = a * (b * tH) := mul_assoc _ _ _
       _ = a * (tH * b) := by rw [(hct b).eq]
       _ = a * tH * b := (mul_assoc _ _ _).symm
   have zZ : a * b * a⁻¹ = b * tH := by
     apply mul_right_cancel (b := a)
     calc a * b * a⁻¹ * a = a * b := inv_mul_cancel_right _ _
       _ = c' := rfl
       _ = c' * tH * tH := by rw [mul_assoc, ← pow_two, ht2, mul_one]
       _ = b * a * tH := by rw [← hba]
       _ = b * (a * tH) := mul_assoc _ _ _
       _ = b * (tH * a) := by rw [(hct a).eq]
       _ = b * tH * a := (mul_assoc _ _ _).symm
   have z03 : c' * a * c'⁻¹ = a * tH := by
     rw [z0b]; apply mul_right_cancel (b := c')
     rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, zT, mul_assoc, ← pow_two, ht2, mul_one]
   have z04 : c' * b * c'⁻¹ = b * tH := by
     rw [z0c]; apply mul_right_cancel (b := c')
     rw [inv_mul_cancel_right, mul_assoc, (hct c').eq.symm, ← mul_assoc, z05]
   rcases z0Y rR (mem_top rR) with hra | hra <;>
     rcases z10 rR (mem_top rR) with hrb | hrb
   · have z0V : rR ∈ C0 := ⟨M2.mp hra, M2.mp hrb⟩
     rcases zd rR z0V with h1 | ht
     · exact Or.inl h1
     · exact Or.inr (Or.inl ht)
   · have z0V : aR⁻¹ * rR ∈ C0 := by
       refine ⟨?_, ?_⟩
       · change (a⁻¹ * r) * a = a * (a⁻¹ * r)
         have h1 := M2.mp hra
         calc a⁻¹ * r * a = a⁻¹ * (r * a) := mul_assoc _ _ _
           _ = a⁻¹ * (a * r) := by rw [h1]
           _ = a * (a⁻¹ * r) := by group
       · change (a⁻¹ * r) * b = b * (a⁻¹ * r)
         have h1 : r * b = b * tH * r := M2.mp hrb
         have h2 : a * b = b * tH * a := M2.mp zZ
         apply mul_left_cancel (a := a)
         calc a * (a⁻¹ * r * b) = r * b := by group
           _ = b * tH * r := h1
           _ = (a * b * a⁻¹) * r := by rw [zZ]
           _ = a * (b * (a⁻¹ * r)) := by group
     rcases zd (aR⁻¹ * rR) z0V with h1 | ht
     · right; right; left
       have h0 : a⁻¹ * r = 1 := h1
       calc r = a * (a⁻¹ * r) := by group
         _ = a := by rw [h0, mul_one]
     · right; right; right; left
       have h0 : a⁻¹ * r = tH := ht
       calc r = a * (a⁻¹ * r) := by group
         _ = a * tH := by rw [h0]
   · have z0V : (⟨b, zY⟩ : R)⁻¹ * rR ∈ C0 := by
       refine ⟨?_, ?_⟩
       · change (b⁻¹ * r) * a = a * (b⁻¹ * r)
         have h1 : r * a = a * tH * r := M2.mp hra
         apply mul_left_cancel (a := b)
         calc b * (b⁻¹ * r * a) = r * a := by group
           _ = a * tH * r := h1
           _ = (b * a * b⁻¹) * r := by rw [zL]
           _ = b * (a * (b⁻¹ * r)) := by group
       · change (b⁻¹ * r) * b = b * (b⁻¹ * r)
         have h1 := M2.mp hrb
         calc b⁻¹ * r * b = b⁻¹ * (r * b) := mul_assoc _ _ _
           _ = b⁻¹ * (b * r) := by rw [h1]
           _ = b * (b⁻¹ * r) := by group
     rcases zd ((⟨b, zY⟩ : R)⁻¹ * rR) z0V with h1 | ht
     · right; right; right; right; left
       have h0 : b⁻¹ * r = 1 := h1
       calc r = b * (b⁻¹ * r) := by group
         _ = b := by rw [h0, mul_one]
     · right; right; right; right; right; left
       have h0 : b⁻¹ * r = tH := ht
       calc r = b * (b⁻¹ * r) := by group
         _ = b * tH := by rw [h0]
   · have z0V : (⟨c', z09⟩ : R)⁻¹ * rR ∈ C0 := by
       refine ⟨?_, ?_⟩
       · change (c'⁻¹ * r) * a = a * (c'⁻¹ * r)
         have h1 : r * a = a * tH * r := M2.mp hra
         apply mul_left_cancel (a := c')
         calc c' * (c'⁻¹ * r * a) = r * a := by group
           _ = a * tH * r := h1
           _ = (c' * a * c'⁻¹) * r := by rw [z03]
           _ = c' * (a * (c'⁻¹ * r)) := by group
       · change (c'⁻¹ * r) * b = b * (c'⁻¹ * r)
         have h1 : r * b = b * tH * r := M2.mp hrb
         apply mul_left_cancel (a := c')
         calc c' * (c'⁻¹ * r * b) = r * b := by group
           _ = b * tH * r := h1
           _ = (c' * b * c'⁻¹) * r := by rw [z04]
           _ = c' * (b * (c'⁻¹ * r)) := by group
     rcases zd ((⟨c', z09⟩ : R)⁻¹ * rR) z0V with h1 | ht
     · right; right; right; right; right; right; left
       have h0 : c'⁻¹ * r = 1 := h1
       calc r = c' * (c'⁻¹ * r) := by group
         _ = c' := by rw [h0, mul_one]
     · right; right; right; right; right; right; right
       have h0 : c'⁻¹ * r = tH := ht
       calc r = c' * (c'⁻¹ * r) := by group
         _ = c' * tH := by rw [h0]
 have zt : card R ≤ 8 := by
   let S : Finset H := {1, tH, a, a * tH, b, b * tH, c', c' * tH}
   have zz : S.card ≤ 8 := by
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
     exact (Finset.card_insert_le _ _).trans (by simp)
   let f : R → S := fun r => ⟨r.1, by
     dsimp [S]
     simp only [Finset.mem_insert, Finset.mem_singleton]
     exact zr r.1 r.2⟩
   have z0o : Function.Injective f := fun a b he => ext (show (f a).1 = (f b).1 from congrArg val he)
   exact (card_le_card_of_injective f z0o).trans (by simpa [card_coe_set_eq] using zz)
 have zw : card R ≠ 4 := by
   intro h4
   have zx : ∀ u v : R, u * v = v * u := by
     have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
     have zC := zp.center_nontrivial
     have zB : 2 ∣ card (center R) :=
       (zp.to_subgroup (center R)).card_eq_or_dvd.resolve_left
         (fun h1 => (not_nontrivial_iff_subsingleton.mpr (card_eq_one_iff_unique.mp h1).1) zC)
     have zo : card (R ⧸ center R) ≤ 2 := by
       have h1 := M5 (center R)
       rw [h4] at h1
       have h2 : 2 ≤ card (center R) := le_of_dvd card_pos zB
       by_contra! hgt
       have z0F : 3 * 2 ≤ card (R ⧸ center R) * card (center R) :=
         Nat.mul_le_mul hgt h2
       omega
     have : IsCyclic (R ⧸ center R) := by
       have z0O : 0 < card (R ⧸ center R) := card_pos
       rcases (show card (R ⧸ center R) = 1 ∨ card (R ⧸ center R) = 2 by omega) with h1 | h2
       · have : Subsingleton (R ⧸ center R) := (card_eq_one_iff_unique.mp h1).1
         exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
       · exact isCyclic_of_prime_card h2
     obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := R ⧸ center R)
     obtain ⟨x0, hx0⟩ := M6 (center R) g0
     intro u v
     obtain ⟨iu, hiu⟩ := hg0 (mk' (center R) u)
     obtain ⟨iv, hiv⟩ := hg0 (mk' (center R) v)
     have z0v : g0 ^ iu = mk' (center R) u := hiu
     have z0x : g0 ^ iv = mk' (center R) v := hiv
     have hzu : (x0 ^ iu)⁻¹ * u ∈ center R := (eq_one_iff _).mp (by
       change mk' (center R) ((x0 ^ iu)⁻¹ * u) = 1
       rw [map_mul, map_inv, map_zpow, hx0, z0v, inv_mul_cancel])
     have hzv : (x0 ^ iv)⁻¹ * v ∈ center R := (eq_one_iff _).mp (by
       change mk' (center R) ((x0 ^ iv)⁻¹ * v) = 1
       rw [map_mul, map_inv, map_zpow, hx0, z0x, inv_mul_cancel])
     let zu := (x0 ^ iu)⁻¹ * u
     let zv := (x0 ^ iv)⁻¹ * v
     have z1a : u = x0 ^ iu * zu := by dsimp [zu]; group
     have z1b : v = x0 ^ iv * zv := by dsimp [zv]; group
     have h1 : x0 ^ iu * x0 ^ iv = x0 ^ iv * x0 ^ iu := by rw [← zpow_add, ← zpow_add, add_comm]
     have h2 := mem_center_iff.mp hzu (x0 ^ iv)
     have h3 := mem_center_iff.mp hzv (x0 ^ iu)
     have h4 := mem_center_iff.mp hzu zv
     rw [z1a, z1b]
     calc x0 ^ iu * zu * (x0 ^ iv * zv) = x0 ^ iu * (zu * x0 ^ iv) * zv := by group
       _ = x0 ^ iu * (x0 ^ iv * zu) * zv := by rw [h2.symm]
       _ = (x0 ^ iu * x0 ^ iv) * (zu * zv) := by group
       _ = (x0 ^ iv * x0 ^ iu) * (zv * zu) := by rw [h1, h4.symm]
       _ = x0 ^ iv * (x0 ^ iu * zv) * zu := by group
       _ = x0 ^ iv * (zv * x0 ^ iu) * zu := by rw [h3]
       _ = x0 ^ iv * zv * (x0 ^ iu * zu) := by group
   have zN := congrArg val (zx aR ⟨b, zY⟩)
   change a * b = b * a at zN
   rw [hba] at zN
   have zO : c' = c' * tH := zN
   exact z18 (mul_left_cancel (a := c') (by simpa using zO.symm))
 have zq : card R = 8 := by
   obtain ⟨k, hk⟩ := zp.exists_card_eq
   have h4 : 4 ≤ 2 ^ k := hk ▸ le_of_dvd card_pos z5
   have h8 : 2 ^ k ≤ 8 := hk ▸ zt
   have hk3 : k = 3 := by
     have z0B : k < 4 := by
       by_contra! hge
       have : 16 ≤ 2 ^ k := le_trans (by decide : 16 ≤ 2 ^ 4) (pow_le_pow_right (by decide) hge)
       omega
     have z0A : 2 ≤ k := by
       by_contra! hlt
       interval_cases k <;> omega
     rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
     · exfalso; exact zw (by simpa using hk)
     · rfl
   rw [hk, hk3]; rfl
 exact q12 hrH R zp z0J z0K z17 zl z4 zy
   aR.2 zM zP zQ zr zq
private lemma card_centralizer_ne_six {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
   [Nontrivial G] (h : HasDistinctConjClassSizes G)
   (hs : ∃ a b c : ℕ, card G = 2 ^ a * 3 ^ b * 5 ^ c)
   (za : 3600 ∣ card G) (x : G) :
   card (centralizer ({x} : Set G)) ≠ 6 := by
 classical
 intro hc
 have zO : 3600 ≤ card G := le_of_dvd card_pos za
 have hx1 : x ≠ 1 := by
   rintro rfl
   have z1G : centralizer ({1} : Set G) = ⊤ := by
     rw [centralizer_eq_top_iff_subset]; simp
   rw [z1G, card_top] at hc; omega
 have hox : orderOf x = 6 := orderOf_eq_of_card_centralizer_eq_mul_primes h hx1
   prime_two prime_three (by decide) hc
 let y : G := x ^ 2
 let t : G := x ^ 3
 have hoy : orderOf y = 3 := by
   rw [show y = x ^ 2 from rfl, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0)
     (hox ▸ (by decide : 2 ∣ 6)), hox]
 have hot : orderOf t = 2 := by
   rw [show t = x ^ 3 from rfl, orderOf_pow_of_dvd (by decide : (3 : ℕ) ≠ 0)
     (hox ▸ (by decide : 3 ∣ 6)), hox]
 have hyt : Commute y t := (Commute.refl x).pow_pow 2 3
 have z1W : x = y ^ 2 * t := by
   change x = (x ^ 2) ^ 2 * x ^ 3
   rw [← pow_mul, ← pow_add, show 2 * 2 + 3 = 6 + 1 by rfl, pow_succ,
     show x ^ 6 = 1 from hox ▸ M4 x, one_mul]
 let Cy := centralizer ({y} : Set G)
 let Ct := centralizer ({t} : Set G)
 let Cx := centralizer ({x} : Set G)
 have zD : Cx = Cy ⊓ Ct := by
   apply le_antisymm
   · intro g hg
     have hgx : Commute g x := mem_centralizer_singleton_iff.mp hg
     exact ⟨mem_centralizer_singleton_iff.mpr (hgx.pow_right 2),
       mem_centralizer_singleton_iff.mpr (hgx.pow_right 3)⟩
   · rintro g ⟨hgy, hgt⟩
     apply mem_centralizer_singleton_iff.mpr; rw [z1W]
     exact ((show Commute g y from mem_centralizer_singleton_iff.mp hgy).pow_right 2).mul_right
       (mem_centralizer_singleton_iff.mp hgt)
 have ze : ¬ 4 ∣ card Cy :=
   prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 prime_two prime_three (by decide) hc
 have zs : ¬ 9 ∣ card Ct :=
   prime_sq_not_dvd_centralizer_pow_of_semiprime h hx1 prime_three prime_two (by decide)
     (by rwa [mul_comm])
 have zu : 9 ∣ card Cy :=
   prime_sq_dvd_centralizer_of_prime_sq_dvd prime_three hoy
     ((by decide : 3 ^ 2 ∣ 3600).trans za)
 have z1w : t ∈ Cy := mem_centralizer_singleton_iff.mpr hyt.eq.symm
 have z1Z : y ∈ Cy := mem_centralizer_singleton_iff.mpr rfl
 have zn : ¬ 5 ∣ card Cy :=
   q1V h hc hoy hot hyt zD ze
 have zk : ¬ 5 ∣ card Ct :=
   q1W h hc hoy hot hyt zD zs
 let M := q1F G 2
 have : M.Normal := q1H 2
 have zQ : IsPGroup 2 M := q1G 2
 have zV : M ⊓ Cy = ⊥ := by
   let tCy : Cy := ⟨t, z1w⟩
   have z1b : orderOf tCy = 2 := (orderOf_mk _ _).trans hot
   have z1x : tCy ≠ 1 := fun he => by rw [he, orderOf_one] at z1b; omega
   have z1m : IsPGroup 2 (zpowers tCy) :=
     IsPGroup.of_card (n := 1) (by rw [card_zpowers, z1b, pow_one])
   obtain ⟨P2y, z04⟩ := z1m.exists_le_sylow
   have z05 : card (P2y : Subgroup Cy) = 2 := by
     obtain ⟨n, hn⟩ := P2y.isPGroup'.exists_card_eq
     have hd : 2 ^ n ∣ card Cy := hn ▸ P2y.1.card_subgroup_dvd_card
     have hge : 2 ≤ 2 ^ n := by
       have := card_le_of_le z04; rwa [card_zpowers, z1b, hn] at this
     have hn0 : n ≠ 0 := by rintro rfl; simp at hge
     have z18 : n < 2 := by by_contra! h2; exact ze ((show 4 ∣ 2 ^ n from pow_dvd_pow 2 h2).trans hd)
     rw [hn, show n = 1 by omega, pow_one]
   let MC : Subgroup Cy := M.subgroupOf Cy
   have zR : IsPGroup 2 MC := zQ.of_injective
     { toFun := fun u => ⟨u.1.1, u.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
     (fun _ _ he => ext (ext (congrArg (fun u : M => u.1) he)))
   have zU : MC.Normal := normal_subgroupOf
   obtain ⟨k, hk⟩ := zR.exists_card_eq
   have z11 : k < 2 := by
     by_contra! h2; exact ze ((show 4 ∣ 2 ^ k from pow_dvd_pow 2 h2).trans (hk ▸ MC.card_subgroup_dvd_card))
   have zS : MC = ⊥ := by
     by_cases hk0 : k = 0
     · exact eq_bot_of_card_eq MC (by simpa [hk0] using hk)
     · exfalso
       have zT : card MC = 2 := by rw [hk, show k = 1 by omega, pow_one]
       have : Nontrivial MC := Finite.one_lt_card_iff_nontrivial.mp (by omega)
       obtain ⟨u, hu1⟩ := exists_ne (1 : MC)
       have huZ : u.1 ∈ center Cy := by
         apply mem_center_iff.mpr; intro c
         have z0E : c * u.1 * c⁻¹ ∈ MC := zU.conj_mem u.1 u.2 c
         have z17 : c * u.1 * c⁻¹ ≠ 1 := fun h1 => hu1 (ext (by
           calc u.1 = c⁻¹ * (c * u.1 * c⁻¹) * c := by group
             _ = 1 := by rw [h1]; group))
         exact M2.mp ((eq_one_or_eq_of_mem_of_card_eq_two zT u.2
           (fun h => hu1 (ext h)) z0E).resolve_left z17)
       have hou : orderOf u.1 = 2 := by
         have hd := orderOf_dvd_natCard u; rw [zT, ← orderOf_coe] at hd
         exact ((dvd_prime prime_two).mp hd).resolve_left
           (mt orderOf_eq_one_iff.mp (fun h => hu1 (ext h)))
       obtain ⟨Pu, hPu⟩ := (IsPGroup.of_card (p := 2) (G := zpowers u.1) (n := 1)
         (by rw [card_zpowers, hou, pow_one])).exists_le_sylow
       obtain ⟨c, hcP⟩ := MulAction.exists_smul_eq Cy Pu P2y
       have z1L : u.1 ∈ (P2y : Subgroup Cy) := by
         have z14 : c * u.1 * c⁻¹ ∈ ((c • Pu : Sylow 2 Cy) : Set Cy) := by
           rw [Sylow.coe_smul]; exact ⟨u.1, hPu (mem_zpowers u.1), rfl⟩
         rw [hcP, mem_center_iff.mp huZ c, mul_inv_cancel_right] at z14; exact z14
       have hut : u.1 = tCy := (eq_one_or_eq_of_mem_of_card_eq_two z05
         (z04 (mem_zpowers tCy)) z1x z1L).resolve_left (fun h => hu1 (ext h))
       have htZ : tCy ∈ center Cy := hut ▸ huZ
       have zF : Cy ≤ Cx := fun g hg => by
         rw [zD]
         exact ⟨hg, mem_centralizer_singleton_iff.mpr
           (congrArg val (mem_center_iff.mp htZ ⟨g, hg⟩))⟩
       exact (by decide : ¬ 9 ∣ 6) (zu.trans (hc ▸ card_dvd_of_le zF))
   apply eq_bot_iff.mpr; intro g ⟨hgM, z0M⟩
   have : (⟨g, z0M⟩ : Cy) ∈ MC := hgM
   rw [zS] at this; exact congrArg val this
 let q := mk' M
 let z2 := G ⧸ M
 have z1q : q01 z2 := q1o (q1n h) M
 have zX : q1F z2 2 = ⊥ := q1I 2
 have zM : ∀ p : ℕ, p.Prime → p ∣ card z2 → p = 2 ∨ p = 3 ∨ p = 5 := by
   intro p hp z1n
   obtain ⟨a, b, c, z0r⟩ := hs
   have hd : p ∣ 2 ^ a * 3 ^ b * 5 ^ c := z0r ▸ z1n.trans M.card_quotient_dvd_card
   by_contra z19
   exact not_dvd_smooth hp (fun h1 => z19 (Or.inl h1)) (fun h1 => z19 (Or.inr (Or.inl h1)))
     (fun h1 => z19 (Or.inr (Or.inr h1))) a b c hd
 have z8 : 25 ∣ card z2 := by
   have z0y := M5 M
   obtain ⟨m, hm⟩ := zQ.exists_card_eq
   have z7 : 25 ∣ card G := (by decide : 25 ∣ 3600).trans za
   rw [z0y, hm] at z7
   exact (show Coprime 25 (2 ^ m) from (by decide : Coprime 25 2).pow_right m).dvd_of_dvd_mul_right z7
 let z28 := q y
 let z27 := q t
 have z25 : Commute z28 z27 := by
   change q y * q t = q t * q y; rw [← map_mul, ← map_mul, hyt.eq]
 have zW : ¬ 3 ∣ card M := by
   obtain ⟨m, hm⟩ := zQ.exists_card_eq; rw [hm]
   intro zc; exact (by decide : ¬ 3 ∣ 2) (prime_three.dvd_of_dvd_pow zc)
 have z1l : orderOf z28 = 3 := by
   have hd := orderOf_map_dvd q y; rw [hoy] at hd
   refine ((dvd_prime prime_three).mp hd).resolve_left fun h1 => ?_
   have hyM : y ∈ M := (eq_one_iff y).mp (orderOf_eq_one_iff.mp h1)
   have z21 : y ∈ M ⊓ Cy := ⟨hyM, z1Z⟩
   rw [zV] at z21
   have hy1 : y = 1 := z21
   rw [hy1, orderOf_one] at hoy; omega
 have z1e : orderOf z27 = 2 := by
   have hd := orderOf_map_dvd q t; rw [hot] at hd
   refine ((dvd_prime prime_two).mp hd).resolve_left fun h1 => ?_
   have htM : t ∈ M := (eq_one_iff t).mp (orderOf_eq_one_iff.mp h1)
   have z1C : t ∈ M ⊓ Cy := ⟨htM, z1w⟩
   rw [zV] at z1C
   have ht1 : t = 1 := z1C
   rw [ht1, orderOf_one] at hot; omega
 let z1 := centralizer ({z28} : Set z2)
 let z0 := centralizer ({z27} : Set z2)
 have zE : card z1 = card Cy := by
   let : Fact (Nat.Prime 3) := ⟨prime_three⟩
   have h1 := q08 M zW hoy
   rw [zV, card_bot, mul_one] at h1; exact h1
 have zo : ¬ 5 ∣ card z1 := zE ▸ zn
 have zB : card (z1 ⊓ z0 : Subgroup z2) = 6 := by
   let : Fact (Nat.Prime 3) := ⟨prime_three⟩
   let φ : Cy →* z1 :=
     { toFun := fun c => ⟨q c.1, mem_centralizer_singleton_iff.mpr (by
         have hc' := mem_centralizer_singleton_iff.mp c.2
         change q c.1 * q y = q y * q c.1; rw [← map_mul, ← map_mul, hc'])⟩
       map_one' := ext (map_one q), map_mul' := fun a b => ext (map_mul q a.1 b.1) }
   have hφ_inj : Function.Injective φ := fun a b hab => by
     have h1 : q (a.1 * b.1⁻¹) = 1 := by
       rw [map_mul, map_inv, show q a.1 = q b.1 from congrArg val hab, mul_inv_cancel]
     have h2 : a.1 * b.1⁻¹ ∈ M ⊓ Cy := ⟨(eq_one_iff _).mp h1, Cy.mul_mem a.2 (Cy.inv_mem b.2)⟩
     rw [zV] at h2; exact ext (mul_inv_eq_one.mp h2)
   have hφ_surj : Function.Surjective φ := fun b => by
     obtain ⟨g, hg⟩ := M6 M b.1
     obtain ⟨m, hmM, hmg⟩ := q1w M zW hoy (hg.symm ▸ b.2)
     refine ⟨⟨m * g, hmg⟩, ext ?_⟩
     change q (m * g) = b.1; rw [map_mul, show q m = 1 from (eq_one_iff m).mpr hmM, one_mul, hg]
   let e : Cy ≃* z1 := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
   rw [← hc]; apply card_congr
   exact
     { toFun := fun u => ⟨(e.symm ⟨u.1, u.2.1⟩).1, by
         change (e.symm ⟨u.1, u.2.1⟩).1 ∈ Cx; rw [zD]
         refine ⟨(e.symm ⟨u.1, u.2.1⟩).2, mem_centralizer_singleton_iff.mpr ?_⟩
         have h1 : e (e.symm ⟨u.1, u.2.1⟩ * ⟨t, z1w⟩) = e (⟨t, z1w⟩ * e.symm ⟨u.1, u.2.1⟩) := by
           rw [map_mul, map_mul, e.apply_symm_apply]
           exact ext (mem_centralizer_singleton_iff.mp u.2.2)
         exact congrArg val (e.injective h1)⟩
       invFun := fun v => ⟨q v.1,
         mem_centralizer_singleton_iff.mpr (by
           have hv := mem_centralizer_singleton_iff.mp (show v.1 ∈ Cy ⊓ Ct from zD ▸ v.2).1
           change q v.1 * q y = q y * q v.1; rw [← map_mul, ← map_mul, hv]),
         mem_centralizer_singleton_iff.mpr (by
           have hv := mem_centralizer_singleton_iff.mp (show v.1 ∈ Cy ⊓ Ct from zD ▸ v.2).2
           change q v.1 * q t = q t * q v.1; rw [← map_mul, ← map_mul, hv])⟩
       left_inv := fun u => ext (show q (e.symm ⟨u.1, u.2.1⟩).1 = u.1 from
         congrArg val (e.apply_symm_apply ⟨u.1, u.2.1⟩))
       right_inv := fun v => ext (show (e.symm ⟨q v.1, _⟩).1 = v.1 from
         congrArg val (e.symm_apply_apply ⟨v.1, (show v.1 ∈ Cy ⊓ Ct from zD ▸ v.2).1⟩)) }
 have z22 : z28 ∈ z0 := mem_centralizer_singleton_iff.mpr z25.eq
 have zt : ¬ 9 ∣ card z0 := by
   intro h9
   have zr := prime_sq_dvd_centralizer_of_prime_sq_dvd prime_three
     (x := (⟨z28, z22⟩ : z0)) ((orderOf_mk _ _).trans z1l) h9
   have z0B : card (centralizer ({(⟨z28, z22⟩ : z0)} : Set z0)) = 6 := by
     rw [← zB]; apply card_congr
     exact
       { toFun := fun u => ⟨u.1.1, mem_centralizer_singleton_iff.mpr
           (congrArg val (mem_centralizer_singleton_iff.mp u.2)), u.1.2⟩
         invFun := fun v => ⟨⟨v.1, v.2.2⟩, mem_centralizer_singleton_iff.mpr
           (ext (mem_centralizer_singleton_iff.mp v.2.1))⟩
         left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   rw [z0B] at zr; exact (by decide : ¬ 9 ∣ 6) zr
 have zl : ¬ 5 ∣ card z0 := by
   intro h5
   obtain ⟨Tbar, e5, z0H, z07, z09, z08⟩ :=
     q0P z1l z1e z25 zB zt h5
   exact zk (q16 M zQ hoy hot hyt zV
     Tbar z0H z07 z09 z08)
 let : Fact (Nat.Prime 3) := ⟨prime_three⟩
 let : Fact (Nat.Prime 5) := ⟨by decide⟩
 let U := q1F z2 3
 let V := q1F z2 5
 have : U.Normal := q1H 3
 have : V.Normal := q1H 5
 have hU3 : IsPGroup 3 U := q1G 3
 have hV5 : IsPGroup 5 V := q1G 5
 let F := U ⊔ V
 have : F.Normal := q1P U V
 have zv : centralizer (F : Set z2) ≤ F :=
   q0n zM zX
 have z0h : ∀ u ∈ U, ∀ v ∈ V, u * v = v * u := by
   intro u hu v hv
   have z14 : u * v * u⁻¹ * v⁻¹ ∈ U ⊓ V := ⟨by
     have h1 : v * u⁻¹ * v⁻¹ ∈ U := Subgroup.Normal.conj_mem ‹U.Normal› u⁻¹ (U.inv_mem hu) v
     have heq : u * v * u⁻¹ * v⁻¹ = u * (v * u⁻¹ * v⁻¹) := by group
     rw [heq]; exact U.mul_mem hu h1,
     V.mul_mem (Subgroup.Normal.conj_mem ‹V.Normal› v hv u) (V.inv_mem hv)⟩
   have z0v : U ⊓ V = ⊥ := by
     apply eq_bot_iff.mpr; intro a ⟨ha1, ha2⟩
     obtain ⟨k1, hk1⟩ := q1j hU3 ⟨a, ha1⟩
     obtain ⟨k2, hk2⟩ := q1j hV5 ⟨a, ha2⟩
     rw [orderOf_mk] at hk1 hk2
     have z0F : (3 ^ k1).Coprime (5 ^ k2) := ((by decide : Coprime 3 5).pow_left k1).pow_right k2
     have h1 : orderOf a = 1 := (by rw [← hk1, ← hk2, Nat.gcd_self] : orderOf a = Nat.gcd (3 ^ k1) (5 ^ k2)).trans z0F
     exact orderOf_eq_one_iff.mp h1
   rw [z0v] at z14
   have h1 : u * v * u⁻¹ * v⁻¹ = 1 := z14
   calc u * v = (u * v * u⁻¹ * v⁻¹) * (v * u) := by group
     _ = v * u := by rw [h1, one_mul]
 have zz : ∀ v : V, z27 * v.1 * z27⁻¹ = v.1 → v = 1 := by
   intro v hv
   have z1S : v.1 ∈ z0 := mem_centralizer_singleton_iff.mpr (M2.mp hv).symm
   obtain ⟨k, hk⟩ := q1j hV5 v
   rcases k with _ | k
   · exact orderOf_eq_one_iff.mp (by simpa using hk)
   · exfalso
     have zm : 5 ∣ orderOf v.1 := by rw [orderOf_coe, hk]; exact dvd_pow_self 5 (succ_ne_zero k)
     exact zl (zm.trans (by have := orderOf_dvd_natCard (⟨v.1, z1S⟩ : z0); rwa [orderOf_mk] at this))
 have zA : ∀ v : V, z28 * v.1 * z28⁻¹ = v.1 → v = 1 := by
   intro v hv
   have z1T : v.1 ∈ z1 := mem_centralizer_singleton_iff.mpr (M2.mp hv).symm
   obtain ⟨k, hk⟩ := q1j hV5 v
   rcases k with _ | k
   · exact orderOf_eq_one_iff.mp (by simpa using hk)
   · exfalso
     have zm : 5 ∣ orderOf v.1 := by rw [orderOf_coe, hk]; exact dvd_pow_self 5 (succ_ne_zero k)
     exact zo (zm.trans (by have := orderOf_dvd_natCard (⟨v.1, z1T⟩ : z1); rwa [orderOf_mk] at this))
 have z0l : (∀ v : V, z27 * v.1 * z27⁻¹ = v.1⁻¹) ∧ (∀ a b : V, a * b = b * a) := by
   let τV : MulAut V := MulAut.conjNormal (H := V) z27
   have hτV2 (v : V) : τV (τV v) = v := by
     apply ext; change z27 * (z27 * v.1 * z27⁻¹) * z27⁻¹ = v.1
     have h1 : z27 * (z27 * v.1 * z27⁻¹) * z27⁻¹ = z27 ^ 2 * v.1 * (z27 ^ 2)⁻¹ := by rw [pow_two]; group
     rw [h1, show z27 ^ 2 = 1 from z1e ▸ M4 z27]; group
   have hτ := q1c τV hτV2 (fun v hv => zz v (congrArg val hv))
   exact ⟨fun v => congrArg val (hτ.1 v), hτ.2⟩
 have z0g : card (U ⊓ z0 : Subgroup z2) = 1 ∨ card (U ⊓ z0 : Subgroup z2) = 3 := by
   have zd : IsPGroup 3 (U ⊓ z0 : Subgroup z2) :=
     hU3.of_injective (inclusion inf_le_left) (Subgroup.inclusion_injective _)
   obtain ⟨k, hk⟩ := zd.exists_card_eq
   have z11 : k < 2 := by
     by_contra! h2
     exact zt ((show 3 ^ 2 ∣ 3 ^ k from pow_dvd_pow 3 h2).trans (hk ▸ card_dvd_of_le inf_le_right))
   rcases k with _ | k
   · left; rw [hk, pow_zero]
   · right; rw [hk, show k + 1 = 1 by omega, pow_one]
 rcases z0g with z0e | z0f
 ·
   have z0i : (∀ u : U, z27 * u.1 * z27⁻¹ = u.1⁻¹) ∧ (∀ a b : U, a * b = b * a) := by
     let τU : MulAut U := MulAut.conjNormal (H := U) z27
     have hτU2 (u : U) : τU (τU u) = u := by
       apply ext; change z27 * (z27 * u.1 * z27⁻¹) * z27⁻¹ = u.1
       have h1 : z27 * (z27 * u.1 * z27⁻¹) * z27⁻¹ = z27 ^ 2 * u.1 * (z27 ^ 2)⁻¹ := by rw [pow_two]; group
       rw [h1, show z27 ^ 2 = 1 from z1e ▸ M4 z27]; group
     have z0L : ∀ u : U, τU u = u → u = 1 := fun u hu => by
       have z14 : u.1 ∈ U ⊓ z0 := ⟨u.2, mem_centralizer_singleton_iff.mpr
         (M2.mp (congrArg val hu)).symm⟩
       rw [eq_bot_of_card_eq _ z0e] at z14; exact ext z14
     have hτ := q1c τU hτU2 z0L
     exact ⟨fun u => congrArg val (hτ.1 u), hτ.2⟩
   have zI : ∀ f ∈ F, z27 * f * z27⁻¹ = f⁻¹ := fun f hf => by
     obtain ⟨u, hu, v, hv, rfl⟩ := q2i U V hf
     calc z27 * (u * v) * z27⁻¹ = (z27 * u * z27⁻¹) * (z27 * v * z27⁻¹) := by group
       _ = u⁻¹ * v⁻¹ := by rw [z0i.1 ⟨u, hu⟩, z0l.1 ⟨v, hv⟩]
       _ = (v * u)⁻¹ := (mul_inv_rev v u).symm
       _ = (u * v)⁻¹ := by rw [z0h u hu v hv]
   have zG : ∀ a ∈ F, ∀ b ∈ F, a * b = b * a := fun a ha b hb => by
     obtain ⟨u1, hu1, v1, hv1, rfl⟩ := q2i U V ha
     obtain ⟨u2, hu2, v2, hv2, rfl⟩ := q2i U V hb
     have z1I : u1 * u2 = u2 * u1 := congrArg val (z0i.2 ⟨u1, hu1⟩ ⟨u2, hu2⟩)
     have z1Q : v1 * v2 = v2 * v1 := congrArg val (z0l.2 ⟨v1, hv1⟩ ⟨v2, hv2⟩)
     calc u1 * v1 * (u2 * v2) = u1 * (v1 * u2) * v2 := by group
       _ = u1 * (u2 * v1) * v2 := by rw [z0h u2 hu2 v1 hv1]
       _ = (u1 * u2) * (v1 * v2) := by group
       _ = (u2 * u1) * (v2 * v1) := by rw [z1I, z1Q]
       _ = u2 * (u1 * v2) * v1 := by group
       _ = u2 * (v2 * u1) * v1 := by rw [z0h u1 hu1 v2 hv2]
       _ = u2 * v2 * (u1 * v1) := by group
   have zK : ¬ 2 ∣ card F := q1U prime_two
     (by obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]; intro h2; exact (by decide : ¬ 2 ∣ 3) (prime_two.dvd_of_dvd_pow h2))
     (by obtain ⟨k, hk⟩ := hV5.exists_card_eq; rw [hk]; intro h2; exact (by decide : ¬ 2 ∣ 5) (prime_two.dvd_of_dvd_pow h2))
   have zL : ∀ g : z2, ∃ f ∈ F, f * g ∈ z0 := fun g => by
     have z0D : g * z27 * g⁻¹ * z27⁻¹ ∈ centralizer (F : Set z2) := by
       rw [mem_centralizer_iff]; intro f hf
       have hgf : g⁻¹ * f⁻¹ * g ∈ F := by
         have h0 := Subgroup.Normal.conj_mem ‹F.Normal› f⁻¹ (F.inv_mem hf) g⁻¹
         rwa [inv_inv] at h0
       have z1E : z27 ^ 2 = 1 := z1e ▸ M4 z27
       have z1F : z27⁻¹ = z27 := inv_eq_of_mul_eq_one_left (by simpa [pow_two] using z1E)
       have z1D : z27⁻¹ * f * z27 = f⁻¹ := by
         calc z27⁻¹ * f * z27 = z27 * f * z27⁻¹ := by rw [z1F]
           _ = f⁻¹ := zI f hf
       have h1 : (g * z27 * g⁻¹ * z27⁻¹) * f * (g * z27 * g⁻¹ * z27⁻¹)⁻¹ = f := by
         calc (g * z27 * g⁻¹ * z27⁻¹) * f * (g * z27 * g⁻¹ * z27⁻¹)⁻¹
             = g * z27 * g⁻¹ * (z27⁻¹ * f * z27) * g * z27⁻¹ * g⁻¹ := by group
           _ = g * (z27 * (g⁻¹ * f⁻¹ * g) * z27⁻¹) * g⁻¹ := by rw [z1D]; group
           _ = g * (g⁻¹ * f⁻¹ * g)⁻¹ * g⁻¹ := by rw [zI _ hgf]
           _ = f := by group
       exact (M2.mp h1).symm
     have z1p : mk' F g ∈ centralizer ({mk' F z27} : Set (z2 ⧸ F)) := by
       apply mem_centralizer_singleton_iff.mpr
       have h1 : mk' F (g * z27 * g⁻¹ * z27⁻¹) = 1 :=
         (eq_one_iff _).mpr (zv z0D)
       rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
       exact M2.mp (mul_inv_eq_one.mp h1)
     exact q1w F zK z1e z1p
   have z0n : V ≠ ⊥ := by
     intro z0m
     have zH : F = U := by dsimp [F]; rw [z0m, sup_bot_eq]
     have zf : ¬ 5 ∣ card F := by
       rw [zH]; obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]
       intro h5; exact (by decide : ¬ 5 ∣ 3) (prime_five.dvd_of_dvd_pow h5)
     have zN : F ⊔ z0 = ⊤ := by
       apply eq_top_iff.mpr; intro g _
       obtain ⟨f, hf, hfg⟩ := zL g
       have heq : g = f⁻¹ * (f * g) := by group
       rw [heq]; exact Subgroup.mul_mem _ (mem_sup_left (F.inv_mem hf)) (mem_sup_right hfg)
     have hd := q0i F z0
     rw [zN, card_top] at hd
     rcases prime_five.dvd_mul.mp (((by decide : 5 ∣ 25).trans z8).trans hd) with h1 | h2
     · exact zf h1
     · exact zl h2
   let CV := centralizer (V : Set z2)
   have : CV.Normal := q1O V
   let H := z2 ⧸ CV
   let : Fintype H := Fintype.ofFinite H
   let qV := mk' CV
   have hrH : q01 H := q1o z1q CV
   have zJ : F ≤ CV := fun f hf => mem_centralizer_iff.mpr fun v hv => zG v (mem_sup_right hv) f hf
   let πH : z0 →* H := qV.comp z0.subtype
   have hπH_surj : Function.Surjective πH := fun h => by
     obtain ⟨g, rfl⟩ := M6 CV h
     obtain ⟨f, hf, hfg⟩ := zL g
     refine ⟨⟨f * g, hfg⟩, ?_⟩
     change qV (f * g) = qV g; rw [map_mul, show qV f = 1 from (eq_one_iff f).mpr (zJ hf), one_mul]
   have zP : card H ∣ card z0 := by
     have h1 := πH.ker.card_mul_index
     rw [index_ker, MonoidHom.range_eq_top.mpr hπH_surj, card_top] at h1
     exact ⟨card πH.ker, by rw [mul_comm, h1]⟩
   have zh : ¬ 5 ∣ card H := fun h5 => zl (h5.trans zP)
   have zq : ¬ 9 ∣ card H := fun h9 => zt (h9.trans zP)
   let tH : H := qV z27
   let yH : H := qV z28
   have z1c : orderOf tH = 2 := by
     have hd := orderOf_map_dvd qV z27; rw [z1e] at hd
     refine ((dvd_prime prime_two).mp hd).resolve_left fun h1 => ?_
     have z1v : z27 ∈ CV := (eq_one_iff z27).mp (orderOf_eq_one_iff.mp h1)
     have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr z0n
     obtain ⟨v, hv1⟩ := exists_ne (1 : V)
     exact hv1 (zz v (M2.mpr (mem_centralizer_iff.mp z1v v.1 v.2).symm))
   have z1k : orderOf yH = 3 := by
     have hd := orderOf_map_dvd qV z28; rw [z1l] at hd
     refine ((dvd_prime prime_three).mp hd).resolve_left fun h1 => ?_
     have z1Y : z28 ∈ CV := (eq_one_iff z28).mp (orderOf_eq_one_iff.mp h1)
     have : Nontrivial V := V.nontrivial_iff_ne_bot.mpr z0n
     obtain ⟨v, hv1⟩ := exists_ne (1 : V)
     exact hv1 (zA v (M2.mpr (mem_centralizer_iff.mp z1Y v.1 v.2).symm))
   have z1y : tH ∈ center H := mem_center_iff.mpr fun h => by
     obtain ⟨c, rfl⟩ := hπH_surj h
     change qV c.1 * qV z27 = qV z27 * qV c.1
     rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.mp c.2]
   have zp : 8 ∣ card H := by
     have zj : 5 ∣ card V := by
       obtain ⟨k, hk⟩ := hV5.exists_card_eq
       rcases k with _ | k
       · exfalso; exact z0n (eq_bot_of_card_eq V (by simpa using hk))
       · rw [hk]; exact dvd_pow_self 5 (succ_ne_zero k)
     obtain ⟨v0, hv0⟩ := exists_prime_orderOf_dvd_card' (G := V) 5 zj
     have z1O : orderOf (v0 : z2) = 5 := (orderOf_coe v0).trans hv0
     have zy : CV ≤ centralizer ({(v0 : z2)} : Set z2) := fun g hg =>
       mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hg v0.1 v0.2).symm
     obtain ⟨q4, hq4⟩ := q0V z1q CV z1O zy
     let w4 : H := q4 ^ (orderOf q4 / 4)
     have z1g : orderOf w4 = 4 := orderOf_pow_orderOf_div (orderOf_pos q4).ne' hq4
     have hd := q21 hrH w4
     rwa [z1g, show (4 : ℕ).totient = 2 by decide] at hd
   have zx : card (centralizer ({yH} : Set H)) ∣ 6 := by
     have zb : 3 ∣ card H := z1k ▸ orderOf_dvd_natCard yH
     have z0Y : ¬ 3 ∣ card πH.ker := fun h3k => by
       have h1 := πH.ker.card_mul_index
       rw [index_ker, MonoidHom.range_eq_top.mpr hπH_surj, card_top] at h1
       exact zt (h1 ▸ Nat.mul_dvd_mul h3k zb)
     let eH : (z0 ⧸ πH.ker) ≃* H := quotientKerEquivOfSurjective πH hπH_surj
     have h1 := q08 πH.ker z0Y
       (x := (⟨z28, z22⟩ : z0)) ((orderOf_mk _ _).trans z1l)
     have z0z : card (centralizer ({(⟨z28, z22⟩ : z0)} : Set z0)) = 6 := by
       rw [← zB]; apply card_congr
       exact
         { toFun := fun u => ⟨u.1.1, mem_centralizer_singleton_iff.mpr
             (congrArg val (mem_centralizer_singleton_iff.mp u.2)), u.1.2⟩
           invFun := fun v => ⟨⟨v.1, v.2.2⟩, mem_centralizer_singleton_iff.mpr
             (ext (mem_centralizer_singleton_iff.mp v.2.1))⟩
           left_inv := fun _ => rfl, right_inv := fun _ => rfl }
     have z0A : card (centralizer ({yH} : Set H)) =
         card (centralizer ({mk' πH.ker ⟨z28, z22⟩} : Set (z0 ⧸ πH.ker))) := by
       apply card_congr
       apply eH.symm.toEquiv.subtypeEquiv; intro u
       simp only [mem_centralizer_singleton_iff]
       constructor
       · intro hu; apply eH.injective
         have z0I : eH (mk' πH.ker ⟨z28, z22⟩) = yH := rfl
         have z1t : eH (eH.symm.toEquiv u) = u := eH.apply_symm_apply u
         rw [map_mul, map_mul, z1t, z0I]; exact hu
       · intro hu; have := congrArg eH hu
         have z0I : eH (mk' πH.ker ⟨z28, z22⟩) = yH := rfl
         have z1t : eH (eH.symm.toEquiv u) = u := eH.apply_symm_apply u
         rwa [map_mul, map_mul, z1t, z0I] at this
     rw [z0A]
     exact ⟨card (πH.ker ⊓ centralizer ({(⟨z28, z22⟩ : z0)} : Set z0) : Subgroup z0),
       by rw [z0z] at h1; exact h1.symm⟩
   let : CommGroup V := { (inferInstance : Group V) with mul_comm := z0l.2 }
   have z0o : ¬ 2 ∣ card V := by
     obtain ⟨k, hk⟩ := hV5.exists_card_eq; rw [hk]
     intro h2; exact (by decide : ¬ 2 ∣ 5) (prime_two.dvd_of_dvd_pow h2)
   let z5 : z2 →* MulAut V :=
     { toFun := fun g => MulAut.conjNormal (H := V) g
       map_one' := map_one _, map_mul' := fun g1 g2 => map_mul _ g1 g2 }
   have z0Z : z5.ker = CV := by
     ext g; constructor
     · intro hg; rw [mem_centralizer_iff]; intro v hv
       have h1 : z5 g ⟨v, hv⟩ = ⟨v, hv⟩ := by rw [MonoidHom.mem_ker.mp hg]; rfl
       exact (M2.mp (congrArg val h1)).symm
     · intro hg; apply MonoidHom.mem_ker.mpr; ext v; change g * v.1 * g⁻¹ = v.1
       exact M2.mpr (mem_centralizer_iff.mp hg v.1 v.2).symm
   let z6 : H →* MulAut V := lift CV z5 (z0Z ▸ le_refl _)
   have z0t : Function.Injective z6 := by
     rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro h hh
     obtain ⟨g, rfl⟩ := M6 CV h
     have hg : g ∈ z5.ker := hh; rw [z0Z] at hg
     exact (eq_one_iff g).mpr hg
   exact q13 hrH z1c z1k z1y zp zq zh
     (fun p hp hpH => zM p hp (hpH.trans CV.card_quotient_dvd_card)) zx
     (fun e1 he1 hsq hcm hpr => q1D z0o z6 z0t
       (z1k ▸ M4 yH) (fun v hv => zA v (by
         have z0s : z6 yH v = MulAut.conjNormal (H := V) z28 v := by
           change (lift CV z5 _ (mk z28)) v = _
           rw [lift_mk]; rfl
         exact congrArg val (z0s.symm.trans hv))) he1 hsq hcm hpr)
 ·
   let z4 : Subgroup z0 := U.subgroupOf z0
   have z0b : card z4 = 3 := by
     rw [← z0f]; apply card_congr
     exact { toFun := fun u => ⟨u.1.1, u.2, u.1.2⟩, invFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2.1⟩
             left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   have z0d : z4.Normal := normal_subgroupOf
   have z23 : z28 ∈ U := by
     let yC : z0 := ⟨z28, z22⟩
     have z1j : orderOf yC = 3 := (orderOf_mk _ _).trans z1l
     obtain ⟨P1, zY⟩ := (IsPGroup.of_card (p := 3) (G := z4) (n := 1) (by rw [z0b, pow_one])).exists_le_sylow
     obtain ⟨P2, hP2⟩ := (IsPGroup.of_card (p := 3) (G := zpowers yC) (n := 1) (by rw [card_zpowers, z1j, pow_one])).exists_le_sylow
     have zZ : card (P1 : Subgroup z0) = 3 := by
       obtain ⟨k, hk⟩ := P1.isPGroup'.exists_card_eq
       have hd : 3 ^ k ∣ card z0 := hk ▸ P1.1.card_subgroup_dvd_card
       have hge : 3 ≤ 3 ^ k := by have := card_le_of_le zY; rwa [z0b, hk] at this
       have hk0 : k ≠ 0 := by rintro rfl; simp at hge
       have z11 : k < 2 := by by_contra! h2; exact zt ((show 9 ∣ 3 ^ k from pow_dvd_pow 3 h2).trans hd)
       rw [hk, show k = 1 by omega, pow_one]
     have z00 : (P1 : Subgroup z0) = z4 :=
       (eq_of_le_of_card_ge zY (by rw [z0b, zZ])).symm
     have : P1.Normal := z00.symm ▸ z0d
     obtain ⟨c, hc⟩ := MulAction.exists_smul_eq z0 P1 P2
     have z03 : (P2 : Subgroup z0) = z4 := by
       have z02 : P2 = P1 := by rw [← hc, Sylow.smul_eq_of_normal]
       rw [z02, z00]
     have z14 : yC ∈ (P2 : Subgroup z0) := hP2 (mem_zpowers yC)
     rw [z03] at z14
     exact z14
   have z0c : z4 = zpowers (⟨z28, z22⟩ : z0) :=
     (eq_of_le_of_card_ge (zpowers_le.mpr (show (⟨z28, z22⟩ : z0) ∈ z4 from z23)) (by
       rw [card_zpowers, orderOf_mk, z1l, z0b])).symm
   have zC : card z0 ∣ 12 := by
     let ψ : z0 →* MulAut z4 :=
       { toFun := fun c => MulAut.conjNormal (H := z4) c
         map_one' := map_one _, map_mul' := fun a b => map_mul _ a b }
     have z10 : card ψ.ker = 6 := by
       rw [← zB]; apply card_congr
       exact
         { toFun := fun c => ⟨c.1.1, mem_centralizer_singleton_iff.mpr (by
             have h1 : ψ c.1 ⟨⟨z28, z22⟩, z23⟩ = ⟨⟨z28, z22⟩, z23⟩ := by
               rw [MonoidHom.mem_ker.mp c.2]; rfl
             exact M2.mp (congrArg (fun u : z4 => u.1.1) h1)), c.1.2⟩
           invFun := fun g => ⟨⟨g.1, g.2.2⟩, MonoidHom.mem_ker.mpr (by
             ext u
             obtain ⟨i, hi⟩ := (z0c ▸ u.2 : u.1 ∈ zpowers (⟨z28, z22⟩ : z0))
             have hi' : (⟨z28, z22⟩ : z0) ^ i = u.1 := hi
             change g.1 * u.1.1 * g.1⁻¹ = u.1.1
             rw [← congrArg val hi']
             have z0C : Commute g.1 z28 := mem_centralizer_singleton_iff.mp g.2.1
             have z1U : ((⟨z28, z22⟩ : z0) ^ i).1 = z28 ^ i := by simp
             rw [z1U, z0C.zpow_right i, mul_inv_cancel_right])⟩
           left_inv := fun _ => rfl, right_inv := fun _ => rfl }
     have z0G : IsCyclic z4 := isCyclic_of_prime_card z0b
     have z0u : card (MulAut z4) = 2 := by rw [IsCyclic.card_mulAut, z0b]; decide
     have z0U : ψ.ker.index ∣ 2 := by rw [index_ker, ← z0u]; exact ψ.range.card_subgroup_dvd_card
     rw [← ψ.ker.card_mul_index, z10]; exact Nat.mul_dvd_mul_left 6 z0U
   let z3 := z2 ⧸ U
   let qU := mk' U
   let : Fintype z3 := Fintype.ofFinite z3
   have z1s : q01 z3 := q1o z1q U
   have z0j : ¬ 2 ∣ card U := by
     obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk]
     intro h2; exact (by decide : ¬ 2 ∣ 3) (prime_two.dvd_of_dvd_pow h2)
   have zi : 5 ∣ card z3 := by
     have h1 := M5 U
     have zg : 5 ∣ card z2 := (by decide : 5 ∣ 25).trans z8
     rw [h1] at zg
     refine (prime_five.dvd_mul.mp zg).resolve_right fun h5U => ?_
     obtain ⟨k, hk⟩ := hU3.exists_card_eq; rw [hk] at h5U
     exact (by decide : ¬ 5 ∣ 3) (prime_five.dvd_of_dvd_pow h5U)
   have z1d : orderOf (qU z27) = 2 := by
     have hd := orderOf_map_dvd qU z27; rw [z1e] at hd
     refine ((dvd_prime prime_two).mp hd).resolve_left fun h1 => ?_
     have htU : z27 ∈ U := (eq_one_iff z27).mp (orderOf_eq_one_iff.mp h1)
     have z9 : 2 ∣ card U := by
       have := orderOf_dvd_natCard (⟨z27, htU⟩ : U); rwa [orderOf_mk, z1e] at this
     exact z0j z9
   have zw : card (centralizer ({qU z27} : Set z3)) ≤ 4 := by
     have h1 := q08 U z0j z1e
     rw [z0f] at h1
     have z12 : card z0 ≤ 12 := le_of_dvd (by decide) zC
     change card (centralizer ({mk' U z27} : Set (z2 ⧸ U))) ≤ 4
     change card (centralizer ({mk' U z27} : Set (z2 ⧸ U))) * 3 = card z0 at h1
     omega
   exact q1A z1s z1d zw zi
end CentralizerSix
end OMA.N0
namespace OMA.N1
open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma conj_pow_iter {G:Type*} [Group G] {c w:G} {e:ℕ} (h:c*w*c⁻¹=w^e) (n:ℕ) :
  c^n*w*(c^n)⁻¹=w^(e^n):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  have h1:c^(n+1)*w*(c^(n+1))⁻¹=c*(c^n*w*(c^n)⁻¹)*c⁻¹:=by
   rw [pow_succ'];group
  have h2:c*w^(e^n)*c⁻¹=(c*w*c⁻¹)^(e^n):=conj_pow.symm
  rw [h1,ih,h2,h, ← pow_mul,pow_succ,mul_comm]
lemma two_pow_odd_mod_five (n:ℕ) (hn:Odd n):2^n % 5=2∨2^n % 5=3:=by
 obtain ⟨r,rfl⟩:=hn
 induction r with
 | zero=>left;norm_num
 | succ r ih =>
  have h1:2^(2*(r+1)+1)=4*2^(2*r+1):=by ring
  have h2:=mul_mod 4 (2^(2*r+1)) 5;rw [h1]
  rcases ih with h | h <;> rw [h] at h2 <;> omega
lemma q0Y {G:Type*} [Group G] {c w:G} (hw:orderOf w=5)
   (hc:Odd (orderOf c)) (h:c*w*c⁻¹=w^2):False:=by
 have h1:=conj_pow_iter h (orderOf c)
 rw [M4,one_mul,inv_one,mul_one] at h1
 have h5:w^(2^orderOf c)=w^(2^orderOf c % 5):=by
   rw [← hw];exact (pow_mod_orderOf w _).symm
 have z0:w≠1:=by
   intro e;rw [e,orderOf_one] at hw;omega
 rcases two_pow_odd_mod_five _ hc with e | e
 · rw [h5,e,pow_two] at h1
   exact z0 (mul_left_cancel (a:=w) (by rw [mul_one];exact h1.symm))
 · rw [h5,e] at h1
   have h2:w^2=1:=by
     have h3:w*w^2=w*1:=by rw [mul_one, ← pow_succ'];exact h1.symm
     exact mul_left_cancel h3
   have:=M3 h2
   rw [hw] at this;omega
lemma exists_abelian_normal_ne_bot (T:Type*) [Group T] [Group.IsSolvable T] [Nontrivial T] :
   ∃ A:Subgroup T,A.Normal∧(∀ a∈A,∀ b∈A,a*b=b*a)∧A≠⊥:=by
 classical
 have z0:∃ n,derivedSeries T n=⊥:=Group.IsSolvable.solvable;have hm:=Nat.find_spec z0;have z1:=fun k=>Nat.find_min z0 (m:=k)
 rcases Nat.eq_zero_or_pos (find z0) with h0 | z2
 · exfalso
   rw [h0,derivedSeries_zero] at hm;exact top_ne_bot hm
 · obtain ⟨k, hk⟩ : ∃ k, find z0 = k + 1 := ⟨find z0 - 1, by omega⟩
   refine ⟨derivedSeries T k, inferInstance, ?_, z1 k (by omega)⟩
   intro a ha b hb;have hc:=Subgroup.commutator_mem_commutator ha hb;rw [← derivedSeries_succ, ← hk,hm,mem_bot] at hc;exact commutatorElement_eq_one_iff_mul_comm.mp hc
lemma q14 : ∀ (n : ℕ) (T : Type) [Group T] [Finite T]
   [Group.IsSolvable T], card T = n → ¬ 25 ∣ card T → ∀ (v c z : T), orderOf v = 5 →
   c * v * c⁻¹ = v ^ 2 → z * c * z⁻¹ = c⁻¹ → False := by
 intro n
 induction n using strong_induction_on with
 | _ n ih =>
   intro T _ _ _ hn z0 v c z hv hc hz
   classical
   have zo : v ≠ 1 := by
     intro e
     rw [e, orderOf_one] at hv
     omega
   have : Nontrivial T := ⟨⟨v, 1, zo⟩⟩
   have : Fact (Nat.Prime 5) := ⟨prime_five⟩
   obtain ⟨A, z6, z5, z7⟩ := exists_abelian_normal_ne_bot T
   have zl : ∀ (N : Subgroup T) [N.Normal], v ∉ N → orderOf (mk' N v) = 5 := by
     intro N _ zq
     apply orderOf_eq_prime
     · rw [← map_pow, ← hv, M4, map_one]
     · intro e
       exact zq ((eq_one_iff v).mp e)
   by_cases z3 : 5 ∣ card A
   ·
     let W : Subgroup T :=
       { carrier := {a | a ∈ A ∧ a ^ 5 = 1}
         mul_mem' := by
           intro a b ha hb
           refine ⟨A.mul_mem ha.1 hb.1, ?_⟩
           have zh : Commute a b := z5 a ha.1 b hb.1
           rw [zh.mul_pow, ha.2, hb.2, one_mul]
         one_mem' := ⟨A.one_mem, one_pow 5⟩
         inv_mem' := by
           intro a ha
           exact ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
     have za : ∀ a, a ∈ W ↔ a ∈ A ∧ a ^ 5 = 1 := fun a => Iff.rfl
     have zb : W.Normal := ⟨by
       intro a ha g
       rw [za] at ha ⊢
       exact ⟨z6.conj_mem a ha.1 g, by rw [conj_pow, ha.2, mul_one, mul_inv_cancel]⟩⟩
     have zc : IsPGroup 5 W := by
       intro g
       refine ⟨1, ?_⟩
       apply ext
       rw [pow_one, coe_pow]
       exact ((za g).mp g.2).2
     obtain ⟨r, hr⟩ := zc.exists_card_eq
     obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' 5 z3
     have ze : (a : T) ∈ W := by
       rw [za]
       refine ⟨a.2, ?_⟩
       rw [← coe_pow, ← ha, M4, coe_one]
     have zd : (a : T) ≠ 1 := by
       intro e
       have : a = 1 := ext e
       rw [this, orderOf_one] at ha
       omega
     have z9 : card W = 5 := by
       have zj : card W ∣ card T := card_subgroup_dvd_card W
       rcases Nat.lt_or_ge r 2 with zm | zk
       · interval_cases r
         · exfalso
           rw [pow_zero] at hr
           have zf := card_eq_one.mp hr
           rw [zf] at ze
           exact zd (mem_bot.mp ze)
         · rw [hr, pow_one]
       · exfalso
         apply z0
         have z2 : 25 ∣ card W := by
           rw [hr]
           exact (show (25 : ℕ) = 5 ^ 2 by norm_num) ▸ pow_dvd_pow 5 zk
         exact z2.trans zj
     have zr : v ∈ W := by
       by_contra zr
       have ho := zl W zr
       have hd : 5 ∣ card (T ⧸ W) := ho ▸ orderOf_dvd_natCard _
       apply z0
       rw [M5 W, z9]
       obtain ⟨q, hq⟩ := hd
       exact ⟨q, by rw [hq]; ring⟩
     have zs : zpowers v = W := by
       apply eq_of_le_of_card_ge ((zpowers_le).mpr zr)
       rw [z9, card_zpowers, hv]
     have zi : z⁻¹ * v * z⁻¹⁻¹ ∈ zpowers v := by
       rw [zs]
       exact zb.conj_mem v zr z⁻¹
     obtain ⟨i, hi⟩ := mem_zpowers_iff.mp zi
     rw [inv_inv] at hi
     have zn : (v ^ 2) ^ i = (v ^ i) ^ 2 := by
       rw [← zpow_natCast (v ^ i) 2, ← zpow_mul, ← zpow_natCast v 2, ← zpow_mul, mul_comm]
     have h1 : c⁻¹ * v * c = v ^ 2 := by
       have e1 : c⁻¹ * v * c = z * (c * (z⁻¹ * v * z) * c⁻¹) * z⁻¹ := by
         calc c⁻¹ * v * c = (z * c * z⁻¹) * v * (z * c * z⁻¹)⁻¹ := by rw [hz, inv_inv]
           _ = z * (c * (z⁻¹ * v * z) * c⁻¹) * z⁻¹ := by group
       have e2 : c * v ^ i * c⁻¹ = (c * v * c⁻¹) ^ i := conj_zpow.symm
       rw [e1, ← hi, e2, hc, zn, hi, pow_two (z⁻¹ * v * z), pow_two v]
       group
     have h2 : v = (c⁻¹ * v * c) ^ 2 := by
       have e3 : (c⁻¹ * v * c) ^ 2 = c⁻¹ * v ^ 2 * c := by
         have := conj_pow (a := c⁻¹) (b := v) (i := 2)
         rw [inv_inv] at this
         exact this
       rw [e3, ← hc]
       group
     rw [h1, ← pow_mul] at h2
     have h3 : v ^ 3 = 1 := by
       have h4 : v * v ^ 3 = v * 1 := by
         rw [mul_one, ← pow_succ']
         exact h2.symm
       exact mul_left_cancel h4
     have := M3 h3
     rw [hv] at this
     omega
   ·
     have zp : v ∉ A := by
       intro zp
       apply z3
       rw [← hv]
       exact Subgroup.orderOf_dvd_natCard A zp
     have zg := M5 A
     have z4 : 1 < card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr z7
     have z8 : 0 < card (T ⧸ A) := card_pos
     have zm : card (T ⧸ A) < n := by
       rw [← hn, zg]
       nlinarith
     have z1 : ¬ 25 ∣ card (T ⧸ A) := fun hd =>
       z0 (hd.trans ⟨card A, zg⟩)
     refine ih (card (T ⧸ A)) zm (T ⧸ A) rfl z1 (mk' A v)
       (mk' A c) (mk' A z) (zl A zp) ?_ ?_
     · rw [← map_inv, ← map_mul, ← map_mul, hc, map_pow]
     · rw [← map_inv, ← map_mul, ← map_mul, hz, map_inv]
lemma q0M {G:Type*} [Group G] [Fintype G]
   (h:HasDistinctConjClassSizes G) {x y:G} (z1:Commute x y)
   (z0:(orderOf x).Coprime (orderOf y)) {j:ℕ} (hj:j.Coprime (orderOf y)) :
   ∃ c:G,c*x=x*c∧c*y*c⁻¹=y^j:=by
 have hz:zpowers (y^j)=zpowers y:=by
   apply le_antisymm
   · rw [zpowers_le]
     exact npow_mem_zpowers y j
   · obtain ⟨m,hm⟩:=exists_pow_eq_self_of_coprime hj
     rw [zpowers_le];have:=npow_mem_zpowers (y^j) m;rwa [hm] at this
 have ho:orderOf (y^j)=orderOf y:=Coprime.orderOf_pow hj.symm
 exact exists_conj_of_card_centralizer_inf_eq h z1 (z1.pow_right j) z0 (by rw [ho]; exact z0)
   (by rw [centralizer_singleton_eq_of_zpowers_eq hz])
lemma q0L {G:Type*} [Group G] [Fintype G]
   (h:HasDistinctConjClassSizes G) {x y:G} (z1:Commute x y)
   (z0:(orderOf x).Coprime (orderOf y)) :
   ∃ c:G,c*x=x*c∧c*y*c⁻¹=y⁻¹ :=
 exists_conj_of_card_centralizer_inf_eq h z1 z1.inv_right z0 (by rw [orderOf_inv]; exact z0)
   (by rw [centralizer_singleton_eq_of_zpowers_eq (Subgroup.zpowers_inv (g := y)).symm])
lemma zhang_lemma_nine {G : Type} [Group G] [Fintype G] [Group.IsSolvable G]
   (h : HasDistinctConjClassSizes G) (x : G) (k : ℕ) :
   card (centralizer ({x} : Set G)) ≠ 3 ^ (k + 1) * 5 := by
 intro hC
 classical
 have : Fact (Nat.Prime 5) := ⟨prime_five⟩
 have : Fact (Nat.Prime 3) := ⟨prime_three⟩
 have zN : ∀ {a g : G}, g ∈ centralizer ({a} : Set G) ↔ a * g = g * a :=
   ⟨fun hm => (mem_centralizer_singleton_iff.mp hm).symm,
     fun hm => mem_centralizer_singleton_iff.mpr hm.symm⟩
 have zI : x ∈ centralizer ({x} : Set G) := zN.mpr rfl
 have zv : Odd (card (centralizer ({x} : Set G))) := by
   rw [hC]
   exact (Odd.pow (by decide)).mul (by decide)
 have zw : ∀ g ∈ centralizer ({x} : Set G), Odd (orderOf g) := fun g hg =>
   zv.of_dvd_nat (Subgroup.orderOf_dvd_natCard _ hg)
 have zb : ∀ g ∈ centralizer ({x} : Set G), Commute x g := fun g hg => zN.mp hg
 have zB : orderOf x ∣ 3 ^ (k + 1) * 5 := hC ▸ Subgroup.orderOf_dvd_natCard _ zI
 have z6 : 5 ∣ card (centralizer ({x} : Set G)) := hC ▸ dvd_mul_left 5 _
 have z2 : 3 ∣ card (centralizer ({x} : Set G)) :=
   hC ▸ Dvd.dvd.mul_right (dvd_pow_self 3 (succ_ne_zero k)) 5
 by_cases h5 : 5 ∣ orderOf x
 · by_cases h3 : 3 ∣ orderOf x
   ·
     obtain ⟨q, hq⟩ := h5
     have zC : q ∣ 3 ^ (k + 1) := by
       have h' : 5 * q ∣ 5 * 3 ^ (k + 1) := by
         rw [← hq, mul_comm 5]
         exact zB
       exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
     obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow prime_three).mp zC
     have ht : t ≠ 0 := by
       rintro rfl
       rw [pow_zero, mul_one] at hq
       rw [hq] at h3
       omega
     have zz : orderOf (x ^ 3 ^ t) = 5 := by
       rw [orderOf_pow' x (by positivity), hq, Nat.gcd_eq_right (dvd_mul_left _ _),
         Nat.mul_div_cancel _ (by positivity)]
     have zy : orderOf (x ^ 5) = 3 ^ t := by
       rw [orderOf_pow' x (by norm_num), hq, Nat.gcd_eq_right (dvd_mul_right _ _),
         Nat.mul_div_cancel_left _ (by norm_num)]
     have zD : Commute (x ^ 5) (x ^ 3 ^ t) := (Commute.refl x).pow_pow 5 (3 ^ t)
     have zd : (orderOf (x ^ 5)).Coprime (orderOf (x ^ 3 ^ t)) := by
       rw [zy, zz]
       exact Coprime.pow_left t (by decide)
     have zE : x ^ 5 * x ^ 3 ^ t = x ^ (5 + 3 ^ t) := by rw [← pow_add]
     have zc : (5 + 3 ^ t).Coprime (orderOf x) := by
       rw [hq]
       apply Coprime.mul_right
       · apply Coprime.symm
         apply (Nat.Prime.coprime_iff_not_dvd prime_five).mpr
         intro hd
         have h1 : 5 ∣ 3 ^ t := (Nat.dvd_add_right (dvd_refl 5)).mp hd
         have h2 := le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime_five h1)
         omega
       · apply Coprime.pow_right
         apply Coprime.symm
         apply (Nat.Prime.coprime_iff_not_dvd prime_three).mpr
         intro hd
         have h1 : 3 ∣ 5 := (Nat.dvd_add_left (dvd_pow_self 3 ht)).mp hd
         omega
     obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime zc
     have zG : x ^ 3 ^ t ∈ centralizer ({x ^ 5} : Set G) := zN.mpr zD.eq
     have zr : ∀ g, g ∈ centralizer ({x ^ 5} : Set G) →
         g ∈ centralizer ({x ^ 3 ^ t} : Set G) →
         g ∈ centralizer ({x} : Set G) := by
       intro g zp zq
       have h1 : Commute g (x ^ 5) := (show Commute (x ^ 5) g from zN.mp zp).symm
       have h2 : Commute g (x ^ 3 ^ t) := (show Commute (x ^ 3 ^ t) g from zN.mp zq).symm
       have z1 : Commute g (x ^ (5 + 3 ^ t)) := by
         rw [← zE]
         exact h1.mul_right h2
       have h4 : Commute g x := by
         rw [← hm]
         exact z1.pow_right m
       exact zN.mpr h4.symm.eq
     have zA : orderOf (⟨x ^ 3 ^ t, zG⟩ : centralizer ({x ^ 5} : Set G)) = 5 := by
       exact (orderOf_mk _ zG).trans zz
     have z0 : ¬ 25 ∣ card (centralizer ({x ^ 5} : Set G)) := by
       intro hd
       have h1 := prime_sq_dvd_centralizer_of_prime_sq_dvd prime_five zA
         (by rw [show (5 : ℕ) ^ 2 = 25 by norm_num]; exact hd)
       rw [show (5 : ℕ) ^ 2 = 25 by norm_num] at h1
       let f : centralizer
           ({(⟨x ^ 3 ^ t, zG⟩ : centralizer ({x ^ 5} : Set G))} :
             Set (centralizer ({x ^ 5} : Set G))) →*
           centralizer ({x} : Set G) :=
         { toFun := fun g => ⟨((g : centralizer ({x ^ 5} : Set G)) : G),
             zr _ g.1.2 (zN.mpr
               (congrArg val (mem_centralizer_singleton_iff.mp g.2)).symm)⟩
           map_one' := rfl
           map_mul' := fun _ _ => rfl }
       have hf : Function.Injective f := by
         intro g1 g2 e
         apply ext
         apply ext
         have e' := congrArg (fun y : centralizer ({x} : Set G) => (y : G)) e
         exact e'
       have h2 := h1.trans (Subgroup.card_dvd_of_injective f hf)
       rw [hC] at h2
       have z1 : 5 ∣ 3 ^ (k + 1) :=
         Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 5) (by norm_num at h2 ⊢; exact h2)
       have h4 := le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime_five z1)
       omega
     obtain ⟨c, ze, zf⟩ := q0M h zD zd (j := 2)
       (by rw [zz]; decide)
     have z7 : orderOf c ≠ 0 := (orderOf_pos c).ne'
     have zx : orderOf (c ^ 3 ^ (orderOf c).factorization 3) =
         orderOf c / 3 ^ (orderOf c).factorization 3 := by
       rw [orderOf_pow' c (by positivity), Nat.gcd_eq_right (Nat.ordProj_dvd (orderOf c) 3)]
     have z3 : ¬ 3 ∣ orderOf (c ^ 3 ^ (orderOf c).factorization 3) := by
       rw [zx]
       exact Nat.not_dvd_ordCompl prime_three z7
     have zo := conj_pow_iter zf (3 ^ (orderOf c).factorization 3)
     have z4 : Odd (3 ^ (orderOf c).factorization 3) := Odd.pow (by decide)
     have zs : (x ^ 3 ^ t) ^ (2 ^ 3 ^ (orderOf c).factorization 3) =
         (x ^ 3 ^ t) ^ (2 ^ 3 ^ (orderOf c).factorization 3 % 5) := by
       rw [← zz]
       exact (pow_mod_orderOf _ _).symm
     have zn : Commute (c ^ 3 ^ (orderOf c).factorization 3) (x ^ 5) :=
       (show Commute c (x ^ 5) from ze).pow_left _
     obtain ⟨e', zl, zm, zj⟩ : ∃ e' : G, Commute e' (x ^ 5) ∧
         e' * x ^ 3 ^ t * e'⁻¹ = (x ^ 3 ^ t) ^ 2 ∧ ¬ 3 ∣ orderOf e' := by
       rcases two_pow_odd_mod_five _ z4 with zt | zu
       · exact ⟨_, zn, by rw [zo, zs, zt], z3⟩
       · refine ⟨(c ^ 3 ^ (orderOf c).factorization 3)⁻¹, zn.inv_left, ?_,
           by rw [orderOf_inv]; exact z3⟩
         generalize c ^ 3 ^ (orderOf c).factorization 3 = e at zo ⊢
         generalize x ^ 3 ^ t = v at zo zs zz ⊢
         have z1 : e * v * e⁻¹ = v ^ 3 := by rw [zo, zs, zu]
         have zF : e⁻¹ * v ^ 3 * e = v := by
           rw [← z1]
           group
         have h4 : (e⁻¹ * v * e) ^ 3 = v := by
           have h6 := conj_pow (a := e⁻¹) (b := v) (i := 3)
           rw [inv_inv] at h6
           rw [h6, zF]
         have z5 : (e⁻¹ * v * e) ^ 5 = 1 := by
           have h6 := conj_pow (a := e⁻¹) (b := v) (i := 5)
           rw [inv_inv] at h6
           rw [h6, ← zz, M4]
           group
         rw [inv_inv]
         calc e⁻¹ * v * e = (e⁻¹ * v * e) ^ 6 := by
               rw [show 6 = 5 + 1 from rfl, pow_add, z5, one_mul, pow_one]
           _ = ((e⁻¹ * v * e) ^ 3) ^ 2 := by rw [← pow_mul]
           _ = v ^ 2 := by rw [h4]
     have za : (orderOf (x ^ 5)).Coprime (orderOf e') := by
       rw [zy]
       exact Coprime.pow_left t ((Nat.Prime.coprime_iff_not_dvd prime_three).mpr zj)
     obtain ⟨z, zM, zL⟩ := q0L h zl.symm za
     have zk : e' ∈ centralizer ({x ^ 5} : Set G) := zN.mpr zl.symm.eq
     have zK : z ∈ centralizer ({x ^ 5} : Set G) := zN.mpr zM.symm
     exact q14 _ (centralizer ({x ^ 5} : Set G)) rfl z0
       ⟨x ^ 3 ^ t, zG⟩ ⟨e', zk⟩ ⟨z, zK⟩ zA (ext zm) (ext zL)
   ·
     obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 z2
     have zJ : orderOf (y : G) = 3 := by
       rw [orderOf_coe]
       exact hy
     have z9 : (orderOf x).Coprime (orderOf (y : G)) := by
       rw [zJ]
       exact ((Nat.Prime.coprime_iff_not_dvd prime_three).mpr h3).symm
     obtain ⟨c, zh, zi⟩ := q0L h (zb y y.2) z9
     have z8 : c ∈ centralizer ({x} : Set G) := zN.mpr zh.symm
     have h1 := eq_one_of_odd_of_conj_eq_inv (zw c z8) (by rw [zJ]; decide) zi
     rw [h1, orderOf_one] at zJ
     omega
 ·
   obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 5 z6
   have zH : orderOf (w : G) = 5 := by
     rw [orderOf_coe]
     exact hw
   have z9 : (orderOf x).Coprime (orderOf (w : G)) := by
     rw [zH]
     exact ((Nat.Prime.coprime_iff_not_dvd prime_five).mpr h5).symm
   obtain ⟨c, zh, zg⟩ := q0M h (zb w w.2) z9 (j := 2)
     (by rw [zH]; decide)
   exact q0Y zH (zw c (zN.mpr zh.symm)) zg
end OMA.N1
namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
open ConjugacyClassSizes
open Finset hiding card
variable {G:Type*} [Group G] [Fintype G]
lemma q2g (s : Finset (ConjClasses G)) :
   ∑ c ∈ s, conjClassCard c = card (ConjClasses.mk ⁻¹' (s : Set (ConjClasses G))) := by
 classical
 calc
   _ = ∑ c ∈ s, card {a : G // ConjClasses.mk a = c} := by
     simp only [conjClassCard, ConjClasses.carrier_eq_preimage_mk]
     rfl
   _ = _ := (Finset.card_preimage_eq_sum_card_image_eq (fun _ _ => Set.toFinite _)).symm
lemma q2h (A B C:ℕ) (z0:30∣2^A*3^B*5^C) :
   ∑ d∈((2^A*3^B*5^C).divisors.image (fun k:ℕ=>2*k)) \ ({2,4,6,10}:Finset ℕ),
     (1:ℚ) / d < 103 / 120:=by
 classical
 set m:=2^A*3^B*5^C with hm
 have z3:m≠0:=by positivity
 have z1:Set.InjOn (fun k:ℕ=>2*k) (m.divisors:Set ℕ):=by
   intro x _ y _ z5
   simpa using z5
 have z4:({2,4,6,10}:Finset ℕ)⊆m.divisors.image (fun k:ℕ=>2*k):=by
   intro t ht;simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rw [Finset.mem_image]
   rcases ht with rfl | rfl | rfl | rfl
   · exact ⟨1,mem_divisors.mpr ⟨one_dvd _,z3⟩,rfl⟩
   · exact ⟨2,mem_divisors.mpr ⟨Dvd.dvd.trans (by norm_num) z0,z3⟩,rfl⟩
   · exact ⟨3,mem_divisors.mpr ⟨Dvd.dvd.trans (by norm_num) z0,z3⟩,rfl⟩
   · exact ⟨5,mem_divisors.mpr ⟨Dvd.dvd.trans (by norm_num) z0,z3⟩,rfl⟩
 have h1 : ∑ d∈m.divisors.image (fun k:ℕ=>2*k),(1:ℚ) / d =
     (1 / 2) * ∑ k∈m.divisors,(1:ℚ) / k:=by
   rw [Finset.sum_image z1,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro k hk;have z2:(k:ℚ)≠0:=cast_ne_zero.mpr (Nat.pos_of_mem_divisors hk).ne';push_cast
   field_simp
 have h2 : ∑ k∈m.divisors,(1:ℚ) / k < 15 / 4:=by
   rw [sum_inv_divisors m z3,div_lt_div_iff₀ (by positivity) (by norm_num)]
   have:=sigma_bound A B C
   have h':((4*ArithmeticFunction.sigma 1 m:ℕ):ℚ) < ((15*m:ℕ):ℚ):=by
     exact_mod_cast this
   push_cast at h'
   linarith
 have h3 : ∑ d∈({2,4,6,10}:Finset ℕ),(1:ℚ) / d=61 / 60:=by
   norm_num [Finset.sum_insert]
 have h4:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ) / d) z4
 rw [h1,h3] at h4;linarith
lemma q1b (h:HasDistinctConjClassSizes G)
   (zp:∃ a b c:ℕ,card G=2^a*3^b*5^c) (z2:60∣card G)
   (zk:∀ x:G,card (centralizer ({x}:Set G))∉({2,4,6,10}:Finset ℕ))
   (N:Subgroup G) [N.Normal] (zm:∀ g:G,g∉N → 2∣orderOf g):N.index < 8:=by
 classical
 obtain ⟨a,b,c,hn⟩:=zp;have z4:0 < card G:=card_pos
 obtain ⟨A,rfl⟩:∃ A,a=A+1:=by
   rcases Nat.eq_zero_or_pos a with h0 | zn
   · exfalso
     rw [h0,pow_zero,one_mul] at hn
     have h2:2∣3^b*5^c:=hn ▸ Dvd.dvd.trans (by norm_num) z2
     rcases (Nat.Prime.dvd_mul prime_two).mp h2 with h3 | h5
     · have:=Nat.Prime.dvd_of_dvd_pow prime_two h3
       omega
     · have:=Nat.Prime.dvd_of_dvd_pow prime_two h5
       omega
   · exact ⟨a - 1,by omega⟩
 set m:=2^A*3^b*5^c with hm
 have zl:card G=2*m:=by rw [hn,hm];ring
 have zj:m≠0:=by positivity
 have z1:30∣m:=by
   have h':2*30∣2*m:=by rw [← zl];exact z2
   exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
 have z3:(card G:ℚ)≠0:=cast_ne_zero.mpr z4.ne'
 let κ (cl:ConjClasses G):=card G / conjClassCard cl
 have hk (x:G) : κ (ConjClasses.mk x)=card (centralizer ({x}:Set G)):=by
   have:Nonempty (ConjClasses.mk x).carrier:=⟨⟨x,IsConj.refl _⟩⟩;apply Nat.div_eq_of_eq_mul_right (card_pos (α:=(ConjClasses.mk x).carrier));exact (conjClassCard_mk_mul_card_centralizer x).symm
 have ki:Function.Injective κ := by
   intro c c' e;obtain ⟨x,rfl⟩:=ConjClasses.mk_surjective c;obtain ⟨y,rfl⟩:=ConjClasses.mk_surjective c'
   exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_of_card_centralizer_eq h
     ((hk x).symm.trans (e.trans (hk y))))
 have zr:∀ cl:ConjClasses G,
     (1:ℚ) / ((κ cl:ℕ):ℚ)=(conjClassCard cl:ℚ) / card G:=by
   intro cl
   obtain ⟨g,rfl⟩:=ConjClasses.mk_surjective cl;have he:=conjClassCard_mk_mul_card_centralizer g
   have zb:(card (centralizer ({g}:Set G)):ℚ)≠0 :=
     cast_ne_zero.mpr card_pos.ne'
   have zc:(conjClassCard (ConjClasses.mk g):ℚ)≠0:=by
     apply cast_ne_zero.mpr
     intro h0;rw [h0,zero_mul] at he;omega
   rw [hk, ← he]
   push_cast
   field_simp
 set sIn:Finset (ConjClasses G) :=
   Finset.univ.filter (fun cl=>∃ g∈N,ConjClasses.mk g=cl) with hsIn
 set sOut:Finset (ConjClasses G) :=
   Finset.univ.filter (fun cl=>¬ ∃ g∈N,ConjClasses.mk g=cl) with hsOut
 have zo:ConjClasses.mk ⁻¹' (sIn:Set (ConjClasses G))=(N:Set G):=by
   ext x
   simp only [Set.mem_preimage,hsIn,Finset.mem_filter,Finset.mem_univ,
     true_and,SetLike.mem_coe]
   constructor
   · rintro ⟨g,hg,he⟩
     obtain ⟨c,hc⟩:=isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he);rw [← hc];exact Subgroup.Normal.conj_mem inferInstance g hg c
   · intro hx
     exact ⟨x,hx,rfl⟩
 have z5 : ∑ cl∈sIn,conjClassCard cl=card N:=by
   rw [q2g,zo]
   rfl
 have za : ∑ cl:ConjClasses G,(1:ℚ) / ((κ cl:ℕ):ℚ)=1 :=
   sum_one_div_card_div_conjClassCard
 have zq : ∑ cl∈sIn,(1:ℚ) / ((κ cl:ℕ):ℚ) + ∑ cl∈sOut,(1:ℚ) / ((κ cl:ℕ):ℚ) =
     ∑ cl:ConjClasses G,(1:ℚ) / ((κ cl:ℕ):ℚ) :=
   Finset.sum_filter_add_sum_filter_not _ _ _
 have z6 : ∑ cl∈sIn,(1:ℚ) / ((κ cl:ℕ):ℚ)=(card N:ℚ) / card G:=by
   rw [Finset.sum_congr rfl (fun cl _=>zr cl), ← Finset.sum_div, ← Nat.cast_sum,z5]
 have z9:∀ cl∈sOut, κ cl ∈
     (m.divisors.image (fun k:ℕ=>2*k)) \ ({2,4,6,10}:Finset ℕ):=by
   intro cl zd
   obtain ⟨x,rfl⟩:=ConjClasses.mk_surjective cl;have zs:x∉N:=fun hx=>(Finset.mem_filter.mp zd).2 ⟨x,hx,rfl⟩;rw [hk]
   have h2:2∣card (centralizer ({x}:Set G)) :=
     (zm x zs).trans (Subgroup.orderOf_dvd_natCard _
       (mem_centralizer_singleton_iff.mpr rfl))
   obtain ⟨k,zi⟩:=h2
   have ze:card (centralizer ({x}:Set G))∣2*m :=
     zl ▸ card_subgroup_dvd_card _
   rw [Finset.mem_sdiff]
   refine ⟨Finset.mem_image.mpr ⟨k,mem_divisors.mpr ⟨?_,zj⟩,zi.symm⟩,zk x⟩
   rw [zi] at ze
   exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) ze
 have z8 : ∑ cl∈sOut,(1:ℚ) / ((κ cl:ℕ):ℚ) ≤
     ∑ d∈(m.divisors.image (fun k:ℕ=>2*k)) \ ({2,4,6,10}:Finset ℕ),
       (1:ℚ) / d:=by
   rw [← Finset.sum_image (f:=fun d:ℕ=>(1:ℚ) / d) (g := κ) ki.injOn]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   · intro d hd
     obtain ⟨cl,zd,rfl⟩:=Finset.mem_image.mp hd;exact z9 cl zd
   · intros
     positivity
 have hD:=q2h A b c z1
 have zh:(card N:ℚ) / card G=1 / (N.index:ℚ):=by
   have hi:=N.index_mul_card;have z7:(card N:ℚ)≠0:=cast_ne_zero.mpr card_pos.ne'
   have zg:(N.index:ℚ)≠0:=cast_ne_zero.mpr (by
     intro h0;rw [h0,zero_mul] at hi
     omega)
   rw [← hi]
   push_cast
   field_simp
 by_contra zf
 have h8:(8:ℚ) ≤ (N.index:ℚ):=by exact_mod_cast Nat.le_of_not_lt zf
 have z0:1 / (N.index:ℚ) ≤ 1 / 8:=one_div_le_one_div_of_le (by norm_num) h8
 linarith
lemma q0f (h:HasDistinctConjClassSizes G)
  (z7:∃ a b c:ℕ,card G=2^a*3^b*5^c) (z0:60∣card G)
  (z4:∀ x:G,card (centralizer ({x}:Set G))∉({2,4,6,10}:Finset ℕ))
  (N:Subgroup G) [N.Normal] (hQ:IsPGroup 2 (G⧸N)):card (G⧸N) ≤ 4:=by
 have z6:∀ g:G,g∉N → 2∣orderOf g:=by
  intro g hg;obtain ⟨k,hk⟩:=hQ (mk' N g);obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow prime_two).mp (M3 hk)
  have z2:j≠0:=by
   rintro rfl;rw [pow_zero,orderOf_eq_one_iff] at hj;exact hg ((eq_one_iff g).mp hj)
  have h2:2∣orderOf (mk' N g):=hj ▸ dvd_pow_self 2 z2
  exact h2.trans (orderOf_map_dvd _ g)
 have z3:=q1b h z7 z0 z4 N z6
 obtain ⟨n,hn⟩:=hQ.exists_card_eq;rw [index_eq_card,hn] at z3;rw [hn]
 have z5:n < 3:=by
  by_contra z1
  have:2^3 ≤ 2^n:=pow_le_pow_right (by norm_num) (Nat.le_of_not_lt z1)
  omega
 interval_cases n <;> norm_num
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
namespace OMA.NineNotInQ
lemma conj_pow_iter {G:Type*} [Group G] {c w:G} {e:ℕ} (h:c*w*c⁻¹=w^e) (n:ℕ) :
  c^n*w*(c^n)⁻¹=w^(e^n):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  have h1:c^(n+1)*w*(c^(n+1))⁻¹=c*(c^n*w*(c^n)⁻¹)*c⁻¹:=by
   rw [pow_succ'];group
  have h2:c*w^(e^n)*c⁻¹=(c*w*c⁻¹)^(e^n):=conj_pow.symm
  rw [h1,ih,h2,h, ← pow_mul,pow_succ,mul_comm]
lemma q0H {G:Type*} [Group G] {a:G} (h2:a^2=1)
  (h3:∃ k:ℕ,a^3^k=1):a=1:=by
 obtain ⟨k,hk⟩:=h3
 have z0:orderOf a∣3^k:=M3 hk;have z1:orderOf a∣2:=M3 h2
 have hc:Coprime (3^k) 2:=Coprime.pow_left k (by norm_num)
 exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes hc z0 z1)
def q0l {G : Type*} [Group G] (Q : Subgroup G) : Subgroup G where
 carrier := {q | q ∈ Q ∧ ∀ r ∈ Q, r * q = q * r}
 one_mem' := ⟨Q.one_mem, by simp⟩
 mul_mem' := by
   rintro a b ⟨ha, z0⟩ ⟨hb, z1⟩
   refine ⟨Q.mul_mem ha hb, ?_⟩
   intro r hr
   rw [← mul_assoc, z0 r hr, mul_assoc, z1 r hr, mul_assoc]
 inv_mem' := by
   rintro a ⟨ha, z0⟩
   refine ⟨Q.inv_mem ha, ?_⟩
   intro r hr
   have := z0 r hr
   calc r * a⁻¹ = a⁻¹ * (a * r) * a⁻¹ := by group
     _ = a⁻¹ * (r * a) * a⁻¹ := by rw [this]
     _ = a⁻¹ * r := by group
instance centerIn_normal {G : Type*} [Group G] (Q : Subgroup G) [Q.Normal] :
   (q0l Q).Normal := by
 constructor
 rintro a ⟨ha, hac⟩ g
 refine ⟨Subgroup.Normal.conj_mem inferInstance a ha g, ?_⟩
 intro r hr
 have hr' : g⁻¹ * r * g ∈ Q := by
   have := Subgroup.Normal.conj_mem (inferInstance : Q.Normal) r hr g⁻¹
   simpa using this
 have := hac _ hr'
 calc r * (g * a * g⁻¹) = g * ((g⁻¹ * r * g) * a) * g⁻¹ := by group
   _ = g * (a * (g⁻¹ * r * g)) * g⁻¹ := by rw [this]
   _ = g * a * g⁻¹ * r := by group
lemma card_eq_card_map_mk_mul {G:Type*} [Group G] (A Q:Subgroup G) [A.Normal]
   (z0:A ≤ Q):card Q=card (Q.map (mk' A))*card A:=by
 let f:=mk' A
 have h1:=M5 (A.subgroupOf Q)
 have h2:card (A.subgroupOf Q)=card A :=
   card_congr (subgroupOfEquivOfLe z0).toEquiv
 have h3:card (Q⧸A.subgroupOf Q)=card (Q.map f):=by
   have z1:(f.comp Q.subtype).ker=A.subgroupOf Q:=by
     ext t;rw [MonoidHom.mem_ker,mem_subgroupOf];change f (t:G)=1↔_;exact eq_one_iff _
   have z2:(f.comp Q.subtype).range=Q.map f:=by
     ext y
     constructor
     · rintro ⟨t,rfl⟩
       exact ⟨t,t.2,rfl⟩
     · rintro ⟨t,ht,rfl⟩
       exact ⟨⟨t,ht⟩,rfl⟩
   rw [← z1, ← z2]
   exact card_congr (quotientKerEquivRange (f.comp Q.subtype)).toEquiv
 rw [h1,h2,h3]
lemma q1d : ∀ (n : ℕ) (G : Type) [Group G] [Finite G] (Q : Subgroup G)
   [Q.Normal], card Q = n → IsPGroup 3 Q → Q.index = 2 →
   (∀ g : G, ∃ h : G, h * g * h⁻¹ = g⁻¹) → ∀ s : G, s ∉ Q → ∀ q ∈ Q, s * q * s⁻¹ = q⁻¹ := by
 intro n
 induction n using strong_induction_on with
 | _ n ih =>
   intro G _ _ Q _ hn z3 zd zh s hs q hq
   classical
   have : Fact (Nat.Prime 3) := ⟨prime_three⟩
   have zu (a : G) (ha : a ∈ Q) : ∃ k : ℕ, a ^ 3 ^ k = 1 := by
     obtain ⟨k, hk⟩ := z3 ⟨a, ha⟩
     exact ⟨k, congrArg val hk⟩
   by_cases hQ : Q = ⊥
   · rw [hQ, mem_bot] at hq
     rw [hq]; group
   have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ
   let Z := q0l Q
   have z4 : Z ≤ Q := fun a ha => ha.1
   have zt : ∀ s : G, s ∉ Q → ∀ z ∈ Z, s * z * s⁻¹ = z⁻¹ := by
     intro s hs z hz
     obtain ⟨g, hg⟩ := zh z
     by_cases zc : g ∈ Q
     · have zb := hz.2 g zc
       have zr : z = z⁻¹ := by rw [← hg, zb, mul_inv_cancel_right]
       have zo : z ^ 2 = 1 := by
         rw [pow_two]; nth_rw 2 [zr]; exact mul_inv_cancel z
       have zn := q0H zo (zu z hz.1)
       rw [zn]; group
     · have hr : s * g⁻¹ ∈ Q := by
         rw [Subgroup.mul_mem_iff_of_index_two zd]
         exact ⟨fun h => (hs h).elim, fun h => (zc (by simpa using Q.inv_mem h)).elim⟩
       have zq : z⁻¹ ∈ Z := Z.inv_mem hz
       have zb := zq.2 _ hr
       calc s * z * s⁻¹ = (s * g⁻¹) * (g * z * g⁻¹) * (s * g⁻¹)⁻¹ := by group
         _ = (s * g⁻¹) * z⁻¹ * (s * g⁻¹)⁻¹ := by rw [hg]
         _ = z⁻¹ := by rw [zb, mul_inv_cancel_right]
   have z6 : Z ≠ ⊥ := by
     have za := z3.center_nontrivial
     obtain ⟨z, hz⟩ := exists_ne (1 : center Q)
     intro z8
     have zp : ((z : Q) : G) ∈ Z := by
       refine ⟨(z : Q).2, ?_⟩
       intro r hr
       have := mem_center_iff.mp z.2 ⟨r, hr⟩
       exact congrArg val this
     rw [z8, mem_bot] at zp
     apply hz
     apply ext
     apply ext
     exact zp
   have z0 : 2 ∣ card G := by
     rw [← index_mul_card Q, zd]; exact dvd_mul_right 2 _
   have : Fact (Nat.Prime 2) := ⟨prime_two⟩
   obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 z0
   have zk : t ^ 2 = 1 := ht ▸ M4 t
   have zl : t ∉ Q := by
     intro h
     have := q0H zk (zu t h)
     rw [this, orderOf_one] at ht
     omega
   have zm : t⁻¹ = t := by
     rw [pow_two] at zk
     exact inv_eq_of_mul_eq_one_left zk
   let f := mk' Z
   let Q' : Subgroup (G ⧸ Z) := Q.map f
   have z2 : Q'.Normal := (inferInstance : Q.Normal).map f (M6 Z)
   have z9 := card_eq_card_map_mk_mul Z Q z4
   have z5 : 1 < card Z := by
     rcases Nat.lt_or_ge 1 (card Z) with h | h
     · exact h
     · exact (z6 (card_eq_one.mp (le_antisymm h card_pos))).elim
   have zf : card Q' < n := by
     rw [← hn, z9]
     have : 0 < card Q' := card_pos
     nlinarith
   have ze : Q'.index = 2 := by
     rw [← zd]
     apply index_map_eq _ (M6 Z)
     rw [ker_mk']
     exact z4
   have zi : ∀ g : G ⧸ Z, ∃ h : G ⧸ Z, h * g * h⁻¹ = g⁻¹ := by
     intro g
     obtain ⟨g, rfl⟩ := M6 Z g
     obtain ⟨h, hh⟩ := zh g
     exact ⟨f h, by rw [← map_inv, ← map_mul, ← map_mul, hh, map_inv]⟩
   have zs (u : G) (hu : u ∉ Q) : f u ∉ Q' := by
     rintro ⟨r, hr, zj⟩
     apply hu
     have h1 : f (r⁻¹ * u) = 1 := by rw [map_mul, map_inv, zj, inv_mul_cancel]
     have h2 : r⁻¹ * u ∈ Z := (eq_one_iff _).mp h1
     have := Q.mul_mem hr (z4 h2)
     simpa using this
   have zg := ih (card Q') zf (G ⧸ Z) Q' rfl (z3.map f) ze zi
   have zv : ∀ q ∈ Q, t * q * t⁻¹ = q⁻¹ := by
     intro q hq
     have h1 := zg (f t) (zs t zl) (f q) ⟨q, hq, rfl⟩
     have hζ : t * q * t⁻¹ * q ∈ Z := by
       apply (eq_one_iff _).mp
       change f (t * q * t⁻¹ * q) = 1
       rw [map_mul, map_mul, map_mul, map_inv, h1, inv_mul_cancel]
     set ζ := t * q * t⁻¹ * q with hζdef
     have e1 : t * q * t⁻¹ = ζ * q⁻¹ := by rw [hζdef]; group
     have e2 : t * ζ * t⁻¹ = ζ⁻¹ := zt t zl ζ hζ
     have e3 : q = ζ⁻¹ * (q * ζ⁻¹) := by
       have h3 : t * (t * q * t⁻¹) * t⁻¹ = q := by
         rw [zm]
         calc t * (t * q * t) * t = (t * t) * q * (t * t) := by group
           _ = q := by rw [← pow_two, zk, one_mul, mul_one]
       have z1 : t * (ζ * q⁻¹) * t⁻¹ = q := by rw [← e1]; exact h3
       calc q = t * (ζ * q⁻¹) * t⁻¹ := z1.symm
         _ = (t * ζ * t⁻¹) * (t * q * t⁻¹)⁻¹ := by group
         _ = ζ⁻¹ * (ζ * q⁻¹)⁻¹ := by rw [e2, e1]
         _ = ζ⁻¹ * (q * ζ⁻¹) := by group
     have zb : q * ζ⁻¹ = ζ⁻¹ * q := (Z.inv_mem hζ).2 q hq
     have hζ2 : ζ ^ 2 = 1 := by
       rw [zb, ← mul_assoc] at e3
       have h5 : ζ⁻¹ * ζ⁻¹ = 1 := by
         have : (ζ⁻¹ * ζ⁻¹) * q = 1 * q := by rw [one_mul]; exact e3.symm
         exact mul_right_cancel this
       have h6 : (ζ ^ 2)⁻¹ = 1 := by rw [pow_two, mul_inv_rev]; exact h5
       exact inv_eq_one.mp h6
     have hζ1 := q0H hζ2 (zu ζ (z4 hζ))
     rw [e1, hζ1, one_mul]
   have z7 : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
     intro a ha b hb
     have h1 := zv (a * b) (Q.mul_mem ha hb)
     have h2 : t * (a * b) * t⁻¹ = (t * a * t⁻¹) * (t * b * t⁻¹) := by group
     rw [h2, zv a ha, zv b hb, mul_inv_rev] at h1
     have h3 : (a⁻¹ * b⁻¹)⁻¹ = (b⁻¹ * a⁻¹)⁻¹ := by rw [h1]
     simpa using h3.symm
   exact zt s hs q ⟨hq, fun r hr => z7 r hr q hq⟩
lemma false_of_mem_normal_three {G : Type} [Group G] [Finite G] (Q : Subgroup G) [Q.Normal]
   (z8 : IsPGroup 3 Q) (zw : ∀ g : G, g ^ 2 ∈ Q) (zl : Q.index ∣ 4)
   (zv : ∀ g : G, ∃ h : G, h * g * h⁻¹ = g⁻¹)
   {x : G} (zC : x ∈ Q) (hx : orderOf x = 9) (zB : ∃ g : G, g * x * g⁻¹ = x ^ 2)
   (hy : Q.index = 4 → ∃ y : G, y ≠ 1 ∧ (∃ k : ℕ, y ^ 2 ^ k = 1) ∧
     card (centralizer ({y} : Set G)) ≤ 8) : False := by
 classical
 have zP (a : G) (ha : a ∈ Q) : ∃ k : ℕ, a ^ 3 ^ k = 1 := by
   obtain ⟨k, hk⟩ := z8 ⟨a, ha⟩
   exact ⟨k, congrArg val hk⟩
 have z0 : (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) → False := by
   intro ze
   obtain ⟨g, hg⟩ := zB
   have h1 := conj_pow_iter hg 2
   have h2 : g ^ 2 * x = x * g ^ 2 := ze _ (zw g) x zC
   rw [h2, mul_inv_cancel_right] at h1
   have h3 : x ^ 3 = 1 := by
     have h4 : x * 1 = x * x ^ 3 := by
       rw [mul_one, ← pow_succ']; exact h1
     exact (mul_left_cancel h4).symm
   have := M3 h3
   rw [hx] at this
   omega
 have zO (u : G) (hu : ∀ q ∈ Q, u * q * u⁻¹ = q⁻¹) : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a := by
   intro a ha b hb
   have h1 := hu (a * b) (Q.mul_mem ha hb)
   have h2 : u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by group
   rw [h2, hu a ha, hu b hb, mul_inv_rev] at h1
   have h3 : (a⁻¹ * b⁻¹)⁻¹ = (b⁻¹ * a⁻¹)⁻¹ := by rw [h1]
   simpa using h3.symm
 have zf : Q.index = 1 ∨ Q.index = 2 ∨ Q.index = 4 := by
   have z2 : Q.index ∣ 2 ^ 2 := by norm_num; exact zl
   obtain ⟨i, hi, zn⟩ := (Nat.dvd_prime_pow prime_two).mp z2
   interval_cases i <;> simp_all
 rcases zf with h1 | h2 | h4
 ·
   have zy : Q = ⊤ := index_eq_one.mp h1
   obtain ⟨h, hh⟩ := zv x
   obtain ⟨k, hk⟩ := zP h (zy ▸ mem_top h)
   have zD : h * x * h⁻¹ = x ^ 8 := by
     rw [hh]
     apply inv_eq_of_mul_eq_one_left
     rw [← pow_succ]
     change x ^ 9 = 1
     rw [← hx]
     exact M4 x
   have h3 := conj_pow_iter zD (3 ^ k)
   rw [hk, one_mul, inv_one, mul_one] at h3
   have zp : 8 ^ 3 ^ k % 9 = 8 := by
     have zq : Odd (3 ^ k) := Odd.pow (by decide)
     obtain ⟨r, hr⟩ := zq
     rw [hr, pow_succ, pow_mul]
     have : (8 ^ 2) ^ r % 9 = 1 := by
       rw [Nat.pow_mod]; norm_num
     rw [mul_mod, this]
   have h5 : x ^ (8 ^ 3 ^ k) = x ^ 8 := by
     have h8 := pow_mod_orderOf x (8 ^ 3 ^ k)
     rw [hx, zp] at h8
     exact h8.symm
   rw [h5] at h3
   have h7 : x ^ 7 = 1 := by
     have h6 : x * 1 = x * x ^ 7 := by rw [mul_one, ← pow_succ']; exact h3
     exact (mul_left_cancel h6).symm
   have := M3 h7
   rw [hx] at this
   omega
 · obtain ⟨s, hs⟩ : ∃ s : G, s ∉ Q := by
     by_contra zg
     push Not at zg
     have : Q = ⊤ := Subgroup.eq_top_iff' Q |>.mpr zg
     rw [this, Subgroup.index_top] at h2
     omega
   exact z0 (zO s (q1d (card Q) G Q rfl z8 h2 zv s hs))
 · obtain ⟨y, zE, ⟨k, zK⟩, zG⟩ := hy h4
   have : Fact (Nat.Prime 2) := ⟨prime_two⟩
   have zQ (a : G) (zc : ∃ k : ℕ, a ^ 2 ^ k = 1) (zd : a ∈ Q) : a = 1 := by
     obtain ⟨k, hk⟩ := zc
     obtain ⟨j, hj⟩ := zP a zd
     have zh : orderOf a ∣ 2 ^ k := M3 hk
     have zi : orderOf a ∣ 3 ^ j := M3 hj
     have hc : Coprime (2 ^ k) (3 ^ j) := Coprime.pow k j (by norm_num)
     exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes hc zh zi)
   have zF : y ^ 2 = 1 := by
     apply zQ _ ⟨k, by rw [← pow_mul, mul_comm, pow_mul, zK, one_pow]⟩ (zw y)
   have zJ : y⁻¹ = y := by
     rw [pow_two] at zF
     exact inv_eq_of_mul_eq_one_left zF
   have zN : IsPGroup 2 (zpowers y) := by
     rintro ⟨g, hg⟩
     obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hg
     refine ⟨k, ?_⟩
     apply ext
     change (y ^ i) ^ 2 ^ k = 1
     rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zK, one_zpow]
   obtain ⟨T, hT⟩ := zN.exists_le_sylow
   have z6 : 2 ^ 2 ∣ card G := by
     rw [← index_mul_card Q, h4]; exact dvd_mul_right _ _
   have z7 : 4 ∣ card T := T.pow_dvd_card_of_pow_dvd_card z6
   have za : ∀ a ∈ (T : Subgroup G), a ^ 2 = 1 := by
     intro a ha
     obtain ⟨j, hj⟩ := T.isPGroup' ⟨a, ha⟩
     have zo : a ^ 2 ^ j = 1 := congrArg val hj
     exact zQ _ ⟨j, by rw [← pow_mul, mul_comm, pow_mul, zo, one_pow]⟩ (zw a)
   have z9 : (T : Subgroup G) ≤ centralizer ({y} : Set G) := by
     intro a ha
     apply mem_centralizer_iff.mpr
     intro u hu
     rw [Set.mem_singleton_iff] at hu
     subst hu
     have zI : u ∈ (T : Subgroup G) := hT (mem_zpowers u)
     have h1 := za (u * a) ((T : Subgroup G).mul_mem zI ha)
     have h2 := za u zI
     have h3 := za a ha
     rw [pow_two] at h1 h2 h3
     have zb : a⁻¹ = a := inv_eq_of_mul_eq_one_left h3
     have zz : u⁻¹ = u := inv_eq_of_mul_eq_one_left h2
     have zA : (u * a)⁻¹ = u * a := inv_eq_of_mul_eq_one_left h1
     rw [mul_inv_rev, zb, zz] at zA
     exact zA.symm
   have z5 : 4 ∣ card (centralizer ({y} : Set G)) :=
     z7.trans (card_dvd_of_le z9)
   have zj : ∀ q ∈ Q, y * q * y⁻¹ = q → q = 1 := by
     intro q hq zL
     by_contra zt
     have zu : q ∈ centralizer ({y} : Set G) := by
       apply mem_centralizer_iff.mpr
       intro u hu
       rw [Set.mem_singleton_iff] at hu
       subst hu
       exact M2.mp zL
     obtain ⟨j, hj⟩ := zP q hq
     have hd : orderOf q ∣ 3 ^ j := M3 hj
     obtain ⟨i, hi, zn⟩ := (Nat.dvd_prime_pow prime_three).mp hd
     have zk : i ≠ 0 := by
       rintro rfl
       rw [pow_zero] at zn
       exact zt (orderOf_eq_one_iff.mp zn)
     have z4 : 3 ∣ orderOf q := zn ▸ dvd_pow_self 3 zk
     have z3 : 3 ∣ card (centralizer ({y} : Set G)) := by
       have h1 : orderOf (⟨q, zu⟩ : centralizer ({y} : Set G)) = orderOf q :=
         orderOf_mk q zu
       exact z4.trans (h1 ▸ orderOf_dvd_natCard _)
     have z1 : 12 ∣ card (centralizer ({y} : Set G)) :=
       (show Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd z5 z3
     have zr : 0 < card (centralizer ({y} : Set G)) := card_pos
     have := le_of_dvd zr z1
     omega
   have zH : ∀ q ∈ Q, y * q * y⁻¹ = q⁻¹ := by
     let ψ : Q → Q := fun r =>
       ⟨(r : G)⁻¹ * (y * r * y⁻¹),
         Q.mul_mem (Q.inv_mem r.2) (Subgroup.Normal.conj_mem inferInstance _ r.2 y)⟩
     have zm : Function.Injective ψ := by
       intro r r' h
       have h1 : (r : G)⁻¹ * (y * r * y⁻¹) = (r' : G)⁻¹ * (y * r' * y⁻¹) :=
         congrArg val h
       have h2 : y * ((r' : G) * (r : G)⁻¹) * y⁻¹ = (r' : G) * (r : G)⁻¹ := by
         have e : y * ((r' : G) * (r : G)⁻¹) * y⁻¹ =
             (y * r' * y⁻¹) * (y * r * y⁻¹)⁻¹ := by group
         have e2 : y * r' * y⁻¹ = (r' : G) * ((r : G)⁻¹ * (y * r * y⁻¹)) := by
           rw [h1]; group
         rw [e, e2]; group
       have h3 := zj _ (Q.mul_mem r'.2 (Q.inv_mem r.2)) h2
       apply ext
       have : (r' : G) = r := by
         have := mul_inv_eq_one.mp h3
         exact this
       exact this.symm
     have zx : Function.Surjective ψ := Finite.surjective_of_injective zm
     intro q hq
     obtain ⟨r, hr⟩ := zx ⟨q, hq⟩
     have zs : q = (r : G)⁻¹ * (y * r * y⁻¹) := (congrArg val hr).symm
     have zM : y * y = 1 := by rw [← pow_two]; exact zF
     rw [zs]
     calc y * ((r : G)⁻¹ * (y * r * y⁻¹)) * y⁻¹
         = (y * (r : G)⁻¹ * y⁻¹) * ((y * y) * r * (y * y)⁻¹) := by group
       _ = y * (r : G)⁻¹ * y⁻¹ * r := by rw [zM]; group
       _ = ((r : G)⁻¹ * (y * r * y⁻¹))⁻¹ := by group
   exact z0 (zO y zH)
end OMA.NineNotInQ
namespace OMA.NineLayer
open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q0J {G:Type} [Group G] [Fintype G] [Group.IsSolvable G]
   [Nontrivial G] (h:HasDistinctConjClassSizes G)
   (hs:∃ a b c:ℕ,card G=2^a*3^b*5^c) (z2:3600∣card G)
   (z4:∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
     card (centralizer ({g}:Set G))≠10)
   (za:∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) :
   ∃ y:G,card (centralizer ({y}:Set G))=8:=by
 classical
 by_contra zd
 push Not at zd
 obtain ⟨a,b,c,hG⟩:=hs
 have z1:16∣card G:=Dvd.dvd.trans (by norm_num) z2
 have z5:¬ Nonempty (G ≃* Equiv.Perm (Fin 3)):=by
   rintro ⟨e⟩;have hc:=card_congr e.toEquiv;rw [card_perm,card_fin] at hc;rw [hc] at z2;revert z2;decide
 have zc:2^a*3^(b+3)*5^c≠0:=by positivity
 have z7:card G∣2^a*3^(b+3)*5^c:=⟨27,by rw [hG];ring⟩
 have z0:1080∣2^a*3^(b+3)*5^c:=by
   have z3:40∣card G:=Dvd.dvd.trans (by norm_num) z2
   obtain ⟨t,ht⟩:=z3
   exact ⟨t,by rw [show 2^a*3^(b+3)*5^c=27*(2^a*3^b*5^c) by ring, ← hG,ht];ring⟩
 have zf:({1,2,3,4,5,6,8,10,15,45,135}:Finset ℕ)⊆(2^a*3^(b+3)*5^c).divisors:=by
   intro t ht;simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rw [mem_divisors]
   rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     exact ⟨Dvd.dvd.trans (by norm_num) z0,zc⟩
 have zb:∀ g:G,card (centralizer ({g}:Set G))∉({1,2,3,4,5,6,8,10,15,45,135}:Finset ℕ):=by
   intro g hg;simp only [Finset.mem_insert,Finset.mem_singleton] at hg
   rcases hg with e | e | e | e | e | e | e | e | e | e | e
   · have z6:=card_eq_one.mp e
     have z9:g∈centralizer ({g}:Set G) :=
       mem_centralizer_singleton_iff.mpr rfl
     rw [z6] at z9
     have z8:g=1:=mem_bot.mp z9;obtain ⟨y,hy⟩:=exists_ne (1:G)
     have zh:y∈centralizer ({g}:Set G):=by
       rw [z8]
       exact mem_centralizer_singleton_iff.mpr (by rw [mul_one,one_mul])
     rw [z6] at zh
     exact hy (mem_bot.mp zh)
   · exact z5 (nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two h e)
   · exact z5 (nonempty_mulEquiv_perm_three_of_card_centralizer_eq_three h e)
   · obtain ⟨P,hP⟩:=exists_sylow_two_card_le_eight_of_centralizer_four h e
     have hd:=P.pow_dvd_card_of_pow_dvd_card (n:=4) z1;have hl:=le_of_dvd card_pos hd;omega
   · exact card_centralizer_ne_prime_of_five_le h prime_five (by decide) g e
   · exact (z4 g).1 e
   · exact zd g e
   · exact (z4 g).2 e
   · exact za g 0 (e.trans (by norm_num))
   · exact za g 1 (e.trans (by norm_num))
   · exact za g 2 (e.trans (by norm_num))
 have zi:=one_add_sum_forbidden_le h zc z7 _ zf zb
 have zg : ∑ d∈({1,2,3,4,5,6,8,10,15,45,135}:Finset ℕ),(1:ℚ) / d=2993 / 1080:=by
   norm_num [Finset.sum_insert]
 have ze:((ArithmeticFunction.sigma 1 (2^a*3^(b+3)*5^c):ℕ):ℚ) / ((2^a*3^(b+3)*5^c:ℕ):ℚ) < 15 / 4:=by
   rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
   have hb:=sigma_bound a (b+3) c
   have h':((4*ArithmeticFunction.sigma 1 (2^a*3^(b+3)*5^c):ℕ):ℚ) < ((15*(2^a*3^(b+3)*5^c):ℕ):ℚ):=by
     exact_mod_cast hb
   push_cast at h' ⊢
   linarith
 rw [zg] at zi
 linarith
lemma not_mem_three_layer {G:Type} [Group G] [Fintype G] [Group.IsSolvable G]
   [Nontrivial G] (h:HasDistinctConjClassSizes G)
   (hs:∃ a b c:ℕ,card G=2^a*3^b*5^c) (z4:3600∣card G)
   (z7:∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
     card (centralizer ({g}:Set G))≠10)
   (zu:∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5)
   {x:G} (hx:orderOf x=9) (hc:card (centralizer ({x}:Set G))=9)
   (N M:Subgroup G) [N.Normal] [M.Normal] (za:N ≤ M) (hN:¬ 3∣card N)
   (z8:IsPGroup 3 (M.map (mk' N)))
   (zb:∀ R:Subgroup (G⧸M),R.Normal → IsPGroup 3 R → R=⊥):x∉M:=by
 classical
 intro zM
 have zg:¬ Nonempty (G ≃* Equiv.Perm (Fin 3)):=by
   rintro ⟨e⟩;have hc:=card_congr e.toEquiv;rw [card_perm,card_fin] at hc;rw [hc] at z4;revert z4;decide
 have z0:16∣card G:=Dvd.dvd.trans (by norm_num) z4
 have zw:card (G⧸M) ≤ 9:=by
   have h1:=card_centralizer_quotient_le M x;have h2:mk' M x=1:=(eq_one_iff x).mpr zM;rw [h2] at h1
   have ht:centralizer ({1}:Set (G⧸M))=⊤:=by
     rw [centralizer_eq_top_iff_subset];simp
   rw [ht,card_top,hc] at h1
   exact h1
 have zG:∀ g:G⧸M,∀(A:Type) [CommGroup A] (φ:(G⧸M) →* A),φ g^2=1:=by
   intro g A _ φ;obtain ⟨g,rfl⟩:=M6 M g;have h1:=sq_mem_commutator h g;have h2:=Abelianization.commutator_subset_ker (φ.comp (mk' M)) h1;rw [MonoidHom.mem_ker,map_pow] at h2;exact h2
 have zo:card (G⧸M)∣card G:=by
   rw [M5 M];exact dvd_mul_right _ _
 have z1:∃ i:ℕ,card (G⧸M)=2^i:=by
   by_contra zA
   obtain ⟨a,b,c,hG⟩:=hs;have zE:0 < card (G⧸M):=card_pos
   have z3:3∣card (G⧸M)∨5∣card (G⧸M):=by
     by_contra zj
     push Not at zj
     apply zA
     have zk:Coprime (card (G⧸M)) (3^b*5^c) :=
       Coprime.mul_right
         (Coprime.pow_right b ((coprime_comm.mp
           ((Nat.Prime.coprime_iff_not_dvd prime_three).mpr zj.1))))
         (Coprime.pow_right c ((coprime_comm.mp
           ((Nat.Prime.coprime_iff_not_dvd prime_five).mpr zj.2))))
     have hd:card (G⧸M)∣2^a*(3^b*5^c):=by
       rw [← mul_assoc, ← hG];exact zo
     have zn:card (G⧸M)∣2^a:=zk.dvd_of_dvd_mul_right hd
     obtain ⟨i,_,hi⟩:=(Nat.dvd_prime_pow prime_two).mp zn;exact ⟨i,hi⟩
   rcases z3 with h3 | h5
   ·
     have:Fact (Nat.Prime 3):=⟨prime_three⟩
     obtain ⟨P⟩:Nonempty (Sylow 3 (G⧸M)):=inferInstance
     have zd:(P:Subgroup (G⧸M))≠⊥:=by
       intro hb
       have h1:=P.pow_dvd_card_of_pow_dvd_card (n:=1) (by simpa using h3)
       rw [hb,card_bot] at h1;omega
     have zc:(P:Subgroup (G⧸M)).Normal:=by
       have zq:(P:Subgroup (G⧸M)).index ≤ 3:=by
         have h1:=P.pow_dvd_card_of_pow_dvd_card (n:=1) (by simpa using h3)
         have h2:=index_mul_card (P:Subgroup (G⧸M))
         have z2:3 ≤ card (P:Subgroup (G⧸M)):=le_of_dvd card_pos (by simpa using h1)
         by_contra zj
         push Not at zj
         nlinarith
       have zr:(P:Subgroup (G⧸M)).index≠0:=Subgroup.index_ne_zero_of_finite
       have zB:¬ 3∣(P:Subgroup (G⧸M)).index:=P.not_dvd_index
       have zh:(P:Subgroup (G⧸M)).index=1∨(P:Subgroup (G⧸M)).index=2:=by
         have:(P:Subgroup (G⧸M)).index≠3:=fun e=>zB (by rw [e])
         omega
       rcases zh with e | e
       · rw [index_eq_one.mp e];infer_instance
       · exact normal_of_index_eq_two e
     exact zd (zb _ zc P.isPGroup')
   ·
     have z5:card (G⧸M)=5:=by
       obtain ⟨t,ht⟩:=h5
       have:t=1:=by nlinarith
       rw [ht,this]
     have:Fact (Nat.Prime 5):=⟨prime_five⟩
     have zl:IsCyclic (G⧸M):=isCyclic_of_prime_card z5;let _:CommGroup (G⧸M):=IsCyclic.commGroup
     have zf:∀ g:G⧸M,g=1:=by
       intro g;have h2:=zG g (G⧸M) (MonoidHom.id _);have z6:g^5=1:=z5 ▸ pow_card_eq_one';have zm:=M3 h2;have zn:=M3 z6
       exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes (by norm_num) zm zn)
     have:card (G⧸M)=1:=card_eq_one_iff_unique.mpr
       ⟨⟨fun a b=>(zf a).trans (zf b).symm⟩,⟨1⟩⟩
     omega
 obtain ⟨i,hi⟩:=z1
 have:Fact (Nat.Prime 2):=⟨prime_two⟩;have zD:IsPGroup 2 (G⧸M):=IsPGroup.of_card hi
 have zy:∀ g:G,card (centralizer ({g}:Set G)) ∉
     ({2,4,6,10}:Finset ℕ):=by
   intro g hg
   simp only [Finset.mem_insert,Finset.mem_singleton] at hg
   rcases hg with e | e | e | e
   · exact zg (nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two h e)
   · obtain ⟨P,hP⟩:=exists_sylow_two_card_le_eight_of_centralizer_four h e
     have hd:=P.pow_dvd_card_of_pow_dvd_card (n:=4) z0;have hl:=le_of_dvd card_pos hd;omega
   · exact (z7 g).1 e
   · exact (z7 g).2 e
 have zv:card (G⧸M) ≤ 4 :=
   q0f h hs (Dvd.dvd.trans (by norm_num) z4) zy M zD
 have zp:i ≤ 2:=by
   by_contra zj
   have:2^3 ≤ 2^i:=pow_le_pow_right (by norm_num) (by omega)
   omega
 have zi:∀ a b:G⧸M,a*b=b*a:=by
   interval_cases i
   · intro a b
     have:=card_eq_one_iff_unique.mp (show card (G⧸M)=1 by rw [hi,pow_zero])
     exact this.1.elim _ _
   · have zl : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (show card (G ⧸ M) = 2 by rw [hi, pow_one])
     let _ : CommGroup (G ⧸ M) := IsCyclic.commGroup;exact fun a b=>mul_comm a b
   · let _:CommGroup (G⧸M):=IsPGroup.commGroupOfCardEqPrimeSq hi;exact fun a b=>mul_comm a b
 have zH:∀ g:G,g^2∈M:=by
   intro g
   let _:CommGroup (G⧸M):={ (inferInstance:Group (G⧸M)) with mul_comm:=zi }
   have h2:=zG (mk' M g) (G⧸M) (MonoidHom.id _);apply (eq_one_iff (g^2)).mp
   simpa using h2
 let f:=mk' N
 let Q:Subgroup (G⧸N):=M.map f;have ze:Q.Normal:=(inferInstance:M.Normal).map f (M6 N)
 have zs:Q.index=M.index:=by
   apply index_map_eq _ (M6 N)
   rw [ker_mk'];exact za
 have z9:M.index∣4:=by
   rw [index_eq_card,hi]
   exact (pow_dvd_pow 2 zp).trans (by norm_num)
 have zI:∀ g:G⧸N,g^2∈Q:=by
   intro g;obtain ⟨g,rfl⟩:=M6 N g
   exact ⟨g^2,zH g,by rw [map_pow]⟩
 have zF:∀ g:G⧸N,∃ k:G⧸N,k*g*k⁻¹=g⁻¹:=by
   intro g;obtain ⟨g,rfl⟩:=M6 N g;obtain ⟨k,hk⟩:=isConj_iff.mp (isConj_inv h g)
   exact ⟨f k,by rw [← map_inv, ← map_mul, ← map_mul,hk,map_inv]⟩
 have zL:x^9=1:=hx ▸ M4 x
 have zN:orderOf (f x)=9:=by
   have hd:orderOf (f x)∣3^2:=M3 (by rw [← map_pow];norm_num [zL])
   obtain ⟨j,hj,zt⟩:=(Nat.dvd_prime_pow prime_three).mp hd
   have zK:x^3∉N:=by
     intro zx
     have zC:orderOf (x^3)=3:=by
       rw [orderOf_pow,hx];norm_num
     have h1:orderOf (⟨x^3,zx⟩:N)=3:=(orderOf_mk _ zx).trans zC
     exact hN (h1 ▸ orderOf_dvd_natCard _)
   have zz:(f x)^3≠1:=by
     rw [← map_pow];exact fun e=>zK ((eq_one_iff _).mp e)
   interval_cases j
   · exfalso;apply zz
     rw [pow_zero] at zt;rw [orderOf_eq_one_iff.mp zt,one_pow]
   · exfalso;apply zz
     rw [pow_one] at zt;rw [← zt];exact M4 _
   · rw [zt];norm_num
 have zJ:∃ g:G⧸N,g*f x*g⁻¹=f x^2:=by
   have zk:Coprime 2 (orderOf x):=by rw [hx];norm_num
   obtain ⟨k,hk⟩:=isConj_iff.mp (isConj_pow_of_coprime h x zk)
   exact ⟨f k,by rw [← map_inv, ← map_mul, ← map_mul,hk,map_pow]⟩
 have zO:Q.index=4 → ∃ y:G⧸N,y≠1∧(∃ k:ℕ,y^2^k=1) ∧
     card (centralizer ({y}:Set (G⧸N))) ≤ 8:=by
   intro _
   obtain ⟨y,hy⟩:=q0J h hs z4 z7 zu
   have zP:card (centralizer ({f y}:Set (G⧸N))) ≤ 8 :=
     (card_centralizer_quotient_le N y).trans hy.le
   refine ⟨f y, ?_,⟨3, ?_⟩,zP⟩
   · intro e
     rw [e] at zP
     have ht:centralizer ({1}:Set (G⧸N))=⊤:=by
       rw [centralizer_eq_top_iff_subset];simp
     rw [ht,card_top] at zP
     have h9:9∣card (G⧸N):=zN ▸ orderOf_dvd_natCard (f x);have:=le_of_dvd card_pos h9;omega
   · let z:centralizer ({y}:Set G) :=
       ⟨y,mem_centralizer_singleton_iff.mpr rfl⟩
     have h1:z^8=1:=hy ▸ pow_card_eq_one'
     have h2:y^8=1:=congrArg val h1;rw [← map_pow];norm_num [h2]
 exact OMA.NineNotInQ.false_of_mem_normal_three Q z8 zI (zs ▸ z9) zF
   ⟨x,zM,rfl⟩ zN zJ zO
end OMA.NineLayer
namespace OMA.N2
def H1:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  ∀ x:G,card (centralizer ({x}:Set G))≠6 ∧
   card (centralizer ({x}:Set G))≠10
def H2:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  ∀(x:G) (k:ℕ),card (centralizer ({x}:Set G))≠3^(k+1)*5
def H3:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
   card (centralizer ({g}:Set G))≠10) →
  (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
  (∃ x:G,card (centralizer ({x}:Set G))=9) →
  ∀(z:G) (k:ℕ),card (centralizer ({z}:Set G))≠3^(k+3)
def H4:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
   card (centralizer ({g}:Set G))≠10) →
  (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
  (∃ x:G,card (centralizer ({x}:Set G))=9) →
  ∀ s:G,card (centralizer ({s}:Set G))≠25 ∧
   card (centralizer ({s}:Set G))≠125 ∧
   card (centralizer ({s}:Set G))≠625
lemma main:H1 → H2 → H3 → H4 → OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4:=by
 intro h1 h2 h3 h4 G _ _ _ _ h ih hs z1 x hx
 classical
 have z7:∃ x:G,card (centralizer ({x}:Set G))=9:=⟨x,hx⟩;obtain ⟨a,b,c,hG⟩:=hs
 have z2:∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
     card (centralizer ({g}:Set G))≠10 :=
   fun g=>h1 G h ih ⟨a,b,c,hG⟩ z1 g
 have za:∀(g:G) (k:ℕ),
     card (centralizer ({g}:Set G))≠3^(k+1)*5:=fun g k=>h2 G h g k
 have z0:16∣card G:=Dvd.dvd.trans (by norm_num) z1
 have z3:¬ Nonempty (G ≃* Equiv.Perm (Fin 3)):=by
   rintro ⟨e⟩;have hc:=card_congr e.toEquiv;rw [card_perm,card_fin] at hc;rw [hc] at z1;revert z1;decide
 have zc:2^a*3^(b+5)*5^(c+4)≠0:=by positivity
 have z6:card G∣2^a*3^(b+5)*5^(c+4):=⟨151875,by rw [hG];ring⟩
 have z4:607500∣2^a*3^(b+5)*5^(c+4):=by
   have h4:4∣card G:=Dvd.dvd.trans (by norm_num) z1
   obtain ⟨t,ht⟩:=h4
   exact ⟨t, by rw [show 2 ^ a * 3 ^ (b + 5) * 5 ^ (c + 4) = 151875 * (2 ^ a * 3 ^ b * 5 ^ c) by ring,
     ← hG, ht]; ring⟩
 have ze:({1,2,3,4,5,6,10,15,45,135,405,27,81,243,25,125,625}:Finset ℕ) ⊆
     (2^a*3^(b+5)*5^(c+4)).divisors:=by
   intro t ht
   simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rw [mem_divisors]
   rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
     rfl | rfl | rfl | rfl <;>
     exact ⟨Dvd.dvd.trans (by norm_num) z4,zc⟩
 have zb:∀ g:G,card (centralizer ({g}:Set G)) ∉
     ({1,2,3,4,5,6,10,15,45,135,405,27,81,243,25,125,625}:Finset ℕ):=by
   intro g hg
   simp only [Finset.mem_insert,Finset.mem_singleton] at hg
   rcases hg with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
   · have z5:=card_eq_one.mp e
     have z9:g∈centralizer ({g}:Set G) :=
       mem_centralizer_singleton_iff.mpr rfl
     rw [z5] at z9
     have z8:g=1:=mem_bot.mp z9;obtain ⟨y,hy⟩:=exists_ne (1:G)
     have zg:y∈centralizer ({g}:Set G):=by
       rw [z8]
       exact mem_centralizer_singleton_iff.mpr (by rw [mul_one,one_mul])
     rw [z5] at zg
     exact hy (mem_bot.mp zg)
   · exact z3
       (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two
         h e)
   · exact z3
       (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_three
         h e)
   · obtain ⟨P,hP⟩ :=
       OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.exists_sylow_two_card_le_eight_of_centralizer_four
         h e
     have hd:=P.pow_dvd_card_of_pow_dvd_card (n:=4) z0
     have hl:=le_of_dvd card_pos hd;omega
   · exact
       OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.card_centralizer_ne_prime_of_five_le
         h prime_five (by decide) g e
   · exact (h1 G h ih ⟨a,b,c,hG⟩ z1 g).1 e
   · exact (h1 G h ih ⟨a,b,c,hG⟩ z1 g).2 e
   · exact h2 G h g 0 (e.trans (by norm_num))
   · exact h2 G h g 1 (e.trans (by norm_num))
   · exact h2 G h g 2 (e.trans (by norm_num))
   · exact h2 G h g 3 (e.trans (by norm_num))
   · exact h3 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g 0 (e.trans (by norm_num))
   · exact h3 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g 1 (e.trans (by norm_num))
   · exact h3 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g 2 (e.trans (by norm_num))
   · exact (h4 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g).1 e
   · exact (h4 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g).2.1 e
   · exact (h4 G h ih ⟨a,b,c,hG⟩ z1 z2 za z7 g).2.2 e
 have zh :=
   OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.one_add_sum_forbidden_le
     h zc z6 _ ze zb
 have zf : ∑ d∈({1,2,3,4,5,6,10,15,45,135,405,27,81,243,25,125,625}:Finset ℕ),(1:ℚ) / d =
     1671757 / 607500:=by
   norm_num [Finset.sum_insert]
 have zd:((ArithmeticFunction.sigma 1 (2^a*3^(b+5)*5^(c+4)):ℕ):ℚ) /
     ((2^a*3^(b+5)*5^(c+4):ℕ):ℚ) < 15 / 4:=by
   rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
   have hb :=
     OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.sigma_bound a (b+5) (c+4)
   have h':((4*ArithmeticFunction.sigma 1 (2^a*3^(b+5)*5^(c+4)):ℕ):ℚ) <
       ((15*(2^a*3^(b+5)*5^(c+4)):ℕ):ℚ):=by
     exact_mod_cast hb
   push_cast at h' ⊢
   linarith
 rw [zf] at zh
 linarith
end OMA.N2
namespace OMA.N4
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q0c {A : Type*} [CommGroup A] [Finite A] (φ : A →* A)
   (h3 : ∀ a, φ (φ (φ a)) = 1) : card A ≤ card φ.ker ^ 3 := by
 have z2 : ∀ (B : Subgroup A), card B ≤
     card φ.ker * card (B.map φ) := by
   intro B
   let ψ : B →* A := φ.comp B.subtype
   have h1 : card B = card (B ⧸ ψ.ker) * card ψ.ker :=
     M5 ψ.ker
   have h2 : card (B ⧸ ψ.ker) = card ψ.range :=
     card_congr (quotientKerEquivRange ψ).toEquiv
   have z0 : ψ.range = B.map φ := by
     ext y
     constructor
     · rintro ⟨b, rfl⟩
       exact ⟨b, b.2, rfl⟩
     · rintro ⟨b, hb, rfl⟩
       exact ⟨⟨b, hb⟩, rfl⟩
   have h4 : card ψ.ker ≤ card φ.ker := by
     apply card_le_card_of_injective (fun b : ψ.ker => (⟨(b : B), b.2⟩ : φ.ker))
     intro a b z1
     apply ext
     apply ext
     exact congrArg (fun t : φ.ker => (t : A)) z1
   rw [h1, h2, z0, mul_comm]
   exact Nat.mul_le_mul_right _ h4
 have k1 := z2 ⊤
 have k2 := z2 ((⊤ : Subgroup A).map φ)
 have k3 : card (((⊤ : Subgroup A).map φ).map φ) ≤ card φ.ker := by
   apply card_le_of_le
   rintro y ⟨z, ⟨a, _, rfl⟩, rfl⟩
   exact h3 a
 have k0 : card A = card (⊤ : Subgroup A) := (card_top).symm
 rw [k0]
 calc card (⊤ : Subgroup A) ≤ card φ.ker * card ((⊤ : Subgroup A).map φ) := k1
   _ ≤ card φ.ker * (card φ.ker * card (((⊤ : Subgroup A).map φ).map φ)) :=
     Nat.mul_le_mul_left _ k2
   _ ≤ card φ.ker * (card φ.ker * card φ.ker) :=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ k3)
   _ = card φ.ker ^ 3 := by ring
lemma q0v {A:Type*} [CommGroup A] (a b d e:A) (hb:b^3=1) (hd:d^3=1)
   (he:e=a):(e / d) / (d / b) / ((d / b) / (b / a))=1:=by
 subst he
 have h:(e / d) / (d / b) / ((d / b) / (b / e))=b^3 / d^3:=by
   simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,pow_succ,pow_zero,one_mul];simp only [mul_comm,mul_left_comm,mul_assoc];simp
   rw [show e * (d⁻¹ * (d⁻¹ * (d⁻¹ * e⁻¹))) = (d⁻¹ * (d⁻¹ * d⁻¹)) * (e * e⁻¹) by ac_rfl,
     mul_inv_cancel, mul_one]
 rw [h,hb,hd,div_one]
lemma q0r {G : Type*} [Group G] [Finite G]
   (M : Subgroup G) [M.Normal] (hM : card M ∣ 27) {y : G} (hy : ∃ k : ℕ, y ^ 5 ^ k = 1) :
   ∀ m ∈ M, y * m * y⁻¹ = m := by
 classical
 obtain ⟨k, hk⟩ := hy
 let P5 : Subgroup G := zpowers y
 have : Fact (Nat.Prime 5) := ⟨by decide⟩
 have z3 : IsPGroup 5 P5 := by
   rintro ⟨g, hg⟩
   obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hg
   refine ⟨k, ?_⟩
   apply ext
   change (y ^ i) ^ 5 ^ k = 1
   rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
 let _ : MulAction P5 M := MulAction.compHom M ((MulAut.conjNormal (H := M)).comp P5.subtype)
 let FM : Subgroup M :=
   { carrier := { m : M | y * (m : G) * y⁻¹ = (m : G) }
     mul_mem' := by
       intro a b ha hb
       change y * (a : G) * y⁻¹ = (a : G) at ha
       change y * (b : G) * y⁻¹ = (b : G) at hb
       change y * ((a : G) * (b : G)) * y⁻¹ = (a : G) * (b : G)
       calc y * ((a : G) * (b : G)) * y⁻¹ = (y * (a : G) * y⁻¹) * (y * (b : G) * y⁻¹) := by group
         _ = (a : G) * (b : G) := by rw [ha, hb]
     one_mem' := by simp
     inv_mem' := by
       intro a ha
       change y * (a : G) * y⁻¹ = (a : G) at ha
       change y * (a : G)⁻¹ * y⁻¹ = (a : G)⁻¹
       calc y * (a : G)⁻¹ * y⁻¹ = (y * (a : G) * y⁻¹)⁻¹ := by group
         _ = (a : G)⁻¹ := by rw [ha] }
 have z7 : (FM : Set M) = MulAction.fixedPoints P5 M := by
   ext m
   simp only [SetLike.mem_coe, FM, mem_mk, MulAction.mem_fixedPoints]
   constructor
   · intro hm ⟨g, hg⟩
     change y * (m : G) * y⁻¹ = (m : G) at hm
     obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
     apply ext
     change y ^ k * (m : G) * (y ^ k)⁻¹ = (m : G)
     have z6 : Commute y (m : G) := M2.mp hm
     exact M2.mpr (z6.zpow_left k)
   · intro z4
     have zc : (⟨y, mem_zpowers y⟩ : P5) • m = m := z4 ⟨y, mem_zpowers y⟩
     exact congrArg val zc
 have zb : card M ≡ card (MulAction.fixedPoints P5 M) [MOD 5] :=
   z3.card_modEq_card_fixedPoints M
 have z5 : card (MulAction.fixedPoints P5 M) = card FM := by
   rw [← z7]; rfl
 rw [z5] at zb
 have z2 : card FM ∣ card M := card_subgroup_dvd_card FM
 have z0 : card FM = card M := by
   change card M % 5 = card FM % 5 at zb
   obtain ⟨i, hi, z8⟩ := (Nat.dvd_prime_pow prime_three).mp (show card M ∣ 3 ^ 3 from hM)
   rw [z8] at z2 zb ⊢
   obtain ⟨j, hj, z9⟩ := (Nat.dvd_prime_pow prime_three).mp z2
   rw [z9] at zb ⊢
   interval_cases i <;> interval_cases j <;> simp_all
 have z1 : FM = ⊤ := eq_top_of_card_eq FM z0
 intro m hm
 have za : (⟨m, hm⟩ : M) ∈ FM := by rw [z1]; exact mem_top _
 exact za
lemma q0d {G : Type*} [Group G] [Finite G] (A : Subgroup G) [A.Normal]
   (z3 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (z1 : ∀ a ∈ A, a ^ 3 = 1) {x : G}
   (zu : x ^ 9 = 1) (hC : card (centralizer ({x} : Set G)) ≤ 9) :
   card A ≤ 27 := by
 classical
 let C := centralizer ({x} : Set G)
 have zE (c : G) : c ∈ C ↔ x * c * x⁻¹ = c := by
   constructor
   · intro hc
     have := mem_centralizer_iff.mp hc x (Set.mem_singleton x)
     rw [this, mul_inv_cancel_right]
   · intro hc
     apply mem_centralizer_iff.mpr
     intro t ht
     rw [Set.mem_singleton_iff] at ht
     subst ht
     exact M2.mp hc
 have zw : x ∈ C := (zE x).mpr (by group)
 by_cases zv : x ∈ A
 · have zm : A ≤ C := by
     intro a ha
     rw [zE, z3 x zv a ha, mul_inv_cancel_right]
   exact (card_le_of_le zm).trans (hC.trans (by norm_num))
 have zt : ∀ a ∈ A, x ^ 3 * a * (x ^ 3)⁻¹ = a := by
   by_cases h3 : x ^ 3 = 1
   · intro a _; rw [h3]; group
   have ho : orderOf x = 9 := by
     have hd : orderOf x ∣ 3 ^ 2 := M3 zu
     obtain ⟨i, hi, zj⟩ := (Nat.dvd_prime_pow prime_three).mp hd
     interval_cases i
     · exfalso; apply h3
       rw [pow_zero] at zj
       rw [orderOf_eq_one_iff.mp zj, one_pow]
     · exfalso; apply h3
       rw [pow_one] at zj
       rw [← zj]; exact M4 x
     · rw [zj]; norm_num
   let Z := zpowers x
   have zc : Z ≤ C := by
     rw [zpowers_le]; exact zw
   have zd : card Z = 9 := by rw [card_zpowers, ho]
   have z9 : C = Z := (eq_of_le_of_card_ge zc (by rw [zd]; exact hC)).symm
   let H := A ⊔ Z
   have z2 : IsPGroup 3 A := by
     intro a
     refine ⟨1, ?_⟩
     apply ext
     simpa using z1 a a.2
   have zb : IsPGroup 3 Z := IsPGroup.of_card (n := 2) (by rw [zd]; norm_num)
   have : Fact (Nat.Prime 3) := ⟨prime_three⟩
   have za : IsPGroup 3 H := IsPGroup.to_sup_of_normal_left z2 zb
   have zx : x ∈ H := (le_sup_right : Z ≤ H) (mem_zpowers x)
   have zs : x ≠ 1 := fun e => h3 (by rw [e, one_pow])
   have : Nontrivial H := ⟨⟨⟨x, zx⟩, 1, fun e => zs (congrArg val e)⟩⟩
   have zf := za.center_nontrivial
   obtain ⟨⟨z, hz⟩, zz⟩ := exists_ne (1 : center H)
   have zD : (z : G) * x = x * (z : G) := by
     have := mem_center_iff.mp hz ⟨x, zx⟩
     exact (congrArg val this).symm
   have zB : (z : G) ∈ C := by
     rw [zE]
     rw [← zD, mul_inv_cancel_right]
   rw [z9] at zB
   obtain ⟨i, hi⟩ := mem_zpowers_iff.mp zB
   have zC : (z : G) ≠ 1 := by
     intro e
     apply zz
     apply ext
     apply ext
     exact e
   have zA : ∀ a ∈ A, (z : G) * a = a * (z : G) := by
     intro a ha
     have := mem_center_iff.mp hz ⟨a, (le_sup_left : A ≤ H) ha⟩
     exact (congrArg val this).symm
   have zr : ∃ m : ℕ, x ^ 3 = (z : G) ^ m := by
     have zi : x ^ i = x ^ (i % 9) := by
       have := zpow_mod_orderOf x i
       rw [ho] at this
       exact_mod_cast this.symm
     have zp : 0 ≤ i % 9 := Int.emod_nonneg _ (by norm_num)
     have zn : i % 9 < 9 := Int.emod_lt_of_pos _ (by norm_num)
     obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le zp
     rw [hj] at zi zn
     rw [zpow_natCast] at zi
     have zk : j < 9 := by exact_mod_cast zn
     have zy : (z : G) = x ^ j := by rw [← zi, hi]
     have zF (n : ℕ) : x ^ n = x ^ (n % 9) := by
       rw [← ho]; exact (pow_mod_orderOf x n).symm
     interval_cases j
     · exact (zC (by rw [zy, pow_zero])).elim
     · exact ⟨3, by rw [zy, ← pow_mul]⟩
     · exact ⟨6, by rw [zy, ← pow_mul, zF (2 * 6)]⟩
     · exact ⟨1, by rw [zy, pow_one]⟩
     · exact ⟨3, by rw [zy, ← pow_mul, zF (4 * 3)]⟩
     · exact ⟨6, by rw [zy, ← pow_mul, zF (5 * 6)]⟩
     · exact ⟨2, by rw [zy, ← pow_mul, zF (6 * 2)]⟩
     · exact ⟨3, by rw [zy, ← pow_mul, zF (7 * 3)]⟩
     · exact ⟨6, by rw [zy, ← pow_mul, zF (8 * 6)]⟩
   obtain ⟨m, hm⟩ := zr
   intro a ha
   rw [hm]
   have hc : Commute ((z : G) ^ m) a := (show Commute (z : G) a from zA a ha).pow_left m
   exact M2.mpr hc
 let _ : CommGroup A :=
   { (inferInstance : Group A) with mul_comm := fun a b => ext (z3 a a.2 b b.2) }
 let c : A →* A := (MulAut.conjNormal x : MulAut A).toMonoidHom
 have ze (a : A) : ((c a : A) : G) = x * a * x⁻¹ := rfl
 let φ : A →* A := c / MonoidHom.id A
 have hφ (a : A) : φ a = c a / a := rfl
 have hφ3 : ∀ a, φ (φ (φ a)) = 1 := by
   intro a
   have e3 : c (c (c a)) = a := by
     apply ext
     rw [ze, ze, ze]
     have := zt a a.2
     calc x * (x * (x * (a : G) * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * a * (x ^ 3)⁻¹ := by
           rw [show x ^ 3 = x * x * x by rw [pow_succ, pow_two]]
           group
       _ = a := this
   have z0 (b : A) : b ^ 3 = 1 := by
     apply ext
     simpa using z1 b b.2
   simp only [hφ, map_div]
   exact q0v a (c a) (c (c a)) (c (c (c a))) (z0 _) (z0 _) e3
 have zh := q0c φ hφ3
 have zl : card φ.ker ≤ 3 := by
   let B : Subgroup G := (φ.ker).map A.subtype
   have z7 : card B = card φ.ker :=
     (card_congr ((φ.ker).equivMapOfInjective A.subtype A.subtype_injective).toEquiv).symm
   have z6 : B ≤ C := by
     rintro _ ⟨a, ha, rfl⟩
     rw [zE]
     have h1 : c a / a = 1 := ha
     have h2 : c a = a := div_eq_one.mp h1
     have := congrArg (fun t : A => (t : G)) h2
     simpa [ze] using this
   have z5 : B ≤ A := by
     rintro _ ⟨a, _, rfl⟩
     exact a.2
   have zo : B ≠ C := fun e => zv (z5 (e ▸ zw))
   have zn : card B < card C :=
     lt_of_le_of_ne (card_le_of_le z6)
       (fun e => zo (eq_of_le_of_card_ge z6 e.ge))
   have zg : card B ∣ card C := card_dvd_of_le z6
   have z4 : IsPGroup 3 B := by
     rintro ⟨b, hb⟩
     refine ⟨1, ?_⟩
     apply ext
     simpa using z1 b (z5 hb)
   have : Fact (Nat.Prime 3) := ⟨prime_three⟩
   obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp z4
   rw [← z7, hn]
   rw [hn] at zn zg
   have z8 : card C ≤ 9 := hC
   have zq : 0 < card C := card_pos
   rcases n with _ | _ | n
   · norm_num
   · norm_num
   · exfalso
     have h9 : 9 ≤ 3 ^ (n + 1 + 1) := by
       have : 3 ^ 2 ≤ 3 ^ (n + 1 + 1) := pow_le_pow_right (by norm_num) (by omega)
       simpa using this
     omega
 calc card A ≤ card φ.ker ^ 3 := zh
   _ ≤ 3 ^ 3 := Nat.pow_le_pow_left zl 3
   _ = 27 := by norm_num
def q1X {G : Type*} [Group G] (Q : Subgroup G) : Subgroup G where
 carrier := {q | q ∈ Q ∧ (∀ r ∈ Q, r * q = q * r) ∧ q ^ 3 = 1}
 one_mem' := ⟨Q.one_mem, by simp, by simp⟩
 mul_mem' := by
   rintro a b ⟨ha, z1, z0⟩ ⟨hb, z3, z2⟩
   refine ⟨Q.mul_mem ha hb, ?_, ?_⟩
   · intro r hr
     rw [← mul_assoc, z1 r hr, mul_assoc, z3 r hr, mul_assoc]
   · have hc : Commute a b := (z3 a ha)
     rw [hc.mul_pow, z0, z2, one_mul]
 inv_mem' := by
   rintro a ⟨ha, z1, z0⟩
   refine ⟨Q.inv_mem ha, ?_, by rw [inv_pow, z0, inv_one]⟩
   intro r hr
   have := z1 r hr
   calc r * a⁻¹ = a⁻¹ * (a * r) * a⁻¹ := by group
     _ = a⁻¹ * (r * a) * a⁻¹ := by rw [this]
     _ = a⁻¹ * r := by group
instance omegaCenter_normal {G : Type*} [Group G] (Q : Subgroup G) [Q.Normal] :
   (q1X Q).Normal := by
 constructor
 rintro a ⟨ha, hac, ha3⟩ g
 refine ⟨Subgroup.Normal.conj_mem inferInstance a ha g, ?_, ?_⟩
 · intro r hr
   have hr' : g⁻¹ * r * g ∈ Q := by
     have := Subgroup.Normal.conj_mem (inferInstance : Q.Normal) r hr g⁻¹
     simpa using this
   have := hac _ hr'
   calc r * (g * a * g⁻¹) = g * ((g⁻¹ * r * g) * a) * g⁻¹ := by group
     _ = g * (a * (g⁻¹ * r * g)) * g⁻¹ := by rw [this]
     _ = g * a * g⁻¹ * r := by group
 · rw [conj_pow, ha3]; group
lemma q15
   (J:∀(G:Type) [Group G] [Finite G] (A:Subgroup G) [A.Normal],
     (∀ a∈A,∀ b∈A,a*b=b*a) → (∀ a∈A,a^3=1) → ∀ x:G,x^9=1 →
     card (centralizer ({x}:Set G)) ≤ 9 → card A ≤ 27)
   (F:∀(G:Type) [Group G] [Finite G] (M:Subgroup G) [M.Normal],card M∣27 →
     ∀ y:G,(∃ k:ℕ,y^5^k=1) → ∀ m∈M,y*m*y⁻¹=m) :
   ∀(n:ℕ) (G:Type) [Group G] [Finite G] (Q:Subgroup G) [Q.Normal],
     card Q=n → IsPGroup 3 Q → ∀ x s:G,x^9=1 →
     card (centralizer ({x}:Set G)) ≤ 9 → (∃ k:ℕ,s^5^k=1) →
     ∀ q∈Q,s*q*s⁻¹=q:=by
 intro n
 induction n using strong_induction_on with
 | _ n ih =>
   intro G _ _ Q _ hn zb x s zy hC hs q hq
   classical
   have:Fact (Nat.Prime 3):=⟨prime_three⟩
   by_cases hQ:Q=⊥
   · rw [hQ,mem_bot] at hq
     rw [hq];group
   have:Nontrivial Q:=(Subgroup.nontrivial_iff_ne_bot Q).mpr hQ
   let A:=q1X Q;have z3:A ≤ Q:=fun a ha=>ha.1;have z4:∀ a∈A,∀ b∈A,a*b=b*a:=fun a ha b hb=>hb.2.1 a ha.1;have z1:∀ a∈A,a^3=1:=fun a ha=>ha.2.2
   have z7:A≠⊥:=by
     have zj:=zb.center_nontrivial;have zh:IsPGroup 3 (center Q):=zb.to_subgroup _;obtain ⟨m,hm⟩:=(IsPGroup.iff_card).mp zh
     have zr:m≠0:=by
       rintro rfl;rw [pow_zero] at hm;have:=(card_eq_one_iff_unique.mp hm).1;exact not_subsingleton _ this
     have h3:3∣card (center Q):=hm ▸ dvd_pow_self 3 zr
     obtain ⟨z,hz⟩:=exists_prime_orderOf_dvd_card' 3 h3;intro zg
     have zB:((z:Q):G)∈A:=by
       refine ⟨(z:Q).2, ?_, ?_⟩
       · intro r hr
         have:=mem_center_iff.mp z.2 ⟨r,hr⟩;exact congrArg val this
       · have:=M4 z
         rw [hz] at this;have h2:=congrArg (fun t:center Q=>((t:Q):G)) this
         simpa using h2
     rw [zg,mem_bot] at zB
     have zA:z=1:=by
       apply ext
       apply ext
       exact zB
     rw [zA,orderOf_one] at hz
     omega
   have z0:card A ≤ 27:=J G A z4 z1 x zy hC
   have z2:IsPGroup 3 A:=by
     intro a;refine ⟨1, ?_⟩;apply ext
     simpa using z1 a a.2
   have z5:card A∣27:=by
     obtain ⟨m,hm⟩:=(IsPGroup.iff_card).mp z2;rw [hm] at z0 ⊢
     have zs:m ≤ 3:=by
       by_contra zk
       have:3^4 ≤ 3^m:=pow_le_pow_right (by norm_num) (by omega)
       omega
     exact (pow_dvd_pow 3 zs).trans (by norm_num)
   have zw:∀ a∈A,s*a*s⁻¹=a:=F G A z5 s hs
   let f:=mk' A;let Q':Subgroup (G⧸A):=Q.map f;have za:Q'.Normal:=(inferInstance:Q.Normal).map f (M6 A)
   have zi:card Q=card Q'*card A:=by
     have h1:=M5 (A.subgroupOf Q)
     have h2:card (A.subgroupOf Q)=card A :=
       card_congr (subgroupOfEquivOfLe z3).toEquiv
     have h3:card (Q⧸A.subgroupOf Q)=card Q':=by
       have zp:(f.comp Q.subtype).ker=A.subgroupOf Q:=by
         ext t;rw [MonoidHom.mem_ker,mem_subgroupOf];change f (t:G)=1↔_;exact eq_one_iff _
       have zu:(f.comp Q.subtype).range=Q':=by
         ext y
         constructor
         · rintro ⟨t,rfl⟩
           exact ⟨t,t.2,rfl⟩
         · rintro ⟨t,ht,rfl⟩
           exact ⟨⟨t,ht⟩,rfl⟩
       rw [← zp, ← zu]
       exact card_congr (quotientKerEquivRange (f.comp Q.subtype)).toEquiv
     rw [h1,h2,h3]
   have z6:1 < card A:=by
     rcases Nat.lt_or_ge 1 (card A) with h | h
     · exact h
     · exfalso
       have h1:card A=1:=le_antisymm h card_pos;exact z7 (card_eq_one.mp h1)
   have zq:card Q' < n:=by
     rw [← hn,zi];have:0 < card Q':=card_pos
     nlinarith
   have z9:IsPGroup 3 Q':=zb.map f
   have zz:(f x)^9=1:=by rw [← map_pow,zy,map_one]
   have z8:card (centralizer ({f x}:Set (G⧸A))) ≤ 9:=by
     let _:Fintype G:=Fintype.ofFinite G;exact (card_centralizer_quotient_le A x).trans hC
   obtain ⟨k,hk⟩:=hs
   have zv:∃ k:ℕ,(f s)^5^k=1:=⟨k,by rw [← map_pow,hk,map_one]⟩
   have zt:=ih (card Q') zq (G⧸A) Q' rfl z9 (f x) (f s) zz z8 zv (f q)
     ⟨q,hq,rfl⟩
   have zf:s*q*s⁻¹*q⁻¹∈A:=by
     have h1:f (s*q*s⁻¹*q⁻¹)=1:=by
       rw [map_mul,map_mul,map_mul,map_inv,map_inv,zt,mul_inv_cancel]
     exact (eq_one_iff _).mp h1
   set a:=s*q*s⁻¹*q⁻¹ with ha
   have zx:s*q*s⁻¹=a*q:=by rw [ha];group
   have zo:∀ j:ℕ,s^j*q*(s^j)⁻¹=a^j*q:=by
     intro j
     induction j with
     | zero=>simp
     | succ j ihj =>
       have h1:s^(j+1)*q*(s^(j+1))⁻¹=s*(s^j*q*(s^j)⁻¹)*s⁻¹:=by
         rw [pow_succ'];group
       have h2:s*(a^j*q)*s⁻¹=(s*a*s⁻¹)^j*(s*q*s⁻¹):=by
         rw [conj_pow];group
       rw [h1,ihj,h2,zw a zf,zx, ← mul_assoc, ← pow_succ]
   have h5:=zo (5^k)
   rw [hk] at h5
   have ze:a^5^k=1:=by
     have:q=a^5^k*q:=by simpa using h5
     exact (mul_eq_right.mp this.symm)
   have zd:a^3=1:=z1 a zf
   have zc:a=1:=by
     have zl:Coprime (5^k) 3:=Coprime.pow_left k (by norm_num)
     have zm:orderOf a∣5^k:=M3 ze;have zn:orderOf a∣3:=M3 zd;have:=eq_one_of_dvd_coprimes zl zm zn;exact orderOf_eq_one_iff.mp this
   rw [zx,zc,one_mul]
lemma exists_abelian_normal_ne_bot (T:Type*) [Group T] [Group.IsSolvable T] [Nontrivial T] :
   ∃ A:Subgroup T,A.Normal∧(∀ a∈A,∀ b∈A,a*b=b*a)∧A≠⊥:=by
 classical
 have z0:∃ n,derivedSeries T n=⊥:=Group.IsSolvable.solvable;have hm:=Nat.find_spec z0;have z1:=fun k=>Nat.find_min z0 (m:=k)
 rcases Nat.eq_zero_or_pos (find z0) with h0 | z2
 · exfalso
   rw [h0,derivedSeries_zero] at hm;exact top_ne_bot hm
 · obtain ⟨k, hk⟩ : ∃ k, find z0 = k + 1 := ⟨find z0 - 1, by omega⟩
   refine ⟨derivedSeries T k, inferInstance, ?_, z1 k (by omega)⟩
   intro a ha b hb;have hc:=Subgroup.commutator_mem_commutator ha hb;rw [← derivedSeries_succ, ← hk,hm,mem_bot] at hc;exact commutatorElement_eq_one_iff_mul_comm.mp hc
lemma card_eq_card_map_mk_mul {G:Type*} [Group G] (A Q:Subgroup G) [A.Normal]
   (z0:A ≤ Q):card Q=card (Q.map (mk' A))*card A:=by
 let f:=mk' A
 have h1:=M5 (A.subgroupOf Q)
 have h2:card (A.subgroupOf Q)=card A :=
   card_congr (subgroupOfEquivOfLe z0).toEquiv
 have h3:card (Q⧸A.subgroupOf Q)=card (Q.map f):=by
   have z1:(f.comp Q.subtype).ker=A.subgroupOf Q:=by
     ext t;rw [MonoidHom.mem_ker,mem_subgroupOf];change f (t:G)=1↔_;exact eq_one_iff _
   have z2:(f.comp Q.subtype).range=Q.map f:=by
     ext y
     constructor
     · rintro ⟨t,rfl⟩
       exact ⟨t,t.2,rfl⟩
     · rintro ⟨t,ht,rfl⟩
       exact ⟨⟨t,ht⟩,rfl⟩
   rw [← z1, ← z2]
   exact card_congr (quotientKerEquivRange (f.comp Q.subtype)).toEquiv
 rw [h1,h2,h3]
def q2l {G:Type*} [Group G] (A:Subgroup G) (z0:∀ a∈A,∀ b∈A,a*b=b*a) :
  Subgroup G where
 carrier:={a | a∈A∧a^3=1}
 one_mem':=⟨A.one_mem,by simp⟩
 mul_mem':=by
  rintro a b ⟨ha,z1⟩ ⟨hb,z2⟩;refine ⟨A.mul_mem ha hb, ?_⟩;have hc:Commute a b:=z0 a ha b hb;rw [hc.mul_pow,z1,z2,one_mul]
 inv_mem':=by
  rintro a ⟨ha,z1⟩
  exact ⟨A.inv_mem ha,by rw [inv_pow,z1,inv_one]⟩
lemma q18
   (L3:∀(G:Type) [Group G] [Finite G] (Q:Subgroup G) [Q.Normal],
     IsPGroup 3 Q → ∀ x s:G,x^9=1 →
     card (centralizer ({x}:Set G)) ≤ 9 → (∃ k:ℕ,s^5^k=1) →
     ∀ q∈Q,s*q*s⁻¹=q) :
   ∀(n:ℕ) (G:Type) [Group G] [Finite G] [Group.IsSolvable G],card G=n →
     ∀ x s:G,x^9=1 → card (centralizer ({x}:Set G)) ≤ 9 →
     (∃ k:ℕ,s^5^k=1) →
     ∃ N:Subgroup G,N.Normal∧¬ 3∣card N∧s∈N:=by
 intro n
 induction n using strong_induction_on with
 | _ n ih =>
   intro G _ _ _ hn x s zK hC hs
   classical
   let _:Fintype G:=Fintype.ofFinite G
   have zS (K:Subgroup G) [K.Normal] (hK:K≠⊥) :
       ∃ Nb:Subgroup (G⧸K),Nb.Normal∧¬ 3∣card Nb∧mk' K s∈Nb:=by
     have zo:card G=card (G⧸K)*card K :=
       M5 K
     have z5:1 < card K:=by
       rcases Nat.lt_or_ge 1 (card K) with h | h
       · exact h
       · exact (hK (card_eq_one.mp (le_antisymm h card_pos))).elim
     have zz:card (G⧸K) < n:=by
       rw [← hn,zo];have:0 < card (G⧸K):=card_pos
       nlinarith
     obtain ⟨k,hk⟩:=hs
     exact ih _ zz (G⧸K) rfl (mk' K x) (mk' K s)
       (by rw [← map_pow,zK,map_one]) ((card_centralizer_quotient_le K x).trans hC)
       ⟨k,by rw [← map_pow,hk,map_one]⟩
   by_cases hA:∃ N1:Subgroup G,N1.Normal∧N1≠⊥∧¬ 3∣card N1
   · obtain ⟨N1,z7,z6,h3⟩:=hA
     have:=z7;obtain ⟨Nb,z9,z8,zG⟩:=zS N1 z6;let f:=mk' N1;refine ⟨Nb.comap f,z9.comap f, ?_,zG⟩
     have zy:N1 ≤ Nb.comap f:=by
       intro t ht;change f t∈Nb;have h1:f t=1:=(eq_one_iff t).mpr ht;rw [h1];exact Nb.one_mem
     have hc:=card_eq_card_map_mk_mul N1 (Nb.comap f) zy
     rw [Subgroup.map_comap_eq_self_of_surjective (M6 N1)] at hc;rw [hc];exact Nat.Prime.not_dvd_mul prime_three z8 h3
   · push Not at hA
     refine ⟨⊥,inferInstance,by simp, ?_⟩
     rw [mem_bot]
     rcases subsingleton_or_nontrivial G with zJ | zC
     · exact Subsingleton.elim _ _
     obtain ⟨A,z2,z1,z3⟩:=exists_abelian_normal_ne_bot G;have:=z2;let Q:=q2l A z1
     have zb:Q.Normal:=by
       constructor
       rintro a ⟨ha,zm⟩ g
       exact ⟨z2.conj_mem a ha g,by rw [conj_pow,zm];group⟩
     have za:IsPGroup 3 Q:=by
       intro a;refine ⟨1, ?_⟩;apply ext
       simpa using a.2.2
     have zc:Q≠⊥:=by
       have z0:3∣card A:=hA A z2 z3;have:Fact (Nat.Prime 3):=⟨prime_three⟩;obtain ⟨z,hz⟩:=exists_prime_orderOf_dvd_card' 3 z0;intro zn
       have zM:(z:G)∈Q:=by
         refine ⟨z.2, ?_⟩
         have:=M4 z;rw [hz] at this
         simpa using congrArg (fun t:A=>(t:G)) this
       rw [zn,mem_bot] at zM
       have zL:z=1:=ext zM;rw [zL,orderOf_one] at hz;omega
     obtain ⟨Nb,z9,z8,zG⟩:=zS Q zc
     let f:=mk' Q;let R:=Nb.comap f;have zd:R.Normal:=z9.comap f;have zI:s∈R:=zG;have zH:∀ q∈Q,s*q*s⁻¹=q:=L3 G Q za x s zK hC hs;let D:=R⊓centralizer (Q:Set G);have z4:D.Normal:=normal_inf_normal R _
     have zF:s∈D:=by
       refine ⟨zI,mem_centralizer_iff.mpr ?_⟩
       intro q hq;have:=zH q hq;exact (M2.mp this).symm
     let Z:=D⊓Q
     let Z':=Z.subgroupOf D
     have zj:Z'.Normal:=by
       have:Z.Normal:=normal_inf_normal D Q;exact Subgroup.Normal.subgroupOf this D
     have zl:∀ z∈Z,∀ d∈D,d*z=z*d:=by
       intro z hz d hd;exact (mem_centralizer_iff.mp hd.2 z hz.2).symm
     have zk:∀ z∈Z,z^3=1:=fun z hz=>hz.2.2
     have zw:¬ 3∣Z'.index:=by
       let g:D →* (G⧸Q):=f.comp D.subtype
       have zx:g.ker=Z':=by
         ext t;rw [MonoidHom.mem_ker,mem_subgroupOf];have zR:f (t:G)=1↔(t:G)∈Q:=eq_one_iff _;change f (t:G)=1↔_;rw [zR];exact ⟨fun h=>⟨t.2,h⟩,fun h=>h.2⟩
       have zD:g.range ≤ Nb:=by
         rintro _ ⟨t,rfl⟩;exact t.2.1
       have h1:Z'.index=card g.range:=by
         rw [← zx,index_eq_card];exact card_congr (quotientKerEquivRange g).toEquiv
       rw [h1]
       intro h3;exact z8 (h3.trans (card_dvd_of_le zD))
     have zi:∃ e:ℕ,card Z'=3^e:=by
       have hp:IsPGroup 3 Z':=by
         intro z;refine ⟨1, ?_⟩;apply ext;apply ext;have:=zk ((z:D):G) (mem_subgroupOf.mp z.2)
         simpa using this
       have:Fact (Nat.Prime 3):=⟨prime_three⟩
       exact (IsPGroup.iff_card).mp hp
     obtain ⟨e,he⟩:=zi
     have zq:Coprime (card Z') Z'.index:=by
       rw [he];exact Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd prime_three).mpr zw)
     obtain ⟨H,hH⟩:=Subgroup.exists_right_complement'_of_coprime zq
     let m:=card H
     have zA:¬ 3∣m:=by
       have h2:Z'.index=card H:=hH.symm.index_eq_card;change ¬ 3∣card H;rw [← h2];exact zw
     let T:Subgroup G:=H.map D.subtype
     have zg:∀ d:G,d∈T↔d∈D∧d^m=1:=by
       intro d
       constructor
       · rintro ⟨h,hh,rfl⟩
         refine ⟨h.2, ?_⟩
         have h1:(⟨h,hh⟩:H)^m=1:=pow_card_eq_one';have h2:=congrArg (fun t:H=>((t:D):G)) h1
         simpa using h2
       · rintro ⟨hd,zt⟩
         obtain ⟨⟨z,h⟩,zO, -⟩:=(Subgroup.isComplement'_def.mp hH).existsUnique ⟨d,hd⟩;have zP:((z:D):G)*((h:D):G)=d:=congrArg val zO;have zN:((z:D):G)∈Z:=mem_subgroupOf.mp z.2
         have zp:Commute ((z:D):G) ((h:D):G) :=
           (zl _ zN _ (h:D).2).symm
         have zv:((h:D):G)^m=1:=by
           have h1:h^m=1:=pow_card_eq_one';have h2:=congrArg (fun t:H=>((t:D):G)) h1
           simpa using h2
         have zQ:((z:D):G)^m=1:=by
           have:=zt;rw [← zP,zp.mul_pow,zv,mul_one] at this;exact this
         have zL:((z:D):G)=1:=by
           have zr:orderOf ((z:D):G)∣m:=M3 zQ;have zs:orderOf ((z:D):G)∣3:=M3 (zk _ zN)
           have hc:Coprime m 3 :=
             (coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd prime_three).mpr zA))
           exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes hc zr zs)
         rw [zL,one_mul] at zP
         exact ⟨(h:D),h.2,zP⟩
     have zh:T.Normal:=by
       constructor
       intro d hd g;rw [zg] at hd ⊢
       exact ⟨z4.conj_mem d hd.1 g,by rw [conj_pow,hd.2];group⟩
     have zf:card T=m :=
       (card_congr (H.equivMapOfInjective D.subtype D.subtype_injective).toEquiv).symm
     have ze:T=⊥:=by
       by_contra zB
       exact zA (zf ▸ hA T zh zB)
     obtain ⟨⟨z,h⟩,zO, -⟩:=(Subgroup.isComplement'_def.mp hH).existsUnique ⟨s,zF⟩
     have zP:((z:D):G)*((h:D):G)=s:=congrArg val zO;have zu:((h:D):G)∈T:=⟨(h:D),h.2,rfl⟩;rw [ze,mem_bot] at zu;rw [zu,mul_one] at zP;have zN:((z:D):G)∈Z:=mem_subgroupOf.mp z.2;have zE:s^3=1:=zP ▸ zk _ zN;obtain ⟨k,hk⟩:=hs;have zr:orderOf s∣5^k:=M3 hk;have zs:orderOf s∣3:=M3 zE
     have hc:Coprime (5^k) 3:=Coprime.pow_left k (by norm_num)
     exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes hc zr zs)
lemma five_element_mem_normal_three_prime {G:Type} [Group G] [Finite G] [Group.IsSolvable G]
  {x s:G} (z0:x^9=1) (hC:card (centralizer ({x}:Set G)) ≤ 9)
  (hs:∃ k:ℕ,s^5^k=1) :
  ∃ N:Subgroup G,N.Normal∧¬ 3∣card N∧s∈N:=by
 have J:∀(G:Type) [Group G] [Finite G] (A:Subgroup G) [A.Normal],
   (∀ a∈A,∀ b∈A,a*b=b*a) → (∀ a∈A,a^3=1) → ∀ x:G,x^9=1 →
   card (centralizer ({x}:Set G)) ≤ 9 → card A ≤ 27 :=
  fun G _ _ A _ h1 h2 x h3 h4=>q0d A h1 h2 h3 h4
 have F:∀(G:Type) [Group G] [Finite G] (M:Subgroup G) [M.Normal],card M∣27 →
   ∀ y:G,(∃ k:ℕ,y^5^k=1) → ∀ m∈M,y*m*y⁻¹=m :=
  fun G _ _ M _ h1 y h2=>q0r M h1 h2
 have L3:∀(G:Type) [Group G] [Finite G] (Q:Subgroup G) [Q.Normal],
   IsPGroup 3 Q → ∀ x s:G,x^9=1 →
   card (centralizer ({x}:Set G)) ≤ 9 → (∃ k:ℕ,s^5^k=1) →
   ∀ q∈Q,s*q*s⁻¹=q :=
  fun G _ _ Q _ h1 x s h2 h3 h4 =>
   q15 J F (card Q) G Q rfl h1 x s h2 h3 h4
 exact q18 L3 (card G) G rfl x s z0 hC hs
open ConjugacyClassSizes in
lemma card_lt_card_normal_mul_card_centralizer {G:Type*} [Group G] [Finite G]
   (N:Subgroup G) [N.Normal] {s:G} (hs:s∈N) (z1:s≠1) :
   card G < card N*card (centralizer ({s}:Set G)):=by
 have z0:conjClassCard (ConjClasses.mk s) < card N:=by
   change card (ConjClasses.mk s).carrier < card (N:Set G);rw [card_coe_set_eq,card_coe_set_eq];apply fun h=>Set.ncard_lt_ncard h (Set.toFinite _);apply Set.ssubset_iff_exists.mpr
   constructor
   · intro y hy
     obtain ⟨g,rfl⟩:=isConj_iff.mp (show IsConj s y from hy);exact Subgroup.Normal.conj_mem inferInstance s hs g
   · exact ⟨1,N.one_mem,fun he=>z1 (isConj_one_right.mp (show IsConj s 1 from he).symm)⟩
 rw [← conjClassCard_mk_mul_card_centralizer s]
 exact Nat.mul_lt_mul_of_pos_right z0 card_pos
end OMA.N4
namespace OMA.N3
def Open1:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
   card (centralizer ({g}:Set G))≠10) →
  (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
  ∀ x:G,orderOf x=3 → card (centralizer ({x}:Set G))≠9
def Open23:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
   card (centralizer ({g}:Set G))≠10) →
  (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
  ∀ x:G,orderOf x=9 → card (centralizer ({x}:Set G))=9 →
  ∀(z:G) (k:ℕ),card (centralizer ({z}:Set G))≠3^(k+3)
def Open4:Prop :=
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
  ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
  (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
   card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
   Nonempty (K ≃* Equiv.Perm (Fin 3))) →
  (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
  (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
   card (centralizer ({g}:Set G))≠10) →
  (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
  ∀ x:G,orderOf x=9 → card (centralizer ({x}:Set G))=9 →
  ∀ N:Subgroup G,N.Normal → ¬ 3∣card N → 625*card N ≤ card G
lemma order_nine_impossible (K1:OMA.N2.H1) (K2:OMA.N2.H2)
   (O1:Open1) (O23:Open23) (O4:Open4) :
   OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4:=by
 have zb:∀(G:Type) [Group G] [Fintype G] (x:G),3600∣card G →
     card (centralizer ({x}:Set G))=9 → orderOf x=3∨orderOf x=9:=by
   intro G _ _ x z0 hc
   have hx:x≠1:=by
     rintro rfl
     have ht:centralizer ({1}:Set G)=⊤:=by
       rw [centralizer_eq_top_iff_subset];simp
     rw [ht,card_top] at hc
     have z4:=le_of_dvd card_pos z0;omega
   have hm:orderOf x∣9:=by
     let z:centralizer ({x}:Set G) :=
       ⟨x,mem_centralizer_singleton_iff.mpr rfl⟩
     have h1:orderOf z∣9:=hc ▸ orderOf_dvd_natCard z
     have h2:orderOf z=orderOf x:=orderOf_mk x _;rwa [h2] at h1
   obtain ⟨k,hk,ho⟩:=(Nat.dvd_prime_pow prime_three).mp (show orderOf x∣3^2 from hm)
   interval_cases k
   · exact (hx (orderOf_eq_one_iff.mp (by simpa using ho))).elim
   · left;simpa using ho
   · right;simpa using ho
 have H3:OMA.N2.H3:=by
   intro G _ _ _ _ h ih hs z0 z1 z5 ⟨x,hx⟩ z k
   rcases zb G x z0 hx with ho | ho
   · exact (O1 G h ih hs z0 z1 z5 x ho hx).elim
   · exact O23 G h ih hs z0 z1 z5 x ho hx z k
 have H4:OMA.N2.H4:=by
   intro G _ _ _ _ h ih hs z0 z1 z5 ⟨x,hx⟩ s
   rcases zb G x z0 hx with ho | ho
   · exact (O1 G h ih hs z0 z1 z5 x ho hx).elim
   have z9:x^9=1:=ho ▸ M4 x
   have za:∀ d:ℕ,d ≤ 4 → card (centralizer ({s}:Set G))≠5^d:=by
     intro d hd hc
     have z6:s≠1:=by
       rintro rfl
       have ht:centralizer ({1}:Set G)=⊤:=by
         rw [centralizer_eq_top_iff_subset];simp
       rw [ht,card_top] at hc
       have h3:3∣card G:=Dvd.dvd.trans (by norm_num) z0
       rw [hc] at h3;have:=(Nat.Prime.dvd_of_dvd_pow prime_three h3);omega
     have z7:∃ k:ℕ,s^5^k=1:=by
       refine ⟨d, ?_⟩
       let z:centralizer ({s}:Set G) :=
         ⟨s,mem_centralizer_singleton_iff.mpr rfl⟩
       have h1:z^5^d=1:=hc ▸ pow_card_eq_one'
       exact congrArg val h1
     obtain ⟨N,z3,z2,z8⟩ :=
       OMA.N4.five_element_mem_normal_three_prime z9 hx.le z7
     have:=z3
     have h1:=OMA.N4.card_lt_card_normal_mul_card_centralizer N z8 z6;have h2:=O4 G h ih hs z0 z1 z5 x ho hx N z3 z2;rw [hc] at h1
     have h3:5^d ≤ 5^4:=pow_le_pow_right (by norm_num) hd
     have h4:card N*5^d ≤ card N*5^4:=Nat.mul_le_mul_left _ h3;omega
   exact ⟨za 2 (by norm_num),za 3 (by norm_num),za 4 (by norm_num)⟩
 exact OMA.N2.main K1 K2 H3 H4
end OMA.N3
namespace OMA.N4
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q07 {G:Type*} [Group G] [Fintype G]
  (K:Subgroup G) [K.Normal] (x:G)
  (h:(card K).Coprime (card (centralizer ({x}:Set G)))) :
  card (centralizer ({mk' K x}:Set (G⧸K))) =
   card (centralizer ({x}:Set G)):=by
 apply le_antisymm (card_centralizer_quotient_le K x)
 let f:centralizer ({x}:Set G) →
   centralizer ({mk' K x}:Set (G⧸K)) :=
  fun g=>⟨mk' K g,by
   rw [mem_centralizer_singleton_iff];have hg:=mem_centralizer_singleton_iff.mp g.2
   rw [← map_mul, ← map_mul,hg]⟩
 apply card_le_card_of_injective f
 intro a b z0;have hq:mk' K (a:G)=mk' K (b:G):=congrArg val z0;have hK:(a:G)⁻¹*(b:G)∈K:=eq.mp hq
 have hC:(a:G)⁻¹*(b:G)∈centralizer ({x}:Set G) :=
  Subgroup.mul_mem _ (Subgroup.inv_mem _ a.2) b.2
 have h1:orderOf ((a:G)⁻¹*(b:G))∣card K:=Subgroup.orderOf_dvd_natCard K hK
 have h2:orderOf ((a:G)⁻¹*(b:G))∣card (centralizer ({x}:Set G)) :=
  Subgroup.orderOf_dvd_natCard _ hC
 have h3:orderOf ((a:G)⁻¹*(b:G))=1:=eq_one_of_dvd_coprimes h h1 h2
 have h4:(a:G)⁻¹*(b:G)=1:=orderOf_eq_one_iff.mp h3;exact ext (inv_mul_eq_one.mp h4)
lemma q0q {G:Type*} [Group G] [Finite G]
  {x:G} (hc:card (centralizer ({x}:Set G))=9)
  (N:Subgroup G) [N.Normal] (hn:¬ 3∣card N) :
  N⊓centralizer ({x}:Set G)=⊥ ∧
  card (centralizer ({mk' N x}:Set (G⧸N)))=9:=by
 let:=Fintype.ofFinite G
 have z0:(card N).Coprime (card (centralizer ({x}:Set G))):=by
  rw [hc];exact ((prime_three.coprime_iff_not_dvd.mpr hn).pow_left 2).symm
 exact ⟨(Subgroup.disjoint_of_coprime_natCard z0).eq_bot,
  (q07 N x z0).trans hc⟩
lemma q1z {G:Type*} [Group G] [Finite G]
  {x:G} (hx:x^3=1) (hc:card (centralizer ({x}:Set G))=9)
  (N:Subgroup G) [N.Normal] (hn:¬ 3∣card N):Group.IsNilpotent N :=
 isNilpotent_of_card_centralizer_eq_of_cube N hx
  ((q0q hc N hn).2.trans hc.symm)
lemma q17 {G:Type} [Group G] [Finite G] [Group.IsSolvable G]
  {x s:G} (hx:x^3=1) (hc:card (centralizer ({x}:Set G))=9)
  (hs:∃ k:ℕ,s^5^k=1) (P:Sylow 5 G):s∈P:=by
 let:Fact (Nat.Prime 5):=⟨prime_five⟩
 have z2:x^9=1:=by rw [show (9:ℕ)=3*3 by decide,pow_mul,hx,one_pow]
 obtain ⟨N,hN,z0,z1⟩:=five_element_mem_normal_three_prime z2 hc.le hs;let:=hN;let:=q1z hx hc N z0;let t:N:=⟨s,z1⟩;obtain ⟨k,hk⟩:=hs;have ht:t^5^k=1:=ext hk
 have hp:=IsPGroup.of_card_dvd_pow (p:=5) (G:=zpowers t)
  (n:=k) (card_zpowers t ▸ M3 ht)
 obtain ⟨Q,hQ⟩:=hp.exists_le_sylow
 let:=Q.characteristic_of_normal inferInstance
 exact (Q.isPGroup'.map N.subtype).le_sylow_of_normal P
  ⟨t,hQ (mem_zpowers t),rfl⟩
lemma q1Q {G:Type} [Group G] [Finite G] [Group.IsSolvable G]
  {x:G} (hx:x^3=1) (hc:card (centralizer ({x}:Set G))=9)
  (P:Sylow 5 G):(P:Subgroup G).Normal:=by
 constructor
 intro s hs g;obtain ⟨k,hk⟩:=P.isPGroup'.exists_pow_pow_eq_one (⟨s,hs⟩:P);have z0:s^5^k=1:=congrArg val hk
 exact q17 hx hc
  ⟨k,by rw [conj_pow,z0];group⟩ P
end OMA.N4
namespace OMA.ZhangSeven
lemma conj_pow_iter {G:Type*} [Group G] {c w:G} {e:ℕ} (h:c*w*c⁻¹=w^e) (n:ℕ) :
  c^n*w*(c^n)⁻¹=w^(e^n):=by
 induction n with
 | zero=>simp
 | succ n ih =>
  have h1:c^(n+1)*w*(c^(n+1))⁻¹=c*(c^n*w*(c^n)⁻¹)*c⁻¹:=by
   rw [pow_succ'];group
  have h2:c*w^(e^n)*c⁻¹=(c*w*c⁻¹)^(e^n):=conj_pow.symm
  rw [h1,ih,h2,h, ← pow_mul,pow_succ,mul_comm]
lemma two_pow_odd_mod_five (n:ℕ) (hn:Odd n):2^n % 5=2∨2^n % 5=3:=by
 obtain ⟨r,rfl⟩:=hn
 induction r with
 | zero=>left;norm_num
 | succ r ih =>
  have h1:2^(2*(r+1)+1)=4*2^(2*r+1):=by ring
  have h2:=mul_mod 4 (2^(2*r+1)) 5;rw [h1]
  rcases ih with h | h <;> rw [h] at h2 <;> omega
lemma q0K {G:Type*} [Group G] [Finite G] (E:Subgroup G)
   (z3:∀ a∈E,∀ b∈E,a*b=b*a) (z0:∀ a∈E,a^2=1) :
   ∀(n:ℕ) (V:Subgroup G),card V=n → (∀ e∈E,∀ v∈V,e*v*e⁻¹∈V) →
     (∀ a∈V,∀ b∈V,a*b=b*a) → V≠⊥ →
     ∃ s∈V,s≠1∧∀ e∈E,e*s*e⁻¹=s∨e*s*e⁻¹=s⁻¹:=by
 intro n
 induction n using strong_induction_on with
 | _ n ih =>
   intro V hn z1 z5 hV
   by_cases z6:∀ e∈E,(∀ v∈V,e*v*e⁻¹=v)∨(∀ v∈V,e*v*e⁻¹=v⁻¹)
   · obtain ⟨s,hs⟩:=(Subgroup.ne_bot_iff_exists_ne_one (H:=V)).mp hV
     have zd:(s:G)≠1:=fun e=>hs (ext e);refine ⟨s,s.2,zd, ?_⟩;intro e he
     rcases z6 e he with h | h
     · exact Or.inl (h s s.2)
     · exact Or.inr (h s s.2)
   · push Not at z6
     obtain ⟨e,he,⟨v1,zg,zb⟩,⟨v2,zh,zc⟩⟩:=z6
     have z7:e⁻¹=e:=by
       have:=z0 e he;rw [pow_two] at this;exact inv_eq_of_mul_eq_one_left this
     let V':Subgroup G:=V⊓centralizer {e}
     have zj (v:G):v∈V'↔v∈V∧e*v*e⁻¹=v:=by
       constructor
       · rintro ⟨h1,h2⟩
         refine ⟨h1, ?_⟩
         have:=mem_centralizer_iff.mp h2 e (Set.mem_singleton e);rw [this,mul_inv_cancel_right]
       · rintro ⟨h1,h2⟩
         refine ⟨h1,mem_centralizer_iff.mpr ?_⟩
         intro x hx;rw [Set.mem_singleton_iff] at hx;subst hx;exact (M2.mp h2)
     have z9:V' ≤ V:=inf_le_left
     have za:card V' < n:=by
       rw [← hn];apply lt_of_le_of_ne (card_le_of_le z9);intro hc;have z8:V'=V:=eq_of_le_of_card_ge z9 hc.ge;have:v1∈V':=z8 ▸ zg;exact zb ((zj v1).mp this).2
     have hw:v2*(e*v2*e⁻¹)∈V':=by
       rw [zj];refine ⟨V.mul_mem zh (z1 e he v2 zh), ?_⟩
       have h1:e*(v2*(e*v2*e⁻¹))*e⁻¹=(e*v2*e⁻¹)*(e*(e*v2*e⁻¹)*e⁻¹):=by
         group
       have h2:e*(e*v2*e⁻¹)*e⁻¹=v2:=by
         rw [z7]
         have h3:e*(e*v2*e)*e=(e*e)*v2*(e*e):=by group
         rw [h3, ← pow_two,z0 e he,one_mul,mul_one]
       rw [h1,h2]
       exact z5 _ (z1 e he v2 zh) _ zh
     have zi:v2*(e*v2*e⁻¹)≠1:=by
       intro h;exact zc (eq_inv_of_mul_eq_one_right h)
     have z4:V'≠⊥:=by
       intro h;rw [h] at hw;exact zi (mem_bot.mp hw)
     have z2:∀ a∈E,∀ v∈V',a*v*a⁻¹∈V':=by
       intro a ha v hv;rw [zj] at hv ⊢;refine ⟨z1 a ha v hv.1, ?_⟩
       have h1:e*(a*v*a⁻¹)*e⁻¹=(e*a)*v*(e*a)⁻¹:=by group
       have h2:(a*e)*v*(a*e)⁻¹=a*(e*v*e⁻¹)*a⁻¹:=by group
       rw [h1,z3 e he a ha,h2,hv.2]
     obtain ⟨s,hs,ze,zf⟩:=ih (card V') za V' rfl z2
       (fun a ha b hb=>z5 a (z9 ha) b (z9 hb)) z4
     exact ⟨s,z9 hs,ze,zf⟩
def q1E {G:Type*} [Group G] (s:G):Subgroup G where
 carrier:={g | g*s*g⁻¹∈zpowers s∧g⁻¹*s*g∈zpowers s}
 one_mem':=by simp
 mul_mem':=by
   rintro a b ⟨z0,z1⟩ ⟨z2,z3⟩
   constructor
   · obtain ⟨k,hk⟩:=mem_zpowers_iff.mp z2
     have:a*b*s*(a*b)⁻¹=a*(b*s*b⁻¹)*a⁻¹:=by group
     rw [this, ← hk];have h2:a*s^k*a⁻¹=(a*s*a⁻¹)^k:=conj_zpow.symm;rw [h2];exact Subgroup.zpow_mem _ z0 k
   · obtain ⟨k,hk⟩:=mem_zpowers_iff.mp z1
     have:(a*b)⁻¹*s*(a*b)=b⁻¹*(a⁻¹*s*a)*b:=by group
     rw [this, ← hk]
     have h2:b⁻¹*s^k*b=(b⁻¹*s*b)^k:=by
       have:=(conj_zpow (a:=b⁻¹) (b:=s) (i:=k)).symm
       simpa using this
     rw [h2]
     exact Subgroup.zpow_mem _ z3 k
 inv_mem':=by
   rintro a ⟨z0,z1⟩
   exact ⟨by simpa using z1,by simpa using z0⟩
lemma exists_two_subgroup_of_rational_five {G : Type*} [Group G] [Finite G]
   (V E : Subgroup G) [V.Normal]
   (z9 : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a) (z8 : ∀ a ∈ V, a ^ 5 = 1) (hV : V ≠ ⊥)
   (zs : ∀ a ∈ V, ∃ g : G, g * a * g⁻¹ = a ^ 2)
   (z5 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (z4 : ∀ a ∈ E, a ^ 2 = 1) :
   ∃ s ∈ V, s ≠ 1 ∧ ∃ (S : Subgroup G) (h : G), IsPGroup 2 S ∧ 2 * card E ≤ card S ∧
     h ∈ S ∧ (h * s * h⁻¹ = s ^ 2 ∨ h * s * h⁻¹ = s ^ 3) ∧
     ∀ g ∈ S, g * s * g⁻¹ ∈ zpowers s := by
 classical
 obtain ⟨s, zw, zt, zv⟩ := q0K E z5 z4 (card V) V rfl
   (fun e _ v hv => Subgroup.Normal.conj_mem inferInstance v hv e) z9 hV
 refine ⟨s, zw, zt, ?_⟩
 have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
 have zu : orderOf s = 5 := orderOf_eq_prime (z8 s zw) zt
 have zp (k : ℕ) : s ^ k = s ^ (k % 5) := by
   rw [← zu]; exact (pow_mod_orderOf s k).symm
 obtain ⟨g, hg⟩ := zs s zw
 obtain ⟨k, m, hm, zn⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
 set h := g ^ m with hh
 have zk : h ^ (2 ^ k) = 1 := by
   rw [hh, ← pow_mul, mul_comm, ← zn, M4]
 have zd : h * s * h⁻¹ = s ^ 2 ∨ h * s * h⁻¹ = s ^ 3 := by
   have h1 := conj_pow_iter hg m
   rw [zp] at h1
   rcases two_pow_odd_mod_five m hm with e | e
   · left; rw [h1, e]
   · right; rw [h1, e]
 have zy : h ^ 2 * s * (h ^ 2)⁻¹ = s⁻¹ := by
   have h4 : s ^ 4 = s⁻¹ := by
     apply eq_inv_of_mul_eq_one_left
     rw [← pow_succ]; exact z8 s zw
   rcases zd with e | e
   · have := conj_pow_iter e 2
     rw [this]; exact h4
   · have := conj_pow_iter e 2
     rw [this, zp]; exact h4
 have zj : h ^ 4 * s * (h ^ 4)⁻¹ = s := by
   rcases zd with e | e
   · have := conj_pow_iter e 4
     rw [this, zp]; simp
   · have := conj_pow_iter e 4
     rw [this, zp]; simp
 have zx : s⁻¹ ≠ s := by
   intro e
   have h2 : s ^ 2 = 1 := by
     rw [pow_two]
     nth_rw 1 [← e]
     exact inv_mul_cancel s
   have := M3 h2
   rw [zu] at this
   omega
 let M := q1E s
 let C := centralizer ({s} : Set G)
 have zB (c : G) : c ∈ C ↔ c * s * c⁻¹ = s := by
   constructor
   · intro hc
     have := mem_centralizer_iff.mp hc s (Set.mem_singleton s)
     rw [← this, mul_inv_cancel_right]
   · intro hc
     apply mem_centralizer_iff.mpr
     intro x hx
     rw [Set.mem_singleton_iff] at hx
     subst hx
     exact (M2.mp hc).symm
 have z3 : C ≤ M := by
   intro c hc
   have h1 := (zB c).mp hc
   have h2 := (zB c⁻¹).mp (C.inv_mem hc)
   rw [inv_inv] at h2
   exact ⟨by rw [h1]; exact mem_zpowers s, by rw [h2]; exact mem_zpowers s⟩
 have zl : h ∈ M := by
   constructor
   · rcases zd with e | e <;> rw [e] <;> exact Subgroup.pow_mem _ (mem_zpowers s) _
   · have h1 : h⁻¹ * s * h = h ^ 3 * (h ^ 4 * s * (h ^ 4)⁻¹)⁻¹⁻¹ * (h ^ 3)⁻¹ := by
       rw [zj]
       have : h⁻¹ * s * h = h⁻¹ * (h ^ 4 * s * (h ^ 4)⁻¹) * h := by rw [zj]
       rw [inv_inv, this]
       group
     rw [zj, inv_inv] at h1
     rw [h1]
     rcases zd with e | e
     · rw [conj_pow_iter e 3]; exact Subgroup.pow_mem _ (mem_zpowers s) _
     · rw [conj_pow_iter e 3]; exact Subgroup.pow_mem _ (mem_zpowers s) _
 let C' := C.subgroupOf M
 have z1 : C'.Normal := by
   constructor
   intro c hc x
   rw [mem_subgroupOf] at hc ⊢
   rw [zB] at hc ⊢
   obtain ⟨j, hj⟩ := mem_zpowers_iff.mp x.2.2
   simp only [coe_mul, InvMemClass.coe_inv]
   have h1 : (x : G) * c * (x : G)⁻¹ * s * ((x : G) * c * (x : G)⁻¹)⁻¹ =
       (x : G) * ((c : G) * ((x : G)⁻¹ * s * (x : G)) * (c : G)⁻¹) * (x : G)⁻¹ := by group
   rw [h1, ← hj]
   have h2 : (c : G) * s ^ j * (c : G)⁻¹ = ((c : G) * s * (c : G)⁻¹) ^ j := conj_zpow.symm
   rw [h2, hc, hj]
   group
 let h' : M := ⟨h, zl⟩
 let q : M ⧸ C' := mk h'
 have zr : q ^ 4 = 1 := by
   change ((mk (h' ^ 4) : M ⧸ C')) = 1
   rw [eq_one_iff, mem_subgroupOf, zB]
   exact zj
 have zq : q ^ 2 ≠ 1 := by
   intro e
   change ((mk (h' ^ 2) : M ⧸ C')) = 1 at e
   rw [eq_one_iff, mem_subgroupOf, zB] at e
   exact zx (zy.symm.trans e)
 have zo : orderOf q = 4 := by
   have hd : orderOf q ∣ 2 ^ 2 := M3 zr
   obtain ⟨i, hi, zm⟩ := (Nat.dvd_prime_pow prime_two).mp hd
   interval_cases i
   · exfalso; apply zq
     rw [pow_zero] at zm
     rw [orderOf_eq_one_iff.mp zm, one_pow]
   · exfalso; apply zq
     rw [pow_one] at zm
     rw [← zm]; exact M4 q
   · exact zm
 have z0 : 4 ∣ card (M ⧸ C') := zo ▸ orderOf_dvd_natCard q
 have zc : card M = card (M ⧸ C') * card C' :=
   M5 C'
 have zb : card C' = card C :=
   card_congr (subgroupOfEquivOfLe z3).toEquiv
 let CE := E ⊓ C
 have z2 : IsPGroup 2 CE := by
   intro x
   refine ⟨1, ?_⟩
   apply ext
   simpa using z4 x x.2.1
 obtain ⟨j, hj⟩ := (IsPGroup.iff_card).mp z2
 have z6 : card E ≤ 2 * card CE := by
   by_cases za : E ≤ C
   · have : CE = E := inf_eq_left.mpr za
     rw [this]; omega
   · obtain ⟨e0, zf, zg⟩ := Set.not_subset.mp za
     have zh : e0 * s * e0⁻¹ = s⁻¹ := by
       rcases zv e0 zf with e | e
       · exact (zg ((zB e0).mpr e)).elim
       · exact e
     have zz : (E : Set G) ⊆ (CE : Set G) ∪ (fun c => c * e0) '' (CE : Set G) := by
       intro e he
       by_cases hc : e ∈ C
       · exact Or.inl ⟨he, hc⟩
       · right
         have zi : e * s * e⁻¹ = s⁻¹ := by
           rcases zv e he with e' | e'
           · exact (hc ((zB e).mpr e')).elim
           · exact e'
         refine ⟨e * e0, ⟨E.mul_mem he zf, (zB _).mpr ?_⟩, ?_⟩
         · have h1 : e * e0 * s * (e * e0)⁻¹ = e * (e0 * s * e0⁻¹) * e⁻¹ := by group
           rw [h1, zh]
           have h2 : e * s⁻¹ * e⁻¹ = (e * s * e⁻¹)⁻¹ := by group
           rw [h2, zi, inv_inv]
         · change e * e0 * e0 = e
           rw [mul_assoc, ← pow_two, z4 e0 zf, mul_one]
     calc card E = (E : Set G).ncard := card_coe_set_eq _
       _ ≤ ((CE : Set G) ∪ (fun c => c * e0) '' (CE : Set G)).ncard :=
         Set.ncard_le_ncard zz (Set.toFinite _)
       _ ≤ (CE : Set G).ncard + ((fun c => c * e0) '' (CE : Set G)).ncard :=
         Set.ncard_union_le _ _
       _ ≤ (CE : Set G).ncard + (CE : Set G).ncard :=
         Nat.add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _
       _ = 2 * card CE := by
         have : (CE : Set G).ncard = card CE := (card_coe_set_eq _).symm
         omega
 have ze : 2 ^ (j + 2) ∣ card M := by
   have h1 : 2 ^ j ∣ card C := hj ▸ card_dvd_of_le (inf_le_right : CE ≤ C)
   rw [zc, zb, pow_add, mul_comm]
   exact Nat.mul_dvd_mul z0 h1
 have zA : IsPGroup 2 (zpowers h') := by
   rintro ⟨x, hx⟩
   obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
   refine ⟨k, ?_⟩
   apply ext
   apply ext
   simp only [coe_pow, Subgroup.coe_zpow, coe_one]
   change (h ^ i) ^ 2 ^ k = 1
   rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zk, one_zpow]
 obtain ⟨Q, hQ⟩ := zA.exists_le_sylow
 have z7 := Q.pow_dvd_card_of_pow_dvd_card ze
 refine ⟨(Q : Subgroup M).map M.subtype, h, Q.isPGroup'.map _, ?_, ?_, zd, ?_⟩
 · have hc : card ((Q : Subgroup M).map M.subtype) = card (Q : Subgroup M) :=
     (card_congr ((Q : Subgroup M).equivMapOfInjective M.subtype
       M.subtype_injective).toEquiv).symm
   rw [hc]
   have := le_of_dvd card_pos z7
   rw [pow_add, ← hj] at this
   omega
 · exact ⟨h', hQ (mem_zpowers h'), rfl⟩
 · rintro g ⟨x, _, rfl⟩
   exact x.2.1
end OMA.ZhangSeven
namespace OMA.N4
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
def q04 (G:Type) [Group G]:Prop :=
 ∀ P:Sylow 2 G,∃ E:Subgroup P,
  (∀ a∈E,∀ b∈E,a*b=b*a)∧(∀ a∈E,a^2=1) ∧
  card P ≤ 2*card E ∧
  ∀(B:Type) [CommGroup B] (f:P →* B) (t:P),(f t)^2=1
lemma q11 {G:Type} [Group G] [Finite G]
   (shape:q04 G) (V:Subgroup G) [V.Normal]
   (z7:∀ a∈V,∀ b∈V,a*b=b*a) (h5:∀ a∈V,a^5=1) (hV:V≠⊥)
   (zf:∀ a∈V,∃ g:G,g*a*g⁻¹=a^2):False:=by
 classical
 let:Fact (Nat.Prime 2):=⟨prime_two⟩;let P:Sylow 2 G:=default;obtain ⟨E,z2,z0,zk,_⟩:=shape P;let E':=E.map (P:Subgroup G).subtype
 have z3:∀ a∈E',∀ b∈E',a*b=b*a:=by
   rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩;exact congrArg val (z2 a ha b hb)
 have z1:∀ a∈E',a^2=1:=by
   rintro _ ⟨a,ha,rfl⟩;exact congrArg val (z0 a ha)
 obtain ⟨s,zj,zg,S,y,hS,z8,hy,he,ze⟩ :=
   OMA.ZhangSeven.exists_two_subgroup_of_rational_five V E' z7 h5 hV zf z3 z1
 obtain ⟨T,z4⟩:=hS.exists_le_sylow
 have z9:card E'=card E:=card_map_of_injective (P:Subgroup G).subtype_injective;have zm:card T=card P:=card_congr (T.equiv P).toEquiv
 have z5:S=(T:Subgroup G) :=
   eq_of_le_of_card_ge z4 (by omega)
 let A:=zpowers s
 have zd (g:G) (hg:g∈S):A.map (MulAut.conj g).toMonoidHom ≤ A:=by
   rw [map_le_iff_le_comap];exact zpowers_le.mpr (ze g hg)
 have z6:(T:Subgroup G) ≤ normalizer (A:Set G):=by
   rw [← z5];intro g hg;rw [Subgroup.mem_normalizer_iff_map_conj_eq];refine le_antisymm (zd g hg) (fun a ha => ?_);have hi:=zd g⁻¹ (S.inv_mem hg) (Subgroup.mem_map_of_mem (MulAut.conj g⁻¹).toMonoidHom ha)
   exact ⟨(MulAut.conj g⁻¹) a,hi,by simp [mul_assoc]⟩
 let f:=A.normalizerMonoidHom.comp (inclusion z6)
 let e:=IsCyclic.mulAutMulEquiv A;let yT:T:=⟨y,z4 hy⟩;obtain ⟨_,_,_,_,zl⟩:=shape T;have za:=zl _ (e.toMonoidHom.comp f) yT;change e (f yT)^2=1 at za
 have zc:f (yT^2)=1:=e.injective (by simpa only [map_one,map_pow] using za)
 have zb:=congrArg (fun u:MulAut A=>(u ⟨s,mem_zpowers s⟩:G)) zc;change y^2*s*(y^2)⁻¹=s at zb;have zi:=h5 s zj
 have zh:s^3=1:=by
   rcases he with h | h
   · have h4:=(OMA.ZhangSeven.conj_pow_iter h 2).symm.trans zb
     change s^(3+1)=s at h4
     exact mul_right_cancel (by simpa only [pow_succ,one_mul] using h4:s^3*s=1*s)
   · have h9:=(OMA.ZhangSeven.conj_pow_iter h 2).symm.trans zb
     change s^(5+(3+1))=s at h9;rw [pow_add,zi,one_mul,pow_succ] at h9
     exact mul_right_cancel (by simpa only [one_mul] using h9:s^3*s=1*s)
 exact zg (orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes
   (by decide:Coprime 3 5) (M3 zh) (M3 zi)))
lemma q2j {L H:Type} [Group L] [Finite L] [Group H]
   (f:L →* H) (hf:Function.Surjective f)
   (hk:∀ a∈f.ker,∃ n:ℕ,Coprime 2 n∧a^n=1)
   (shape:q04 H):q04 L:=by
 classical
 let:Fact (Nat.Prime 2):=⟨prime_two⟩;intro P;let T:=P.mapSurjective hf;let g:P →* T:=f.subgroupMap P
 have z2:Function.Injective g:=(injective_iff_map_eq_one g).mpr (by
   intro a ha;obtain ⟨n,hn,h1⟩:=hk a (congrArg val ha);obtain ⟨k,h2⟩:=P.isPGroup'.exists_orderOf_dvd_pow a;have hd:orderOf a∣n:=M3 (show a^n=1 from ext h1)
   exact orderOf_eq_one_iff.mp (eq_one_of_dvd_coprimes
     (hn.pow_left k) h2 hd))
 let e:P ≃* T:=MulEquiv.ofBijective g ⟨z2,f.subgroupMap_surjective P⟩
 obtain ⟨E,z0,h2,he,z3⟩:=shape T;let F:=E.map e.symm.toMonoidHom;refine ⟨F, ?_, ?_, ?_, ?_⟩
 · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
   exact (map_mul e.symm _ _).symm.trans ((congrArg e.symm (z0 a ha b hb)).trans (map_mul e.symm _ _))
 · rintro _ ⟨a,ha,rfl⟩
   change e.symm a^2=1;rw [← map_pow,h2 a ha,map_one]
 · have z1:card F=card E:=card_map_of_injective e.symm.injective
   rw [z1,card_congr e.toEquiv];exact he
 · intro B _ ψ t
   simpa using z3 B (ψ.comp e.symm.toMonoidHom) (e t)
lemma q10 {H V:Type} [Group H] [Finite H]
   [CommGroup V] [Finite V] [Nontrivial V] (act:H →* MulAut V)
   (h5:∀ v:V,v^5=1) (hr:∀ v:V,∃ g:H,act g v=v^2)
   (shape:q04 H):False:=by
 classical
 let L:=SemidirectProduct V H act;let:Finite L:=Finite.of_equiv (V × H) (SemidirectProduct.equivProd (φ:=act)).symm;let i:V →* L:=SemidirectProduct.inl;let π:L →* H:=SemidirectProduct.rightHom;have z1:i.range=π.ker:=SemidirectProduct.range_inl_eq_ker_rightHom
 have z2:∀ a∈i.range,a^5=1:=by
   rintro _ ⟨a,rfl⟩;rw [← map_pow,h5,map_one]
 have z0:∀ a∈π.ker,a^5=1:=z1 ▸ z2
 have hL:=q2j π SemidirectProduct.rightHom_surjective
   (fun a ha=>⟨5,by decide,z0 a ha⟩) shape
 let:i.range.Normal:=z1 ▸ π.normal_ker
 apply q11 hL i.range
 · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
   rw [← map_mul, ← map_mul,mul_comm]
 · exact z2
 · obtain ⟨a,ha⟩:=exists_ne (1:V)
   intro he;have hm:i a∈i.range:=⟨a,rfl⟩;rw [he,mem_bot] at hm;exact ha (SemidirectProduct.inl_injective (hm.trans (map_one i).symm))
 · rintro _ ⟨a,rfl⟩
   obtain ⟨g,hg⟩:=hr a;refine ⟨SemidirectProduct.inr g, ?_⟩;change SemidirectProduct.inr g*i a*(SemidirectProduct.inr g)⁻¹=(i a)^2;rw [← map_inv, ← SemidirectProduct.inl_aut,hg,map_pow]
lemma q0Z {G:Type} [Group G] [Fintype G]
   (h:ConjugacyClassSizes.HasDistinctConjClassSizes G) (N:Subgroup G) [N.Normal]
   [Group.IsNilpotent N] (z1:5∣card N) (shape:q04 (G⧸N)) :
   False:=by
 classical
 let:Fact (Nat.Prime 5):=⟨prime_five⟩;let Z:=(center N).map N.subtype
 let V:Subgroup G :=
   { carrier:={a | a∈Z∧a^5=1}
     one_mem':=⟨Z.one_mem,one_pow _⟩
     mul_mem':=fun ha hb=>⟨Z.mul_mem ha.1 hb.1,by
       rw [(show Commute _ _ from setLike_mul_comm ha.1 hb.1).mul_pow,ha.2,hb.2,one_mul]⟩
     inv_mem':=fun ha=>⟨Z.inv_mem ha.1,by rw [inv_pow,ha.2,inv_one]⟩ }
 let:V.Normal:=⟨fun a ha g=>⟨Subgroup.Normal.conj_mem (inferInstance:Z.Normal) a ha.1 g,
   by rw [conj_pow,ha.2];group⟩⟩
 let:CommGroup V :=
   { V.toGroup with
     mul_comm:=fun a b=>ext (setLike_mul_comm (s:=Z) a.2.1 b.2.1) }
 obtain ⟨z,hz,z8⟩:=exists_prime_order_in_center_of_nilpotent 5 z1
 have z2:(z:G)^5=1:=congrArg val (z8 ▸ M4 z);have z7:(z:G)∈V:=⟨⟨z,hz,rfl⟩,z2⟩
 let:Nontrivial V:=⟨⟨⟨z,z7⟩,1,fun e=>by
   have z5:(z:G)=1:=congrArg (fun v:V=>(v:G)) e;have he:z=1:=ext z5;rw [he,orderOf_one] at z8
   contradiction⟩⟩
 let ρ:G →* MulAut V:=MulAut.conjNormal
 have hN:N ≤ ρ.ker:=by
   intro n hn;apply MulEquiv.ext;intro a;obtain ⟨v,hv,z6⟩:=a.2.1;have z3:=congrArg val (mem_center_iff.mp hv (⟨n,hn⟩:N));apply ext;change n*(a:G)*n⁻¹=(a:G);change (v:G)=(a:G) at z6;rw [← z6,M2];exact z3
 let z0:=lift N ρ hN
 apply q10 z0 (fun a=>ext a.2.2) _ shape
 intro a
 have z4:Coprime 2 (orderOf (a:G)) :=
   (by decide:Coprime 2 5).coprime_dvd_right (M3 a.2.2)
 obtain ⟨g,hg⟩:=isConj_iff.mp (isConj_pow_of_coprime h (a:G) z4)
 exact ⟨mk' N g,ext hg⟩
lemma q2k {G:Type} [Group G]
   (Q:Subgroup G) (hQ:IsPGroup 3 Q) (z2:∀ g:G,g^2∈Q) :
   q04 G:=by
 intro P
 have z0:Disjoint (P:Subgroup G) Q:=P.isPGroup'.disjoint_of_coprime hQ (by decide)
 have z1 (t:P):t^2=1:=by
   apply ext
   exact (Subgroup.disjoint_def.mp z0) ((P:Subgroup G).pow_mem t.2 2) (z2 t)
 refine ⟨⊤, ?_,fun a _=>z1 a,by rw [card_top];omega, ?_⟩
 · intro a _ b _
   have inv (t:P):t⁻¹=t:=inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using z1 t)
   rw [← inv (a*b),mul_inv_rev,inv a,inv b]
 · intro B _ f t
   rw [← map_pow,z1,map_one]
end OMA.N4
namespace OMA.N4
open ConjugacyClassSizes OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q2m {H:Type*} [Group H] [Finite H]
   (z8:card H < 9) (h5:¬ 5∣card H) (h7:¬ 7∣card H)
   (z0:∀ B:Subgroup H,B.Normal → IsPGroup 3 B → B=⊥):IsPGroup 2 H:=by
 classical
 let:Fact (Nat.Prime 3):=⟨prime_three⟩;let:Fact (Nat.Prime 2):=⟨prime_two⟩
 have h3:¬ 3∣card H:=by
   intro hd;let P:Sylow 3 H:=default
   have hP:3∣card P:=P.pow_dvd_card_of_pow_dvd_card (n:=1) (by simpa using hd)
   have z4:3 ≤ card P:=le_of_dvd card_pos hP
   have z2:(P:Subgroup H).index ≤ 2:=by
     by_contra! z1
     have h9:=Nat.mul_le_mul z1 z4;rw [index_mul_card] at h9;omega
   have z3:0 < (P:Subgroup H).index:=Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
   have z5:=(le_of_dvd z3 P.card_dvd_index).trans z2;have z6:=card_sylow_modEq_one 3 H;change card (Sylow 3 H) % 3=1 % 3 at z6
   let:Subsingleton (Sylow 3 H):=(card_eq_one_iff_unique.mp (by omega)).1
   have he:=z0 P (Sylow.normal_of_subsingleton P) P.isPGroup';change 3∣card (P:Subgroup H) at hP;rw [he,card_bot] at hP
   contradiction
 have z7:0 < card H:=card_pos
 rcases (show card H = 1 ∨ card H = 2 ∨ card H = 4 ∨ card H = 8 by omega) with
   h | h | h | h
 · exact IsPGroup.of_card (n:=0) h
 · exact IsPGroup.of_card (n:=1) h
 · exact IsPGroup.of_card (n:=2) h
 · exact IsPGroup.of_card (n:=3) h
lemma q2n {G:Type*} [Group G] [Finite G]
  (Q:Subgroup G) [Q.Normal] {x:G} (hx:x∈Q) (z3:x≠1)
  (hc:card (centralizer ({x}:Set G)) ≤ 9)
  (h5:¬ 5∣card G) (h7:¬ 7∣card G)
  (z0:∀ B:Subgroup (G⧸Q),B.Normal → IsPGroup 3 B → B=⊥) :
  IsPGroup 2 (G⧸Q):=by
 apply q2m _ (fun hd=>h5 (hd.trans Q.card_quotient_dvd_card))
  (fun hd=>h7 (hd.trans Q.card_quotient_dvd_card)) z0
 have z2:conjClassCard (ConjClasses.mk x) < card Q:=by
  change card (ConjClasses.mk x).carrier < card (Q:Set G);rw [card_coe_set_eq,card_coe_set_eq];apply fun h=>Set.ncard_lt_ncard h (Set.toFinite _);apply Set.ssubset_iff_exists.mpr;refine ⟨?_,1,Q.one_mem,fun he=>z3 (isConj_one_right.mp (show IsConj x 1 from he).symm)⟩;intro y hy;obtain ⟨g,rfl⟩:=isConj_iff.mp (show IsConj x y from hy);exact Subgroup.Normal.conj_mem inferInstance x hx g
 have z1:=Nat.mul_lt_mul_of_pos_right z2 (card_pos (α:=centralizer ({x}:Set G)))
 rw [conjClassCard_mk_mul_card_centralizer,Q.card_eq_card_quotient_mul_card_subgroup,
  mul_comm (card Q)] at z1
 exact (Nat.lt_of_mul_lt_mul_right z1).trans_le hc
end OMA.N4
namespace OMA.N4
open ConjugacyClassSizes OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
abbrev GeneratorConjugacy (H:Type*) [Group H]:Prop :=
 ∀(x:H) (k:ℕ),k.Coprime (orderOf x) → IsConj x (x^k)
lemma generatorConjugacy_quotient {Q:Type*} [Group Q] [Finite Q]
   (hr:GeneratorConjugacy Q) (K:Subgroup Q) [K.Normal]:GeneratorConjugacy (Q⧸K):=by
 classical
 intro q k hk;obtain ⟨x,rfl⟩:=M6 K q;let f:=mk' K;let d:=orderOf (f x);let n:=orderOf x;have z3:0 < d:=orderOf_pos (f x);have z6:0 < n:=orderOf_pos x;have z4:d∣n:=orderOf_map_dvd f x;let S:=n.primeFactors.filter (fun p=>¬ p∣d);let m := ∏ p∈S,p
 have z1:d.Coprime m:=by
   refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
   have zd:=(Finset.mem_filter.mp hp).1;have z7:=(Finset.mem_filter.mp hp).2
   exact (Nat.prime_of_mem_primeFactors zd).coprime_iff_not_dvd.mpr z7 |>.symm
 let r:=Nat.chineseRemainder z1 k 1
 have zj:r.1 ≡ k [MOD d]:=r.2.1;have zk:r.1 ≡ 1 [MOD m]:=r.2.2
 have z2:r.1.Coprime n:=by
   rw [Nat.coprime_iff_gcd_eq_one]
   by_contra z8
   obtain ⟨p,hp,zb⟩:=Nat.exists_prime_and_dvd z8;have zi:p∣r.1:=zb.trans (Nat.gcd_dvd_left _ _);have zg:p∣n:=zb.trans (Nat.gcd_dvd_right _ _)
   by_cases zc:p∣d
   · have ze:p∣k:=(ModEq.dvd_iff (zj.of_dvd zc) dvd_rfl).mp zi
     have z5:p∣k.gcd d:=Nat.dvd_gcd ze zc;rw [hk] at z5;exact hp.not_dvd_one z5
   · have za:p∈S:=Finset.mem_filter.mpr
       ⟨mem_primeFactors.mpr ⟨hp,zg,z6.ne'⟩,zc⟩
     have zf:p∣m:=Finset.dvd_prod_of_mem id za
     have z9:p∣1:=(ModEq.dvd_iff (zk.of_dvd zf) dvd_rfl).mp zi;exact hp.not_dvd_one z9
 have z0:=f.map_isConj (hr x r.1 z2)
 rw [map_pow] at z0;have zh:(f x)^r.1=(f x)^k:=pow_eq_pow_iff_modEq.mpr zj;exact zh ▸ z0
def q02:Prop :=
 ∀(H:Type) [Group H] [Fintype H] [Group.IsSolvable H],
  (∀ p:ℕ,Nat.Prime p → p∣card H → p=2∨p=3) →
  (∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥) →
  GeneratorConjugacy H →
  ∀(Q:Subgroup H) (_:Q.Normal),IsPGroup 3 Q →
  (∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥) →
  ∀ u:H,orderOf u=3 → card (centralizer ({u}:Set H))=9 →
  u∉Q → q04 H
private lemma exists_maximal_normal_layer {G:Type*} [Group G] [Finite G]
  (C:ℕ → Prop) (hm:∀ a b,C a → C b → C (a*b))
  (B:Subgroup G) [B.Normal] (hb:C (card B)) :
  ∃(N:Subgroup G) (_:N.Normal),B ≤ N∧C (card N) ∧
   ∀ W:Subgroup (G⧸N),W.Normal → C (card W) → W=⊥:=by
 classical
 let S:Set (Subgroup G):={N | N.Normal∧B ≤ N∧C (card N)}
 obtain ⟨N,hN,z2⟩:=Set.exists_max_image S (fun K=>card K) (Set.toFinite _)
  (show S.Nonempty from ⟨B,inferInstance,le_rfl,hb⟩)
 let:N.Normal:=hN.1
 refine ⟨N,inferInstance,hN.2.1,hN.2.2, ?_⟩
 intro W hW hw;let f:=mk' N;let L:=W.comap f
 have z0:N ≤ L:=fun a ha=>by
  change f a∈W;rw [show f a=1 from (eq_one_iff _).mpr ha];exact W.one_mem
 have z1:L.map f=W:=Subgroup.map_comap_eq_self_of_surjective (M6 N) W
 have hc:=card_eq_card_map_mk_mul N L z0;change card L=card (L.map f)*card N at hc;rw [z1] at hc;have hL:L∈S:=⟨inferInstance,hN.2.1.trans z0,hc ▸ hm _ _ hw hN.2.2⟩;have he:=eq_of_le_of_card_ge z0 (z2 L hL);rw [← z1, ← he,Subgroup.map_eq_bot_iff,ker_mk']
lemma q2f {G H:Type} [Group G] [Fintype G]
   [Group H] [Finite H] (h:HasDistinctConjClassSizes G)
   (f:G →* H) (hf:Function.Surjective f) (Q:Subgroup H) [Q.Normal]
   (hq:IsPGroup 2 (H⧸Q))
   (hw:∀(K:Subgroup G) [K.Normal],IsPGroup 2 (G⧸K) → card (G⧸K) ≤ 4) :
   ∀ y:H,y^2∈Q:=by
 let j:=(mk' Q).comp f
 have hj:=(M6 Q).comp hf;let e:=quotientKerEquivOfSurjective j hj;have z2:card (H⧸Q) ≤ 4:=(card_congr e.toEquiv) ▸ hw j.ker (hq.of_equiv e.symm);obtain ⟨k,hk⟩:=hq.exists_card_eq
 have z0:IsMulCommutative (H⧸Q):=by
   have z1:k < 3:=by
     by_contra! he
     have:=pow_le_pow_right (by decide:0 < 2) he
     omega
   interval_cases k
   · let:Subsingleton (H⧸Q):=(card_eq_one_iff_unique.mp hk).1
     exact ⟨⟨fun _ _=>Subsingleton.elim _ _⟩⟩
   · exact (isCyclic_of_prime_card (p:=2) hk).isMulCommutative
   · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p:=2) hk
 intro y
 obtain ⟨v,rfl⟩:=hf y;apply (eq_one_iff _).mp
 have z3:j (v^2)=1:=by
   have hs:=sq_mem_commutator h v;have hh:=map_derivedSeries_le_derivedSeries j 1 (show j (v^2)∈(derivedSeries G 1).map j from ⟨_,hs,rfl⟩);rwa [derivedSeries_one,commutator_eq_bot,mem_bot] at hh
 change mk' Q ((f v)^2)=1
 simpa only [j,MonoidHom.comp_apply,map_pow] using z3
lemma q20 (outside:q02) :
 ∀(G:Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
   ConjugacyClassSizes.HasDistinctConjClassSizes (G:=G) →
   (∀(K:Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
     card K < card G → ConjugacyClassSizes.HasDistinctConjClassSizes (G:=K) →
     Nonempty (K ≃* Equiv.Perm (Fin 3))) →
   (∃ a b c:ℕ,card G=2^a*3^b*5^c) → 3600∣card G →
   (∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
     card (centralizer ({g}:Set G))≠10) →
   (∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5) →
   ∀ x:G,orderOf x=3 → card (centralizer ({x}:Set G))≠9:=by
 intro G _ _ _ _ h _ zj z1 z6 _ x hx hc
 classical
 let:Fact (Nat.Prime 5):=⟨prime_five⟩;let:Fact (Nat.Prime 3):=⟨prime_three⟩;let:Fact (Nat.Prime 2):=⟨prime_two⟩;have zn:x^3=1:=hx ▸ M4 x;let F:Sylow 5 G:=default;let:(F:Subgroup G).Normal:=q1Q zn hc F;obtain ⟨k,hk⟩:=F.isPGroup'.exists_card_eq
 have z8:¬ 3∣card F:=by
   rw [hk];exact fun hdiv=>(by decide:¬ 3∣5) (prime_three.dvd_of_dvd_pow hdiv)
 obtain ⟨N,hN,z9,z2,zd⟩:=exists_maximal_normal_layer
   (fun n=>¬ 3∣n) (fun _ _=>prime_three.not_dvd_mul) (F:Subgroup G) z8
 let:N.Normal:=hN
 have h5:5∣card G:=(by decide:5∣3600).trans z1
 have z3:5∣card F:=F.pow_dvd_card_of_pow_dvd_card (n:=1) (by simpa using h5)
 have z5:=z3.trans (card_dvd_of_le z9);let:Group.IsNilpotent N:=q1z zn hc N z2;apply q0Z h N z5;let H:=G⧸N;let f:=mk' N;let u:=f x
 have z4:¬ 5∣card H:=fun hd=>F.not_dvd_index
   (dvd_trans (show 5∣N.index by rwa [index_eq_card]) (index_dvd_of_le z9))
 have zh (p:ℕ) (hp:Nat.Prime p) (hd:p∣card H):p=2∨p=3:=by
   obtain ⟨a,b,c,he⟩:=zj;have hG:=hd.trans N.card_quotient_dvd_card;rw [he,hp.dvd_mul,hp.dvd_mul] at hG
   rcases hG with (h | h) | h
   · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h))
   · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h))
   · have zc:=(Nat.prime_dvd_prime_iff_eq hp prime_five).mp (hp.dvd_of_dvd_pow h)
     exact (z4 (zc ▸ hd)).elim
 have z7:¬ 7∣card H:=fun hd=>by rcases zh 7 (by decide) hd with h | h <;> omega
 have zk:u≠1:=fun he =>
   z2 (hx ▸ Subgroup.orderOf_dvd_natCard N ((eq_one_iff _).mp he))
 have zl:orderOf u=3 :=
   ((dvd_prime prime_three).mp (hx ▸ orderOf_map_dvd f x)).resolve_left
     (fun he=>zk (orderOf_eq_one_iff.mp he))
 have zm:card (centralizer ({u}:Set H))=9 :=
   (q0q hc N z2).2
 obtain ⟨Q,zb,_,za,ze⟩:=exists_maximal_normal_layer
   (fun n=>∃ j:ℕ,n=3^j)
   (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact ⟨i+j,(pow_add _ _ _).symm⟩)
   (⊥:Subgroup H) ⟨0,card_bot⟩
 let:Q.Normal:=zb
 have hQ:IsPGroup 3 Q:=IsPGroup.iff_card.mpr za
 have zf (B:Subgroup (H⧸Q)) (hn:B.Normal) (hp:IsPGroup 3 B):B=⊥ :=
   ze B hn hp.exists_card_eq
 by_cases zg:u∈Q
 · have hq:=q2n Q zg zk zm.le z4 z7 zf
   apply q2k Q hQ
   apply q2f h f (M6 N) Q hq
   intro K _ hK
   apply q0f h zj
     ((by decide:60∣3600).trans z1) _ K hK
   intro g hg
   simp only [Finset.mem_insert,Finset.mem_singleton] at hg
   rcases hg with h2 | h4 | h6 | z0
   · obtain ⟨e⟩:=nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two h h2
     have he:=card_congr e.toEquiv;rw [card_perm,card_fin] at he;rw [he] at z1
     exact (by decide:¬ 3600∣Nat.factorial 3) z1
   · obtain ⟨P,hP⟩:=exists_sylow_two_card_le_eight_of_centralizer_four h h4
     have hd:=P.pow_dvd_card_of_pow_dvd_card (n:=4) ((by decide:2^4∣3600).trans z1)
     have:=le_of_dvd card_pos hd;omega
   · exact (z6 g).1 h6
   · exact (z6 g).2 z0
 · have zi:GeneratorConjugacy H:=generatorConjugacy_quotient
     (fun v _ hv=>isConj_pow_of_coprime h v hv) N
   exact outside H zh zd zi Q zb hQ zf u zl zm zg
end OMA.N4
namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
section SylowThreeH4
universe u
lemma q0Q {P:Type u} [Group P] [Finite P]
   (hP:IsPGroup 3 P) :
   ∀{K:Subgroup P},K.Normal → K≠⊥ →
     ∃ N:Subgroup P,N.Normal∧N ≤ K∧card K=3*card N ∧
       (∀ p:P,∀ k∈K,p*k*p⁻¹*k⁻¹∈N)∧(∀ k∈K,k^3∈N):=by
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩
 suffices hmain:∀ m:ℕ,∀{Q:Type u} [Group Q] [Finite Q],IsPGroup 3 Q →
     ∀(K:Subgroup Q),K.Normal → card K=m → K≠⊥ →
       ∃ N:Subgroup Q,N.Normal∧N ≤ K∧card K=3*card N ∧
         (∀ p:Q,∀ k∈K,p*k*p⁻¹*k⁻¹∈N)∧(∀ k∈K,k^3∈N) by
   intro K z7 zd
   exact hmain (card K) hP K z7 rfl zd
 intro m
 induction m using strong_induction_on with
 | _ m ih =>
   intro Q _ _ hQ K z7 hm zd
   let _:Fintype Q:=Fintype.ofFinite Q;have zc:1 < card K:=K.one_lt_card_iff_ne_bot.mpr zd;have z6:IsPGroup 3 K:=hQ.to_subgroup K
   have z5:3∣card K:=by
     obtain ⟨r,hr⟩:=z6.exists_card_eq
     rcases Nat.eq_zero_or_pos r with rfl | zH
     · omega
     · rw [hr];exact dvd_pow_self 3 zH.ne'
   let _:MulAction Q K:=MulAction.compHom K (MulAut.conjNormal (H:=K))
   have zx:(1:K)∈MulAction.fixedPoints Q K:=fun q=>map_one (MulAut.conjNormal q);obtain ⟨zK,zQ,zL⟩:=hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point K z5 zx
   have zO:(zK:Q)∈center Q:=by
     rw [mem_center_iff];intro q;have hq:q*(zK:Q)*q⁻¹=(zK:Q):=congrArg val (zQ q);exact M2.mp hq
   let ZK:Subgroup Q:=K⊓center Q
   have zP:(zK:Q)∈ZK:=⟨zK.2,zO⟩
   have zt:ZK≠⊥:=by
     intro zu;rw [zu,mem_bot] at zP;exact zL (ext zP).symm
   have zs:IsPGroup 3 ZK:=hQ.to_subgroup ZK
   have z4:3∣card ZK:=by
     obtain ⟨r,hr⟩:=zs.exists_card_eq
     rcases Nat.eq_zero_or_pos r with rfl | zH
     · have:=ZK.one_lt_card_iff_ne_bot.mpr zt;omega
     · rw [hr];exact dvd_pow_self 3 zH.ne'
   obtain ⟨z0,zJ⟩:=exists_prime_orderOf_dvd_card' (G:=ZK) 3 z4
   let z:Q:=z0.1;have zN:z∈K:=z0.2.1;have zM:z∈center Q:=z0.2.2;have zE:orderOf z=3:=(orderOf_coe z0).trans zJ;let Z0:Subgroup Q:=zpowers z;have zo:Z0 ≤ K:=zpowers_le.mpr zN;have zq:Z0 ≤ center Q:=zpowers_le.mpr zM
   have zr:Z0.Normal:=⟨fun a ha g=>by
     have hc:=mem_center_iff.mp (zq ha) g
     rwa [hc,mul_inv_cancel_right]⟩
   have zn:card Z0=3:=by rw [card_zpowers,zE]
   by_cases z8:K=Z0
   · refine ⟨⊥,inferInstance,bot_le, ?_, ?_, ?_⟩
     · rw [z8,zn,card_bot,mul_one]
     · intro p k hk
       rw [z8] at hk;have hc:=mem_center_iff.mp (zq hk) p;rw [mem_bot,hc];group
     · intro k hk
       rw [z8] at hk;obtain ⟨i,rfl⟩:=mem_zpowers_iff.mp hk;rw [mem_bot]
       have zG:(z^i)^(3:ℕ)=(z^(3:ℕ))^i:=by
         simp only [← zpow_natCast, ← zpow_mul,mul_comm]
       rw [zG,show z^3=1 from zE ▸ M4 z,one_zpow]
   · let f:=mk' Z0
     let z1:Subgroup (Q⧸Z0):=K.map f;have zb:z1.Normal:=z7.map f (M6 Z0)
     have zv:card K=card z1*card Z0:=by
       let z2:Subgroup K:=Z0.subgroupOf K
       have zl:card z2=card Z0 :=
         card_congr (subgroupOfEquivOfLe zo).toEquiv
       let φ:K →* z1 :=
         { toFun:=fun k=>⟨f k.1,k.1,k.2,rfl⟩
           map_one':=ext (map_one f)
           map_mul':=fun a b=>ext (map_mul f a.1 b.1) }
       have hφ_surj:Function.Surjective φ:=by
         rintro ⟨_,k,hk,rfl⟩;exact ⟨⟨k,hk⟩,rfl⟩
       have hφ_ker:φ.ker=z2:=by
         ext k;rw [MonoidHom.mem_ker];change mk (f k.1) _=1↔k.1∈Z0;rw [ext_iff];exact eq_one_iff k.1
       have zD:=φ.ker.card_mul_index
       rw [index_ker,MonoidHom.range_eq_top.mpr hφ_surj,card_top,
         hφ_ker,zl,mul_comm] at zD
       exact zD.symm
     rw [zn] at zv
     have za:z1≠⊥:=by
       intro zu;apply z8;apply le_antisymm _ zo;intro k hk;have zy:f k∈z1:=⟨k,hk,rfl⟩;rw [zu,mem_bot] at zy;exact (eq_one_iff k).mp zy
     have z9:card z1 < m:=by
       have zF:0 < card z1:=card_pos;omega
     obtain ⟨Nbar,zk,zj,zg,zh,zi⟩ :=
       ih (card z1) z9 (hQ.to_quotient Z0) z1 zb rfl za
     let N:Subgroup Q:=Nbar.comap f
     have zf:N.Normal:=zk.comap f
     have ze:N ≤ K:=by
       intro x hx;have zz:f x∈z1:=zj hx;obtain ⟨k,hk,zy⟩:=zz;have zB:k⁻¹*x∈Z0:=eq.mp zy;have zC:k⁻¹*x∈K:=zo zB
       have zI:x=k*(k⁻¹*x):=by group
       rw [zI];exact K.mul_mem hk zC
     have zp:Z0 ≤ N:=by
       intro x hx;change f x∈Nbar;have zA:f x=1:=(eq_one_iff x).mpr hx;rw [zA];exact Nbar.one_mem
     have zw:card N=card Nbar*3:=by
       let z3:Subgroup N:=Z0.subgroupOf N
       have zm:card z3=3 :=
         (card_congr (subgroupOfEquivOfLe zp).toEquiv).trans zn
       let ψ:N →* Nbar :=
         { toFun:=fun n=>⟨f n.1,n.2⟩
           map_one':=ext (map_one f)
           map_mul':=fun a b=>ext (map_mul f a.1 b.1) }
       have hψ_surj:Function.Surjective ψ:=by
         intro nb;obtain ⟨x,hx⟩:=M6 Z0 nb.1;refine ⟨⟨x, ?_⟩,ext hx⟩;change f x∈Nbar;rw [hx];exact nb.2
       have hψ_ker:ψ.ker=z3:=by
         ext n;rw [MonoidHom.mem_ker];change mk (f n.1) _=1↔n.1∈Z0;rw [ext_iff];exact eq_one_iff n.1
       have zD:=ψ.ker.card_mul_index
       rw [index_ker,MonoidHom.range_eq_top.mpr hψ_surj,card_top,
         hψ_ker,zm,mul_comm] at zD
       exact zD.symm
     refine ⟨N,zf,ze,by omega, ?_, ?_⟩
     · intro p k hk
       change f (p*k*p⁻¹*k⁻¹)∈Nbar;simp only [map_mul,map_inv];exact zh (f p) (f k) ⟨k,hk,rfl⟩
     · intro k hk
       change f (k^3)∈Nbar;rw [map_pow];exact zi (f k) ⟨k,hk,rfl⟩
lemma q0w {P:Type u} [Group P] [Finite P]
   (hP:IsPGroup 3 P) {x:P} (zN:x≠1)
   (z8:card (centralizer ({x}:Set P)) ≤ 9) :
   x^3∈center P∧∀ N:Subgroup P,N.Normal → 9 ≤ N.index → x∉N:=by
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩;let _:Fintype P:=Fintype.ofFinite P;let C:=centralizer ({x}:Set P);have z6:card C ≤ 9:=z8;have zn:center P ≤ C:=center_le_centralizer _
 have zO:x^3∈center P:=by
   by_cases ze:card P ≤ 9
   · obtain ⟨r,hr⟩:=hP.exists_card_eq
     have zF:r ≤ 2:=by
       by_contra! zG
       have:27 ≤ 3^r:=pow_le_pow_right (by decide:0 < 3) zG
       omega
     interval_cases r
     · have h1:Subsingleton P:=(card_eq_one_iff_unique.mp hr).1
       rw [Subsingleton.elim (x^3) 1];exact Subgroup.one_mem _
     · have zt:IsCyclic P:=isCyclic_of_prime_card hr
       let _:CommGroup P:=IsCyclic.commGroup;rw [mem_center_iff];intro g;exact mul_comm g _
     · let _:CommGroup P:=IsPGroup.commGroupOfCardEqPrimeSq (p:=3) hr
       rw [mem_center_iff];intro g;exact mul_comm g _
   · have zf:9 < card P:=Nat.lt_of_not_ge ze
     have zd:Nontrivial P:=Finite.one_lt_card_iff_nontrivial.mp (by omega)
     have zq:1 < card (center P) :=
       (center P).one_lt_card_iff_ne_bot.mpr hP.bot_lt_center.ne'
     have zk:IsPGroup 3 (center P):=hP.to_subgroup _
     obtain ⟨rz,zJ⟩:=zk.exists_card_eq
     have zM:1 ≤ rz:=by
       rcases Nat.eq_zero_or_pos rz with rfl | hp
       · omega
       · exact hp
     have zV:x∉center P:=by
       intro zU
       have z7:C=⊤ :=
         centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr zU)
       have z5:card C=card P:=by rw [z7,card_top]
       omega
     have zp:card (center P) < card C:=by
       by_contra zu
       have zl:center P=C :=
         eq_of_le_of_card_ge zn (Nat.le_of_not_lt zu)
       exact zV (zl ▸ mem_centralizer_singleton_iff.mpr rfl)
     have zm:card (center P)=3:=by
       have zK:rz=1:=by
         by_contra zA
         have zL:2 ≤ rz:=by omega
         have:9 ≤ 3^rz:=pow_le_pow_right (by decide:0 < 3) zL
         omega
       rw [zJ,zK,pow_one]
     have z2:card C=9:=by
       obtain ⟨rc,zH⟩:=(hP.to_subgroup C).exists_card_eq
       have zI:rc=2:=by
         have:3 < 3^rc:=by omega
         have zw:rc < 3:=by
           by_contra! zv
           have:27 ≤ 3^rc:=pow_le_pow_right (by decide:0 < 3) zv
           omega
         interval_cases rc <;> omega
       rw [zH,zI];rfl
     have zR:x∈C:=mem_centralizer_singleton_iff.mpr rfl
     have zD:orderOf x∣9:=by
       rw [← z2];exact Subgroup.orderOf_dvd_natCard C zR
     obtain ⟨k,hk,zB⟩:=(Nat.dvd_prime_pow prime_three).mp (show orderOf x∣3^2 from zD)
     interval_cases k
     · rw [pow_zero] at zB;rw [orderOf_eq_one_iff.mp zB,one_pow];exact Subgroup.one_mem _
     · rw [pow_one] at zB
       have zP:x^3=1:=by rw [← zB,M4]
       rw [zP];exact Subgroup.one_mem _
     · have zC : orderOf x = 9 := by simpa using zB
       have z1 : zpowers x = C :=
         eq_of_le_of_card_ge (zpowers_le.mpr zR) (by rw [card_zpowers,zC,z2])
       have zQ:orderOf (x^3)=3:=by
         rw [orderOf_pow' x (by decide:3≠0),zC]
         decide
       let X3:Subgroup P:=zpowers (x^3)
       have zo:center P ≤ X3:=by
         intro z hz;have zX:z∈zpowers x:=z1.symm ▸ zn hz;obtain ⟨i,rfl⟩:=mem_zpowers_iff.mp zX
         have zW:(x^i)^(3:ℕ)=1:=by
           have h:=pow_card_eq_one' (x:=(⟨x^i,hz⟩:center P));rw [zm] at h;exact congrArg val h
         have z0:(9:ℤ)∣3*i:=by
           have zE:x^(3*i)=1:=by
             have h1:x^(3*i)=(x^i)^(3:ℕ):=by
               simp only [← zpow_natCast, ← zpow_mul,mul_comm]
               norm_cast
             rw [h1]
             exact zW
           have hd:(orderOf x:ℤ)∣3*i:=orderOf_dvd_iff_zpow_eq_one.mpr zE
           rwa [zC] at hd
         obtain ⟨q,hq⟩:=z0
         have hi:i=3*q:=by omega
         rw [hi,zpow_mul,zpow_ofNat];exact Subgroup.zpow_mem_zpowers (x^3) q
       have zj:center P=X3 :=
         eq_of_le_of_card_ge zo (by rw [card_zpowers,zQ,zm])
       rw [zj]
       exact mem_zpowers (x^3)
 refine ⟨zO, ?_⟩
 intro N z9 zb zS
 have zc:N≠⊥:=by
   intro zr;rw [zr,mem_bot] at zS;exact zN zS
 obtain ⟨V,zg,_,za,zs,_⟩ :=
   q0Q hP z9 zc
 have zh:27 ≤ card (P⧸V):=by
   have zx:=N.index_mul_card;have zy:=V.index_mul_card;have zi:0 < card V:=card_pos;rw [← index_eq_card]
   nlinarith
 have zT:mk' V x∈center (P⧸V):=by
   rw [mem_center_iff];intro q;obtain ⟨p,rfl⟩:=M6 V q;have zz:p*x*p⁻¹*x⁻¹∈V:=zs p x zS;have h1:mk' V (p*x*p⁻¹*x⁻¹)=1:=(eq_one_iff _).mpr zz;simp only [map_mul,map_inv] at h1;exact M2.mp (mul_inv_eq_one.mp h1)
 have z4:centralizer ({mk' V x}:Set (P⧸V))=⊤ :=
   centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr zT)
 have z3:card (centralizer ({mk' V x}:Set (P⧸V))) ≤ 9 :=
   (card_centralizer_quotient_le V x).trans z8
 rw [z4,card_top] at z3
 omega
lemma q09 {P : Type u} [Group P] [Finite P]
   (hP : IsPGroup 3 P) {x : P} (zb : card (centralizer ({x} : Set P)) ≤ 9)
   (zs : x ^ 3 ∈ center P)
   (A : Subgroup P) [hAN : A.Normal] [hAcomm : IsMulCommutative A]
   (z7 : ∀ a ∈ A, a ^ 3 = 1) :
   card A ≤ 27 ∧ (x ∈ A → card A ≤ 9) := by
 classical
 let _ : Fintype P := Fintype.ofFinite P
 have zv : x ∈ A → card A ≤ 9 := by
   intro zt
   have z8 : A ≤ centralizer ({x} : Set P) := by
     intro a ha
     rw [mem_centralizer_singleton_iff]
     simpa only [coe_mul] using congrArg val (mul_comm' (⟨a, ha⟩ : A) ⟨x, zt⟩)
   exact (card_le_of_le z8).trans zb
 refine ⟨?_, zv⟩
 by_cases zt : x ∈ A
 · exact (zv zt).trans (by decide)
 · let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := mul_comm' }
   let τ : A →* A := (MulAut.conjNormal (H := A) x).toMonoidHom
   have hτ3 : ∀ a : A, τ (τ (τ a)) = a := by
     intro a
     apply ext
     change x * (x * (x * (a : P) * x⁻¹) * x⁻¹) * x⁻¹ = (a : P)
     have hc : (a : P) * x ^ 3 = x ^ 3 * (a : P) := mem_center_iff.mp zs a.1
     calc x * (x * (x * (a : P) * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * (a : P) * (x ^ 3)⁻¹ := by
           simp only [pow_succ, pow_zero, one_mul]; group
       _ = (a : P) * x ^ 3 * (x ^ 3)⁻¹ := by rw [← hc]
       _ = (a : P) := by group
   have zg : ∀ b : A, b ^ 3 = 1 := by
     intro b; apply ext; simpa only [coe_pow, coe_one] using z7 b.1 b.2
   let d : A →* A :=
     { toFun := fun a => τ a * a⁻¹
       map_one' := by simp
       map_mul' := fun a b => by
         rw [map_mul, mul_inv_rev]
         ac_rfl }
   have zi : ∀ a : A, d (d (d a)) = 1 := by
     intro a
     have zh : d (d a) = τ (τ a) * (τ a)⁻¹ ^ 2 * a := by
       change τ (τ a * a⁻¹) * (τ a * a⁻¹)⁻¹ = _
       rw [map_mul, map_inv, mul_inv_rev, inv_inv, pow_two]
       ac_rfl
     have zj : d (d (d a)) = τ (τ (τ a)) * (τ (τ a))⁻¹ ^ 3 * (τ a) ^ 3 * a⁻¹ := by
       rw [zh]
       change τ (τ (τ a) * (τ a)⁻¹ ^ 2 * a) * (τ (τ a) * (τ a)⁻¹ ^ 2 * a)⁻¹ = _
       simp only [map_mul, map_inv, mul_inv_rev, inv_inv, pow_succ, pow_zero, one_mul]
       ac_rfl
     rw [zj, hτ3 a, zg (τ (τ a))⁻¹, zg (τ a), mul_one, mul_one, mul_inv_cancel]
   let K1 : Subgroup A := d.ker
   let d2 : A →* A := d.comp d
   let K2 : Subgroup A := d2.ker
   have zl : d2.range ≤ K1 := by
     rintro _ ⟨a, rfl⟩
     exact zi a
   have z6 : card A ≤ card K2 * card K1 := by
     have hm := K2.card_mul_index
     rw [index_ker] at hm
     rw [← hm]
     exact Nat.mul_le_mul_left _ (card_le_of_le zl)
   let z0 : K2 →* A := d.comp K2.subtype
   have zk : card z0.ker ≤ card K1 := by
     let z1 : z0.ker → K1 := fun u => ⟨u.1.1, u.2⟩
     exact card_le_card_of_injective z1 (fun a b h => by
       have zr : (z1 a).1 = (z1 b).1 := congrArg val h
       exact ext (ext zr))
   have zm : z0.range ≤ K1 := by
     rintro _ ⟨u, rfl⟩
     exact u.2
   have ze : card K2 ≤ card K1 * card K1 := by
     have hm := z0.ker.card_mul_index
     rw [index_ker] at hm
     rw [← hm]
     exact Nat.mul_le_mul zk (card_le_of_le zm)
   let C := centralizer ({x} : Set P)
   let AC : Subgroup C := A.subgroupOf C
   have zd : card K1 ≤ card AC := by
     let z1 : K1 → AC := fun u => ⟨⟨u.1.1, by
       change u.1.1 ∈ centralizer ({x} : Set P)
       rw [mem_centralizer_singleton_iff]
       have hu : τ u.1 * (u.1)⁻¹ = 1 := u.2
       have zp : τ u.1 = u.1 := mul_inv_eq_one.mp hu
       have zq : x * u.1.1 * x⁻¹ = u.1.1 := congrArg val zp
       exact (M2.mp zq).symm⟩, u.1.2⟩
     exact card_le_card_of_injective z1 (fun a b h =>
       ext (ext (congrArg (fun v : AC => v.1.1) h)))
   have z4 : AC ≠ ⊤ := by
     intro zo
     have zu : (⟨x, mem_centralizer_singleton_iff.mpr rfl⟩ : C) ∈ AC := by
       rw [zo]; exact mem_top _
     exact zt zu
   have z2 : 3 ≤ AC.index := by
     have z9 : IsPGroup 3 C := hP.to_subgroup C
     have z5 : AC.Normal := normal_subgroupOf
     have zf : IsPGroup 3 (C ⧸ AC) := z9.to_quotient AC
     obtain ⟨r, hr⟩ := zf.exists_card_eq
     rw [index_eq_card, hr]
     rcases Nat.eq_zero_or_pos r with rfl | zn
     · exfalso
       apply z4
       rw [← index_eq_one, index_eq_card, hr, pow_zero]
     · exact pow_le_pow_right (by decide : 0 < 3) zn
   have zc : card K1 ≤ 3 := by
     have hm := AC.card_mul_index
     have za : card AC * AC.index ≤ 9 := hm.trans_le zb
     have z3 : card AC ≤ 3 := by nlinarith
     exact zd.trans z3
   nlinarith
def q26 (H:Type u) [Group H]:Subgroup H :=
 Subgroup.closure ({ x:H | ∃ a b:H,a*b*a⁻¹*b⁻¹=x } ∪ { x:H | ∃ a:H,a^3=x })
lemma q29 {H:Type u} [Group H] (α:MulAut H) :
   (q26 H).map α.toMonoidHom=q26 H:=by
 have z0:∀ β:MulAut H,(q26 H).map β.toMonoidHom ≤ q26 H:=by
   intro β;rw [map_le_iff_le_comap,q26,closure_le]
   rintro x (⟨a,b,rfl⟩ | ⟨a,rfl⟩)
   · apply Subgroup.subset_closure
     left
     refine ⟨β a,β b, ?_⟩
     simp only [MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,map_mul,map_inv]
   · apply Subgroup.subset_closure
     right
     refine ⟨β a, ?_⟩
     simp only [MulEquiv.toMonoidHom_eq_coe,MonoidHom.coe_coe,map_pow]
 apply le_antisymm (z0 α)
 intro x hx;have z1:(α.symm:MulAut H).toMonoidHom x∈q26 H:=z0 α.symm ⟨x,hx,rfl⟩;refine ⟨α.symm x,z1, ?_⟩;exact α.apply_symm_apply x
instance phiThree_normal (H:Type u) [Group H]:(q26 H).Normal:=by
 constructor
 intro x hx g
 have hmem:(MulAut.conj g).toMonoidHom x∈(q26 H).map (MulAut.conj g).toMonoidHom :=
  ⟨x,hx,rfl⟩
 rwa [q29] at hmem
lemma q2a {P:Type u} [Group P] (P0:Subgroup P) [P0.Normal] :
  ((q26 P0).map P0.subtype).Normal:=by
 constructor
 rintro _ ⟨x,hx,rfl⟩ p
 have z0:(MulAut.conjNormal (H:=P0) p).toMonoidHom x ∈
   (q26 P0).map (MulAut.conjNormal (H:=P0) p).toMonoidHom:=⟨x,hx,rfl⟩
 rw [q29] at z0
 exact ⟨MulAut.conjNormal (H:=P0) p x,z0,rfl⟩
instance quotient_phiThree_comm (H:Type u) [Group H] :
  IsMulCommutative (H⧸q26 H):=by
 refine ⟨⟨fun q1 q2 => ?_⟩⟩
 obtain ⟨a,rfl⟩:=M6 (q26 H) q1;obtain ⟨b,rfl⟩:=M6 (q26 H) q2
 have hcomm:a*b*a⁻¹*b⁻¹∈q26 H :=
  Subgroup.subset_closure (Or.inl ⟨a,b,rfl⟩)
 have h1:mk' (q26 H) (a*b*a⁻¹*b⁻¹)=1 :=
  (eq_one_iff _).mpr hcomm
 simp only [map_mul,map_inv] at h1
 exact M2.mp (mul_inv_eq_one.mp h1)
lemma q2c {H:Type u} [Group H] (q:H⧸q26 H) :
  q^3=1:=by
 obtain ⟨a,rfl⟩:=M6 (q26 H) q
 rw [← map_pow];exact (eq_one_iff _).mpr (Subgroup.subset_closure (Or.inr ⟨a,rfl⟩))
lemma q0h {P:Type u} [Group P] [Finite P]
   (hP:IsPGroup 3 P) {x:P} (zb:x≠1)
   (z3:card (centralizer ({x}:Set P)) ≤ 9)
   (P0:Subgroup P) [hP0N:P0.Normal] :
   card (P0⧸q26 P0) ≤ 27∧(x∈P0 → card (P0⧸q26 P0) ≤ 9):=by
 classical
 let _:Fintype P:=Fintype.ofFinite P;have zc:=(q0w hP zb z3).1;let ΦP:Subgroup P:=(q26 P0).map P0.subtype;have hΦPN : ΦP.Normal:=q2a P0;let f:=mk' ΦP;let A:Subgroup (P ⧸ ΦP):=P0.map f;have z0:A.Normal:=hP0N.map f (M6 ΦP)
 let ψ:P0 →* A :=
   { toFun:=fun a=>⟨f a.1,a.1,a.2,rfl⟩
     map_one':=ext (map_one f)
     map_mul':=fun a b=>ext (map_mul f a.1 b.1) }
 have hψ_surj:Function.Surjective ψ:=by
   rintro ⟨_,a,ha,rfl⟩;exact ⟨⟨a,ha⟩,rfl⟩
 have hψ_ker:ψ.ker=q26 P0:=by
   ext a;rw [MonoidHom.mem_ker]
   constructor
   · intro z5
     have z9:f a.1=1:=congrArg val z5;obtain ⟨b,hb,z7⟩:=(eq_one_iff a.1).mp z9;have z6:b=a:=ext z7;rwa [← z6]
   · intro ha
     apply ext
     change f a.1=1;exact (eq_one_iff a.1).mpr ⟨a,ha,rfl⟩
 let eA:(P0⧸q26 P0) ≃* A :=
   (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
     (quotientKerEquivOfSurjective ψ hψ_surj)
 have z1:IsMulCommutative A :=
   ⟨⟨fun u v=>by
     obtain ⟨q1,rfl⟩:=eA.surjective u;obtain ⟨q2,rfl⟩:=eA.surjective v
     rw [← map_mul, ← map_mul,mul_comm' q1 q2]⟩⟩
 have z2:∀ a∈A,a^3=1:=by
   intro a ha;obtain ⟨q,hq⟩:=eA.surjective ⟨a,ha⟩
   have za:eA (q^3)=(⟨a,ha⟩:A)^3:=by
     rw [map_pow,hq]
   rw [q2c q,map_one] at za
   exact (congrArg val za).symm
 have zd:(f x)^3∈center (P ⧸ ΦP):=by
   rw [← map_pow,mem_center_iff];intro q;obtain ⟨p,rfl⟩:=M6 ΦP q;rw [← map_mul, ← map_mul,mem_center_iff.mp zc p]
 have z4:card (centralizer ({f x}:Set (P ⧸ ΦP))) ≤ 9 :=
   (card_centralizer_quotient_le ΦP x).trans z3
 have z8:=q09 (hP.to_quotient ΦP)
   z4 zd A z2
 rw [card_congr eA.toEquiv]
 refine ⟨z8.1,fun hxP0=>z8.2 ⟨x,hxP0,rfl⟩⟩
lemma q2p {P : Type u} [Group P] [Finite P]
   (hP : IsPGroup 3 P) {x : P} (hx1 : x ≠ 1)
   (zg : card (centralizer ({x} : Set P)) ≤ 9)
   (P0 : Subgroup P) [hP0N : P0.Normal] (zz : P0.index = 3) (z0V : x ∉ P0)
   (zA : card (P0 ⧸ q26 P0) = 27) :
   card P = 81 ∧ IsMulCommutative P0 ∧ card P0 = 27 ∧ (∀ a : P0, a ^ 3 = 1) ∧
     x ^ 3 ∈ center P := by
 classical
 let _ : Fintype P := Fintype.ofFinite P
 have z0R := (q0w hP hx1 zg).1
 have hΦ_bot : q26 P0 = ⊥ := by
   by_contra hΦne
   let K : Subgroup P := (q26 P0).map P0.subtype
   have zk : K.Normal := q2a P0
   have zn : K ≤ P0 := by rintro _ ⟨a, _, rfl⟩; exact a.2
   have zo : K ≠ ⊥ := by
     intro z02
     apply hΦne
     rw [eq_bot_iff]
     intro a ha
     have zW : (a : P) ∈ K := ⟨a, ha, rfl⟩
     rw [z02, mem_bot] at zW
     exact ext zW
   obtain ⟨N, zq, zt, zl, zs, _⟩ :=
     q0Q hP zk zo
   have zu : N ≤ P0 := zt.trans zn
   let qN := mk' N
   let z3 := P ⧸ N
   let z2 : Subgroup z3 := P0.map qN
   let U : Subgroup z3 := K.map qN
   have zB : z2.Normal := hP0N.map qN (M6 N)
   have zL : U.Normal := zk.map qN (M6 N)
   have zS : U ≤ z2 := map_mono zn
   have zQ : card U = 3 := by
     let NK : Subgroup K := N.subgroupOf K
     have zp : card NK = card N :=
       card_congr (subgroupOfEquivOfLe zt).toEquiv
     let φU : K →* U :=
       { toFun := fun k => ⟨qN k.1, k.1, k.2, rfl⟩
         map_one' := ext (map_one qN)
         map_mul' := fun a b => ext (map_mul qN a.1 b.1) }
     have hφU_surj : Function.Surjective φU := by rintro ⟨_, k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
     have hφU_ker : φU.ker = NK := by
       ext k; rw [MonoidHom.mem_ker]
       change mk (qN k.1) _ = 1 ↔ k.1 ∈ N
       rw [ext_iff]; exact eq_one_iff k.1
     have hm := φU.ker.card_mul_index
     rw [index_ker, MonoidHom.range_eq_top.mpr hφU_surj, card_top,
       hφU_ker, zp, zl, mul_comm] at hm
     exact Nat.eq_of_mul_eq_mul_right (card_pos (α := N)) hm
   have zT : U ≤ center z3 := by
     rintro _ ⟨k, hk, rfl⟩
     rw [mem_center_iff]
     intro q
     obtain ⟨p, rfl⟩ := M6 N q
     have h1 : qN (p * k * p⁻¹ * k⁻¹) = 1 :=
       (eq_one_iff _).mpr (zs p k hk)
     simp only [map_mul, map_inv] at h1
     exact M2.mp (mul_inv_eq_one.mp h1)
   have zR : ∀ u ∈ U, u ^ 3 = 1 := by
     intro u hu
     have h := pow_card_eq_one' (x := (⟨u, hu⟩ : U))
     rw [zQ] at h
     exact congrArg val h
   have zD : ∀ a ∈ z2, ∀ b ∈ z2, a * b * a⁻¹ * b⁻¹ ∈ U := by
     rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
     have z0u : (⟨a, ha⟩ : P0) * ⟨b, hb⟩ * (⟨a, ha⟩)⁻¹ * (⟨b, hb⟩)⁻¹ ∈ q26 P0 :=
       Subgroup.subset_closure (Or.inl ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
     exact ⟨a * b * a⁻¹ * b⁻¹, ⟨_, z0u, rfl⟩, by simp only [map_mul, map_inv]⟩
   have zE : ∀ a ∈ z2, a ^ 3 ∈ U := by
     rintro _ ⟨a, ha, rfl⟩
     have z0u : (⟨a, ha⟩ : P0) ^ 3 ∈ q26 P0 :=
       Subgroup.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)
     exact ⟨a ^ 3, ⟨_, z0u, rfl⟩, by simp only [map_pow]⟩
   have zw : card P0 = 27 * card K := by
     have hm := (q26 P0).card_mul_index
     rw [index_eq_card, zA, mul_comm] at hm
     have zmΦ : card K = card (q26 P0) :=
       card_map_of_injective P0.subtype_injective
     rw [← zmΦ] at hm
     exact hm.symm
   have zC : card z2 = 81 := by
     let z1 : Subgroup P0 := N.subgroupOf P0
     have zr : card z1 = card N :=
       card_congr (subgroupOfEquivOfLe zu).toEquiv
     let φ0 : P0 →* z2 :=
       { toFun := fun a => ⟨qN a.1, a.1, a.2, rfl⟩
         map_one' := ext (map_one qN)
         map_mul' := fun a b => ext (map_mul qN a.1 b.1) }
     have hφ0_surj : Function.Surjective φ0 := by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
     have hφ0_ker : φ0.ker = z1 := by
       ext a; rw [MonoidHom.mem_ker]
       change mk (qN a.1) _ = 1 ↔ a.1 ∈ N
       rw [ext_iff]; exact eq_one_iff a.1
     have hm := φ0.ker.card_mul_index
     rw [index_ker, MonoidHom.range_eq_top.mpr hφ0_surj, card_top,
       hφ0_ker, zr, zw, zl, ← mul_assoc,
       show 27 * 3 = 81 by norm_num, mul_comm (card N)] at hm
     exact Nat.eq_of_mul_eq_mul_right (card_pos (α := N)) hm
   let z1c : z3 := qN x
   have z0Y : z1c ∉ z2 := by
     rintro ⟨a, ha, zZ⟩
     have z00 : a⁻¹ * x ∈ N := eq.mp zZ
     have z0W : x = a * (a⁻¹ * x) := by group
     rw [z0W] at z0V
     exact z0V (P0.mul_mem ha (zu z00))
   have z0X : z1c ^ 3 ∈ center z3 := by
     rw [← map_pow, mem_center_iff]
     intro q
     obtain ⟨p, rfl⟩ := M6 N q
     rw [← map_mul, ← map_mul, mem_center_iff.mp z0R p]
   let z0 := centralizer ({z1c} : Set z3)
   have zf : card z0 ≤ 9 := (card_centralizer_quotient_le N x).trans zg
   have zU : U ≤ z2 ⊓ z0 :=
     le_inf zS (zT.trans (center_le_centralizer _))
   have z0s : card (z2 ⊓ z0 : Subgroup z3) ≤ 3 := by
     let PC : Subgroup z0 := z2.subgroupOf z0
     have zG : card (z2 ⊓ z0 : Subgroup z3) = card PC := by
       apply card_congr
       exact
         { toFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2.1⟩
           invFun := fun v => ⟨v.1.1, v.2, v.1.2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }
     have zI : PC ≠ ⊤ := by
       intro z0C
       have hxC : (⟨z1c, mem_centralizer_singleton_iff.mpr rfl⟩ : z0) ∈ PC := by
         rw [z0C]; exact mem_top _
       exact z0Y hxC
     have zH : 3 ≤ PC.index := by
       have ze : IsPGroup 3 z0 := (hP.to_quotient N).to_subgroup z0
       have zF : PC.Normal := normal_subgroupOf
       obtain ⟨r, hr⟩ := (ze.to_quotient PC).exists_card_eq
       rw [index_eq_card, hr]
       rcases Nat.eq_zero_or_pos r with rfl | z0v
       · exfalso; apply zI
         rw [← index_eq_one, index_eq_card, hr, pow_zero]
       · exact pow_le_pow_right (by decide : 0 < 3) z0v
     have hm := PC.card_mul_index
     have hle : card PC * PC.index ≤ 9 := hm.trans_le zf
     rw [zG]; nlinarith
   have z0r : (z2 ⊓ z0 : Subgroup z3) = U :=
     (eq_of_le_of_card_ge zU (by rw [zQ]; exact z0s)).symm
   let z5 : Subgroup z2 := U.subgroupOf z2
   have zM : z5.Normal := normal_subgroupOf
   have zO : card z5 = 3 :=
     (card_congr (subgroupOfEquivOfLe zS).toEquiv).trans zQ
   let A0 := z2 ⧸ z5
   have zc : card A0 = 27 := by
     have hm := z5.card_mul_index
     rw [index_eq_card, zO, zC] at hm
     exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hm
   let πA := mk' z5
   have zd : ∀ u v : A0, u * v = v * u := by
     intro u v
     obtain ⟨a, rfl⟩ := M6 z5 u
     obtain ⟨b, rfl⟩ := M6 z5 v
     have hcU : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ U := zD a.1 a.2 b.1 b.2
     have z04 : a * b * a⁻¹ * b⁻¹ ∈ z5 := hcU
     have h1 : πA (a * b * a⁻¹ * b⁻¹) = 1 := (eq_one_iff _).mpr z04
     simp only [map_mul, map_inv] at h1
     exact M2.mp (mul_inv_eq_one.mp h1)
   let _ : CommGroup A0 := { (inferInstance : Group A0) with mul_comm := zd }
   let z7 : z2 →* z2 := (MulAut.conjNormal (H := z2) z1c).toMonoidHom
   have z08 : ∀ u ∈ z5, z7 u ∈ z5 := by
     intro u hu
     change z1c * u.1 * z1c⁻¹ ∈ U
     exact zL.conj_mem u.1 hu z1c
   let τ0 : A0 →* A0 := map z5 z5 z7 z08
   let d0 : A0 →* A0 :=
     { toFun := fun a => a⁻¹ * τ0 a
       map_one' := by simp
       map_mul' := fun a b => by rw [map_mul, mul_inv_rev]; ac_rfl }
   let K1 : Subgroup A0 := d0.ker
   let z9 : A0 →* A0 := d0.comp d0
   let K2 : Subgroup A0 := z9.ker
   let z4 : Subgroup z2 := K1.comap πA
   let zb : z4 →* U :=
     { toFun := fun a => ⟨a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹), by
         have ha : d0 (πA a.1) = 1 := a.2
         change (πA a.1)⁻¹ * πA (z7 a.1) = 1 at ha
         rw [← map_inv, ← map_mul] at ha
         exact (eq_one_iff ((a.1)⁻¹ * z7 a.1)).mp ha⟩
       map_one' := ext (by simp)
       map_mul' := fun a b => ext (by
         have hbU : b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹) ∈ U := by
           have hb : d0 (πA b.1) = 1 := b.2
           change (πA b.1)⁻¹ * πA (z7 b.1) = 1 at hb
           rw [← map_inv, ← map_mul] at hb
           exact (eq_one_iff ((b.1)⁻¹ * z7 b.1)).mp hb
         have zX : a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹) ∈ U := by
           have ha : d0 (πA a.1) = 1 := a.2
           change (πA a.1)⁻¹ * πA (z7 a.1) = 1 at ha
           rw [← map_inv, ← map_mul] at ha
           exact (eq_one_iff ((a.1)⁻¹ * z7 a.1)).mp ha
         have hca := mem_center_iff.mp (zT zX) b.1.1⁻¹
         change (a.1.1 * b.1.1)⁻¹ * (z1c * (a.1.1 * b.1.1) * z1c⁻¹) =
           (a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹)) * (b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹))
         calc (a.1.1 * b.1.1)⁻¹ * (z1c * (a.1.1 * b.1.1) * z1c⁻¹)
             = b.1.1⁻¹ * (a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹)) * (b.1.1 * (b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹))) := by group
           _ = (b.1.1⁻¹ * (a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹))) * b.1.1 * (b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹)) := by group
           _ = ((a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹)) * b.1.1⁻¹) * b.1.1 * (b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹)) := by rw [hca]
           _ = (a.1.1⁻¹ * (z1c * a.1.1 * z1c⁻¹)) * (b.1.1⁻¹ * (z1c * b.1.1 * z1c⁻¹)) := by group) }
   have z0g : card zb.ker ≤ 3 := by
     let za : zb.ker → (z2 ⊓ z0 : Subgroup z3) := fun a =>
       ⟨a.1.1.1, a.1.1.2, by
         change a.1.1.1 ∈ centralizer ({z1c} : Set z3)
         rw [mem_centralizer_singleton_iff]
         have h1 : a.1.1.1⁻¹ * (z1c * a.1.1.1 * z1c⁻¹) = 1 := congrArg val a.2
         have h2 : z1c * a.1.1.1 * z1c⁻¹ = a.1.1.1 := (inv_mul_eq_one.mp h1).symm
         exact (M2.mp h2).symm⟩
     have z0q : Function.Injective za := fun a b h => by
       have z0K : (za a).1 = (za b).1 := congrArg val h
       exact ext (ext (ext z0K))
     exact (card_le_card_of_injective za z0q).trans (by rw [z0r, zQ])
   have zK : card z4 ≤ 9 := by
     have hm := zb.ker.card_mul_index
     rw [index_ker] at hm
     have hr : card zb.range ≤ 3 :=
       (card_le_of_le (le_top : zb.range ≤ ⊤)).trans (by rw [card_top, zQ])
     nlinarith
   have zP : z5 ≤ z4 := by
     intro u hu
     change d0 (πA u) = 1
     have hu1 : πA u = 1 := (eq_one_iff u).mpr hu
     rw [hu1, map_one]
   have zh : card K1 ≤ 3 := by
     let z6 : Subgroup z4 := z5.subgroupOf z4
     have zN : card z6 = 3 :=
       (card_congr (subgroupOfEquivOfLe zP).toEquiv).trans zO
     let ψ1 : z4 →* K1 :=
       { toFun := fun a => ⟨πA a.1, a.2⟩
         map_one' := ext (map_one πA)
         map_mul' := fun a b => ext (map_mul πA a.1 b.1) }
     have hψ1_surj : Function.Surjective ψ1 := by
       intro k1
       obtain ⟨a, ha⟩ := M6 z5 k1.1
       refine ⟨⟨a, ?_⟩, ext ha⟩
       change d0 (πA a) = 1
       rw [ha]; exact k1.2
     have hψ1_ker : ψ1.ker = z6 := by
       ext a; rw [MonoidHom.mem_ker]
       change mk (πA a.1) _ = 1 ↔ a.1 ∈ z5
       rw [ext_iff]; exact eq_one_iff a.1
     have hm := ψ1.ker.card_mul_index
     rw [index_ker, MonoidHom.range_eq_top.mpr hψ1_surj, card_top,
       hψ1_ker, zN] at hm
     nlinarith
   have zi : card K2 ≤ 9 := by
     let z8 : K2 →* A0 := d0.comp K2.subtype
     have hk : card z8.ker ≤ card K1 := by
       let za : z8.ker → K1 := fun u => ⟨u.1.1, u.2⟩
       exact card_le_card_of_injective za (fun a b h => by
         have z0K : (za a).1 = (za b).1 := congrArg val h
         exact ext (ext z0K))
     have hr : z8.range ≤ K1 := by rintro _ ⟨u, rfl⟩; exact u.2
     have hm := z8.ker.card_mul_index
     rw [index_ker] at hm
     have hle := Nat.mul_le_mul hk (card_le_of_le hr)
     nlinarith
   have zj : K2 ≠ ⊤ := by
     intro z0C
     rw [z0C, card_top, zc] at zi
     omega
   obtain ⟨gA, hgA⟩ : ∃ gA : A0, gA ∉ K2 := by
     by_contra! zY
     exact zj (eq_top_iff.mpr fun a _ => zY a)
   obtain ⟨g0, rfl⟩ := M6 z5 gA
   let g : z3 := g0.1
   have z0k : g ∈ z2 := g0.2
   let z : z3 := g⁻¹ * (z1c * g * z1c⁻¹)
   have z15 : z ∈ z2 := z2.mul_mem (z2.inv_mem z0k) (zB.conj_mem g z0k z1c)
   let s : z3 := z⁻¹ * (z1c * z * z1c⁻¹)
   have z0x : s ∈ z2 := z2.mul_mem (z2.inv_mem z15) (zB.conj_mem z z15 z1c)
   let u1 : z3 := s⁻¹ * (z1c * s * z1c⁻¹)
   have z0z : s ∉ U := by
     intro hsU
     apply hgA
     change d0 (d0 (πA g0)) = 1
     have hdz : d0 (πA g0) = πA ⟨z, z15⟩ := by
       change (πA g0)⁻¹ * πA (z7 g0) = πA ⟨z, z15⟩
       rw [← map_inv, ← map_mul]; rfl
     have hds : d0 (πA ⟨z, z15⟩) = πA ⟨s, z0x⟩ := by
       change (πA ⟨z, z15⟩)⁻¹ * πA (z7 ⟨z, z15⟩) = πA ⟨s, z0x⟩
       rw [← map_inv, ← map_mul]; rfl
     rw [hdz, hds]
     exact (eq_one_iff (⟨s, z0x⟩ : z2)).mpr hsU
   have z0G : u1 ∈ U := by
     have hτ0_3 : ∀ a : A0, τ0 (τ0 (τ0 a)) = a := by
       intro a
       obtain ⟨b, rfl⟩ := M6 z5 a
       apply congrArg πA
       apply ext
       change z1c * (z1c * (z1c * b.1 * z1c⁻¹) * z1c⁻¹) * z1c⁻¹ = b.1
       have hc := mem_center_iff.mp z0X b.1
       calc z1c * (z1c * (z1c * b.1 * z1c⁻¹) * z1c⁻¹) * z1c⁻¹
           = z1c ^ 3 * b.1 * (z1c ^ 3)⁻¹ := by simp only [pow_succ, pow_zero, one_mul]; group
         _ = b.1 * z1c ^ 3 * (z1c ^ 3)⁻¹ := by rw [← hc]
         _ = b.1 := by group
     have zV : ∀ a : A0, a ^ 3 = 1 := by
       intro a
       obtain ⟨b, rfl⟩ := M6 z5 a
       rw [← map_pow]
       exact (eq_one_iff _).mpr (zE b.1 b.2)
     have z0a : d0 (d0 (d0 (πA g0))) = 1 := by
       have hd2 : ∀ a : A0, d0 (d0 a) = a * (τ0 a)⁻¹ ^ 2 * τ0 (τ0 a) := by
         intro a
         change (a⁻¹ * τ0 a)⁻¹ * τ0 (a⁻¹ * τ0 a) = _
         rw [map_mul, map_inv, mul_inv_rev, inv_inv, pow_two]
         ac_rfl
       have hd3 : d0 (d0 (d0 (πA g0))) =
           (πA g0)⁻¹ * (τ0 (πA g0)) ^ 3 * (τ0 (τ0 (πA g0)))⁻¹ ^ 3 * τ0 (τ0 (τ0 (πA g0))) := by
         rw [hd2 (πA g0)]
         change (πA g0 * (τ0 (πA g0))⁻¹ ^ 2 * τ0 (τ0 (πA g0)))⁻¹ *
           τ0 (πA g0 * (τ0 (πA g0))⁻¹ ^ 2 * τ0 (τ0 (πA g0))) = _
         simp only [map_mul, map_inv, mul_inv_rev, inv_inv, pow_succ, pow_zero, one_mul]
         ac_rfl
       rw [hd3, hτ0_3 (πA g0), zV (τ0 (πA g0)), zV (τ0 (τ0 (πA g0)))⁻¹, mul_one, mul_one,
         inv_mul_cancel]
     have z0F : u1 ∈ z2 := z2.mul_mem (z2.inv_mem z0x) (zB.conj_mem s z0x z1c)
     have hdz : d0 (πA g0) = πA ⟨z, z15⟩ := by
       change (πA g0)⁻¹ * πA (z7 g0) = πA ⟨z, z15⟩; rw [← map_inv, ← map_mul]; rfl
     have hds : d0 (πA ⟨z, z15⟩) = πA ⟨s, z0x⟩ := by
       change (πA ⟨z, z15⟩)⁻¹ * πA (z7 ⟨z, z15⟩) = πA ⟨s, z0x⟩; rw [← map_inv, ← map_mul]; rfl
     have z0e : d0 (πA ⟨s, z0x⟩) = πA ⟨u1, z0F⟩ := by
       change (πA ⟨s, z0x⟩)⁻¹ * πA (z7 ⟨s, z0x⟩) = πA ⟨u1, z0F⟩; rw [← map_inv, ← map_mul]; rfl
     rw [hdz, hds, z0e] at z0a
     exact (eq_one_iff (⟨u1, z0F⟩ : z2)).mp z0a
   have z0J : u1 ≠ 1 := by
     intro z0E
     apply z0z
     rw [← z0r]
     refine ⟨z0x, ?_⟩
     change s ∈ centralizer ({z1c} : Set z3)
     rw [mem_centralizer_singleton_iff]
     have h1 : z1c * s * z1c⁻¹ = s := (inv_mul_eq_one.mp z0E).symm
     exact (M2.mp h1).symm
   have hxg : z1c * g * z1c⁻¹ = g * z := by dsimp [z]; group
   have hxz : z1c * z * z1c⁻¹ = z * s := by dsimp [s]; group
   have hxs : z1c * s * z1c⁻¹ = s * u1 := by dsimp [u1]; group
   have z0H : u1 ∈ center z3 := zT z0G
   have z0l : g * s * g⁻¹ * s⁻¹ ∈ center z3 :=
     zT (zD g z0k s z0x)
   have z19 : z * s * z⁻¹ * s⁻¹ ∈ center z3 :=
     zT (zD z z15 s z0x)
   have z1b : z * s = s * z := by
     have z0h : z1c * (g * s * g⁻¹ * s⁻¹) * z1c⁻¹ = g * s * g⁻¹ * s⁻¹ :=
       M2.mpr (mem_center_iff.mp z0l z1c)
     have z07 : z1c * (g * s * g⁻¹ * s⁻¹) * z1c⁻¹ = (g * z) * (s * u1) * (g * z)⁻¹ * (s * u1)⁻¹ := by
       calc z1c * (g * s * g⁻¹ * s⁻¹) * z1c⁻¹
           = (z1c * g * z1c⁻¹) * (z1c * s * z1c⁻¹) * (z1c * g * z1c⁻¹)⁻¹ * (z1c * s * z1c⁻¹)⁻¹ := by group
         _ = (g * z) * (s * u1) * (g * z)⁻¹ * (s * u1)⁻¹ := by rw [hxg, hxs]
     have z0I : Commute (g * z)⁻¹ u1 := mem_center_iff.mp z0H (g * z)⁻¹
     have z0A : (g * z) * (s * u1) * (g * z)⁻¹ * (s * u1)⁻¹ = g * (z * s * z⁻¹ * s⁻¹ * s) * g⁻¹ * s⁻¹ := by
       calc (g * z) * (s * u1) * (g * z)⁻¹ * (s * u1)⁻¹
           = g * z * s * (u1 * (g * z)⁻¹) * u1⁻¹ * s⁻¹ := by group
         _ = g * z * s * ((g * z)⁻¹ * u1) * u1⁻¹ * s⁻¹ := by rw [z0I.eq]
         _ = g * (z * s * z⁻¹ * s⁻¹ * s) * g⁻¹ * s⁻¹ := by group
     have z1a : Commute g (z * s * z⁻¹ * s⁻¹) := mem_center_iff.mp z19 g
     have z0B : g * (z * s * z⁻¹ * s⁻¹ * s) * g⁻¹ * s⁻¹ = (z * s * z⁻¹ * s⁻¹) * (g * s * g⁻¹ * s⁻¹) := by
       calc g * (z * s * z⁻¹ * s⁻¹ * s) * g⁻¹ * s⁻¹
           = (g * (z * s * z⁻¹ * s⁻¹)) * s * g⁻¹ * s⁻¹ := by group
         _ = ((z * s * z⁻¹ * s⁻¹) * g) * s * g⁻¹ * s⁻¹ := by rw [z1a.eq]
         _ = (z * s * z⁻¹ * s⁻¹) * (g * s * g⁻¹ * s⁻¹) := by group
     rw [z07, z0A, z0B] at z0h
     have z17 : z * s * z⁻¹ * s⁻¹ = 1 :=
       mul_right_cancel (b := g * s * g⁻¹ * s⁻¹) (by simpa using z0h)
     exact M2.mp (mul_inv_eq_one.mp z17)
   have hs3 : s ^ 3 = 1 := by
     have z14 : z ^ 3 ∈ center z3 := zT (zE z z15)
     have z0h : z1c * z ^ 3 * z1c⁻¹ = z ^ 3 :=
       M2.mpr (mem_center_iff.mp z14 z1c)
     have z07 : z1c * z ^ 3 * z1c⁻¹ = (z * s) ^ 3 := by rw [← conj_pow, hxz]
     have z06 : Commute z s := z1b
     rw [z07, z06.mul_pow] at z0h
     exact mul_left_cancel (a := z ^ 3) (by simpa using z0h)
   have hz3 : z ^ 3 = 1 := by
     have z0i : g ^ 3 ∈ center z3 := zT (zE g z0k)
     have z0h : z1c * g ^ 3 * z1c⁻¹ = g ^ 3 :=
       M2.mpr (mem_center_iff.mp z0i z1c)
     have z07 : z1c * g ^ 3 * z1c⁻¹ = (g * z) ^ 3 := by rw [← conj_pow, hxg]
     let w : z3 := z * g * z⁻¹ * g⁻¹
     have hwU : w ∈ U := zD z z15 g z0k
     have hwZ : w ∈ center z3 := zT hwU
     have hw3 : w ^ 3 = 1 := zR w hwU
     have hzg : z * g = w * g * z := by dsimp [w]; group
     have z0O : ∀ p : z3, p * w = w * p := fun p => mem_center_iff.mp hwZ p
     have z12 : z ^ 2 * g = w ^ 2 * g * z ^ 2 := by
       calc z ^ 2 * g = z * (z * g) := by rw [pow_two]; group
         _ = z * (w * g * z) := by rw [hzg]
         _ = (z * w) * (g * z) := by group
         _ = w * (z * g) * z := by rw [z0O z]; group
         _ = w * (w * g * z) * z := by rw [hzg]
         _ = w ^ 2 * g * z ^ 2 := by simp only [pow_two]; group
     have z0p : (g * z) ^ 3 = g ^ 3 * z ^ 3 := by
       have z0o : (g * z) ^ 2 = w * g ^ 2 * z ^ 2 := by
         calc (g * z) ^ 2 = g * (z * g) * z := by rw [pow_two]; group
           _ = g * (w * g * z) * z := by rw [hzg]
           _ = (g * w) * g * z ^ 2 := by simp only [pow_two]; group
           _ = w * g ^ 2 * z ^ 2 := by rw [z0O g]; simp only [pow_two]; group
       have hcw : Commute w g := (mem_center_iff.mp hwZ g).symm
       have z0n : g ^ 2 * w ^ 2 = w ^ 2 * g ^ 2 := (hcw.pow_pow 2 2).symm
       calc (g * z) ^ 3 = (g * z) ^ 2 * (g * z) := by rw [pow_succ, pow_two]
         _ = w * g ^ 2 * (z ^ 2 * g) * z := by rw [z0o]; group
         _ = w * (g ^ 2 * w ^ 2) * g * z ^ 3 := by rw [z12]; simp only [pow_succ]; group
         _ = w ^ 3 * g ^ 3 * z ^ 3 := by rw [z0n]; simp only [pow_succ]; group
         _ = g ^ 3 * z ^ 3 := by rw [hw3, one_mul]
     rw [z07, z0p] at z0h
     exact mul_left_cancel (a := g ^ 3) (by simpa using z0h)
   have z0S : z1c ^ 3 * g * (z1c ^ 3)⁻¹ = g :=
     M2.mpr (mem_center_iff.mp z0X g).symm
   have z0Q : z1c ^ 2 * g * (z1c ^ 2)⁻¹ = g * z ^ 2 * s := by
     calc z1c ^ 2 * g * (z1c ^ 2)⁻¹
         = z1c * (z1c * g * z1c⁻¹) * z1c⁻¹ := by rw [pow_two]; group
       _ = z1c * (g * z) * z1c⁻¹ := by rw [hxg]
       _ = (z1c * g * z1c⁻¹) * (z1c * z * z1c⁻¹) := by group
       _ = (g * z) * (z * s) := by rw [hxg, hxz]
       _ = g * z ^ 2 * s := by rw [pow_two]; group
   have z0T : z1c ^ 3 * g * (z1c ^ 3)⁻¹ = g * u1 := by
     have z18 : (z * s) ^ 2 = z ^ 2 * s ^ 2 := (show Commute z s from z1b).mul_pow 2
     calc z1c ^ 3 * g * (z1c ^ 3)⁻¹
         = z1c * (z1c ^ 2 * g * (z1c ^ 2)⁻¹) * z1c⁻¹ := by rw [pow_succ']; group
       _ = z1c * (g * z ^ 2 * s) * z1c⁻¹ := by rw [z0Q]
       _ = (z1c * g * z1c⁻¹) * (z1c * z ^ 2 * z1c⁻¹) * (z1c * s * z1c⁻¹) := by group
       _ = (z1c * g * z1c⁻¹) * (z1c * z * z1c⁻¹) ^ 2 * (z1c * s * z1c⁻¹) := by rw [← conj_pow]
       _ = (g * z) * (z * s) ^ 2 * (s * u1) := by rw [hxg, hxz, hxs]
       _ = (g * z) * (z ^ 2 * s ^ 2) * (s * u1) := by rw [z18]
       _ = g * (z * z ^ 2) * (s ^ 2 * s) * u1 := by group
       _ = g * z ^ 3 * s ^ 3 * u1 := by simp only [pow_succ]; group
       _ = g * u1 := by rw [hz3, hs3, mul_one, mul_one]
   have z0m : g = g * u1 := z0S.symm.trans z0T
   exact z0J (mul_left_cancel (a := g) (by simpa using z0m.symm))
 have zv : card P0 = 27 := by
   have hm := (q26 P0).card_mul_index
   rw [index_eq_card, zA, hΦ_bot, card_bot, one_mul] at hm
   exact hm.symm
 have zJ : card P = 81 := by
   have hm := P0.card_mul_index
   rw [zv, zz] at hm
   exact hm.symm
 have zx : IsMulCommutative P0 := by
   refine ⟨⟨fun a b => ?_⟩⟩
   have hc : a * b * a⁻¹ * b⁻¹ ∈ q26 P0 := Subgroup.subset_closure (Or.inl ⟨a, b, rfl⟩)
   rw [hΦ_bot, mem_bot] at hc
   exact M2.mp (mul_inv_eq_one.mp hc)
 have zy : ∀ a : P0, a ^ 3 = 1 := by
   intro a
   have hc : a ^ 3 ∈ q26 P0 := Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
   rwa [hΦ_bot, mem_bot] at hc
 exact ⟨zJ, zx, zv, zy, z0R⟩
end SylowThreeH4
end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
namespace OMA.N4
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
open scoped IsMulCommutative
def q00:Prop :=
 ∀{H:Type} [Group H] [Fintype H] [Group.IsSolvable H],
  (∀ p:ℕ,p.Prime → p∣card H → p=2∨p=3) →
  (∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥) →
  ∀(Q:Subgroup H) [Q.Normal],IsPGroup 3 Q →
  (∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥) →
  ∀{u:H},u≠1 → u^9=1 →
   card (centralizer ({u}:Set H)) ≤ 9 → u∉Q →
   ∃ ρ:(H⧸Q) →* MulAut (Q⧸q26 Q),
    Function.Injective ρ∧card (Q⧸q26 Q)∈({3,9,27}:Set ℕ)
def q03:Prop :=
 ∀{L V:Type} [Group L] [Fintype L] [Group.IsSolvable L] [CommGroup V] [Fintype V],
  (∀ v:V,v^3=1) → card V∈({3,9,27}:Set ℕ) →
  (∀ p:ℕ,p.Prime → p∣card L → p=2∨p=3) →
  (∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥) →
  GeneratorConjugacy L → 3∣card L →
  ∀(ρ:L →* MulAut V),Function.Injective ρ →
   card V=27∧24∣card L∧¬ 9∣card L∧q04 L
lemma q23 (action:q00)
   (linear:q03) {H:Type} [Group H] [Fintype H] [Group.IsSolvable H]
   (zc:∀ p:ℕ,p.Prime → p∣card H → p=2∨p=3)
   (z4:∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥)
   (ze:GeneratorConjugacy H) (Q:Subgroup H) [Q.Normal] (hQ:IsPGroup 3 Q)
   (z3:∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥)
   {u:H} (zg:u^9=1) (hC:card (centralizer ({u}:Set H)) ≤ 9)
   (zh:u∉Q) :
   card (Q⧸q26 Q)=27∧24∣card (H⧸Q)∧¬ 9∣card (H⧸Q) ∧
     648∣card H∧q04 H:=by
 classical
 let _:Fintype (H⧸Q):=Fintype.ofFinite _;let _:Fintype (Q⧸q26 Q):=Fintype.ofFinite _;let f:=mk' Q
 have zf:u≠1:=by intro he;exact zh (he ▸ Q.one_mem)
 obtain ⟨ρ,hρ,hv⟩:=action zc z4 Q hQ z3 zf zg hC zh;have z8:f u≠1:=fun he=>zh ((eq_one_iff u).mp he)
 have z9:(f u)^(3^2)=1:=by rw [← map_pow];exact congrArg f zg |>.trans (map_one f)
 have z7:3∣card (H⧸Q):=by
   obtain ⟨k,_,hk⟩:=(Nat.dvd_prime_pow prime_three).mp (M3 z9)
   have za:k≠0:=by
     intro zi
     exact z8 (orderOf_eq_one_iff.mp (by simpa [zi] using hk))
   exact (show 3 ∣ orderOf (f u) by rw [hk]; exact dvd_pow_self 3 za).trans
     (orderOf_dvd_natCard (f u))
 have zd:∀ p:ℕ,p.Prime → p∣card (H⧸Q) → p=2∨p=3 :=
   fun p hp hd=>zc p hp (hd.trans (Subgroup.card_quotient_dvd_card Q))
 obtain ⟨z6,z0,zb,shape⟩:=linear q2c hv zd z3
   (generatorConjugacy_quotient ze Q) z7 ρ hρ
 have z1:27∣card Q:=z6 ▸ (q26 Q).card_quotient_dvd_card
 have z2:648∣card H:=by
   rw [← Q.card_mul_index,index_eq_card];exact Nat.mul_dvd_mul z1 z0
 refine ⟨z6,z0,zb,z2, ?_⟩
 apply q2j f (M6 Q) _ shape
 intro a ha;have z5:a∈Q:=(eq_one_iff a).mp ha;obtain ⟨k,hk⟩:=hQ.exists_pow_pow_eq_one (⟨a,z5⟩:Q)
 exact ⟨3^k,(by decide:Coprime 2 3).pow_right k,congrArg val hk⟩
lemma q24 (action:q00)
  (linear:q03):q02:=by
 intro H _ _ _ z3 z1 z4 Q z2 hQ z0 u hu hC z7
 let _:Q.Normal:=z2;have z5:u^3=1:=hu ▸ M4 u
 have z6:u^9=1:=by rw [show 9=3*3 by decide,pow_mul,z5,one_pow]
 exact (q23 action linear z3 z1 z4 Q hQ z0 z6 hC.le z7).2.2.2.2
lemma q1Z (action:q00)
  (linear:q03):OMA.N3.Open1 :=
 q20 (q24 action linear)
end OMA.N4
namespace OMA.N5
open scoped commutatorElement
lemma q1k {H:Type*} [Group H] [Finite H]
  (z1:∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥)
  (M:Subgroup H) [M.Normal] [Group.IsNilpotent M]:IsPGroup 3 M:=by
 classical
 apply (isPGroup_iff_primeFactors_card_subset (by decide:3≠0)).mpr
 intro p hp;obtain ⟨z8,z6,_⟩:=mem_primeFactors.mp hp
 suffices he:p=3 by simp [he,prime_three]
 by_contra z7
 let _:Fact p.Prime:=⟨z8⟩;let P:Sylow p M:=default;let _:=P.characteristic_of_normal inferInstance;let B:=(P:Subgroup M).map M.subtype;have z2:card B=card P:=card_map_of_injective M.subtype_injective;obtain ⟨n,hn⟩:=P.isPGroup'.exists_card_eq
 have z5:¬ 3∣card B:=by
  rw [z2,hn];intro hd;have z0:=prime_three.dvd_of_dvd_pow hd;exact z7 ((Nat.prime_dvd_prime_iff_eq prime_three z8).mp z0).symm
 have z3:=z1 B inferInstance z5
 have z4:card P=1:=by rw [← z2,z3];simp
 exact z8.not_dvd_one (z4 ▸ P.dvd_card_of_dvd_card z6)
lemma centralizer_le_of_nilpotent_normal_le {H:Type*} [Group H] [Group.IsSolvable H]
  (Q:Subgroup H) [Q.Normal]
  (z5:∀ M:Subgroup H,M.Normal → Group.IsNilpotent M → M ≤ Q) :
  centralizer (Q:Set H) ≤ Q:=by
 let C:=centralizer (Q:Set H)
 let D (n:ℕ):=(derivedSeries C n).map C.subtype
 have z0 (n:ℕ) (hn:D (n+1) ≤ Q):D n ≤ Q:=by
  have z3 : ⁅D n,D n⁆ ≤ Q:=by
   simpa only [D,derivedSeries_succ,map_commutator] using hn
  have z4:(Abelianization.of (G:=D n)).ker ≤ center (D n):=by
   rw [Abelianization.ker_of];intro a ha;have z1:(a:H) ∈ ⁅D n,D n⁆ := (D n).map_subtype_commutator ▸ ⟨a,ha,rfl⟩;apply mem_center_iff.mpr;intro b;have hb:(b:H)∈C:=map_subtype_le _ b.property;exact ext ((mem_centralizer_iff.mp hb (a:H) (z3 z1)).symm)
  exact z5 (D n) inferInstance (Subgroup.isNilpotent_of_ker_le_center _ z4)
 obtain ⟨n,hn⟩:=Group.IsSolvable.solvable (G:=C)
 have z2:D n ≤ Q:=by simp [D,hn]
 suffices h:∀ m,D m ≤ Q → C ≤ Q from h n z2
 intro m
 induction m with
 | zero=>simp [D,derivedSeries_zero, ← MonoidHom.range_eq_map]
 | succ m ih=>exact fun h=>ih (z0 m h)
lemma q0p {H:Type*} [Group H] [Finite H] [Group.IsSolvable H]
  (z2:∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥)
  (Q:Subgroup H) [Q.Normal]
  (z1:∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥) :
  centralizer (Q:Set H) ≤ Q:=by
 apply centralizer_le_of_nilpotent_normal_le Q
 intro M z0 z4;let f:=mk' Q
 have he:=z1 (M.map f) (z0.map f (M6 Q))
  ((q1k z2 M).map f)
 intro m hm
 apply (eq_one_iff m).mp
 have z3:f m∈M.map f:=⟨m,hm,rfl⟩;rw [he] at z3;exact z3
end OMA.N5
namespace OMA.N5
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q27 {Q:Type*} [Group Q] [Finite Q] (hQ:IsPGroup 3 Q)
   (M:Subgroup Q) (hM:IsCoatom M):q26 Q ≤ M:=by
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩;let _:Group.IsNilpotent Q:=hQ.isNilpotent
 let _:M.Normal:=Subgroup.NormalizerCondition.normal_of_coatom M
   Group.normalizerCondition_of_isNilpotent hM
 let f:=mk' M
 let _:Nontrivial (Q⧸M):=QuotientGroup.nontrivial_iff.mpr hM.1
 obtain ⟨N,_,_,z1,z2,z3⟩:=q0Q
   (hQ.to_quotient M) (K:=⊤) inferInstance top_ne_bot
 have hN:N≠⊤:=by
   intro he;rw [he] at z1;have hp:0 < card (⊤:Subgroup (Q⧸M)):=card_pos;omega
 have z0:N.comap f=M:=by
   have z4:M ≤ N.comap f:=by
     intro m hm;change f m∈N;rw [show f m=1 from (eq_one_iff m).mpr hm];exact N.one_mem
   symm
   apply z4.eq_of_not_lt
   intro z5;have ht:=hM.2 _ z5;apply hN;apply top_unique;intro z _;obtain ⟨q,rfl⟩:=M6 M z;change q∈N.comap f;rw [ht]
   trivial
 rw [← z0,q26,closure_le]
 rintro x (⟨a,b,rfl⟩ | ⟨a,rfl⟩)
 · change f (a*b*a⁻¹*b⁻¹)∈N
   simpa only [map_mul,map_inv] using z2 (f a) (f b) (mem_top _)
 · change f (a^3)∈N
   simpa only [map_pow] using z3 (f a) (mem_top _)
lemma q1e {Q:Type*} [Group Q] [Finite Q]
   (hQ:IsPGroup 3 Q) (α:MulAut Q) (hα:∀ q,α (α q)=q)
   (z5:∀ q:Q,q⁻¹*α q∈q26 Q):α=1:=by
 classical
 let F:=α.toMonoidHom.eqLocus (MonoidHom.id Q)
 have hF:F=⊤:=by
   obtain z4 | ⟨M,z2,z0⟩:=eq_top_or_exists_le_coatom F
   · exact z4
   exfalso;apply z2.1;apply top_unique;intro q _;let k:=q⁻¹*α q;have hk:k∈M:=q27 hQ M z2 (z5 q)
   have hαk:α k=k⁻¹:=by simp [k,hα]
   obtain ⟨r,hr⟩:=hQ.exists_pow_pow_eq_one k
   obtain ⟨n,hn⟩:=(show Odd (3^r) from (by decide:Odd 3).pow)
   have hs:k^(n+1)*k^(n+1)=k:=by
     rw [← pow_add,show n+1+(n+1)=3^r+1 by omega,pow_succ,hr,one_mul]
   have z1:q*k^(n+1)∈F:=by
     change α (q*k^(n+1))=q*k^(n+1)
     rw [map_mul,map_pow,hαk,inv_pow,show α q=q*k by simp [k],mul_assoc]
     congr 1
     exact M2.mpr hs.symm
   have z3:=M.mul_mem (z0 z1) (M.inv_mem (M.pow_mem hk (n+1)))
   simpa only [mul_inv_cancel_right] using z3
 ext q
 have hq:q∈F:=hF ▸ mem_top q;exact hq
end OMA.N5
namespace OMA.N5
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q28 {A B:Type*} [Group A] [Group B] (f:A →* B) :
   (q26 A).map f ≤ q26 B:=by
 rw [map_le_iff_le_comap,q26,closure_le]
 rintro x (⟨a,b,rfl⟩ | ⟨a,rfl⟩)
 · exact Subgroup.subset_closure (Or.inl ⟨f a,f b,by simp⟩)
 · exact Subgroup.subset_closure (Or.inr ⟨f a,by simp⟩)
def quotientPhiThreeEquiv {A B:Type*} [Group A] [Group B] (e:A ≃* B) :
  (A⧸q26 A) ≃* (B⧸q26 B) :=
 QuotientGroup.congr _ _ e (le_antisymm (q28 e.toMonoidHom) (by
  intro b hb
  refine ⟨e.symm b,q28 e.symm.toMonoidHom ⟨b,hb,rfl⟩,e.apply_symm_apply b⟩))
lemma q0a {H:Type*} [Group H] [Finite H]
  (Q:Subgroup H) [Q.Normal] (hQ:IsPGroup 3 Q)
  {u:H} (z4:u≠1) (z5:u^9=1)
  (hC:card (centralizer ({u}:Set H)) ≤ 9) :
  card (Q⧸q26 Q) ≤ 27:=by
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩
 have hU:IsPGroup 3 (zpowers u):=IsPGroup.of_card_dvd_pow (n:=2)
  (card_zpowers u ▸ M3 z5)
 obtain ⟨P,z2⟩:=hU.exists_le_sylow
 have z1:=hQ.le_sylow_of_normal P;let uP:P:=⟨u,z2 (mem_zpowers u)⟩;have z3:uP≠1:=fun he=>z4 (congrArg val he);let CP:=centralizer ({uP}:Set P);let CH:=centralizer ({u}:Set H)
 let f (x:CP):CH:=⟨x.val.val,mem_centralizer_singleton_iff.mpr
  (congrArg val (mem_centralizer_singleton_iff.mp x.property))⟩
 have z6:Function.Injective f:=fun _ _ h=>ext (ext (congrArg (fun z:CH=>(z:H)) h))
 have z0:card CP ≤ 9:=(card_le_card_of_injective f z6).trans hC;let A:=Q.subgroupOf (P:Subgroup H);let e:A ≃* Q:=subgroupOfEquivOfLe z1;rw [← card_congr (quotientPhiThreeEquiv e).toEquiv];exact (q0h P.isPGroup' z3 z0 A).1
lemma q0b {H:Type*} [Group H] [Finite H]
  (Q:Subgroup H) [Q.Normal] (hQ:IsPGroup 3 Q)
  {u:H} (z6:u^9=1) (hC:card (centralizer ({u}:Set H)) ≤ 9)
  (z7:u∉Q) (ρ:(H⧸Q) →* MulAut (Q⧸q26 Q)) (hρ:Function.Injective ρ) :
  card (Q⧸q26 Q)∈({3,9,27}:Set ℕ):=by
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩
 have z5:u≠1:=fun he=>z7 (he ▸ Q.one_mem);have z1:=q0a Q hQ z5 z6 hC
 have z3:card (Q⧸q26 Q)≠1:=by
  intro z4;let _:=(card_eq_one_iff_unique.mp z4).1
  have he:ρ (mk' Q u)=ρ 1:=by ext x;exact Subsingleton.elim _ _
  exact z7 ((eq_one_iff u).mp (hρ he))
 obtain ⟨k,hk⟩:=(hQ.to_quotient (q26 Q)).exists_card_eq
 have z2:k ≤ 3:=by
  by_contra! h
  have z0:3^4 ≤ 3^k:=pow_le_pow_right (by decide) h
  omega
 interval_cases k <;> simp_all
end OMA.N5
namespace OMA.N5
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
open scoped IsMulCommutative
def q19 {H:Type*} [Group H] (Q:Subgroup H) [Q.Normal] :
  H →* MulAut (Q⧸q26 Q) where
 toFun g:=quotientPhiThreeEquiv (MulAut.conjNormal (H:=Q) g)
 map_one':=by
  ext x;obtain ⟨q,rfl⟩:=M6 (q26 Q) x;change mk' _ (MulAut.conjNormal (H:=Q) 1 q)=mk' _ q;rw [map_one];rfl
 map_mul' a b:=by
  ext x;obtain ⟨q,rfl⟩:=M6 (q26 Q) x
  change mk' _ (MulAut.conjNormal (H:=Q) (a*b) q) =
   mk' _ (MulAut.conjNormal (H:=Q) a (MulAut.conjNormal (H:=Q) b q))
  rw [map_mul];rfl
lemma q1s {H:Type*} [Group H] (Q:Subgroup H) [Q.Normal] :
  Q ≤ (q19 Q).ker:=by
 intro a ha
 refine DFunLike.ext _ _ fun x => ?_
 obtain ⟨q,rfl⟩:=M6 (q26 Q) x;let π:=mk' (q26 Q);let b:Q:=⟨a,ha⟩;change π (b*q*b⁻¹)=π q;simp [map_mul]
lemma q0X {H:Type*} [Group H] [Finite H] [Group.IsSolvable H]
   (z9:∀ p:ℕ,p.Prime → p∣card H → p=2∨p=3)
   (z2:∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥)
   (Q:Subgroup H) [Q.Normal] (hQ:IsPGroup 3 Q)
   (z1:∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥) :
   ∃ ρ:(H⧸Q) →* MulAut (Q⧸q26 Q),Function.Injective ρ:=by
 classical
 let _:Fact (Nat.Prime 2):=⟨prime_two⟩;let f:=mk' Q;let A:=q19 Q;let K:=A.ker
 have z7:¬ 2∣card K:=by
   intro hd;obtain ⟨k,hk⟩:=exists_prime_orderOf_dvd_card' 2 hd;let t:H:=k.val;have za:t^2=1:=congrArg val (hk ▸ M4 k);let α:=MulAut.conjNormal (H:=Q) t
   have hα:∀ q,α (α q)=q:=by
     intro q;change (MulAut.conjNormal (H:=Q) t*MulAut.conjNormal (H:=Q) t) q=q;rw [← map_mul, ← pow_two,za,map_one];rfl
   have zc:∀ q:Q,q⁻¹*α q∈q26 Q:=by
     intro q;apply (eq_one_iff _).mp
     have hv:=DFunLike.congr_fun (show A t=1 from k.property)
       (mk' (q26 Q) q)
     change mk' _ (α q)=mk' _ q at hv
     change mk' (q26 Q) (q⁻¹*α q)=1;rw [map_mul,map_inv,hv,inv_mul_cancel]
   have hα1:=q1e hQ α hα zc
   have z3:t∈centralizer (Q:Set H):=by
     refine mem_centralizer_iff.mpr fun q hq => ?_
     have he:=congrArg (fun v:Q=>(v:H))
       (DFunLike.congr_fun hα1 (⟨q,hq⟩:Q))
     change t*q*t⁻¹=q at he
     exact (M2.mp he).symm
   have zb:=q0p z2 Q z1 z3
   obtain ⟨j,hj⟩:=hQ.exists_pow_pow_eq_one (⟨t,zb⟩:Q);have z5:k^3^j=1:=ext (congrArg (fun x:Q=>(x:H)) hj);have z4:=M3 z5;rw [hk] at z4
   exact (by decide:¬ 2∣3) (prime_two.dvd_of_dvd_pow z4)
 have z0:IsPGroup 3 K:=by
   apply (isPGroup_iff_primeFactors_card_subset (by decide:3≠0)).mpr
   intro p hp;obtain ⟨z8,hd,_⟩:=mem_primeFactors.mp hp
   rcases z9 p z8 (hd.trans K.card_subgroup_dvd_card) with rfl | rfl
   · exact (z7 hd).elim
   · simp [prime_three]
 have z6:K ≤ Q:=by
   have hb:=z1 (K.map f) (A.normal_ker.map f (M6 Q)) (z0.map f);intro a ha;have hm:f a∈K.map f:=⟨a,ha,rfl⟩;rw [hb] at hm;exact (eq_one_iff a).mp hm
 let ρ:=lift Q A (q1s Q)
 refine ⟨ρ,(injective_iff_map_eq_one ρ).mpr ?_⟩
 intro x hx;obtain ⟨a,rfl⟩:=M6 Q x;exact (eq_one_iff a).mpr (z6 (show A a=1 from hx))
lemma faithful_action_on_quotient_phiThree
  {H:Type} [Group H] [Fintype H] [Group.IsSolvable H]
  (z2:∀ p:ℕ,p.Prime → p∣card H → p=2∨p=3)
  (z1:∀ B:Subgroup H,B.Normal → ¬ 3∣card B → B=⊥)
  (Q:Subgroup H) [Q.Normal] (hQ:IsPGroup 3 Q)
  (z0:∀ B:Subgroup (H⧸Q),B.Normal → IsPGroup 3 B → B=⊥)
  {u:H} (_hu1:u≠1) (z3:u^9=1)
  (hC:card (centralizer ({u}:Set H)) ≤ 9) (z4:u∉Q) :
  ∃ ρ:(H⧸Q) →* MulAut (Q⧸q26 Q),
   Function.Injective ρ∧card (Q⧸q26 Q)∈({3,9,27}:Set ℕ):=by
 obtain ⟨ρ,hρ⟩:=q0X z2 z1 Q hQ z0
 exact ⟨ρ,hρ,q0b Q hQ z3 hC z4 ρ hρ⟩
end OMA.N5
namespace OMA.N4
lemma open1_of_linear_bound (linear:q03):OMA.N3.Open1 :=
 q1Z (@OMA.N5.faithful_action_on_quotient_phiThree) linear
end OMA.N4
namespace OMA.N6
lemma exists_mulEquiv_gl_of_card_three_pow {V:Type*} [CommGroup V] [Finite V]
   (hV:∀ v:V,v^3=1) {d:ℕ} (hc:card V=3^d) :
   Nonempty (MulAut V ≃* GL (Fin d) (ZMod 3)):=by
 classical
 let W:=Additive V
 let _:Module (ZMod 3) W:=AddCommGroup.zmodModule (fun v:W =>
   ofMul_eq_zero.mpr (hV v.toMul))
 let b:=Module.finBasis (ZMod 3) W
 have z2:card V=3^Module.finrank (ZMod 3) W:=by
   change card W=_;rw [card_congr b.equivFun.toEquiv,Nat.card_fun];simp
 have hr:Module.finrank (ZMod 3) W=d:=by
   apply Nat.pow_right_injective (by decide:2 ≤ 3)
   exact z2.symm.trans hc
 let b':=Module.finBasisOfFinrankEq (R:=ZMod 3) (M:=W) hr
 let z0 (f:MulAut V):W ≃ₗ[ZMod 3] W :=
   { (MulEquiv.toAdditive f) with map_smul':=ZMod.map_smul (MulEquiv.toAdditive f).toAddMonoidHom }
 let F:MulAut V →* (W ≃ₗ[ZMod 3] W) :=
   { toFun:=z0,map_one':=rfl,map_mul':=fun _ _=>rfl }
 have hf:Function.Bijective F:=by
   constructor
   · intro a b z1
     ext v;exact congrArg (fun e:W ≃ₗ[ZMod 3] W=>(e (Additive.ofMul v)).toMul) z1
   · intro e
     exact ⟨MulEquiv.toAdditive.symm e.toAddEquiv,by ext;rfl⟩
 exact ⟨(MulEquiv.ofBijective F hf).trans
   ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) W).symm.trans
     (Matrix.GeneralLinearGroup.toLin' b').symm)⟩
end OMA.N6
namespace OMA.N6
private abbrev F:=ZMod 3
private abbrev M:=Matrix (Fin 2) (Fin 2) F
private abbrev Tuple:=F × F × F × F
def q0A (A:M):Tuple:=(A 0 0,A 0 1,A 1 0,A 1 1)
private def oneT:Tuple:=(1,0,0,1)
def q1y:Tuple:=(-1,0,0, -1)
def q2b (x y:Tuple):Tuple :=
 (x.1*y.1+x.2.1*y.2.2.1,x.1*y.2.1+x.2.1*y.2.2.2,
  x.2.2.1*y.1+x.2.2.2*y.2.2.1,x.2.2.1*y.2.1+x.2.2.2*y.2.2.2)
def q2e (x:Tuple):=q2b x x
private def detT (x:Tuple):=x.1*x.2.2.2 - x.2.1*x.2.2.1
def q2q (x:Tuple):Prop:=q2e (q2e x)=q1y∧x.1+x.2.2.2≠0
private instance (x:Tuple):Decidable (q2q x):=inferInstanceAs (Decidable (_∧_))
def q0s (u v s:Tuple):Bool :=
 if detT s≠0∧q2b s u=q2b (q2e u) s then
  decide (q2q (q2b s v)∨q2q (q2b (q2b s v) u))
 else true
def q0u (u v:Tuple):Bool :=
 if q2b (q2e v) v=oneT∧v≠oneT∧v≠u∧v≠q2e u then
  decide (∀ s:Tuple,q0s u v s=true)
 else true
def q0t (u:Tuple):Bool :=
 if q2b (q2e u) u=oneT∧u≠oneT then
  decide (∀ v:Tuple,q0u u v=true)
 else true
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
lemma q2o :
  ∀ u:Tuple,q2b (q2e u) u=oneT → u≠oneT →
  ∀ v:Tuple,q2b (q2e v) v=oneT → v≠oneT → v≠u → v≠q2e u →
  ∀ s:Tuple,detT s≠0 → q2b s u=q2b (q2e u) s →
  q2q (q2b s v)∨q2q (q2b (q2b s v) u):=by
 have z1:∀ u:Tuple,q0t u=true:=by decide +kernel
 intro u hu z4 v hv z5 z7 z6 t ht z3
 have z2:∀ v:Tuple,q0u u v=true:=by simpa [q0t,hu,z4] using z1 u
 have z0:∀ s:Tuple,q0s u v s=true:=by
  simpa [q0u,hv,z5,z7,z6] using z2 v
 simpa [q0s,ht,z3] using z0 t
lemma q0C:Function.Injective q0A:=by
 intro A B he
 obtain ⟨z0,z1,z2,z3⟩:A 0 0=B 0 0∧A 0 1=B 0 1 ∧
   A 1 0=B 1 0∧A 1 1=B 1 1:=by simpa [q0A] using he
 ext i j
 fin_cases i <;> fin_cases j <;> assumption
lemma q0D (A B:M):q0A (A*B)=q2b (q0A A) (q0A B):=by
 simp [q0A,q2b,Matrix.mul_apply,Fin.sum_univ_two]
lemma q0F:q0A 1=oneT:=by decide
lemma q0E:q0A (-1)=q1y:=by decide
lemma q0G (A:M):q0A (A^2)=q2e (q0A A):=by
 simp only [pow_two,q0D,q2e]
lemma q0B (A:M):q0A (A^3)=q2b (q2e (q0A A)) (q0A A):=by
 rw [pow_succ,q0D,q0G]
lemma q2r {A:M} (h:q2q (q0A A)) :
   A^4 = -1∧A.trace≠0:=by
 obtain ⟨z0,z1⟩:=h
 constructor
 · apply q0C
   rw [show 4=2*2 by decide,pow_mul,q0G,q0G,q0E]
   exact z0
 · simpa [q0A,Matrix.trace,Fin.sum_univ_two] using z1
lemma q1C {L:Type*} [Group L]
  (z1:OMA.N4.GeneratorConjugacy L)
  (φ:L →* M) (hφ:Function.Injective φ) {w:L}
  (h4:(φ w)^4 = -1) (ht:(φ w).trace≠0):False:=by
 have z2:w^8=1:=hφ (by
  rw [map_pow,map_one,show 8=4*2 by decide,pow_mul,h4]
  simp)
 have z0:Coprime 5 (orderOf w) :=
  (by decide:Coprime 5 8).coprime_dvd_right (M3 z2)
 obtain ⟨g,hg⟩:=isConj_iff.mp (z1 w 5 z0)
 have he:(φ (w^5)).trace=(φ w).trace:=by
  rw [← hg,map_mul,map_mul,Matrix.trace_mul_cycle, ← map_mul,inv_mul_cancel,map_one,one_mul]
 rw [map_pow,pow_succ,h4,neg_one_mul,Matrix.trace_neg] at he
 have no:∀ z:F, -z=z → z=0:=by decide
 exact ht (no _ he)
lemma false_of_rational_gl_two {L:Type*} [Group L] [Finite L]
   (z0:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
   (z6:OMA.N4.GeneratorConjugacy L) (h3:3∣card L)
   (ρ:L →* GL (Fin 2) (ZMod 3)) (hρ:Function.Injective ρ):False:=by
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩;obtain ⟨u,hu⟩:=exists_prime_orderOf_dvd_card' 3 h3;let U:=zpowers u
 have z8:u≠1:=by intro h;simp [h] at hu
 have z9:u^3=1:=hu ▸ M4 u
 have hU:IsPGroup 3 U:=IsPGroup.of_card_dvd_pow (n:=1)
   (by rw [show card U=orderOf u from card_zpowers u,hu];simp)
 have z4:¬ U.Normal:=by
   intro hn;have hm:u∈U:=mem_zpowers u;rw [z0 U hn hU] at hm;exact z8 hm
 obtain ⟨g,hg⟩:∃ g:L,MulAut.conj g u∉U:=by
   by_contra! z1
   apply z4
   constructor
   intro x hx g;obtain ⟨i,rfl⟩:=mem_zpowers_iff.mp hx;change MulAut.conj g (u^i)∈U;rw [map_zpow];exact U.zpow_mem (z1 g) i
 let v:=MulAut.conj g u
 have z5:v∉U:=hg;have za:v≠1:=fun h=>z5 (h ▸ U.one_mem);have zd:v≠u:=fun h=>z5 (h ▸ mem_zpowers u);have zb:v≠u^2:=fun h=>z5 (h ▸ U.pow_mem (mem_zpowers u) 2)
 have zc:v^3=1:=by change (MulAut.conj g u)^3=1;rw [← map_pow,z9,map_one]
 obtain ⟨s,hs⟩:=isConj_iff.mp (z6 u 2 (by rw [hu];decide))
 have z7:s*u=u^2*s:=M2.mp hs;let φ:L →* M:=(Units.coeHom M).comp ρ;have hφ:Function.Injective φ:=Units.val_injective.comp hρ;let t (g:L):=q0A (φ g);have ht:Function.Injective t:=q0C.comp hφ
 have t1:t 1=oneT:=by simp [t,q0F]
 have tm (a b:L):t (a*b)=q2b (t a) (t b):=by simp only [t,map_mul,q0D]
 have zf (a:L):t (a^2)=q2e (t a):=by simp only [t,map_pow,q0G]
 have tc (a:L):t (a^3)=q2b (q2e (t a)) (t a):=by simp only [t,map_pow,q0B]
 have z2:detT (t s)≠0:=by
   change (ρ s).val 0 0*(ρ s).val 1 1 - (ρ s).val 0 1*(ρ s).val 1 0≠0;rw [← Matrix.det_fin_two];exact (ρ s).det_ne_zero
 have z3 := q2o (t u) (by rw [← tc, z9, t1]) (by rw [← t1]; exact fun h => z8 (ht h))
   (t v) (by rw [← tc, zc, t1]) (by rw [← t1]; exact fun h => za (ht h)) (fun h => zd (ht h))
   (by rw [← zf];exact fun h=>zb (ht h)) (t s) z2
   (by rw [← zf, ← tm, ← tm,z7])
 have ze (a:L) (h:q2q (t a)):False :=
   (q2r h).elim (q1C z6 φ hφ)
 rw [← tm, ← tm] at z3
 exact z3.elim (ze _) (ze _)
end OMA.N6
namespace OMA.N4
lemma q06 {P:Type*} [Group P] [Finite P]
  (A:Subgroup P) [A.Normal] [IsMulCommutative A] (hp:Nat.Prime A.index)
  {w:P} (hw:w∉A) :
  card (centralizer ({w}:Set P)) =
   card (A⊓center P:Subgroup P)*A.index:=by
 let C:=centralizer ({w}:Set P)
 have z6 (H:Subgroup P) (h:w∈H):A.relIndex H=A.index :=
  (dvd_prime hp).mp (A.relIndex_dvd_index_of_normal H) |>.resolve_left
   (fun he=>hw (Subgroup.relIndex_eq_one.mp he h))
 have z1:A⊓C=A⊓center P:=by
  refine le_antisymm ?_ (inf_le_inf_left _ (center_le_centralizer _))
  intro a ha;let D:=centralizer ({a}:Set P)
  have z0:A ≤ D:=fun b hb =>
   mem_centralizer_singleton_iff.mpr (setLike_mul_comm hb ha.1)
  have z5:w∈D:=mem_centralizer_singleton_iff.mpr
   (mem_centralizer_singleton_iff.mp ha.2).symm
  have z3:=Subgroup.relIndex_mul_index z0
  rw [z6 D z5] at z3
  have z4:D=⊤:=index_eq_one.mp
   (Nat.eq_of_mul_eq_mul_left hp.pos (show A.index*D.index=A.index*1 by simpa using z3))
  refine ⟨ha.1,mem_center_iff.mpr fun b => ?_⟩
  exact mem_centralizer_singleton_iff.mp (show b∈D from z4 ▸ mem_top b)
 have z2:=Subgroup.relIndex_mul_relIndex (⊥:Subgroup P) (A⊓C) C bot_le inf_le_right
 rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,Subgroup.inf_relIndex_right,
  z6 C (mem_centralizer_singleton_iff.mpr rfl),z1] at z2
 exact z2.symm
end OMA.N4
namespace OMA.N7
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
lemma q0T {G:Type*} [Group G] {g:G} (hg:g^2=1) (k:ℤ) :
  ∃ r:ℕ,r < 2∧g^k=g^r:=by
 let q:ℤ:=k / 2
 let r:ℕ:=(k - 2*q).toNat
 have z1:r < 2:=by omega
 have z0:k=2*q+(r:ℤ):=by omega
 refine ⟨r,z1, ?_⟩
 rw [z0,zpow_add,zpow_mul,show (2:ℤ)=((2:ℕ):ℤ) from rfl,zpow_natCast,
  zpow_natCast,hg,one_zpow,one_mul]
lemma q0S {G:Type*} [Group G] {g:G} (hg:g^3=1) (k:ℤ) :
  ∃ r:ℕ,r < 3∧g^k=g^r:=by
 let q:ℤ:=k / 3
 let r:ℕ:=(k - 3*q).toNat
 have z1:r < 3:=by omega
 have z0:k=3*q+(r:ℤ):=by omega
 refine ⟨r,z1, ?_⟩
 rw [z0,zpow_add,zpow_mul,show (3:ℤ)=((3:ℕ):ℤ) from rfl,zpow_natCast,
  zpow_natCast,hg,one_zpow,one_mul]
lemma q1x {W:Type*} [CommGroup W] [Finite W]
   (hW:card W=3) :
   card (MulAut W) ≤ 2∧∀ α:MulAut W,α^2=1:=by
 classical
 let _:Fintype W:=Fintype.ofFinite W
 have za:Nontrivial W:=Finite.one_lt_card_iff_nontrivial.mp (by omega)
 obtain ⟨e,z2⟩:=exists_ne (1:W)
 have z5:e^3=1:=by
   have h:=pow_card_eq_one' (x:=e);rwa [hW] at h
 have z6:orderOf e=3:=orderOf_eq_prime z5 z2
 have ze:zpowers e=⊤ :=
   eq_top_of_card_eq _ (by rw [card_zpowers,z6,hW])
 have z9 (w:W):w=1∨w=e∨w=e^2:=by
   have hw:w∈zpowers e:=by rw [ze];exact mem_top w
   obtain ⟨k,rfl⟩:=mem_zpowers_iff.mp hw;obtain ⟨r,zc,zb⟩:=q0S z5 k;rw [zb]
   interval_cases r
   · left;simp
   · right;left;simp
   · right;right;rfl
 have z3:e^2≠1:=by
   intro h2;have hd:=M3 h2;rw [z6] at hd;omega
 have z4:e^2≠e:=by
   intro h2;apply z2
   exact mul_left_cancel (a:=e) (by simpa [pow_two] using h2)
 let z0:MulAut W → ({x:W // x=e∨x=e^2}):=fun α =>
   ⟨α e,by
     rcases z9 (α e) with h0 | h1 | h2
     · exfalso;exact z2 (α.injective (by rw [h0,map_one]))
     · exact Or.inl h1
     · exact Or.inr h2⟩
 have z8:Function.Injective z0:=by
   intro α β hαβ;have z7:α e=β e:=congrArg val hαβ;ext w
   rcases z9 w with rfl | rfl | rfl
   · simp
   · exact z7
   · rw [map_pow,map_pow,z7]
 have z1:card {x:W // x=e∨x=e^2} ≤ 2:=by
   let f:Fin 2 → {x:W // x=e∨x=e^2}
     | 0=>⟨e,Or.inl rfl⟩
     | 1=>⟨e^2,Or.inr rfl⟩
   have zd:Function.Surjective f:=by
     rintro ⟨x,rfl | rfl⟩
     · exact ⟨0,rfl⟩
     · exact ⟨1,rfl⟩
   exact (Nat.card_le_card_of_surjective f zd).trans (by simp)
 refine ⟨(card_le_card_of_injective z0 z8).trans z1, ?_⟩
 intro α;ext w;change α (α w)=w
 have hαe:α (α e)=e:=by
   rcases (z0 α).2 with h1 | h2
   · change α e=e at h1;rw [h1,h1]
   · change α e=e^2 at h2
     rw [h2,map_pow,h2, ← pow_mul,show 2*2=3+1 by rfl,pow_succ,z5,one_mul]
 rcases z9 w with rfl | rfl | rfl
 · simp
 · exact hαe
 · rw [map_pow,map_pow,hαe]
lemma q1a {Z S : Type*} [Group Z] [Finite Z] [Finite S] [MulAction Z S]
   (z0 : ∀ s : S, MulAction.stabilizer Z s = ⊥) :
   card S = card (MulAction.orbitRel.Quotient Z S) * card Z := by
 classical
 let Q := MulAction.orbitRel.Quotient Z S
 let f : Q × Z → S := fun p => p.2 • Quotient.out p.1
 have z3 : Function.Injective f := by
   rintro ⟨q1, z1⟩ ⟨q2, z2⟩ h
   dsimp [f] at h
   have z4 : ∀ (z : Z) (s : S), (Quotient.mk (MulAction.orbitRel Z S) (z • s) : Q) =
       Quotient.mk (MulAction.orbitRel Z S) s := fun z s => Quotient.sound ⟨z, rfl⟩
   have hq : q1 = q2 := by
     calc q1 = Quotient.mk (MulAction.orbitRel Z S) (Quotient.out q1) := (Quotient.out_eq q1).symm
       _ = Quotient.mk (MulAction.orbitRel Z S) (z1 • Quotient.out q1) := (z4 z1 _).symm
       _ = Quotient.mk (MulAction.orbitRel Z S) (z2 • Quotient.out q2) := by rw [h]
       _ = Quotient.mk (MulAction.orbitRel Z S) (Quotient.out q2) := z4 z2 _
       _ = q2 := Quotient.out_eq q2
   subst hq
   have z6 : z2⁻¹ * z1 ∈ MulAction.stabilizer Z (Quotient.out q1) := by
     change (z2⁻¹ * z1) • Quotient.out q1 = Quotient.out q1
     rw [mul_smul, h, inv_smul_smul]
   rw [z0 (Quotient.out q1), mem_bot] at z6
   exact Prod.ext rfl (inv_mul_eq_one.mp z6).symm
 have z7 : Function.Surjective f := by
   intro s
   let q : Q := Quotient.mk (MulAction.orbitRel Z S) s
   have z5 : (MulAction.orbitRel Z S).r (Quotient.out q) s :=
     Quotient.exact (Quotient.out_eq q)
   obtain ⟨z, hz⟩ : ∃ z : Z, z • s = Quotient.out q := z5
   refine ⟨⟨q, z⁻¹⟩, ?_⟩
   dsimp [f]
   rw [← hz, inv_smul_smul]
 rw [← card_congr (Equiv.ofBijective f ⟨z3, z7⟩), card_prod]
lemma q0e {L V:Type*} [Group L] [Fintype L]
   [CommGroup V] [Fintype V] (z2:∀ v:V,v^3=1)
   (z1:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
   (z5:∀(x:L) (k:ℕ),k.Coprime (orderOf x) → IsConj x (x^k))
   (z0:3∣card L)
   (ρ:L →* MulAut V) (hρ:Function.Injective ρ) :
   card V≠3∧card V≠9:=by
 refine ⟨fun hV_eq3 => ?_,fun hV9 => ?_⟩
 · have z4:card L ≤ 2:=(card_le_card_of_injective ρ hρ).trans
     (q1x hV_eq3).1
   have z3:3 ≤ card L:=le_of_dvd card_pos z0;omega
 · obtain ⟨e⟩:=OMA.N6.exists_mulEquiv_gl_of_card_three_pow z2 (show card V=3^2 from hV9)
   exact OMA.N6.false_of_rational_gl_two z1 z5 z0 (e.toMonoidHom.comp ρ) (e.injective.comp hρ)
section TwentySevenIrreducibleAndSylow
open scoped commutatorElement
lemma q1B {L:Type*} [Group L] [Fintype L]
   (z6:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
   (K:Subgroup L) [K.Normal] (z3:card K ≤ 2) :
   ∀ B:Subgroup (L⧸K),B.Normal → IsPGroup 3 B → B=⊥:=by
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩
 intro B z1 z0;let _:B.Normal:=z1
 by_contra z2
 let f:=mk' K;let M:=B.comap f
 have z4:K ≤ M:=fun k hk=>by
   change f k∈B;rw [show f k=1 from (eq_one_iff k).mpr hk];exact B.one_mem
 have ze:card M=card B*card K:=by
   let KM:Subgroup M:=K.subgroupOf M;have z5:card KM=card K:=card_congr (subgroupOfEquivOfLe z4).toEquiv
   let φ:M →* B :=
     { toFun:=fun m=>⟨f m.1,m.2⟩
       map_one':=ext (map_one f)
       map_mul':=fun a b=>ext (map_mul f a.1 b.1) }
   have zu:Function.Surjective φ:=by
     intro b;obtain ⟨m,hm⟩:=M6 K b.1
     have zl:m∈M:=by
       change f m∈B;rw [show f m=b.1 from hm];exact b.2
     exact ⟨⟨m,zl⟩,ext hm⟩
   have zj:φ.ker=KM:=by
     ext m;rw [MonoidHom.mem_ker];change mk (f m.1) _=1↔m.1∈K;rw [ext_iff];exact eq_one_iff m.1
   have hm:=φ.ker.card_mul_index
   rw [index_ker,MonoidHom.range_eq_top.mpr zu,card_top,zj,z5,
     mul_comm] at hm
   exact hm.symm
 obtain ⟨r,hr⟩:=z0.exists_card_eq
 have zp:1 ≤ r:=by
   rcases Nat.eq_zero_or_pos r with rfl | hp
   · exact (z2 (card_eq_one.mp hr)).elim
   · exact hp
 let P3:Sylow 3 M:=default
 have z8:3^r∣card P3 :=
   P3.pow_dvd_card_of_pow_dvd_card (by rw [ze,hr];exact dvd_mul_right _ _)
 obtain ⟨s,hs⟩:=P3.isPGroup'.exists_card_eq
 have zr:r=s:=by
   have zk:3^r ≤ 3^s:=hs ▸ le_of_dvd card_pos z8
   have zq:r ≤ s:=(Nat.pow_le_pow_iff_right (by decide:1 < 3)).mp zk
   have zh:3^s∣3^r*card K:=by
     rw [← hr, ← ze, ← hs];exact card_subgroup_dvd_card _
   have zg:(3^s).Coprime (card K):=by
     have zi:0 < card K:=card_pos
     have zf:(3:ℕ).Coprime (card K):=by
       interval_cases card K <;> decide
     exact zf.pow_left s
   have zs:=zg.dvd_of_dvd_mul_right zh
   have zt:s ≤ r:=(Nat.pow_le_pow_iff_right (by decide:1 < 3)).mp (le_of_dvd (by positivity) zs)
   omega
 have z7:card P3=card B:=by rw [hs,hr,zr]
 have z9:(P3:Subgroup M).index ≤ 2:=by
   have hm:=(P3:Subgroup M).card_mul_index;rw [z7] at hm;have zm:0 < card B:=card_pos
   nlinarith
 have za:(P3:Subgroup M).Normal:=by
   have zo:0 < (P3:Subgroup M).index:=by
     have hm:=(P3:Subgroup M).card_mul_index;have zn:0 < card M:=card_pos
     rcases Nat.eq_zero_or_pos (P3:Subgroup M).index with h0 | hp
     · rw [h0,mul_zero] at hm;omega
     · exact hp
   interval_cases hidx:(P3:Subgroup M).index
   · rw [index_eq_one.mp hidx];infer_instance
   · exact normal_of_index_eq_two hidx
 let _:=P3.characteristic_of_normal za
 let PM:Subgroup L:=(P3:Subgroup M).map M.subtype;have zd:IsPGroup 3 PM:=P3.isPGroup'.map M.subtype;have zb:=z6 PM inferInstance zd;have zc:card PM=1:=card_eq_one.mpr zb;rw [card_map_of_injective M.subtype_injective,z7,hr] at zc
 have:3 ≤ 3^r:=Nat.le_self_pow (by omega:r≠0) 3
 omega
lemma q1g {L V:Type*} [Group L] [Fintype L]
   [CommGroup V] [Fintype V] (ze:∀ v:V,v^3=1) (zd:card V=27)
   (z8:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
   (zt:∀(x:L) (k:ℕ),k.Coprime (orderOf x) → IsConj x (x^k))
   (z1:3∣card L)
   (ρ:L →* MulAut V) (hρ:Function.Injective ρ)
   (W:Subgroup V) (zh:∀(g:L),∀ w∈W,ρ g w∈W) :
   W=⊥∨W=⊤:=by
 let _:Fintype W:=Fintype.ofFinite W
 let _:Fintype (V⧸W):=Fintype.ofFinite (V⧸W)
 have zi:card W∣3^3:=by
   rw [show 3^3=27 by rfl, ← zd]
   exact card_subgroup_dvd_card W
 obtain ⟨r,hr,zv⟩:=(Nat.dvd_prime_pow prime_three).mp zi
 interval_cases r
 · exact Or.inl (card_eq_one.mp zv)
 · exfalso
   have zc:card (V⧸W)=9:=by
     have hm:=W.card_mul_index;rw [index_eq_card,zv,pow_one,zd] at hm;omega
   let ρW:L →* MulAut W :=
     { toFun:=fun g =>
         { toFun:=fun w=>⟨ρ g w.1,zh g w.1 w.2⟩
           invFun:=fun w=>⟨ρ g⁻¹ w.1,zh g⁻¹ w.1 w.2⟩
           left_inv:=fun w=>ext (by
             change (ρ g⁻¹*ρ g) w.1=w.1
             rw [← map_mul,inv_mul_cancel,map_one,MulAut.one_apply])
           right_inv:=fun w=>ext (by
             change (ρ g*ρ g⁻¹) w.1=w.1
             rw [← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])
           map_mul':=fun a b=>ext (map_mul (ρ g) a.1 b.1) }
       map_one':=by ext w;simp
       map_mul':=fun x y=>by ext w;simp [MulAut.mul_apply] }
   let ρQ:L →* MulAut (V⧸W) :=
     { toFun:=fun g =>
         QuotientGroup.congr W W (ρ g) (by
           ext v;constructor
           · rintro ⟨w,hw,rfl⟩;exact zh g w hw
           · intro hv
             refine ⟨ρ g⁻¹ v,zh g⁻¹ v hv, ?_⟩
             change (ρ g*ρ g⁻¹) v=v
             rw [← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])
       map_one':=by
         ext q;obtain ⟨v,rfl⟩:=M6 W q;change mk' W (ρ 1 v)=mk' W v;simp
       map_mul':=fun x y=>by
         ext q;obtain ⟨v,rfl⟩:=M6 W q;change mk' W (ρ (x*y) v)=mk' W (ρ x (ρ y v))
         rw [map_mul];rfl }
   let K0:Subgroup L:=ρW.ker⊓ρQ.ker
   have z7:K0.Normal:=normal_inf_normal _ _
   have z5:IsPGroup 3 K0:=by
     intro k
     rcases k with ⟨g,hk⟩
     have zl:ρW g=1:=hk.1;have zk:ρQ g=1:=hk.2;refine ⟨1,ext ?_⟩;change g^3=1;apply hρ;rw [map_pow,map_one];ext v
     have zs:mk' W (ρ g v)=mk' W v :=
       congrArg (fun f:MulAut (V⧸W)=>f (mk' W v)) zk
     have zj:v⁻¹*ρ g v∈W:=eq.mp zs.symm
     set w:=v⁻¹*ρ g v
     have zm:ρ g v=v*w:=by dsimp [w];group
     have zn:ρ g w=w :=
       congrArg val (congrArg (fun f:MulAut W=>f ⟨w,zj⟩) zl)
     change ρ g (ρ g (ρ g v))=v
     rw [zm,map_mul,zm,zn,mul_assoc, ← pow_two,map_mul,zm,map_pow,zn,
       mul_assoc, ← pow_succ',ze w,mul_one]
   have z6:=z8 K0 z7 z5
   have zp:card ρQ.ker ≤ 2:=by
     let z0:ρQ.ker →* MulAut W:=ρW.comp ρQ.ker.subtype
     have zo:Function.Injective z0:=by
       rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff];intro x hx;have zr:x.1∈K0:=⟨hx,x.2⟩;rw [z6,mem_bot] at zr;exact ext zr
     exact (card_le_card_of_injective z0 zo).trans
       (q1x (by simpa using zv)).1
   let L':=L⧸ρQ.ker
   let _:Fintype L':=Fintype.ofFinite L'
   have z2:3∣card L':=by
     have hm:=ρQ.ker.card_mul_index;rw [index_eq_card] at hm;rw [← hm] at z1
     rcases prime_three.dvd_mul.mp z1 with z3 | z4
     · have:=le_of_dvd card_pos z3;omega
     · exact z4
   have z9:=q1B z8 ρQ.ker zp
   have zu:=OMA.N4.generatorConjugacy_quotient zt ρQ.ker
   have za:∀ q:V⧸W,q^3=1:=by
     intro q;obtain ⟨v,rfl⟩:=M6 W q;rw [← map_pow,ze v,map_one]
   exact (q0e za z9 zu z2
     (kerLift ρQ) (kerLift_injective ρQ)).2 zc
 · exfalso
   have zg:card W=9:=by simpa using zv
   have zb:card (V⧸W)=3:=by
     have hm:=W.card_mul_index;rw [index_eq_card,zg,zd] at hm;omega
   let ρW:L →* MulAut W :=
     { toFun:=fun g =>
         { toFun:=fun w=>⟨ρ g w.1,zh g w.1 w.2⟩
           invFun:=fun w=>⟨ρ g⁻¹ w.1,zh g⁻¹ w.1 w.2⟩
           left_inv:=fun w=>ext (by
             change (ρ g⁻¹*ρ g) w.1=w.1
             rw [← map_mul,inv_mul_cancel,map_one,MulAut.one_apply])
           right_inv:=fun w=>ext (by
             change (ρ g*ρ g⁻¹) w.1=w.1
             rw [← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])
           map_mul':=fun a b=>ext (map_mul (ρ g) a.1 b.1) }
       map_one':=by ext w;simp
       map_mul':=fun x y=>by ext w;simp [MulAut.mul_apply] }
   let ρQ:L →* MulAut (V⧸W) :=
     { toFun:=fun g =>
         QuotientGroup.congr W W (ρ g) (by
           ext v;constructor
           · rintro ⟨w,hw,rfl⟩;exact zh g w hw
           · intro hv
             refine ⟨ρ g⁻¹ v,zh g⁻¹ v hv, ?_⟩
             change (ρ g*ρ g⁻¹) v=v
             rw [← map_mul,mul_inv_cancel,map_one,MulAut.one_apply])
       map_one':=by
         ext q;obtain ⟨v,rfl⟩:=M6 W q;change mk' W (ρ 1 v)=mk' W v;simp
       map_mul':=fun x y=>by
         ext q;obtain ⟨v,rfl⟩:=M6 W q;change mk' W (ρ (x*y) v)=mk' W (ρ x (ρ y v))
         rw [map_mul];rfl }
   let K0:Subgroup L:=ρW.ker⊓ρQ.ker
   have z7:K0.Normal:=normal_inf_normal _ _
   have z5:IsPGroup 3 K0:=by
     intro k
     rcases k with ⟨g,hk⟩
     have zl:ρW g=1:=hk.1;have zk:ρQ g=1:=hk.2;refine ⟨1,ext ?_⟩;change g^3=1;apply hρ;rw [map_pow,map_one];ext v
     have zs:mk' W (ρ g v)=mk' W v :=
       congrArg (fun f:MulAut (V⧸W)=>f (mk' W v)) zk
     have zj:v⁻¹*ρ g v∈W:=eq.mp zs.symm
     set w:=v⁻¹*ρ g v
     have zm:ρ g v=v*w:=by dsimp [w];group
     have zn:ρ g w=w :=
       congrArg val (congrArg (fun f:MulAut W=>f ⟨w,zj⟩) zl)
     change ρ g (ρ g (ρ g v))=v
     rw [zm,map_mul,zm,zn,mul_assoc, ← pow_two,map_mul,zm,map_pow,zn,
       mul_assoc, ← pow_succ',ze w,mul_one]
   have z6:=z8 K0 z7 z5
   have zq:card ρW.ker ≤ 2:=by
     let z0:ρW.ker →* MulAut (V⧸W):=ρQ.comp ρW.ker.subtype
     have zo:Function.Injective z0:=by
       rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff];intro x hx;have zr:x.1∈K0:=⟨x.2,hx⟩;rw [z6,mem_bot] at zr;exact ext zr
     exact (card_le_card_of_injective z0 zo).trans
       (q1x zb).1
   let L':=L⧸ρW.ker
   let _:Fintype L':=Fintype.ofFinite L'
   have z2:3∣card L':=by
     have hm:=ρW.ker.card_mul_index;rw [index_eq_card] at hm;rw [← hm] at z1
     rcases prime_three.dvd_mul.mp z1 with z3 | z4
     · have:=le_of_dvd card_pos z3;omega
     · exact z4
   have z9:=q1B z8 ρW.ker zq
   have zu:=OMA.N4.generatorConjugacy_quotient zt ρW.ker;have zf:∀ w:W,w^3=1:=fun w=>ext (ze w.1)
   exact (q0e zf z9 zu z2
     (kerLift ρW) (kerLift_injective ρW)).2 zg
 · exact Or.inr (eq_top_of_card_eq W (zv.trans zd.symm))
lemma q1m {L:Type*} [Group L] [Fintype L]
   (z5:∀ p:ℕ,p.Prime → p∣card L → p=2∨p=3)
   (z0:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
   (M:Subgroup L) [M.Normal] [Group.IsNilpotent M]:IsPGroup 2 M:=by
 classical
 apply (isPGroup_iff_primeFactors_card_subset (by decide:2≠0)).mpr
 intro p hp;obtain ⟨z6,z4,_⟩:=mem_primeFactors.mp hp
 rcases z5 p z6 (z4.trans (card_subgroup_dvd_card M)) with rfl | rfl
 · simp [prime_two]
 · exfalso
   let _:Fact (Nat.Prime 3):=⟨prime_three⟩;let P3:Sylow 3 M:=default;let _:=P3.characteristic_of_normal inferInstance;let B:=(P3:Subgroup M).map M.subtype;have z1:card B=card P3:=card_map_of_injective M.subtype_injective;have z2:=z0 B inferInstance (P3.isPGroup'.map M.subtype)
   have z3:card P3=1:=by rw [← z1,z2];simp
   exact prime_three.not_dvd_one (z3 ▸ P3.dvd_card_of_dvd_card z4)
private lemma centralizer_le_of_nilpotent_normal_le {L:Type*} [Group L] [Group.IsSolvable L]
  (U:Subgroup L) [U.Normal]
  (z5:∀ M:Subgroup L,M.Normal → Group.IsNilpotent M → M ≤ U) :
  centralizer (U:Set L) ≤ U:=by
 let C:=centralizer (U:Set L)
 let D (n:ℕ):=(derivedSeries C n).map C.subtype
 have z0 (n:ℕ) (hn:D (n+1) ≤ U):D n ≤ U:=by
  have z3 : ⁅D n,D n⁆ ≤ U:=by
   simpa only [D,derivedSeries_succ,map_commutator] using hn
  have z4:(Abelianization.of (G:=D n)).ker ≤ center (D n):=by
   rw [Abelianization.ker_of];intro a ha;have z1:(a:L) ∈ ⁅D n,D n⁆ := (D n).map_subtype_commutator ▸ ⟨a,ha,rfl⟩;apply mem_center_iff.mpr;intro b;have hb:(b:L)∈C:=map_subtype_le _ b.property;exact ext ((mem_centralizer_iff.mp hb (a:L) (z3 z1)).symm)
  exact z5 (D n) inferInstance (Subgroup.isNilpotent_of_ker_le_center _ z4)
 obtain ⟨n,hn⟩:=Group.IsSolvable.solvable (G:=C)
 have z2:D n ≤ U:=by simp [D,hn]
 suffices h:∀ m,D m ≤ U → C ≤ U from h n z2
 intro m
 induction m with
 | zero=>simp [D,derivedSeries_zero, ← MonoidHom.range_eq_map]
 | succ m ih=>exact fun h=>ih (z0 m h)
lemma q0o {L:Type*} [Group L] [Fintype L]
  [Group.IsSolvable L]
  (z5:∀ p:ℕ,p.Prime → p∣card L → p=2∨p=3)
  (z1:∀ B:Subgroup L,B.Normal → IsPGroup 3 B → B=⊥)
  (U:Subgroup L) [U.Normal] (_:IsPGroup 2 U)
  (z2:∀ W:Subgroup (L⧸U),W.Normal → IsPGroup 2 W → W=⊥) :
  centralizer (U:Set L) ≤ U:=by
 apply centralizer_le_of_nilpotent_normal_le U
 intro M z0 z4;let _:M.Normal:=z0;let _:Group.IsNilpotent M:=z4;let f:=mk' U
 have he:=z2 (M.map f) (z0.map f (M6 U))
  ((q1m z5 z1 M).map f)
 intro m hm
 apply (eq_one_iff m).mp
 have z3:f m∈M.map f:=⟨m,hm,rfl⟩;rw [he] at z3;exact z3
def q0x {U V:Type*} [CommGroup V] (ρU:U → MulAut V) (χ : U → Bool):Subgroup V where
 carrier:={v:V | ∀ u:U,ρU u v=if χ u then v⁻¹ else v}
 one_mem':=fun u=>by change ρU u 1=if χ u then (1:V)⁻¹ else 1;cases χ u <;> simp
 mul_mem':=fun {a b} ha hb u=>by
  rw [map_mul,ha u,hb u]
  cases χ u <;> simp [mul_inv_rev,mul_comm]
 inv_mem':=fun {a} ha u=>by
  rw [map_inv,ha u]
  cases χ u <;> simp
def q1p {V:Type*} [CommGroup V] (α:MulAut V) (b0:Bool):V →* V where
 toFun v:=v*(if b0 then α v else (α v)⁻¹)
 map_one':=by cases b0 <;> simp
 map_mul' x y:=by cases b0 <;> simp [map_mul,mul_inv_rev] <;> ac_rfl
lemma q1r {U V:Type*} [CommGroup V] (ρU:U → MulAut V)
  (χ : U → Bool) (u:U) {v:V} (hv:v∈q0x ρU χ) :
  q1p (ρU u) (χ u) v=1:=by
 dsimp [q1p]
 rw [hv u]
 cases χ u <;> simp
lemma q1q {U V:Type*} [CommGroup V] (ρU:U → MulAut V)
  (χ : U → Bool) (u:U) (b0:Bool) (z0 : χ u≠b0) {v:V} (hv:v∈q0x ρU χ) :
  q1p (ρU u) b0 v=v^2:=by
 dsimp [q1p]
 rw [hv u]
 cases hχ : χ u <;> cases b0 <;> simp_all [pow_two]
lemma q0y {U V : Type*} [CommGroup V] (z0 : ∀ v : V, v ^ 3 = 1)
   (ρU : U → MulAut V) {χ1 χ2 : U → Bool} (z5 : χ1 ≠ χ2) :
   q0x ρU χ1 ⊓ q0x ρU χ2 = ⊥ := by
 have z2 : ∃ u : U, χ1 u ≠ χ2 u := by
   by_contra! z1; exact z5 (funext z1)
 obtain ⟨u, hu⟩ := z2
 rw [eq_bot_iff]
 rintro v ⟨z6, z7⟩
 have z3 := q1r ρU χ1 u z6
 have z4 := q1q ρU χ2 u (χ1 u) hu.symm z7
 have z9 : v ^ 2 = 1 := z4.symm.trans z3
 have z8 : v = 1 := by
   calc v = v ^ 3 * (v ^ 2)⁻¹ := by group
     _ = 1 := by rw [z0 v, z9, inv_one, mul_one]
 exact mem_bot.mpr z8
lemma q25 (π:Equiv.Perm (Fin 3)) (h1:π≠1) (h2:π^2=1) :
  ∃ ia ib ic:Fin 3,
   ia≠ib∧ia≠ic∧ib≠ic ∧
   (∀ i:Fin 3,i=ia∨i=ib∨i=ic) ∧
   π ia=ib∧π ib=ia∧π ic=ic:=by
 revert π
 decide +kernel
lemma rational_aut_three_elem_abelian
   {L V : Type} [Group L] [Fintype L] [Group.IsSolvable L]
   [CommGroup V] [Fintype V] (hV3 : ∀ v : V, v ^ 3 = 1)
   (z06 : card V ∈ ({3, 9, 27} : Set ℕ))
   (hpr : ∀ p : ℕ, p.Prime → p ∣ card L → p = 2 ∨ p = 3)
   (zG : ∀ B : Subgroup L, B.Normal → IsPGroup 3 B → B = ⊥)
   (z2f : ∀ (x : L) (k : ℕ), k.Coprime (orderOf x) → IsConj x (x ^ k))
   (zc : 3 ∣ card L)
   (ρ : L →* MulAut V) (hρ : Function.Injective ρ) :
   card V = 27 ∧ 24 ∣ card L ∧ ¬ 9 ∣ card L ∧
     (∀ P : Sylow 2 L, ∃ E : Subgroup P,
       (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ 2 = 1) ∧
       card P ≤ 2 * card E ∧
       ∀ (B : Type) [CommGroup B] (f : P →* B) (t : P), (f t) ^ 2 = 1) := by
 classical
 let _ : Fact (Nat.Prime 2) := ⟨prime_two⟩
 let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
 have z1Z := q0e hV3 zG z2f zc ρ hρ
 have z03 : card V = 27 := by
   simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at z06
   rcases z06 with h3 | h9 | za
   · exact (z1Z.1 h3).elim
   · exact (z1Z.2 h9).elim
   · exact za
 obtain ⟨U, zO, _, zX, z1P⟩ := OMA.N4.exists_maximal_normal_layer
   (fun n => ∃ j : ℕ, n = 2 ^ j)
   (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (pow_add 2 i j).symm⟩)
   (⊥ : Subgroup L) ⟨0, card_bot⟩
 let _ : U.Normal := zO
 let _ : Fintype (L ⧸ U) := Fintype.ofFinite (L ⧸ U)
 have zM : IsPGroup 2 U := IsPGroup.iff_card.mpr zX
 have z1O : ∀ W : Subgroup (L ⧸ U), W.Normal → IsPGroup 2 W → W = ⊥ :=
   fun W hWN hW2 => z1P W hWN hW2.exists_card_eq
 have zk : centralizer (U : Set L) ≤ U :=
   q0o hpr zG U zM z1O
 let z2Y : MulAut V :=
   { toFun := fun v => v⁻¹
     invFun := fun v => v⁻¹
     left_inv := inv_inv
     right_inv := inv_inv
     map_mul' := fun a b => by rw [mul_inv_rev, mul_comm] }
 have z1y : z2Y ^ 2 = 1 := by ext v; change (v⁻¹)⁻¹ = v; exact inv_inv v
 have z23 : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
 have z1w : z2Y ≠ 1 := by
   obtain ⟨v0, hv0⟩ := exists_ne (1 : V)
   intro h1
   have hv : v0⁻¹ = v0 := congrArg (fun f : MulAut V => f v0) h1
   have hv2 : v0 ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← hv]; exact inv_mul_cancel v0
   have z2P : v0 = 1 := by
     calc v0 = v0 ^ 3 * (v0 ^ 2)⁻¹ := by group
       _ = 1 := by rw [hV3 v0, hv2, inv_one, mul_one]
   exact hv0 z2P
 have z1x : orderOf z2Y = 2 := orderOf_eq_prime z1y z1w
 let z2 := zpowers z2Y
 have z0b : card z2 = 2 := by rw [card_zpowers, z1x]
 let SV := {v : V // v ≠ 1}
 have zK : card SV = 26 := by
   have h := Fintype.card_subtype_compl (fun v : V => v = 1)
   have hVc : Fintype.card V = 27 := by rwa [← card_eq_fintype_card]
   simp only [card_eq_fintype_card, Fintype.card_unique, hVc] at h ⊢
   exact h
 let z5 : MulAction z2 SV :=
   { smul := fun z s => ⟨z.1 s.1, fun h1 => s.2 (z.1.injective (h1.trans (map_one z.1).symm))⟩
     one_smul := fun _ => ext rfl
     mul_smul := fun _ _ _ => ext rfl }
 let _ : MulAction z2 SV := z5
 have z1i : ∀ s : SV, MulAction.stabilizer z2 s = ⊥ := by
   intro s
   rw [Subgroup.eq_bot_iff_forall]
   intro z hz
   obtain ⟨k, hk⟩ := mem_zpowers_iff.mp z.2
   obtain ⟨r, z2e, z2d⟩ := q0T z1y k
   have z2U : z.1 = z2Y ^ r := hk.symm.trans z2d
   interval_cases r
   · apply ext
     rw [z2U, pow_zero]
     rfl
   · exfalso
     have z17 : z.1 s.1 = s.1 := congrArg val hz
     rw [z2U, pow_one] at z17
     change s.1⁻¹ = s.1 at z17
     have hs2 : s.1 ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← z17]; exact inv_mul_cancel s.1
     have hs1 : s.1 = 1 := by
       calc s.1 = s.1 ^ 3 * (s.1 ^ 2)⁻¹ := by group
         _ = 1 := by rw [hV3 s.1, hs2, inv_one, mul_one]
     exact s.2 hs1
 let rel := MulAction.orbitRel z2 SV
 let z0 := MulAction.orbitRel.Quotient z2 SV
 have zF : card z0 = 13 := by
   have hm := q1a z1i
   rw [zK, z0b] at hm
   change 26 = card z0 * 2 at hm
   omega
 let z2Z (g : L) (s : SV) : SV :=
   ⟨ρ g s.1, fun h1 => s.2 ((ρ g).injective (h1.trans (map_one _).symm))⟩
 let z33 (u : U) (q : z0) : z0 :=
   Quotient.lift (fun s : SV => Quotient.mk rel (z2Z u.1 s))
     (fun a b hab => Quotient.sound (by
       obtain ⟨z, hz⟩ := hab
       refine ⟨z, ext ?_⟩
       have hza : z.1 b.1 = a.1 := congrArg val hz
       change z.1 (ρ u.1 b.1) = ρ u.1 a.1
       rw [← hza]
       obtain ⟨k, hk⟩ := mem_zpowers_iff.mp z.2
       obtain ⟨r, z2e, z2d⟩ := q0T z1y k
       have z2U : z.1 = z2Y ^ r := hk.symm.trans z2d
       change z.1 (ρ u.1 b.1) = ρ u.1 (z.1 b.1)
       rw [z2U]
       interval_cases r
       · simp
       · rw [pow_one]; exact (map_inv (ρ u.1) b.1).symm)) q
 let z4 : MulAction U z0 :=
   { smul := z33
     one_smul := fun q => by
       obtain ⟨s, rfl⟩ := Quotient.exists_rep q
       change Quotient.mk rel (z2Z 1 s) = Quotient.mk rel s
       congr 1; apply ext
       change ρ 1 s.1 = s.1
       simp
     mul_smul := fun x y q => by
       obtain ⟨s, rfl⟩ := Quotient.exists_rep q
       change Quotient.mk rel (z2Z (x.1 * y.1) s) = Quotient.mk rel (z2Z x.1 (z2Z y.1 s))
       congr 1; apply ext
       change ρ (x.1 * y.1) s.1 = ρ x.1 (ρ y.1 s.1)
       rw [map_mul]; rfl }
 let _ : MulAction U z0 := z4
 have z1S := IsPGroup.card_modEq_card_fixedPoints zM z0
 rw [zF] at z1S
 have z1e : 0 < card (MulAction.fixedPoints U z0) := by
   by_contra h0
   have hz : card (MulAction.fixedPoints U z0) = 0 := by omega
   rw [hz] at z1S
   exact (by decide : ¬ (13 ≡ 0 [MOD 2])) z1S
 have z1d : Nonempty (MulAction.fixedPoints U z0) := (Nat.card_pos_iff.mp z1e).1
 obtain ⟨⟨q0, hq0⟩⟩ := z1d
 obtain ⟨s0, z2i⟩ : ∃ s0 : SV, (Quotient.mk rel s0 : z0) = q0 := Quotient.exists_rep q0
 let e1 : V := s0.1
 have z0Q : e1 ≠ 1 := s0.2
 have z0R : ∀ u : U, ρ u.1 e1 = e1 ∨ ρ u.1 e1 = e1⁻¹ := by
   intro u
   have huq : u • (Quotient.mk rel s0 : z0) = Quotient.mk rel s0 := by
     rw [z2i]; exact hq0 u
   have z2h : rel.r (z2Z u.1 s0) s0 := Quotient.exact huq
   obtain ⟨z, hz⟩ := z2h
   have hzv : z.1 e1 = ρ u.1 e1 := congrArg val hz
   obtain ⟨k, hk⟩ := mem_zpowers_iff.mp z.2
   obtain ⟨r, z2e, z2d⟩ := q0T z1y k
   have z2U : z.1 = z2Y ^ r := hk.symm.trans z2d
   rw [← hzv, z2U]
   interval_cases r
   · left; rfl
   · right; rfl
 let V1 : Subgroup V :=
   { carrier := {v : V | ∀ u : U, ((ρ u.1) ^ 2) v = v}
     one_mem' := fun u => map_one _
     mul_mem' := fun {a b} ha hb u => by rw [map_mul, ha u, hb u]
     inv_mem' := fun {a} ha u => by
       change ((ρ u.1) ^ 2) a⁻¹ = a⁻¹; rw [map_inv, ha u] }
 have z0P : e1 ∈ V1 := by
   intro u
   change ρ u.1 (ρ u.1 e1) = e1
   rcases z0R u with h | h
   · rw [h, h]
   · rw [h, map_inv, h, inv_inv]
 have z01 : V1 ≠ ⊥ := fun hb => z0Q (mem_bot.mp (hb ▸ z0P))
 have z00 : ∀ g : L, ∀ v ∈ V1, ρ g v ∈ V1 := by
   intro g v hv u
   let u' : U := ⟨g⁻¹ * u.1 * g, by simpa using zO.conj_mem u.1 u.2 g⁻¹⟩
   have z0J : (ρ u.1) ^ 2 * ρ g = ρ g * (ρ u'.1) ^ 2 := by
     rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
     apply congrArg ρ
     change u.1 ^ 2 * g = g * (g⁻¹ * u.1 * g) ^ 2
     simp only [pow_two]
     group
   change ((ρ u.1) ^ 2 * ρ g) v = ρ g v
   rw [z0J, MulAut.mul_apply, hv u']
 have z02 : V1 = ⊤ :=
   (q1g hV3 z03 zG z2f zc ρ hρ V1 z00).resolve_left z01
 have zT : ∀ u ∈ U, u ^ 2 = 1 := by
   intro u hu
   apply hρ
   rw [map_pow, map_one]
   ext v
   have hv : v ∈ V1 := by rw [z02]; exact mem_top v
   exact hv ⟨u, hu⟩
 have zS : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a := by
   intro a ha b hb
   have z0f : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact zT a ha)
   have z0v : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact zT b hb)
   have z0g : (a * b)⁻¹ = a * b :=
     inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact zT (a * b) (U.mul_mem ha hb))
   calc a * b = (a * b)⁻¹ := z0g.symm
     _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
     _ = b * a := by rw [z0f, z0v]
 have zj : centralizer (U : Set L) = U :=
   le_antisymm zk (fun u hu => mem_centralizer_iff.mpr fun x hx => zS x hx u hu)
 have zf : 3 ∣ card (L ⧸ U) := by
   have hm := U.card_mul_index
   rw [index_eq_card] at hm
   rw [← hm] at zc
   rcases prime_three.dvd_mul.mp zc with ze | zd
   · obtain ⟨j, hj⟩ := zX
     rw [hj] at ze
     exact (False.elim ((by decide : ¬ 3 ∣ 2) (prime_three.dvd_of_dvd_pow ze)))
   · exact zd
 have zU : 4 ≤ card U := by
   obtain ⟨j, hj⟩ := zX
   rcases j with _ | _ | j
   · exfalso
     have zR : U = ⊥ := card_eq_one.mp (by simpa using hj)
     have zl : centralizer (U : Set L) = ⊤ := by
       rw [zR, coe_bot, centralizer_eq_top_iff_subset]; simp
     have z2z : (⊤ : Subgroup L) = ⊥ := zl.symm.trans (zj.trans zR)
     have zy : card L = 1 := by
       rw [← card_top (G := L), z2z, card_bot]
     have := le_of_dvd card_pos zc; omega
   · exfalso
     have zN : card U = 2 := by simpa using hj
     have zl : centralizer (U : Set L) = ⊤ := by
       rw [eq_top_iff]
       intro g _
       rw [mem_centralizer_iff]
       intro u hu
       by_cases hu1 : u = 1
       · subst hu1; simp
       ·
         have zL : card {x : U // x ≠ 1} = 1 := by
           rw [card_eq_fintype_card]
           have h := Fintype.card_subtype_compl (fun x : U => x = 1)
           have zZ : Fintype.card U = 2 := by rwa [← card_eq_fintype_card]
           simpa only [Fintype.card_unique, zZ] using h
         let _ : Subsingleton {x : U // x ≠ 1} := Finite.card_le_one_iff_subsingleton.mp zL.le
         let x1 : {x : U // x ≠ 1} := ⟨⟨u, hu⟩, fun h => hu1 (congrArg val h)⟩
         let x2 : {x : U // x ≠ 1} := ⟨⟨g * u * g⁻¹, zO.conj_mem u hu g⟩, fun h => by
           have hg1 : g * u * g⁻¹ = 1 := congrArg val h
           have z2J : u = g⁻¹ * (g * u * g⁻¹) * g := by group
           exact hu1 (by rw [z2J, hg1]; group)⟩
         have heq : x2 = x1 := Subsingleton.elim x2 x1
         have z0J : g * u * g⁻¹ = u := congrArg (fun z : {x : U // x ≠ 1} => z.1.1) heq
         exact (M2.mp z0J).symm
     have zY : U = ⊤ := zj.symm.trans zl
     rw [zY, card_top] at zN
     rw [zN] at zc
     exact absurd zc (by decide)
   · rw [hj]
     have : 2 ^ 2 ≤ 2 ^ (j + 2) := pow_le_pow_right (by decide) (by omega)
     omega
 let ρU : U → MulAut V := fun u => ρ u.1
 let χ1 : U → Bool := fun u => decide (ρ u.1 e1 = e1⁻¹)
 have z0Oχ1 : e1 ∈ q0x ρU χ1 := by
   intro u
   dsimp [ρU, χ1]
   rcases z0R u with h | h
   · have z20 : ¬ (e1 = e1⁻¹) := by
       intro heq
       have hs2 : e1 ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [heq]; exact mul_inv_cancel e1
       have hs1 : e1 = 1 := by
         calc e1 = e1 ^ 3 * (e1 ^ 2)⁻¹ := by group
           _ = 1 := by rw [hV3 e1, hs2, inv_one, mul_one]
       exact z0Q hs1
     have hne : ρ u.1 e1 ≠ e1⁻¹ := by rw [h]; exact z20
     rw [if_neg (by simpa using hne), h]
   · rw [if_pos (decide_eq_true h), h]
 have zn : q0x ρU χ1 ≠ ⊥ := fun hb => z0Q (mem_bot.mp (hb ▸ z0Oχ1))
 have zo : q0x ρU χ1 ≠ ⊤ := by
   intro z2y
   have z1tχ1 : Function.Injective χ1 := by
     intro u1 u2 hχ
     apply ext; apply hρ
     ext v
     have hv : v ∈ q0x ρU χ1 := by rw [z2y]; exact mem_top v
     have h1 := hv u1
     have h2 := hv u2
     dsimp [ρU] at h1 h2
     rw [h1, h2, hχ]
   have z1L : card U ≤ 2 := (card_le_card_of_injective χ1 z1tχ1).trans (by simp)
   omega
 let z3 (g : L) (χ : U → Bool) : U → Bool :=
   fun u => χ ⟨g⁻¹ * u.1 * g, by simpa using zO.conj_mem u.1 u.2 g⁻¹⟩
 have z0k : ∀ χ, z3 1 χ = χ := fun χ => by ext u; dsimp [z3]; simp
 have z0j : ∀ g1 g2 χ, z3 (g1 * g2) χ = z3 g1 (z3 g2 χ) := fun g1 g2 χ => by
   ext u; dsimp [z3]; congr 1; apply ext; group
 have z1Q : ∀ (g : L) (χ : U → Bool) (v : V),
     v ∈ q0x ρU χ ↔ ρ g v ∈ q0x ρU (z3 g χ) := by
   intro g χ v
   constructor
   · intro hv u
     let u' : U := ⟨g⁻¹ * u.1 * g, by simpa using zO.conj_mem u.1 u.2 g⁻¹⟩
     have z0J : ρ u.1 (ρ g v) = ρ g (ρ u'.1 v) := by
       rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
       congr 1; dsimp [u']; group
     change ρ u.1 (ρ g v) = if χ u' then (ρ g v)⁻¹ else ρ g v
     rw [z0J, hv u']
     cases χ u' <;> simp
   · intro hgv u
     let u'' : U := ⟨g * u.1 * g⁻¹, zO.conj_mem u.1 u.2 g⟩
     have h := hgv u''
     have z2J : (⟨g⁻¹ * u''.1 * g, by simpa using zO.conj_mem u''.1 u''.2 g⁻¹⟩ : U) = u := by
       apply ext; dsimp [u'']; group
     change ρ u''.1 (ρ g v) = if χ _ then (ρ g v)⁻¹ else ρ g v at h
     rw [z2J] at h
     have z0J : ρ u''.1 (ρ g v) = ρ g (ρ u.1 v) := by
       rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
       congr 1; dsimp [u'']; group
     rw [z0J] at h
     apply (ρ g).injective
     rw [h]
     cases χ u <;> simp
 have z0E : ∀ (g : L) (χ : U → Bool),
     card (q0x ρU (z3 g χ)) = card (q0x ρU χ) := by
   intro g χ
   symm
   apply card_congr
   exact
     { toFun := fun v => ⟨ρ g v.1, (z1Q g χ v.1).mp v.2⟩
       invFun := fun w => ⟨ρ g⁻¹ w.1, by
         have := (z1Q g⁻¹ (z3 g χ) w.1).mp w.2
         rwa [← z0j, inv_mul_cancel, z0k] at this⟩
       left_inv := fun v => ext (by
         change (ρ g⁻¹ * ρ g) v.1 = v.1
         rw [← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
       right_inv := fun w => ext (by
         change (ρ g * ρ g⁻¹) w.1 = w.1
         rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]) }
 have z13χ2 : ∃ g1 : L, z3 g1 χ1 ≠ χ1 := by
   by_contra! z0q
   have z1v : ∀ g : L, ∀ v ∈ q0x ρU χ1, ρ g v ∈ q0x ρU χ1 := by
     intro g v hv
     have h := (z1Q g χ1 v).mp hv
     rwa [z0q g] at h
   rcases q1g hV3 z03 zG z2f zc ρ hρ (q0x ρU χ1) z1v with hb | ht
   · exact zn hb
   · exact zo ht
 obtain ⟨g1, hg1⟩ := z13χ2
 let χ2 := z3 g1 χ1
 have hχ12 : χ1 ≠ χ2 := hg1.symm
 have zm : card (q0x ρU χ1) = 3 := by
   have z0N : card (q0x ρU χ1) ∣ 3 ^ 3 := by
     rw [show 3 ^ 3 = 27 by rfl, ← z03]; exact card_subgroup_dvd_card _
   obtain ⟨r, hr, hrc⟩ := (Nat.dvd_prime_pow prime_three).mp z0N
   interval_cases r
   · exact (zn (card_eq_one.mp hrc)).elim
   · simpa using hrc
   · exfalso
     have zp : card (q0x ρU χ2) = 9 :=
       (z0E g1 χ1).trans (by simpa using hrc)
     have z1q := q0y hV3 ρU hχ12
     let z31 : q0x ρU χ1 × q0x ρU χ2 → V := fun p => p.1.1 * p.2.1
     have z1s : Function.Injective z31 := by
       rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
       dsimp [z31] at heq
       have z0V : a2.1⁻¹ * a1.1 = b2.1 * b1.1⁻¹ := by
         calc a2.1⁻¹ * a1.1 = a2.1⁻¹ * (a1.1 * b1.1) * b1.1⁻¹ := by group
           _ = a2.1⁻¹ * (a2.1 * b2.1) * b1.1⁻¹ := by rw [heq]
           _ = b2.1 * b1.1⁻¹ := by group
       have z1R : a2.1⁻¹ * a1.1 ∈ q0x ρU χ1 ⊓ q0x ρU χ2 :=
         ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ a2.2) a1.2,
          z0V ▸ Subgroup.mul_mem _ b2.2 (Subgroup.inv_mem _ b1.2)⟩
       rw [z1q, mem_bot] at z1R
       have ha : a1 = a2 := ext (inv_mul_eq_one.mp z1R).symm
       subst ha
       have hb : b1 = b2 := ext (mul_left_cancel heq)
       exact Prod.ext rfl hb
     have z1M : card (q0x ρU χ1 × q0x ρU χ2) ≤ card V :=
       card_le_card_of_injective z31 z1s
     rw [card_prod, hrc, zp, z03] at z1M
     norm_num at z1M
   · exact (zo (eq_top_of_card_eq _ (hrc.trans z03.symm))).elim
 have zp : card (q0x ρU χ2) = 3 := (z0E g1 χ1).trans zm
 have z13χ3 : ∃ g2 : L, z3 g2 χ1 ≠ χ1 ∧ z3 g2 χ1 ≠ χ2 := by
   by_contra! z0q
   let z1 : Subgroup V :=
     { carrier := {v : V | ∃ a ∈ q0x ρU χ1, ∃ b ∈ q0x ρU χ2, v = a * b}
       one_mem' := ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (mul_one 1).symm⟩
       mul_mem' := by
         rintro _ _ ⟨a1, ha1, b1, hb1, rfl⟩ ⟨a2, ha2, b2, hb2, rfl⟩
         refine ⟨a1 * a2, Subgroup.mul_mem _ ha1 ha2, b1 * b2, Subgroup.mul_mem _ hb1 hb2, ?_⟩
         ac_rfl
       inv_mem' := by
         rintro _ ⟨a, ha, b, hb, rfl⟩
         refine ⟨a⁻¹, Subgroup.inv_mem _ ha, b⁻¹, Subgroup.inv_mem _ hb, ?_⟩
         rw [mul_inv_rev, mul_comm] }
   have z09 : z1 ≠ ⊥ := by
     intro hb
     have hm : e1 ∈ z1 := ⟨e1, z0Oχ1, 1, Subgroup.one_mem _, (mul_one e1).symm⟩
     exact z0Q (mem_bot.mp (hb ▸ hm))
   have z08 : card z1 ≤ 9 := by
     let z8 : q0x ρU χ1 × q0x ρU χ2 → z1 := fun p =>
       ⟨p.1.1 * p.2.1, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩
     have z2o : Function.Surjective z8 := by
       rintro ⟨_, a, ha, b, hb, rfl⟩
       exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
     exact (Nat.card_le_card_of_surjective z8 z2o).trans
       (by rw [card_prod, zm, zp])
   have z0a : z1 ≠ ⊤ := by
     intro ht; rw [ht, card_top, z03] at z08; omega
   have z07 : ∀ g : L, ∀ v ∈ z1, ρ g v ∈ z1 := by
     rintro g _ ⟨a, ha, b, hb, rfl⟩
     rw [map_mul]
     have ha' : ρ g a ∈ z1 := by
       have hm := (z1Q g χ1 a).mp ha
       by_cases h1 : z3 g χ1 = χ1
       · rw [h1] at hm; exact ⟨ρ g a, hm, 1, Subgroup.one_mem _, (mul_one _).symm⟩
       · rw [z0q g h1] at hm; exact ⟨1, Subgroup.one_mem _, ρ g a, hm, (one_mul _).symm⟩
     have hb' : ρ g b ∈ z1 := by
       have hm := (z1Q g χ2 b).mp hb
       have z1U : z3 g χ2 = z3 (g * g1) χ1 := (z0j g g1 χ1).symm
       rw [z1U] at hm
       by_cases h1 : z3 (g * g1) χ1 = χ1
       · rw [h1] at hm; exact ⟨ρ g b, hm, 1, Subgroup.one_mem _, (mul_one _).symm⟩
       · rw [z0q (g * g1) h1] at hm; exact ⟨1, Subgroup.one_mem _, ρ g b, hm, (one_mul _).symm⟩
     exact z1.mul_mem ha' hb'
   rcases q1g hV3 z03 zG z2f zc ρ hρ z1 z07 with hb | ht
   · exact z09 hb
   · exact z0a ht
 obtain ⟨g2, hχ31, hχ32⟩ := z13χ3
 let χ3 := z3 g2 χ1
 have zq : card (q0x ρU χ3) = 3 := (z0E g2 χ1).trans zm
 have z1K : ∀ (χ : U → Bool) (u : U) (b0 : Bool) {v : V},
     v ∈ q0x ρU χ → q1p (ρU u) b0 v ∈ q0x ρU χ := by
   intro χ u b0 v hv
   dsimp [q1p]
   rw [hv u]
   cases χ u <;> cases b0
   · dsimp; rw [mul_inv_cancel]; exact Subgroup.one_mem _
   · dsimp; exact Subgroup.mul_mem _ hv hv
   · dsimp; rw [inv_inv]; exact Subgroup.mul_mem _ hv hv
   · dsimp; rw [mul_inv_cancel]; exact Subgroup.one_mem _
 let z30 : (q0x ρU χ1 × q0x ρU χ2 × q0x ρU χ3) →* V :=
   { toFun := fun p => p.1.1 * p.2.1.1 * p.2.2.1
     map_one' := by simp
     map_mul' := fun p q => by dsimp; ac_rfl }
 have z1T : Function.Bijective z30 := by
   have z1r : Function.Injective z30 := by
     rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
     rintro ⟨a, b, c⟩ z0h
     change a.1 * b.1 * c.1 = 1 at z0h
     have z0Y : ∃ u : U, χ1 u ≠ χ2 u := by by_contra! h; exact hχ12 (funext h)
     have z0Z : ∃ u : U, χ1 u ≠ χ3 u := by by_contra! h; exact hχ31 (funext h).symm
     have z11 : ∃ u : U, χ2 u ≠ χ3 u := by by_contra! h; exact hχ32 (funext h).symm
     obtain ⟨u12, z2D⟩ := z0Y
     obtain ⟨u13, z2E⟩ := z0Z
     obtain ⟨u23, z2G⟩ := z11
     have hc1 : c.1 = 1 := by
       have hk1 := congrArg (q1p (ρU u13) (χ1 u13)) z0h
       rw [map_one, map_mul, map_mul, q1r ρU χ1 u13 a.2, one_mul,
         q1q ρU χ3 u13 (χ1 u13) z2E.symm c.2] at hk1
       have hk2 := congrArg (q1p (ρU u23) (χ2 u23)) hk1
       rw [map_one, map_mul, q1r ρU χ2 u23 (z1K χ2 u13 (χ1 u13) b.2), one_mul,
         q1q ρU χ3 u23 (χ2 u23) z2G.symm (Subgroup.pow_mem _ c.2 2)] at hk2
       calc c.1 = c.1 ^ 3 * c.1 := by rw [hV3 c.1, one_mul]
         _ = (c.1 ^ 2) ^ 2 := by group
         _ = 1 := hk2
     have hb1 : b.1 = 1 := by
       rw [hc1, mul_one] at z0h
       have hk1 := congrArg (q1p (ρU u12) (χ1 u12)) z0h
       rw [map_one, map_mul, q1r ρU χ1 u12 a.2, one_mul,
         q1q ρU χ2 u12 (χ1 u12) z2D.symm b.2] at hk1
       calc b.1 = b.1 ^ 3 * (b.1 ^ 2)⁻¹ := by group
         _ = 1 := by rw [hV3 b.1, hk1, inv_one, mul_one]
     have ha1 : a.1 = 1 := by rw [hb1, hc1, mul_one, mul_one] at z0h; exact z0h
     exact Prod.ext (ext ha1) (Prod.ext (ext hb1) (ext hc1))
   rw [Fintype.bijective_iff_injective_and_card]
   refine ⟨z1r, ?_⟩
   rw [← card_eq_fintype_card, ← card_eq_fintype_card, card_prod, card_prod,
     zm, zp, zq, z03]
 have z0rχ : ∀ χ : U → Bool, q0x ρU χ ≠ ⊥ → χ = χ1 ∨ χ = χ2 ∨ χ = χ3 := by
   intro χ hne
   by_contra! z20
   rcases z20 with ⟨hn1, hn2, hn3⟩
   obtain ⟨w, hw1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := q0x ρU χ)).mp hne
   have z2T : w.1 ≠ 1 := fun h => hw1 (ext h)
   obtain ⟨⟨a, b, c⟩, z0h⟩ := z1T.surjective w.1
   change a.1 * b.1 * c.1 = w.1 at z0h
   have z0X : ∃ u : U, χ1 u ≠ χ u := by by_contra! h; exact hn1 (funext h).symm
   have z10 : ∃ u : U, χ2 u ≠ χ u := by by_contra! h; exact hn2 (funext h).symm
   have z12 : ∃ u : U, χ3 u ≠ χ u := by by_contra! h; exact hn3 (funext h).symm
   obtain ⟨u1, hu1⟩ := z0X
   obtain ⟨u2, hu2⟩ := z10
   obtain ⟨u3, hu3⟩ := z12
   have hk1 := congrArg (q1p (ρU u1) (χ1 u1)) z0h
   rw [map_mul, map_mul, q1r ρU χ1 u1 a.2, one_mul,
     q1q ρU χ u1 (χ1 u1) hu1.symm w.2] at hk1
   have hk2 := congrArg (q1p (ρU u2) (χ2 u2)) hk1
   rw [map_mul, q1r ρU χ2 u2 (z1K χ2 u1 (χ1 u1) b.2), one_mul,
     q1q ρU χ u2 (χ2 u2) hu2.symm (Subgroup.pow_mem _ w.2 2)] at hk2
   have hk3 := congrArg (q1p (ρU u3) (χ3 u3)) hk2
   rw [q1r ρU χ3 u3 (z1K χ3 u2 (χ2 u2) (z1K χ3 u1 (χ1 u1) c.2)),
     q1q ρU χ u3 (χ3 u3) hu3.symm (Subgroup.pow_mem _ (Subgroup.pow_mem _ w.2 2) 2)] at hk3
   have z2R : w.1 ^ 2 = 1 := by
     calc w.1 ^ 2 = (w.1 ^ 3) ^ 2 * w.1 ^ 2 := by rw [hV3 w.1, one_pow, one_mul]
       _ = ((w.1 ^ 2) ^ 2) ^ 2 := by group
       _ = 1 := hk3.symm
   have z2S : w.1 = 1 := by
     calc w.1 = w.1 ^ 3 * (w.1 ^ 2)⁻¹ := by group
       _ = 1 := by rw [hV3 w.1, z2R, inv_one, mul_one]
   exact z2T z2S
 let z2X (χ : U → Bool) : Fin 3 :=
   if χ = χ1 then 0 else if χ = χ2 then 1 else 2
 let z6 (i : Fin 3) : U → Bool :=
   if i = 0 then χ1 else if i = 1 then χ2 else χ3
 have z0G : Function.Injective z6 := by
   intro i j hij
   fin_cases i <;> fin_cases j <;> simp only [z6] at hij
   all_goals first
     | rfl
     | exact (hχ12 (by simpa using hij)).elim
     | exact (hχ12 (by simpa using hij.symm)).elim
     | exact (hχ31 (by simpa using hij)).elim
     | exact (hχ31 (by simpa using hij.symm)).elim
     | exact (hχ32 (by simpa using hij)).elim
     | exact (hχ32 (by simpa using hij.symm)).elim
 have z1o : ∀ i : Fin 3, z2X (z6 i) = i := by
   intro i
   fin_cases i
   · change z2X χ1 = 0; dsimp [z2X]; rw [if_pos rfl]
   · change z2X χ2 = 1; dsimp [z2X]; rw [if_neg hχ12.symm, if_pos rfl]
   · change z2X χ3 = 2; dsimp [z2X]; rw [if_neg hχ31, if_neg hχ32]
 have z0F : ∀ χ : U → Bool, q0x ρU χ ≠ ⊥ → z6 (z2X χ) = χ := by
   intro χ hne
   rcases z0rχ χ hne with rfl | rfl | rfl
   · exact congrArg z6 (z1o 0)
   · exact congrArg z6 (z1o 1)
   · exact congrArg z6 (z1o 2)
 have zs : ∀ i : Fin 3, card (q0x ρU (z6 i)) = 3 := by
   intro i
   fin_cases i
   · exact zm
   · exact zp
   · exact zq
 have zt : ∀ i : Fin 3, q0x ρU (z6 i) ≠ ⊥ := by
   intro i hb
   have hc := zs i
   rw [hb, card_bot] at hc
   omega
 have z0p : ∀ (g : L) (i : Fin 3), q0x ρU (z3 g (z6 i)) ≠ ⊥ := by
   intro g i hb
   have hc := z0E g (z6 i)
   rw [hb, card_bot] at hc
   exact zt i (card_eq_one.mp hc.symm)
 have z13σ : ∃ σ : L →* Equiv.Perm (Fin 3),
     ∀ (g : L) (i : Fin 3), z6 (σ g i) = z3 g (z6 i) := by
   refine ⟨{
     toFun := fun g =>
       { toFun := fun i => z2X (z3 g (z6 i))
         invFun := fun i => z2X (z3 g⁻¹ (z6 i))
         left_inv := fun i => by
           dsimp
           rw [z0F _ (z0p g i), ← z0j, inv_mul_cancel, z0k, z1o]
         right_inv := fun i => by
           dsimp
           rw [z0F _ (z0p g⁻¹ i), ← z0j, mul_inv_cancel, z0k, z1o] }
     map_one' := by
       refine Equiv.ext fun i => ?_
       change z2X (z3 1 (z6 i)) = i
       rw [z0k, z1o]
     map_mul' := fun x y => by
       refine Equiv.ext fun i => ?_
       change z2X (z3 (x * y) (z6 i)) = z2X (z3 x (z6 (z2X (z3 y (z6 i)))))
       rw [z0F _ (z0p y i), z0j] }, ?_⟩
   exact fun g i => z0F _ (z0p g i)
 obtain ⟨σ, hσ_spec⟩ := z13σ
 have zWσ : U ≤ σ.ker := by
   intro u hu
   rw [MonoidHom.mem_ker]
   refine Equiv.ext fun i => ?_
   apply z0G
   rw [hσ_spec u i]
   ext u'
   dsimp [z3]
   congr 1; apply ext; dsimp
   have hc := zS u⁻¹ (U.inv_mem hu) u'.1 u'.2
   rw [hc, inv_mul_cancel_right]
 have z1Iσ_exp2 : ∀ k ∈ σ.ker, k ^ 2 = 1 := by
   intro k hk
   apply hρ
   rw [map_pow, map_one]
   have z29 : ∀ i : Fin 3, ∀ v ∈ q0x ρU (z6 i), (ρ k (ρ k v)) = v := by
     intro i v hv
     have hi : σ k i = i := by rw [MonoidHom.mem_ker.mp hk]; rfl
     have z0n : z3 k (z6 i) = z6 i := by rw [← hσ_spec k i, hi]
     have z2m : ∀ w ∈ q0x ρU (z6 i), ρ k w ∈ q0x ρU (z6 i) := by
       intro w hw; have := (z1Q k (z6 i) w).mp hw; rwa [z0n] at this
     have z2n : ∀ w ∈ q0x ρU (z6 i), ρ k⁻¹ w ∈ q0x ρU (z6 i) := by
       intro w hw
       have z1F : k⁻¹ ∈ σ.ker := Subgroup.inv_mem _ hk
       have hi' : σ k⁻¹ i = i := by rw [MonoidHom.mem_ker.mp z1F]; rfl
       have z0o : z3 k⁻¹ (z6 i) = z6 i := by rw [← hσ_spec k⁻¹ i, hi']
       have := (z1Q k⁻¹ (z6 i) w).mp hw; rwa [z0o] at this
     let α_i : MulAut (q0x ρU (z6 i)) :=
       { toFun := fun w => ⟨ρ k w.1, z2m w.1 w.2⟩
         invFun := fun w => ⟨ρ k⁻¹ w.1, z2n w.1 w.2⟩
         left_inv := fun w => ext (by
           change (ρ k⁻¹ * ρ k) w.1 = w.1
           rw [← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
         right_inv := fun w => ext (by
           change (ρ k * ρ k⁻¹) w.1 = w.1
           rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
         map_mul' := fun x y => ext (map_mul (ρ k) x.1 y.1) }
     have z2l := (q1x (zs i)).2 α_i
     exact congrArg val (congrArg (fun f => f ⟨v, hv⟩) z2l)
   ext v
   obtain ⟨⟨a, b, c⟩, rfl⟩ := z1T.surjective v
   change ρ k (ρ k (a.1 * b.1 * c.1)) = a.1 * b.1 * c.1
   rw [map_mul, map_mul, map_mul, map_mul,
     z29 0 a.1 a.2, z29 1 b.1 b.2, z29 2 c.1 c.2]
 have z1Iσ_eq_U : σ.ker = U := by
   apply le_antisymm _ zWσ
   have z1J : IsPGroup 2 σ.ker := fun k => ⟨1, ext (by rw [pow_one]; exact z1Iσ_exp2 k.1 k.2)⟩
   let fU := mk' U
   have z0x := z1O (σ.ker.map fU) (σ.normal_ker.map fU (M6 U)) (z1J.map fU)
   intro k hk
   have h1 : fU k = 1 := by
     have hm : fU k ∈ σ.ker.map fU := ⟨k, hk, rfl⟩
     rwa [z0x, mem_bot] at hm
   exact (eq_one_iff k).mp h1
 have zV : card U ≤ 8 := by
   let z7 : U → Bool × Bool × Bool := fun u => (χ1 u, χ2 u, χ3 u)
   have z1u : Function.Injective z7 := by
     intro u1 u2 hev
     injection hev with h1 h23
     injection h23 with h2 h3
     apply ext; apply hρ
     ext v
     obtain ⟨⟨a, b, c⟩, rfl⟩ := z1T.surjective v
     change ρ u1.1 (a.1 * b.1 * c.1) = ρ u2.1 (a.1 * b.1 * c.1)
     rw [map_mul, map_mul, map_mul, map_mul,
       a.2 u1, a.2 u2, b.2 u1, b.2 u2, c.2 u1, c.2 u2, h1, h2, h3]
   exact (card_le_card_of_injective z7 z1u).trans (by simp)
 have zQ : card U = 4 ∨ card U = 8 := by
   obtain ⟨j, hj⟩ := zX
   have z1z : 2 ≤ j := by
     by_contra! hlt
     interval_cases j <;> omega
   have z1A : j ≤ 3 := by
     by_contra! hgt
     have : 16 ≤ 2 ^ j := pow_le_pow_right (by decide : 0 < 2) hgt
     omega
   interval_cases j
   · exact Or.inl hj
   · exact Or.inr hj
 have zC : card (L ⧸ U) ∣ 6 := by
   have heq : card (L ⧸ U) = card σ.range := by
     rw [← z1Iσ_eq_U]
     exact card_congr (quotientKerEquivRange σ).toEquiv
   rw [heq]
   have hd := card_subgroup_dvd_card σ.range
   have hc6 : card (Equiv.Perm (Fin 3)) = 6 := by
     rw [card_perm, card_fin]; rfl
   rwa [hc6] at hd
 have zb : 2 ∣ card (L ⧸ U) := by
   obtain ⟨c, z0D⟩ := exists_prime_orderOf_dvd_card' 3 zc
   obtain ⟨r, hr⟩ := isConj_iff.mp (z2f c 2 (by rw [z0D]; decide))
   let fU := mk' U
   have z0C : fU c ≠ 1 := by
     intro h1
     have hcU : c ∈ U := (eq_one_iff c).mp h1
     have hd : orderOf c ∣ card U := Subgroup.orderOf_dvd_natCard U hcU
     rcases zQ with h4 | h8 <;> rw [z0D] at hd <;> omega
   have z2c : fU r * fU c * (fU r)⁻¹ = (fU c) ^ 2 := by
     rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hr]
   by_contra z21
   have zD : card (L ⧸ U) = 3 := by
     obtain ⟨k, hk⟩ := zf
     have z1H : 0 < k := by
       rcases Nat.eq_zero_or_pos k with rfl | hp
       · rw [mul_zero] at hk; exact (card_pos.ne' hk).elim
       · exact hp
     have z1G : k ≤ 2 := by
       have := le_of_dvd (by decide) zC; omega
     interval_cases k
     · omega
     · exfalso; apply z21; omega
   let _ : IsCyclic (L ⧸ U) := isCyclic_of_prime_card zD
   let _ : CommGroup (L ⧸ U) := IsCyclic.commGroup
   rw [mul_comm (fU r) (fU c), mul_inv_cancel_right] at z2c
   have z0B : fU c = 1 := mul_left_cancel (a := fU c) (by simpa [pow_two] using z2c.symm)
   exact z0C z0B
 have zB : card (L ⧸ U) = 6 := by
   have zi : 6 ∣ card (L ⧸ U) :=
     (by decide : (2 : ℕ).Coprime 3).mul_dvd_of_dvd_of_dvd zb zf
   exact Nat.dvd_antisymm zC zi
 have zE : card L = 6 * card U := by
   have hm := U.card_mul_index
   rw [index_eq_card, zB, mul_comm] at hm
   exact hm.symm
 have z9 : 24 ∣ card L := by
   rcases zQ with h4 | h8 <;> rw [zE]
   · rw [h4]
   · rw [h8]; decide
 have z22 : ¬ 9 ∣ card L := by
   rcases zQ with h4 | h8 <;> rw [zE]
   · rw [h4]; decide
   · rw [h8]; decide
 refine ⟨z03, z9, z22, ?_⟩
 intro P
 have zP : U ≤ (P : Subgroup L) := zM.le_sylow_of_normal P
 let E : Subgroup P := U.subgroupOf (P : Subgroup L)
 have zr : card E = card U :=
   card_congr (subgroupOfEquivOfLe zP).toEquiv
 have zH : card P = 2 * card U := by
   obtain ⟨s, hs⟩ := P.isPGroup'.exists_card_eq
   rcases zQ with h4 | h8
   · have zz : card L = 2 ^ 3 * 3 := by rw [zE, h4]; rfl
     have hd1 : 2 ^ 3 ∣ 2 ^ s := hs ▸ P.pow_dvd_card_of_pow_dvd_card (zz ▸ dvd_mul_right _ _)
     have hd2 : 2 ^ s ∣ 2 ^ 3 :=
       ((by decide : (2 : ℕ).Coprime 3).pow_left s).dvd_of_dvd_mul_right
         (zz ▸ hs ▸ card_subgroup_dvd_card _)
     rw [hs, Nat.dvd_antisymm hd2 hd1, h4]; rfl
   · have zA : card L = 2 ^ 4 * 3 := by rw [zE, h8]; rfl
     have hd1 : 2 ^ 4 ∣ 2 ^ s := hs ▸ P.pow_dvd_card_of_pow_dvd_card (zA ▸ dvd_mul_right _ _)
     have hd2 : 2 ^ s ∣ 2 ^ 4 :=
       ((by decide : (2 : ℕ).Coprime 3).pow_left s).dvd_of_dvd_mul_right
         (zA ▸ hs ▸ card_subgroup_dvd_card _)
     rw [hs, Nat.dvd_antisymm hd2 hd1, h8]; rfl
 have zu : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a :=
   fun a ha b hb => ext (zS a.1 ha b.1 hb)
 have zv : ∀ a ∈ E, a ^ 2 = 1 :=
   fun a ha => ext (zT a.1 ha)
 refine ⟨E, zu, zv, by rw [zH, zr], ?_⟩
 have zx : E ≠ ⊤ := by
   intro ht
   have hc : card E = card P := by rw [ht, card_top]
   rw [zH, zr] at hc
   have := card_pos (α := U); omega
 obtain ⟨t, htE⟩ : ∃ t : P, t ∉ E := by
   by_contra! z0q; exact zx (eq_top_iff.mpr fun x _ => z0q x)
 have htU : t.1 ∉ U := htE
 have hσt_ne1 : σ t.1 ≠ 1 := by
   intro h1
   have hk : t.1 ∈ σ.ker := MonoidHom.mem_ker.mpr h1
   rw [z1Iσ_eq_U] at hk
   exact htU hk
 have hσt_sq : (σ t.1) ^ 2 = 1 := by
   obtain ⟨k, hk⟩ := P.isPGroup' t
   have z27 : (σ t.1) ^ 2 ^ k = 1 := by
     rw [← map_pow]
     have z2x : t.1 ^ 2 ^ k = 1 := congrArg val hk
     rw [z2x, map_one]
   have hd1 : orderOf (σ t.1) ∣ 2 ^ k := M3 z27
   have hd2 : orderOf (σ t.1) ∣ 6 := by
     have hc6 : card (Equiv.Perm (Fin 3)) = 6 := by rw [card_perm, card_fin]; rfl
     exact hc6 ▸ orderOf_dvd_natCard (σ t.1)
   obtain ⟨j, _, hjo⟩ := (Nat.dvd_prime_pow prime_two).mp hd1
   rcases j with _ | _ | j
   · rw [pow_zero] at hjo; rw [orderOf_eq_one_iff.mp hjo, one_pow]
   · rw [pow_one] at hjo
     have h2 := M4 (σ t.1)
     rwa [hjo] at h2
   · exfalso
     have zh : 4 ∣ 2 ^ (j + 2) := ⟨2 ^ j, by ring⟩
     have zg : 4 ∣ 6 := zh.trans (hjo ▸ hd2)
     exact absurd zg (by decide)
 have z14 : ∃ t0 : P, t0 ∉ E ∧ t0 ^ 2 = 1 := by
   by_cases ht2 : t ^ 2 = 1
   · exact ⟨t, htE, ht2⟩
   ·
     obtain ⟨ia, ib, ic, hab, hac, hbc, z0K, hσa, hσb, hσc⟩ :=
       q25 (σ t.1) hσt_ne1 hσt_sq
     have z0H : z6 ia ≠ z6 ib := fun h => hab (z0G h)
     have z15 : ∃ u : U, z6 ia u ≠ z6 ib u := by
       by_contra! z0q; exact z0H (funext z0q)
     obtain ⟨u, z2I⟩ := z15
     let e : P := ⟨u.1, zP u.2⟩
     have heE : e ∈ E := u.2
     refine ⟨t * e, fun hmem => htE (by
       have h := E.mul_mem hmem (E.inv_mem heE)
       rwa [mul_inv_cancel_right] at h), ?_⟩
     apply ext
     change (t.1 * u.1) ^ 2 = 1
     apply hρ
     rw [map_pow, map_one]
     let g0 : L := t.1 * u.1
     have hσ_g0 : σ g0 = σ t.1 := by
       dsimp [g0]
       rw [map_mul, show σ u.1 = 1 from MonoidHom.mem_ker.mp (zWσ u.2), mul_one]
     have z1b : ∀ v ∈ q0x ρU (z6 ic), ρ g0 (ρ g0 v) = v := by
       intro v hv
       have z0l : z3 g0 (z6 ic) = z6 ic := by
         rw [← hσ_spec g0 ic, hσ_g0, hσc]
       have z0m : z3 g0⁻¹ (z6 ic) = z6 ic := by
         have hσ_inv : σ g0⁻¹ ic = ic := by
           rw [map_inv, hσ_g0]
           have : (σ t.1)⁻¹ = σ t.1 := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hσt_sq)
           rw [this, hσc]
         rw [← hσ_spec g0⁻¹ ic, hσ_inv]
       let α_c : MulAut (q0x ρU (z6 ic)) :=
         { toFun := fun w => ⟨ρ g0 w.1, by
             have hm := (z1Q g0 (z6 ic) w.1).mp w.2
             rwa [z0l] at hm⟩
           invFun := fun w => ⟨ρ g0⁻¹ w.1, by
             have hm := (z1Q g0⁻¹ (z6 ic) w.1).mp w.2
             rwa [z0m] at hm⟩
           left_inv := fun w => ext (by
             change (ρ g0⁻¹ * ρ g0) w.1 = w.1
             rw [← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
           right_inv := fun w => ext (by
             change (ρ g0 * ρ g0⁻¹) w.1 = w.1
             rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
           map_mul' := fun x y => ext (map_mul (ρ g0) x.1 y.1) }
       have z2l := (q1x (zs ic)).2 α_c
       exact congrArg val (congrArg (fun f => f ⟨v, hv⟩) z2l)
     have z2t : t.1 ^ 2 ∈ U := by
       rw [← z1Iσ_eq_U, MonoidHom.mem_ker, map_pow, hσt_sq]
     have z2u : ∀ v ∈ q0x ρU (z6 ia), ρ t.1 (ρ t.1 v) = v⁻¹ := by
       by_cases z0I : z6 ia ⟨t.1 ^ 2, z2t⟩ = true
       · intro v hv
         have h := hv ⟨t.1 ^ 2, z2t⟩
         dsimp [ρU] at h
         rw [z0I, if_pos rfl, pow_two, map_mul, MulAut.mul_apply] at h
         exact h
       · exfalso
         apply ht2
         apply ext
         change t.1 ^ 2 = 1
         apply hρ
         rw [map_pow, map_one]
         have z16 : z6 ia ⟨t.1 ^ 2, z2t⟩ = false := Bool.eq_false_iff.mpr z0I
         have z1f : ∀ v ∈ q0x ρU (z6 ia), ρ t.1 (ρ t.1 v) = v := by
           intro v hv
           have h := hv ⟨t.1 ^ 2, z2t⟩
           dsimp [ρU] at h
           rw [z16, if_neg Bool.false_ne_true, pow_two, map_mul, MulAut.mul_apply] at h
           exact h
         have z1g : ∀ v ∈ q0x ρU (z6 ib), ρ t.1 (ρ t.1 v) = v := by
           intro v hv
           have z2A : ρ t.1 v ∈ q0x ρU (z6 ia) := by
             have hm := (z1Q t.1 (z6 ib) v).mp hv
             rwa [← hσ_spec t.1 ib, hσb] at hm
           have h3 := z1f (ρ t.1 v) z2A
           exact (ρ t.1).injective h3
         have z1h : ∀ v ∈ q0x ρU (z6 ic), ρ t.1 (ρ t.1 v) = v := by
           intro v hv
           have z0l : z3 t.1 (z6 ic) = z6 ic := by rw [← hσ_spec t.1 ic, hσc]
           have z0m : z3 t.1⁻¹ (z6 ic) = z6 ic := by
             have hσ_inv : σ t.1⁻¹ ic = ic := by
               rw [map_inv]
               have : (σ t.1)⁻¹ = σ t.1 := inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hσt_sq)
               rw [this, hσc]
             rw [← hσ_spec t.1⁻¹ ic, hσ_inv]
           let α_tc : MulAut (q0x ρU (z6 ic)) :=
             { toFun := fun w => ⟨ρ t.1 w.1, by
                 have hm := (z1Q t.1 (z6 ic) w.1).mp w.2
                 rwa [z0l] at hm⟩
               invFun := fun w => ⟨ρ t.1⁻¹ w.1, by
                 have hm := (z1Q t.1⁻¹ (z6 ic) w.1).mp w.2
                 rwa [z0m] at hm⟩
               left_inv := fun w => ext (by
                 change (ρ t.1⁻¹ * ρ t.1) w.1 = w.1
                 rw [← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
               right_inv := fun w => ext (by
                 change (ρ t.1 * ρ t.1⁻¹) w.1 = w.1
                 rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
               map_mul' := fun x y => ext (map_mul (ρ t.1) x.1 y.1) }
           have z2l := (q1x (zs ic)).2 α_tc
           exact congrArg val (congrArg (fun f => f ⟨v, hv⟩) z2l)
         have z1c : ∀ i : Fin 3, ∀ v ∈ q0x ρU (z6 i), ρ t.1 (ρ t.1 v) = v := by
           intro i
           rcases z0K i with rfl | rfl | rfl
           · exact z1f
           · exact z1g
           · exact z1h
         ext v
         obtain ⟨⟨a, b, c⟩, rfl⟩ := z1T.surjective v
         change ρ t.1 (ρ t.1 (a.1 * b.1 * c.1)) = a.1 * b.1 * c.1
         rw [map_mul (ρ t.1), map_mul (ρ t.1), map_mul (ρ t.1), map_mul (ρ t.1),
           z1c 0 a.1 a.2, z1c 1 b.1 b.2, z1c 2 c.1 c.2]
     have z18 : ∀ v ∈ q0x ρU (z6 ia), ρ g0 (ρ g0 v) = v := by
       intro v hv
       have huv : ρ u.1 v = if z6 ia u then v⁻¹ else v := hv u
       have z2B : ρ t.1 v ∈ q0x ρU (z6 ib) := by
         have hm := (z1Q t.1 (z6 ia) v).mp hv
         rwa [← hσ_spec t.1 ia, hσa] at hm
       have z2L : ρ u.1 (ρ t.1 v) = if z6 ib u then (ρ t.1 v)⁻¹ else ρ t.1 v := z2B u
       dsimp [g0]
       rw [map_mul, MulAut.mul_apply, MulAut.mul_apply, huv]
       cases hca : z6 ia u <;> cases hcb : z6 ib u
       · exact (z2I (hca.trans hcb.symm)).elim
       · dsimp
         rw [z2L, if_pos hcb, map_inv, z2u v hv, inv_inv]
       · dsimp
         rw [map_inv, map_inv, z2L, if_neg (by rw [hcb]; decide), map_inv, z2u v hv, inv_inv]
       · exact (z2I (hca.trans hcb.symm)).elim
     have z1a : ∀ v ∈ q0x ρU (z6 ib), ρ g0 (ρ g0 v) = v := by
       intro v hv
       have z1j : ρ g0 v ∈ q0x ρU (z6 ia) := by
         have hm := (z1Q g0 (z6 ib) v).mp hv
         rwa [← hσ_spec g0 ib, hσ_g0, hσb] at hm
       exact (ρ g0).injective (z18 (ρ g0 v) z1j)
     have z19 : ∀ i : Fin 3, ∀ v ∈ q0x ρU (z6 i), ρ g0 (ρ g0 v) = v := by
       intro i
       rcases z0K i with rfl | rfl | rfl
       · exact z18
       · exact z1a
       · exact z1b
     ext v
     obtain ⟨⟨a, b, c⟩, rfl⟩ := z1T.surjective v
     change ρ g0 (ρ g0 (a.1 * b.1 * c.1)) = a.1 * b.1 * c.1
     rw [map_mul (ρ g0), map_mul (ρ g0), map_mul (ρ g0), map_mul (ρ g0),
       z19 0 a.1 a.2, z19 1 b.1 b.2, z19 2 c.1 c.2]
 obtain ⟨t0, z2p, z2r⟩ := z14
 have zw : E.index = 2 := by
   have hm := E.card_mul_index
   rw [zH, zr, mul_comm] at hm
   exact Nat.eq_of_mul_eq_mul_right card_pos hm
 let _ : E.Normal := normal_of_index_eq_two zw
 let _ : Fintype (P ⧸ E) := Fintype.ofFinite (P ⧸ E)
 intro B _ f p
 by_cases hpE : p ∈ E
 · rw [← map_pow, zv p hpE, map_one]
 ·
   have zI : card (P ⧸ E) = 2 := by rwa [← index_eq_card]
   let qE := mk' E
   have z26 : qE p ≠ 1 := fun h1 => hpE ((eq_one_iff p).mp h1)
   have z2q : qE t0 ≠ 1 := fun h1 => z2p ((eq_one_iff t0).mp h1)
   have zL : card {q : P ⧸ E // q ≠ 1} = 1 := by
     rw [card_eq_fintype_card]
     have h := Fintype.card_subtype_compl (fun q : P ⧸ E => q = 1)
     have zJ : Fintype.card (P ⧸ E) = 2 := by rwa [← card_eq_fintype_card]
     simpa only [Fintype.card_unique, zJ] using h
   let _ : Subsingleton {q : P ⧸ E // q ≠ 1} := Finite.card_le_one_iff_subsingleton.mp zL.le
   have z2b : qE t0 = qE p :=
     congrArg val (Subsingleton.elim (⟨qE t0, z2q⟩ : {q : P ⧸ E // q ≠ 1}) ⟨qE p, z26⟩)
   have z0T : t0⁻¹ * p ∈ E := eq.mp z2b
   have z25 : p = t0 * (t0⁻¹ * p) := by group
   rw [z25, map_mul, mul_pow, ← map_pow, z2r, map_one, one_mul,
     ← map_pow, zv _ z0T, map_one]
end TwentySevenIrreducibleAndSylow
end OMA.N7
namespace OMA.N8
open ConjugacyClassSizes
open OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2
open OMA.N4
lemma q05 {G:Type*} [Group G] (P:Subgroup G)
  (w:P) (hw:centralizer ({(w:G)}:Set G) ≤ P) :
  card (centralizer ({w}:Set P)) =
   card (centralizer ({(w:G)}:Set G)):=by
 let C:=centralizer ({(w:G)}:Set G)
 have he:centralizer ({w}:Set P)=C.subgroupOf P:=by
  ext a;change a∈centralizer ({w}:Set P)↔(a:G)∈centralizer {(w:G)};simp only [mem_centralizer_singleton_iff];exact ⟨fun h=>congrArg val h,fun h=>ext h⟩
 rw [he]
 exact card_congr (subgroupOfEquivOfLe hw).toEquiv
lemma q22
   (linear:q03)
   {G:Type} [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G]
   (h:HasDistinctConjClassSizes G)
   (hs:∃ a b c:ℕ,card G=2^a*3^b*5^c) (z2:3600∣card G)
   (za:∀ g:G,card (centralizer ({g}:Set G))≠6 ∧
     card (centralizer ({g}:Set G))≠10)
   (zw:∀(g:G) (k:ℕ),card (centralizer ({g}:Set G))≠3^(k+1)*5)
   {x:G} (hx:orderOf x=9) (hc:card (centralizer ({x}:Set G))=9)
   (N0:Subgroup G) [N0.Normal] (ze:¬ 3∣card N0) :
   ∃(N:Subgroup G) (_:N.Normal),
     N0 ≤ N∧¬ 3∣card N∧5∣card N ∧
     ∃(Q:Subgroup (G⧸N)) (_:Q.Normal),
       IsPGroup 3 Q ∧
       mk' N x∉Q ∧
       card (Q⧸q26 Q)=27 ∧
       24∣card ((G⧸N)⧸Q) ∧
       ¬ 9∣card ((G⧸N)⧸Q) ∧
       648∣card (G⧸N) ∧
       q04 (G⧸N):=by
 classical
 let _:Fact (Nat.Prime 5):=⟨prime_five⟩;let _:Fact (Nat.Prime 3):=⟨prime_three⟩;let _:Fact (Nat.Prime 2):=⟨prime_two⟩
 obtain ⟨N,zi,zf,z3,zz⟩:=exists_maximal_normal_layer
   (fun n=>¬ 3∣n) (fun _ _=>prime_three.not_dvd_mul) N0 ze
 let _:N.Normal:=zi
 let H:=G⧸N;let _:Fintype H:=Fintype.ofFinite H;let f:=mk' N
 have zx:∀(N1:Subgroup G),N1.Normal → ¬ 3∣card N1 → N1 ≤ N:=by
   intro N1 zg z4;let W:=N1.map f;have zo:W.Normal:=zg.map f (M6 N);let φ:=f.comp N1.subtype
   have zE:φ.range=W:=by
     ext y;constructor
     · rintro ⟨a,rfl⟩;exact ⟨a.1,a.2,rfl⟩
     · rintro ⟨a,ha,rfl⟩;exact ⟨⟨a,ha⟩,rfl⟩
   have zs:card W∣card N1:=by
     rw [← zE, ← index_ker]
     exact ⟨card φ.ker,by rw [mul_comm];exact φ.ker.card_mul_index.symm⟩
   have z5:¬ 3∣card W:=fun hd=>z4 (hd.trans zs)
   have zp:=zz W zo z5;intro a ha;have zu:f a∈W:=⟨a,ha,rfl⟩;rw [zp,mem_bot] at zu;exact (eq_one_iff a).mp zu
 let F:Sylow 5 G:=default
 have zL:x^9=1:=hx ▸ M4 x
 have zc:(F:Subgroup G) ≤ N:=by
   intro s zG;obtain ⟨ks,zv⟩:=F.isPGroup'.exists_pow_pow_eq_one (⟨s,zG⟩:F)
   obtain ⟨N1,zg,z4,zH⟩ :=
     five_element_mem_normal_three_prime zL hc.le ⟨ks,congrArg val zv⟩
   exact zx N1 zg z4 zH
 have z7:5∣card G:=(by decide:5∣3600).trans z2
 have z6:5∣card F:=F.pow_dvd_card_of_pow_dvd_card (n:=1) (by simpa using z7)
 have z9:5∣card N:=z6.trans (card_dvd_of_le zc)
 have z8:¬ 5∣card H:=fun hd=>F.not_dvd_index
   (dvd_trans (show 5∣N.index by rwa [index_eq_card]) (index_dvd_of_le zc))
 have zD (p:ℕ) (hp:Nat.Prime p) (hd:p∣card H):p=2∨p=3:=by
   obtain ⟨a,b,c,he⟩:=hs;have hG:=hd.trans N.card_quotient_dvd_card;rw [he,hp.dvd_mul,hp.dvd_mul] at hG
   rcases hG with (h2 | h3) | h5
   · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2))
   · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h3))
   · have zt:=(Nat.prime_dvd_prime_iff_eq hp prime_five).mp (hp.dvd_of_dvd_pow h5)
     exact (z8 (zt ▸ hd)).elim
 obtain ⟨Q,zk,_,zl,zA⟩:=exists_maximal_normal_layer
   (fun n=>∃ j:ℕ,n=3^j)
   (by rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩;exact ⟨i+j,(pow_add _ _ _).symm⟩)
   (⊥:Subgroup H) ⟨0,card_bot⟩
 let _:Q.Normal:=zk
 have hQ:IsPGroup 3 Q:=IsPGroup.iff_card.mpr zl
 have zB (B:Subgroup (H⧸Q)) (hn:B.Normal) (hp:IsPGroup 3 B):B=⊥ :=
   zA B hn hp.exists_card_eq
 let M:Subgroup G:=Q.comap f
 have zh:N ≤ M:=fun n hn=>by
   change f n∈Q;rw [show f n=1 from (eq_one_iff n).mpr hn];exact Q.one_mem
 have zy:M.map f=Q :=
   Subgroup.map_comap_eq_self_of_surjective (M6 N) Q
 have zd:IsPGroup 3 (M.map f):=zy.symm ▸ hQ
 let πM:=mk' M;let πQ:=mk' Q
 let z0:(G⧸M) ≃* (H⧸Q) :=
   { toFun:=lift M (πQ.comp f) (fun m hm=>(eq_one_iff (f m)).mpr hm)
     invFun:=lift Q
       (lift N πM (fun n hn=>(eq_one_iff n).mpr (zh hn)))
       (fun q hq=>by
         obtain ⟨m,rfl⟩:=M6 N q
         exact (eq_one_iff m).mpr hq)
     left_inv:=fun z=>by obtain ⟨g,rfl⟩:=M6 M z;rfl
     right_inv:=fun z=>by
       obtain ⟨h0,rfl⟩:=M6 Q z;obtain ⟨g,rfl⟩:=M6 N h0
       rfl
     map_mul':=map_mul _ }
 have zj:∀ R:Subgroup (G⧸M),R.Normal → IsPGroup 3 R → R=⊥:=by
   intro R zn zm;have zq:=zB (R.map z0.toMonoidHom) (zn.map _ z0.surjective) (zm.map _);exact (Subgroup.map_eq_bot_iff_of_injective _ z0.injective).mp zq
 have zM:x∉M :=
   OMA.NineLayer.not_mem_three_layer h hs z2 za zw hx hc N M zh z3 zd zj
 have zK:f x∉Q:=zM
 have zI:(f x)^9=1:=by rw [← map_pow,zL,map_one]
 have zJ:card (centralizer ({f x}:Set H)) ≤ 9 :=
   (card_centralizer_quotient_le N x).trans hc.le
 have zF:GeneratorConjugacy H :=
   generatorConjugacy_quotient (fun v _ hv=>isConj_pow_of_coprime h v hv) N
 obtain ⟨zr,z1,zC,zb,shape⟩ :=
   q23 (@OMA.N5.faithful_action_on_quotient_phiThree)
     linear zD zz zF Q hQ zB zI zJ zK
 exact ⟨N,zi,zf,z3,z9,Q,zk,hQ,zK,zr,z1,zC,zb,shape⟩
lemma open4_of_linear_bound (linear:q03):OMA.N3.Open4:=by
 intro G _ _ _ _ h _ hs z0 z1 z9 x hx hc N0 z5 z4;let _:N0.Normal:=z5
 obtain ⟨N,z7,z6,_,_,_,_,_,_,_,_,_,z2,_⟩ :=
  q22 linear h hs z0 z1 z9 hx hc N0 z4
 let _:N.Normal:=z7
 have z3:648 ≤ card (G⧸N):=le_of_dvd card_pos z2;have z8:card N0 ≤ card N:=card_le_of_le z6;have hm:=N.card_mul_index;rw [index_eq_card] at hm
 nlinarith
lemma open23_of_linear_bound (linear:q03):OMA.N3.Open23:=by
 intro G _ _ _ _ h _ hs z2 z5 zC x hx hc z k zq
 classical
 let _:Fact (Nat.Prime 3):=⟨prime_three⟩
 obtain ⟨N,ze,_,z3,z4,Q,zk,hQ,zU,zr,_,zG,_,shape⟩ :=
   q22 linear h hs z2 z5 zC hx hc (⊥:Subgroup G)
     (by rw [card_bot];decide)
 let _:N.Normal:=ze
 let _:Q.Normal:=zk;let H:=G⧸N;let _:Fintype H:=Fintype.ofFinite H;let f:=mk' N;let u:=f x;have hx9:x^9=1:=hx ▸ M4 x
 have zQ:u^9=1:=by change (f x)^9=1;rw [← map_pow,hx9,map_one]
 have zV:orderOf u=9:=by
   have hd:orderOf u∣3^2:=M3 zQ;obtain ⟨j,hj,zA⟩:=(Nat.dvd_prime_pow prime_three).mp hd
   have z00:x^3∉N:=by
     intro zE
     have zH:orderOf (x^3)=3:=by rw [orderOf_pow,hx];decide
     have h1:orderOf (⟨x^3,zE⟩:N)=3:=(orderOf_mk _ zE).trans zH;exact z3 (h1 ▸ orderOf_dvd_natCard _)
   have zF:u^3≠1:=by
     change (f x)^3≠1;rw [← map_pow];exact fun e=>z00 ((eq_one_iff _).mp e)
   interval_cases j
   · exfalso;apply zF;rw [pow_zero] at zA;rw [orderOf_eq_one_iff.mp zA,one_pow]
   · exfalso;apply zF;rw [pow_one] at zA;rw [← zA,M4]
   · exact zA
 have zW:card (centralizer ({u}:Set H))=9 :=
   (q0q hc N z3).2
 have zm:IsPGroup 3 (zpowers u) :=
   IsPGroup.iff_card.mpr ⟨2,by rw [card_zpowers,zV];rfl⟩
 obtain ⟨P,zn⟩:=zm.exists_le_sylow
 have zl:Q ≤ (P:Subgroup H):=hQ.le_sylow_of_normal P;let uP:P:=⟨u,zn (mem_zpowers u)⟩
 have zS:uP≠1:=by
   intro h1;have zP:u=1:=congrArg val h1;rw [zP,orderOf_one] at zV;omega
 have zR:centralizer ({u}:Set H) ≤ (P:Subgroup H):=by
   have he:zpowers u=centralizer ({u}:Set H) :=
     eq_of_le_of_card_ge
       (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
       (by rw [card_zpowers,zV,zW])
   rwa [← he]
 have zb:card (centralizer ({uP}:Set P))=9 :=
   (q05 (P:Subgroup H) uP zR).trans zW
 let P0:Subgroup P:=Q.subgroupOf (P:Subgroup H)
 have zT:uP∉P0:=zU
 have zi:P0.index=3:=by
   let φ:P →* H⧸Q:=(mk' Q).comp (P:Subgroup H).subtype
   have zB:φ.ker=P0:=by
     ext p;rw [MonoidHom.mem_ker];exact eq_one_iff p.1
   have zs:P0.index∣card (H⧸Q):=by
     rw [← zB,index_ker];exact card_subgroup_dvd_card φ.range
   obtain ⟨rp,zN⟩:=P.isPGroup'.exists_card_eq
   have zt:P0.index∣3^rp:=by
     rw [← zN, ← P0.card_mul_index];exact dvd_mul_left _ _
   obtain ⟨ri,_,zJ⟩:=(Nat.dvd_prime_pow prime_three).mp zt
   have zM:ri≠0:=by
     intro h0;rw [h0,pow_zero] at zJ;have zO:=index_eq_one.mp zJ;exact zT (zO ▸ mem_top uP)
   have zL:ri < 2:=by
     by_contra! zy
     have z6:9∣P0.index:=by
       rw [zJ];exact Nat.pow_dvd_pow 3 zy
     exact zG (z6.trans zs)
   have zK:ri=1:=by omega
   rw [zJ,zK,pow_one]
 let z1:P0 ≃* Q:=subgroupOfEquivOfLe zl
 have zj:card (P0⧸q26 P0)=27 :=
   (card_congr (OMA.N5.quotientPhiThreeEquiv z1).toEquiv).trans zr
 obtain ⟨_,zg,_,zh,_⟩ :=
   q2p P.isPGroup' zS zb.le
     P0 zi zT zj
 let _:IsMulCommutative P0:=zg
 let Cz:=centralizer ({z}:Set G)
 have zp:(card N).Coprime (card Cz):=by
   change (card N).Coprime (card (centralizer ({z}:Set G)));rw [zq];exact ((prime_three.coprime_iff_not_dvd.mpr z3).pow_left (k+3)).symm
 have za:card (centralizer ({f z}:Set H))=card Cz :=
   q07 N z zp
 have z9:card (centralizer ({f z}:Set H))=3^(k+3) :=
   za.trans zq
 let z0:=centralizer ({f z}:Set H)
 have z7:IsPGroup 3 z0:=IsPGroup.iff_card.mpr ⟨k+3,z9⟩;obtain ⟨Pz,z8⟩:=z7.exists_le_sylow;obtain ⟨g,hg⟩:=MulAction.exists_smul_eq H Pz P;let e:=MulAut.conj g;let w:=e (f z);let D:=centralizer ({w}:Set H)
 have zD:z0.map e.toMonoidHom=D:=by
   ext d
   constructor
   · rintro ⟨c,zo,rfl⟩
     apply mem_centralizer_singleton_iff.mpr
     change e c*e (f z)=e (f z)*e c
     simpa only [map_mul] using congrArg e (mem_centralizer_singleton_iff.mp zo)
   · intro hd
     refine ⟨e.symm d,mem_centralizer_singleton_iff.mpr ?_,e.apply_symm_apply d⟩
     apply e.injective
     simpa only [map_mul,e.apply_symm_apply] using mem_centralizer_singleton_iff.mp hd
 have zd:D ≤ (P:Subgroup H):=by
   rw [← hg, ← zD];exact map_mono z8
 have zX:w∈D:=mem_centralizer_singleton_iff.mpr rfl
 let wP:P:=⟨w,zd zX⟩
 have zc:card (centralizer ({wP}:Set P))=3^(k+3):=by
   rw [q05 (P:Subgroup H) wP zd];change card D=3^(k+3);rw [← zD,card_map_of_injective e.injective];exact z9
 by_cases zY:wP∈P0
 ·
   have zZ:w∈Q:=zY
   have zx:f z∈Q:=by
     have zu:f z=g⁻¹*w*g:=by dsimp [w,e];group
     rw [zu]
     simpa using zk.conj_mem w zZ g⁻¹
   have zw:(f z)^3=1 :=
     congrArg (fun p:P0=>(p:H)) (zh ⟨⟨f z,zl zx⟩,zx⟩)
   have z04:z^3∈N :=
     (eq_one_iff (z^3)).mp (by change f (z^3)=1;rw [map_pow];exact zw)
   have z03:z^3∈Cz :=
     Subgroup.pow_mem _ (mem_centralizer_singleton_iff.mpr rfl) 3
   have zf:N⊓Cz=⊥:=(Subgroup.disjoint_of_coprime_natCard zp).eq_bot
   have z05:z^3∈(⊥:Subgroup G):=zf ▸ ⟨z04,z03⟩;have hz3:z^3=1:=mem_bot.mp z05
   let _:Group.IsNilpotent N :=
     isNilpotent_of_card_centralizer_eq_of_cube N hz3 za
   exact q0Z h N z4 shape
 ·
   have zI:Nat.Prime P0.index:=by rw [zi];exact prime_three
   have zv:card (centralizer ({wP}:Set P))=9 :=
     (q06 P0 zI zY).trans
       ((q06 P0 zI zT).symm.trans zb)
   rw [zc] at zv
   have zz:27 ≤ 3^(k+3):=by
     have:3^3 ≤ 3^(k+3):=pow_le_pow_right (by decide:0 < 3) (by omega)
     simpa using this
   omega
end OMA.N8
namespace OMA.N9
lemma k1_proved:OMA.N2.H1:=by
 intro G _ _ _ _ h _ hs z0 x
 exact ⟨OMA.N0.card_centralizer_ne_six h hs z0 x,
  OMA.N0.card_centralizer_ne_ten h z0 x⟩
lemma k2_proved:OMA.N2.H2:=by
 intro G _ _ _ h x k;exact OMA.N1.zhang_lemma_nine h x k
lemma h4_proved:OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H4 :=
 OMA.N3.order_nine_impossible k1_proved k2_proved
  (OMA.N4.open1_of_linear_bound (@OMA.N7.rational_aut_three_elem_abelian))
  (OMA.N8.open23_of_linear_bound (@OMA.N7.rational_aut_three_elem_abelian))
  (OMA.N8.open4_of_linear_bound (@OMA.N7.rational_aut_three_elem_abelian))
end OMA.N9
theorem OMA.solution : OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.H3 := by
  intro G _ _ _ _ h ih hs h3600 x _
  classical
  exfalso
  obtain ⟨a,b,c,hG⟩:=hs
  have h16:16∣card G:=Dvd.dvd.trans (by norm_num) h3600
  have hbad:¬ Nonempty (G ≃* Equiv.Perm (Fin 3)):=by
    rintro ⟨e⟩;have hc:=card_congr e.toEquiv
    rw [card_perm,card_fin] at hc;rw [hc] at h3600;revert h3600;decide
  have hn0:2^a*3^(b+3)*5^c≠0:=by positivity
  have hdvd:card G∣2^a*3^(b+3)*5^c:=⟨27,by rw [hG];ring⟩
  have h540:540∣2^a*3^(b+3)*5^c:=by
    obtain ⟨t,ht⟩:20∣card G:=Dvd.dvd.trans (by norm_num) h3600
    exact ⟨t,by rw [show 2^a*3^(b+3)*5^c=27*(2^a*3^b*5^c) by ring,← hG,ht];ring⟩
  have hsub:({1,2,3,4,5,6,9,10,15,45,135}:Finset ℕ)⊆(2^a*3^(b+3)*5^c).divisors:=by
    intro t ht;simp only [Finset.mem_insert,Finset.mem_singleton] at ht;rw [mem_divisors]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Dvd.dvd.trans (by norm_num) h540,hn0⟩
  have hmiss:∀ g:G,card (centralizer ({g}:Set G))∉({1,2,3,4,5,6,9,10,15,45,135}:Finset ℕ):=by
    intro g hg;simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with e | e | e | e | e | e | e | e | e | e | e
    · have hbot:=card_eq_one.mp e
      have hgm:g∈centralizer ({g}:Set G):=mem_centralizer_singleton_iff.mpr rfl
      rw [hbot] at hgm;have hg1:g=1:=mem_bot.mp hgm
      obtain ⟨y,hy⟩:=exists_ne (1:G)
      have hyc:y∈centralizer ({g}:Set G):=by
        rw [hg1];exact mem_centralizer_singleton_iff.mpr (by rw [mul_one,one_mul])
      rw [hbot] at hyc;exact hy (mem_bot.mp hyc)
    · exact hbad (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_two h e)
    · exact hbad (OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.nonempty_mulEquiv_perm_three_of_card_centralizer_eq_three h e)
    · obtain ⟨P,hP⟩:=OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.exists_sylow_two_card_le_eight_of_centralizer_four h e
      have hd:=P.pow_dvd_card_of_pow_dvd_card (n := 4) h16
      have hl:=le_of_dvd card_pos hd;omega
    · exact OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.card_centralizer_ne_prime_of_five_le h prime_five (by decide) g e
    · exact (OMA.N9.k1_proved G h ih ⟨a,b,c,hG⟩ h3600 g).1 e
    · exact OMA.N9.h4_proved G h ih ⟨a,b,c,hG⟩ h3600 g e
    · exact (OMA.N9.k1_proved G h ih ⟨a,b,c,hG⟩ h3600 g).2 e
    · exact OMA.N9.k2_proved G h g 0 (e.trans (by norm_num))
    · exact OMA.N9.k2_proved G h g 1 (e.trans (by norm_num))
    · exact OMA.N9.k2_proved G h g 2 (e.trans (by norm_num))
  have key:=OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.one_add_sum_forbidden_le h hn0 hdvd _ hsub hmiss
  have hsum:∑ d∈({1,2,3,4,5,6,9,10,15,45,135}:Finset ℕ),(1:ℚ) / d=1489 / 540:=by norm_num [Finset.sum_insert]
  have hsig:((ArithmeticFunction.sigma 1 (2^a*3^(b+3)*5^c):ℕ):ℚ) / ((2^a*3^(b+3)*5^c:ℕ):ℚ) < 15 / 4:=by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hb:=OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2.sigma_bound a (b+3) c
    have h':((4*ArithmeticFunction.sigma 1 (2^a*3^(b+3)*5^c):ℕ):ℚ) < ((15*(2^a*3^(b+3)*5^c):ℕ):ℚ):=by exact_mod_cast hb
    push_cast at h' ⊢;linarith
  rw [hsum] at key;linarith
