import OMAStatements.S_mo_141021
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group

open OMA.S_mo_141021

namespace OMA.P_mo_141021

section
variable {N P G : Type} [Group N] [Group P] [Group G]
  (E : ShortExactSeq N P G) (s : G →* P)

theorem kernel (n : N) : E.q (E.i n) = 1 := (E.exact _).2 ⟨n, rfl⟩

theorem conjExists (p : P) (n : N) : ∃ n', IsConjIn E p n n' :=
  (E.exact _).1 (by simp [kernel])

theorem liftEquiv (hs : ∀ g, E.q (s g) = g) {A : Type} [AddCommGroup A] (F : EtaleCoverFiber E s A)
    (g : G) (p : P) (n n' : N) (hp : E.q p = g) (hn : IsConjIn E p n n') :
    F.pi n' = F.alpha.act g (F.pi n) := by
  have h := congrArg (fun z => F.piAct z 0) (show E.i n' * p = p * E.i n by
    rw [show E.i n' = _ from hn]; group)
  obtain ⟨d, hd⟩ := (E.exact (p * (s g)⁻¹)).1 (by simp [hp, hs])
  have he : p = E.i d * s g := by rw [hd]; group
  have hzero : F.alpha.act g 0 = 0 := by
    have h' := F.alpha.map_add g 0 0
    rw [add_zero] at h'
    exact (add_left_cancel (show F.alpha.act g 0 + F.alpha.act g 0 =
      F.alpha.act g 0 + 0 by simpa using h'.symm))
  simp only [F.piAct_mul, F.piAct_geom, zero_add, he, F.piAct_sec, hzero] at h
  rw [add_comm (F.alpha.act g (F.pi n))] at h
  exact add_left_cancel h

theorem partOne : Part1 := by
  intro N P G _ _ _ E s hs
  refine ⟨?_, ?_, ?_⟩
  · intro p n
    obtain ⟨v, hv⟩ := conjExists E p n
    exact ⟨v, hv, fun w hw => E.inj (hw.trans hv.symm)⟩
  · intro A _ F
    exact ⟨liftEquiv E s hs F, fun s' hs' g n a b ha hb =>
      (liftEquiv E s hs F g (s g) n a (hs g) ha).trans
        (liftEquiv E s hs F g (s' g) n b (hs' g) hb).symm⟩
  · intro A _ α π hm h1
    constructor
    · intro h
      classical
      have split (p : P) : ∃ d, E.i d = p * (s (E.q p))⁻¹ :=
        (E.exact _).1 (by simp [hs])
      let d (p : P) := (split p).choose
      have hd (p : P) : E.i (d p) = p * (s (E.q p))⁻¹ := (split p).choose_spec
      refine ⟨fun p x => α.act (E.q p) x + π (d p), ?_, ?_, ?_, ?_⟩
      · have hh : d 1 = 1 := E.inj (by simp [hd])
        simp [hh, α.map_one, h1]
      · intro p r x
        obtain ⟨v, hv⟩ := conjExists E (s (E.q p)) (d r)
        have hh : d (p * r) = d p * v := E.inj (by
          rw [map_mul, hd, show E.i v = _ from hv, hd, hd, map_mul, map_mul]
          group)
        simp only [map_mul, hh, hm, h _ _ _ hv, α.map_mul, α.map_add]
        ac_rfl
      · intro n x
        have hh : d (E.i n) = n := E.inj (by simp [hd, kernel])
        simp [hh, kernel, α.map_one]
      · intro g x
        have hh : d (s g) = 1 := E.inj (by simp [hd, hs])
        simp [hh, hs, h1]
    · rintro ⟨f, hf₁, hfm, hfg, hfs⟩ g n n' hn
      exact liftEquiv E s hs ⟨α, π, hm, h1, f, hf₁, hfm, hfg, hfs⟩ g (s g) n n' (hs g) hn

theorem limitExt {T : TateSystem E s} {a b : TateLimit T}
    (h : ∀ k, a.val k = b.val k) : a = b := by
  cases a; cases b
  congr
  exact funext h

theorem partTwo : Part2 := by
  intro N P G _ _ _ E s T hs
  letI (k : ℕ) : AddCommGroup (T.A k) := T.instAdd k
  have h g p n n' hp hn : tatePi T n' = tateAlpha T g (tatePi T n) :=
    limitExt E s fun k => liftEquiv E s hs (T.fiber k) g p n n' hp hn
  refine ⟨fun g a b => limitExt E s (fun k => (T.fiber k).alpha.map_add ..),
    fun a => limitExt E s (fun k => (T.fiber k).alpha.map_one ..),
    fun g g' a => limitExt E s (fun k => (T.fiber k).alpha.map_mul ..), h, ?_, ?_⟩
  · intro ht ρ hρ g t
    obtain ⟨n, rfl⟩ := ht t
    obtain ⟨v, hv⟩ := conjExists E (s g) n
    exact (hρ g n v hv).trans (h g (s g) n v (hs g) hv)
  · intro s' _ g₁ g₂ c₁ c₂ c₁₂ h₁ h₂ h₁₂
    obtain ⟨v, hv⟩ := conjExists E (s g₁) c₂
    have he : c₁₂ = c₁ * v := E.inj (by
      change E.i c₁ = _ at h₁
      change E.i c₂ = _ at h₂
      change E.i c₁₂ = _ at h₁₂
      rw [map_mul, h₁, show E.i v = _ from hv, h₂, h₁₂, map_mul, map_mul]
      group)
    rw [← h g₁ (s g₁) c₂ v (hs g₁) hv, he]
    exact limitExt E s fun k => (T.fiber k).pi_mul c₁ v
end

def pairEquiv (m : ℕ) [NeZero m] : ModPair m ≃ (Fin 2 → ZMod m) :=
  (show ModPair m ≃ Fin m × Fin m from
    ⟨fun a => (⟨a.x, a.hx⟩, ⟨a.y, a.hy⟩), fun p => ⟨p.1, p.2, p.1.isLt, p.2.isLt⟩,
      fun a => by cases a; rfl, fun a => by cases a; rfl⟩).trans
  (((ZMod.finEquiv m).toEquiv.prodCongr (ZMod.finEquiv m).toEquiv).trans
    (finTwoArrowEquiv _).symm)

def reduction (l k : ℕ) : ZMod (l ^ (k + 1)) →+* ZMod (l ^ k) :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) _

def coherent (l : ℕ) : AddSubgroup (∀ k : ℕ, ZMod (l ^ k)) where
  carrier := {f | ∀ k, reduction l k (f (k + 1)) = f k}
  zero_mem' k := map_zero _
  add_mem' {a b} ha hb k := by
    change reduction l k (a (k + 1) + b (k + 1)) = a k + b k
    rw [map_add, ha k, hb k]
  neg_mem' {a} ha k := by
    change reduction l k (-a (k + 1)) = -a k
    rw [map_neg, ha k]

def permAct (B : Type) [AddCommGroup B] :
    Equiv.Perm (Fin 2) →* MulAut (Multiplicative (Fin 2 → B)) where
  toFun g := {
    toFun := fun x => Multiplicative.ofAdd (fun j => x.toAdd (g.symm j))
    invFun := fun x => Multiplicative.ofAdd (fun j => x.toAdd (g j))
    left_inv := by intro x; funext j; exact congrArg x.toAdd (g.symm_apply_apply j)
    right_inv := by intro x; funext j; exact congrArg x.toAdd (g.apply_symm_apply j)
    map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

open SemidirectProduct in
theorem partThree : Part3 := by
  intro l hl
  letI (k : ℕ) : NeZero (l ^ k) := ⟨pow_ne_zero _ (by omega)⟩
  let N := Multiplicative (Fin 2 → coherent l)
  let G := Equiv.Perm (Fin 2)
  let φ : G →* MulAut N := permAct _
  let P := SemidirectProduct N G φ
  let E : ShortExactSeq N P G := ⟨inl, rightHom, inl_injective, rightHom_surjective, by
    intro p
    constructor
    · intro h
      exact ⟨p.left, SemidirectProduct.ext rfl h.symm⟩
    · rintro ⟨n, rfl⟩
      exact rightHom_inl n⟩
  let s : G →* P := inr
  have hs (g : G) : E.q (s g) = g := rfl
  let e (k : ℕ) := pairEquiv (l ^ k)
  let I (k : ℕ) := (e k).addCommGroup
  have eadd (k : ℕ) (x y : ModPair (l ^ k)) :
      letI := I k
      e k (x + y) = e k x + e k y := (e k).addEquiv.map_add x y
  let ev (k : ℕ) (n : N) (j : Fin 2) := (n.toAdd j).val k
  let F (k : ℕ) : @EtaleCoverFiber N P G _ _ _ E s (ModPair (l ^ k)) (I k) := by
    letI := I k
    exact {
      alpha := ⟨fun g x => (e k).symm (fun j => e k x (g.symm j)),
        fun g x y => by
          apply (e k).injective
          simp only [Equiv.apply_symm_apply, eadd]
          rfl,
        fun x => (e k).symm_apply_apply x,
        fun g h x => by simp; rfl⟩
      pi := fun n => (e k).symm (ev k n)
      pi_mul := fun n n' => by
        apply (e k).injective
        simp only [Equiv.apply_symm_apply, eadd]
        rfl
      pi_one := rfl
      piAct := fun p x => (e k).symm (fun j => e k x (p.right.symm j) + ev k p.left j)
      piAct_one := fun x => by
        apply (e k).injective
        rw [Equiv.apply_symm_apply]
        funext j
        exact add_zero (e k x j)
      piAct_mul := fun p q x => by
        apply (e k).injective
        simp only [Equiv.apply_symm_apply]
        funext j
        change _ + (ev k p.left j + ev k q.left (p.right.symm j)) = (_ + _) + _
        ac_rfl
      piAct_geom := fun n x => by
        apply (e k).injective
        rw [Equiv.apply_symm_apply, eadd, Equiv.apply_symm_apply]
        rfl
      piAct_sec := fun g x => by
        apply (e k).injective
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        funext j
        change e k x (g.symm j) + 0 = _
        exact add_zero _ }
  let T : TateSystem E s :=
    ⟨fun k => ModPair (l ^ k), I, F, fun k x => (e k).symm (fun j => reduction l k (e (k+1) x j)),
      by
        intro k x y
        apply (e k).injective
        simp only [Equiv.apply_symm_apply, eadd]
        funext j
        exact map_add _ _ _,
      by intro k g x; apply (e k).injective; funext j; simp [F],
      by intro k n; apply (e k).injective; simpa [F, ev] using funext (fun j => (n.toAdd j).property k)⟩
  let g : G := Equiv.swap 0 1
  let b : coherent l := ⟨fun _ => 1, fun _ => map_one _⟩
  let u : N := Multiplicative.ofAdd (fun j => if j = 0 then b else 0)
  let s' : G →* P := (MulAut.conj (inl u)).toMonoidHom.comp s
  have hs' (a : G) : E.q (s' a) = a := by
    change rightHom (inl u * inr a * (inl u)⁻¹ : P) = a
    rw [map_mul, map_mul, map_inv, rightHom_inl, rightHom_inr]
    simp
  let c : N := u * (φ g u)⁻¹
  have hc : IsSectionDiff E s s' g c := by
    change inl c = (inl u * inr g * (inl u)⁻¹) * (inr g)⁻¹
    rw [show c = _ from rfl, map_mul, map_inv, inl_aut, map_inv]
    group
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hne : (1 : ZMod (l ^ 1)) ≠ 0 := by
    intro h
    letI : Fact (1 < l ^ 1) := ⟨by simpa using (show 1 < l by omega)⟩
    exact Nat.one_ne_zero ((ZMod.val_one _).symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero))
  have evalPi (a : N) (k : ℕ) (j : Fin 2) : e k ((tatePi T a).val k) j = ev k a j :=
    congrFun ((e k).apply_symm_apply _) j
  have ec : ev 1 c 0 = 1 := by
    change (if (0 : Fin 2) = 0 then b else 0).val 1 +
      -(if g.symm 0 = 0 then b else 0).val 1 = 1
    simp [g, Equiv.swap_comm, h01, h01.symm, b]
  refine ⟨N, P, G, inferInstance, inferInstance, inferInstance, E, s, s', T, hs, hs',
    fun _ => rfl, ?_, ⟨g, ?_, c, hc, ?_⟩, ⟨g, tatePi T u, ?_⟩, ?_⟩
  · intro t
    let n : N := Multiplicative.ofAdd (fun j => ⟨fun k => e k (t.val k) j, fun k => by
      have h := congrArg (fun x => e k x j) (t.compat k)
      simpa [T] using h⟩)
    exact ⟨n, limitExt E s fun k => (e k).injective (funext (evalPi n k))⟩
  · intro h
    have hh : c = 1 := inl_injective (φ := φ) (by simpa [IsSectionDiff, E, h] using hc)
    exact hne (by simpa [hh, ev] using ec.symm)
  · intro h
    have hh := congrArg (fun t : TateLimit T => e 1 (t.val 1) 0) h
    rw [evalPi, evalPi, ec] at hh
    exact hne hh
  · intro h
    have hh := congrArg (fun t : TateLimit T => e 1 (t.val 1) 0) h
    change e 1 ((e 1).symm _) 0 = _ at hh
    rw [Equiv.apply_symm_apply, evalPi, evalPi] at hh
    exact hne (by simpa [ev, u, g, Equiv.swap_comm, h01, h01.symm, b] using hh.symm)
  · have h := ((partTwo E s T hs).2.2.2).1
    exact fun a n n₀ n₁ hn₀ hn₁ => ⟨h a _ n n₀ (hs a) hn₀, h a _ n n₁ (hs' a) hn₁⟩

end OMA.P_mo_141021

theorem OMA.solution : type_of% @OMA.S_mo_141021.main :=
  ⟨OMA.P_mo_141021.partOne, OMA.P_mo_141021.partTwo, OMA.P_mo_141021.partThree⟩
