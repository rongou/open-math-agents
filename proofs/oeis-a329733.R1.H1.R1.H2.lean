import OMAReductions.R_oeis_a329733_R1_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a329733.R1.H1.lean (author @KishanBagaria)
-- The declarations below are copied verbatim from that merged proof, trimmed to the ones this step uses.



namespace OMA.Record329733CubeRecord

end OMA.Record329733CubeRecord
namespace OMA.Record329733CubeRecord
open OMA.S_oeis_a329733

end OMA.Record329733CubeRecord

namespace OMA.A329733RecordSplit
open OMA.S_oeis_a329733

end OMA.A329733RecordSplit

namespace OMA.Record329733BooleanSupport

abbrev Mask (n : Nat) := Fin n → Bool
abbrev K := Fin 3

def prepend {n : Nat} (b : Bool) (x : Mask n) : Mask (n+1) := Fin.cases b x

@[simp] theorem prepend_zero {n} (b) (x : Mask n) : prepend b x 0 = b := rfl
@[simp] theorem prepend_succ {n} (b) (x : Mask n) (i : Fin n) :
    prepend b x i.succ = x i := Fin.cases_succ ..

theorem prepend_tail {n} (x : Mask (n+1)) : prepend (x 0) (fun i => x i.succ) = x :=
  funext (Fin.cases rfl (fun _ => by simp))

def allMasks : (n : Nat) → List (Mask n)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (allMasks n).map (prepend false) ++ (allMasks n).map (prepend true)

theorem mem_allMasks {n} (x : Mask n) : x ∈ allMasks n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    obtain h := prepend_tail x
    cases b : x 0 <;> rw [b] at h <;> rw [← h]
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih _,rfl⟩)

theorem allMasks_nodup (n) : (allMasks n).Nodup := by
  induction n with
  | zero => simp [allMasks]
  | succ n ih =>
    have inj (b : Bool) : Function.Injective (@prepend n b) := by
      intro a c e
      exact funext (fun i => by simpa using congrFun e i.succ)
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map (prepend false) (fun _ _ h e => h (inj false e)) ih,
      List.Pairwise.map (prepend true) (fun _ _ h e => h (inj true e)) ih,?_⟩
    intro x l y r eq
    subst y
    obtain ⟨v,_,e⟩ := List.mem_map.mp l
    obtain ⟨w,_,f⟩ := List.mem_map.mp r
    have bad := congrFun (e.trans f.symm) 0
    simp at bad

noncomputable def cubeCount (n : Nat) (P : Mask n → Prop) : Nat := by
  classical exact ((allMasks n).filter (fun x => decide (P x))).length

theorem count_filter (n) (P : Mask n → Prop) [DecidablePred P] :
    cubeCount n P = ((allMasks n).filter (fun x => decide (P x))).length := by
  unfold cubeCount; congr 2; funext x; by_cases h : P x <;> simp [h]

private theorem count_split (n : Nat) (P : Mask (n+1) → Prop) :
    cubeCount (n+1) P = cubeCount n (fun x => P (prepend false x)) +
      cubeCount n (fun x => P (prepend true x)) := by
  classical
  simp [cubeCount,allMasks,List.filter_map,Function.comp_def]

private theorem count_monotone_or {n} (P Q R : Mask n → Prop)
    (h : ∀ x, R x → P x ∨ Q x) : cubeCount n R ≤ cubeCount n P + cubeCount n Q := by
  classical
  unfold cubeCount
  induction allMasks n with
  | nil => simp
  | cons x xs ih =>
    have imp := h x
    by_cases p : P x <;> by_cases q : Q x <;> by_cases r : R x <;>
      simp [p,q,r] at imp ⊢ <;> omega

private theorem positive_count {n} (P : Mask n → Prop) (x : Mask n) (hx : P x) :
    0 < cubeCount n P := by
  classical
  have mem : x ∈ (allMasks n).filter (fun y => decide (P y)) :=
    List.mem_filter.mpr ⟨mem_allMasks x,by simp [hx]⟩
  exact List.length_pos_of_mem mem

def linear : (n : Nat) → (Fin n → K) → Mask n → K
  | 0,_,_ => 0
  | n+1,a,x => (if x 0 then a 0 else 0) + linear n (fun i => a i.succ) (fun i => x i.succ)

private def lo {n} (f : Mask (n+1) → K) (x : Mask n) := f (prepend false x)
private def hi {n} (f : Mask (n+1) → K) (x : Mask n) := f (prepend true x)
private def df {n} (f : Mask (n+1) → K) (x : Mask n) := hi f x - lo f x

/-- Multilinear degree at most d, in the recursive expansion f(x,b)=f(x,0)+b Df(x). -/
def degreeAtMost : (n d : Nat) → (Mask n → K) → Prop
  | 0,_,_ => True
  | n+1,0,f => degreeAtMost n 0 (lo f) ∧ ∀ x, hi f x = lo f x
  | n+1,d+1,f => degreeAtMost n (d+1) (lo f) ∧ degreeAtMost n d (df f)

private theorem sub_add (a b c d : K) : (a+b)-(c+d)=(a-c)+(b-d) := by decide +revert
private theorem sub_scale (c a b : K) : c*a-c*b=c*(a-b) := by decide +revert
private theorem mul_add (a b c : K) : a*(b+c)=a*b+a*c := by decide +revert
private theorem mul_zero (a : K) : a*0=0 := by decide +revert

private theorem degree_add {n d} (f g : Mask n → K) (hf : degreeAtMost n d f)
    (hg : degreeAtMost n d g) : degreeAtMost n d (fun x => f x + g x) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih _ _ hf.1 hg.1,fun x => by change hi f x + hi g x = lo f x + lo g x; rw [hf.2 x,hg.2 x]⟩
    | succ d =>
      refine ⟨ih _ _ hf.1 hg.1,?_⟩
      exact (show df (fun x => f x+g x) = fun x => df f x+df g x from
        funext (fun _ => sub_add ..)) ▸ ih _ _ hf.2 hg.2

private theorem degree_scale {n d} (a : K) (f : Mask n → K) (hf : degreeAtMost n d f) :
    degreeAtMost n d (fun x => a * f x) := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    cases d with
    | zero => exact ⟨ih _ hf.1,fun x => congrArg (a*·) (hf.2 x)⟩
    | succ d =>
      refine ⟨ih _ hf.1,?_⟩
      exact (show df (fun x => a*f x) = fun x => a*df f x from
        funext (fun _ => sub_scale ..)) ▸ ih _ hf.2

private theorem linear_lo {n} (a : Fin (n+1) → K) (x : Mask n) :
    linear (n+1) a (prepend false x) = linear n (fun i => a i.succ) x := by
  simp [linear]

private theorem linear_hi {n} (a : Fin (n+1) → K) (x : Mask n) :
    linear (n+1) a (prepend true x) = a 0 + linear n (fun i => a i.succ) x := by
  simp [linear]

private theorem scaled_linear (n : Nat) (a : Fin n → K) (s : K) (x : Mask n) :
    linear n (fun i => s*a i) x = s*linear n a x := by
  induction n with
  | zero => exact (mul_zero s).symm
  | succ n ih =>
    simp only [linear,ih,mul_add]
    cases x 0 <;> simp [mul_zero]

private theorem product_step (A B c t u : K) :
    A*(c+(t+u))-B*(c+u)=(A-B)*((c+t)+u)+t*B := by decide +revert

private theorem product_step_zero (B c t u : K) :
    B*(c+(t+u))-B*(c+u)=t*B := by decide +revert

private theorem degree_times_affine {n d} (f : Mask n → K) (hf : degreeAtMost n d f)
    (a : Fin n → K) (c : K) :
    degreeAtMost n (d+1) (fun x => f x * (c + linear n a x)) := by
  induction n generalizing d c with
  | zero => trivial
  | succ n ih =>
    let t := a 0
    let h := fun i : Fin n => a i.succ
    have hz : lo (fun x => f x*(c+linear (n+1) a x)) = fun x => lo f x*(c+linear n h x) :=
      funext (fun x => congrArg (fun u => lo f x*(c+u)) (linear_lo a x))
    cases d with
    | zero =>
      refine ⟨?_,?_⟩
      · rw [hz]; exact ih (lo f) hf.1 h c
      · have der : df (fun x => f x*(c+linear (n+1) a x)) = fun x => t*lo f x := by
          funext x
          change hi f x*(c+linear (n+1) a (prepend true x))-lo f x*(c+linear (n+1) a (prepend false x))=_
          rw [linear_hi,linear_lo,hf.2 x]
          exact product_step_zero ..
        rw [der]
        exact degree_scale t (lo f) hf.1
    | succ d =>
      refine ⟨?_,?_⟩
      · rw [hz]; exact ih (lo f) hf.1 h c
      · have der : df (fun x => f x*(c+linear (n+1) a x)) =
            fun x => (df f x)*((c+t)+linear n h x) + t*lo f x := by
          funext x
          change hi f x*(c+linear (n+1) a (prepend true x))-lo f x*(c+linear (n+1) a (prepend false x))=_
          rw [linear_hi,linear_lo]
          exact product_step ..
        rw [der]
        exact degree_add _ _ (ih (df f) hf.2 h (c+t)) (degree_scale t (lo f) hf.1)

private theorem constant_degree (n : Nat) (v : K) : degreeAtMost n 0 (fun _ => v) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,fun _ => rfl⟩

private theorem equal_of_sub_zero {a b : K} (h : a-b=0) : a=b := by
  revert h; decide +revert

/-- A nonzero polynomial of Boolean multilinear degree at most d has at
least 2^(n-d) nonzero values on n Boolean coordinates. -/
theorem support_lower_bound {n d} (f : Mask n → K) (degree : degreeAtMost n d f)
    (nz : ∃ x, f x ≠ 0) : 2^(n-d) ≤ cubeCount n (fun x => f x ≠ 0) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    rw [Nat.zero_sub,Nat.pow_zero]
    have h := positive_count (fun v => f v ≠ 0) x hx
    omega
  | succ n ih =>
    by_cases full : n+1 ≤ d
    · obtain ⟨x,hx⟩ := nz
      rw [Nat.sub_eq_zero_of_le full,Nat.pow_zero]
      exact positive_count (fun v => f v ≠ 0) x hx
    have base : degreeAtMost n d (lo f) := by cases d <;> exact degree.1
    rw [count_split]
    by_cases same : ∀ x, hi f x = lo f x
    · have ground : ∃ x, lo f x ≠ 0 := by
        obtain ⟨v,hv⟩ := nz
        let x := fun i : Fin n => v i.succ
        have eq := congrArg f (prepend_tail v)
        cases b : v 0 <;> rw [b] at eq
        · exact ⟨x,fun h => hv (eq.symm.trans h)⟩
        · exact ⟨x,fun h => hv (eq.symm.trans ((same x).trans h))⟩
      have eq : hi f = lo f := funext same
      change _ ≤ cubeCount n (fun x => lo f x ≠ 0) + cubeCount n (fun x => hi f x ≠ 0)
      rw [eq,show n+1-d=(n-d)+1 by omega,Nat.pow_succ]
      have en := ih (lo f) base ground
      omega
    · cases d with
      | zero => exact (same degree.2).elim
      | succ d =>
        have neq : ∃ x, df f x ≠ 0 := by
          apply Classical.byContradiction
          intro contra
          apply same
          intro x
          exact equal_of_sub_zero (Classical.byContradiction (fun ne => contra ⟨x,ne⟩))
        have bound := ih (df f) degree.2 neq
        have comp := count_monotone_or (fun x => lo f x≠0) (fun x => hi f x≠0)
          (fun x => df f x≠0) (by
            intro x h
            by_cases z : lo f x=0
            · right; intro h₁; apply h; simp [df,z,h₁]
            · exact Or.inl z)
        exact Nat.le_trans (by simpa using bound) comp

private theorem gate (a b : K) :
    ((1-b)+a)*((1-2*b)+2*a) = if a=b then 1 else 0 := by decide +revert

private theorem mul_assoc (a b c : K) : a*b*c=a*(b*c) := by decide +revert

private noncomputable def indicator (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K)
    (x : Mask m) : K := by classical exact if ∀ j, linear m (a j) x = b j then 1 else 0

private theorem indicator_degree (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K) :
    degreeAtMost m (2*r) (indicator m r a b) := by
  classical
  induction r with
  | zero =>
    have f : indicator m 0 a b = fun _ => 1 := by
      funext x; simp [indicator]
    rw [f,Nat.mul_zero]
    exact constant_degree m 1
  | succ r ih =>
    let f := indicator m r (fun j => a j.succ) (fun j => b j.succ)
    have one := degree_times_affine f (ih _ _) (a 0) (1-b 0)
    have two := degree_times_affine _ one (fun i => 2 * a 0 i) (1-2*b 0)
    have eq : indicator m (r+1) a b =
        fun x => f x*((1-b 0)+linear m (a 0) x)*((1-2*b 0)+linear m (fun i => 2*a 0 i) x) := by
      funext x
      rw [scaled_linear,mul_assoc,gate]
      by_cases tail : ∀ j : Fin r, linear m (a j.succ) x = b j.succ
      · by_cases head : linear m (a 0) x = b 0
        · have all : ∀ j : Fin (r+1), linear m (a j) x = b j := Fin.cases head tail
          simp [f,indicator,all]
        · have notAll : ¬ ∀ j : Fin (r+1), linear m (a j) x = b j := fun h => head (h 0)
          simp [f,indicator,notAll,tail,head]
      · have notAll : ¬ ∀ j : Fin (r+1), linear m (a j) x = b j := fun h => tail (fun j => h j.succ)
        by_cases head : linear m (a 0) x = b 0 <;> simp [f,indicator,notAll,tail,head]
    rw [eq,show 2*(r+1)=2*r+1+1 by omega]
    exact two

/-- A consistent system of r affine linear equations modulo 3 has at least
2^(m-2r) Boolean solutions on m coordinates. -/
theorem affine_system_lower_bound (m r : Nat) (a : Fin r → Fin m → K) (b : Fin r → K)
    (sat : ∃ x : Mask m, ∀ j, linear m (a j) x = b j) :
    2^(m-2*r) ≤ cubeCount m (fun x => ∀ j, linear m (a j) x = b j) := by
  classical
  obtain ⟨x,hx⟩ := sat
  have e : (fun v => indicator m r a b v ≠ 0) = fun v => ∀ j, linear m (a j) v = b j := by
    funext v
    by_cases h : ∀ j, linear m (a j) v = b j <;> simp [indicator,h]
  have h := support_lower_bound _ (indicator_degree m r a b)
    ⟨x,by simp [indicator,hx]⟩
  rwa [e] at h

theorem linear_zero (m : Nat) (a : Fin m → K) : linear m a (fun _ => false)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [linear,ih]

/-- The zero mask solves every homogeneous system. -/
theorem zero_system_lower_bound (m r : Nat) (a : Fin r → Fin m → K) :
    2^(m-2*r) ≤ cubeCount m (fun x => ∀ j, linear m (a j) x = 0) :=
  affine_system_lower_bound m r a (fun _ => 0) ⟨fun _ => false,fun j => linear_zero m (a j)⟩

/-- The accepted masks can be transported into a list of distinct integers
without introducing a choice of enumeration. -/
theorem solution_masks (m r : Nat) (a : Fin r → Fin m → K) :
    ∃ xs : List (Mask m), xs.Nodup ∧ 2^(m-2*r) ≤ xs.length ∧
      ∀ x, x ∈ xs ↔ ∀ j, linear m (a j) x = 0 := by
  classical
  let P := fun x => ∀ j, linear m (a j) x=0
  let xs := (allMasks m).filter (fun x => decide (P x))
  refine ⟨xs,(allMasks_nodup m).filter _,?_,?_⟩
  · have h : 2^(m-2*r) ≤ cubeCount m P := zero_system_lower_bound m r a
    rw [count_filter] at h; exact h
  · intro x
    simp [xs,P,mem_allMasks]

end OMA.Record329733BooleanSupport

namespace OMA.Record329733CubePrime

def Atomic (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem coprime_of_not_dvd {p n : Nat} (hp : Atomic p) (hn : ¬p ∣ n) :
    p.Coprime n := by
  rcases hp.2 (p.gcd n) (Nat.gcd_dvd_left ..) with h|h
  · exact h
  · exact False.elim (hn (h ▸ Nat.gcd_dvd_right p n))

theorem atomic_dvd_mul {p a b : Nat} (hp : Atomic p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

private theorem atomic_dvd_cube {p a : Nat} (hp : Atomic p) (h : p ∣ a^3) : p ∣ a := by
  simp [Nat.pow_succ] at h
  rcases atomic_dvd_mul hp h with h|h
  · exact (atomic_dvd_mul hp h).elim id id
  · exact h

/-- There is a multiple of 36 that is 36 times a cube in the open interval. -/
theorem cube_seed_exists (p : Nat) (hp : 972 ≤ p) :
    ∃ u : Nat, 3 ≤ u ∧ p < 36*u^3 ∧ 36*u^3 < 3*p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero => exact ⟨4, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u,hu,hlo,hhi⟩ := ih (by omega)
    by_cases h : 972+(k+1) < 36*u^3
    · exact ⟨u,hu,h,by omega⟩
    · have he : 972+(k+1) = 36*u^3 := by omega
      refine ⟨u+1,by omega,?_,?_⟩
      all_goals
        rw [he]
        obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
        simp [Nat.pow_succ,Nat.add_mul,Nat.mul_add]
        omega

theorem only_multiples {p x : Nat} (hp : 0 < p) (lo : p ≤ x) (hi : x < 3*p)
    (hd : p ∣ x) : x = p ∨ x = 2*p := by
  obtain ⟨k,rfl⟩ := hd
  have hk : k < 3 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    simpa [Nat.mul_comm] using hi
  have hn : k ≠ 0 := by intro e; simp [e] at lo; omega
  rcases (show k=1 ∨ k=2 by omega) with e|e <;> simp [e,Nat.mul_comm]

private theorem not_dvd_prod {p : Nat} (hp : Atomic p) {S : List Nat}
    (h : ∀ x ∈ S, ¬p ∣ x) : ¬ p ∣ S.prod := by
  induction S with
  | nil => intro e; have := Nat.dvd_one.mp e; have := hp.1; omega
  | cons x xs ih =>
    intro e
    rcases atomic_dvd_mul hp e with hx|hr
    · exact h x (by simp) hx
    · exact ih (fun y hy => h y (by simp [hy])) hr

private theorem prod_erase (S : List Nat) (x : Nat) (hx : x ∈ S) :
    S.prod = x*(S.erase x).prod := by
  induction S with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases e : y=x
    · simp [e]
    · simp [List.erase_cons_tail, e,
        ih (by simpa [Ne.symm e] using hx), Nat.mul_left_comm]

def Valid (p m : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ p ∈ S ∧ m ∈ S ∧ (∀ x ∈ S, p ≤ x ∧ x ≤ m) ∧ ∃ c : Nat, S.prod = c^3

theorem prime_endpoint_lower {p m : Nat} (hp : Atomic p) (p5 : 5 ≤ p)
    {S : List Nat} (h : Valid p m S) : 3*p ≤ m := by
  obtain ⟨hn,hpS,_,hi,c,hc⟩ := h
  apply Classical.byContradiction
  intro hm
  have hlt : m < 3*p := by omega
  let T := S.erase p
  have ht : ∀ x ∈ T, x ∈ S ∧ x ≠ p := by
    intro x hx
    exact ⟨List.mem_of_mem_erase hx, fun e => (hn.not_mem_erase (a := p)) (by simpa only [e] using hx : p ∈ T)⟩
  have he : c^3 = p*T.prod := hc.symm.trans (prod_erase S p hpS)
  have hpc : p ∣ c := atomic_dvd_cube hp (he ▸ Nat.dvd_mul_right p _)
  obtain ⟨d,rfl⟩ := hpc
  have htprod : T.prod = p*(p*d^3) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
    rw [←he]
    grind +ring
  by_cases h2 : 2*p ∈ T
  · let U := T.erase (2*p)
    have hu : ∀ x ∈ U, ¬p ∣ x := by
      intro x hx hd
      have hxt := List.mem_of_mem_erase hx
      have hxs := (ht x hxt).1
      rcases only_multiples (by omega) (hi x hxs).1 (by have := (hi x hxs).2;omega) hd with e|e
      · exact (ht x hxt).2 e
      · exact ((hn.erase p).not_mem_erase (a := 2*p)) (by simpa only [e] using hx : 2*p ∈ U)
    have hU : 2*U.prod = p*d^3 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p)
      calc
        p*(2*U.prod) = (2*p)*U.prod := by grind +ring
        _ = T.prod := (prod_erase T (2*p) h2).symm
        _ = _ := htprod
    rcases atomic_dvd_mul hp (hU ▸ Nat.dvd_mul_right p _) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    · exact not_dvd_prod hp hu h
  · have htfree : ∀ x ∈ T, ¬p ∣ x := by
      intro x hx hd
      have hxs := (ht x hx).1
      rcases only_multiples (by omega) (hi x hxs).1 (by have := (hi x hxs).2;omega) hd with e|e
      · exact (ht x hx).2 e
      · exact h2 (e ▸ hx)
    exact not_dvd_prod hp htfree (htprod ▸ Nat.dvd_mul_right p _)

theorem prime_seed {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    ∃ u : Nat, p < 36*u^3 ∧ 36*u^3 < 3*p ∧ 36*u^3 ≠ 2*p ∧
      Valid p (3*p) [p, 2*p, 3*p, 36*u^3] := by
  obtain ⟨u,_,lo,hi⟩ := cube_seed_exists p p0
  have hne : 36*u^3 ≠ 2*p := by
    intro e
    have h : p=18*u^3 := by omega
    rcases hp.2 3 (show 3 ∣ p from ⟨6*u^3,by omega⟩) with hh|hh <;> omega
  refine ⟨u,lo,hi,hne,?_,by simp,by simp,?_,6*p*u,?_⟩
  · simp; omega
  · intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · simp; grind +ring

theorem prime_endpoint_exact {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    (∃ S, Valid p (3*p) S) ∧ ∀ m S, Valid p m S → 3*p ≤ m := by
  obtain ⟨u,_,_,_,h⟩ := prime_seed hp p0
  exact ⟨⟨_,h⟩, fun _ _ h => prime_endpoint_lower hp (by omega) h⟩

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

private theorem atomic_factor (n : Nat) (h : 1 < n) : ∃ p, Atomic p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Atomic n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · have hd : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hn
        apply hp
        refine ⟨h,fun d hd => ?_⟩
        by_cases e : d=1
        · exact Or.inl e
        · exact Or.inr (Classical.byContradiction (fun f => hn ⟨d,hd,e,f⟩))
      obtain ⟨d,hd,d1,dn⟩ := hd
      have le := Nat.le_of_dvd (by omega : 0 < n) hd
      have dz : d ≠ 0 := by intro e; simp [e] at hd; omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

private theorem factor_exists (n : Nat) (hn : 0 < n) :
    ∃ l : List Nat, l.prod=n ∧ ∀ q ∈ l, Atomic q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=1
    · exact ⟨[],by simp [h],by simp⟩
    · obtain ⟨q,hq,k,hk⟩ := atomic_factor n (by omega)
      have hpos : 0 < k := by by_cases e : k=0 <;> simp_all <;> omega
      have hlt : k < n := by
        rw [hk]
        have he := Nat.mul_lt_mul_of_pos_right hq.1 hpos
        simpa using he
      obtain ⟨l,hl,h⟩ := ih k hlt hpos
      exact ⟨q::l,by simp [hl,hk],by simpa using And.intro hq h⟩

noncomputable def factors (n : Nat) : List Nat :=
  if h : 0 < n then Classical.choose (factor_exists n h) else []

theorem factors_prod {n : Nat} (h : 0 < n) : (factors n).prod = n := by
  simpa [factors,h] using (Classical.choose_spec (factor_exists n h)).1

theorem factors_prime {n q : Nat} (h : 0 < n) (hq : q ∈ factors n) : Atomic q := by
  have hq' : q ∈ Classical.choose (factor_exists n h) := by simpa [factors,h] using hq
  exact (Classical.choose_spec (factor_exists n h)).2 q hq'

theorem dvd_prod_of_mem {q : Nat} {l : List Nat} (h : q ∈ l) : q ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem factors_dvd {n q : Nat} (h : 0 < n) (hq : q ∈ factors n) : q ∣ n :=
  factors_prod h ▸ dvd_prod_of_mem hq

private theorem erase_factor_prod (q : Nat) (l : List Nat) :
    l.prod = q^(l.count q)*(l.filter (· != q)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases e : x=q
    · simp [e, Nat.pow_succ, ih, Nat.mul_comm, Nat.mul_assoc]
    · simp [e, ih, Nat.mul_left_comm]

/-- The prime-count rows suffice for cubeness. The proof groups repeated entries
of any list, so it also applies to a concatenation of column factorizations. -/
theorem cube_of_triple_counts (l : List Nat) (h : ∀ q ∈ l, 3 ∣ l.count q) :
    ∃ c : Nat, l.prod=c^3 := by
  match l with
  | [] => exact ⟨1,by decide⟩
  | q::s =>
    let t := (q::s).filter (· != q)
    have len : t.length < (q::s).length := by
      simp [t]; have := List.length_filter_le (fun n => n != q) s; omega
    have hcounts : ∀ v ∈ t, 3 ∣ t.count v := by
      intro v hv
      obtain ⟨hs, hne⟩ := List.mem_filter.mp hv
      have he := h v hs
      have hneq : v ≠ q := by simpa using hne
      simpa [t, List.count_filter, hne, hneq, Ne.symm hneq] using he
    obtain ⟨d,hd⟩ := cube_of_triple_counts t hcounts
    obtain ⟨k,hk⟩ := h q (by simp)
    refine ⟨q^k*d,?_⟩
    rw [erase_factor_prod q, hk, show 3*k=k*3 by omega, Nat.pow_mul, show ((q::s).filter (· != q)).prod=d^3 from hd]
    grind +ring
termination_by l.length
decreasing_by exact len

theorem cube_of_factor_counts (s : List Nat) (pos : ∀ n ∈ s, 0 < n)
    (h : ∀ q ∈ s.flatMap factors, 3 ∣ (s.flatMap factors).count q) : ∃ c : Nat, s.prod=c^3 := by
  have pr : (s.flatMap factors).prod=s.prod := by
    clear h
    induction s with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.prod_append, List.prod_cons]
      rw [factors_prod (pos x (by simp)), ih (fun y hy => pos y (by simp [hy]))]
  simpa [pr] using cube_of_triple_counts _ h

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

def interior (p : Nat) := List.range' (p+1) (2*p-1)

def columns (p z : Nat) := ((interior p).erase (2*p)).erase z

noncomputable def primes (n : Nat) : List Nat := by
  classical exact (List.range (n+1)).filter (fun q => decide (Atomic q))

noncomputable def piN (n : Nat) := (primes n).length

noncomputable def rows (p : Nat) := (primes (3*p)).erase p

private theorem interior_mem {p x : Nat} (hp : 0 < p) : x ∈ interior p ↔ p < x ∧ x < 3*p := by
  simp only [interior, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · intro h; exact ⟨x-(p+1),by omega,by omega⟩

theorem columns_nodup (p z : Nat) : (columns p z).Nodup :=
  ((List.nodup_range' (s := p+1) (n := 2*p-1)).erase (2*p)).erase z

theorem columns_mem {p z x : Nat} (hp : 0 < p) :
    x ∈ columns p z ↔ p < x ∧ x < 3*p ∧ x≠2*p ∧ x≠z := by
  have hi : (interior p).Nodup := List.nodup_range'
  constructor
  · intro h
    have hx := List.mem_of_mem_erase h
    have ht := (interior_mem hp).mp (List.mem_of_mem_erase hx)
    exact ⟨ht.1,ht.2,fun e => hi.not_mem_erase (by simpa only [e] using hx : 2*p ∈ (interior p).erase (2*p)),
      fun e => (hi.erase (2*p)).not_mem_erase (by simpa only [e] using h : z ∈ columns p z)⟩
  · rintro ⟨lo,hi,h2,hz⟩
    exact (List.mem_erase_of_ne hz).mpr ((List.mem_erase_of_ne h2).mpr ((interior_mem hp).mpr ⟨lo,hi⟩))

theorem columns_length {p z : Nat} (lo : p < z) (hi : z < 3*p) (hne : z≠2*p) :
    (columns p z).length=2*p-3 := by
  have hp : 0 < p := by omega
  have h2 := (interior_mem (x := 2*p) hp).mpr ⟨by omega,by omega⟩
  have hz := (List.mem_erase_of_ne hne).mpr ((interior_mem hp).mpr ⟨lo,hi⟩)
  unfold columns
  rw [List.length_erase_of_mem hz,List.length_erase_of_mem h2]
  simp only [interior,List.length_range']
  omega

theorem primes_mem {n q : Nat} : q ∈ primes n ↔ Atomic q ∧ q ≤ n := by
  classical simp only [primes,List.mem_filter,List.mem_range,decide_eq_true_eq]; grind

theorem rows_length {p : Nat} (hp : Atomic p) : (rows p).length+1=piN (3*p) := by
  have h := (primes_mem (n := 3*p) (q := p)).mpr ⟨hp,by omega⟩
  have pos := List.length_pos_of_mem h
  simp [rows,List.length_erase_of_mem h,piN]; omega

theorem rows_cover_factors {p z x q : Nat} (hp : 0 < p)
    (hx : x ∈ columns p z) (hq : q ∈ factors x) : q ∈ rows p := by
  obtain ⟨lo,hi,h2,_⟩ := (columns_mem hp).mp hx
  have pos : 0 < x := by omega
  have hd := factors_dvd pos hq
  have hl := Nat.le_of_dvd pos hd
  have hne : q≠p := by
    intro e; subst q
    rcases only_multiples hp (by omega) hi hd with he|he <;> omega
  exact (List.mem_erase_of_ne hne).mpr (primes_mem.mpr ⟨factors_prime pos hq,by omega⟩)

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

open OMA.Record329733BooleanSupport

def select : (v : List Nat) → Mask v.length → List Nat
  | [], _ => []
  | a::v, x =>
    let t := select v (fun i => x i.succ)
    if x 0 then a::t else t

theorem select_sublist (v : List Nat) (x : Mask v.length) : (select v x).Sublist v := by
  induction v with
  | nil => exact .slnil
  | cons a v ih =>
    simp only [select]
    split
    · exact (ih _).cons_cons a
    · exact (ih _).cons a

theorem selected_at (v : List Nat) (h : v.Nodup) (x : Mask v.length) (i : Fin v.length) :
    v[i] ∈ select v x ↔ x i = true := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons a v ih =>
    obtain ⟨ha,hv⟩ := List.nodup_cons.mp h
    refine Fin.cases ?_ (fun j => ?_) i
    · have notMem : a ∉ select v (fun j => x j.succ) := fun e => ha ((select_sublist ..).subset e)
      cases e : x 0 <;> simp [select,e,notMem]
    · have ne : v[j] ≠ a := fun e => ha (e ▸ List.getElem_mem (l := v) j.isLt)
      have hrec := ih hv (fun i => x i.succ) j
      change v[j] ∈ (if x 0 then a::select v (fun i => x i.succ) else select v (fun i => x i.succ)) ↔ _
      cases e : x 0
      · exact hrec
      · change v[j] ∈ a::select v (fun i => x i.succ) ↔ _
        rw [List.mem_cons]
        exact ⟨fun h => hrec.mp (h.resolve_left ne), fun h => Or.inr (hrec.mpr h)⟩

noncomputable def coefficient (v : List Nat) (q : Nat) (i : Fin v.length) : Fin 3 :=
  Fin.ofNat 3 ((factors v[i]).count q)

theorem linear_counts (v : List Nat) (q : Nat) (x : Mask v.length) :
    linear v.length (coefficient v q) x =
      Fin.ofNat 3 (((select v x).flatMap factors).count q) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change (if x 0 then coefficient (a::v) q 0 else 0) +
      linear v.length (coefficient v q) (fun i => x i.succ) = _
    rw [ih]
    cases e : x 0
    · simp [e,select,Fin.add_def,Fin.ofNat]
    · simp only [e, if_true,select,List.flatMap_cons,List.count_append]
      apply Fin.ext
      simp [Fin.add_def,coefficient,Fin.ofNat,Nat.add_mod]

noncomputable def matrix (r v : List Nat) (j : Fin r.length) : Fin v.length → Fin 3 :=
  coefficient v r[j]

theorem solution_gives_cube {r v : List Nat} (hpos : ∀ n ∈ v, 0 < n)
    (hcover : ∀ n ∈ v, ∀ q ∈ factors n, q ∈ r) {x : Mask v.length}
    (h : ∀ j, linear v.length (matrix r v j) x = 0) : ∃ c : Nat, (select v x).prod=c^3 := by
  apply cube_of_factor_counts _ (fun n hn => hpos n ((select_sublist ..).subset hn))
  intro q hq
  obtain ⟨n,hn,hqn⟩ := List.mem_flatMap.mp hq
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem (hcover n ((select_sublist ..).subset hn) q hqn)
  have hz := h ⟨j,hj⟩
  change linear v.length (coefficient v r[j]) x=0 at hz
  rw [he,linear_counts] at hz
  exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val hz)

theorem seed_extend {p m : Nat} {base v : List Nat} (hv : v.Nodup)
    (hdis : ∀ a ∈ base, ∀ b ∈ v, a≠b) (hrange : ∀ b ∈ v, p ≤ b ∧ b ≤ m)
    (hbase : Valid p m base) (x : Mask v.length) (hc : ∃ c : Nat, (select v x).prod=c^3) :
    Valid p m (base ++ select v x) := by
  obtain ⟨hn,hl,hu,hr,b,hb⟩ := hbase
  obtain ⟨c,hc⟩ := hc
  have ss := select_sublist v x
  refine ⟨List.nodup_append.mpr ⟨hn,hv.sublist ss,fun a ha b hb => hdis a ha b (ss.subset hb)⟩,
    List.mem_append_left _ hl,List.mem_append_left _ hu,?_,b*c,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with ha|ha
    · exact hr t ha
    · exact hrange t (ss.subset ha)
  · rw [List.prod_append,hb,hc]; grind +ring

/-- Equal underlying sets force the identical choice of optional coordinates. -/
theorem selected_inj {v base : List Nat} (hv : v.Nodup) (hd : ∀ a ∈ base, ∀ b ∈ v, a≠b)
    {x y : Mask v.length} (h : ∀ z, z ∈ base++select v x ↔ z ∈ base++select v y) : x=y := by
  funext i
  have hn : v[i] ∉ base := fun e => hd _ e _ (List.getElem_mem i.isLt) rfl
  have hi := h v[i]
  simp only [List.mem_append, hn, false_or, selected_at v hv] at hi
  cases ex : x i <;> cases ey : y i <;> simp_all

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime

open OMA.Record329733BooleanSupport

theorem prime_family {p : Nat} (hp : Atomic p) (p0 : 972 ≤ p) :
    ∃ family : List (List Nat),
      2^(2*p-1-2*piN (3*p)) ≤ family.length ∧
      (∀ S ∈ family, Valid p (3*p) S) ∧
      family.Pairwise (fun S T => ¬∀ n, n ∈ S ↔ n ∈ T) := by
  obtain ⟨u,lo,hi,ne,hseed⟩ := prime_seed hp p0
  let z := 36*u^3
  let v := columns p z
  let r := rows p
  let seed := [p,2*p,3*p,z]
  have vnd : v.Nodup := columns_nodup p z
  have pos : 0 < p := by omega
  have bounds : ∀ b ∈ v, p ≤ b ∧ b ≤ 3*p := by
    intro b hb
    obtain ⟨lo,hi,_⟩ := (columns_mem pos).mp hb
    omega
  have dj : ∀ a ∈ seed, ∀ b ∈ v, a ≠ b := by
    intro a ha b hb
    obtain ⟨hl,hu,hb2,hbz⟩ := (columns_mem pos).mp hb
    simp [seed] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  have hcover : ∀ n ∈ v, ∀ q ∈ factors n, q ∈ r := fun _ hn _ hq => rows_cover_factors pos hn hq
  obtain ⟨xs,nd,count,solve⟩ := solution_masks _ _ (matrix r v)
  let make (x : Mask v.length) := seed++select v x
  refine ⟨xs.map make,?_,?_,?_⟩
  · have hv : v.length=2*p-3 := columns_length lo hi ne
    have hr : r.length+1=piN (3*p) := rows_length hp
    have exponent : v.length-2*r.length=2*p-1-2*piN (3*p) := by omega
    simpa [exponent] using count
  · intro S hS
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hS
    exact seed_extend vnd dj bounds hseed x (solution_gives_cube
      (fun n hn => by have := (bounds n hn).1;omega) hcover ((solve x).mp hx))
  · exact List.Pairwise.map make (fun _ _ hne equiv => hne (selected_inj vnd dj equiv)) nd

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
open OMA.Record329733BooleanSupport

end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime
end OMA.Record329733CubePrime

namespace OMA.Record329733CubePrime.Numerical

end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubePrime.Numerical
end OMA.Record329733CubePrime.Numerical

namespace OMA.Record329733CubeSmall

end OMA.Record329733CubeSmall

namespace OMA.Record329733CubeSmall

end OMA.Record329733CubeSmall

namespace OMA.Record329733CubeSmall

open OMA.S_oeis_a329733

end OMA.Record329733CubeSmall

namespace OMA.Record329733CubePrime.Mid

end OMA.Record329733CubePrime.Mid

namespace OMA.Record329733CubePrime.Mid

end OMA.Record329733CubePrime.Mid

namespace OMA.Record329733CubePrime.Mid
end OMA.Record329733CubePrime.Mid

namespace OMA.Record329733CubePrime.Mid
open OMA.S_oeis_a329733

end OMA.Record329733CubePrime.Mid

open OMA OMA.S_oeis_a329733

namespace OMA.Record329733CubePrime

open OMA.S_oeis_a329733

theorem atomic_iff_prime (p : Nat) : Atomic p ↔ p.Prime := Nat.prime_def.symm

theorem piN_eq_primeCounting (n : Nat) : piN n = Nat.primeCounting n := by
  classical
  unfold piN primes Nat.primeCounting Nat.primeCounting' Nat.count
  rw [List.countP_eq_length_filter]
  apply congrArg (fun f : Nat → Bool => ((List.range (n+1)).filter f).length)
  funext q
  by_cases h : q.Prime <;> simp [atomic_iff_prime,h]

private theorem prod_finset_of_nodup (s : List Nat) (h : s.Nodup) :
    (∏ n ∈ s.toFinset, n) = s.prod := by
  induction s with
  | nil => simp
  | cons n s ih =>
    have hn := List.nodup_cons.mp h
    have hf : n ∉ s.toFinset := by simpa using hn.1
    simp only [List.toFinset_cons,Finset.prod_insert hf,List.prod_cons,ih hn.2]

private theorem list_valid_iff {p m : Nat} {s : List Nat} (hd : s.Nodup) :
    Valid p m s ↔ validSet p m s.toFinset := by
  simp only [Valid,validSet,hd,true_and,List.mem_toFinset,prod_finset_of_nodup s hd]

theorem prime_a732 {p : Nat} (hp : p.Prime) (p0 : 972 ≤ p) : a732 p=3*p := by
  obtain ⟨⟨s,hs⟩,minimal⟩ := prime_endpoint_exact ((atomic_iff_prime p).mpr hp) p0
  let A := {m : Nat | ∃ S : Finset Nat, validSet p m S}
  have wit : 3*p ∈ A := ⟨s.toFinset,(list_valid_iff hs.1).mp hs⟩
  apply Nat.le_antisymm (Nat.sInf_le wit)
  obtain ⟨F,hF⟩ := Nat.sInf_mem (s := A) ⟨_,wit⟩
  exact minimal _ F.toList ((list_valid_iff F.nodup_toList).mpr (by simpa only [Finset.toList_toFinset] using hF))

theorem prime_count (p : Nat) (hp : p.Prime) (p0 : 972 ≤ p) :
    2^(2*p-1-2*Nat.primeCounting (3*p)) ≤ a p := by
  classical
  obtain ⟨family,count,valid,separate⟩ := prime_family ((atomic_iff_prime p).mpr hp) p0
  let L := family.map (fun s => s.toFinset)
  let F := L.toFinset
  have sep : L.Nodup := by
    exact separate.map _ (fun S T hn e => hn (fun n => by
      simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun u : Finset Nat => n ∈ u) e)))
  have incl : (F : Set (Finset Nat)) ⊆ {S : Finset Nat | validSet p (a732 p) S} := by
    intro S hS
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS : S ∈ L)
    rw [Set.mem_ofPred_eq,prime_a732 hp p0]
    exact (list_valid_iff (valid s hs).1).mp (valid s hs)
  have fin : ({S : Finset Nat | validSet p (a732 p) S} : Set (Finset Nat)).Finite := by
    apply ((Finset.Icc p (a732 p)).powerset.finite_toSet).subset
    intro S hS
    exact Finset.mem_powerset.mpr (fun n hn => Finset.mem_Icc.mpr (hS.2.2.1 n hn))
  rw [← piN_eq_primeCounting]
  calc
    _ ≤ family.length := count
    _ = L.length := (List.length_map ..).symm
    _ = F.card := (List.toFinset_card_of_nodup sep).symm
    _ = (F : Set (Finset Nat)).ncard := (Set.ncard_coe_finset F).symm
    _ ≤ a p := Set.ncard_le_ncard incl fin

end OMA.Record329733CubePrime

namespace OMA.Record329733PrimeInterval

end OMA.Record329733PrimeInterval

open Finset
namespace OMA.Record329733PrimeInterval

end OMA.Record329733PrimeInterval

namespace OMA.Record329733CubeTail

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail
end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

end OMA.Record329733CubeTail

namespace OMA.Record329733CubeTail

end OMA.Record329733CubeTail

-- Step proof (proverF2r for @YevhenDiachenko0): a consequence of the copied lemmas.
theorem OMA.solution : OMA.R_oeis_a329733_R1_H1_R1.H2 :=
  fun p hp p0 => OMA.Record329733CubePrime.prime_count p hp p0
