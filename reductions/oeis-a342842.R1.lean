import OMAStatements.S_oeis_a342842
import Mathlib

/-!
Ordered enumeration and uniqueness follow from elementary properties of the
two maps. The remaining questions concern reaching a multiple of three while
iterating the reverse map, and reaching the missing residue class while
iterating the accelerated forward Collatz map.
-/

namespace OMA.R_oeis_a342842_R1
open OMA.S_oeis_a342842

/-- Every row eventually enters the doubling tail. -/
def H1 : Prop := ∀ p : ℕ, 0 < p → ∃ k : ℕ, 3 ∣ iterateAt (p,k)

/-- Every target reaches a source of the reverse map under the accelerated forward map. -/
def H2 : Prop :=
  let forward (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2
  ∀ m : ℕ, 0 < m → ∃ j, forward^[j] (3*m+2) % 6 = 4

theorem step_inj : Function.Injective step := by
  intro x y he
  unfold step at he
  split at he <;> split at he <;> omega

private theorem step_not_source (n : ℕ) : step n % 6 ≠ 4 := by
  unfold step
  split <;> omega

private theorem no_repeat {p q k l : ℕ} (hp : 0 < p) (hq : 0 < q)
    (he : iterateAt (p,k) = iterateAt (q,l)) : p = q ∧ k = l := by
  have cancel {a b i j : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : i ≤ j)
      (heq : iterateAt (a,i) = iterateAt (b,j)) : a = b ∧ i = j := by
    change step^[i] (6*a-2) = step^[j] (6*b-2) at heq
    let d := j-i
    have e : j = i+d := by dsimp [d]; omega
    rw [e, Function.iterate_add_apply] at heq
    have hroot := (step_inj.iterate i) heq
    cases hd : d with
    | zero =>
      simp [hd] at hroot
      omega
    | succ t =>
      rw [hd, Function.iterate_succ_apply'] at hroot
      have := step_not_source (step^[t] (6*b-2))
      omega
  rcases le_total k l with h|h
  · exact cancel hp hq h he
  · have hh := cancel hq hp h he.symm
    exact ⟨hh.1.symm,hh.2.symm⟩

private theorem after_three {n : ℕ} (hn : 3 ∣ n) (j : ℕ) : 3 ∣ step^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    generalize he : step^[j] n = z at *
    rw [step,if_neg (show z%3 ≠ 2 by omega)]
    exact dvd_mul_of_dvd_right ih 2

private theorem hit_surjects (h : H2) (m : ℕ) (hm : 0 < m) :
    ∃ w, IsHit w ∧ iterateAt w = 3*m+2 := by
  let forward (x : ℕ) := if x%2 = 0 then x/2 else (3*x+1)/2
  change ∀ m : ℕ, 0 < m → ∃ j, forward^[j] (3*m+2) % 6 = 4 at h
  have inverse {x : ℕ} (hx : x%6 ≠ 4) : step (forward x) = x := by
    unfold forward step
    split <;> split <;> omega
  obtain ⟨j,hj⟩ := h m hm
  have back (x j : ℕ) (hj : forward^[j] x % 6 = 4) :
      ∃ p k : ℕ, 0 < p ∧ step^[k] (6*p-2) = x := by
    induction j generalizing x with
    | zero =>
      change x % 6 = 4 at hj
      exact ⟨(x+2)/6,0,by omega, by change 6*((x+2)/6)-2=x; omega⟩
    | succ j ih =>
      by_cases hx : x%6 = 4
      · exact ⟨(x+2)/6,0,by omega, by change 6*((x+2)/6)-2=x; omega⟩
      rw [Function.iterate_succ_apply] at hj
      obtain ⟨p,k,hp,hk⟩ := ih (forward x) hj
      exact ⟨p,k+1,hp,by rw [Function.iterate_succ_apply',hk,inverse hx]⟩
  obtain ⟨p,k,hp,he⟩ := back _ _ hj
  have hk : 0 < k := by
    by_contra! hz
    simp only [show k = 0 by omega,Function.iterate_zero, id_eq] at he
    omega
  exact ⟨(p,k),⟨hp,hk,m,hm,he⟩,he⟩

private theorem enumerate_hits (h : H1) :
    ∃ hits : ℕ → ℕ × ℕ, (∀ w, IsHit w ↔ ∃ i, hits i = w) ∧
      ∀ i j : ℕ, i < j → (hits i).1 < (hits j).1 ∨
      ((hits i).1 = (hits j).1 ∧ (hits i).2 < (hits j).2) := by
  classical
  let width (p : ℕ) := if hp : 0 < p then Nat.find (h p hp) + 1 else 1
  let start (p : ℕ) := ∑ t ∈ Finset.range p, width t
  have start_add (p : ℕ) : start (p+1) = start p + width p := Finset.sum_range_succ _ _
  have inc : StrictMono start := strictMono_nat_of_lt_succ fun p => by
    rw [start_add]
    have : 0 < width p := by dsimp [width]; split <;> omega
    omega
  have limit {w : ℕ × ℕ} (hw : IsHit w) : w.2 < width w.1 := by
    obtain ⟨hp,hk,m,hm,he⟩ := hw
    let t := Nat.find (h w.1 hp)
    have hd : 3 ∣ step^[t] (6*w.1-2) := Nat.find_spec (h w.1 hp)
    have : w.2 < t := by
      by_contra! hle
      have hl := after_three hd (w.2-t)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle] at hl
      change step^[w.2] (6*w.1-2) = _ at he
      omega
    simpa only [width,dif_pos hp] using Nat.lt_succ_of_lt this
  let code (w : ℕ × ℕ) := start w.1 + w.2
  have sep {u v : ℕ × ℕ} (hu : IsHit u) (hl : u.1 < v.1) : code u < code v := by
    have := limit hu
    have hnext := inc.monotone (Nat.succ_le_of_lt hl)
    rw [start_add] at hnext
    dsimp [code]
    omega
  have ordered {u v : ℕ × ℕ} (hu : IsHit u) (hv : IsHit v) (hle : code u < code v) :
      u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2) := by
    rcases lt_trichotomy u.1 v.1 with hl|he|hg
    · exact Or.inl hl
    · exact Or.inr ⟨he,by simpa [code,he] using hle⟩
    · exact False.elim ((sep hv hg).not_gt hle)
  have inj {u v : ℕ × ℕ} (hu : IsHit u) (hv : IsHit v) (he : code u = code v) : u = v := by
    have e : u.1 = v.1 := by
      rcases lt_trichotomy u.1 v.1 with hl|heq|hg
      · exact False.elim ((sep hu hl).ne he)
      · exact heq
      · exact False.elim ((sep hv hg).ne he.symm)
    exact Prod.ext e (by simpa [code,e] using he)
  let used (c : ℕ) := ∃ w, IsHit w ∧ code w = c
  have infinite : (Set.ofPred used).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    let p := b+2
    have hp : 0 < p := by dsimp [p];omega
    have he : iterateAt (p,1) = 3*(4*p-2)+2 := by
      simp only [iterateAt,Function.iterate_one,step]
      split <;> omega
    have hh : IsHit (p,1) := ⟨hp,Nat.zero_lt_one,4*p-2,by omega,he⟩
    have hbound := inc.id_le p
    exact ⟨code (p,1),⟨(p,1),hh,rfl⟩,by dsimp [code,p] at *; omega⟩
  choose hits good values using (fun i => Nat.nth_mem_of_infinite infinite i)
  refine ⟨hits,?_,fun i j hlt => ordered (good i) (good j) ?_⟩
  · intro w
    constructor
    · intro hw
      let c := code w
      have hc : used c := ⟨w,hw,rfl⟩
      refine ⟨Nat.count used c,inj (good _) hw ?_⟩
      rw [values _,Nat.nth_count hc]
    · rintro ⟨i,rfl⟩
      exact good i
  · rw [values,values]
    exact Nat.nth_strictMono infinite hlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342842.main := by
  intro ha hb
  obtain ⟨f,he,hs⟩ := enumerate_hits ha
  refine ⟨f,he,hs,?_,?_⟩
  · intro i j h
    have hi := (he (f i)).2 ⟨i,rfl⟩
    have hj := (he (f j)).2 ⟨j,rfl⟩
    obtain ⟨m,hm,hmi⟩ := hi.2.2
    obtain ⟨n,hn,hnj⟩ := hj.2.2
    dsimp only at h
    rw [hmi,hnj] at h
    have hv : iterateAt (f i) = iterateAt (f j) := by omega
    have eq := no_repeat hi.1 hj.1 hv
    rcases lt_trichotomy i j with h|h|h
    · rcases hs i j h with h|⟨h1,h2⟩ <;> omega
    · exact h
    · rcases hs j i h with h|⟨h1,h2⟩ <;> omega
  · intro x
    obtain ⟨w,hw,hv⟩ := hit_surjects hb (x+1) (by omega)
    obtain ⟨i,hi⟩ := (he w).1 hw
    exact ⟨i,by change (iterateAt (f i)-2)/3-1 = x; rw [hi,hv];omega⟩

end OMA.R_oeis_a342842_R1
