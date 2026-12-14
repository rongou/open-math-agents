import OMAStatements.S_oeis_a119485
import Mathlib.Data.Nat.ModEq

open OMA.S_oeis_a119485

private def possible (S : Finset ℕ) (key : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | t+1, L =>
    let d := L.length.gcd 12
    (List.range L.length).any fun i =>
      decide (L.getD i 0 ∈ S) &&
      (i%d == key%d) &&
      possible S key t (L.drop (i+1) ++ L.take i)

private theorem possible_of_outs {S : Finset ℕ} {k key : ℕ} (hk : k-1 ≡ key [MOD 12])
    (t : ℕ) (L : List ℕ) (hlen : t≤L.length)
    (play : ∀ x ∈ outs k t L, x∈S) : possible S key t L=true := by
  induction t generalizing L with
  | zero => rfl
  | succ t ih =>
    let i := (k-1)%L.length
    let R := L.drop (i+1)++L.take i
    have hi : i<L.length := Nat.mod_lt _ (by omega)
    change ∀ x ∈ L.getD i 0 :: outs k t R, x∈S at play
    have hR : R.length = L.length-1 := by
      simp [R, Nat.min_eq_left hi.le]
      omega
    have hmem := play _ List.mem_cons_self
    have htail : ∀ x ∈ outs k t R, x∈S :=
      fun _ hx => play _ (List.mem_cons_of_mem _ hx)
    have hd : i%L.length.gcd 12=key%L.length.gcd 12 :=
      ((Nat.mod_modEq (k-1) L.length).of_dvd (Nat.gcd_dvd_left _ _)).trans
        (hk.of_dvd (Nat.gcd_dvd_right _ _))
    rw [possible, List.any_eq_true]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    simp only [decide_eq_true hmem, hd, beq_self_eq_true, Bool.true_and]
    exact ih R (by omega) htail

-- Same five-child witness as Daniel Zagaynov's merged disproof.
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a119485.main) := by
  intro h
  let S : Finset ℕ := {1,3,14,23,33}
  have good := ((h 64 (by decide)).mpr (Or.inl ⟨6,by decide⟩))
  obtain ⟨k,_,he⟩ := good S (by decide)
  have hcard : S.card=5 := by decide
  rw [hcard] at he
  let v : Fin 12 := ⟨(k-1)%12, Nat.mod_lt _ (by decide)⟩
  have hk : k-1 ≡ v.val [MOD 12] := (Nat.mod_modEq _ _).symm
  have hv := possible_of_outs hk 5 (List.range' 1 64) (by decide)
    (fun x hx => he ▸ List.mem_toFinset.mpr hx)
  have cert : ∀ u : Fin 12, possible S u.val 5 (List.range' 1 64)=false := by decide
  rw [cert v] at hv
  contradiction
