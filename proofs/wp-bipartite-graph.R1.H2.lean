import OMAReductions.R_wp_bipartite_graph_R1

/-
Adapted from Matthew J. Colbrook and Catherine Drysdale,
Crown graphs maximise the representation number of bipartite graphs,
https://github.com/miinadietrich/crown_graphs_maximise at
f7496aebabdac7ec8c64ce8f0e14072e8038bd5a (Apache-2.0).
The paired-word construction follows Mozhui and Krishna. This file selects
the constructive three-uniform case, keeps its induced-subgraph and relabelling
proofs, and supplies the interface to the eight-vertex target.
Crown graph representation bounds
Copyright 2026 Matthew J. Colbrook and Catherine Drysdale.

The certificate replay helpers in lean/generated/CertificateReplay.lean,
CertificateReplaySix.lean, CertificateReplayDirectKernel.lean and
CertificateOriginalCache.lean adapt Mathlib/Tactic/Sat/FromLRAT.lean
by Mario Carneiro, distributed under the Apache License, Version 2.0.

The proof development uses Lean, its standard library, mathlib and the
dependencies identified in lean/lake-manifest.json. These dependencies retain
their respective copyright notices and licences. External checking tools
and their licences are listed in tools/pins.json and docs/dependencies.md.

The paired word construction follows the construction of Mozhui and Krishna,
as developed in the accompanying paper by Colbrook and Drysdale. Mathematical
sources and the formal theorem map are listed in docs/mathematics.md.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

private theorem bj {V : Type*} {r : V → V → Prop} {u w : List V}
    (h : w.IsChain r) (hs : u <:+: w) : u.IsChain r := by
  obtain ⟨a,b,rfl⟩ := hs
  exact h.left_of_append.right_of_append

/- Source module Crown.Definitions -/
namespace Crown


def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b


def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)


def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k


def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)


def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w


end Crown

/- Source module Crown.Words -/
namespace Crown

variable {V : Type*} [DecidableEq V]

theorem restrictPair_comm (w : List V) (a b : V) :
    restrictPair w a b = restrictPair w b a := by
  simp [restrictPair, or_comm]

theorem alternates_comm (w : List V) (a b : V) :
    Alternates w a b ↔ Alternates w b a := by
  rw [Alternates, Alternates, restrictPair_comm]

theorem restrictPair_append (u w : List V) (a b : V) :
    restrictPair (u ++ w) a b = restrictPair u a b ++ restrictPair w a b := by
  simp [restrictPair]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem co {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, List.isChain_map, hf.ne_iff]


theorem not_alternates_of_repeat {w : List V} {a b x : V}
    (h : [x, x] <:+: restrictPair w a b) : ¬Alternates w a b := by
  intro hc
  have hx := bj hc h
  simp at hx


theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, co e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))



def ac (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem aw (p : V → Prop) [DecidablePred p] (w : List V) :
    (ac p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold ac
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem cp (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem bd (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (ac p w) a b ↔ Alternates w a.val b.val := by
  rw [← co Subtype.val Subtype.val_injective, aw]
  simp only [Alternates, cp p w a.val b.val a.property b.property]

theorem bz (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (ac p w).count a = w.count a.val := by
  rw [← List.count_map_of_injective (ac p w) Subtype.val
    Subtype.val_injective, aw]
  exact List.count_filter (by simp [a.property])


theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (ac p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (bz p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (ac p w) =
        @List.count _ Subtype.instBEq a (ac p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [bd]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem ce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨ac p w, represents_induce hw p⟩



theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := ce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)



end Crown

/- Source module Crown.Ranks -/
namespace Crown.Ranks

universe u v w
variable {I : Type u} {V : Type v} {X : Type w}

abbrev InitialRow (I : Type u) := I → Option (Fin 3)
abbrev CompletedRow (I : Type u) := I → Fin 5

variable {ρ σ : InitialRow I} {r : CompletedRow I}

def prescribed (u : Fin 3) : Fin 5 := ⟨u.val + 1, by omega⟩

def completeEntry (a : Option (Fin 3)) (t : Bool) : Fin 5 :=
  match a with
  | none => if t then 4 else 0
  | some u => prescribed u

def complete (ρ : InitialRow I) (t : Bool) : CompletedRow I :=
  fun i => completeEntry (ρ i) t

def StrictBelow (r s : CompletedRow I) : Prop := ∀ i, r i < s i

end Crown.Ranks

/- Source module Crown.Orders -/
namespace Crown.Orders

open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def enumeration : List V := (Finset.univ : Finset V).toList

theorem mem_enumeration (b : V) : b ∈ enumeration (V := V) := by
  simp [enumeration]

theorem enumeration_nodup : (enumeration (V := V)).Nodup := Finset.nodup_toList _

noncomputable def ah {K : Type*} [LinearOrder K] (key : V → K) : List V :=
  (enumeration (V := V)).mergeSort (fun b c => key b ≤ key c)

theorem cg {K : Type*} [LinearOrder K] (key : V → K) :
    (ah key).Perm enumeration := List.mergeSort_perm _ _

theorem sortByKey_nodup {K : Type*} [LinearOrder K] (key : V → K) :
    (ah key).Nodup := (cg key).nodup_iff.mpr enumeration_nodup

theorem bn {K : Type*} [LinearOrder K] (key : V → K) (b : V) :
    b ∈ ah key := (cg key).mem_iff.mpr (mem_enumeration b)

theorem cq {K : Type*} [LinearOrder K] (key : V → K) :
    (ah key).Pairwise (fun b c => key b ≤ key c) := by
  let rel : V → V → Prop := fun b c => key b ≤ key c
  let : IsTrans V rel := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel enumeration

variable [DecidableEq V]

def Before (l : List V) (b c : V) : Prop := l.idxOf b < l.idxOf c

theorem br {K : Type*} [LinearOrder K] (key : V → K)
    (h : Before (ah key) b c) : key b ≤ key c := by
  have hb := List.idxOf_lt_length_iff.mpr (bn key b)
  have hc := List.idxOf_lt_length_iff.mpr (bn key c)
  have hs := List.pairwise_iff_getElem.mp (cq key)
    _ _ hb hc h
  simpa using hs

omit [Fintype V] in
theorem before_or_before (l : List V) (hb : b ∈ l) (_hc : c ∈ l) (hbc : b ≠ c) :
    Before l b c ∨ Before l c b := by
  have hn : l.idxOf b ≠ l.idxOf c := fun h => hbc ((List.idxOf_inj hb).mp h)
  exact lt_or_gt_of_ne hn

variable {k : ℕ}

def rankSum (r : V → Ranks.CompletedRow (Fin k)) (b : V) : ℕ :=
  ∑ i, (r b i).val

noncomputable def firstKey (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) (b : V) :
    ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  toLex ((r b z).val, toLex (OrderDual.toDual (rankSum r b), enumeration.idxOf b))

noncomputable def af (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) : List V :=
  ah (firstKey r z)

noncomputable def cl (r : V → Ranks.CompletedRow (Fin k))
    (z i : Fin k) (b : V) : ℕ ×ₗ ℕᵒᵈ :=
  toLex ((r b i).val, OrderDual.toDual ((af r z).idxOf b))

noncomputable def aq (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) : List V :=
  if i = z then af r z else ah (cl r z i)

theorem orders_nodup (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) :
    (aq r z i).Nodup := by
  unfold aq af
  split <;> apply sortByKey_nodup

theorem cw (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) (b : V) :
    b ∈ aq r z i := by
  unfold aq af
  split <;> apply bn

theorem ao (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k)
    (h : Before (af r z) b c) :
    (r b z).val ≤ (r c z).val ∧
      ((r b z).val = (r c z).val → rankSum r c ≤ rankSum r b) := by
  have hh := br (firstKey r z) h
  have hh' := Prod.Lex.toLex_le_toLex'.mp hh
  refine ⟨hh'.1, ?_⟩
  intro he
  have hh'' := Prod.Lex.toLex_le_toLex'.mp (hh'.2 he)
  exact hh''.1

theorem am (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (ah (cl r z i)) b c) :
    (r b i).val ≤ (r c i).val ∧
      ((r b i).val = (r c i).val →
        (af r z).idxOf c ≤ (af r z).idxOf b) := by
  exact Prod.Lex.toLex_le_toLex'.mp (br (cl r z i) h)

theorem cc (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (aq r z i) b c) : r b i ≤ r c i := by
  by_cases hi : i = z
  · subst i
    have h' : Before (af r z) b c := by simpa [aq] using h
    exact (ao r z h').1
  · have h' : Before (ah (cl r z i)) b c := by
      simpa [aq, hi] using h
    exact (am r z i h').1


theorem all_before_strict (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (z : Fin k) (h : ∀ i, Before (aq r z i) b c) : Ranks.StrictBelow (r b) (r c) := by
  have hz : Before (af r z) b c := by simpa [aq] using h z
  have hle : ∀ i, (r b i).val ≤ (r c i).val := fun i => cc r z i (h i)
  have hstrict : ∀ i, i ≠ z → (r b i).val < (r c i).val := by
    intro i hi
    have h' : Before (ah (cl r z i)) b c := by
      simpa [aq, hi] using h i
    have he := (am r z i h').2
    change (af r z).idxOf b < (af r z).idxOf c at hz
    have hneq : (r b i).val ≠ (r c i).val := fun hh => (not_le_of_gt hz) (he hh)
    exact lt_of_le_of_ne (hle i) hneq
  have hzlt : (r b z).val < (r c z).val := by
    have hneq : (r b z).val ≠ (r c z).val := by
      intro he
      have hsumle := (ao r z hz).2 he
      have hother : ∃ i : Fin k, i ≠ z := by
        by_cases hz0 : z = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hz0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
      obtain ⟨i, hi⟩ := hother
      have hsumlt : rankSum r b < rankSum r c :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
      exact (not_le_of_gt hsumlt) hsumle
    exact lt_of_le_of_ne (hle z) hneq
  intro i
  by_cases hi : i = z
  · simpa [hi] using hzlt
  · exact hstrict i hi


theorem coordinate_orders (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (hn : ∀ b c, b ≠ c → ¬ Ranks.StrictBelow (r b) (r c)) :
    ∃ π : Fin k → List V,
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨aq r z, fun i => ⟨orders_nodup r z i, cw r z i⟩,
    fun i b c h => cc r z i h, ?_⟩
  have hex : ∀ b c, b ≠ c → ∃ i, Before (aq r z i) b c := by
    intro b c hbc
    by_contra! hnone
    have hall : ∀ i, Before (aq r z i) c b := by
      intro i
      exact (before_or_before _ (cw r z i b) (cw r z i c) hbc).resolve_left
        (hnone i)
    exact hn c b (Ne.symm hbc) (all_before_strict hk r z hall)
  intro b c hbc
  exact ⟨hex b c hbc, hex c b (Ne.symm hbc)⟩


end Crown.Orders

/- Source module Crown.Blocks -/
namespace Crown.Blocks

open scoped BigOperators

variable {k : ℕ} {B : Type*} [DecidableEq B]

abbrev Alphabet (k : ℕ) (B : Type*) := Sum (Fin k × Bool) B

-- Use the equality test chosen by `Crown.Uniform`, including on the sum type.
local instance : BEq (Alphabet k B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Alphabet k B) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def x (i : Fin k) : Alphabet k B := Sum.inl (i, false)
def y (i : Fin k) : Alphabet k B := Sum.inl (i, true)

def gap (rank : B → Fin 5) (π : List B) (j : Fin 5) : List (Alphabet k B) :=
  (π.filter fun b => rank b = j).map Sum.inr

def ai (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    List (Alphabet k B) :=
  gap (fun b => r b i) (π i) 0 ++ [x i] ++
  gap (fun b => r b i) (π i) 1 ++ [y i] ++
  gap (fun b => r b i) (π i) 2 ++ [x i] ++
  gap (fun b => r b i) (π i) 3 ++ [y i] ++
  gap (fun b => r b i) (π i) 4

def au (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun j => j ≠ i ∧ j ≠ finRotate k i

def ab (i : Fin k) : List (Alphabet k B) :=
  (au i).map y ++ (au i).map x

def bv (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) :
    List (Alphabet k B) :=
  (List.finRange k).flatMap fun i => ai r π i ++ ab i

theorem count_gap_left (rank : B → Fin 5) (π : List B) (j : Fin 5)
    (a : Fin k × Bool) : (gap rank π j).count (Sum.inl a) = 0 := by
  simp [gap, List.count_eq_zero]

theorem cb (rank : B → Fin 5) (π : List B) (j : Fin 5) (b : B) :
    (gap rank π j : List (Alphabet k B)).count (Sum.inr b) =
      if rank b = j then π.count b else 0 := by
  rw [gap, List.count_map_of_injective _ Sum.inr Sum.inr_injective]
  by_cases h : rank b = j
  · simp [h]
  · simp [h, List.count_eq_zero]

theorem count_block_left (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (ai r π i).count (Sum.inl (j, side)) = if j = i then 2 else 0 := by
  simp only [ai, List.count_append, count_gap_left]
  by_cases h : j = i
  · subst j
    cases side <;> simp [x, y]
  · cases side <;> simp [x, y, h, Ne.symm h]

theorem count_block_right (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (b : B) : (ai r π i).count (Sum.inr b) = (π i).count b := by
  have hb : r b i = 0 ∨ r b i = 1 ∨ r b i = 2 ∨ r b i = 3 ∨ r b i = 4 := by
    have hv := (r b i).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hb with hb | hb | hb | hb | hb <;>
    simp [ai, x, y, cb, hb]

theorem ca (is : List (Fin k)) (a b : Bool) (j : Fin k) :
    (is.map (fun i => Sum.inl (i, a) : Fin k → Alphabet k B)).count (Sum.inl (j, b)) =
      if a = b then is.count j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases a <;> cases b <;> simp [ih, List.count_cons]

theorem cn (i j : Fin k) :
    (au i).count j = if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  simp only [au]
  split_ifs with h
  · rw [List.count_filter (by simpa only [decide_eq_true_eq] using h), List.count_finRange]
  · apply List.count_eq_zero.mpr
    simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using h

theorem ax (i j : Fin k) (side : Bool) :
    (ab i : List (Alphabet k B)).count (Sum.inl (j, side)) =
      if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  rw [ab, List.count_append]
  change ((au i).map (fun j => Sum.inl (j, true) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) +
    ((au i).map (fun j => Sum.inl (j, false) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) = _
  rw [ca, ca]
  cases side <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_add, add_zero, cn]

theorem cf (i : Fin k) (b : B) :
    (ab i : List (Alphabet k B)).count (Sum.inr b) = 0 := by
  simp [ab, x, y, List.count_eq_zero]

theorem rotate_ne (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split_ifs at hv with hi
    · simp [hi] at hv
      omega
    · omega

theorem ay (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (ai r π i ++ ab i).count (Sum.inl (j, side)) +
      (if j = finRotate k i then 1 else 0) = 1 + (if j = i then 1 else 0) := by
  have hi := rotate_ne hk i
  simp only [List.count_append, count_block_left, ax]
  by_cases hji : j = i <;> by_cases hjr : j = finRotate k i <;>
    simp_all

theorem count_word_eq_sum (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a : Alphabet k B) :
    (bv r π).count a = ∑ i : Fin k, (ai r π i ++ ab i).count a := by
  rw [bv, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange k)]
  simp


theorem word_uniform (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k))
    (π : Fin k → List B) (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) :
    Crown.Uniform k (bv r π) := by
  intro a
  rw [count_word_eq_sum]
  cases a with
  | inr b =>
    have hc : ∀ i, (ai r π i ++ ab i).count (Sum.inr b) = 1 := by
      intro i
      simp only [List.count_append, count_block_right, cf, Nat.add_zero]
      exact List.count_eq_one_of_mem (hπ i).1 ((hπ i).2 b)
    simp [hc]
  | inl a =>
    obtain ⟨j, side⟩ := a
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => ay hk r π i j side)
    have hr : (∑ i : Fin k, if j = finRotate k i then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (finRotate k) (fun i => if j = i then (1 : ℕ) else 0)]
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr] at hs
    have hone : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    have hj : (∑ i : Fin k, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [hone, hj] at hs
    omega

theorem al (d : B) (l : List B) (b c : B) :
    Crown.restrictPair (d :: l) b c =
      if d = b ∨ d = c then d :: Crown.restrictPair l b c else Crown.restrictPair l b c := by
  simp [Crown.restrictPair, List.filter_cons]

theorem ad (l : List B) (b c : B) (hb : b ∉ l) :
    Crown.restrictPair l b c = l.filter (fun x => x = c) := by
  apply List.filter_congr
  intro d hd
  have hdb : d ≠ b := fun he => hb (he ▸ hd)
  simp [hdb]


theorem bm (l : List B) (hn : l.Nodup) (b c : B)
    (hb : b ∈ l) (hc : c ∈ l) (hbc : b ≠ c) :
    Crown.restrictPair l b c = if l.idxOf b < l.idxOf c then [b, c] else [c, b] := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hdb : d = b
    · subst d
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hbc)
      have ht : Crown.restrictPair l b c = [c] := by
        rw [ad l b c hn'.1, List.filter_eq,
          List.count_eq_one_of_mem hn'.2 hcl]
        rfl
      simp [al, ht, hbc]
    by_cases hdc : d = c
    · subst d
      have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left hbc
      have ht : Crown.restrictPair l b c = [b] := by
        rw [Crown.restrictPair_comm, ad l c b hn'.1,
          List.filter_eq, List.count_eq_one_of_mem hn'.2 hbl]
        rfl
      simp [al, ht, hbc.symm]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hdb)
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
      have hh := ih hn'.2 hbl hcl
      simpa [al, Orders.Before, List.idxOf_cons, hdb, hdc,
        Ne.symm hdb, Ne.symm hdc] using hh

def buckets (rank : B → Fin 5) (l : List B) : List B :=
  l.filter (fun b => rank b = 0) ++ l.filter (fun b => rank b = 1) ++
    l.filter (fun b => rank b = 2) ++ l.filter (fun b => rank b = 3) ++
      l.filter (fun b => rank b = 4)

omit [DecidableEq B] in

theorem buckets_eq (rank : B → Fin 5) (l : List B)
    (hs : l.Pairwise (fun b c => rank b ≤ rank c)) : buckets rank l = l := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp hs
    have hz : ∀ j : Fin 5, j < rank d → l.filter (fun b => rank b = j) = [] := by
      intro j hj
      apply List.filter_eq_nil_iff.mpr
      intro b hb he
      have he' : rank b = j := of_decide_eq_true he
      have hh := hd b hb
      rw [he'] at hh
      exact (not_le_of_gt hj) hh
    have hi := ih hl
    have hr : rank d = 0 ∨ rank d = 1 ∨ rank d = 2 ∨ rank d = 3 ∨ rank d = 4 := by
      have hv := (rank d).isLt
      simp only [Fin.ext_iff]
      omega
    conv_rhs => rw [← hi]
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [buckets, hr, hz]

theorem cu (l : List B) (hn : l.Nodup) (rank : B → Fin 5)
    (hm : ∀ b c, Orders.Before l b c → rank b ≤ rank c) :
    l.Pairwise (fun b c => rank b ≤ rank c) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply hm
  simpa only [Orders.Before, hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij

def aa (w : List (Alphabet k B)) : List B := w.filterMap Sum.getRight?

omit [DecidableEq B] in
theorem cd (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (hs : (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    aa (ai r π i) = π i := by
  simpa [aa, ai, gap, x, y, List.filterMap_map, List.filterMap_cons,
    Sum.getRight?, Function.comp_def,
    buckets] using buckets_eq (fun b => r b i) (π i) hs

omit [DecidableEq B] in
theorem bh (i : Fin k) :
    aa (ab i : List (Alphabet k B)) = [] := by
  simp [aa, ab, x, y, List.filterMap_map, Function.comp_def]

omit [DecidableEq B] in
theorem ch (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    aa (bv r π) = (List.finRange k).flatMap π := by
  simp only [aa, bv, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro i _
  change aa (ai r π i ++ ab i) = π i
  simp only [aa, List.filterMap_append]
  change aa (ai r π i) ++ aa (ab i) = π i
  rw [cd r π i (hs i), bh, List.append_nil]

theorem bb (w : List (Alphabet k B)) (b c : B) :
    Crown.restrictPair w (Sum.inr b) (Sum.inr c) =
      (Crown.restrictPair (aa w) b c).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a => simpa [Crown.restrictPair, aa, List.filterMap_cons] using ih
    | inr a =>
      by_cases h : a = b ∨ a = c <;>
        simp [Crown.restrictPair, aa, h] at ih ⊢ <;> exact ih

omit [DecidableEq B] in
theorem bu (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : ai r π i <:+: bv r π := by
  obtain ⟨as, bs, he⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  refine ⟨as.flatMap (fun j => ai r π j ++ ab j),
    ab i ++ bs.flatMap (fun j => ai r π j ++ ab j), ?_⟩
  simp [bv, he, List.flatMap_append, List.append_assoc]

theorem ak (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a b : Fin k × Bool) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inl b) = [] := by
  simp [Crown.restrictPair, gap, List.filter_map, Function.comp_def]

theorem bx (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (s t : Bool) (hij : i ≠ j) :
    ¬ Crown.Alternates (bv r π) (Sum.inl (i, s)) (Sum.inl (j, t)) := by
  have hr : Crown.restrictPair (ai r π i) (Sum.inl (i, s)) (Sum.inl (j, t)) =
      [Sum.inl (i, s), Sum.inl (i, s)] := by
    simp only [ai, Crown.restrictPair_append, ak]
    cases s <;> cases t <;>
      simp [Crown.restrictPair, x, y, hij]
  apply Crown.not_alternates_of_repeat (x := Sum.inl (i, s))
  rw [← hr]
  exact List.IsInfix.filter _ (bu r π i)

def ae (b c : B) (t : Bool) : List B := if t then [b, c] else [c, b]

omit [DecidableEq B] in
theorem cv (b c : B) (s t : Bool) (w : List B)
    (hc : (ae b c s ++ ae b c t ++ w).IsChain (· ≠ ·)) : s = t := by
  cases s <;> cases t <;> first | rfl | simp [ae, List.isChain_cons_cons] at hc

omit [DecidableEq B] in
theorem ck (b c : B) (t : Bool) (ts : List Bool)
    (hc : (ae b c t ++ ts.flatMap (ae b c)).IsChain (· ≠ ·)) :
    ∀ u ∈ ts, u = t := by
  induction ts generalizing t with
  | nil => simp
  | cons s ts ih =>
    have he : t = s := cv b c t s (ts.flatMap (ae b c))
      (by simpa only [List.flatMap_cons, List.append_assoc] using hc)
    have ht : (ae b c s ++ ts.flatMap (ae b c)).IsChain (· ≠ ·) := by
      cases t <;> exact hc.tail.tail
    intro u hu
    rcases List.mem_cons.mp hu with hus | hu
    · exact hus.trans he.symm
    · exact (ih s ht u hu).trans he.symm

omit [DecidableEq B] in
theorem bc (b c : B) (ts : List Bool)
    (hf : false ∈ ts) (ht : true ∈ ts) :
    ¬ (ts.flatMap (ae b c)).IsChain (· ≠ ·) := by
  intro hc
  cases ts with
  | nil => simp at hf
  | cons s ts =>
    have hh := ck b c s ts hc
    cases s with
    | false => exact Bool.noConfusion (hh true (by simpa using ht))
    | true => exact Bool.noConfusion (hh false (by simpa using hf))

theorem cj (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates ((List.finRange k).flatMap π) b c := by
  let ts : List Bool := (List.finRange k).map fun i => decide ((π i).idxOf b < (π i).idxOf c)
  have hrestrict : Crown.restrictPair ((List.finRange k).flatMap π) b c =
      ts.flatMap (ae b c) := by
    simp only [Crown.restrictPair, List.filter_flatMap, ts, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simpa only [Crown.restrictPair, ae, decide_eq_true_eq] using
      bm (π i) (hπ i).1 b c ((hπ i).2 b) ((hπ i).2 c) hbc
  have htrue : true ∈ ts := by
    obtain ⟨i, hi⟩ := hf
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  have hfalse : false ∈ ts := by
    obtain ⟨i, hi⟩ := hr
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_false (not_lt_of_gt hi)⟩
  unfold Crown.Alternates
  rw [hrestrict]
  exact bc b c ts hfalse htrue

theorem cr (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates (bv r π) (Sum.inr b) (Sum.inr c) := by
  have hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i) :=
    fun i => cu (π i) (hπ i).1 (fun b => r b i) (hm i)
  unfold Crown.Alternates
  rw [bb, ch r π hs, List.isChain_map]
  simpa only [Sum.inr.injEq, ne_eq, Crown.Alternates] using cj π hπ b c hbc hf hr

theorem bl (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) : Crown.restrictPair (ai r π j) (x i) (y i) =
      if j = i then [x i, y i, x i, y i] else [] := by
  simp only [ai, x, y, Crown.restrictPair_append, ak]
  by_cases h : j = i
  · subst j
    simp [Crown.restrictPair]
  · simp [Crown.restrictPair, h]

theorem bf (js : List (Fin k)) (side : Bool) (i : Fin k) :
    Crown.restrictPair (js.map (fun j => Sum.inl (j, side) : Fin k → Alphabet k B))
      (x i) (y i) = List.replicate (js.count i) (Sum.inl (i, side)) := by
  cases side <;>
    simp [Crown.restrictPair, x, y, List.filter_map, Function.comp_def,
      List.filter_eq, List.map_replicate]

theorem ba (i j : Fin k) :
    Crown.restrictPair (ab j : List (Alphabet k B)) (x i) (y i) =
      if i ≠ j ∧ i ≠ finRotate k j then [y i, x i] else [] := by
  rw [ab, Crown.restrictPair_append]
  change Crown.restrictPair ((au j).map (fun j => Sum.inl (j, true))) (x i) (y i) ++
    Crown.restrictPair ((au j).map (fun j => Sum.inl (j, false))) (x i) (y i) = _
  rw [bf, bf, cn]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, x, y, -finRotate_apply]

def ap (i j : Fin k) : List Bool :=
  (if j = i then [true, true] else []) ++
    if i ≠ j ∧ i ≠ finRotate k j then [false] else []

theorem bp (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : Crown.restrictPair (bv r π) (x i) (y i) =
      ((List.finRange k).flatMap (ap i)).flatMap (ae (x i : Alphabet k B) (y i)) := by
  simp only [bv, Crown.restrictPair, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  change Crown.restrictPair (ai r π j ++ ab j) (x i) (y i) = _
  rw [Crown.restrictPair_append, bl, ba]
  by_cases hj : j = i <;> by_cases hi : i ≠ j ∧ i ≠ finRotate k j <;>
    simp [ap, ae, hj, hi, -finRotate_apply]

theorem bt (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, ha, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem bi (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    ¬ Crown.Alternates (bv r π) (x i) (y i) := by
  have ht : true ∈ (List.finRange k).flatMap (ap i) := by
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [ap]⟩
  have hf : false ∈ (List.finRange k).flatMap (ap i) := by
    obtain ⟨j, hji, hjr⟩ := bt hk i ((finRotate k).symm i)
    have hir : i ≠ finRotate k j := by
      intro he
      apply hjr
      rw [he, Equiv.symm_apply_apply]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      by simp [ap, hji, Ne.symm hji, hir, -finRotate_apply]⟩
  unfold Crown.Alternates
  rw [bp]
  exact bc (x i) (y i) _ hf ht

def RankAdjacent (q : Fin 5) (side : Bool) : Prop :=
  if side then q = 2 ∨ q = 3 else q = 1 ∨ q = 2

def az (q : Fin 5) (side : Bool) : ℕ :=
  (q.val + if side then 0 else 1) / 2

def ar (q : Fin 5) (side : Bool) (a b : Alphabet k B) : List (Alphabet k B) :=
  List.replicate (az q side) a ++ [b] ++
    List.replicate (2 - az q side) a

theorem bw (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hq := q.isLt
  simp only [Fin.ext_iff]
  omega

omit [DecidableEq B] in
theorem crossLocal_edge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : RankAdjacent q side) : ar q side a b = [a, b, a] := by
  rcases bw q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, ar, az] at h ⊢

omit [DecidableEq B] in
theorem cx (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : ¬ RankAdjacent q side) : ¬ (ar q side a b).IsChain (· ≠ ·) := by
  rcases bw q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, ar, az, List.isChain_cons_cons] at h ⊢

theorem cs (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a : Fin k × Bool) (b : B) (hb : π.count b = 1) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inr b) =
      if rank b = q then [Sum.inr b] else [] := by
  rw [ad _ _ _ (by simp [gap]), List.filter_eq, cb]
  by_cases h : rank b = q <;> simp [h, hb]

theorem av (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1) :
    Crown.restrictPair (ai r π j) (Sum.inl (i, side)) (Sum.inr b) =
      if j = i then ar (r b i) side (Sum.inl (i, side)) (Sum.inr b)
      else [Sum.inr b] := by
  simp only [ai, Crown.restrictPair_append, cs _ _ _ _ _ hb]
  by_cases hji : j = i
  · subst j
    rcases bw (r b i) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, ar, az]
  · rcases bw (r b j) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, hji]

theorem bk (i j : Fin k) (side : Bool) (b : B) :
    Crown.restrictPair (ab j : List (Alphabet k B)) (Sum.inl (i, side)) (Sum.inr b) =
      if i ≠ j ∧ i ≠ finRotate k j then [Sum.inl (i, side)] else [] := by
  rw [Crown.restrictPair_comm, ad _ _ _
    (by simp [ab, x, y]), List.filter_eq, ax]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, -finRotate_apply]

theorem cross_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : (π i).count b = 1)
    (hn : ¬ RankAdjacent (r b i) side) :
    ¬ Crown.Alternates (bv r π) (Sum.inl (i, side)) (Sum.inr b) := by
  intro hc
  have hi := List.IsInfix.filter
    (fun a => decide (a = Sum.inl (i, side) ∨ a = Sum.inr b)) (bu r π i)
  have hlocal := bj hc hi
  change (Crown.restrictPair (ai r π i) (Sum.inl (i, side)) (Sum.inr b)).IsChain (· ≠ ·) at hlocal
  rw [av r π i i side b hb, if_pos rfl] at hlocal
  exact cx (r b i) side (Sum.inl (i, side)) (Sum.inr b) hn hlocal

def ag (a b : Alphabet k B) (i j : Fin k) : List (Alphabet k B) :=
  if j = i then [a, b, a] else if i = finRotate k j then [b] else [b, a]

omit [DecidableEq B] in
theorem edgeCell_nonempty (a b : Alphabet k B) (i j : Fin k) : ag a b i j ≠ [] := by
  unfold ag
  split_ifs <;> simp

omit [DecidableEq B] in
theorem edgeCell_chain (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    (ag a b i j).IsChain (· ≠ ·) := by
  unfold ag
  split_ifs <;> simp [List.isChain_cons_cons, hab, Ne.symm hab]

omit [DecidableEq B] in
theorem edgeCell_boundary (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    ∀ u ∈ (ag a b i j).getLast?, ∀ v ∈ (ag a b i (finRotate k j)).head?, u ≠ v := by
  by_cases hji : j = i
  · subst j
    have hi := rotate_ne hk i
    simp only [ag, if_neg hi]
    split_ifs <;> simp [hab]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := Ne.symm (rotate_ne hk j)
      simp [ag, hir, hjr, Ne.symm hab, -finRotate_apply]
    · simp only [ag, if_neg hji, if_neg hir, if_neg (Ne.symm hir)]
      split_ifs <;> simp [hab]

theorem bo (k : ℕ) :
    (List.finRange k).IsChain (fun i j => j = finRotate k i) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  simp only [List.length_finRange] at hn
  simp only [List.getElem_finRange]
  cases k with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega : n < m)).symm

omit [DecidableEq B] in
theorem edgeCells_chain (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i : Fin k) :
    ((List.finRange k).flatMap (ag a b i)).IsChain (· ≠ ·) := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).mpr
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact edgeCell_chain a b hab i j
    · rw [List.isChain_map]
      apply (bo k).imp
      intro j l he
      subst l
      exact edgeCell_boundary hk a b hab i j
  · intro he
    obtain ⟨j, _, hj⟩ := List.mem_map.mp he
    exact edgeCell_nonempty a b i j hj

theorem ct (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.restrictPair (ai r π j ++ ab j) (Sum.inl (i, side)) (Sum.inr b) =
      ag (Sum.inl (i, side)) (Sum.inr b) i j := by
  rw [Crown.restrictPair_append, av r π i j side b hb,
    bk]
  by_cases hji : j = i
  · subst j
    simp [ag, crossLocal_edge _ _ _ _ he]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := fun hh => hji (hh.trans hir.symm)
      simp [ag, hir, hjr, -finRotate_apply]
    · simp [ag, hji, Ne.symm hji, hir, -finRotate_apply]

theorem cross_edge (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.Alternates (bv r π) (Sum.inl (i, side)) (Sum.inr b) := by
  have hw : Crown.restrictPair (bv r π) (Sum.inl (i, side)) (Sum.inr b) =
      (List.finRange k).flatMap (ag (Sum.inl (i, side)) (Sum.inr b) i) := by
    simp only [bv, Crown.restrictPair, List.filter_flatMap]
    apply List.flatMap_congr
    intro j _
    exact ct r π i j side b (hb j) he
  unfold Crown.Alternates
  rw [hw]
  exact edgeCells_chain hk _ _ (by simp) i

theorem cross_iff (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1) :
    Crown.Alternates (bv r π) (Sum.inl (i, side)) (Sum.inr b) ↔ RankAdjacent (r b i) side := by
  constructor
  · intro ha
    exact Classical.byContradiction (fun hn => cross_nonedge r π i side b (hb i) hn ha)
  · exact cross_edge hk r π i side b hb

theorem left_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a b : Fin k × Bool) (hab : a ≠ b) :
    ¬ Crown.Alternates (bv r π) (Sum.inl a) (Sum.inl b) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hab rfl)
    · exact bi hk r π i
    · rw [Crown.alternates_comm]
      exact bi hk r π i
    · exact False.elim (hab rfl)
  · exact bx r π i j s t hij

def rankGraph (r : B → Ranks.CompletedRow (Fin k)) : SimpleGraph (Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => RankAdjacent (r b p.1) p.2
    | Sum.inr b, Sum.inl p => RankAdjacent (r b p.1) p.2
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩


theorem word_represents_rankGraph (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (ho : ∀ b c, b ≠ c → (∃ i, Orders.Before (π i) b c) ∧
      (∃ i, Orders.Before (π i) c b)) :
    Crown.Represents (rankGraph r) k (bv r π) := by
  have hk2 : 2 ≤ k := by omega
  have hc : ∀ b j, (π j).count b = 1 :=
    fun b j => List.count_eq_one_of_mem (hπ j).1 ((hπ j).2 b)
  refine ⟨by omega, word_uniform hk2 r π hπ, ?_⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hn := left_pair_nonedge hk r π a b (fun he => hab (congrArg Sum.inl he))
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩
    | inr b => exact (cross_iff hk2 r π a.1 a.2 b (hc b)).symm
  | inr a =>
    cases b with
    | inl b =>
      rw [Crown.alternates_comm]
      exact (cross_iff hk2 r π b.1 b.2 a (hc a)).symm
    | inr b =>
      have hab' : a ≠ b := fun he => hab (congrArg Sum.inr he)
      have hn := cr r π hπ hm a b hab' (ho a b hab').1 (ho a b hab').2
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩


def initialRankGraph (rows : B → Ranks.InitialRow (Fin k)) : SimpleGraph (Alphabet k B) :=
  rankGraph (fun b => Ranks.complete (rows b) false)

end Crown.Blocks

/- Source module Crown.Orientations -/
namespace Crown.Orientations

open Crown.Ranks

abbrev NeighbourRow (I : Type*) := I → Bool × Bool

def entry : Bool × Bool → Bool → Option (Fin 3)
  | (false, false), _ => none
  | (true, true), _ => some 1
  | (true, false), o => if o then some 2 else some 0
  | (false, true), o => if o then some 0 else some 2

def row {I : Type*} (N : NeighbourRow I) (o : I → Bool) : InitialRow I :=
  fun i => entry (N i) (o i)

end Crown.Orientations

/- Source module Crown.BalancedLarge -/
namespace Crown.BalancedLarge

variable {k : ℕ} {B : Type*}

def bit (p : Bool × Bool) (side : Bool) : Bool := if side then p.2 else p.1

def rawGraph (N : B → Orientations.NeighbourRow (Fin k)) :
    SimpleGraph (Blocks.Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => bit (N b p.1) p.2 = true
    | Sum.inr b, Sum.inl p => bit (N b p.1) p.2 = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def endpointSwap (o : Fin k → Bool) : (Fin k × Bool) ≃ (Fin k × Bool) where
  toFun p := (p.1, xor p.2 (o p.1))
  invFun p := (p.1, xor p.2 (o p.1))
  left_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]
  right_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]

def alphabetSwap (o : Fin k → Bool) : Blocks.Alphabet k B ≃ Blocks.Alphabet k B :=
  Equiv.sumCongr (endpointSwap o) (Equiv.refl B)

theorem cm : ∀ p : Bool × Bool, ∀ o s : Bool,
    Blocks.RankAdjacent (Ranks.completeEntry (Orientations.entry p o) false) s ↔
      bit p (xor s o) = true := by
  rintro ⟨a, b⟩ o s
  cases a <;> cases b <;> cases o <;> cases s <;>
    simp [Blocks.RankAdjacent, Ranks.completeEntry, Ranks.prescribed, Orientations.entry, bit]

theorem swap_adj (N : B → Orientations.NeighbourRow (Fin k)) (o : Fin k → Bool)
    (a b : Blocks.Alphabet k B) :
    (rawGraph N).Adj (alphabetSwap o a) (alphabetSwap o b) ↔
      (Blocks.initialRankGraph (fun b => Orientations.row (N b) o)).Adj a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact (cm (N b a.1) (o a.1) a.2).symm
  | inr a =>
    cases b with
    | inl b => exact (cm (N a b.1) (o b.1) b.2).symm
    | inr b => rfl


def matrixGraph {A B : Type*} (M : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj a b := match a, b with
    | Sum.inl a, Sum.inr b => M a b = true
    | Sum.inr b, Sum.inl a => M a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

noncomputable def pairEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2 * k) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])


end Crown.BalancedLarge

/- Source module Crown.Baseline -/
namespace Crown.Baseline

variable {k : ℕ} {B : Type*}

def ci (r : Fin 5) : Fin 5 := ⟨4 - r.val, by omega⟩

def aj (z : Fin k) (r : B → Ranks.CompletedRow (Fin k)) :
    B → Ranks.CompletedRow (Fin (k + 1)) :=
  fun b => Fin.lastCases (ci (r b z)) (r b)

theorem bg (z : Fin k) (r : B → Ranks.CompletedRow (Fin k))
    (b c : B) : ¬ Ranks.StrictBelow (aj z r b) (aj z r c) := by
  intro h
  have hfirst := h z.castSucc
  have hlast := h (Fin.last k)
  simp only [aj, Fin.lastCases_castSucc, Fin.lastCases_last] at hfirst hlast
  change (r b z).val < (r c z).val at hfirst
  change 4 - (r b z).val < 4 - (r c z).val at hlast
  have hb := (r b z).isLt
  have hc := (r c z).isLt
  omega

def alphabetEmbedding : Blocks.Alphabet k B ↪ Blocks.Alphabet (k + 1) B where
  toFun := Sum.map (fun p => (p.1.castSucc, p.2)) id
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp only [Sum.map_inl, Sum.inl.injEq, Prod.mk.injEq] at h
        have hi := Fin.castSucc_injective k h.1
        exact congrArg Sum.inl (Prod.ext hi h.2)
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (Sum.inr.inj h)


theorem bq [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) :
    Crown.KRepresentable (Blocks.rankGraph r) (k + 1) := by
  let z : Fin k := ⟨0, by omega⟩
  obtain ⟨π, hπ, hm, ho⟩ := Orders.coordinate_orders (by omega : 2 ≤ k + 1)
    (aj z r) (fun b c _ => bg z r b c)
  have hrep : Crown.KRepresentable (Blocks.rankGraph (aj z r)) (k + 1) :=
    ⟨_, Blocks.word_represents_rankGraph (by omega) _ π hπ hm ho⟩
  apply Crown.kRepresentable_of_inducedEmbedding alphabetEmbedding _ hrep
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change Blocks.RankAdjacent (r b a.1) a.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (ci (r b z)) (r b) a.1.castSucc) a.2
      rw [Fin.lastCases_castSucc]
  | inr a =>
    cases b with
    | inl b =>
      change Blocks.RankAdjacent (r a b.1) b.2 ↔
        Blocks.RankAdjacent (Fin.lastCases (ci (r a z)) (r a) b.1.castSucc) b.2
      rw [Fin.lastCases_castSucc]
    | inr b => rfl

theorem raw_representable [Fintype B] [DecidableEq B] (hk : 2 ≤ k)
    (N : B → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (BalancedLarge.rawGraph N) (k + 1) := by
  let rows := fun b => Orientations.row (N b) (fun _ => false)
  obtain ⟨w, hw⟩ := bq hk (fun b => Ranks.complete (rows b) false)
  exact ⟨w.map (BalancedLarge.alphabetSwap (fun _ => false)),
    Crown.represents_equiv (BalancedLarge.alphabetSwap (fun _ => false))
      (BalancedLarge.swap_adj N (fun _ => false)) hw⟩


theorem matrix_representable [Fintype B] [DecidableEq B] (k : ℕ) (hk : 2 ≤ k)
    (M : Fin (2 * k) → B → Bool) :
    Crown.KRepresentable (BalancedLarge.matrixGraph M) (k + 1) := by
  let N : B → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (BalancedLarge.pairEquiv k (i, false)) b,
      M (BalancedLarge.pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (BalancedLarge.pairEquiv k) (Equiv.refl B)
  obtain ⟨w, hw⟩ := raw_representable hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.Baseline

/- Source module Crown.GraphPadding -/
namespace Crown.GraphPadding
open Crown.BalancedLarge

variable {A B A' B' : Type*} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']

omit [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] in
theorem of_embeddings (f : A ↪ A') (g : B ↪ B') (k : ℕ)
    (h : ∀ M' : A' → B' → Bool, KRepresentable (matrixGraph M') k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) k := by
  classical
  let expanded : A' → B' → Bool := Function.extend f
    (fun a => Function.extend g (M a) (fun _ => false)) (fun _ _ => false)
  have hexp (a : A) (b : B) : expanded (f a) (g b) = M a b := by
    dsimp [expanded]
    rw [f.injective.extend_apply, g.injective.extend_apply]
  apply kRepresentable_of_inducedEmbedding (f.sumMap g) ?_ (h expanded)
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b =>
      change M a b = true ↔ expanded (f a) (g b) = true
      rw [hexp]
  | inr a =>
    cases b with
    | inl b =>
      change M b a = true ↔ expanded (f b) (g a) = true
      rw [hexp]
    | inr b => rfl

theorem of_card_le (hA : Fintype.card A ≤ Fintype.card A')
    (hB : Fintype.card B ≤ Fintype.card B') (k : ℕ)
    (h : ∀ M' : A' → B' → Bool, KRepresentable (matrixGraph M') k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) k := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hA
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hB
  exact of_embeddings f g k h M

theorem baseline (k : ℕ) (hk : 2 ≤ k) (hA : Fintype.card A ≤ 2*k)
    (M : A → B → Bool) : KRepresentable (matrixGraph M) (k+1) := by
  apply of_card_le (A' := Fin (2*k)) (B' := B) (by simpa using hA) le_rfl
  exact Crown.Baseline.matrix_representable k hk

theorem at_most_four (hA : Fintype.card A ≤ 4) (M : A → B → Bool) :
    KRepresentable (matrixGraph M) 3 := baseline 2 (by decide) hA M

end Crown.GraphPadding

/- Source module Crown.SmallEight -/
namespace Crown.SmallEight
open Crown.BalancedLarge

theorem matrix {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : A → B → Bool) (hN : Fintype.card A + Fintype.card B ≤ 8) :
    KRepresentable (matrixGraph M) 3 := by
  by_cases hA : Fintype.card A ≤ 4
  · exact GraphPadding.at_most_four hA M
  · obtain ⟨w, hw⟩ := GraphPadding.at_most_four (by omega : Fintype.card B ≤ 4)
      (fun b a => M a b)
    refine ⟨w.map (Equiv.sumComm B A), represents_equiv (Equiv.sumComm B A) ?_ hw⟩
    intro a b
    cases a <;> cases b <;> rfl

theorem graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hb : G.IsBipartite) (hN : Fintype.card V ≤ 8) :
    KRepresentable G 3 := by
  classical
  obtain ⟨c, hc⟩ := hb
  let p : V → Prop := fun v => c v = 0
  let A := {v // p v}
  let B := {v // ¬p v}
  let e : A ⊕ B ≃ V := Equiv.sumCompl p
  let M : A → B → Bool := fun a b => decide (G.Adj a.val b.val)
  have hcard : Fintype.card A + Fintype.card B = Fintype.card V := by
    simpa using Fintype.card_congr e
  obtain ⟨w, hw⟩ := matrix M (by omega)
  refine ⟨w.map e, represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val = 0 at ha
      change c b.val = 0 at hb
      exact hne (ha.trans hb.symm)
    | inr b =>
      change G.Adj a.val b.val ↔ decide (G.Adj a.val b.val) = true
      simp
  | inr a =>
    cases b with
    | inl b =>
      change G.Adj a.val b.val ↔ decide (G.Adj b.val a.val) = true
      simpa using G.adj_comm a.val b.val
    | inr b =>
      change G.Adj a.val b.val ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      have hne := hc h
      have ha := a.property
      have hb := b.property
      change c a.val ≠ 0 at ha
      change c b.val ≠ 0 at hb
      change c a.val ≠ c b.val at hne
      omega

end Crown.SmallEight

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1.H2 := by
  intro V instV instD G hcard hb
  obtain ⟨w, hw⟩ := Crown.SmallEight.graph G hb hcard.le
  exact ⟨w, hw.2⟩
