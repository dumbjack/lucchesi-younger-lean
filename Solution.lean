/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

@[expose] public section

open Function

namespace WoodallConjecture

variable {V : Type*}

/-- `X` is the shore of a directed cut of `G`: a nonempty proper vertex set that no arc enters.
The dicut itself is `outArcs G X`. -/
def IsDicutShore (G : Digraph V) (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧ ∀ u v, G.Adj u v → v ∈ X → u ∈ X

/-- The arcs of `G` leaving `X`. -/
def outArcs (G : Digraph V) (X : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ X ∧ e.2 ∉ X}

/-- A dijoin of `G`: a set of arcs of `G` meeting every directed cut. -/
def IsDijoin (G : Digraph V) (J : Set (V × V)) : Prop :=
  (∀ e ∈ J, G.Adj e.1 e.2) ∧ ∀ X, IsDicutShore G X → (J ∩ outArcs G X).Nonempty

/-! ### Internal proof of the Lucchesi–Younger theorem (following Lovász 1976) -/

section LucchesiYoungerProof

open Classical in
/-- A finite digraph is weakly connected (for dicut packing) if every dicut is nonempty. -/
private def IsWeaklyConn {V : Type} (G : Digraph V) : Prop :=
  ∀ X, IsDicutShore G X → (outArcs G X).Nonempty

open Classical in
/-- The number of dicuts in an indexed family `X` containing the arc `e`. -/
private noncomputable def arcMult {V : Type} (G : Digraph V) {N : ℕ}
    (X : Fin N → Set V) (e : V × V) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => e ∈ outArcs G (X i))).card

open Classical in
/-- A `w`-packing of `N` dicuts in `G`. -/
private def IsPacking {V : Type} (G : Digraph V) (w : V × V → ℕ)
    (N : ℕ) (X : Fin N → Set V) : Prop :=
  (∀ i, IsDicutShore G (X i)) ∧ ∀ e, G.Adj e.1 e.2 → arcMult G X e ≤ w e

private lemma arcMult_eq_zero_of_not_adj {V : Type} (G : Digraph V) {N : ℕ}
    (X : Fin N → Set V) {e : V × V} (h : ¬ G.Adj e.1 e.2) : arcMult G X e = 0 := by
  classical
  unfold arcMult
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ he
  exact h he.1

private lemma packing_le_sum_weights {V : Type} [Fintype V] (G : Digraph V)
    (hconn : IsWeaklyConn G) (w : V × V → ℕ) {N : ℕ} {X : Fin N → Set V}
    (hP : IsPacking G w N X) : N ≤ ∑ e : V × V, w e := by
  classical
  have h1 : N ≤ ∑ i : Fin N, (Finset.univ.filter (fun e : V × V => e ∈ outArcs G (X i))).card := by
    calc N = ∑ _i : Fin N, 1 := by simp
      _ ≤ ∑ i : Fin N, (Finset.univ.filter (fun e : V × V => e ∈ outArcs G (X i))).card := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨e, he⟩ := hconn (X i) (hP.1 i)
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  have hswap :
      (∑ i : Fin N, (Finset.univ.filter (fun e : V × V => e ∈ outArcs G (X i))).card) =
        ∑ e : V × V, arcMult G X e := by
    simp only [arcMult, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap] at h1
  refine h1.trans (Finset.sum_le_sum fun e _ => ?_)
  by_cases hadj : G.Adj e.1 e.2
  · exact hP.2 e hadj
  · rw [arcMult_eq_zero_of_not_adj G X hadj]
    exact Nat.zero_le _

open Classical in
/-- Maximum size of a `w`-packing in `G` (bounded by `∑ e, w e`). -/
private noncomputable def maxPack {V : Type} [Fintype V] (G : Digraph V) (w : V × V → ℕ) : ℕ :=
  let S := (Finset.range (∑ e : V × V, w e + 1)).filter
    (fun N => ∃ X : Fin N → Set V, IsPacking G w N X)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun e _ => by
        simp [arcMult]⟩⟩⟩
  S.max' hS

private lemma exists_maxPack {V : Type} [Fintype V] (G : Digraph V) (w : V × V → ℕ) :
    ∃ X : Fin (maxPack G w) → Set V, IsPacking G w (maxPack G w) X := by
  classical
  have hmem : maxPack G w ∈ (Finset.range (∑ e : V × V, w e + 1)).filter
      (fun N => ∃ X : Fin N → Set V, IsPacking G w N X) :=
    Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private lemma le_maxPack {V : Type} [Fintype V] (G : Digraph V) (hconn : IsWeaklyConn G)
    (w : V × V → ℕ) {N : ℕ} {X : Fin N → Set V} (hP : IsPacking G w N X) :
    N ≤ maxPack G w := by
  classical
  have hbd := packing_le_sum_weights G hconn w hP
  exact Finset.le_max' _ N (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hbd), ⟨X, hP⟩⟩)

/-! #### Step 1: Uncrossing a family of dicuts -/

private def IsCrossFree {V : Type} {N : ℕ} (X : Fin N → Set V) : Prop :=
  ∀ i j, X i ⊆ X j ∨ X j ⊆ X i ∨ Disjoint (X i) (X j) ∨ X i ∪ X j = Set.univ

private lemma dicutShore_inter {V : Type} {G : Digraph V} {A B : Set V}
    (hA : IsDicutShore G A) (hB : IsDicutShore G B) (hne : (A ∩ B).Nonempty) :
    IsDicutShore G (A ∩ B) := by
  refine ⟨hne, hA.2.1.mono (Set.compl_subset_compl.mpr Set.inter_subset_left), ?_⟩
  intro u v huv ⟨hvA, hvB⟩
  exact ⟨hA.2.2 u v huv hvA, hB.2.2 u v huv hvB⟩

private lemma dicutShore_union {V : Type} {G : Digraph V} {A B : Set V}
    (hA : IsDicutShore G A) (hB : IsDicutShore G B) (hnc : (A ∪ B)ᶜ.Nonempty) :
    IsDicutShore G (A ∪ B) := by
  refine ⟨hA.1.mono Set.subset_union_left, hnc, ?_⟩
  intro u v huv hv
  rcases hv with hvA | hvB
  · exact Or.inl (hA.2.2 u v huv hvA)
  · exact Or.inr (hB.2.2 u v huv hvB)

private lemma outArcs_uncross_sum {V : Type} {G : Digraph V} {A B : Set V}
    (hA : IsDicutShore G A) (hB : IsDicutShore G B) (e : V × V) :
    (by classical exact (if e ∈ outArcs G (A ∩ B) then (1 : ℕ) else 0) +
      (if e ∈ outArcs G (A ∪ B) then 1 else 0)) =
    (by classical exact (if e ∈ outArcs G A then (1 : ℕ) else 0) +
      (if e ∈ outArcs G B then 1 else 0)) := by
  classical
  by_cases hadj : G.Adj e.1 e.2
  · have hA_imp : e.2 ∈ A → e.1 ∈ A := hA.2.2 e.1 e.2 hadj
    have hB_imp : e.2 ∈ B → e.1 ∈ B := hB.2.2 e.1 e.2 hadj
    simp only [outArcs, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, hadj, true_and]
    by_cases h1A : e.1 ∈ A <;> by_cases h2A : e.2 ∈ A <;>
      by_cases h1B : e.1 ∈ B <;> by_cases h2B : e.2 ∈ B <;>
      simp_all
  · simp [outArcs, hadj]

private lemma card_sq_inter_union_gt {V : Type} [Fintype V] [DecidableEq V] {A B : Finset V}
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    A.card ^ 2 + B.card ^ 2 < (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 := by
  classical
  have h1 : 1 ≤ (A \ B).card := by
    rw [Finset.one_le_card]
    exact Finset.sdiff_nonempty.mpr hAB
  have h2 : 1 ≤ (B \ A).card := by
    rw [Finset.one_le_card]
    exact Finset.sdiff_nonempty.mpr hBA
  have hA : A.card = (A ∩ B).card + (A \ B).card := (Finset.card_inter_add_card_sdiff A B).symm
  have hB : B.card = (A ∩ B).card + (B \ A).card := by
    rw [Finset.inter_comm]
    exact (Finset.card_inter_add_card_sdiff B A).symm
  have hU : (A ∪ B).card = (A ∩ B).card + (A \ B).card + (B \ A).card := by
    have hcu := Finset.card_union_add_card_inter A B
    omega
  nlinarith

private lemma uncross_family {V : Type} [Fintype V] (G : Digraph V) {N : ℕ}
    (X : Fin N → Set V) (hD : ∀ i, IsDicutShore G (X i)) :
    ∃ X' : Fin N → Set V,
      (∀ i, IsDicutShore G (X' i)) ∧ IsCrossFree X' ∧ ∀ e, arcMult G X' e = arcMult G X e := by
  classical
  -- Potential: sum of squares of cardinalities, bounded above by N * |V|^2
  let pot : (Fin N → Set V) → ℕ := fun Y => ∑ i : Fin N, (Y i).toFinset.card ^ 2
  have hpot_le : ∀ Y : Fin N → Set V, pot Y ≤ N * Fintype.card V ^ 2 := by
    intro Y
    calc pot Y ≤ ∑ _i : Fin N, Fintype.card V ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.pow_le_pow_left (Finset.card_le_univ _) 2
      _ = N * Fintype.card V ^ 2 := by simp
  -- Strong induction on remaining gap `N * |V|^2 - pot Y`
  suffices h : ∀ gap : ℕ, ∀ Y : Fin N → Set V,
      N * Fintype.card V ^ 2 - pot Y ≤ gap →
      (∀ i, IsDicutShore G (Y i)) →
      ∃ Y' : Fin N → Set V,
        (∀ i, IsDicutShore G (Y' i)) ∧ IsCrossFree Y' ∧ ∀ e, arcMult G Y' e = arcMult G Y e by
    exact h (N * Fintype.card V ^ 2 - pot X) X le_rfl hD
  intro gap
  induction gap with
  | zero =>
    intro Y hgap hYD
    refine ⟨Y, hYD, ?_, fun _ => rfl⟩
    intro i j
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    have hij : i ≠ j := by rintro rfl; exact h1 subset_rfl
    have hA : ¬ (Y i).toFinset ⊆ (Y j).toFinset := by
      intro hs; exact h1 (fun x hx => (Set.mem_toFinset.mp (hs (Set.mem_toFinset.mpr hx))))
    have hB : ¬ (Y j).toFinset ⊆ (Y i).toFinset := by
      intro hs; exact h2 (fun x hx => (Set.mem_toFinset.mp (hs (Set.mem_toFinset.mpr hx))))
    have hgt := card_sq_inter_union_gt hA hB
    let Y1 : Fin N → Set V := fun k =>
      if k = i then Y i ∩ Y j else if k = j then Y i ∪ Y j else Y k
    have hpot_gt : pot Y < pot Y1 := by
      have hpair : ∀ f : Fin N → ℕ,
          ∑ k : Fin N, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
        intro f
        have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
        have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj, add_assoc]
      change ∑ k : Fin N, (Y k).toFinset.card ^ 2 < ∑ k : Fin N, (Y1 k).toFinset.card ^ 2
      rw [hpair (fun k => (Y k).toFinset.card ^ 2), hpair (fun k => (Y1 k).toFinset.card ^ 2)]
      have hrest :
          ∑ k ∈ (Finset.univ.erase i).erase j, (Y1 k).toFinset.card ^ 2 =
          ∑ k ∈ (Finset.univ.erase i).erase j, (Y k).toFinset.card ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [Y1, hki, hkj]
      rw [hrest]
      have hY1i : (Y1 i).toFinset = (Y i).toFinset ∩ (Y j).toFinset := by
        ext x; simp [Y1]
      have hY1j : (Y1 j).toFinset = (Y i).toFinset ∪ (Y j).toFinset := by
        ext x; simp [Y1, hij.symm]
      rw [hY1i, hY1j]
      omega
    have hle1 := hpot_le Y1
    omega
  | succ gap ih =>
    intro Y hgap hYD
    by_cases hCF : IsCrossFree Y
    · exact ⟨Y, hYD, hCF, fun _ => rfl⟩
    · simp only [IsCrossFree] at hCF
      push Not at hCF
      obtain ⟨i, j, h1, h2, h3, h4⟩ := hCF
      have hij : i ≠ j := by rintro rfl; exact h1 subset_rfl
      have hne_inter : (Y i ∩ Y j).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp h3
      have hne_compl : (Y i ∪ Y j)ᶜ.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro hc
        apply h4
        rwa [Set.compl_empty_iff] at hc
      let Y1 : Fin N → Set V := fun k =>
        if k = i then Y i ∩ Y j else if k = j then Y i ∪ Y j else Y k
      have hY1D : ∀ k, IsDicutShore G (Y1 k) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp only [Y1, ↓reduceIte]; exact dicutShore_inter (hYD k) (hYD j) hne_inter
        · by_cases hkj : k = j
          · subst hkj; simp only [Y1, hki, ↓reduceIte]; exact dicutShore_union (hYD i) (hYD k) hne_compl
          · simp only [Y1, hki, hkj, ↓reduceIte]; exact hYD k
      have hmult : ∀ e, arcMult G Y1 e = arcMult G Y e := by
        intro e
        unfold arcMult
        simp only [Finset.card_filter]
        have hpair : ∀ f : Fin N → ℕ,
            ∑ k : Fin N, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
          have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj, add_assoc]
        rw [hpair (fun k => if e ∈ outArcs G (Y1 k) then 1 else 0),
            hpair (fun k => if e ∈ outArcs G (Y k) then 1 else 0)]
        have hrest :
            ∑ k ∈ (Finset.univ.erase i).erase j, (if e ∈ outArcs G (Y1 k) then 1 else 0) =
            ∑ k ∈ (Finset.univ.erase i).erase j, (if e ∈ outArcs G (Y k) then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [Y1, hki, hkj]
        rw [hrest]
        have hY1i : Y1 i = Y i ∩ Y j := by simp [Y1]
        have hY1j : Y1 j = Y i ∪ Y j := by simp [Y1, hij.symm]
        rw [hY1i, hY1j]
        have hsum := outArcs_uncross_sum (hYD i) (hYD j) e
        omega
      have hA : ¬ (Y i).toFinset ⊆ (Y j).toFinset := by
        intro hs; exact h1 (fun x hx => (Set.mem_toFinset.mp (hs (Set.mem_toFinset.mpr hx))))
      have hB : ¬ (Y j).toFinset ⊆ (Y i).toFinset := by
        intro hs; exact h2 (fun x hx => (Set.mem_toFinset.mp (hs (Set.mem_toFinset.mpr hx))))
      have hgt := card_sq_inter_union_gt hA hB
      have hpot_gt : pot Y < pot Y1 := by
        have hpair : ∀ f : Fin N → ℕ,
            ∑ k : Fin N, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
          intro f
          have hi : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
          have hj : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
            Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj, add_assoc]
        change ∑ k : Fin N, (Y k).toFinset.card ^ 2 < ∑ k : Fin N, (Y1 k).toFinset.card ^ 2
        rw [hpair (fun k => (Y k).toFinset.card ^ 2), hpair (fun k => (Y1 k).toFinset.card ^ 2)]
        have hrest :
            ∑ k ∈ (Finset.univ.erase i).erase j, (Y1 k).toFinset.card ^ 2 =
            ∑ k ∈ (Finset.univ.erase i).erase j, (Y k).toFinset.card ^ 2 := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [Y1, hki, hkj]
        rw [hrest]
        have hY1i : (Y1 i).toFinset = (Y i).toFinset ∩ (Y j).toFinset := by
          ext x; simp [Y1]
        have hY1j : (Y1 j).toFinset = (Y i).toFinset ∪ (Y j).toFinset := by
          ext x; simp [Y1, hij.symm]
        rw [hY1i, hY1j]
        omega
      have hle1 := hpot_le Y1
      have hgap1 : N * Fintype.card V ^ 2 - pot Y1 ≤ gap := by omega
      obtain ⟨Y', hY'D, hY'CF, hY'm⟩ := ih Y1 hgap1 hY1D
      exact ⟨Y', hY'D, hY'CF, fun e => (hY'm e).trans (hmult e)⟩

/-! #### Step 2: Weighted Lovász 2-coloring lemma for cross-free dicut families -/

private lemma card_Ico_mod_two (d m : ℕ) :
    ((Finset.Ico d (d + m)).filter (fun x => x % 2 = 0)).card =
      (if d % 2 = 0 then (m + 1) / 2 else m / 2) ∧
    ((Finset.Ico d (d + m)).filter (fun x => x % 2 = 1)).card =
      (if d % 2 = 0 then m / 2 else (m + 1) / 2) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIco : Finset.Ico d (d + (m + 1)) = insert (d + m) (Finset.Ico d (d + m)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : d + m ∉ Finset.Ico d (d + m) := by
      simp
    rw [hIco, Finset.filter_insert, Finset.filter_insert]
    have h0 := ih.1
    have h1 := ih.2
    have hnm0 : d + m ∉ (Finset.Ico d (d + m)).filter (fun x => x % 2 = 0) :=
      fun h => hnotmem (Finset.mem_filter.mp h).1
    have hnm1 : d + m ∉ (Finset.Ico d (d + m)).filter (fun x => x % 2 = 1) :=
      fun h => hnotmem (Finset.mem_filter.mp h).1
    by_cases hdm0 : (d + m) % 2 = 0
    · simp only [hdm0, zero_ne_one, ↓reduceIte, Finset.card_insert_of_notMem hnm0]
      by_cases hd : d % 2 = 0 <;> simp only [hd, ↓reduceIte] at h0 h1 ⊢ <;> omega
    · have hdm1 : (d + m) % 2 = 1 := by omega
      simp only [hdm1, one_ne_zero, ↓reduceIte, Finset.card_insert_of_notMem hnm1]
      by_cases hd : d % 2 = 0 <;> simp only [hd, ↓reduceIte] at h0 h1 ⊢ <;> omega

/-- On a finite set `S` totally ordered by a strict order `R`, the rank function
`a ↦ |{b ∈ S : R a b}|` maps `S` bijectively onto `Finset.range S.card`. -/
private lemma rank_image_eq_range {α : Type*} [DecidableEq α] (S : Finset α)
    (R : α → α → Prop) [DecidableRel R]
    (hirr : ∀ a ∈ S, ¬ R a a)
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, R a b → R b c → R a c)
    (htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b ∨ R b a) :
    S.image (fun a => (S.filter (fun b => R a b)).card) = Finset.range S.card := by
  have hsub : S.image (fun a => (S.filter (fun b => R a b)).card) ⊆ Finset.range S.card := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have : a ∈ S.filter (fun b => R a b) := by rw [heq]; exact ha
    exact hirr a ha (Finset.mem_filter.mp this).2
  have hinj : Set.InjOn (fun a => (S.filter (fun b => R a b)).card) (S : Set α) := by
    intro a ha b hb heq
    by_contra hne
    rcases htot a ha b hb hne with hab | hba
    · have hss : S.filter (fun c => R b c) ⊂ S.filter (fun c => R a c) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c hc => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hc).1, htrans a ha b hb c (Finset.mem_filter.mp hc).1 hab
            (Finset.mem_filter.mp hc).2⟩, ?_⟩
        intro hfeq
        have hb_mem : b ∈ S.filter (fun c => R a c) := Finset.mem_filter.mpr ⟨hb, hab⟩
        rw [← hfeq] at hb_mem
        exact hirr b hb (Finset.mem_filter.mp hb_mem).2
      exact absurd heq (ne_of_gt (Finset.card_lt_card hss))
    · have hss : S.filter (fun c => R a c) ⊂ S.filter (fun c => R b c) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun c hc => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hc).1, htrans b hb a ha c (Finset.mem_filter.mp hc).1 hba
            (Finset.mem_filter.mp hc).2⟩, ?_⟩
        intro hfeq
        have ha_mem : a ∈ S.filter (fun c => R b c) := Finset.mem_filter.mpr ⟨ha, hba⟩
        rw [← hfeq] at ha_mem
        exact hirr a ha (Finset.mem_filter.mp ha_mem).2
      exact absurd heq (ne_of_lt (Finset.card_lt_card hss))
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma lovasz_two_color {V : Type} [Fintype V] (G : Digraph V)
    (hconn : IsWeaklyConn G) (r : V) (w : V × V → ℕ) {N : ℕ}
    (X : Fin N → Set V) (hD : ∀ i, IsDicutShore G (X i)) (hCF : IsCrossFree X)
    (hM : ∀ e, G.Adj e.1 e.2 → arcMult G X e ≤ 2 * w e) :
    ∃ M : ℕ, (N + 1) / 2 ≤ M ∧ ∃ Y : Fin M → Set V, IsPacking G w M Y := by
  classical
  -- Canonical laminar sets not containing r
  let canon : Fin N → Finset V := fun i =>
    if r ∈ X i then (X i)ᶜ.toFinset else (X i).toFinset
  have hr_not_canon : ∀ i, r ∉ canon i := by
    intro i
    simp only [canon]
    split_ifs with hr <;> simp [hr]
  have hmem_canon : ∀ i x, x ∈ canon i ↔ (if r ∈ X i then x ∉ X i else x ∈ X i) := by
    intro i x
    simp only [canon]
    split_ifs with hr <;> simp
  have hcanon_laminar : ∀ i j,
      canon i ⊆ canon j ∨ canon j ⊆ canon i ∨ Disjoint (canon i) (canon j) := by
    intro i j
    rcases hCF i j with hij | hji | hdisj | huniv
    · by_cases hi : r ∈ X i
      · have hj : r ∈ X j := hij hi
        right; left
        intro x hx
        simp only [hmem_canon, hi, ↓reduceIte]
        simp only [hmem_canon, hj, ↓reduceIte] at hx
        exact fun hxi => hx (hij hxi)
      · by_cases hj : r ∈ X j
        · right; right
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [hmem_canon, hi, ↓reduceIte] at hxi
          simp only [hmem_canon, hj, ↓reduceIte] at hxj
          exact hxj (hij hxi)
        · left
          intro x hx
          simp only [hmem_canon, hj, ↓reduceIte]
          simp only [hmem_canon, hi, ↓reduceIte] at hx
          exact hij hx
    · by_cases hj : r ∈ X j
      · have hi : r ∈ X i := hji hj
        left
        intro x hx
        simp only [hmem_canon, hj, ↓reduceIte]
        simp only [hmem_canon, hi, ↓reduceIte] at hx
        exact fun hxj => hx (hji hxj)
      · by_cases hi : r ∈ X i
        · right; right
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [hmem_canon, hi, ↓reduceIte] at hxi
          simp only [hmem_canon, hj, ↓reduceIte] at hxj
          exact hxi (hji hxj)
        · right; left
          intro x hx
          simp only [hmem_canon, hi, ↓reduceIte]
          simp only [hmem_canon, hj, ↓reduceIte] at hx
          exact hji hx
    · by_cases hi : r ∈ X i
      · have hj : r ∉ X j := Set.disjoint_left.mp hdisj hi
        right; left
        intro x hx
        simp only [hmem_canon, hi, ↓reduceIte]
        simp only [hmem_canon, hj, ↓reduceIte] at hx
        exact Set.disjoint_right.mp hdisj hx
      · by_cases hj : r ∈ X j
        · left
          intro x hx
          simp only [hmem_canon, hj, ↓reduceIte]
          simp only [hmem_canon, hi, ↓reduceIte] at hx
          exact Set.disjoint_left.mp hdisj hx
        · right; right
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [hmem_canon, hi, ↓reduceIte] at hxi
          simp only [hmem_canon, hj, ↓reduceIte] at hxj
          exact Set.disjoint_left.mp hdisj hxi hxj
    · by_cases hi : r ∈ X i
      · by_cases hj : r ∈ X j
        · right; right
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [hmem_canon, hi, ↓reduceIte] at hxi
          simp only [hmem_canon, hj, ↓reduceIte] at hxj
          have hx : x ∈ X i ∪ X j := by rw [huniv]; trivial
          rcases hx with h1 | h2
          · exact hxi h1
          · exact hxj h2
        · left
          intro x hx
          simp only [hmem_canon, hj, ↓reduceIte]
          simp only [hmem_canon, hi, ↓reduceIte] at hx
          have hxu : x ∈ X i ∪ X j := by rw [huniv]; trivial
          exact hxu.resolve_left hx
      · have hj : r ∈ X j := by
          have hr : r ∈ X i ∪ X j := by rw [huniv]; trivial
          exact hr.resolve_left hi
        right; left
        intro x hx
        simp only [hmem_canon, hi, ↓reduceIte]
        simp only [hmem_canon, hj, ↓reduceIte] at hx
        have hxu : x ∈ X i ∪ X j := by rw [huniv]; trivial
        exact hxu.resolve_right hx
  -- In a weakly connected digraph, X i and (X i)ᶜ cannot both be dicut shores
  have hcanon_eq_imp : ∀ i j, canon i = canon j → X i = X j := by
    intro i j heq
    by_cases hi : r ∈ X i <;> by_cases hj : r ∈ X j
    · ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [hmem_canon, hi, hj, ↓reduceIte] at hx
      tauto
    · exfalso
      have hcompl : X j = (X i)ᶜ := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [hmem_canon, hi, hj, ↓reduceIte] at hx
        exact hx.symm
      obtain ⟨e, he⟩ := hconn (X i) (hD i)
      have h1 : e.2 ∈ X j := by rw [hcompl]; exact he.2.2
      have h2 : e.1 ∈ X j := (hD j).2.2 e.1 e.2 he.1 h1
      rw [hcompl] at h2
      exact h2 he.2.1
    · exfalso
      have hcompl : X i = (X j)ᶜ := by
        ext x
        have hx := Finset.ext_iff.mp heq x
        simp only [hmem_canon, hi, hj, ↓reduceIte] at hx
        exact hx
      obtain ⟨e, he⟩ := hconn (X j) (hD j)
      have h1 : e.2 ∈ X i := by rw [hcompl]; exact he.2.2
      have h2 : e.1 ∈ X i := (hD i).2.2 e.1 e.2 he.1 h1
      rw [hcompl] at h2
      exact h2 he.2.1
    · ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [hmem_canon, hi, hj, ↓reduceIte] at hx
      exact hx
  -- Strict partial order on Fin N
  let R : Fin N → Fin N → Prop := fun i j =>
    canon i ⊂ canon j ∨ (canon i = canon j ∧ j < i)
  have hR_irr : ∀ i, ¬ R i i := by
    intro i h
    rcases h with h1 | ⟨_, h2⟩
    · exact ssubset_irrefl _ h1
    · exact lt_irrefl _ h2
  have hR_trans : ∀ i j k, R i j → R j k → R i k := by
    intro i j k hij hjk
    rcases hij with h1 | ⟨heq1, hlt1⟩ <;> rcases hjk with h2 | ⟨heq2, hlt2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, hlt2.trans hlt1⟩
  let depth : Fin N → ℕ := fun i => (Finset.univ.filter (fun k => R i k)).card
  let color : Fin N → Bool := fun i =>
    decide ((depth i + if r ∈ X i then 1 else 0) % 2 = 0)
  -- Helper: for any convex chain S with common strict upper bounds outside S,
  -- depth maps S bijectively onto Ico d₀ (d₀ + S.card)
  have hchain_parity : ∀ (S : Finset (Fin N)) (d₀ : ℕ),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b ∨ R b a) →
      (∀ a ∈ S, (Finset.univ.filter (fun k => k ∉ S ∧ R a k)).card = d₀) →
      (S.filter (fun a => depth a % 2 = 0)).card =
        (if d₀ % 2 = 0 then (S.card + 1) / 2 else S.card / 2) ∧
      (S.filter (fun a => depth a % 2 = 1)).card =
        (if d₀ % 2 = 0 then S.card / 2 else (S.card + 1) / 2) := by
    intro S d₀ htot hd0
    have hdepth_eq : ∀ a ∈ S, depth a = d₀ + (S.filter (fun k => R a k)).card := by
      intro a ha
      rw [← hd0 a ha]
      unfold depth
      have hsplit :
          Finset.univ.filter (fun k => R a k) =
            (Finset.univ.filter (fun k => k ∉ S ∧ R a k)) ∪ (S.filter (fun k => R a k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        tauto
      rw [hsplit, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact (Finset.mem_filter.mp hk1).2.1 (Finset.mem_filter.mp hk2).1
    have hrank := rank_image_eq_range S R (fun a _ => hR_irr a)
      (fun a _ b _ c _ => hR_trans a b c) htot
    have himg : S.image depth = Finset.Ico d₀ (d₀ + S.card) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [hdepth_eq a ha]
        have hmem : (S.filter (fun k => R a k)).card ∈ Finset.range S.card := by
          rw [← hrank]
          exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at hmem
        omega
      · intro hy
        have hmem : y - d₀ ∈ Finset.range S.card := by
          rw [Finset.mem_range]; omega
        rw [← hrank] at hmem
        obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
        refine ⟨a, ha, ?_⟩
        rw [hdepth_eq a ha, haeq]
        omega
    have hinj : Set.InjOn depth (S : Set (Fin N)) := by
      intro a ha b hb heq
      rw [hdepth_eq a ha, hdepth_eq b hb] at heq
      have hceq : (S.filter (fun k => R a k)).card = (S.filter (fun k => R b k)).card := by omega
      by_contra hne
      rcases htot a ha b hb hne with hab | hba
      · have hss : S.filter (fun k => R b k) ⊂ S.filter (fun k => R a k) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).1, hR_trans a b k hab (Finset.mem_filter.mp hk).2⟩, ?_⟩
          intro hfeq
          have hb_mem : b ∈ S.filter (fun k => R a k) := Finset.mem_filter.mpr ⟨hb, hab⟩
          rw [← hfeq] at hb_mem
          exact hR_irr b (Finset.mem_filter.mp hb_mem).2
        exact absurd hceq (ne_of_gt (Finset.card_lt_card hss))
      · have hss : S.filter (fun k => R a k) ⊂ S.filter (fun k => R b k) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun k hk => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).1, hR_trans b a k hba (Finset.mem_filter.mp hk).2⟩, ?_⟩
          intro hfeq
          have ha_mem : a ∈ S.filter (fun k => R b k) := Finset.mem_filter.mpr ⟨ha, hba⟩
          rw [← hfeq] at ha_mem
          exact hR_irr a (Finset.mem_filter.mp ha_mem).2
        exact absurd hceq (ne_of_lt (Finset.card_lt_card hss))
    have hcard_p : ∀ p : ℕ → Prop, [DecidablePred p] →
        (S.filter (fun a => p (depth a))).card =
          ((Finset.Ico d₀ (d₀ + S.card)).filter p).card := by
      intro p _
      rw [← himg, Finset.filter_image]
      exact (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
    rw [hcard_p (fun x => x % 2 = 0), hcard_p (fun x => x % 2 = 1)]
    exact card_Ico_mod_two d₀ S.card
  -- Now prove that EACH color class is a valid w-packing!
  have hcolor_pack : ∀ c : Bool, ∀ e : V × V, G.Adj e.1 e.2 →
      (Finset.univ.filter (fun i => color i = c ∧ e ∈ outArcs G (X i))).card ≤ w e := by
    intro c e hadj
    let I := Finset.univ.filter (fun i : Fin N => e ∈ outArcs G (X i))
    let I₁ := I.filter (fun i => r ∉ X i)
    let I₂ := I.filter (fun i => r ∈ X i)
    have hI_card : I₁.card + I₂.card = arcMult G X e := by
      unfold arcMult
      have hdisj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : I₁ ∪ I₂ = I := by
        ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hI_le : I₁.card + I₂.card ≤ 2 * w e := hI_card ▸ hM e hadj
    -- Split the color-c filter into I₁ and I₂
    have hsplit_c :
        (Finset.univ.filter (fun i => color i = c ∧ e ∈ outArcs G (X i))).card =
        (I₁.filter (fun i => color i = c)).card + (I₂.filter (fun i => color i = c)).card := by
      have hdisj : Disjoint (I₁.filter (fun i => color i = c)) (I₂.filter (fun i => color i = c)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp only [I₁, I₂, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hsplit_c]
    -- Characterize membership in I₁ and I₂ via canon
    have hI₁_mem : ∀ i, i ∈ I₁ ↔ e.1 ∈ canon i ∧ e.2 ∉ canon i := by
      intro i
      simp only [I₁, I, Finset.mem_filter, Finset.mem_univ, true_and, outArcs, Set.mem_ofPred_eq,
        hadj, hmem_canon]
      constructor
      · rintro ⟨⟨h1, h2⟩, hr⟩
        simp [hr, h1, h2]
      · rintro ⟨h1, h2⟩
        by_cases hr : r ∈ X i
        · simp only [hr, ↓reduceIte] at h1 h2
          exfalso
          have he2 : e.2 ∈ X i := by tauto
          exact h1 ((hD i).2.2 e.1 e.2 hadj he2)
        · simp only [hr, ↓reduceIte] at h1 h2
          exact ⟨⟨h1, h2⟩, hr⟩
    have hI₂_mem : ∀ i, i ∈ I₂ ↔ e.2 ∈ canon i ∧ e.1 ∉ canon i := by
      intro i
      simp only [I₂, I, Finset.mem_filter, Finset.mem_univ, true_and, outArcs, Set.mem_ofPred_eq,
        hadj, hmem_canon]
      constructor
      · rintro ⟨⟨h1, h2⟩, hr⟩
        simp [hr, h1, h2]
      · rintro ⟨h1, h2⟩
        by_cases hr : r ∈ X i
        · simp only [hr, ↓reduceIte] at h1 h2
          have he1 : e.1 ∈ X i := by tauto
          exact ⟨⟨he1, h1⟩, hr⟩
        · simp only [hr, ↓reduceIte] at h1 h2
          exfalso
          exact h2 ((hD i).2.2 e.1 e.2 hadj h1)
    -- Total order on I₁ and I₂
    have hI₁_tot : ∀ a ∈ I₁, ∀ b ∈ I₁, a ≠ b → R a b ∨ R b a := by
      intro a ha b hb hne
      have ha1 := (hI₁_mem a).mp ha
      have hb1 := (hI₁_mem b).mp hb
      rcases hcanon_laminar a b with hab | hba | hdisj
      · by_cases heq : canon a = canon b
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inr ⟨heq.symm, hlt⟩)
          · exact Or.inl (Or.inr ⟨heq, hgt⟩)
        · exact Or.inl (Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩))
      · by_cases heq : canon b = canon a
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inr ⟨heq, hlt⟩)
          · exact Or.inl (Or.inr ⟨heq.symm, hgt⟩)
        · exact Or.inr (Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hba, heq⟩))
      · exact absurd hb1.1 (Finset.disjoint_left.mp hdisj ha1.1)
    have hI₂_tot : ∀ a ∈ I₂, ∀ b ∈ I₂, a ≠ b → R a b ∨ R b a := by
      intro a ha b hb hne
      have ha2 := (hI₂_mem a).mp ha
      have hb2 := (hI₂_mem b).mp hb
      rcases hcanon_laminar a b with hab | hba | hdisj
      · by_cases heq : canon a = canon b
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inr ⟨heq.symm, hlt⟩)
          · exact Or.inl (Or.inr ⟨heq, hgt⟩)
        · exact Or.inl (Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hab, heq⟩))
      · by_cases heq : canon b = canon a
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr (Or.inr ⟨heq, hlt⟩)
          · exact Or.inl (Or.inr ⟨heq.symm, hgt⟩)
        · exact Or.inr (Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hba, heq⟩))
      · exact absurd hb2.1 (Finset.disjoint_left.mp hdisj ha2.1)
    -- Strict upper bounds outside I₁ are characterized by `e.1 ∈ canon k ∧ e.2 ∈ canon k`!
    let U := Finset.univ.filter (fun k : Fin N => e.1 ∈ canon k ∧ e.2 ∈ canon k)
    have hI₁_out : ∀ a ∈ I₁, ∀ k : Fin N, (k ∉ I₁ ∧ R a k) ↔ k ∈ U := by
      intro a ha k
      have ha1 := (hI₁_mem a).mp ha
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk_not, hak⟩
        have hsub : canon a ⊆ canon k := by
          rcases hak with hss | ⟨heq, _⟩
          · exact hss.subset
          · exact heq.subset
        have hk1 : e.1 ∈ canon k := hsub ha1.1
        have hk2 : e.2 ∈ canon k := by
          by_contra hnot
          exact hk_not ((hI₁_mem k).mpr ⟨hk1, hnot⟩)
        exact ⟨hk1, hk2⟩
      · rintro ⟨hk1, hk2⟩
        refine ⟨fun hkI₁ => ((hI₁_mem k).mp hkI₁).2 hk2, ?_⟩
        rcases hcanon_laminar a k with hak | hka | hdisj
        · left
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hak, ?_⟩
          intro heq
          exact ha1.2 (heq ▸ hk2)
        · exact absurd (hka hk2) ha1.2
        · exact absurd hk1 (Finset.disjoint_left.mp hdisj ha1.1)
    have hI₂_out : ∀ b ∈ I₂, ∀ k : Fin N, (k ∉ I₂ ∧ R b k) ↔ k ∈ U := by
      intro b hb k
      have hb2 := (hI₂_mem b).mp hb
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk_not, hbk⟩
        have hsub : canon b ⊆ canon k := by
          rcases hbk with hss | ⟨heq, _⟩
          · exact hss.subset
          · exact heq.subset
        have hk2 : e.2 ∈ canon k := hsub hb2.1
        have hk1 : e.1 ∈ canon k := by
          by_contra hnot
          exact hk_not ((hI₂_mem k).mpr ⟨hk2, hnot⟩)
        exact ⟨hk1, hk2⟩
      · rintro ⟨hk1, hk2⟩
        refine ⟨fun hkI₂ => ((hI₂_mem k).mp hkI₂).2 hk1, ?_⟩
        rcases hcanon_laminar b k with hbk | hkb | hdisj
        · left
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hbk, ?_⟩
          intro heq
          exact hb2.2 (heq ▸ hk1)
        · exact absurd (hkb hk1) hb2.2
        · exact absurd hk2 (Finset.disjoint_left.mp hdisj hb2.1)
    -- Apply hchain_parity to BOTH I₁ and I₂ with the EXACT SAME d₀ = U.card!
    have hP₁ := hchain_parity I₁ U.card hI₁_tot (fun a ha => by
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₁_out a ha k)
    have hP₂ := hchain_parity I₂ U.card hI₂_tot (fun b hb => by
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₂_out b hb k)
    -- Relate `color i = c` on I₁ and I₂ to `depth i % 2`
    have hcol₁_true : I₁.filter (fun i => color i = true) = I₁.filter (fun i => depth i % 2 = 0) := by
      ext i
      simp only [Finset.mem_filter, color, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, hc⟩
        have hr : r ∉ X i := (Finset.mem_filter.mp hi).2
        simp [hr] at hc; exact ⟨hi, hc⟩
      · rintro ⟨hi, hd⟩
        have hr : r ∉ X i := (Finset.mem_filter.mp hi).2
        simp [hr, hd]; exact hi
    have hcol₁_false : I₁.filter (fun i => color i = false) = I₁.filter (fun i => depth i % 2 = 1) := by
      ext i
      simp only [Finset.mem_filter, color, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hi, hc⟩
        have hr : r ∉ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte, add_zero] at hc
        exact ⟨hi, by omega⟩
      · rintro ⟨hi, hd⟩
        have hr : r ∉ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte, add_zero]
        exact ⟨hi, by omega⟩
    have hcol₂_true : I₂.filter (fun i => color i = true) = I₂.filter (fun i => depth i % 2 = 1) := by
      ext i
      simp only [Finset.mem_filter, color, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, hc⟩
        have hr : r ∈ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte] at hc
        exact ⟨hi, by omega⟩
      · rintro ⟨hi, hd⟩
        have hr : r ∈ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte]
        exact ⟨hi, by omega⟩
    have hcol₂_false : I₂.filter (fun i => color i = false) = I₂.filter (fun i => depth i % 2 = 0) := by
      ext i
      simp only [Finset.mem_filter, color, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hi, hc⟩
        have hr : r ∈ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte] at hc
        exact ⟨hi, by omega⟩
      · rintro ⟨hi, hd⟩
        have hr : r ∈ X i := (Finset.mem_filter.mp hi).2
        simp only [hr, ↓reduceIte]
        exact ⟨hi, by omega⟩
    cases c
    · rw [hcol₁_false, hcol₂_false, hP₁.2, hP₂.1]
      split_ifs <;> omega
    · rw [hcol₁_true, hcol₂_true, hP₁.1, hP₂.2]
      split_ifs <;> omega
  -- Pick the larger color class!
  let S_true := Finset.univ.filter (fun i : Fin N => color i = true)
  let S_false := Finset.univ.filter (fun i : Fin N => color i = false)
  have hsum_col : S_true.card + S_false.card = N := by
    have hdisj : Disjoint S_true S_false := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      simp_all
    have hunion : S_true ∪ S_false = Finset.univ := by
      ext i; simp only [S_true, S_false, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases color i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hbuild : ∀ c : Bool,
      let Sc := Finset.univ.filter (fun i : Fin N => color i = c)
      ∃ Y : Fin Sc.card → Set V, IsPacking G w Sc.card Y := by
    intro c Sc
    let e_fin : Fin Sc.card ≃ Sc := (Fintype.equivFinOfCardEq (Fintype.card_coe Sc)).symm
    refine ⟨fun j => X (e_fin j).1, fun j => hD (e_fin j).1, ?_⟩
    intro e hadj
    unfold arcMult
    have hcard_eq :
        (Finset.univ.filter (fun j : Fin Sc.card => e ∈ outArcs G (X (e_fin j).1))).card =
        (Finset.univ.filter (fun i : Fin N => color i = c ∧ e ∈ outArcs G (X i))).card := by
      apply Finset.card_bij (fun j _ => (e_fin j).1)
      · intro j hj
        have hmem := (e_fin j).2
        have hcol : color (e_fin j).1 = c := (Finset.mem_filter.mp hmem).2
        have hout : e ∈ outArcs G (X (e_fin j).1) := (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol, hout⟩
      · intro j₁ _ j₂ _ heq
        exact e_fin.injective (Subtype.ext heq)
      · intro i hi
        have hcol : color i = c := (Finset.mem_filter.mp hi).2.1
        have hout : e ∈ outArcs G (X i) := (Finset.mem_filter.mp hi).2.2
        have hiS : i ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcol⟩
        refine ⟨e_fin.symm ⟨i, hiS⟩, ?_, ?_⟩
        · simp [hout]
        · simp
    rw [hcard_eq]
    exact hcolor_pack c e hadj
  by_cases hge : (N + 1) / 2 ≤ S_true.card
  · exact ⟨S_true.card, hge, hbuild true⟩
  · exact ⟨S_false.card, by omega, hbuild false⟩

/-! #### Step 3: Adding reverse arcs (contraction) and main induction -/

private def addRev {V : Type} (G : Digraph V) (e : V × V) : Digraph V where
  Adj u v := G.Adj u v ∨ (u = e.2 ∧ v = e.1)

private lemma isDicutShore_addRev_iff {V : Type} {G : Digraph V} {e : V × V}
    (he : G.Adj e.1 e.2) {X : Set V} :
    IsDicutShore (addRev G e) X ↔ IsDicutShore G X ∧ e ∉ outArcs G X := by
  constructor
  · rintro ⟨hne, hnc, hcl⟩
    have hclG : ∀ u v, G.Adj u v → v ∈ X → u ∈ X := fun u v huv => hcl u v (Or.inl huv)
    refine ⟨⟨hne, hnc, hclG⟩, ?_⟩
    rintro ⟨_, h1, h2⟩
    exact h2 (hcl e.2 e.1 (Or.inr ⟨rfl, rfl⟩) h1)
  · rintro ⟨⟨hne, hnc, hclG⟩, hnot⟩
    refine ⟨hne, hnc, ?_⟩
    intro u v huv hv
    rcases huv with huvG | ⟨rfl, rfl⟩
    · exact hclG u v huvG hv
    · by_contra hnot2
      exact hnot ⟨he, hv, hnot2⟩

private lemma outArcs_addRev {V : Type} {G : Digraph V} {e : V × V}
    (he : G.Adj e.1 e.2) {X : Set V} (hX : IsDicutShore (addRev G e) X) :
    outArcs (addRev G e) X = outArcs G X := by
  have hX' := (isDicutShore_addRev_iff he).mp hX
  ext a
  simp only [outArcs, Set.mem_ofPred_eq, addRev]
  constructor
  · rintro ⟨h | ⟨h1, h2⟩, ha1, ha2⟩
    · exact ⟨h, ha1, ha2⟩
    · exfalso
      rw [h1] at ha1; rw [h2] at ha2
      exact ha2 (hX'.1.2.2 e.1 e.2 he ha1)
  · rintro ⟨h, ha1, ha2⟩
    exact ⟨Or.inl h, ha1, ha2⟩

private lemma isWeaklyConn_addRev {V : Type} {G : Digraph V} (hconn : IsWeaklyConn G)
    {e : V × V} (he : G.Adj e.1 e.2) : IsWeaklyConn (addRev G e) := by
  intro X hX
  rw [outArcs_addRev he hX]
  exact hconn X ((isDicutShore_addRev_iff he).mp hX).1

open Classical in
private noncomputable def asymCount {V : Type} [Fintype V] (G : Digraph V) : ℕ :=
  (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2 ∧ ¬ G.Adj e.2 e.1)).card

private lemma asymCount_addRev_lt {V : Type} [Fintype V] (G : Digraph V) {e : V × V}
    (he : G.Adj e.1 e.2) (hrev : ¬ G.Adj e.2 e.1) :
    asymCount (addRev G e) < asymCount G := by
  classical
  unfold asymCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ a, ?_⟩
    rcases ha.2 with ⟨h1, h2⟩
    simp only [addRev] at h1 h2
    push Not at h2
    rcases h1 with h1G | ⟨ha1, ha2⟩
    · exact ⟨h1G, h2.1⟩
    · exfalso
      rw [ha1, ha2] at h2
      exact h2.1 he
  · intro heq
    have hmem : e ∈ Finset.univ.filter (fun a : V × V => G.Adj a.1 a.2 ∧ ¬ G.Adj a.2 a.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, hrev⟩
    rw [← heq] at hmem
    have h2 := (Finset.mem_filter.mp hmem).2.2
    exact h2 (Or.inr ⟨rfl, rfl⟩)

open Classical in
private lemma exists_critical_arc {V : Type} [Fintype V] (G : Digraph V)
    (hconn : IsWeaklyConn G) (hk : 1 ≤ maxPack G (fun _ => 1)) :
    ∃ (w : V × V → ℕ) (f : V × V),
      (∀ e, 1 ≤ w e) ∧ w f = 1 ∧ G.Adj f.1 f.2 ∧ ¬ G.Adj f.2 f.1 ∧
      maxPack G w ≤ maxPack G (fun _ => 1) ∧
      maxPack G (fun _ => 1) + 1 ≤ maxPack G (fun e => if e = f then w e + 1 else w e) := by
  let k := maxPack G (fun _ => 1)
  -- Step through the list of all pairs in V × V, changing weight from 1 to 2
  let L : List (V × V) := Finset.univ.toList
  have hL_nodup : L.Nodup := Finset.nodup_toList _
  let wStep : ℕ → (V × V → ℕ) := fun t e =>
    if e ∈ L.take t then 2 else 1
  have hw0 : wStep 0 = fun _ => 1 := by
    ext e; simp [wStep]
  have hwEnd : wStep L.length = fun _ => 2 := by
    ext e
    simp only [wStep, List.take_length]
    have heL : e ∈ L := Finset.mem_toList.mpr (Finset.mem_univ e)
    simp [heL]
  have hEnd_ge : k + 1 ≤ maxPack G (wStep L.length) := by
    rw [hwEnd]
    obtain ⟨X, hX⟩ := exists_maxPack G (fun _ => 1)
    let Y : Fin (k + k) → Set V := fun i =>
      if h : i.1 < k then X ⟨i.1, h⟩ else X ⟨i.1 - k, by omega⟩
    have hYP : IsPacking G (fun _ => 2) (k + k) Y := by
      refine ⟨fun i => by dsimp only [Y]; split_ifs <;> exact hX.1 _, ?_⟩
      intro e hadj
      unfold arcMult
      let s₁ := Finset.univ.filter (fun i : Fin (k + k) => i.1 < k ∧ e ∈ outArcs G (Y i))
      let s₂ := Finset.univ.filter (fun i : Fin (k + k) => ¬ i.1 < k ∧ e ∈ outArcs G (Y i))
      have hunion : Finset.univ.filter (fun i : Fin (k + k) => e ∈ outArcs G (Y i)) = s₁ ∪ s₂ := by
        ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hdisj : Disjoint s₁ s₂ := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hs₁ : s₁.card ≤ arcMult G X e := by
        unfold arcMult
        apply Finset.card_le_card_of_injOn (fun i => if h : i.1 < k then ⟨i.1, h⟩ else ⟨0, hk⟩)
        · intro i hi
          have hlt := (Finset.mem_filter.mp hi).2.1
          have hout := (Finset.mem_filter.mp hi).2.2
          simp only [Y, hlt, ↓reduceDIte] at hout
          simp [hlt, hout]
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2.1
          have h2 := (Finset.mem_filter.mp hi₂).2.1
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
          exact Fin.ext heq
      have hs₂ : s₂.card ≤ arcMult G X e := by
        unfold arcMult
        apply Finset.card_le_card_of_injOn (fun i => if h : k ≤ i.1 then ⟨i.1 - k, by omega⟩ else ⟨0, hk⟩)
        · intro i hi
          have hge : ¬ i.1 < k := (Finset.mem_filter.mp hi).2.1
          have hle_k : k ≤ i.1 := Nat.le_of_not_lt hge
          have hout := (Finset.mem_filter.mp hi).2.2
          simp only [Y, hge, ↓reduceDIte] at hout
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hle_k, ↓reduceDIte]
          exact hout
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 : k ≤ i₁.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi₁).2.1
          have h2 : k ≤ i₂.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi₂).2.1
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
          exact Fin.ext (by omega)
      have hX_le : arcMult G X e ≤ 1 := hX.2 e hadj
      dsimp only
      omega
    have hle := le_maxPack G hconn (fun _ => 2) hYP
    omega
  -- Find first t such that maxPack G (wStep (t + 1)) ≥ k + 1
  have hex : ∃ t, k + 1 ≤ maxPack G (wStep t) := ⟨L.length, hEnd_ge⟩
  let t₀ := Nat.find hex
  have ht₀_spec : k + 1 ≤ maxPack G (wStep t₀) := Nat.find_spec hex
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have h0' : t₀ = 0 := by omega
    rw [h0', hw0] at ht₀_spec
    omega
  have ht₀_le : t₀ ≤ L.length := Nat.find_min' hex hEnd_ge
  let t := t₀ - 1
  have ht_lt : t < L.length := by omega
  have ht_succ : t + 1 = t₀ := by omega
  have ht_le : maxPack G (wStep t) ≤ k := by
    have hmin := Nat.find_min hex (show t < t₀ by omega)
    omega
  let f := L[t]
  have hf_not_take : f ∉ L.take t := by
    intro hmem
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hmem
    rw [List.length_take] at hj
    rw [List.getElem_take] at hj_eq
    have hlt_j : j < t := by omega
    have hne : j ≠ t := ne_of_lt hlt_j
    exact hne ((List.Nodup.getElem_inj_iff hL_nodup).mp hj_eq)
  have hw_step_eq : wStep (t + 1) = fun e => if e = f then wStep t e + 1 else wStep t e := by
    ext e
    simp only [wStep, List.take_succ_eq_append_getElem ht_lt, List.mem_append, List.mem_singleton]
    by_cases hef : e = f
    · subst hef
      simp [f, hf_not_take]
    · simp [f, hef]
  have hw_ge_one : ∀ e, 1 ≤ wStep t e := by
    intro e; simp only [wStep]; split_ifs <;> omega
  have hwf : wStep t f = 1 := by
    simp [wStep, hf_not_take]
  -- f MUST be an asymmetric arc of G, otherwise maxPack cannot increase!
  have hf_asym : G.Adj f.1 f.2 ∧ ¬ G.Adj f.2 f.1 := by
    by_contra hnot
    have hf_never : ∀ X, IsDicutShore G X → f ∉ outArcs G X := by
      intro X hX hf_in
      have hadj : G.Adj f.1 f.2 := hf_in.1
      have hrev : G.Adj f.2 f.1 := by tauto
      exact hf_in.2.2 (hX.2.2 f.2 f.1 hrev hf_in.2.1)
    obtain ⟨X, hX⟩ := exists_maxPack G (wStep (t + 1))
    have hX_prev : IsPacking G (wStep t) (maxPack G (wStep (t + 1))) X := by
      refine ⟨hX.1, ?_⟩
      intro e hadj
      by_cases hef : e = f
      · subst hef
        have hzero : arcMult G X f = 0 := by
          unfold arcMult
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          exact hf_never (X i) (hX.1 i) hi
        rw [hzero]; exact Nat.zero_le _
      · have hle : arcMult G X e ≤ wStep (t + 1) e := hX.2 e hadj
        have hweq : wStep (t + 1) e = wStep t e := by
          have := congr_fun hw_step_eq e
          simpa [hef] using this
        omega
    have hle := le_maxPack G hconn (wStep t) hX_prev
    rw [ht_succ] at hle
    omega
  exact ⟨wStep t, f, hw_ge_one, hwf, hf_asym.1, hf_asym.2, ht_le, by rwa [← hw_step_eq, ht_succ]⟩

private lemma lucchesi_younger_weaklyConn {V : Type} [Fintype V] (G : Digraph V)
    (hconn : IsWeaklyConn G) :
    ∃ J : Set (V × V), IsDijoin G J ∧ J.ncard ≤ maxPack G (fun _ => 1) := by
  classical
  -- Strong induction on asymCount G
  suffices h : ∀ m : ℕ, ∀ G : Digraph V, asymCount G ≤ m → IsWeaklyConn G →
      ∃ J : Set (V × V), IsDijoin G J ∧ J.ncard ≤ maxPack G (fun _ => 1) by
    exact h (asymCount G) G le_rfl hconn
  intro m
  induction m with
  | zero =>
    intro G hm hconn
    have hno_shore : ∀ X, ¬ IsDicutShore G X := by
      intro X hX
      obtain ⟨e, he⟩ := hconn X hX
      have hrev : ¬ G.Adj e.2 e.1 := fun hrev => he.2.2 (hX.2.2 e.2 e.1 hrev he.2.1)
      have hpos : 0 < asymCount G := Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he.1, hrev⟩⟩
      omega
    refine ⟨∅, ⟨fun _ h => False.elim h, fun X hX => False.elim (hno_shore X hX)⟩, ?_⟩
    simp
  | succ m ih =>
    intro G hm hconn
    let k := maxPack G (fun _ => 1)
    by_cases hk0 : k = 0
    · -- No dicut shore exists (else maxPack ≥ 1)
      have hno_shore : ∀ X, ¬ IsDicutShore G X := by
        intro X hX
        have hP1 : IsPacking G (fun _ => 1) 1 (fun _ => X) := by
          refine ⟨fun _ => hX, fun e _ => ?_⟩
          unfold arcMult
          calc (Finset.univ.filter (fun _ : Fin 1 => e ∈ outArcs G X)).card
              ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_filter_le _ _
            _ = 1 := by simp
        have h1 := le_maxPack G hconn (fun _ => 1) hP1
        omega
      refine ⟨∅, ⟨fun _ h => False.elim h, fun X hX => False.elim (hno_shore X hX)⟩, ?_⟩
      simp
    · have hk1 : 1 ≤ k := by omega
      -- Case 1: some asymmetric arc e decreases maxPack upon adding its reverse
      by_cases hcase1 : ∃ e : V × V, G.Adj e.1 e.2 ∧ ¬ G.Adj e.2 e.1 ∧
          maxPack (addRev G e) (fun _ => 1) < k
      · obtain ⟨e, he, hrev, hlt⟩ := hcase1
        have hasym : asymCount (addRev G e) ≤ m := by
          have := asymCount_addRev_lt G he hrev
          omega
        obtain ⟨J', hJ'd, hJ'card⟩ := ih (addRev G e) hasym (isWeaklyConn_addRev hconn he)
        let J : Set (V × V) := (J' \ {(e.2, e.1)}) ∪ {e}
        refine ⟨J, ⟨?_, ?_⟩, ?_⟩
        · intro a ha
          rcases ha with ⟨haJ', hane⟩ | rfl
          · rcases hJ'd.1 a haJ' with haG | ⟨h1, h2⟩
            · exact haG
            · exfalso; exact hane (Prod.ext h1 h2)
          · exact he
        · intro X hX
          by_cases heX : e ∈ outArcs G X
          · exact ⟨e, Or.inr rfl, heX⟩
          · have hX' : IsDicutShore (addRev G e) X := (isDicutShore_addRev_iff he).mpr ⟨hX, heX⟩
            obtain ⟨a, haJ', haOut⟩ := hJ'd.2 X hX'
            rw [outArcs_addRev he hX'] at haOut
            have hane : a ≠ (e.2, e.1) := by
              rintro rfl
              exact haOut.2.2 (hX.2.2 e.1 e.2 he haOut.2.1)
            exact ⟨a, Or.inl ⟨haJ', hane⟩, haOut⟩
        · have hle1 : J.ncard ≤ (J' \ {(e.2, e.1)}).ncard + 1 := by
            simpa [J, Set.union_singleton] using Set.ncard_insert_le e (J' \ {(e.2, e.1)})
          have hle2 : (J' \ {(e.2, e.1)}).ncard ≤ J'.ncard :=
            Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
          omega
      · -- Case 2: every asymmetric arc preserves maxPack = k → contradiction via Lovász Lemma!
        exfalso
        push Not at hcase1
        obtain ⟨w, f, hw1, hwf, hf_adj, hf_rev, hw_le, hwf_ge⟩ :=
          exists_critical_arc G hconn hk1
        have hr_ne : Nonempty V := by
          obtain ⟨X, hX⟩ := exists_maxPack G (fun _ => 1)
          obtain ⟨v, _⟩ := (hX.1 ⟨0, hk1⟩).1
          exact ⟨v⟩
        obtain ⟨r⟩ := hr_ne
        let wf : V × V → ℕ := fun e => if e = f then w e + 1 else w e
        obtain ⟨D, hD⟩ := exists_maxPack G wf
        let D' : Fin (k + 1) → Set V := fun i => D (Fin.castLE hwf_ge i)
        have hD' : IsPacking G wf (k + 1) D' := by
          refine ⟨fun i => hD.1 _, fun e hadj => ?_⟩
          refine le_trans ?_ (hD.2 e hadj)
          unfold arcMult
          apply Finset.card_le_card_of_injOn (Fin.castLE hwf_ge)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro i₁ _ i₂ _ heq
            exact Fin.castLE_injective hwf_ge heq
        have hfk : k ≤ maxPack (addRev G f) (fun _ => 1) := hcase1 f hf_adj hf_rev
        obtain ⟨C, hC⟩ := exists_maxPack (addRev G f) (fun _ => 1)
        let C' : Fin k → Set V := fun j => C (Fin.castLE hfk j)
        have hC'_shores : ∀ j, IsDicutShore G (C' j) ∧ f ∉ outArcs G (C' j) := fun j =>
          (isDicutShore_addRev_iff hf_adj).mp (hC.1 _)
        have hC'_mult : ∀ e, G.Adj e.1 e.2 → arcMult G C' e ≤ 1 := by
          intro e hadj
          refine le_trans ?_ (hC.2 e (Or.inl hadj))
          unfold arcMult
          apply Finset.card_le_card_of_injOn (Fin.castLE hfk)
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rwa [outArcs_addRev hf_adj (hC.1 _)]
          · intro j₁ _ j₂ _ heq
            exact Fin.castLE_injective hfk heq
        have hC'_f : arcMult G C' f = 0 := by
          unfold arcMult
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hj
          exact (hC'_shores j).2 hj
        -- Concatenate D' (size k + 1) and C' (size k) into F of size 2 * k + 1
        let F : Fin (2 * k + 1) → Set V := fun i =>
          if h : i.1 < k + 1 then D' ⟨i.1, h⟩ else C' ⟨i.1 - (k + 1), by omega⟩
        have hFD : ∀ i, IsDicutShore G (F i) := by
          intro i; dsimp only [F]; split_ifs
          · exact hD'.1 _
          · exact (hC'_shores _).1
        have hF_mult : ∀ e, G.Adj e.1 e.2 → arcMult G F e ≤ 2 * w e := by
          intro e hadj
          unfold arcMult
          let s₁ := Finset.univ.filter (fun i : Fin (2 * k + 1) => i.1 < k + 1 ∧ e ∈ outArcs G (F i))
          let s₂ := Finset.univ.filter (fun i : Fin (2 * k + 1) => ¬ i.1 < k + 1 ∧ e ∈ outArcs G (F i))
          have hunion : Finset.univ.filter (fun i : Fin (2 * k + 1) => e ∈ outArcs G (F i)) = s₁ ∪ s₂ := by
            ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          have hdisj : Disjoint s₁ s₂ := by
            rw [Finset.disjoint_left]; intro i h1 h2
            exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
          rw [hunion, Finset.card_union_of_disjoint hdisj]
          have hs₁ : s₁.card ≤ arcMult G D' e := by
            unfold arcMult
            apply Finset.card_le_card_of_injOn (fun i => if h : i.1 < k + 1 then ⟨i.1, h⟩ else ⟨0, Nat.zero_lt_succ k⟩)
            · intro i hi
              have hlt := (Finset.mem_filter.mp hi).2.1
              have hout := (Finset.mem_filter.mp hi).2.2
              simp only [F, hlt, ↓reduceDIte] at hout
              simp [hlt, hout]
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 := (Finset.mem_filter.mp hi₁).2.1
              have h2 := (Finset.mem_filter.mp hi₂).2.1
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
              exact Fin.ext heq
          have hs₂ : s₂.card ≤ arcMult G C' e := by
            unfold arcMult
            apply Finset.card_le_card_of_injOn (fun i => if h : k + 1 ≤ i.1 then ⟨i.1 - (k + 1), by omega⟩ else ⟨0, hk1⟩)
            · intro i hi
              have hge : ¬ i.1 < k + 1 := (Finset.mem_filter.mp hi).2.1
              have hle_k : k + 1 ≤ i.1 := Nat.le_of_not_lt hge
              have hout := (Finset.mem_filter.mp hi).2.2
              simp only [F, hge, ↓reduceDIte] at hout
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hle_k, ↓reduceDIte]
              exact hout
            · intro i₁ hi₁ i₂ hi₂ heq
              have h1 : k + 1 ≤ i₁.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi₁).2.1
              have h2 : k + 1 ≤ i₂.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi₂).2.1
              simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
              exact Fin.ext (by omega)
          by_cases hef : e = f
          · subst hef
            have hD'f := hD'.2 e hadj
            simp only [wf, ↓reduceIte] at hD'f
            rw [hC'_f] at hs₂
            omega
          · have hD'e := hD'.2 e hadj
            simp only [wf, hef, ↓reduceIte] at hD'e
            have hC'e := hC'_mult e hadj
            have hwe := hw1 e
            omega
        -- Uncross F and apply Lovász 2-coloring lemma
        obtain ⟨F₀, hF₀D, hF₀CF, hF₀m⟩ := uncross_family G F hFD
        obtain ⟨M, hM_ge, Y, hYP⟩ := lovasz_two_color G hconn r w F₀ hF₀D hF₀CF
          (fun e hadj => (hF₀m e).le.trans (hF_mult e hadj))
        have hM_le := le_maxPack G hconn w hYP
        omega

end LucchesiYoungerProof

/-- **The Lucchesi–Younger theorem.** If every dijoin of a finite digraph has at least $k$ arcs,
then there are $k$ directed cuts with pairwise disjoint arc sets [LY78]. If the digraph is not
weakly connected there is no dijoin, and the conclusion holds by repeating an empty dicut. -/
theorem woodall_conjecture.variants.lucchesi_younger {V : Type} [Fintype V] (G : Digraph V)
    (k : ℕ) (h : ∀ J, IsDijoin G J → k ≤ J.ncard) :
    ∃ X : Fin k → Set V, (∀ i, IsDicutShore G (X i)) ∧
      Pairwise (Disjoint on fun i ↦ outArcs G (X i)) := by
  by_cases hconn : IsWeaklyConn G
  · obtain ⟨J, hJd, hJcard⟩ := lucchesi_younger_weaklyConn G hconn
    have hk_le : k ≤ maxPack G (fun _ => 1) := (h J hJd).trans hJcard
    obtain ⟨Y, hY⟩ := exists_maxPack G (fun _ => 1)
    refine ⟨fun i => Y (Fin.castLE hk_le i), fun i => hY.1 _, ?_⟩
    intro i j hij
    show Disjoint (outArcs G (Y (Fin.castLE hk_le i))) (outArcs G (Y (Fin.castLE hk_le j)))
    rw [Set.disjoint_left]
    intro e hei hej
    have hle : arcMult G Y e ≤ 1 := hY.2 e hei.1
    classical
    have htwo : 2 ≤ arcMult G Y e := by
      unfold arcMult
      have hsub : ({Fin.castLE hk_le i, Fin.castLE hk_le j} : Finset _) ⊆
          Finset.univ.filter (fun t => e ∈ outArcs G (Y t)) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩
      have hne : Fin.castLE hk_le i ≠ Fin.castLE hk_le j :=
        fun heq => hij (Fin.castLE_injective hk_le heq)
      calc 2 = ({Fin.castLE hk_le i, Fin.castLE hk_le j} : Finset _).card :=
            (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hsub
    omega
  · -- Not weakly connected: some dicut shore X has empty outArcs, repeat it k times!
    simp only [IsWeaklyConn] at hconn
    push Not at hconn
    obtain ⟨X, hX, hempty⟩ := hconn
    refine ⟨fun _ => X, fun _ => hX, ?_⟩
    intro i j _
    simp [hempty]

end WoodallConjecture
