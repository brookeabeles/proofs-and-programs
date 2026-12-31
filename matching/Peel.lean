import Deck
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Reconstruction by removing leaves

This file handles every induced subgraph recursively. The hypotheses
`PeelRules` isolate the determinant calculations for an isolated vertex,
a leaf and a nonempty core of minimum degree two. In the connected unicyclic
application every such core is a cycle. The graph-specific core calculation
and its identification with the averaged determinant are separate obligations.
-/

namespace Deck
open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : Finset V → ℚ}

/-- Inside S, vertex x is a leaf with unique neighbour y. -/
def Leaf (G : SimpleGraph V) (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ ∀ z ∈ S, G.Adj x z → z = y

/-- Every vertex in S has at least two distinct neighbours in S. -/
def Core (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ z ≠ y

/-- The only numerical assumptions concern the empty graph, isolated vertices,
leaves, and cores. In an even cycle the set A consists of the vertices opposite
in parity to v. Odd cycles have weight zero. -/
structure PeelRules (G : SimpleGraph V) (D : Finset V → ℚ) : Prop where
  empty : D ∅ = 1
  isolated : ∀ S x, x ∈ S → (∀ y ∈ S, ¬ G.Adj x y) → D S = 0
  leaf : ∀ S x y, Leaf G S x y → D S = D ((S.erase x).erase y)
  core : ∀ S, S.Nonempty → Core G S → D S = 0 ∨
    (0 ≤ D S ∧ D S ≤ ((S.card / 2 : ℕ) : ℚ) ∧
      ∀ v ∈ S, ∃ A ⊆ S.erase v, A.card = S.card / 2 ∧
        ∀ w ∈ A, D ((S.erase v).erase w) = 1)

private def Cert (D : Finset V → ℚ) (S : Finset V) (v : V) : Prop :=
  ∃ A ⊆ S.erase v, ∃ p r : ℚ, 0 ≤ p ∧ p ≤ (A.card : ℚ) ∧
    0 ≤ r ∧ D S = p * r ∧ ∀ w ∈ A, D ((S.erase v).erase w) = r

private theorem zero_case {S : Finset V} (h : D S = 0) :
    0 ≤ D S ∧ ∀ v ∈ S, Cert D S v := by
  refine ⟨h.ge, fun v _ => ⟨∅, empty_subset _, 0, 0, le_rfl, ?_, le_rfl, ?_, ?_⟩⟩
  · simp
  · simp [h]
  · simp

private theorem singleton_case {S : Finset V} {v w : V} (hw : w ∈ S.erase v)
    (hp : 0 ≤ D S) (he : D S = D ((S.erase v).erase w)) : Cert D S v := by
  refine ⟨{w}, singleton_subset_iff.mpr hw, 1, D S, zero_le_one, ?_, hp,
    (one_mul _).symm, ?_⟩
  · simp
  · simpa using he.symm

private theorem leaf_step (h : PeelRules G D) {S : Finset V} {x y : V}
    (hl : Leaf G S x y) (v : V) (hv : v ∈ (S.erase x).erase y)
    (hc : Cert D ((S.erase x).erase y) v) : Cert D S v := by
  obtain ⟨A, hA, p, r, hp, hcard, hr, he, ha⟩ := hc
  refine ⟨A, ?_, p, r, hp, hcard, hr, (h.leaf S x y hl).trans he, ?_⟩
  · exact hA.trans (erase_subset_erase v ((erase_subset y _).trans (erase_subset x _)))
  · intro w hw
    have hw' := hA hw
    simp only [mem_erase] at hv hw'
    have hl' : Leaf G ((S.erase v).erase w) x y := by
      refine ⟨?_, ?_, hl.2.2.1, ?_⟩
      · exact mem_erase.mpr ⟨hw'.2.2.1.symm, mem_erase.mpr ⟨hv.2.1.symm, hl.1⟩⟩
      · exact mem_erase.mpr ⟨hw'.2.1.symm, mem_erase.mpr ⟨hv.1.symm, hl.2.1⟩⟩
      · intro z hz
        exact hl.2.2.2 z (mem_erase.mp (mem_erase.mp hz).2).2
    have hcomm : ((((S.erase v).erase w).erase x).erase y) =
        ((((S.erase x).erase y).erase v).erase w) := by
      ext
      simp only [mem_erase]
      tauto
    rw [h.leaf _ _ _ hl', hcomm, ha w hw]

private theorem establish (h : PeelRules G D) (S : Finset V) :
    0 ≤ D S ∧ ∀ v ∈ S, Cert D S v := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · simp [h.empty]
    by_cases hzero : D S = 0
    · exact zero_case hzero
    by_cases hl : ∃ x y, Leaf G S x y
    · obtain ⟨x, y, hx⟩ := hl
      have hs : (S.erase x).erase y ⊂ S :=
        ssubset_iff_exists_subset_erase.mpr ⟨x, hx.1, erase_subset y _⟩
      obtain ⟨hp, hc⟩ := ih _ hs
      have he := h.leaf S x y hx
      have hpos : 0 ≤ D S := he.symm ▸ hp
      refine ⟨hpos, ?_⟩
      intro v hv
      by_cases hvx : v = x
      · subst v
        exact singleton_case (mem_erase.mpr ⟨hx.2.2.1.ne', hx.2.1⟩) hpos he
      by_cases hvy : v = y
      · subst v
        exact singleton_case (mem_erase.mpr ⟨hx.2.2.1.ne, hx.1⟩) hpos
          (he.trans (congrArg D erase_right_comm))
      have hv' := mem_erase.mpr ⟨hvy, mem_erase.mpr ⟨hvx, hv⟩⟩
      exact leaf_step h hx v hv' (hc v hv')
    have hcore : Core G S := by
      intro x hx
      by_cases hadj : ∃ y ∈ S, G.Adj x y
      · obtain ⟨y, hy, hxy⟩ := hadj
        by_contra hs
        apply hl
        refine ⟨x, y, hx, hy, hxy, ?_⟩
        intro z hz hxz
        exact by_contradiction (fun hne => hs ⟨y, hy, z, hz, hxy, hxz, hne⟩)
      · exact (hzero (h.isolated S x hx (fun y hy hxy => hadj ⟨y, hy, hxy⟩))).elim
    obtain ⟨hp, hcard, hA⟩ := (h.core S hn hcore).resolve_left hzero
    refine ⟨hp, ?_⟩
    intro v hv
    obtain ⟨A, hsub, ha, hw⟩ := hA v hv
    exact ⟨A, hsub, D S, 1, hp, by rw [ha]; exact hcard, zero_le_one,
      (mul_one _).symm, hw⟩

variable [Fintype V] {W : Type*} [Fintype W] [DecidableEq W]

theorem PeelRules.witnesses (h : PeelRules G D) (hleaf : ∃ x y, Leaf G univ x y) :
    Witnesses D := by
  obtain ⟨x, y, hl⟩ := hleaf
  refine ⟨?_, fun v w _ => (establish h _).1, ?_, ?_⟩
  · have hn := card_le_univ ({x, y} : Finset V)
    simpa [hl.2.2.1.ne] using hn
  · refine ⟨y, x, hl.2.2.1.ne, ?_, ?_⟩
    · unfold pairWeight
      rw [erase_right_comm]
      exact (h.leaf _ x y hl).symm
    · intro u _ hux
      refine h.isolated _ x (mem_erase.mpr ⟨hux.symm, mem_erase.mpr
        ⟨hl.2.2.1.ne, mem_univ x⟩⟩) ?_
      intro z hz hxz
      exact (mem_erase.mp (mem_erase.mp hz).2).1 (hl.2.2.2 z (mem_univ z) hxz)
  · intro v
    obtain ⟨A, ha, p, r, hp, hcard, hr, he, hw⟩ := (establish h univ).2 v (mem_univ v)
    exact Or.inr ⟨A, p, r,
      (subset_erase.mp ha).2, hp, hcard, hr, he, hw⟩

theorem reconstruct_by_peeling {H : SimpleGraph W} {E : Finset W → ℚ}
    (h : deck D = deck E) (hg : PeelRules G D) (hh : PeelRules H E)
    (lg : ∃ x y, Leaf G univ x y) (lh : ∃ x y, Leaf H univ x y) :
    c D univ = c E univ :=
  reconstruct_of_witnesses h (hg.witnesses lg) (hh.witnesses lh)

end Deck
