import Peel
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Recognising the two reconstruction cases from the deck

Pair weights are the edge indicators. Thus c(V,2) is the number of edges and
subtracting c(V−v,2) gives the degree of v. A graph with n edges has a leaf
if and only if the deck contains a card with second coefficient n−1.

`reconstruct_from_graph_rules` uses explicit hypotheses. It does not formalise
the determinant expansion, the cycle calculation, or the graph-theoretic
fact that every connected unicyclic graph without a leaf is a cycle.
-/

namespace Deck
open Finset

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
  {D : Finset V → ℚ} {E : Finset W → ℚ}

/-- The 2-element minors distinguish edges and nonedges. -/
def PairRule (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V → ℚ) : Prop :=
  ∀ v w, v ≠ w → D {v, w} = if G.Adj v w then 1 else 0

private theorem incident_sum (h : PairRule G D) (v : V) :
    (∑ T ∈ (univ.powersetCard 2).filter (fun T : Finset V => v ∈ T), D T) =
      (G.degree v : ℚ) := by
  have hf : (univ.erase v).filter (fun w => G.Adj v w) = G.neighborFinset v := by
    ext w
    simp only [mem_filter, mem_erase, mem_univ, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h' => h'.2, fun h' => ⟨⟨h'.ne', trivial⟩, h'⟩⟩
  symm
  calc
    (G.degree v : ℚ) = ∑ w ∈ univ.erase v, (if G.Adj v w then (1 : ℚ) else 0) := by
      rw [← sum_filter, hf]
      simp
    _ = _ := by
      refine sum_bij (fun w _ => ({v, w} : Finset V)) ?_ ?_ ?_ ?_
      · intro w hw
        simp [(mem_erase.mp hw).1.symm]
      · intro i hi j _ hij
        change ({v, i} : Finset V) = {v, j} at hij
        have hj : i ∈ ({v, j} : Finset V) := hij ▸ (by simp : i ∈ ({v, i} : Finset V))
        simpa [(mem_erase.mp hi).1] using hj
      · intro T hT
        obtain ⟨hT, hv⟩ := mem_filter.mp hT
        obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact ⟨j, mem_erase.mpr ⟨hij.symm, mem_univ _⟩, rfl⟩
        · exact ⟨i, mem_erase.mpr ⟨hij, mem_univ _⟩, pair_comm _ _⟩
      · intro w hw
        exact (h v w (mem_erase.mp hw).1.symm).symm

theorem card_and_degree (h : PairRule G D) (v : V) :
    (G.degree v : ℚ) + c D (univ.erase v) 2 = c D univ 2 := by
  have hf : (univ.erase v).powersetCard 2 =
      (univ.powersetCard 2).filter (fun T : Finset V => v ∉ T) := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_erase]
    tauto
  unfold c
  rw [hf, ← incident_sum h v]
  exact sum_filter_add_sum_filter_not _ _ _

omit [DecidableEq V] in
theorem leaf_iff_degree (v : V) : (∃ w, Leaf G univ v w) ↔ G.degree v = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
  constructor
  · rintro ⟨w, _, _, hvw, hu⟩
    refine ⟨w, ?_⟩
    ext z
    simp only [SimpleGraph.mem_neighborFinset, mem_singleton]
    exact ⟨hu z (mem_univ _), fun he => he.symm ▸ hvw⟩
  · rintro ⟨w, hw⟩
    have ha (z : V) : G.Adj v z ↔ z = w := by
      rw [← SimpleGraph.mem_neighborFinset, hw, mem_singleton]
    exact ⟨w, mem_univ _, mem_univ _, (ha w).mpr rfl, fun z _ => (ha z).mp⟩

theorem detect_leaf (h : PairRule G D) (hn : c D univ 2 = (Fintype.card V : ℚ)) :
    (∃ v w, Leaf G univ v w) ↔
    ∃ a ∈ deck D, a 2 = (Fintype.card V : ℚ) - 1 := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨c D (univ.erase v), Multiset.mem_map.mpr ⟨v, mem_univ v, rfl⟩, ?_⟩
    have hc := card_and_degree h v
    rw [hn, (leaf_iff_degree v).mp hv, Nat.cast_one] at hc
    linarith
  · rintro ⟨a, ha, h2⟩
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    refine ⟨v, (leaf_iff_degree v).mpr ?_⟩
    have hc := card_and_degree h v
    have he : (G.degree v : ℚ) = 1 := by linarith
    exact_mod_cast he

/-- `cycleWeight n` is the common weight of all n-cycles. Its formula is
irrelevant, only its dependence on n in the leafless case matters. -/
structure GraphRules (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : Finset V → ℚ) (cycleWeight : ℕ → ℚ) : Prop where
  peel : PeelRules G D
  pairs : PairRule G D
  edges : c D univ 2 = (Fintype.card V : ℚ)
  no_leaf : (¬ ∃ v w, Leaf G univ v w) → D univ = cycleWeight (Fintype.card V)

theorem reconstruct_from_graph_rules {cycleWeight : ℕ → ℚ} (h : deck D = deck E)
    (hg : GraphRules G D cycleWeight) (hh : GraphRules H E cycleWeight) :
    c D univ = c E univ := by
  have hn : Fintype.card V = Fintype.card W := by
    simpa using congrArg Multiset.card h
  have hleaf : (∃ v w, Leaf G univ v w) ↔ ∃ v w, Leaf H univ v w := by
    rw [detect_leaf hg.pairs hg.edges, detect_leaf hh.pairs hh.edges, h, hn]
  by_cases hl : ∃ v w, Leaf G univ v w
  · exact reconstruct_by_peeling h hg.peel hh.peel hl (hleaf.mp hl)
  · refine reconstruct h (.inl ?_)
    rw [hg.no_leaf hl, hh.no_leaf (mt hleaf.mpr hl), hn]

end Deck
