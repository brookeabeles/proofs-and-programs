import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Basic

/-!
# A negative answer to Kourovka 21.107 (I. V. Protasov)

The Kourovka Notebook, 21st edition, 14 December 2026 update, p. 201.
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=201

The printed quantifier covers every open subset, including the empty set.
The substantive question restricts it to nonempty open sets. We refute
this weaker requirement and deduce the printed conclusion by implication.
Both counterexamples use the same countably infinite Hausdorff Boolean group
and the same partition into countably many nonempty dense sets.
The construction uses Mathlib's hyperfilter on the naturals.
-/

namespace Kourovka21107
open Filter
open scoped symmDiff

/-- The printed definition, with the strict inequality n > m. -/
def PrintedExpansive {X : Type} [TopologicalSpace X] (F : ℕ → Set X) : Prop :=
  (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
    ∀ U : Set X, IsOpen U → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty

/-- The nonempty-open interpretation, with the same strict inequality. -/
def Expansive {X : Type} [TopologicalSpace X] (F : ℕ → Set X) : Prop :=
  (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
    ∀ U : Set X, IsOpen U → U.Nonempty → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty

theorem printed_implies_expansive {X : Type} [TopologicalSpace X] {F : ℕ → Set X}
    (h : PrintedExpansive F) : Expansive F :=
  ⟨h.1, h.2.1, fun U ho _ => h.2.2 U ho⟩

abbrev G := Finset ℕ

local instance : Add G := ⟨fun x y => x ∆ y⟩
local instance : Zero G := ⟨∅⟩
local instance : Neg G := ⟨fun x => x⟩

local instance group : AddCommGroup G where
  add_assoc := symmDiff_assoc
  zero_add := bot_symmDiff
  add_zero := symmDiff_bot
  neg_add_cancel := symmDiff_self
  add_comm := symmDiff_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The coset at x of the subgroup of finite subsets of A. -/
def ball (x : G) (A : Set ℕ) : Set G :=
  { y | ∀ i, i ∉ A → (i ∈ y ↔ i ∈ x) }

lemma center (x : G) (A : Set ℕ) : x ∈ ball x A := fun _ _ => Iff.rfl

local instance space : TopologicalSpace G where
  IsOpen U := ∀ x ∈ U, ∃ A ∈ hyperfilter ℕ, ball x A ⊆ U
  isOpen_univ x _ := ⟨Set.univ, univ_mem, Set.subset_univ _⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨A, hA, ha⟩ := hU x hx.1
    obtain ⟨B, hB, hb⟩ := hV x hx.2
    exact ⟨A ∩ B, inter_mem hA hB, fun _ hy =>
      ⟨ha (fun i hi => hy i (fun h => hi h.1)), hb (fun i hi => hy i (fun h => hi h.2))⟩⟩
  isOpen_sUnion S hS x hx := by
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨A, hA, ha⟩ := hS U hU x hxU
    exact ⟨A, hA, ha.trans (Set.subset_sUnion_of_mem hU)⟩

lemma ball_open (x : G) {A : Set ℕ} (ha : A ∈ hyperfilter ℕ) : IsOpen (ball x A) :=
  fun _ hy => ⟨A, ha, fun _ hz i hi => (hz i hi).trans (hy i hi)⟩

local instance topGroup : IsTopologicalAddGroup G where
  continuous_neg := continuous_id
  continuous_add := by
    apply continuous_def.mpr
    intro U hU
    apply isOpen_prod_iff.mpr
    intro x y hxy
    obtain ⟨A, hA, h⟩ := hU (x + y) hxy
    refine ⟨ball x A, ball y A, ball_open x hA, ball_open y hA,
      center _ _, center _ _, ?_⟩
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    apply h
    intro i hi
    change i ∈ a ∆ b ↔ i ∈ x ∆ y
    simp only [Finset.mem_symmDiff, ha i hi, hb i hi]

local instance hausdorff : T2Space G where
  t2 := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ x ↔ i ∈ y) := by
      by_contra! he
      exact hxy (Finset.ext he)
    have hA := (Set.finite_singleton i).compl_mem_hyperfilter
    refine ⟨_, _, ball_open x hA, ball_open y hA, center _ _, center _ _, ?_⟩
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hi ((hx i (by simp)).symm.trans (hy i (by simp)))

/-- A pairing function partitions the possible cardinalities into infinite sets. -/
def color (x : G) : ℕ := (Nat.unpair x.card).1

theorem dense_color (k : ℕ) : Dense {x : G | color x = k} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  obtain ⟨A,hA,h⟩ := hU x hx
  have hinf : (A \ (x : Set ℕ)).Infinite := by
    intro hf
    exact hf.notMem_hyperfilter (inter_mem hA x.finite_toSet.compl_mem_hyperfilter)
  obtain ⟨t,ht,hc⟩ := hinf.exists_subset_card_eq (Nat.pair k x.card - x.card)
  have hd : Disjoint x t := Finset.disjoint_left.mpr fun _ hx' ht' => (ht ht').2 hx'
  refine ⟨x ∪ t, h ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_union]
    exact ⟨fun h' => h'.elim id (fun hit => (hi (ht hit).1).elim), Or.inl⟩
  · change (Nat.unpair (x ∪ t).card).1 = k
    rw [Finset.card_union_of_disjoint hd, hc, Nat.add_sub_of_le (Nat.right_le_pair k x.card),
      Nat.unpair_pair]

/-- The maximum, with value zero on the empty set. -/
def height (x : G) := x.sup id

lemma low_finite (b : ℕ) : {x : G | height x ≤ b}.Finite := by
  apply (Finset.range (b+1)).powerset.finite_toSet.subset
  intro x hx
  change height x ≤ b at hx
  apply Finset.mem_powerset.mpr
  intro i hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans hx))

/-- Pairwise disjoint families eventually avoid every finite set. -/
lemma escape {X : Type} (F : ℕ → Set X) (hd : Pairwise fun i j => Disjoint (F i) (F j))
    {s : Set X} (hs : s.Finite) : ∃ b : ℕ, ∀ n > b, ∀ x ∈ F n, x ∉ s := by
  have hfin : (⋃ x ∈ s, {i | x ∈ F i}).Finite := by
    apply hs.biUnion
    intro x _
    apply Set.Subsingleton.finite
    intro i hi j hj
    exact by_contra fun hij => Set.disjoint_left.mp (hd hij) hi hj
  obtain ⟨b, hb⟩ := hfin.bddAbove
  exact ⟨b, fun n hn x hx hxs =>
    (not_le_of_gt hn) (hb (Set.mem_iUnion₂.mpr ⟨x,hxs,hx⟩))⟩

/-- Thin the sequence until its sets of heights are pairwise disjoint. -/
lemma thin (F : ℕ → Set G) (hf : ∀ n, (F n).Finite)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Pairwise fun i j =>
      Disjoint (height '' F (f i)) (height '' F (f j)) := by
  let r := fun i j => i < j ∧ Disjoint (height '' F i) (height '' F j)
  have step : ∀ s : Finset ℕ, (∀ i ∈ s, True) → ∃ j, True ∧ ∀ i ∈ s, r i j := by
    intro s _
    obtain ⟨b,hb⟩ := (s.finite_toSet.biUnion
      (t := fun i => height '' F i) (fun i _ => (hf i).image height)).bddAbove
    obtain ⟨m,hm⟩ := escape F hd (low_finite b)
    refine ⟨m + s.sup id + 1, trivial, ?_⟩
    intro i hi
    have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
    refine ⟨by omega, Set.disjoint_left.mpr ?_⟩
    rintro _ ha ⟨x,hx,rfl⟩
    exact hm _ (by omega) x hx (hb (Set.mem_iUnion₂.mpr ⟨i,hi,ha⟩))
  obtain ⟨f, _, h⟩ := exists_seq_of_forall_finset_exists _ r step
  refine ⟨f, fun _ _ hij => (h _ _ hij).1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (h i j hlt).2
  · exact (h j i hgt).2.symm

theorem no_expansive (F : ℕ → Set G) : ¬ Expansive F := by
  rintro ⟨hf,hd,hit⟩
  obtain ⟨f,hf',hp⟩ := thin F hf hd
  obtain ⟨b,hb⟩ := escape F hd (Set.finite_singleton (∅ : G))
  have meet : ∀ A ∈ hyperfilter ℕ, ∃ m : ℕ, ∀ i ≥ m, ∃ a ∈ height '' F (f i), a ∈ A := by
    intro A hA
    obtain ⟨m,hm⟩ := hit _ (ball_open ∅ hA) ⟨_,center _ _⟩
    refine ⟨m+b+1, ?_⟩
    intro i hi
    have hi' : i ≤ f i := hf'.id_le i
    obtain ⟨x,hx,hball⟩ := hm (f i) (by omega)
    have hne : x.Nonempty := Finset.nonempty_iff_ne_empty.mpr (hb _ (by omega) x hx)
    have hmem : height x ∈ x := by
      obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_sup x hne id
      change x.sup id ∈ x
      rw [h]
      exact hj
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    exact by_contra fun hn => Finset.notMem_empty _ ((hball _ hn).mp hmem)
  let E := ⋃ k : ℕ, height '' F (f (2*k))
  rcases (hyperfilter ℕ).mem_or_compl_mem E with he | he
  · obtain ⟨m,hm⟩ := meet _ he
    obtain ⟨a,ha,ha'⟩ := hm (2*m+1) (by omega)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha'
    exact Set.disjoint_left.mp (hp (show 2*m+1 ≠ 2*k by omega)) ha hk
  · obtain ⟨m,hm⟩ := meet _ he
    obtain ⟨a,ha,ha'⟩ := hm (2*m) (by omega)
    exact ha' (Set.mem_iUnion.mpr ⟨m,ha⟩)

/-- The fibers of a function are disjoint and cover its domain. Each is dense. -/
theorem counterexample :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : TopologicalSpace X),
      Countable X ∧ Infinite X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧
      (∀ x : X, -x = x) ∧
      (∃ c : X → ℕ, ∀ k, Dense {x | c x = k}) ∧
      ¬ ∃ F : ℕ → Set X, Expansive F := by
  refine ⟨G, group, space, inferInstance, ?_, hausdorff, topGroup,
    fun _ => rfl, ⟨color,dense_color⟩, ?_⟩
  · exact Infinite.of_injective (fun i : ℕ => ({i} : G)) (fun i j h => by simpa using h)
  · exact fun ⟨F,hF⟩ => no_expansive F hF

/-- One group and partition witness a negative answer under both readings. -/
theorem problem_21_107_both :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : TopologicalSpace X),
      Countable X ∧ Infinite X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧
      (∀ x : X, -x = x) ∧
      (∃ D : ℕ → Set X, (∀ n, (D n).Nonempty ∧ Dense (D n)) ∧
         (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ n, D n) = Set.univ) ∧
      (¬ ∃ F : ℕ → Set X, Expansive F) ∧
      (¬ ∃ F : ℕ → Set X, PrintedExpansive F) := by
  obtain ⟨X, g, t, hc, hi, h₂, ht, hinv, ⟨c, hd⟩, hneg⟩ := counterexample
  letI := g
  letI := t
  letI := hi
  refine ⟨X, g, t, hc, hi, h₂, ht, hinv,
    ⟨fun n => {x | c x = n}, ?_, ?_, ?_⟩, hneg, ?_⟩
  · exact fun n => ⟨(hd n).nonempty, hd n⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => hij ((show c x = i from hx).symm.trans hy)
  · exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨c x, rfl⟩
  · rintro ⟨F, hF⟩
    exact hneg ⟨F, printed_implies_expansive hF⟩

/-- Explicitly exhibit all partition requirements as well as the failure of expansiveness. -/
theorem problem_21_107 :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : TopologicalSpace X),
      Countable X ∧ Infinite X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧
      (∃ D : ℕ → Set X, (∀ n, (D n).Nonempty ∧ Dense (D n)) ∧
         (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ n, D n) = Set.univ) ∧
      ¬ ∃ F : ℕ → Set X, Expansive F := by
  obtain ⟨X, g, t, hc, hi, h₂, ht, _, hD, hneg, _⟩ := problem_21_107_both
  exact ⟨X, g, t, hc, hi, h₂, ht, hD, hneg⟩

#print axioms printed_implies_expansive
#print axioms problem_21_107_both
#print axioms problem_21_107
end Kourovka21107

namespace Kourovka21107

/-- The two universal existence assertions, phrased for arbitrary topological
groups. A counterexample in the abelian subclass refutes both of them. -/
theorem negative_answer :
    (¬ ∀ (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X],
      Countable X →
      (∃ D : ℕ → Set X, (∀ n, (D n).Nonempty ∧ Dense (D n)) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ n, D n) = Set.univ) →
      ∃ F : ℕ → Set X, PrintedExpansive F) ∧
    (¬ ∀ (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X],
      Countable X →
      (∃ D : ℕ → Set X, (∀ n, (D n).Nonempty ∧ Dense (D n)) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ n, D n) = Set.univ) →
      ∃ F : ℕ → Set X, Expansive F) := by
  obtain ⟨X, g, t, hc, _, _, ht, _, hD, h₁, h₂⟩ := problem_21_107_both
  letI := g
  letI := t
  letI := ht
  exact ⟨fun h => h₂ (h (Multiplicative X) hc hD), fun h => h₁ (h (Multiplicative X) hc hD)⟩

#print axioms negative_answer
end Kourovka21107
