import Kourovka21107
import OrderFour

#print Kourovka21107.PrintedExpansive
#print Kourovka21107.Expansive
#check Kourovka21107.printed_implies_expansive
#check Kourovka21107.problem_21_107_both
#check Kourovka21107.problem_21_107
#print axioms Kourovka21107.printed_implies_expansive
#print axioms Kourovka21107.problem_21_107_both
#print axioms Kourovka21107.problem_21_107

/-- Check the imported statement with both predicates written out in full. -/
example :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : TopologicalSpace X),
      Countable X ∧ Infinite X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧
      (∀ x : X, -x = x) ∧
      (∃ D : ℕ → Set X, (∀ n, (D n).Nonempty ∧ Dense (D n)) ∧
         (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ n, D n) = Set.univ) ∧
      (¬ ∃ F : ℕ → Set X,
        (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        ∀ U : Set X, IsOpen U → U.Nonempty → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty) ∧
      (¬ ∃ F : ℕ → Set X,
        (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        ∀ U : Set X, IsOpen U → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty) :=
  Kourovka21107.problem_21_107_both

#check Kourovka21107.negative_answer
#print axioms Kourovka21107.negative_answer

open OrderFour
#print OrderFour.Grid
#print OrderFour.Lines
#print OrderFour.Poly
#print OrderFour.good
#print OrderFour.R
#print OrderFour.perm
#print OrderFour.maximum
#print OrderFour.cap
#print OrderFour.loss
#print OrderFour.mass
#check order_four_maximum
#check formula
#check stability
#check completion
#check attain
#print axioms order_four_maximum
#print axioms formula
#print axioms stability
#print axioms completion
#print axioms attain

#print OrderFour.Polystochastic
#print OrderFour.IsDiagonal
#print OrderFour.permanent
#check grid_bijective
#check coord_vary
#check poly_iff
#check perm_eq_permanent
#check taranenko_maximum
#check taranenko_stability
#print axioms grid_bijective
#print axioms coord_vary
#print axioms poly_iff
#print axioms perm_eq_permanent
#print axioms taranenko_maximum
#print axioms taranenko_stability

/- Restate the requested optimization without the internal predicates or normalization. -/
open scoped Classical in
example (d : ℕ) (hd : 3 ≤ d) :
    let feasible := fun a : Arr d =>
      (∀ x, 0 ≤ a x) ∧ ∀ (x : Grid d) (j : Fin d), ∑ u : Fin 4, a (vary x j u) = 1
    let value := fun a : Arr d =>
      ∑ s : Finset (Grid d) with
        s.card = 4 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ j : Fin d, coord x j ≠ coord y j,
          ∏ x ∈ s, a x
    let P := ((24:ℝ)^(d-1) + (2 + 3*(-1:ℝ)^d)*8^(d-1))/64
    (∀ a, feasible a → value a ≤ P) ∧ (∃ a, feasible a ∧ value a = P) ∧
    (∀ a, feasible a → value a = P → ∀ x, a x = 0 ∨ a x = 1) :=
  by
    intro feasible value P
    have heq : value = @permanent d := by
      funext a
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext s
      simp only [Finset.mem_filter, IsDiagonal]
    rw [heq]
    exact taranenko_maximum d hd
