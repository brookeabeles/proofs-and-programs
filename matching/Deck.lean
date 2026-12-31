import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order

/-!
# Recovering weighted subset sums from one-vertex deletions

`D` is any rational weight on the subsets of a finite vertex set. For the graph
application, it is the averaged principal determinant on even subsets and zero
on odd subsets. This file proves the counting and reconstruction implications.
The connection to a specific graph polynomial and the graph-theoretic hypotheses
of `Witnesses` must be established separately.
-/

namespace Deck

open Finset

variable {V W : Type*}

/-- Coefficient of x^(|S|-k) s^k, extended by zero for k above |S|. -/
def c (D : Finset V → ℚ) (S : Finset V) (k : ℕ) : ℚ :=
  ∑ T ∈ S.powersetCard k, D T

@[simp]
theorem c_top (D : Finset V → ℚ) (S : Finset V) : c D S S.card = D S := by
  simp [c, powersetCard_self]

theorem c_above (D : Finset V → ℚ) (S : Finset V) {k : ℕ} (hk : S.card < k) :
    c D S k = 0 := by
  simp [c, powersetCard_eq_empty.mpr hk]

variable [DecidableEq V] [DecidableEq W]

/-- Each k-subset occurs on precisely |S|-k one-vertex deletions. -/
theorem count_cards (D : Finset V → ℚ) (S : Finset V) (k : ℕ) :
    (∑ v ∈ S, c D (S.erase v) k) = ((S.card - k : ℕ) : ℚ) * c D S k := by
  have erase_filter (v : V) :
      (S.erase v).powersetCard k = (S.powersetCard k).filter (fun T => v ∉ T) := by
    ext T
    simp only [mem_powersetCard, subset_erase, mem_filter]
    tauto
  unfold c
  simp_rw [erase_filter, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, hcard]

/-- Near-top coefficients on a nonempty set can be written as a deletion sum. -/
theorem c_pred (D : Finset V → ℚ) (S : Finset V) (hS : 0 < S.card) :
    c D S (S.card - 1) = ∑ v ∈ S, D (S.erase v) := by
  have h := count_cards D S (S.card - 1)
  have he : S.card - (S.card - 1) = 1 := by omega
  rw [he, Nat.cast_one, one_mul] at h
  rw [← h]
  refine sum_congr rfl ?_
  intro v hv
  rw [← card_erase_of_mem hv, c_top]

variable [Fintype V] [Fintype W]

/-- The input is an unlabelled multiset of coefficient functions, with duplicates. -/
def deck (D : Finset V → ℚ) : Multiset (ℕ → ℚ) :=
  (univ : Finset V).val.map (fun v => c D (univ.erase v))

@[simp]
theorem size (D : Finset V → ℚ) : (deck D).card = Fintype.card V := by
  simp [deck]

theorem read_sum (D : Finset V → ℚ) (k : ℕ) :
    ((deck D).map (fun a => a k)).sum =
      ((Fintype.card V - k : ℕ) : ℚ) * c D univ k := by
  rw [← card_univ, ← count_cards]
  unfold deck
  rw [Multiset.map_map]
  rfl

/-- The full weight is the minimum coefficient with index |V|-2 in the deck. -/
def Minimum (D : Finset V → ℚ) : Prop :=
  IsLeast {z : ℚ | ∃ a ∈ deck D, a (Fintype.card V - 2) = z} (D univ)

theorem top_eq {D : Finset V → ℚ} {E : Finset W → ℚ}
    (h : deck D = deck E) (hd : Minimum D) (he : Minimum E) :
    D univ = E univ := by
  have hn : Fintype.card V = Fintype.card W := by
    simpa using congrArg Multiset.card h
  unfold Minimum at hd he
  rw [hn, h] at hd
  exact hd.unique he

/-- The deck determines all coefficients as soon as the top weight is either
known to agree or given by the minimum rule on both inputs. -/
theorem reconstruct {D : Finset V → ℚ} {E : Finset W → ℚ}
    (h : deck D = deck E)
    (ht : D univ = E univ ∨ (Minimum D ∧ Minimum E)) :
    c D univ = c E univ := by
  have hn : Fintype.card V = Fintype.card W := by
    simpa using congrArg Multiset.card h
  funext k
  rcases lt_trichotomy k (Fintype.card V) with hlt | heq | hgt
  · have hc := read_sum D k
    rw [h, read_sum, ← hn] at hc
    exact mul_left_cancel₀ (by exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)) hc.symm
  · have hh := ht.elim id (fun a => top_eq h a.1 a.2)
    rw [heq, ← card_univ, c_top, card_univ, hn, ← card_univ, c_top]
    exact hh
  · rw [c_above, c_above] <;> simpa [← hn] using hgt

/-- The weight after deleting two vertices. Only distinct vertices are used. -/
def pairWeight (D : Finset V → ℚ) (v w : V) : ℚ :=
  D ((univ.erase v).erase w)

/-- Numerical conditions on the graph-dependent terms, stated as hypotheses.
The last alternative models a cycle of even length g. One may take A to be
the g/2 opposite-parity vertices, r the product from the remaining components
and p the cycle weight. The proof only needs p ≤ |A| and r nonnegative. -/
structure Witnesses (D : Finset V → ℚ) : Prop where
  size_ge : 2 ≤ Fintype.card V
  nonneg : ∀ v w, w ≠ v → 0 ≤ pairWeight D v w
  leaf : ∃ v w, w ≠ v ∧ pairWeight D v w = D univ ∧
    ∀ u, u ≠ v → u ≠ w → pairWeight D v u = 0
  lower : ∀ v, (∃ w, w ≠ v ∧ pairWeight D v w = D univ) ∨
    ∃ (A : Finset V) (p r : ℚ), v ∉ A ∧ 0 ≤ p ∧ p ≤ (A.card : ℚ) ∧
      0 ≤ r ∧ D univ = p * r ∧ ∀ w ∈ A, pairWeight D v w = r

theorem near_top (D : Finset V → ℚ) (n : 2 ≤ Fintype.card V) (v : V) :
    c D (univ.erase v) (Fintype.card V - 2) =
      ∑ w ∈ univ.erase v, pairWeight D v w := by
  have hv : (univ.erase v).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  have he : Fintype.card V - 2 = (univ.erase v).card - 1 := by omega
  rw [he, c_pred D _ (by omega)]
  rfl

theorem Witnesses.lower_bound {D : Finset V → ℚ} (h : Witnesses D) (v : V) :
    D univ ≤ c D (univ.erase v) (Fintype.card V - 2) := by
  rw [near_top D h.size_ge]
  have hp (w : V) (hw : w ∈ univ.erase v) : 0 ≤ pairWeight D v w :=
    h.nonneg v w (mem_erase.mp hw).1
  rcases h.lower v with ⟨w, hne, he⟩ | ⟨A, p, r, hA, _, hcard, hr, he, hval⟩
  · rw [← he]
    exact single_le_sum hp (by simp [hne])
  · calc
      D univ = p * r := he
      _ ≤ (A.card : ℚ) * r := mul_le_mul_of_nonneg_right hcard hr
      _ = ∑ _w ∈ A, r := by rw [sum_const, nsmul_eq_mul]
      _ = ∑ w ∈ A, pairWeight D v w :=
        sum_congr rfl (fun w hw => (hval w hw).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (subset_erase.mpr ⟨subset_univ A, hA⟩) (fun w hw _ => hp w hw)

theorem Witnesses.minimum {D : Finset V → ℚ} (h : Witnesses D) : Minimum D := by
  constructor
  · obtain ⟨v, w, hne, hw, hz⟩ := h.leaf
    refine ⟨c D (univ.erase v), Multiset.mem_map.mpr ⟨v, mem_univ v, rfl⟩, ?_⟩
    rw [near_top D h.size_ge, sum_eq_single_of_mem w (by simp [hne]), hw]
    exact fun u hu hne' => hz u (mem_erase.mp hu).1 hne'
  · rintro z ⟨a, ha, rfl⟩
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact h.lower_bound v

theorem reconstruct_of_witnesses {D : Finset V → ℚ} {E : Finset W → ℚ}
    (h : deck D = deck E) (hd : Witnesses D) (he : Witnesses E) :
    c D univ = c E univ :=
  reconstruct h (.inr ⟨hd.minimum, he.minimum⟩)

end Deck
