import Blocks
import Counts
namespace ChainExample
noncomputable section
open Matrix
set_option autoImplicit false

lemma cross (a b c d : Bool) :
    (signI a * signI d - signI b * signI c)^2 = (4 : ℂ) * indicator a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [indicator, signI, Complex.I_mul_I]

def q (x : ℂ) : ℂ := x^4 - 4*x^2

-- A four-cycle in bipartite order (a,b,u,v). Nonzero off-diagonal
-- entries are i times the sign of the comparison of the two ranks.
def cycleBlock (x : ℂ) (f : Ranks 8) (a b u v : Fin 8) :=
  block x (signI (decide (f a < f u))) (signI (decide (f a < f v)))
          (signI (decide (f b < f u))) (signI (decide (f b < f v)))

theorem cycle_det (x : ℂ) (f : Ranks 8) (a b u v : Fin 8) :
    (cycleBlock x f a b u v).det = q x + 4 * J f a b u v := by
  unfold cycleBlock J q
  rw [block_det, sign_sq, sign_sq, sign_sq, sign_sq, cross]
  ring

def pencil (x : ℂ) (f : Ranks 8) :=
  Matrix.fromBlocks (cycleBlock x f 4 6 0 1) 0 0 (cycleBlock x f 5 7 2 3)

abbrev Extensions := {r : Ranks 8 // Allowed r}
local instance : Fintype Extensions := Fintype.ofEquiv Codes codeEquiv

def average (x : ℂ) : ℂ :=
  (∑ e : Extensions, (pencil x e.val).det) / (Fintype.card Extensions : ℂ)

theorem count : Fintype.card Extensions = 1680 := by
  rw [← Fintype.card_congr codeEquiv]
  simp

private theorem reduceSum {α : Type} [Fintype α] (j k : α → ℕ)
    (hh : (∑ u : α, (j u, k u, j u * k u)) = (672,672,272))
    (hc : Fintype.card α = 1680) (y : ℂ) :
    (∑ u : α, ((y + 4 * j u) * (y + 4 * k u))) / (1680 : ℂ) =
      (y + 8/5)^2 + 16/525 := by
  have h1 : (∑ u : α, j u) = 672 := by
    simpa only [Prod.fst_sum] using congrArg Prod.fst hh
  have h2 : (∑ u : α, k u) = 672 := by
    simpa only [Prod.snd_sum, Prod.fst_sum] using
      congrArg Prod.fst (congrArg Prod.snd hh)
  have h3 : (∑ u : α, j u * k u) = 272 := by
    simpa only [Prod.snd_sum] using congrArg Prod.snd (congrArg Prod.snd hh)
  have term (u : α) : (y + 4 * j u) * (y + 4 * k u) =
      y^2 + 4*y*j u + 4*y*k u + 16*(↑(j u * k u) : ℂ) := by
    rw [Nat.cast_mul]
    ring
  simp only [term, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, h1, h2, h3,
    Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  push_cast
  ring

lemma ranks_eq (u : Codes) : (codeEquiv u).val = ranks u := rfl

private lemma combine {ι : Type} [DecidableEq ι] [Fintype ι]
    (A B : Matrix ι ι ℂ) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)
    (hM : M = Matrix.fromBlocks A 0 0 B) (x y : ℂ)
    (ha : A.det = x) (hb : B.det = y) : x*y = M.det := by
  rw [hM, Matrix.det_fromBlocks_zero₂₁, ha, hb]

lemma pencil_det (x : ℂ) (f : Ranks 8) :
    (q x + 4 * J f 4 6 0 1) * (q x + 4 * J f 5 7 2 3) = (pencil x f).det :=
  combine (cycleBlock x f 4 6 0 1) (cycleBlock x f 5 7 2 3)
    (pencil x f) rfl _ _ (cycle_det x f 4 6 0 1) (cycle_det x f 5 7 2 3)

lemma per_term (x : ℂ) (u : Codes) :
    (q x + 4 * J₁ u) * (q x + 4 * J₂ u) = (pencil x (codeEquiv u).val).det := by
  unfold J₁ J₂
  rw [ranks_eq]
  exact pencil_det x (ranks u)
private theorem transfer {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (j k : α → ℕ) (t : α → ℕ × ℕ × ℕ) (y : ℂ) (d : β → ℂ)
    (hc : Fintype.card β = 1680)
    (ht : (∑ u : α, t u) = (672,672,272))
    (he : ∀ u, t u = (j u, k u, j u * k u))
    (hd : ∀ u, (y + 4 * j u) * (y + 4 * k u) = d (e u)) :
    (∑ v : β, d v) / (Fintype.card β : ℂ) = (y + 8/5)^2 + 16/525 := by
  have hα := (Fintype.card_congr e).trans hc
  simp_rw [he] at ht
  rw [hc, Nat.cast_ofNat, ← reduceSum j k ht hα y]
  exact congrArg (· / (1680 : ℂ)) (Fintype.sum_equiv e _ _ hd).symm

theorem formula (x : ℂ) :
    average x = (q x + 8/5)^2 + 16/525 :=
  transfer codeEquiv J₁ J₂ stats (q x) (fun e => (pencil x e.val).det)
    count tally (fun _ => rfl) (per_term x)

theorem no_real_zero (x : ℝ) : average (x : ℂ) ≠ 0 := by
  rw [formula, q]
  have h : (x^4 - 4*x^2 + 8/5)^2 + 16/525 ≠ 0 :=
    ne_of_gt (by positivity)
  simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_ofNat] using (Complex.ofReal_ne_zero.mpr h)

/-- A nonreal complex root and, more strongly, no real zero at all. -/
theorem counterexample :
    (∃ z : ℂ, average z = 0 ∧ ∀ x : ℝ, z ≠ (x : ℂ)) ∧
    (∀ x : ℝ, average (x : ℂ) ≠ 0) := by
  refine ⟨?_, no_real_zero⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-16/525 : ℂ) zero_lt_two
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (r + 12/5) zero_lt_two
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t + 2) zero_lt_two
  have hq : q z + 8/5 = r := by
    unfold q
    linear_combination (z^2 + t - 2)*hz + ht
  have hz' : average z = 0 := by rw [formula, hq, hr]; ring
  refine ⟨z, hz', fun x he => no_real_zero x ?_⟩
  rwa [← he]
end
end ChainExample
