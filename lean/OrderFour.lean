import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-! Four-symbol grids, polystochastic arrays and two finite kernels. -/
namespace OrderFour
abbrev D := Fin 4
def Grid : ℕ → Type
  | 0 => Unit
  | d+1 => D × Grid d

instance gridFT : (d : ℕ) → Fintype (Grid d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := gridFT d; inferInstanceAs (Fintype (D × Grid d))

variable {d : ℕ}
abbrev Arr (d : ℕ) := Grid d → ℝ
def sl (a : Arr (d+1)) (i : D) : Arr d := fun y => a (i,y)
lemma splitSum (f : Arr (d+1)) :
    ∑ x, f x = ∑ i : D, ∑ y : Grid d, f (i,y) :=
  Fintype.sum_prod_type (f : D × Grid d → ℝ)
lemma singleSum (f : Arr 0) : ∑ x, f x = f () := by
  change ∑ x : Unit, (f : Unit → ℝ) x = _
  simp

def Lines (t : ℝ) : ∀ {d : ℕ}, Arr d → Prop
  | 0, _ => True
  | d+1, a => (∀ y : Grid d, ∑ i : D, a (i,y) = t) ∧ ∀ i, Lines t (sl a i)
structure Poly (a : Arr d) : Prop where
  entries : ∀ x, 0 ≤ a x ∧ a x ≤ 1
  lines : Lines 1 a

def s (i j : D) : ℝ := if i = j then 1 else -1
def t (i j k : D) : ℝ := if i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0
def S : ∀ {d}, Grid d → Grid d → ℝ
  | 0, _, _ => 1
  | _+1, (i,x), (j,y) => s i j * S x y
def T : ∀ {d}, Grid d → Grid d → Grid d → ℝ
  | 0, _, _, _ => 1
  | _+1, (i,x), (j,y), (k,z) => t i j k * T x y z
def K (a : Arr d) : Arr d := fun x => ∑ y, S x y * a y
def Q (a b : Arr d) : Arr d := fun x => ∑ y, ∑ z, T x y z * (a y * b z)
def one (d : ℕ) : Arr d := fun _ => 1

lemma s_eval (i : D) (u : D → ℝ) : ∑ j, s i j * u j = 2*u i - ∑ j, u j := by
  fin_cases i <;> simp [Fin.sum_univ_four, s] <;> ring

lemma t_eval (i : D) (u v : D → ℝ) :
    ∑ j, ∑ k, t i j k * (u j * v k) =
    ((∑ j, u j)-u i)*((∑ k, v k)-v i) - (∑ j, u j * v j) + u i * v i := by
  fin_cases i <;> simp [Fin.sum_univ_four, t] <;> ring

lemma K_step (a : Arr (d+1)) (i : D) (x : Grid d) :
    K a (i,x) = ∑ j, s i j * K (sl a j) x := by
  unfold K
  rw [splitSum]
  simp only [S, sl, Finset.mul_sum, mul_assoc]

lemma Q_step (a b : Arr (d+1)) (i : D) (x : Grid d) :
    Q a b (i,x) = ∑ j, ∑ k, t i j k * Q (sl a j) (sl b k) x := by
  unfold Q
  rw [splitSum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [splitSum (d := d), T, sl, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end OrderFour

/-! Weighted pairs that avoid a fixed cell. -/
namespace OrderFour
variable {d : ℕ}
lemma t_zero (i : D) {u v : D → ℝ} (hu : ∑ j, u j = 0) (hv : ∑ j, v j = 0) :
    ∑ j, ∑ k, t i j k * (u j * v k) = ∑ j, s i j * (u j * v j) := by
  rw [t_eval, s_eval i (fun j => u j * v j), hu,hv]
  ring
lemma t_half (i : D) {u : D → ℝ} (hu : ∑ j, u j = 0) :
    ∑ j, ∑ k, t i j k * u j = -2*u i := by
  have h := t_eval i u (fun _ => 1)
  simp only [mul_one, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at h
  rw [h]
  ring
lemma t_all (i : D) : ∑ j, ∑ k, t i j k = 6 := by
  have h := t_eval i (fun _ => 1) (fun _ => 1)
  norm_num [Fin.sum_univ_four] at h ⊢
  exact h
lemma kconst (r : ℝ) (x : Grid d) : K (fun _ => r) x = (-2)^d * r := by
  induction d with
  | zero => unfold K; rw [singleSum]; simp [S]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    rw [K_step]
    change ∑ j, s i j * K (fun _ => r) x = _
    rw [ih, s_eval i (fun _ => (-2)^d*r),pow_succ]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
lemma kcenter {a : Arr d} (ha : Lines 0 a) (x : Grid d) : K a x = 2^d * a x := by
  induction d with
  | zero => have hx : x = () := Subsingleton.elim (α := Unit) x (); subst x; simp [K,singleSum,S]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    rw [Lines] at ha
    rw [K_step, pow_succ]
    simp_rw [fun j => ih (ha.2 j) x]
    simp only [sl, show ∀ p q : ℝ, p*(2^d*q) = 2^d*(p*q) from fun p q => mul_left_comm _ _ _, ← Finset.mul_sum]
    rw [s_eval i (fun j => a (j,x)), ha.1 x]
    ring
lemma qconst (x : Grid d) : Q (one d) (one d) x = 6^d := by
  induction d with
  | zero => unfold Q; simp only [singleSum, T, one, one_mul, pow_zero]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    rw [Q_step]
    change ∑ j, ∑ k, t i j k * Q (one d) (one d) x = _
    simp_rw [ih, ← Finset.sum_mul, t_all,pow_succ]
    ring
lemma qhalf {a : Arr d} (ha : Lines 0 a) (x : Grid d) : Q a (one d) x = (-2)^d * a x := by
  induction d with
  | zero => have hx : x = () := Subsingleton.elim (α := Unit) x (); subst x; simp only [Q,singleSum,T,one,one_mul,mul_one,pow_zero]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    rw [Lines] at ha
    rw [Q_step]
    change ∑ j, ∑ k, t i j k * Q (sl a j) (one d) x = _
    simp_rw [fun j => ih (ha.2 j) x]
    simp only [sl, show ∀ p q : ℝ, p*((-2)^d*q) = (-2)^d*(p*q) from fun p q => mul_left_comm _ _ _, ← Finset.mul_sum]
    rw [t_half i (ha.1 x), pow_succ]
    ring
lemma qcenter {a b : Arr d} (ha : Lines 0 a) (hb : Lines 0 b) (x : Grid d) :
    Q a b x = K (fun y => a y * b y) x := by
  induction d with
  | zero => simp [Q, K, singleSum, T, S]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    rw [Lines] at ha hb
    rw [Q_step, K_step]
    simp_rw [fun j k => ih (ha.2 j) (hb.2 k) x]
    simp only [K, sl, Finset.mul_sum]
    conv_lhs =>
      enter [2,j]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := D)) (t := Finset.univ (α := Grid d))]
    apply Finset.sum_congr rfl
    intro y _
    simp only [show ∀ p q : ℝ, p*(S x y*q) = S x y*(p*q) from fun p q => mul_left_comm _ _ _, ← Finset.mul_sum]
    rw [t_zero i (ha.1 y) (hb.1 y)]

end OrderFour

/-! An entrywise completion count with the exact fractional correction. -/
namespace OrderFour
noncomputable section
variable {d : ℕ}
def cent (a : Arr d) : Arr d := fun x => a x - 1/4
def err (a : Arr d) : Arr d := fun x => a x * (1 - a x)
def cap (d : ℕ) : ℝ := (6^d + 6*2^d + 9*(-2)^d)/16
def slope (d : ℕ) : ℝ := (2^d + (-2)^d)/2

lemma cen_lines {a : Arr d} (ha : Lines 1 a) : Lines 0 (cent a) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [Lines] at ha ⊢
    refine ⟨?_, fun i => ih (ha.2 i)⟩
    intro y
    simp only [cent, Finset.sum_sub_distrib, ha.1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num

lemma t_swap (x y z : Grid d) : T x y z = T x z y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    obtain ⟨k,z⟩ := (z : D × Grid d)
    have h : t i j k = t i k j := by
      simp only [t, ne_eq, eq_comm (a := j) (b := k)]
      congr 1
      apply propext; tauto
    rw [T,T,h,ih x y z]

lemma q_swap (a b : Arr d) (x : Grid d) : Q a b x = Q b a x := by
  unfold Q
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  rw [t_swap x y z, mul_comm (a y)]

lemma q_expand (a : Arr d) (x : Grid d) :
    Q a a x = Q (one d) (one d) x / 16 + Q (cent a) (one d) x / 4 +
      Q (one d) (cent a) x / 4 + Q (cent a) (cent a) x := by
  simp only [Q, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  simp only [one, cent]
  ring

lemma k_expand (a : Arr d) (x : Grid d) :
    K (fun y => cent a y * cent a y) x =
    K (fun _ => 3/16) x + K (cent a) x / 2 - K (err a) x := by
  simp only [K, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [cent, err]
  ring

theorem completion {a : Arr d} (ha : Lines 1 a) (x : Grid d) :
    Q a a x = cap d - slope d * (1 - a x) - K (err a) x := by
  have h := cen_lines ha
  rw [q_expand, qconst, q_swap (one d), qhalf h, qcenter h h, k_expand, kconst, kcenter h]
  unfold cap slope cent
  ring

lemma k_poly {a : Arr d} (ha : Lines 1 a) (x : Grid d) :
    K a x = 2^d * (a x - 1/4) + (-2)^d / 4 := by
  have h : K a x = K (cent a) x + K (fun _ => 1/4) x := by
    simp only [K, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold cent
    ring
  rw [h, kcenter (cen_lines ha), kconst]
  unfold cent
  ring

lemma S_symm (x y : Grid d) : S x y = S y x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    rw [S, S, ih x y]
    simp only [s,eq_comm (a := i) (b := j)]

lemma S_sign (x y : Grid d) : S x y = 1 ∨ S x y = -1 := by
  induction d with
  | zero => exact Or.inl rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    rw [S]
    rcases ih x y with h|h <;> by_cases e : i=j <;> simp [h,s,e]

lemma k_swap (a b : Arr d) :
    ∑ x, a x * K b x = ∑ y, b y * K a y := by
  simp only [K, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [S_symm x y]
  ring

end
end OrderFour

/-! A quantitative upper bound for the weighted completion sum. -/
namespace OrderFour
noncomputable section
variable {d : ℕ}
def mass (d : ℕ) : ℝ := 4^d / 4
def loss (d : ℕ) : ℝ := (mass d + 2^d/2)/2
def sqA (a : Arr d) : Arr d := fun x => a x ^ 2
def weighted (a : Arr d) : ℝ := ∑ x, a x ^ 2 * Q a a x

lemma cnt (d : ℕ) : ∑ _x : Grid d, (1:ℝ) = 4^d := by
  induction d with
  | zero => rw [singleSum, pow_zero]
  | succ d ih =>
    rw [splitSum, pow_succ]
    simp only [ih, Fin.sum_univ_four]
    ring
lemma total {a : Arr d} (h : 1 ≤ d) (ha : Lines 1 a) : ∑ x, a x = mass d := by
  cases d with
  | zero => omega
  | succ d =>
    rw [Lines] at ha
    rw [splitSum,Finset.sum_comm]
    simp_rw [ha.1]
    rw [cnt, mass,pow_succ]
    ring

lemma power_lower (d : ℕ) : -(2:ℝ)^d ≤ (-2:ℝ)^d := by
  have h := neg_abs_le ((-2:ℝ)^d)
  rwa [abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at h

lemma margin {d : ℕ} (hd : 3 ≤ d) : loss d < cap d := by
  have hp : 7*(2:ℝ)^d + 2*4^d < 6^d := by
    induction d,hd using Nat.le_induction with
    | base => norm_num
    | succ d _ ih =>
      rw [pow_succ,pow_succ,pow_succ]
      linarith [show (0:ℝ) < 2^d by positivity,show (0:ℝ)<4^d by positivity]
  unfold loss mass cap
  linarith [power_lower d]

lemma signed_lower {a : Arr d} (hd : 1 ≤ d) (ha : Poly a) (x : Grid d) :
    -(loss d) ≤ K (sqA a) x := by
  have h : K a x - ∑ y, a y ≤ 2 * K (sqA a) x := by
    simp only [K, sqA, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rcases S_sign x y with e|e <;> rw [e]
    · nlinarith [sq_nonneg (a y)]
    · nlinarith [mul_nonneg (ha.entries y).1 (sub_nonneg.mpr (ha.entries y).2)]
  rw [k_poly ha.lines, total hd ha.lines] at h
  unfold loss
  linarith [power_lower d, mul_nonneg (show 0 ≤ (2:ℝ)^d by positivity) (ha.entries x).1]

lemma err_pos {a : Arr d} (ha : Poly a) (x : Grid d) : 0 ≤ err a x :=
  mul_nonneg (ha.entries x).1 (sub_nonneg.mpr (ha.entries x).2)

theorem weighted_identity {a : Arr d} (hd : 1 ≤ d) (ha : Poly a) :
    weighted a = cap d * mass d -
      ∑ x, err a x * (cap d + slope d * a x + K (sqA a) x) := by
  have h : weighted a =
      ∑ x, (cap d * a x - err a x * (cap d + slope d * a x)
                - sqA a x * K (err a) x) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [completion ha.lines]
    unfold sqA err
    ring
  rw [h, Finset.sum_sub_distrib, k_swap, Finset.sum_sub_distrib, ← Finset.mul_sum,
      total hd ha.lines, sub_sub, ← Finset.sum_add_distrib]
  simp only [mul_add,add_assoc]

theorem weighted_bound {a : Arr d} (hd : 1 ≤ d) (ha : Poly a) :
    weighted a ≤ cap d * mass d - (cap d - loss d) * ∑ x, err a x := by
  rw [weighted_identity hd ha, Finset.mul_sum]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro x _
  rw [mul_comm (cap d - loss d)]
  apply mul_le_mul_of_nonneg_left _ (err_pos ha x)
  have hs : 0 ≤ slope d := by unfold slope; linarith [power_lower d]
  linarith [signed_lower hd ha x, mul_nonneg hs (ha.entries x).1]

end
end OrderFour

/-! Ordered diagonals and their projection to triples. -/
namespace OrderFour
noncomputable section
variable {d : ℕ}

def good (i j k l : D) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l
instance (i j k l : D) : Decidable (good i j k l) := by unfold good; infer_instance
def r (i j k l : D) : ℝ := if good i j k l then 1 else 0
def R : ∀ {d}, Grid d → Grid d → Grid d → Grid d → ℝ
  | 0, _, _, _, _ => 1
  | _+1, (i,x), (j,y), (k,z), (l,w) => r i j k l * R x y z w

/-- Each unordered diagonal occurs in 24 orders. -/
def perm (a : Arr d) : ℝ :=
  (∑ y, ∑ z, ∑ x, ∑ w, R x y z w * (a y * a z) * (a x * a w)) / 24

lemma r_sum (i j k : D) : ∑ l, r i j k l = t i j k := by
  have h : ∀ i j k : D, (∑ l : D, if good i j k l then (1:ℕ) else 0) =
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then 1 else 0) := by decide
  have b := congrArg (fun a : ℕ => (a : ℝ)) (h i j k)
  simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, r,t] using b

lemma R_sum (x y z : Grid d) : ∑ w, R x y z w = T x y z := by
  induction d with
  | zero => rw [singleSum]; rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    obtain ⟨k,z⟩ := (z : D × Grid d)
    rw [splitSum]
    simp only [R, T, ← Finset.mul_sum, ih, ← Finset.sum_mul, r_sum]

lemma R_swap (x y z w : Grid d) : R x y z w = R w y z x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    obtain ⟨k,z⟩ := (z : D × Grid d)
    obtain ⟨l,w⟩ := (w : D × Grid d)
    have e : ∀ i j k l, good i j k l ↔ good l j k i := by decide
    rw [R,R,ih x y z w]
    unfold r
    simp only [e i j k l]

lemma R_nn (x y z w : Grid d) : 0 ≤ R x y z w := by
  induction d with
  | zero => exact zero_le_one
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    obtain ⟨k,z⟩ := (z : D × Grid d)
    obtain ⟨l,w⟩ := (w : D × Grid d)
    rw [R]
    apply mul_nonneg _ (ih _ _ _ _)
    unfold r; split <;> norm_num

lemma weighted_four (a : Arr d) :
    weighted a = ∑ y, ∑ z, ∑ x, ∑ w, R x y z w * (a y * a z) * a x ^ 2 := by
  simp only [← Finset.sum_mul, R_sum]
  unfold weighted Q
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

lemma weighted_four' (a : Arr d) :
    weighted a = ∑ y, ∑ z, ∑ x, ∑ w, R x y z w * (a y * a z) * a w ^ 2 := by
  rw [weighted_four]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => by rw [R_swap w y z x]

theorem diag_bound {a : Arr d} (ha : Poly a) :
    24 * perm a ≤ weighted a := by
  suffices h : 2 * (24 * perm a) ≤ weighted a + weighted a by linarith
  unfold perm
  rw [mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0)]
  conv_rhs =>
    lhs; rw [weighted_four]
  rw [weighted_four']
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun w _ => ?_
  have h := mul_nonneg (R_nn x y z w) (mul_nonneg (ha.entries y).1 (ha.entries z).1)
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a x - a w)]) h

end
end OrderFour

/-! The sharp upper bound, strict fractional penalty and attaining example. -/
namespace OrderFour
noncomputable section
variable {d : ℕ}

def op (i j : D) : D := ⟨(i.val ^^^ j.val) % 4, Nat.mod_lt _ (by decide)⟩
def parity : ∀ {d}, Grid d → D
  | 0, _ => 0
  | _+1, (i,x) => op i (parity x)
/-- Indicator of the level set of a two-bit XOR sum. -/
def V (d : ℕ) (c : D) : Arr d := fun x => if parity x = c then 1 else 0

lemma vlines (d : ℕ) (c : D) : Lines 1 (V d c) := by
  have h₁ : ∀ i j k, op i j = k ↔ i = op j k := by decide
  have h₂ : ∀ i j k, op i j = k ↔ j = op i k := by decide
  induction d generalizing c with
  | zero => trivial
  | succ d ih =>
    rw [Lines]
    constructor
    · intro y
      simp only [V,parity,h₁]
      simp
    · intro i
      have e : sl (V (d+1) c) i = V d (op i c) := by
        ext x
        simp only [sl,V,parity,h₂]
      rw [e]
      exact ih _

theorem vpoly (d : ℕ) (c : D) : Poly (V d c) where
  lines := vlines _ _
  entries := by intro x; unfold V; split <;> norm_num

lemma vparity (x y z w : Grid d) (h : R x y z w ≠ 0) :
    op (parity x) (parity y) = op (parity z) (parity w) := by
  have h₁ : ∀ i j k l, good i j k l → op i j = op k l := by decide
  have h₂ : ∀ i j k l, op (op i j) (op k l) = op (op i k) (op j l) := by decide
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨j,y⟩ := (y : D × Grid d)
    obtain ⟨k,z⟩ := (z : D × Grid d)
    obtain ⟨l,w⟩ := (w : D × Grid d)
    rw [R] at h
    have hg : good i j k l := by
      by_contra he
      simp [r,he] at h
    simp only [parity]
    rw [h₂ i _ j _, h₂ k _ l _, h₁ i j k l hg, ih x y z w (right_ne_zero_of_mul h)]

lemma vdiag (d : ℕ) : 24 * perm (V d 0) = weighted (V d 0) := by
  unfold perm
  rw [mul_div_cancel₀ _ (by norm_num : (24:ℝ) ≠ 0), weighted_four]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  by_cases h : R x y z w = 0
  · simp [h]
  by_cases hy : parity y = 0
  · by_cases hz : parity z = 0
    · have p := vparity x y z w h
      have a : ∀ i, op i 0 = i := by decide
      have b : ∀ i, op 0 i = i := by decide
      rw [hy,hz,a,b] at p
      simp only [V, p, pow_two]
    · simp [V,hz]
  · simp [V,hy]

def maximum (d : ℕ) : ℝ := cap d * mass d / 24

theorem stability (hd : 3 ≤ d) {a : Arr d} (ha : Poly a) :
    24 * (maximum d - perm a) ≥ (cap d - loss d) * ∑ x, err a x := by
  unfold maximum
  linarith [diag_bound ha,weighted_bound (show 1 ≤ d by omega) ha]

theorem upper (hd : 3 ≤ d) {a : Arr d} (ha : Poly a) : perm a ≤ maximum d := by
  have h := mul_nonneg (sub_nonneg.mpr (margin hd).le)
    (Finset.sum_nonneg (s := Finset.univ) (fun x _ => err_pos ha x))
  linarith [stability hd ha]

theorem binary (hd : 3 ≤ d) {a : Arr d} (ha : Poly a) (h : perm a = maximum d) :
    ∀ x, a x = 0 ∨ a x = 1 := by
  intro x
  by_contra he
  push Not at he
  have hp : 0 < err a x :=
    mul_pos (lt_of_le_of_ne (ha.entries x).1 (Ne.symm he.1))
      (sub_pos.mpr (lt_of_le_of_ne (ha.entries x).2 he.2))
  have hs : err a x ≤ ∑ y, err a y :=
    Finset.single_le_sum (f := err a) (fun y _ => err_pos ha y) (Finset.mem_univ x)
  linarith [mul_pos (sub_pos.mpr (margin hd)) (hp.trans_le hs),stability hd ha]

theorem attain (hd : 3 ≤ d) : perm (V d 0) = maximum d := by
  have h := vdiag d
  have hz (x : Grid d) : err (V d 0) x = 0 := by
    unfold err V
    split <;> norm_num
  rw [weighted_identity (by omega) (vpoly _ _)] at h
  simp only [hz,zero_mul,Finset.sum_const_zero,sub_zero] at h
  unfold maximum
  linarith

/-- Both the universal estimate and the existence of an attaining array. -/
theorem order_four_maximum (d : ℕ) (hd : 3 ≤ d) :
    (∀ a : Arr d, Poly a → perm a ≤ maximum d) ∧
    (∃ a : Arr d, Poly a ∧ perm a = maximum d) ∧
    (∀ a : Arr d, Poly a → perm a = maximum d → ∀ x, a x = 0 ∨ a x = 1) :=
  ⟨fun _ ha => upper hd ha, ⟨V d 0,vpoly _ _,attain hd⟩, fun _ ha => binary hd ha⟩

/-- Closed form for the maximum at dimension n + 1 (the bound applies for n ≥ 2). -/
theorem formula (n : ℕ) : maximum (n+1) =
    ((24:ℝ)^n + (2 + 3*(-1:ℝ)^(n+1))*8^n)/64 := by
  unfold maximum mass cap
  simp only [pow_succ, show (24:ℝ) = 6*4 by norm_num, show (8:ℝ) = 2*4 by norm_num,
    show (-2:ℝ) = (-1)*2 by norm_num, mul_pow]
  ring


end
end OrderFour

/-! ## The definitions in A. A. Taranenko, arXiv:2612.38702, pp. 1 and 3

Coordinates and symbols are numbered from zero. A line varies just one coordinate.
A diagonal is an unordered four-element set, and each pair of its distinct
members differs in every coordinate. The proofs below identify this permanent
with the ordered sum used above. -/
namespace OrderFour
noncomputable section
open scoped Classical
variable {d : ℕ}

def coord : ∀ {d}, Grid d → Fin d → D
  | 0, _, j => Fin.elim0 j
  | _+1, (i,x), j => Fin.cases i (coord x) j

def vary : ∀ {d}, Grid d → Fin d → D → Grid d
  | 0, _, j, _ => Fin.elim0 j
  | _+1, (i,x), j, u => Fin.cases (u,x) (fun k => (i, vary x k u)) j

theorem coord_vary (x : Grid d) (j k : Fin d) (u : D) :
    coord (vary x j u) k = if k = j then u else coord x k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    cases j using Fin.cases <;> cases k using Fin.cases <;>
      simp [coord, vary, ih, Ne.symm (Fin.succ_ne_zero _)]

def Polystochastic (a : Arr d) : Prop :=
  (∀ x, 0 ≤ a x) ∧ ∀ (x : Grid d) (j : Fin d), ∑ u : D, a (vary x j u) = 1

lemma lines_iff (a : Arr d) : Lines 1 a ↔
    ∀ (x : Grid d) (j : Fin d), ∑ u : D, a (vary x j u) = 1 := by
  induction d with
  | zero => exact ⟨fun _ _ j => Fin.elim0 j, fun _ => trivial⟩
  | succ d ih =>
    rw [Lines]
    constructor
    · rintro ⟨h,t⟩ x j
      obtain ⟨i,x⟩ := (x : D × Grid d)
      cases j using Fin.cases with
      | zero => simpa only [vary, Fin.cases_zero] using h x
      | succ j => simpa only [vary, Fin.cases_succ, sl] using (ih _).mp (t i) x j
    · intro h
      constructor
      · intro x
        simpa only [vary, Fin.cases_zero] using h (0,x) 0
      · intro i
        apply (ih _).mpr
        intro x j
        simpa only [vary, Fin.cases_succ, sl] using h (i,x) j.succ

theorem poly_iff (hd : 0 < d) (a : Arr d) : Poly a ↔ Polystochastic a := by
  constructor
  · exact fun h => ⟨fun x => (h.entries x).1, (lines_iff _).mp h.lines⟩
  rintro ⟨h,t⟩
  have hl := (lines_iff a).mpr t
  refine ⟨fun x => ⟨h x, ?_⟩, hl⟩
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨i,y⟩ := (x : D × Grid d)
    rw [Lines] at hl
    exact (Finset.single_le_sum (f := fun j : D => a (j,y))
      (fun j _ => h (j,y)) (Finset.mem_univ i)).trans_eq (hl.1 y)

def IsDiagonal (s : Finset (Grid d)) : Prop :=
  s.card = 4 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ j : Fin d, coord x j ≠ coord y j

def permanent (a : Arr d) : ℝ :=
  ∑ s : Finset (Grid d) with IsDiagonal s, ∏ x ∈ s, a x

private def cells (f : D → Grid d) : Finset (Grid d) := Finset.univ.image f

private lemma inj_cells {f : D → Grid d} (h : (cells f).card = 4) :
    Function.Injective f := by
  have hi : Set.InjOn f ↑(Finset.univ : Finset D) :=
    Finset.card_image_iff.mp (by simpa [D, cells] using h)
  exact fun _ _ he => hi (Finset.mem_univ _) (Finset.mem_univ _) he


/-- Each four-element set has exactly 4! enumerations. -/
private lemma orders (s : Finset (Grid d)) (hs : s.card = 4) :
    (Finset.univ.filter fun f : D → Grid d => cells f = s).card = 24 := by
  have hc : Fintype.card D = Fintype.card (↥s) := by simp [D,hs]
  let e := Fintype.equivOfCardEq hc
  rw [show 24 = (Finset.univ : Finset (D ≃ ↥s)).card by
    rw [Finset.card_univ, Fintype.card_equiv e, Fintype.card_fin]; rfl]
  symm
  refine Finset.card_bij (fun b _ i => (b i).val) ?_ ?_ ?_
  · intro b _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    ext x
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (b i).property
    · intro h
      exact Finset.mem_image.mpr ⟨b.symm ⟨x,h⟩, Finset.mem_univ _,
        congrArg Subtype.val (b.apply_symm_apply ⟨x,h⟩)⟩
  · intro b _ c _ hb
    exact Equiv.ext fun i => Subtype.ext (congrFun hb i)
  · intro f hf
    have h := (Finset.mem_filter.mp hf).2
    have hi := inj_cells (f := f) (h.symm ▸ hs)
    let b : D → ↥s := fun i => ⟨f i, by
      rw [← h]; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hb := (Fintype.bijective_iff_injective_and_card b).mpr
      ⟨fun _ _ he => hi (congrArg Subtype.val he),hc⟩
    exact ⟨Equiv.ofBijective b hb, Finset.mem_univ _, rfl⟩

private lemma diagonal_iff (hd : 0 < d) (f : D → Grid d) :
    IsDiagonal (cells f) ↔ ∀ j : Fin d, Function.Injective (fun i => coord (f i) j) := by
  have hmem (i : D) : f i ∈ cells f := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  constructor
  · intro h j i k he
    exact inj_cells h.1 (by_contra fun hn => h.2 _ (hmem i) _ (hmem k) hn j he)
  · intro h
    have hi : Function.Injective f := fun _ _ he =>
      h ⟨0,hd⟩ (congrArg (fun x => coord x ⟨0,hd⟩) he)
    constructor
    · rw [cells, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    · intro x hx y hy hne j hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      exact hne (congrArg f (h j hxy))

private lemma inj_four (u : D → D) :
    Function.Injective u ↔ good (u 0) (u 1) (u 2) (u 3) := by
  constructor
  · intro h
    exact ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide),
      h.ne (by decide),h.ne (by decide)⟩
  · rintro ⟨h01,h02,h03,h12,h13,h23⟩ i j he
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by
      first | exact h01 he | exact h02 he | exact h03 he | exact h12 he | exact h13 he |
        exact h23 he | exact h01 he.symm | exact h02 he.symm | exact h03 he.symm |
        exact h12 he.symm | exact h13 he.symm | exact h23 he.symm)


private lemma r_indicator (x y z w : Grid d) :
    R x y z w = if ∀ j : Fin d, good (coord x j) (coord y j) (coord z j) (coord w j)
      then 1 else 0 := by
  induction d with
  | zero => simp [R]
  | succ d ih =>
    obtain ⟨i,x⟩ := (x : D × Grid d)
    obtain ⟨k,y⟩ := (y : D × Grid d)
    obtain ⟨l,z⟩ := (z : D × Grid d)
    obtain ⟨m,w⟩ := (w : D × Grid d)
    simp only [R, ih, Fin.forall_fin_succ]
    simp only [coord, Fin.cases_zero, Fin.cases_succ, r]
    split <;> simp_all

private def four (α : Type) : (D → α) ≃ α × α × α × α where
  toFun f := (f 1,f 2,f 0,f 3)
  invFun p := fun i => match i with
    | 0 => p.2.2.1
    | 1 => p.1
    | 2 => p.2.1
    | 3 => p.2.2.2
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private def term (a : Arr d) (s : Finset (Grid d)) : ℝ :=
  if IsDiagonal s then ∏ x ∈ s, a x else 0

private lemma term_eq (hd : 0 < d) (a : Arr d) (f : D → Grid d) :
    term a (cells f) =
      R (f 0) (f 1) (f 2) (f 3) * (a (f 1) * a (f 2)) * (a (f 0) * a (f 3)) := by
  have h : IsDiagonal (cells f) ↔
      ∀ j : Fin d, good (coord (f 0) j) (coord (f 1) j) (coord (f 2) j) (coord (f 3) j) :=
    (diagonal_iff hd f).trans (forall_congr' fun j => inj_four (fun i => coord (f i) j))
  simp only [r_indicator, ← h, term]
  by_cases hs : IsDiagonal (cells f)
  · have hi : Set.InjOn f ↑(Finset.univ : Finset D) := (inj_cells hs.1).injOn
    rw [if_pos hs, if_pos hs, cells, Finset.prod_image hi, Fin.prod_univ_four]
    ring
  · simp [hs]

theorem perm_eq_permanent (hd : 0 < d) (a : Arr d) : perm a = permanent a := by
  let g : Grid d × Grid d × Grid d × Grid d → ℝ :=
    fun (y,z,x,w) => R x y z w * (a y * a z) * (a x * a w)
  have h := Fintype.sum_equiv (four (Grid d)) (fun f => term a (cells f)) g (term_eq hd a)
  simp only [Fintype.sum_prod_type, g] at h
  rw [perm, ← h, div_eq_iff (by norm_num : (24 : ℝ) ≠ 0), ← Finset.sum_fiberwise _ cells]
  rw [permanent, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ _f ∈ Finset.univ.filter (fun f : D → Grid d => cells f = s), term a s := by
      exact Finset.sum_congr rfl fun f hf => congrArg (term a) (Finset.mem_filter.mp hf).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, term]
      by_cases hs : IsDiagonal s
      · rw [orders s hs.1, if_pos hs, mul_comm]; norm_num
      · simp [hs]


/-- The recursive grid has one cell for every length-d word and no others. -/
theorem grid_bijective (d : ℕ) : Function.Bijective (@coord d) := by
  induction d with
  | zero =>
    constructor
    · exact fun _ _ _ => @Subsingleton.elim Unit _ _ _
    · exact fun f => ⟨(), funext fun j => Fin.elim0 j⟩
  | succ d ih =>
    constructor
    · intro x y h
      obtain ⟨i,x⟩ := (x : D × Grid d)
      obtain ⟨k,y⟩ := (y : D × Grid d)
      have h0 : i = k := by simpa only [coord, Fin.cases_zero] using congrFun h 0
      have ht : x = y := ih.1 (funext fun j => by
        simpa only [coord, Fin.cases_succ] using congrFun h j.succ)
      rw [h0,ht]
    · intro f
      obtain ⟨x,h⟩ := ih.2 (fun j => f j.succ)
      refine ⟨(f 0,x), ?_⟩
      funext j
      cases j using Fin.cases <;> simp only [coord, Fin.cases_zero, Fin.cases_succ, h]

/-- The maximum in the paper's notation, with each diagonal counted once. -/
theorem taranenko_maximum (d : ℕ) (hd : 3 ≤ d) :
    let P := ((24:ℝ)^(d-1) + (2 + 3*(-1:ℝ)^d)*8^(d-1))/64
    (∀ a : Arr d, Polystochastic a → permanent a ≤ P) ∧
    (∃ a : Arr d, Polystochastic a ∧ permanent a = P) ∧
    (∀ a : Arr d, Polystochastic a → permanent a = P → ∀ x, a x = 0 ∨ a x = 1) := by
  have h := order_four_maximum d hd
  have hp : 0 < d := by omega
  have he := formula (d-1)
  rw [Nat.sub_add_cancel hp] at he
  simp only [poly_iff hp, perm_eq_permanent hp, he] at h
  exact h

theorem taranenko_stability (hd : 3 ≤ d) {a : Arr d} (ha : Polystochastic a) :
    0 < cap d - loss d ∧
    24 * (maximum d - permanent a) ≥ (cap d - loss d) * ∑ x, a x * (1 - a x) := by
  have hp : 0 < d := by omega
  rw [← perm_eq_permanent hp]
  exact ⟨sub_pos.mpr (margin hd), stability hd ((poly_iff hp a).mpr ha)⟩

end
end OrderFour

