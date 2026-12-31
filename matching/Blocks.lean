import Extensions
namespace ChainExample
noncomputable section
open Matrix
set_option autoImplicit false

def block (x a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![x, 0, a, b; 0, x, c, d; -a, -c, x, 0; -b, -d, 0, x]

lemma block_det (x a b c d : ℂ) : (block x a b c d).det =
    x^4 + (a^2+b^2+c^2+d^2)*x^2 + (a*d-b*c)^2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [block, Fin.succAbove, Fin.succ, Fin.castSucc, Fin.lt_def]
  simp only [show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl, show Fin.castAdd 1 (1 : Fin 3) = 1 from rfl,
    show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl]
  norm_num
  rw [show ![-b, -d, 0, x] (2 : Fin 4) = 0 from rfl,
      show ![-a, -c, x, 0] (2 : Fin 4) = x from rfl,
      show ![0, x, c, d] (2 : Fin 4) = c from rfl]
  ring

def signI (b : Bool) : ℂ := if b then Complex.I else -Complex.I
theorem sign_sq (b : Bool) : signI b ^ 2 = -1 := by
  cases b <;> simp [signI, Complex.I_sq]
end
end ChainExample
