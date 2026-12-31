import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Vertices are indexed 5,6,7,8,1,2,3,4 in paper notation.
The last four ranks must be increasing. -/
namespace ChainExample
set_option autoImplicit false
abbrev Ranks (n : ℕ) := Fin n → Fin n

def Allowed {n : ℕ} (f : Ranks n) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin n, n ≤ i.val + 4 → i < j → f i < f j

def ins {n : ℕ} (p : Fin (n+1)) (f : Ranks n) : Ranks (n+1) :=
  Fin.cons (α := fun _ => Fin (n+1)) p (fun i => p.succAbove (f i))

@[simp] lemma ins_zero {n : ℕ} (p : Fin (n+1)) (f : Ranks n) : ins p f 0 = p := by
  simp [ins]
@[simp] lemma ins_succ {n : ℕ} (p : Fin (n+1)) (f : Ranks n) (i : Fin n) :
    ins p f i.succ = p.succAbove (f i) := by simp [ins]

lemma ins_iff {n : ℕ} (hn : 4 ≤ n) (p : Fin (n+1)) (f : Ranks n) :
    Allowed (ins p f) ↔ Allowed f := by
  constructor
  · rintro ⟨hi,ho⟩
    constructor
    · intro a b e
      apply Fin.succ_injective n
      apply hi
      simp [e]
    · intro a b h h'
      simpa using ho a.succ b.succ (by simp; omega) (by simpa)
  · rintro ⟨hi,ho⟩
    constructor
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [Fin.succAbove_ne, Ne.symm (Fin.succAbove_ne _ _), hi.eq_iff]
    · intro i j h h'
      cases i using Fin.cases
      · simp at h; omega
      cases j using Fin.cases
      · exact absurd h' (not_lt_of_ge (Fin.zero_le _))
      simp only [ins_succ, Fin.succAbove_lt_succAbove_iff]
      apply ho <;> simp_all

lemma undo {n : ℕ} (hn : 4 ≤ n) (g : Ranks (n+1)) (h : Allowed g) :
    ∃ p f, Allowed f ∧ ins p f = g := by
  have ht (i : Fin n) : ∃ z, (g 0).succAbove z = g i.succ :=
    Fin.exists_succAbove_eq (h.1.ne (Fin.succ_ne_zero _))
  choose f hf using ht
  have he : ins (g 0) f = g := by
    funext i
    cases i using Fin.cases <;> simp [hf]
  exact ⟨g 0, f, (ins_iff hn _ _).mp (by rwa [he]), he⟩

lemma ins_inj {n : ℕ} {p q : Fin (n+1)} {f g : Ranks n} (h : ins p f = ins q g) :
    p = q ∧ f = g := by
  have e := congrFun h 0
  simp only [ins_zero] at e
  subst q
  exact ⟨rfl, funext fun i => by simpa using congrFun h i.succ⟩

abbrev Codes := Fin 8 × Fin 7 × Fin 6 × Fin 5
def ranks (u : Codes) : Ranks 8 :=
  ins u.1 (ins u.2.1 (ins u.2.2.1 (ins u.2.2.2 id)))

lemma base (f : Ranks 4) (h : Allowed f) : f = id := by
  have ha := h.2 0 1 (by decide) (by decide)
  have hb := h.2 1 2 (by decide) (by decide)
  have hc := h.2 2 3 (by decide) (by decide)
  funext i
  fin_cases i <;> simp <;> omega

lemma ranks_ok (u : Codes) : Allowed (ranks u) := by
  unfold ranks
  rw [ins_iff (by decide), ins_iff (by decide), ins_iff (by decide), ins_iff (by decide)]
  exact ⟨Function.injective_id, fun _ _ _ h => h⟩

noncomputable def codeEquiv : Codes ≃ {r : Ranks 8 // Allowed r} := by
  apply Equiv.ofBijective (fun u => ⟨ranks u, ranks_ok u⟩)
  constructor
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ H
    have H' : ins a (ins b (ins c (ins d id))) = ins e (ins f (ins g (ins h id))) :=
      congrArg Subtype.val H
    obtain ⟨rfl,H1⟩ := ins_inj H'
    obtain ⟨rfl,H2⟩ := ins_inj H1
    obtain ⟨rfl,H3⟩ := ins_inj H2
    obtain ⟨rfl,_⟩ := ins_inj H3
    rfl
  · rintro ⟨r,hr⟩
    obtain ⟨a,f,hf,rfl⟩ := undo (by decide) r hr
    obtain ⟨b,g,hg,rfl⟩ := undo (by decide) f hf
    obtain ⟨c,i,hi,rfl⟩ := undo (by decide) g hg
    obtain ⟨d,j,hj,rfl⟩ := undo (by decide) i hi
    refine ⟨(a,b,c,d), Subtype.ext ?_⟩
    exact congrArg (fun z => ins a (ins b (ins c (ins d z)))) (base j hj).symm
end ChainExample
