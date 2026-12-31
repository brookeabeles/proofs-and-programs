import Extensions
namespace ChainExample
set_option autoImplicit false

def indicator (a b c d : Bool) : ℕ :=
  if (a != b) != (c != d) then 1 else 0

def J (f : Ranks 8) (a b u v : Fin 8) : ℕ :=
  indicator (decide (f a < f u)) (decide (f a < f v))
    (decide (f b < f u)) (decide (f b < f v))

def J₁ (u : Codes) : ℕ := J (ranks u) 4 6 0 1
def J₂ (u : Codes) : ℕ := J (ranks u) 5 7 2 3

-- Sum the three counts in a single kernel computation.
def stats (u : Codes) : ℕ × ℕ × ℕ := (J₁ u, J₂ u, J₁ u * J₂ u)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tally : (∑ u : Codes, stats u) = (672, 672, 272) := by
  decide +kernel
end ChainExample
