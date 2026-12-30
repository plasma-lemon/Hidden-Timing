module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
open Finset Real
namespace Timing
/-- Inverse hyperbolic tangent for arguments of absolute value below one. -/
noncomputable def A (t : ℝ) := (log (1+t) - log (1-t))/2
variable {E I : Type} [Fintype E] [Fintype I]
/-- Weighted sum over a finite index set. -/
noncomputable def avg (w f : E → ℝ) := ∑ i, w i * f i

/-- Internal contribution at squared imbalance x and moment statistic y. -/
noncomputable def fee (x y : ℝ) := 4*x*y/(x-y)
variable {J : Type} [Fintype J]
variable {V U : Type} [Fintype V] [Fintype U]

/-- Weak form of the negative killed generator in mean-dwell units, with conditional mass weights. -/
noncomputable def killed (w t : E → ℝ) (v j : I → ℝ) (e : E → V)
    (a b : I → V) (f r : V → ℝ) :=
  avg w (fun i => (1-t i)*f (e i)*r (e i)) +
  avg v (fun i => (f (a i)-f (b i)+j i*(f (a i)+f (b i)))*(r (a i)-r (b i)))

/-- One label with internal edges I and vertices V. The endpoint map e attaches the shared cut edges. The maps a,b orient internal edges with fluxes v times one plus or minus j. Conditional mass p, remaining moments h,g and exit intensity k obey the four weak equations in the research note. -/
structure Block (w t : E → ℝ) (I V : Type) [Fintype I] [Fintype V] where
  v : I → ℝ
  j : I → ℝ
  e : E → V
  a : I → V
  b : I → V
  p : V → ℝ
  h : V → ℝ
  g : V → ℝ
  k : V → ℝ
  hv : ∀ i, 0 ≤ v i
  hj : ∀ i, |j i| < 1
  hp : ∀ i, 0 < p i
  norm : ∑ i, p i = 1
  hh : ∀ i, 0 < h i
  hk : ∀ i, 0 < k (e i)
  balance : ∀ f : V → ℝ, avg v (fun i => j i*(f (a i)-f (b i))) =
    avg w (fun i => t i*f (e i))
  exits : ∀ f : V → ℝ, avg p (fun i => f i*k i) = avg w (fun i => (1-t i)*f (e i))
  first : ∀ f, killed w t v j e a b f h = avg p f
  second : ∀ f, killed w t v j e a b f g = avg p (fun i => f i*h i)

namespace Block
variable {w t : E → ℝ} (B : Block w t I V)
/-- Half the second dwell moment divided by squared mean, evaluated at entry. -/
noncomputable def m := avg w (fun i => (1+t i)*B.g (B.e i))
/-- One minus the squared coefficient of variation divided by one plus that squared coefficient, with the whole numerator grouped. -/
noncomputable def y := (1-B.m)/B.m


end Block

/-- Two-label cost per cycle under the short-time and moment restrictions. -/
theorem network {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    {d : ℝ} (hd : 0 < d) (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 1-d^2)
    (pos : 0 ≤ B.y) (pos' : 0 ≤ C.y) (small : 3*B.y ≤ d^2) (small' : 3*C.y ≤ d^2) :
    4*d*A d + fee (d^2) B.y + fee (d^2) C.y ≤
      4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|) := by
  sorry

/-- Scaled noisy sensor bound at the statistics in the first example. -/
theorem sensor {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 108/121)
    (hb : B.y = 13/671) (hc : C.y = 13/671) :
    11/48*(4*(√13/11)*A (√13/11)) + 13/300 ≤
      11/48*(4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|)) := by
  sorry

/-- Scaled renewal bound with the nonexponential label first. -/
theorem renewal {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 80/441)
    (hb : B.y = 361/1323) (hc : C.y = 0) :
    7/20*(4*(19/21)*A (19/21)) + 361/630 ≤
      7/20*(4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|)) := by
  sorry

end Timing
