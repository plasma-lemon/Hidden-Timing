module
public import Mathlib
@[expose] public section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
open Finset Real
namespace Timing
noncomputable def A (t : ℝ) := (log (1+t) - log (1-t))/2
noncomputable def S (t : ℝ) := √(1-t^2)
noncomputable def slope (t : ℝ) := S t*A t/t + 1/S t

theorem sqS {t : ℝ} (l : 0 ≤ t) (h : t < 1) : S t ^ 2 = 1-t^2 :=
  Real.sq_sqrt (by nlinarith)

theorem posS {t : ℝ} (l : 0 ≤ t) (h : t < 1) : 0 < S t :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem dA {t : ℝ} (l : 0 ≤ t) (h : t < 1) : HasDerivAt A (1/(1-t^2)) t := by
  have d := hasDerivAt_id' t
  have p := ((d.const_add 1).log (by dsimp; linarith)).sub ((d.const_sub 1).log (by dsimp; linarith))
  convert p.div_const 2 using 1 <;> try rfl
  try dsimp
  have a : 1+t ≠ 0 := by linarith
  have b : 1-t ≠ 0 := by linarith
  rw [show (1:ℝ)-t^2=(1+t)*(1-t) by ring]
  field_simp
  <;> ring

theorem dS {t : ℝ} (l : 0 ≤ t) (h : t < 1) : HasDerivAt S (-t/S t) t := by
  have p := (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt (by dsimp; nlinarith)
  convert p using 1 <;> try rfl
  simp only [S, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem inc {a b : ℝ} (f g : ℝ → ℝ) (ab : a ≤ b)
    (c : ∀ t, a ≤ t → t ≤ b → ContinuousAt f t)
    (d : ∀ t, a < t → t < b → HasDerivAt f (g t) t ∧ 0 ≤ g t) : f a ≤ f b := by
  rcases ab.eq_or_lt with rfl|hab
  · exact le_rfl
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun t ht => (c t ht.1 ht.2).continuousWithinAt) (fun t ht => (d t ht.1 ht.2).1)
  have r := (d t ht.1 ht.2).2
  rw [e, le_div_iff₀ (sub_pos.mpr hab)] at r
  linarith

theorem A_bounds {t : ℝ} (l : 0 ≤ t) (h : t < 1) : t ≤ A t ∧ (1-t^2)*A t ≤ t := by
  have p : A 0 = 0 := by simp [A]
  have k : ∀ x, 0 ≤ x → x ≤ t → HasDerivAt A (1/(1-x^2)) x :=
    fun x a b => dA a (by linarith)
  have u : ∀ x, 0 ≤ x → x ≤ t → x ≤ A x := by
    intro x a b
    have b1 := inc (fun z => A z - z) (fun z => 1/(1-z^2)-1) a
      (fun z e f => ((k z e (f.trans b)).sub (hasDerivAt_id' z)).continuousAt) (by
        intro z e f
        refine ⟨(k z e.le (f.le.trans b)).sub (hasDerivAt_id' z), sub_nonneg.mpr ?_⟩
        apply (le_div_iff₀ (by nlinarith : 0 < 1-z^2)).mpr
        nlinarith)
    linarith
  refine ⟨u t l le_rfl, ?_⟩
  have r := inc (fun z => z - (1-z^2)*A z) (fun z => 2*z*A z) l
    (fun z a b => by have := (k z a b).continuousAt; fun_prop) (by
      intro z a b
      refine ⟨?_, mul_nonneg (by positivity) (a.le.trans (u z a.le b.le))⟩
      have d := hasDerivAt_id' z
      convert d.sub ((((d.pow 2).const_sub 1).mul (k z a.le b.le))) using 1 <;> try rfl
      have ep : 0 < 1-z^2 := by nlinarith
      try dsimp
      field_simp
      <;> ring)
  nlinarith

theorem dslope {t : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt slope ((t-(1-t^2)*A t)/(S t^3*t^2)) t := by
  have p := posS l.le h
  have q := sqS l.le h
  have d := dS l.le h
  have e := dA l.le h
  rw [← q] at e
  convert (((d.mul e).div (hasDerivAt_id' t) l.ne').add ((hasDerivAt_const t (1:ℝ)).div d p.ne')) using 1 <;> try rfl
  try dsimp
  field_simp
  nlinarith [congrArg (fun x => x * A t) q, congrArg (fun x => x * t) q]

theorem monoSlope {a b : ℝ} (ha : 0 < a) (hb : b < 1) (ab : a ≤ b) : slope a ≤ slope b := by
  apply inc slope (fun t => (t-(1-t^2)*A t)/(S t^3*t^2)) ab
  · exact fun t l h => (dslope (ha.trans_le l) (h.trans_lt hb)).continuousAt
  intro t l h
  have ht := ha.trans l
  have hu := h.trans hb
  have := posS ht.le hu
  exact ⟨dslope ht hu, div_nonneg (sub_nonneg.mpr (A_bounds ht.le hu).2) (by positivity)⟩

noncomputable def gap (u t : ℝ) := t*A t + slope u*S t

theorem dg (u : ℝ) {t : ℝ} (l : 0 < t) (h : t < 1) :
    HasDerivAt (gap u) ((slope t-slope u)*(t/S t)) t := by
  have p := posS l.le h
  have e := dA l.le h
  rw [← sqS l.le h] at e
  convert (((hasDerivAt_id' t).mul e).add ((dS l.le h).const_mul (slope u))) using 1 <;> try rfl
  unfold slope
  try dsimp
  field_simp
  <;> ring

theorem support {u t : ℝ} (a : 0 < u) (b : u < 1) (l : 0 ≤ t) (h : t < 1) :
    u*A u + slope u*(S u-S t) ≤ t*A t := by
  have c : ∀ z, 0 ≤ z → z < 1 → ContinuousAt (gap u) z := by
    intro z p q
    exact (continuousAt_id.mul (dA p q).continuousAt).add ((dS p q).continuousAt.const_mul _)
  rcases le_total u t with e|e
  · have r := inc (gap u) (fun z => (slope z-slope u)*(z/S z)) e
      (fun z p q => c z (a.le.trans p) (q.trans_lt h)) (by
        intro z p q
        have x := a.trans p
        have y := q.trans h
        exact ⟨dg u x y, mul_nonneg (sub_nonneg.mpr (monoSlope a y p.le)) (div_nonneg x.le (posS x.le y).le)⟩)
    unfold gap at r
    linarith
  · have r := inc (fun z => -gap u z) (fun z => -((slope z-slope u)*(z/S z))) e
      (fun z p q => (c z (l.trans p) (q.trans_lt b)).neg) (by
        intro z p q
        have x := l.trans_lt p
        have y := q.trans b
        exact ⟨(dg u x y).neg, neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (monoSlope x b q.le)) (div_nonneg x.le (posS x.le y).le))⟩)
    unfold gap at r
    linarith

variable {E I : Type} [Fintype E] [Fintype I]
noncomputable def avg (w f : E → ℝ) := ∑ i, w i * f i

theorem boundary (w t : E → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (ht : ∀ i, |t i| < 1) {u : ℝ} (a : 0 < u) (b : u < 1)
    (overlap : avg w (fun i => S |t i|) = S u) :
    u*A u ≤ avg w (fun i => |t i| * A |t i|) ∧ avg w (fun i => t i ^ 2) ≤ u^2 := by
  unfold avg at *
  constructor
  · have r := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (support a b (abs_nonneg _) (ht i)) (hw i))
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at r
    simp_rw [show ∀ i, w i * (slope u * S |t i|) = slope u * (w i * S |t i|) from fun i => by ring] at r
    rw [← mul_sum, overlap, ← sum_mul, ← sum_mul, hn] at r
    linarith
  · have r := sum_nonneg (s := univ) (fun i _ => mul_nonneg (hw i) (sq_nonneg (S |t i| - S u)))
    have q : ∀ i, w i * (S |t i| - S u)^2 = w i * (1 + S u ^ 2) - w i * (t i)^2 - w i * S |t i| * (2*S u) := by
      intro i
      rw [sub_sq, sqS (abs_nonneg _) (ht i), sq_abs]
      ring
    simp_rw [q, sum_sub_distrib] at r
    rw [← sum_mul, ← sum_mul, hn, overlap] at r
    nlinarith [sqS a.le b]

theorem inside (w t : E → ℝ) (v j d : I → ℝ) (h : E → ℝ) (m x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (hj : ∀ i, |j i| < 1)
    (hn : ∑ i, w i = 1) (ht : avg w t = 0) (hx : avg w (fun i => t i ^ 2) ≤ x)
    (mean : avg w (fun i => (1+t i)*h i) = 1)
    (flow : avg v (fun i => j i*d i) = avg w (fun i => t i*h i))
    (energy : avg v (fun i => d i ^ 2) + avg w (fun i => h i ^ 2) = m)
    (a : ℝ) : a^2*m*(1-m) - (a*m-2)^2*x ≤ 4*avg v (fun i => |j i| * A |j i|) := by
  let c := a*m-2
  have iv : 4*a*avg v (fun i => j i*d i) - a^2*avg v (fun i => d i^2) ≤
      4*avg v (fun i => |j i| * A |j i|) := by
    unfold avg
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have p := mul_le_mul_of_nonneg_left (A_bounds (abs_nonneg _) (hj i)).1 (abs_nonneg (j i))
    rw [← sq, sq_abs] at p
    nlinarith only [mul_le_mul_of_nonneg_left p (hv i), mul_nonneg (hv i) (sq_nonneg (2*j i-a*d i))]
  have ev : 0 ≤ a^2*avg w (fun i => h i^2) - 2*a^2*m*avg w (fun i => (1+t i)*h i) +
      4*a*avg w (fun i => t i*h i) + (a*m)^2*(∑ i, w i) + 2*a*m*c*avg w t + c^2*avg w (fun i => t i^2) := by
    unfold avg
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_nonneg
    intro i _
    convert mul_nonneg (hw i) (sq_nonneg (a*h i-a*m-c*t i)) using 1
    unfold c
    ring
  rw [flow] at iv
  rw [hn, mean, ht] at ev
  unfold c at ev
  linarith only [iv,ev,congrArg (fun z => a^2*z) energy, mul_le_mul_of_nonneg_left hx (sq_nonneg (a*m-2))]

#print axioms boundary
#print axioms inside

noncomputable def fee (x y : ℝ) := 4*x*y/(x-y)

theorem optimize {x y m C : ℝ} (hm : 0 < m) (hx : 0 < x) (hy : m*y = 1-m)
    (h : ∀ a : ℝ, a^2*m*(1-m) - (a*m-2)^2*x ≤ C) : y < x ∧ fee x y ≤ C := by
  have g (b : ℝ) : b^2*(y-x)+4*b*x-4*x ≤ C := by
    have eq : (b/m)^2*m*(1-m) - (b/m*m-2)^2*x = b^2*(y-x)+4*b*x-4*x := by
      rw [← hy]
      field_simp
      <;> ring
    rw [← eq]; exact h _
  have p : y < x := by
    by_contra! he
    let b := (C+4*x+1)/(4*x)
    have t : 4*b*x = C+4*x+1 := by unfold b; field_simp
    linarith [g b, mul_nonneg (sq_nonneg b) (sub_nonneg.mpr he)]
  refine ⟨p, ?_⟩
  have q := sub_pos.mpr p
  convert g (2*x/(x-y)) using 1
  unfold fee
  field_simp
  <;> ring

theorem gain {u d : ℝ} (hd : 0 ≤ d) (le : d ≤ u) (hu : u < 1) :
    u^2-d^2 ≤ u*A u - d*A d := by
  have r := inc (fun z => A z - z) (fun z => 1/(1-z^2)-1) le
    (fun z a b => ((dA (hd.trans a) (b.trans_lt hu)).sub (hasDerivAt_id' z)).continuousAt) (by
      intro z a b
      refine ⟨(dA (hd.trans a.le) (b.trans hu)).sub (hasDerivAt_id' z), sub_nonneg.mpr ?_⟩
      apply (le_div_iff₀ (by nlinarith : 0 < 1-z^2)).mpr
      nlinarith)
  nlinarith only [mul_le_mul_of_nonneg_left r (hd.trans le),
    mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (A_bounds hd (le.trans_lt hu)).1)]

theorem loss {x z y : ℝ} (hy : 0 ≤ y) (hz : 3*y ≤ z) (hp : y < z) (hx : z ≤ x) :
    fee z y - fee x y ≤ x-z := by
  unfold fee
  have p := sub_pos.mpr hp
  have q := sub_pos.mpr (hp.trans_le hx)
  field_simp
  have a : 4*y^2 ≤ (z-y)*(x-y) := by nlinarith [mul_le_mul_of_nonneg_left hx p.le]
  nlinarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hx)]

structure Side (w t : E → ℝ) (I : Type) [Fintype I] where
  v : I → ℝ
  j : I → ℝ
  d : I → ℝ
  h : E → ℝ
  m : ℝ
  y : ℝ
  hv : ∀ i, 0 ≤ v i
  hj : ∀ i, |j i| < 1
  hm : 0 < m
  hy : m*y = 1-m
  mean : avg w (fun i => (1+t i)*h i) = 1
  flow : avg v (fun i => j i*d i) = avg w (fun i => t i*h i)
  energy : avg v (fun i => d i ^ 2) + avg w (fun i => h i ^ 2) = m

noncomputable def cost {w t : E → ℝ} (B : Side w t I) :=
  4*avg B.v (fun i => |B.j i| * A |B.j i|)

theorem sideFee {w t : E → ℝ} (B : Side w t I) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (ht : avg w t = 0) {x : ℝ} (hp : 0 < x) (hx : avg w (fun i => t i ^ 2) ≤ x) :
    B.y < x ∧ fee x B.y ≤ cost B :=
  optimize B.hm hp B.hy (inside w t B.v B.j B.d B.h B.m x hw B.hv B.hj hn ht hx B.mean B.flow B.energy)

theorem shortTime (w t k : E → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, |t i| < 1)
    (hk : ∀ i, 0 < k i) (mass : avg w (fun i => (1-t i)/k i) ≤ 1) :
    (avg w (fun i => S |t i|))^2 ≤ avg w (fun i => (1+t i)*k i) := by
  let H := avg w (fun i => S |t i|)
  have r : 2*H*avg w (fun i => S |t i|) ≤ avg w (fun i => (1+t i)*k i) + H^2*avg w (fun i => (1-t i)/k i) := by
    unfold avg
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have p := hk i
    have q : 0 < 1+t i := by linarith [(abs_lt.mp (ht i)).1]
    have eq := sqS (abs_nonneg _) (ht i)
    rw [sq_abs] at eq
    have g : 2*H*S |t i| ≤ (1+t i)*k i + H^2*((1-t i)/k i) := by
      field_simp
      apply le_of_mul_le_mul_left _ q
      nlinarith only [sq_nonneg ((1+t i)*k i-H*S |t i|), congrArg (fun z => H^2*z) eq]
    linarith only [mul_le_mul_of_nonneg_left g (hw i)]
  change H^2 ≤ _
  change 2*H*H ≤ _ at r
  nlinarith only [r, mul_le_mul_of_nonneg_left mass (sq_nonneg H)]

variable {J : Type} [Fintype J]
theorem twoSides {w t : E → ℝ} (B : Side w t I) (C : Side w (fun i => -t i) J)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    (k : E → ℝ) (hk : ∀ i, 0 < k i) (mass : avg w (fun i => (1-t i)/k i) ≤ 1)
    {d : ℝ} (hd : 0 < d) (init : avg w (fun i => (1+t i)*k i) ≤ 1-d^2)
    (pos : 0 ≤ B.y) (pos' : 0 ≤ C.y) (small : 3*B.y ≤ d^2) (small' : 3*C.y ≤ d^2) :
    4*d*A d + fee (d^2) B.y + fee (d^2) C.y ≤
      4*avg w (fun i => |t i| * A |t i|) + cost B + cost C := by
  let H := avg w (fun i => S |t i|)
  have nw := fun i => (hw i).le
  have z : H^2 ≤ 1-d^2 := (shortTime w t k nw ht hk mass).trans init
  have ne : (univ : Finset E).Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at hn
    norm_num at hn
  have ph : 0 < H := sum_pos (fun i _ => mul_pos (hw i) (posS (abs_nonneg _) (ht i))) ne
  let u := √(1-H^2)
  have eq : u^2 = 1-H^2 := sq_sqrt (by nlinarith)
  have du : d ≤ u := by nlinarith [show 0 ≤ u from sqrt_nonneg _]
  have pu := hd.trans_le du
  have hu : u < 1 := by nlinarith
  have ov : H = S u := by unfold S; rw [eq, sub_sub_cancel, sqrt_sq ph.le]
  obtain ⟨b,x⟩ := boundary w t nw hn ht pu hu ov
  have r := (sideFee B nw hn bal (sq_pos_of_pos pu) x).2
  have bal' : avg w (fun i => -t i) = 0 := by unfold avg at *; simp only [mul_neg, sum_neg_distrib, bal, neg_zero]
  have x' : avg w (fun i => (-t i)^2) ≤ u^2 := by simpa only [neg_sq] using x
  have s := (sideFee C nw hn bal' (sq_pos_of_pos pu) x').2
  have d2 : d^2 ≤ u^2 := by nlinarith
  have l := loss pos small (by nlinarith) d2
  have l' := loss pos' small' (by nlinarith) d2
  linarith only [r,s,b,d2,l,l',gain hd.le du hu]

#print axioms twoSides


variable {V U : Type} [Fintype V] [Fintype U]

noncomputable def killed (w t : E → ℝ) (v j : I → ℝ) (e : E → V)
    (a b : I → V) (f r : V → ℝ) :=
  avg w (fun i => (1-t i)*f (e i)*r (e i)) +
  avg v (fun i => (f (a i)-f (b i)+j i*(f (a i)+f (b i)))*(r (a i)-r (b i)))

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
noncomputable def m := avg w (fun i => (1+t i)*B.g (B.e i))
noncomputable def y := (1-B.m)/B.m

theorem unitTest (r : V → ℝ) :
    killed w t B.v B.j B.e B.a B.b (fun _ => 1) r =
    avg w (fun i => (1+t i)*r (B.e i)) := by
  unfold killed
  have H := B.balance r
  unfold avg at *
  rw [show (∑ i, B.v i * ((1-1+B.j i*(1+1))*(r (B.a i)-r (B.b i)))) =
      2 * (∑ i, B.v i * (B.j i*(r (B.a i)-r (B.b i)))) by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring]
  rw [H, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem moment : B.m = avg B.p B.h := by
  have H := B.second (fun _ => 1)
  rw [B.unitTest] at H
  simpa only [m, one_mul] using H

theorem energyEq :
    avg B.v (fun i => (B.h (B.a i)-B.h (B.b i))^2) +
    avg w (fun i => B.h (B.e i)^2) = B.m := by
  rw [B.moment, ← B.first]
  have H := B.balance (fun i => B.h i ^ 2)
  unfold killed
  unfold avg at *
  symm
  rw [show (∑ i, B.v i * ((B.h (B.a i)-B.h (B.b i)+B.j i*(B.h (B.a i)+B.h (B.b i)))*
      (B.h (B.a i)-B.h (B.b i)))) =
      (∑ i, B.v i * (B.j i*(B.h (B.a i)^2-B.h (B.b i)^2))) +
      ∑ i, B.v i * (B.h (B.a i)-B.h (B.b i))^2 by
        rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; ring]
  rw [H, ← add_assoc, add_comm _ (∑ i, B.v i * (B.h (B.a i)-B.h (B.b i))^2)]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem mass : avg w (fun i => (1-t i)/B.k (B.e i)) ≤ 1 := by
  simp only [div_eq_mul_inv]
  rw [← B.exits (fun i => (B.k i)⁻¹), ← B.norm]
  apply sum_le_sum
  intro i _
  by_cases h : B.k i = 0
  · simp [h, (B.hp i).le]
  · simp [h]

theorem positive : 0 < B.m := by
    rw [B.moment]
    have ne : (univ : Finset V).Nonempty := by
      by_contra e
      have n := B.norm
      rw [not_nonempty_iff_eq_empty.mp e, sum_empty] at n
      norm_num at n
    exact sum_pos (fun i _ => mul_pos (B.hp i) (B.hh i)) ne

noncomputable def side : Side w t I where
  v := B.v
  j := B.j
  d := fun i => B.h (B.a i)-B.h (B.b i)
  h := fun i => B.h (B.e i)
  m := B.m
  y := B.y
  hv := B.hv
  hj := B.hj
  hm := B.positive
  hy := by
    have h := B.positive
    unfold y
    field_simp
  mean := by
    rw [← B.unitTest, B.first]
    simpa [avg] using B.norm
  flow := B.balance B.h
  energy := B.energyEq
end Block

theorem network {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    {d : ℝ} (hd : 0 < d) (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 1-d^2)
    (pos : 0 ≤ B.y) (pos' : 0 ≤ C.y) (small : 3*B.y ≤ d^2) (small' : 3*C.y ≤ d^2) :
    4*d*A d + fee (d^2) B.y + fee (d^2) C.y ≤
      4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|) :=
  twoSides B.side C.side hw hn ht bal _ B.hk B.mass hd init pos pos' small small'

#print axioms network

theorem sensor {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 108/121)
    (hb : B.y = 13/671) (hc : C.y = 13/671) :
    11/48*(4*(√13/11)*A (√13/11)) + 13/300 ≤
      11/48*(4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|)) := by
  have q : (√13/11 : ℝ)^2 = 13/121 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have r := network B C hw hn ht bal (d := √13/11) (by positivity)
    (by rw [q]; norm_num; exact init) (by rw [hb]; norm_num) (by rw [hc]; norm_num)
    (by rw [hb,q]; norm_num) (by rw [hc,q]; norm_num)
  rw [hb,hc,q] at r
  unfold fee at r
  linarith only [r]

theorem renewal {w t : E → ℝ} (B : Block w t I V) (C : Block w (fun i => -t i) J U)
    (hw : ∀ i, 0 < w i) (hn : ∑ i, w i = 1) (ht : ∀ i, |t i| < 1) (bal : avg w t = 0)
    (init : avg w (fun i => (1+t i)*B.k (B.e i)) ≤ 80/441)
    (hb : B.y = 361/1323) (hc : C.y = 0) :
    7/20*(4*(19/21)*A (19/21)) + 361/630 ≤
      7/20*(4*avg w (fun i => |t i| * A |t i|) + 4*avg B.v (fun i => |B.j i| * A |B.j i|) +
      4*avg C.v (fun i => |C.j i| * A |C.j i|)) := by
  have r := network B C hw hn ht bal (d := 19/21) (by norm_num)
    (by norm_num; exact init) (by rw [hb]; norm_num) (by rw [hc])
    (by rw [hb]; norm_num) (by rw [hc]; norm_num)
  rw [hb,hc] at r
  unfold fee at r
  linarith only [r]

#print axioms sensor
#print axioms renewal
#check Timing.A
