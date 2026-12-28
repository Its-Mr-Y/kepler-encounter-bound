import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A sharp bound for two observations of a Kepler encounter

All lengths and times are normalized by the minimum periapsis and its
Kepler time unit. In the comparison lemmas m denotes squared separation.
From section 15 onward m denotes distance. The setting uses exact real numbers.

Read sections 12 and 15 for the model and the theorem. Sections 16 and 19–21
handle the open cap and the numerical application. The only imports above
are Mathlib modules. The file is designed for Lean 4.37.1.
-/
set_option maxHeartbeats 2000000
set_option linter.all false

/-! ## 1. Scalar mean-value estimates -/
noncomputable section
open Set Real
namespace Encounter
abbrev Rf := ℝ → ℝ
def D (f g : Rf) : Prop := ∀ t, HasDerivAt f (g t) t
theorem D.ct {f g : Rf} (hf : D f g) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt

theorem grow {f : Rf} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f a ≤ f b := by
  have df : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t := by
    intro t ht
    obtain ⟨_,hv,_⟩ := h t ht
    exact hv.differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (df t ht).continuousAt.continuousWithinAt)
    (fun t ht => (df t (interior_subset ht)).differentiableWithinAt) _
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  intro t ht
  obtain ⟨v,hv,h0⟩ := h t (interior_subset ht)
  rw [hv.deriv]
  exact h0

theorem slope {f g : Rf} {a b u v : ℝ} (df : D f g) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, g t ≤ u + v*t) :
    f b - f a ≤ u*(b-a) + v/2*(b^2-a^2) := by
  have z : (fun x => u*x + v/2*x^2 - f x) a ≤ (fun x => u*x + v/2*x^2 - f x) b := by
    apply grow hab
    intro t ht
    refine ⟨_, (((hasDerivAt_id' t).const_mul u).add
      (((hasDerivAt_id' t).pow 2).const_mul (v/2))).sub (df t), ?_⟩
    norm_num
    linarith [h t ht]
  dsimp at z
  linarith

theorem slopeL {f g : Rf} {a b u v : ℝ} (df : D f g) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, u + v*t ≤ g t) :
    u*(b-a) + v/2*(b^2-a^2) ≤ f b - f a := by
  have z := slope (f:=fun t => -f t) (g:=fun t => -g t) (fun t => (df t).neg)
    (u:=-u) (v:=-v) hab (by intro t ht; linarith [h t ht])
  linarith

theorem absInc {f g : Rf} {a b m : ℝ} (df : D f g) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, |g t| ≤ m) :
    |f b - f a| ≤ m*(b-a) := by
  have hi := slope (u:=m) (v:=0) df hab (by intro t ht; linarith [(abs_le.mp (h t ht)).2])
  have lo := slopeL (u:=-m) (v:=0) df hab (by intro t ht; linarith [(abs_le.mp (h t ht)).1])
  rw [abs_le]; constructor <;> linarith

theorem mx {f : Rf} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t ∈ Icc 0 a, ∀ s ∈ Icc 0 a, f s ≤ f t :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hf.continuousOn
theorem slopeOn {f g : Rf} {a b u v : ℝ} (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, g t ≤ u + v*t) :
    f b - f a ≤ u*(b-a) + v/2*(b^2-a^2) := by
  have z : (fun x => u*x + v/2*x^2 - f x) a ≤ (fun x => u*x + v/2*x^2 - f x) b := by
    apply grow hab
    intro t ht
    refine ⟨_, (((hasDerivAt_id' t).const_mul u).add
      (((hasDerivAt_id' t).pow 2).const_mul (v/2))).sub (df t ht), ?_⟩
    norm_num
    linarith [h t ht]
  dsimp at z
  linarith

theorem slopeOnL {f g : Rf} {a b u v : ℝ} (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, u + v*t ≤ g t) :
    u*(b-a) + v/2*(b^2-a^2) ≤ f b - f a := by
  have z := slopeOn (f:=fun t => -f t) (g:=fun t => -g t) (fun t ht => (df t ht).neg)
    (u:=-u) (v:=-v) hab (by intro t ht; linarith [h t ht])
  linarith

abbrev box (t : ℝ) := t ∈ Icc (0:ℝ) 0.08

theorem boxSq {t : ℝ} (ht : box t) : t^2 ≤ 0.0064 := by
  nlinarith [ht.1,ht.2]

theorem prodBound {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem sqBound {x a : ℝ} (hx : |x| ≤ a) : x^2 ≤ a^2 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem D.sum {f g f' g' : Rf} (hf : D f f') (hg : D g g') :
    D (fun t => f t+g t) (fun t => f' t + g' t) := fun t => (hf t).add (hg t)
theorem D.dif {f g f' g' : Rf} (hf : D f f') (hg : D g g') :
    D (fun t => f t-g t) (fun t => f' t - g' t) := fun t => (hf t).sub (hg t)
theorem D.back {f g : Rf} (df : D f g) : D (fun t => f (-t)) (fun t => -g (-t)) := by
  intro t
  simpa [Function.comp_def] using (df (-t)).comp t (hasDerivAt_id' t).neg
end Encounter
end

/-! ## 2. Trajectories and normalized radial equations -/
noncomputable section
open Set Real
namespace Encounter

structure Jet where
  x : Rf
  v : Rf
  a : Rf
  dx : D x v
  dv : D v a
def Jet.add (f g : Jet) : Jet :=
  ⟨fun t => f.x t + g.x t, fun t => f.v t + g.v t, fun t => f.a t + g.a t,
    f.dx.sum g.dx, f.dv.sum g.dv⟩
def Jet.sub (f g : Jet) : Jet :=
  ⟨fun t => f.x t - g.x t, fun t => f.v t - g.v t, fun t => f.a t - g.a t,
    f.dx.dif g.dx, f.dv.dif g.dv⟩
def Jet.rev (f : Jet) : Jet :=
  ⟨fun t => f.x (-t), fun t => -f.v (-t), fun t => f.a (-t), f.dx.back, fun t => by
    simpa using! (f.dv.back t).neg⟩
def Jet.shift (f : Jet) (s : ℝ) : Jet :=
  ⟨fun t => f.x (s+t), fun t => f.v (s+t), fun t => f.a (s+t), fun t => by
    simpa [Function.comp_def] using (f.dx (s+t)).comp t ((hasDerivAt_id' t).const_add s),
    fun t => by simpa [Function.comp_def] using (f.dv (s+t)).comp t ((hasDerivAt_id' t).const_add s)⟩
theorem Jet.quad (f : Jet) {t C : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, f.a s ≤ C) :
    f.x t ≤ f.x 0 + f.v 0*t + C/2*t^2 := by
  have hh := slope (u:=f.v 0) (v:=C) f.dx ht (by
    intro s hs
    have e := slope (u:=C) (v:=0) f.dv hs.1 (by
      intro u hu; simpa using h u ⟨hu.1,hu.2.trans hs.2⟩)
    linarith)
  linarith
theorem Jet.quadL (f : Jet) {t C : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, C ≤ f.a s) :
    f.x 0 + f.v 0*t + C/2*t^2 ≤ f.x t := by
  have hh := slopeL (u:=f.v 0) (v:=C) f.dx ht (by
    intro s hs
    have e := slopeL (u:=C) (v:=0) f.dv hs.1 (by
      intro u hu; simpa using h u ⟨hu.1,hu.2.trans hs.2⟩)
    linarith)
  linarith
theorem Jet.quadA (f : Jet) {t C : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, |f.a s| ≤ C) :
    |f.x t - f.x 0 - f.v 0*t| ≤ C/2*t^2 := by
  have hi := f.quad ht (fun s hs => (abs_le.mp (h s hs)).2)
  have lo := f.quadL ht (fun s hs => (abs_le.mp (h s hs)).1)
  rw [abs_le]; constructor <;> linarith

-- alpha is reciprocal semimajor axis. y is the squared radius.
structure Arc (α : ℝ) where
  r : Rf
  b : ℝ
  y : Jet
  low : ∀ t, 1 ≤ r t
  high : ∀ t, r t ≤ 2
  cap : α ≤ b
  unit : b ≤ 1
  sq : ∀ t, y.x t = (r t)^2
  ode : ∀ t, y.a t = 2/r t-2*b
  ang : ∀ t, (y.v t)^2 ≤ 4/3*(y.x t-1)

variable {α : ℝ}
def Arc.rev (p : Arc α) : Arc α :=
  ⟨fun t => p.r (-t), p.b, p.y.rev,fun t => p.low _,fun t => p.high _,p.cap,p.unit,
   fun t => p.sq _,fun t => p.ode _,fun t => by simpa [Jet.rev] using p.ang (-t)⟩
def Arc.shift (p : Arc α) (s : ℝ) : Arc α :=
  ⟨fun t => p.r (s+t), p.b, p.y.shift s,fun t => p.low _,fun t => p.high _,p.cap,p.unit,
   fun t => p.sq _,fun t => p.ode _,fun t => p.ang _⟩
def Arc.d (p : Arc α) := p.y.x 0 - 1 + (p.b-α)
def Arc.p (o : Arc α) := √o.d
theorem Arc.nn (o : Arc α) : 0 ≤ o.d := by
  unfold d; rw [o.sq]; nlinarith [o.low 0,o.cap]
theorem Arc.psq (o : Arc α) : o.p^2 = o.d := Real.sq_sqrt o.nn
theorem Arc.pn (o : Arc α) : 0 ≤ o.p := Real.sqrt_nonneg _
theorem Arc.rad0 (o : Arc α) : 1 ≤ o.y.x 0 := by rw [o.sq]; nlinarith [o.low 0]
@[simp] theorem Arc.rd (o : Arc α) : o.rev.d = o.d := by simp [d,rev,Jet.rev]
@[simp] theorem Arc.rp (o : Arc α) : o.rev.p = o.p := by simp [p]
def Arc.near (o : Arc α) := o.y.x 0 ≤ 1.07
theorem Arc.near.flip {o : Arc α} (h : o.near) : o.rev.near := by
  simpa [near,rev,Jet.rev] using h
def freq (r : ℝ) := 1/r^3
def V2 (α : ℝ) := 2-α

structure Ref (α : ℝ) where
  base : Arc α
  cap : base.b = α
  at0 : base.y.x 0 = 1
  still : base.y.v 0 = 0
  X : Jet
  Y : Jet
  X0 : X.x 0 = 1
  Xv : X.v 0 = 0
  Y0 : Y.x 0 = 0
  Yv : 1 ≤ Y.v 0
  Ysq : (Y.v 0)^2 = 2-α
  orbX : ∀ t, X.a t = -freq (base.r t) * X.x t
  orbY : ∀ t, Y.a t = -freq (base.r t) * Y.x t
  pos : ∀ t, base.y.x t = X.x t ^2 + Y.x t ^2
  vel : ∀ t, X.v t ^2 + Y.v t ^2 = 2/base.r t-α
  deriv : ∀ t, base.y.v t = 2*(X.x t * X.v t + Y.x t * Y.v t)
  caplo : 2/3 ≤ α
  caphi : α ≤ 1

theorem freq0 {x : ℝ} (h : 1 ≤ x) : 0 ≤ freq x := by
  have : 0 < x := by linarith
  unfold freq; positivity
theorem freq1 {x : ℝ} (h : 1 ≤ x) : freq x ≤ 1 := by
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 3
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1^3) h3).trans (by norm_num)
end Encounter
end

/-! ## 3. Algebraic bounds on the inverse radius and force -/
noncomputable section
open Set Real
namespace Encounter

theorem invDiff {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    |2/r-2/l| ≤ |r^2-l^2| := by
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  rw [show 2/r-2/l = -(r-l)*(2/(r*l)) by field_simp; ring, sq_sub_sq, abs_mul,
    abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2/(r*l)), abs_of_pos (by positivity : 0 < r+l)]
  rw [mul_comm (r+l)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh : 2/(r*l) ≤ 2 := by rw [div_le_iff₀ (by positivity : 0 < r*l)]; nlinarith
  linarith

theorem invTaylor {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    0 ≤ 2/r-2/l+freq l*(r^2-l^2) ∧
    2/r-2/l+freq l*(r^2-l^2) ≤ 3/4*(r^2-l^2)^2 := by
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  rw [show 2/r-2/l+freq l*(r^2-l^2) = (r-l)^2*((r+2*l)/(r*l^3)) by unfold freq; field_simp; ring]
  refine ⟨by positivity,?_⟩
  have h : (r+2*l)/(r*l^3) ≤ 3 := by
    rw [div_le_iff₀ (by positivity : 0 < r*l^3)]
    have hh : l ≤ l^3 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ l^2-1) lp.le]
    nlinarith [mul_nonneg (by linarith : 0 ≤ r-1) (by linarith : 0 ≤ l^3-1)]
  rw [sq_sub_sq,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left (h.trans (by nlinarith [show 2 ≤ r+l by linarith] :
    (3:ℝ) ≤ 3/4*(r+l)^2)) (sq_nonneg (r-l))]

theorem freqDiff {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    |freq r - freq l| ≤ 1.5*|r^2-l^2| := by
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  have hr' : 1/r ≤ 1 := by rw [div_le_iff₀ rp]; linarith
  have hl' : 1/l ≤ 1 := by rw [div_le_iff₀ lp]; linarith
  have hw : (1/r)^2+(1/r)*(1/l)+(1/l)^2 ≤ 3 := by
    have h1 : 0 < 1/r := by positivity
    have h2 : 0 < 1/l := by positivity
    nlinarith [mul_le_mul hr' hl' h2.le zero_le_one]
  rw [show freq r - freq l = (2/r-2/l)*(((1/r)^2+(1/r)*(1/l)+(1/l)^2)/2) by
    unfold freq; field_simp; ring,abs_mul,abs_of_pos (by positivity :
     0 < ((1/r)^2+(1/r)*(1/l)+(1/l)^2)/2),mul_comm (1.5:ℝ)]
  exact mul_le_mul (invDiff hr hl) (by linarith) (by positivity) (abs_nonneg _)

theorem freqTaylor {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    freq l-freq r ≤ (1.5/l^5)*(r^2-l^2) := by
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  apply sub_nonneg.mp
  rw [show (1.5/l^5)*(r^2-l^2)-(freq l-freq r) =
    (r-l)^2*(3*r^3+6*r^2*l+4*r*l^2+2*l^3)/(2*r^3*l^5) by unfold freq; field_simp; ring]
  positivity

variable {α : ℝ}
def delta (o : Arc α) (f : Ref α) := o.y.sub f.base.y
theorem da (o : Arc α) (f : Ref α) (t : ℝ) :
    (delta o f).a t = 2/o.r t - 2/f.base.r t - 2*(o.b-α) := by
  simp only [delta,Jet.sub,o.ode,f.base.ode,f.cap]; ring
theorem dx (o : Arc α) (f : Ref α) (t : ℝ) :
    (delta o f).x t = o.r t ^ 2 - f.base.r t ^ 2 := by
  simp only [delta,Jet.sub,o.sq,f.base.sq]
theorem d0 (o : Arc α) (f : Ref α) : (delta o f).x 0 = o.y.x 0 - 1 := by
  simp only [delta,Jet.sub,f.at0]
theorem d1 (o : Arc α) (f : Ref α) : (delta o f).v 0 = o.y.v 0 := by
  simp [delta,Jet.sub,f.still]
theorem dacc (o : Arc α) (f : Ref α) (s : ℝ) :
    |(delta o f).a s| ≤ |(delta o f).x s| + 2*(o.b-α) := by
  rw [da,dx]
  have h := invDiff (o.low s) (f.base.low s)
  rw [abs_le] at *
  constructor <;> linarith [o.cap]

theorem boxSub {s t : ℝ} (ht : box t) (hs : s ∈ Icc (0:ℝ) t) : box s := ⟨hs.1,hs.2.trans ht.2⟩
end Encounter
end

/-! ## 4. Reference trajectory and its local bounds -/
noncomputable section
open Set Real
namespace Encounter

variable {α t m : ℝ}
def squareJet (f : Jet) (m : ℝ) : Jet where
  x t := m*f.x t^2
  v t := 2*m*f.x t*f.v t
  a t := 2*m*(f.v t^2+f.x t*f.a t)
  dx t := by
    convert ((f.dx t).pow 2).const_mul m using 1
    norm_num; ring
  dv t := by
    convert ((f.dx t).const_mul (2*m)).mul (f.dv t) using 1
    ring
def target (f : Ref α) (m : ℝ) := (squareJet f.X m).add (squareJet f.Y 4)
def lam (f : Ref α) (t : ℝ) := f.X.v t / f.X.x t
abbrev Miss (m : ℝ) := 0 ≤ m ∧ m ≤ 0.0001
theorem t0 (f : Ref α) (m : ℝ) : (target f m).x 0 = m := by
  simp [target,Jet.add,squareJet,f.X0,f.Y0]
theorem t1 (f : Ref α) (m : ℝ) : (target f m).v 0 = 0 := by
  simp [target,Jet.add,squareJet,f.Xv,f.Y0]
theorem tacc (f : Ref α) (m t : ℝ) :
    (target f m).a t = 2*m*f.X.v t^2 + 8*f.Y.v t^2 -
      2*freq (f.base.r t)*(target f m).x t := by
  simp only [target,Jet.add,squareJet,f.orbX,f.orbY]; ring

theorem faster (f : Ref α) (t : ℝ) : f.X.v t^2 + f.Y.v t^2 ≤ 4/3 := by
  have hr := f.base.low t
  have : 2/f.base.r t ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < f.base.r t)]; linarith
  linarith [f.vel t,f.caplo]
theorem xacc (f : Ref α) (s : ℝ) : |f.X.a s| ≤ 1 := by
  have hr := f.base.low s
  have rp : 0 < f.base.r s := by linarith
  have hh := f.pos s
  rw [f.base.sq] at hh
  have e : |f.X.x s| ≤ f.base.r s := by
    nlinarith [sq_abs (f.X.x s),sq_nonneg (f.Y.x s),abs_nonneg (f.X.x s)]
  have e3 : f.base.r s ≤ f.base.r s ^ 3 := by
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ f.base.r s^2-1) rp.le]
  rw [f.orbX, abs_mul,abs_neg,abs_of_nonneg (freq0 hr)]
  unfold freq
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < f.base.r s^3)]
  linarith

theorem xbound (f : Ref α) (ht : box t) :
    0.996 ≤ f.X.x t ∧ f.X.x t ≤ 1 ∧ |f.X.v t| ≤ t ∧ |lam f t| ≤ 0.081 := by
  have lo (u : ℝ) (hu : box u) : 0.996 ≤ f.X.x u := by
    have z := f.X.quadA hu.1 (fun s _ => xacc f s)
    rw [f.X0,f.Xv] at z
    linarith [abs_le.mp z,boxSq hu]
  have v := absInc f.X.dv ht.1 (fun s _ => xacc f s)
  rw [f.Xv,sub_zero,sub_zero,one_mul] at v
  refine ⟨lo t ht,?_,v,?_⟩
  · have b := f.X.quad (C:=0) ht.1 (by
      intro s hs; rw [f.orbX]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (freq0 (f.base.low s)))
        (by linarith [lo s (boxSub ht hs)]))
    rw [f.X0,f.Xv] at b
    linarith
  · have xp : 0 < f.X.x t := by linarith [lo t ht]
    unfold lam
    rw [abs_div, abs_of_pos xp,div_le_iff₀ xp]; linarith [lo t ht,ht.2]

theorem ybound (f : Ref α) (ht : box t) :
    |f.Y.x t| ≤ 1.16*t ∧ f.Y.v 0-0.58*t^2 ≤ f.Y.v t := by
  have z (u : ℝ) (hu : 0 ≤ u) : |f.Y.x u| ≤ 1.16*u := by
    have h := absInc f.Y.dx (m:=1.16) hu (by
      intro s _; nlinarith [faster f s,sq_abs (f.Y.v s),sq_nonneg (f.X.v s)])
    simpa [f.Y0] using h
  refine ⟨z t ht.1,?_⟩
  have b := slopeL f.Y.dv ht.1 (u:=0) (v:=-1.16) (by
    intro s hs
    have k := prodBound (show |-freq (f.base.r s)| ≤ 1 by
      rw [abs_neg,abs_of_nonneg (freq0 (f.base.low s))]; exact freq1 (f.base.low s)) (z s hs.1)
    rw [f.orbY]; linarith [abs_le.mp k])
  linarith

theorem fbound (f : Ref α) (hm : Miss m) (ht : box t) :
    0 ≤ (target f m).x t ∧ (target f m).x t ≤ 0.035 ∧
    6 ≤ (target f m).a t ∧ (target f m).a t ≤ 12 := by
  obtain ⟨xl,xu,xv,_⟩ := xbound f ht
  obtain ⟨y,yv⟩ := ybound f ht
  have mp := hm.1
  have h : 0 ≤ (target f m).x t ∧ (target f m).x t ≤ 0.035 := by
    simp only [target,Jet.add,squareJet]
    have h0 := sqBound y
    have hx : f.X.x t ^ 2 ≤ 1 := by nlinarith
    have p := mul_le_mul_of_nonneg_left hx mp
    constructor
    · positivity
    · nlinarith only [p,h0,hm.2,boxSq ht]
  refine ⟨h.1,h.2,?_⟩
  rw [tacc]
  have v : 0.99 ≤ f.Y.v t := by linarith [boxSq ht,f.Yv]
  have fe := freq0 (f.base.low t)
  have pp := mul_le_mul (freq1 (f.base.low t)) h.2 h.1 zero_le_one
  have xx := sqBound xv
  constructor
  · nlinarith only [v,pp,mul_nonneg mp (sq_nonneg (f.X.v t)),sq_nonneg (f.Y.v t-0.99)]
  · nlinarith only [mul_nonneg fe h.1,faster f t,sq_nonneg (f.X.v t),
      mul_le_mul_of_nonneg_right hm.2 (sq_nonneg (f.X.v t))]

theorem targetGrow (f : Ref α) (hm : Miss m) {a b : ℝ} (ha : 0 ≤ a) (hb : box b) (hab : a ≤ b) :
    3*(b^2-a^2) ≤ (target f m).x b - (target f m).x a := by
  have z := slopeL (target f m).dx hab (u:=0) (v:=6) (by
    intro s hs
    have k := slopeL (target f m).dv (ha.trans hs.1) (u:=6) (v:=0) (by
      intro u hu
      simpa using (fbound f hm (show box u from ⟨hu.1,hu.2.trans (hs.2.trans hb.2)⟩)).2.2.1)
    linarith [t1 f m])
  linarith

theorem targetLow (f : Ref α) (hm : Miss m) (ht : t ∈ Icc (0:ℝ) 0.04) :
    m + (4*(2-α)-0.01)*t^2 ≤ (target f m).x t := by
  have tb : box t := ⟨ht.1, by linarith [ht.2]⟩
  have ts : t^2 ≤ 0.0016 := by nlinarith [ht.1,ht.2]
  have v : f.Y.v 0 ≤ 1.16 := by nlinarith [faster f 0,sq_nonneg (f.X.v 0)]
  have y := slopeL (u:=f.Y.v 0 - 0.001) (v:=0) f.Y.dx ht.1 (by
    intro s hs
    have ss : s^2 ≤ 0.0016 := by nlinarith [hs.1,hs.2,ht.2]
    linarith [(ybound f (boxSub tb hs)).2])
  rw [f.Y0] at y
  have yy : (f.Y.v 0 - 0.001)*t ≤ f.Y.x t := by linarith
  have yy2 := pow_le_pow_left₀ (mul_nonneg (by linarith [f.Yv] : 0 ≤ f.Y.v 0 - 0.001) ht.1) yy 2
  have xx := f.X.quadA ht.1 (fun s _ => xacc f s)
  rw [f.X0,f.Xv] at xx
  have xx2 : 1-t^2 ≤ f.X.x t^2 := by nlinarith [abs_le.mp xx,sq_nonneg (f.X.x t-1)]
  simp only [target,Jet.add,squareJet]
  nlinarith only [yy2,mul_le_mul_of_nonneg_left xx2 hm.1,
    mul_le_mul_of_nonneg_right hm.2 (sq_nonneg t),
    mul_le_mul_of_nonneg_right v (sq_nonneg t),congrArg (fun z : ℝ => z*t^2) f.Ysq,sq_nonneg t]

def coeff (f : Ref α) (m t : ℝ) :=
  4*freq (f.base.r t) - 1.5/(f.base.r t)^5 * (target f m).x t - 4*(lam f t)^2
theorem coeffB (f : Ref α) (hm : Miss m) (ht : box t) : 3.8 ≤ coeff f m t ∧ coeff f m t ≤ 4 := by
  have h := f.base.y.quad (C:=2/3) ht.1 (by
    intro u _
    have hr := f.base.low u
    have i : 2/f.base.r u ≤ 2 := by rw [div_le_iff₀ (by linarith : 0 < f.base.r u)]; linarith
    rw [f.base.ode,f.cap]; linarith [f.caplo])
  rw [f.at0,f.still,f.base.sq] at h
  have hr := f.base.low t
  have rp : 0 < f.base.r t := by linarith
  have z := freqDiff hr (by norm_num : (1:ℝ) ≤ 1)
  rw [show freq 1 = 1 by norm_num [freq], abs_of_nonneg (by nlinarith : 0 ≤ f.base.r t^2-(1:ℝ)^2)] at z
  have e : 1.5/(f.base.r t)^5 ≤ 1.5 := by
    rw [div_le_iff₀ (by positivity : 0 < f.base.r t ^5)]
    linarith [pow_le_pow_left₀ zero_le_one hr 5]
  obtain ⟨fl,fu,_⟩ := fbound f hm ht
  unfold coeff
  constructor
  · linarith [abs_le.mp z,boxSq ht,sqBound (xbound f ht).2.2.2,
      mul_le_mul e fu fl (by norm_num)]
  · nlinarith [freq1 hr,mul_nonneg (by positivity : 0 ≤ 1.5/(f.base.r t)^5) fl]
end Encounter
end

/-! ## 5. Radial error at one time and at reflected times -/
noncomputable section
open Set Real
namespace Encounter

variable {α : ℝ} {o : Arc α} {t : ℝ}

theorem closeRad (f : Ref α) (ho : o.near) (ht : box t) :
    |(delta o f).x t| ≤ 0.38*o.p ∧ (delta o f).x 0 - 0.102*o.p ≤ (delta o f).x t ∧
    |(delta o f).v t| ≤ 1.34*o.p := by
  have pn := o.pn
  have ps := o.psq
  have low := o.rad0
  have cap := o.cap
  unfold Arc.near at ho
  unfold Arc.d at ps
  have small : o.p ≤ 0.65 := by nlinarith [o.unit,f.caplo]
  have bnd : o.b-α ≤ 0.65*o.p := by nlinarith
  have h0 : (delta o f).x 0 ≤ 0.265*o.p := by
    rw [d0]
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr ho)]
  have h1 : |(delta o f).v 0| ≤ 1.2*o.p := by
    rw [d1]; nlinarith [o.ang 0,sq_abs (o.y.v 0),abs_nonneg (o.y.v 0)]
  obtain ⟨s,hs,hm⟩ := mx (a:=0.08) ((delta o f).dx.ct.abs) (by norm_num)
  let m := |(delta o f).x s|
  have est (z : ℝ) (hz : box z) :
      |(delta o f).x z - (delta o f).x 0| ≤ 0.096*o.p + 0.0032*(m+1.3*o.p) := by
    have h := (delta o f).quadA (C:=m+1.3*o.p) hz.1 (by
      intro u hu
      have e : |(delta o f).x u| ≤ m := hm u (boxSub hz hu)
      linarith only [dacc o f u,e,bnd])
    have v := prodBound h1 (show |z| ≤ 0.08 by rw [abs_of_nonneg hz.1]; exact hz.2)
    have mn : 0 ≤ m := abs_nonneg _
    have k := mul_le_mul_of_nonneg_left (boxSq hz) (show 0 ≤ (m+1.3*o.p)/2 by positivity)
    rw [abs_le] at h v ⊢
    constructor <;> linarith only [k,h,v]
  have h00 : 0 ≤ (delta o f).x 0 := by rw [d0]; linarith
  have mm : m ≤ 0.38*o.p := by
    have k : m ≤ 0.265*o.p + (0.096*o.p + 0.0032*(m+1.3*o.p)) := by
      unfold m; rw [abs_le]; constructor <;> linarith only [h00,h0,abs_le.mp (est s hs),pn]
    linarith only [k,pn]
  refine ⟨(hm t ht).trans mm,by linarith only [abs_le.mp (est t ht),mm,pn],?_⟩
  have e := absInc (delta o f).dv (m:=1.68*o.p) ht.1 (by
    intro u hu
    have h : |(delta o f).x u| ≤ m := hm u (boxSub ht hu)
    linarith only [dacc o f u,h,bnd,mm])
  rw [abs_le] at h1 e ⊢
  constructor <;> nlinarith only [h1,e,mul_le_mul_of_nonneg_right ht.2 pn,pn]

theorem evenRad (f : Ref α) (ho : o.near) (ht : box t) :
    2*(o.y.x 0-1) - 0.023*o.d ≤ (delta o f).x t + (delta o.rev f).x t ∧
    |(delta o f).v t + (delta o.rev f).v t| ≤ 0.52*o.d := by
  let z := (delta o f).add (delta o.rev f)
  have z0 : z.x 0 = 2*(o.y.x 0-1) := by
    simp only [z,Jet.add,d0,Arc.rev,Jet.rev,neg_zero]; ring
  have z1 : z.v 0 = 0 := by simp [z,Jet.add,d1,Arc.rev,Jet.rev]
  have dn := o.nn
  have c0 := o.rad0
  have du : o.d = o.y.x 0 - 1 + (o.b-α) := rfl
  have cap := o.cap
  have a (s : ℝ) (hs : box s) : |z.a s| ≤ |z.x s| + 4.3*o.d := by
    have e {q : Arc α} (hq : q.near) :
        0 ≤ (delta q f).a s + freq (f.base.r s)*(delta q f).x s + 2*(q.b-α) ∧
        (delta q f).a s + freq (f.base.r s)*(delta q f).x s + 2*(q.b-α) ≤ 0.11*q.d := by
      have h := sqBound (closeRad f hq hs).1
      rw [dx] at h
      rw [da,dx]
      have b := invTaylor (q.low s) (f.base.low s)
      constructor <;> nlinarith only [b,h,q.psq,q.nn]
    have e1 := e ho
    have e2 := e ho.flip
    rw [Arc.rd,show o.rev.b=o.b by rfl] at e2
    have k := prodBound (show |freq (f.base.r s)| ≤ 1 by
      rw [abs_of_nonneg (freq0 (f.base.low s))]; exact freq1 (f.base.low s)) (le_refl |z.x s|)
    rw [abs_le] at k ⊢
    simp only [z,Jet.add] at k ⊢
    constructor <;> linarith only [e1,e2,k,dn,c0,du,cap]
  obtain ⟨s,hs,hm⟩ := mx (a:=0.08) z.dx.ct.abs (by norm_num)
  have k := z.quadA (C:=|z.x s|+4.3*o.d) hs.1 (by
    intro u hu
    exact (a u (boxSub hs hu)).trans (add_le_add_left (hm u (boxSub hs hu)) _))
  rw [z1,z0] at k
  have m : |z.x s| ≤ 2.1*o.d := by
    have kk := mul_le_mul_of_nonneg_left (boxSq hs) (show 0 ≤ (|z.x s|+4.3*o.d)/2 by positivity)
    have h : |z.x s| ≤ 2*o.d + (|z.x s|+4.3*o.d)/2*s^2 := by
      rw [abs_le]; constructor <;> linarith only [abs_le.mp k,c0,du,cap]
    linarith only [kk,h,dn]
  have h (u : ℝ) (hu : u ∈ Icc 0 t) : |z.a u| ≤ 6.4*o.d := by
    have e : |z.x u| ≤ |z.x s| := hm u (boxSub ht hu)
    linarith only [a u (boxSub ht hu),m,e]
  have u := z.quadA ht.1 h
  have v := absInc z.dv ht.1 h
  rw [z1,z0] at u
  rw [z1,sub_zero,sub_zero] at v
  change _ ≤ z.x t ∧ |z.v t| ≤ _
  constructor
  · nlinarith only [abs_le.mp u,mul_le_mul_of_nonneg_right (boxSq ht) dn,dn]
  · nlinarith only [v,mul_le_mul_of_nonneg_right ht.2 dn,dn]
end Encounter
end

/-! ## 6. The completed-square differential inequality -/
noncomputable section
open Set Real
namespace Encounter

variable {α t m : ℝ} {o p : Arc α}
-- The supporting-square inequality, valid at any instantaneous scale L.
def law (o p : Arc α) (q : Jet) (L t : ℝ) :=
  8/o.r t+8/p.r t-4*(o.b+p.b) + (o.y.x t-p.y.x t)*(freq (p.r t)-freq (o.r t)) -
  (freq (o.r t)+freq (p.r t)+2*L^2)*q.x t + 2*L*q.v t -
  4*L*(o.y.v t+p.y.v t)+4*L^2*(o.y.x t+p.y.x t)

structure Pair (o p : Arc α) (q : Jet) : Prop where
  upper : ∀ L t, q.a t ≤ law o p q L t
  coarse : ∀ t, q.a t ≤ 8*(2-α) - 2*((2-2/o.r t)+(2-2/p.r t))

theorem Pair.flip {q : Jet} (h : Pair o p q) : Pair o.rev p.rev q.rev := by
  constructor
  · intro L t
    have e := h.upper (-L) (-t)
    simp only [law,Arc.rev,Jet.rev] at e ⊢
    linarith only [e]
  · intro t; exact h.coarse (-t)
theorem Pair.shift {q : Jet} (h : Pair o p q) (s : ℝ) :
    Pair (o.shift s) (p.shift s) (q.shift s) :=
  ⟨fun L t => h.upper L (s+t),fun t => h.coarse (s+t)⟩

theorem exactLaw (f : Ref α) (m : ℝ) (ht : box t) :
    (target f m).a t = law f.base f.base (target f m) (lam f t) t := by
  have e := f.vel t
  have hx : f.X.x t ≠ 0 := by linarith [(xbound f ht).1]
  have hr : f.base.r t ≠ 0 := by linarith [f.base.low t]
  rw [tacc]
  simp only [law,f.cap,f.pos,f.deriv,target,Jet.add,squareJet,lam]
  field_simp
  field_simp at e
  nlinarith only [congrArg (fun z : ℝ => z * f.X.x t ^ 2) e]

def res (f : Ref α) (m : ℝ) (o : Arc α) (t : ℝ) :=
  -coeff f m t*(delta o f).x t - 4*(o.b-α) - 4*lam f t*(delta o f).v t +
    6*((delta o f).x t)^2
theorem estimate (f : Ref α) (hm : Miss m) (ht : box t) (o : Arc α) :
    8/o.r t - 8/f.base.r t - 4*(o.b-α) +
    (freq (f.base.r t)-freq (o.r t))*(target f m).x t -
    4*lam f t*(o.y.v t-f.base.y.v t)+4*lam f t^2*(o.y.x t-f.base.y.x t) +
    3*(o.y.x t - f.base.y.x t)^2 ≤ res f m o t := by
  have e := (invTaylor (o.low t) (f.base.low t)).2
  have g := mul_le_mul_of_nonneg_right (freqTaylor (o.low t) (f.base.low t)) (fbound f hm ht).1
  simp only [res,coeff,delta,Jet.sub,o.sq,f.base.sq]
  rw [show 8/o.r t=4*(2/o.r t) by ring, show 8/f.base.r t=4*(2/f.base.r t) by ring]
  linarith only [e,g]

theorem rangeCorr (f : Ref α) (o p : Arc α) (t : ℝ) :
    (o.y.x t-p.y.x t)*(freq (p.r t)-freq (o.r t)) ≤
    3*(o.y.x t-f.base.y.x t)^2 + 3*(p.y.x t-f.base.y.x t)^2 := by
  have h := freqDiff (p.low t) (o.low t)
  rw [← p.sq,← o.sq,abs_sub_comm (p.y.x t)] at h
  have k := (le_abs_self _).trans (prodBound (le_refl |o.y.x t-p.y.x t|) h)
  nlinarith only [k,sq_abs (o.y.x t-p.y.x t),sq_nonneg (o.y.x t+p.y.x t-2*f.base.y.x t)]

def pot (o p : Arc α) (f : Ref α) (t : ℝ) :=
  freq (o.r t)+freq (p.r t)+2*(lam f t)^2
theorem errorODE (f : Ref α) (hm : Miss m) (ht : box t) {q : Jet} (hp : Pair o p q) :
    let w := q.sub (target f m)
    w.a t ≤ 2*lam f t*w.v t - pot o p f t*w.x t + res f m o t + res f m p t := by
  have e := hp.upper (lam f t) t
  have g := exactLaw f m ht
  simp only [law,f.cap] at e g
  simp only [Jet.sub,pot]
  linarith only [e,g,estimate f hm ht o,estimate f hm ht p,rangeCorr f o p t]

theorem resSide (f : Ref α) (hm : Miss m) (ht : box t) (ho : o.near) :
    res f m o t ≤ 0.85*o.p := by
  have ⟨a,b,c⟩ := closeRad f ho ht
  rw [d0] at b
  obtain ⟨kl,ku⟩ := coeffB f hm ht
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ coeff f m t by linarith)
  have g := prodBound (xbound f ht).2.2.2 c
  have s := sqBound a
  have ps := o.psq
  unfold Arc.d at ps
  unfold res
  nlinarith only [k,abs_le.mp g,s,ps,o.cap,o.rad0,o.pn,
    mul_le_mul_of_nonneg_right ku o.pn,mul_le_mul_of_nonneg_right kl (sub_nonneg.mpr o.rad0)]

theorem resBoth (f : Ref α) (hm : Miss m) (ht : box t) (ho : o.near) :
    res f m o t + res f m o.rev t ≤ -5.5*o.d := by
  have ⟨a,b⟩ := evenRad f ho ht
  obtain ⟨kl,ku⟩ := coeffB f hm ht
  have k := mul_le_mul_of_nonneg_left a (show 0 ≤ coeff f m t by linarith)
  have g := prodBound (xbound f ht).2.2.2 b
  have s := sqBound (closeRad f ho ht).1
  have u := sqBound (closeRad f ho.flip ht).1
  rw [Arc.rp] at u
  have ps := o.psq
  have de : o.d = o.y.x 0-1+(o.b-α) := rfl
  unfold res
  rw [show o.rev.b = o.b by rfl]
  nlinarith only [k,abs_le.mp g,s,u,ps,de,o.cap,o.rad0,o.nn,
    mul_le_mul_of_nonneg_right ku o.nn,mul_le_mul_of_nonneg_right kl (sub_nonneg.mpr o.rad0)]

theorem potB (f : Ref α) (ht : box t) (o p : Arc α) :
    0 ≤ pot o p f t ∧ pot o p f t ≤ 2.02 := by
  unfold pot
  constructor
  · linarith [freq0 (o.low t),freq0 (p.low t),sq_nonneg (lam f t)]
  · linarith [freq1 (o.low t),freq1 (p.low t),sqBound (xbound f ht).2.2.2]

theorem potD (f : Ref α) (ht : box t) (ho : o.near) (hp : p.near) :
    |pot o p f t - pot o.rev p.rev f t| ≤ 1.14*(o.p+p.p) := by
  have h {u : Arc α} (hu : u.near) : |freq (u.r t)-freq (f.base.r t)| ≤ 0.57*u.p := by
    have z := freqDiff (u.low t) (f.base.low t)
    rw [←dx] at z
    linarith only [z,(closeRad f hu ht).1]
  have a := h ho.flip
  have b := h hp.flip
  rw [Arc.rp] at a b
  unfold pot
  rw [abs_le]; constructor <;> linarith only [abs_le.mp a,abs_le.mp b,abs_le.mp (h ho),abs_le.mp (h hp)]
end Encounter
end

/-! ## 7. A change of variables with a positive coefficient -/
noncomputable section
open Set Real
namespace Encounter

variable {α m t : ℝ} {o p : Arc α}
def B (t : ℝ) := 1-2*t^2
def U (w : Jet) (t : ℝ) := w.x t / B t
def J (f : Ref α) (w : Jet) (t : ℝ) :=
  (w.v t*B t + 4*t*w.x t)/f.X.x t^2
def K (f : Ref α) (o p : Arc α) (t : ℝ) :=
  (4 - 8*lam f t*t - pot o p f t*B t)/f.X.x t^2
def scale (f : Ref α) (t : ℝ) := B t/f.X.x t^2
def co (f : Ref α) (t : ℝ) := f.X.x t^2/(B t)^2
def DJ (f : Ref α) (w : Jet) (t : ℝ) :=
  (w.a t*B t+4*w.x t - 2*lam f t*(w.v t*B t+4*t*w.x t))/f.X.x t^2

theorem Bb (ht : box t) : 0.987 ≤ B t ∧ B t ≤ 1 := by
  unfold B; constructor <;> nlinarith [boxSq ht]
theorem Bp (ht : box t) : 0 < B t := by linarith [(Bb ht).1]
theorem Xp (f : Ref α) (ht : box t) : 0 < f.X.x t := by linarith [(xbound f ht).1]
theorem scaleB (f : Ref α) (ht : box t) :
    0.987 ≤ scale f t ∧ scale f t ≤ 1.01 ∧ 0.98 ≤ co f t ∧ co f t ≤ 1.04 := by
  have z := Xp f ht
  have b := Bp ht
  have xx := xbound f ht
  have bb := Bb ht
  unfold scale co
  rw [le_div_iff₀ (by positivity : 0 < f.X.x t ^ 2),div_le_iff₀ (by positivity : 0 < f.X.x t ^ 2),
    le_div_iff₀ (by positivity : 0 < B t ^ 2),div_le_iff₀ (by positivity : 0 < B t ^ 2)]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [xx.1,xx.2.1,bb.1,bb.2,z,b]

theorem KB (f : Ref α) (o p : Arc α) (ht : box t) : 0 ≤ K f o p t ∧ K f o p t ≤ 5 := by
  have x := Xp f ht
  have b := Bp ht
  have h := potB f ht o p
  have c := prodBound (xbound f ht).2.2.2 (show |t| ≤ 0.08 by rw [abs_of_nonneg ht.1]; exact ht.2)
  unfold K
  rw [le_div_iff₀ (by positivity : 0 < f.X.x t ^ 2),div_le_iff₀ (by positivity : 0 < f.X.x t ^ 2)]
  constructor <;> nlinarith only [abs_le.mp c,mul_le_mul h.2 (Bb ht).2 b.le (by norm_num),
    mul_nonneg h.1 b.le,(xbound f ht).1,x]

theorem KD (f : Ref α) (ht : box t) (ho : o.near) (hp : p.near) :
    |K f o p t - K f o.rev p.rev t| ≤ 1.2*(o.p+p.p) := by
  have a := scaleB f ht
  have e : K f o p t - K f o.rev p.rev t =
      -(pot o p f t - pot o.rev p.rev f t)*scale f t := by unfold K scale; ring
  rw [e,abs_mul,abs_neg,abs_of_nonneg (by linarith [a.1] : 0 ≤ scale f t)]
  have pn := add_nonneg o.pn p.pn
  exact (mul_le_mul (potD f ht ho hp) a.2.1 (by linarith [a.1]) (by positivity)).trans
    (by linarith only [pn])

theorem dB (t : ℝ) : HasDerivAt B (-4*t) t := by
  unfold B
  convert (((hasDerivAt_id' t).pow 2).const_mul 2).const_sub 1 using 1
  norm_num;ring
theorem uder (f : Ref α) (w : Jet) (ht : box t) :
    HasDerivAt (U w) (J f w t*co f t) t := by
  have b := Bp ht
  have x := Xp f ht
  unfold U
  convert (w.dx t).div (dB t) b.ne' using 1
  unfold J co
  field_simp; ring

theorem jder (f : Ref α) (w : Jet) (ht : box t) :
    HasDerivAt (J f w) (DJ f w t) t := by
  have x := Xp f ht
  unfold J
  convert (((w.dv t).mul (dB t)).add (((hasDerivAt_id' t).const_mul 4).mul (w.dx t))).div
    ((f.X.dx t).pow 2) (pow_ne_zero 2 x.ne') using 1
  unfold DJ lam
  norm_num; field_simp;ring

theorem Jineq (f : Ref α) (hm : Miss m) (ht : box t) {q : Jet} (h : Pair o p q) :
    let w := q.sub (target f m)
    DJ f w t ≤ K f o p t*w.x t + scale f t*(res f m o t + res f m p t) := by
  have d := mul_le_mul_of_nonneg_right (errorODE f hm ht h) (Bp ht).le
  have x := Xp f ht
  dsimp only [DJ,K,scale]
  field_simp
  linarith only [d]

theorem Urel (w : Jet) (ht : box t) : w.x t = B t*U w t := by
  unfold U; field_simp [(Bp ht).ne']

theorem Jone (f : Ref α) (hm : Miss m) (ht : box t) {q : Jet} (h : Pair o p q)
    (ho : o.near) (hp : p.near) :
    let w := q.sub (target f m)
    DJ f w t ≤ K f o p t*w.x t + 0.86*(o.p+p.p) := by
  have e := scaleB f ht
  have a := mul_le_mul_of_nonneg_left
    (add_le_add (resSide f hm ht ho) (resSide f hm ht hp)) (by linarith [e.1] : 0 ≤ scale f t)
  have b := mul_le_mul_of_nonneg_right e.2.1 (add_nonneg o.pn p.pn)
  dsimp only
  linarith only [Jineq f hm ht h,a,b,o.pn,p.pn]

theorem Jpair (f : Ref α) (hm : Miss m) (ht : box t) {q : Jet} (h : Pair o p q)
    (ho : o.near) (hp : p.near) :
    let w := q.sub (target f m)
    let z := q.rev.sub (target f m)
    DJ f w t + DJ f z t ≤ K f o p t*w.x t + K f o.rev p.rev t*z.x t - 2.7*(o.p+p.p)^2 := by
  have e := scaleB f ht
  have a := mul_le_mul_of_nonneg_left
    (add_le_add (resBoth f hm ht ho) (resBoth f hm ht hp)) (by linarith [e.1] : 0 ≤ scale f t)
  have b := mul_le_mul_of_nonneg_right e.1 (add_nonneg o.nn p.nn)
  dsimp only
  nlinarith only [Jineq f hm ht h,Jineq f hm ht h.flip,a,b,o.nn,p.nn,o.psq,p.psq,sq_nonneg (o.p-p.p)]
end Encounter
end

/-! ## 8. Short-time comparison for a coupled differential inequality -/
noncomputable section
open Set Real
namespace Encounter

-- One-dimensional comparison for a nonnegative coefficient and short time.
structure Fence (u j a c : Rf) (L : ℝ) : Prop where
  z : u 0 = 0
  z' : j 0 = 0
  du : ∀ t, box t → HasDerivAt u (j t*c t) t
  dj : ∀ t, box t → HasDerivAt j (a t) t
  b : ∀ t, box t → 0.98 ≤ c t ∧ c t ≤ 1.04
  le : ∀ t, box t → ∀ M : ℝ, 0 ≤ M → u t ≤ M → a t ≤ 5*M+L

variable {u j a c : Rf} {L t : ℝ}
theorem Fence.jmax (g : Fence u j a c L) (ht : box t) {M : ℝ} (mn : 0 ≤ M)
    (m : ∀ s, box s → u s ≤ M) : j t ≤ (5*M+L)*t := by
  have d := slopeOn (f:=j) (g:=a) (u:=5*M+L) (v:=0)
    (fun s hs => g.dj s (boxSub ht hs)) ht.1
    (by intro s hs; simpa using g.le s (boxSub ht hs) M mn (m s (boxSub ht hs)))
  linarith only [d,g.z']

theorem Fence.bound (g : Fence u j a c L) {P : ℝ} (pn : 0 ≤ P) (lp : L ≤ P) :
    ∀ s, box s → u s ≤ 0.004*P := by
  have ct : ContinuousOn u (Icc 0 0.08) :=
    fun s hs => (g.du s hs).continuousAt.continuousWithinAt
  obtain ⟨s,hs,h⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 0.08)) ct
  have sn : 0 ≤ u s := g.z ▸ (show u 0 ≤ u s from h (by constructor <;> norm_num))
  have m (r : ℝ) (hr : box r) : u r ≤ u s := h hr
  have v := slopeOn (f:=u) (g:=fun r => j r*c r) (u:=0) (v:=1.04*(5*u s+P))
    (fun r hr => g.du r (boxSub hs hr)) hs.1 (by
      intro r hr
      have b := g.b r (boxSub hs hr)
      have e : j r ≤ (5*u s+P)*r :=
        (g.jmax (boxSub hs hr) sn m).trans (mul_le_mul_of_nonneg_right (by linarith) hr.1)
      have k := mul_le_mul e b.2 (by linarith [b.1]) (mul_nonneg (by positivity) hr.1)
      linarith only [k])
  have k := mul_le_mul_of_nonneg_left (boxSq hs) (show 0 ≤ 5*u s+P by positivity)
  have q : u s ≤ 0.004*P := by linarith only [v,k,sn,g.z,pn]
  exact fun r hr => (m r hr).trans q

theorem Fence.inc (g : Fence u j a c L) {P s : ℝ} (pn : 0 ≤ P) (lp : L ≤ P)
    (hs : 0 ≤ s) (ht : box t) (hst : s ≤ t) :
    u t - u s ≤ 0.55*P*(t^2-s^2) := by
  have h := slopeOn (f:=u) (g:=fun r => j r*c r) (u:=0) (v:=1.1*P)
    (fun r hr => g.du r ⟨hs.trans hr.1,hr.2.trans ht.2⟩) hst (by
      intro r hr
      have r0 := hs.trans hr.1
      have rb : box r := ⟨r0,hr.2.trans ht.2⟩
      have b := g.b r rb
      have k := g.jmax rb (by positivity) (g.bound pn lp)
      have e : j r ≤ 1.02*P*r :=
        k.trans (mul_le_mul_of_nonneg_right (by linarith) r0)
      have m := mul_le_mul e b.2 (by linarith [b.1]) (by positivity)
      linarith only [m,mul_nonneg pn r0])
  linarith only [h]

theorem Fence.negative (g : Fence u j a c L) {P : ℝ} (pn : 0 ≤ P) (lp : L ≤ -2.6*P)
    (ht : box t) : u t ≤ -1.2*P*t^2 := by
  have m := g.bound (le_refl 0) (by linarith : L ≤ 0)
  have h := slopeOn (f:=u) (g:=fun r => j r*c r) (u:=0) (v:=-2.4*P)
    (fun r hr => g.du r (boxSub ht hr)) ht.1 (by
      intro r hr
      have rb := boxSub ht hr
      have b := g.b r rb
      have k := g.jmax rb (by norm_num) m
      have e : j r ≤ -2.6*P*r := k.trans (mul_le_mul_of_nonneg_right (by linarith) hr.1)
      have kl := mul_le_mul_of_nonneg_right e (by linarith [b.1] : 0 ≤ c r)
      have z := mul_le_mul_of_nonneg_left b.1 (mul_nonneg pn hr.1)
      linarith only [kl,z,mul_nonneg pn hr.1])
  linarith only [h,g.z]
end Encounter
end

/-! ## 9. Control of the two reflected trajectory errors -/
noncomputable section
open Set Real
namespace Encounter

variable {α m t : ℝ} {o p : Arc α} {q : Jet}

structure Start (o p : Arc α) (q : Jet) (m : ℝ) : Prop where
  eq : q.x 0 = m
  rest : q.v 0 = 0
  h : Pair o p q
  a : o.near
  b : p.near
  mm : Miss m
theorem Start.rev (h : Start o p q m) : Start o.rev p.rev q.rev m := by
  exact ⟨by simpa [Jet.rev] using h.eq, by simp [Jet.rev,h.rest],h.h.flip,h.a.flip,h.b.flip,h.mm⟩

theorem startOne (f : Ref α) (h : Start o p q m) :
    let w := q.sub (target f m)
    Fence (U w) (J f w) (DJ f w) (co f) (0.86*(o.p+p.p)) := by
  let w := q.sub (target f m)
  refine ⟨?_,?_,fun _ ht => uder f w ht,fun _ ht => jder f w ht,
    fun _ ht => (scaleB f ht).2.2,?_⟩
  · simp [U,Jet.sub,h.eq,t0]
  · simp [J,Jet.sub,h.rest,t1]
  · intro t ht M mn hu
    have ww : w.x t ≤ M := by
      rw [Urel w ht]
      exact (mul_le_mul_of_nonneg_left hu (Bp ht).le).trans ((mul_le_of_le_one_left mn (Bb ht).2))
    have k := KB f o p ht
    have z := mul_le_mul_of_nonneg_left ww k.1
    have e := mul_le_mul_of_nonneg_right k.2 mn
    exact (Jone f h.mm ht h.h h.a h.b).trans (add_le_add_left (z.trans e) _)

theorem oneBound (f : Ref α) (h : Start o p q m) (ht : box t) :
    U (q.sub (target f m)) t ≤ 0.004*(o.p+p.p) := by
  have n := add_nonneg o.pn p.pn
  exact (startOne f h).bound n (by linarith only [n]) t ht

theorem jointAux {x y a b M P : ℝ} (mn : 0 ≤ M) (pn : 0 ≤ P)
    (ha : 0 ≤ a ∧ a ≤ 5) (hb : 0 ≤ b ∧ b ≤ 5) (hd : |a-b| ≤ 1.2*P)
    (hx : x ≤ 0.004*P) (hy : y ≤ 0.004*P) (hs : x+y ≤ M) :
    a*x + b*y ≤ 5*M + 0.1*P^2 := by
  rcases le_total a b with l|l
  · have k := mul_le_mul_of_nonneg_left hs ha.1
    have u := mul_le_mul_of_nonneg_right ha.2 mn
    have g := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr l)
    nlinarith only [k,u,g,mul_le_mul_of_nonneg_right (abs_le.mp hd).1 pn,sq_nonneg P]
  · have k := mul_le_mul_of_nonneg_left hs hb.1
    have u := mul_le_mul_of_nonneg_right hb.2 mn
    have g := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr l)
    nlinarith only [k,u,g,mul_le_mul_of_nonneg_right (abs_le.mp hd).2 pn,sq_nonneg P]

theorem startBoth (f : Ref α) (h : Start o p q m) :
    let w := q.sub (target f m)
    let z := q.rev.sub (target f m)
    Fence (fun t => U w t + U z t) (fun t => J f w t + J f z t)
      (fun t => DJ f w t + DJ f z t) (co f) (-2.6*(o.p+p.p)^2) := by
  let w := q.sub (target f m)
  let z := q.rev.sub (target f m)
  refine ⟨by rw [(startOne f h).z,(startOne f h.rev).z,add_zero],
    by rw [(startOne f h).z',(startOne f h.rev).z',add_zero],?_,?_,
    fun _ ht => (scaleB f ht).2.2,?_⟩
  · intro t ht; rw [add_mul]; exact (uder f w ht).add (uder f z ht)
  · intro t ht; exact (jder f w ht).add (jder f z ht)
  · intro t ht M mn hu
    have pn := add_nonneg o.pn p.pn
    have k := Jpair f h.mm ht h.h h.a h.b
    have gb {r : Jet} {A : ℝ} (an : 0 ≤ A) (a : U r t ≤ A) : r.x t ≤ A := by
      rw [Urel r ht]
      exact (mul_le_mul_of_nonneg_left a (Bp ht).le).trans (mul_le_of_le_one_left an (Bb ht).2)
    have g : w.x t + z.x t ≤ M := by
      rw [Urel w ht,Urel z ht,←mul_add]
      exact (mul_le_mul_of_nonneg_left hu (Bp ht).le).trans (mul_le_of_le_one_left mn (Bb ht).2)
    have l := oneBound f h.rev ht
    rw [Arc.rp,Arc.rp] at l
    have v := jointAux mn pn (KB f o p ht) (KB f o.rev p.rev ht) (KD f ht h.a h.b)
      (gb (by positivity) (oneBound f h ht)) (gb (by positivity) l) g
    change DJ f w t + DJ f z t ≤ _
    change DJ f w t + DJ f z t ≤ _ at k
    linarith only [k,v]

theorem oneGrowth (f : Ref α) (h : Start o p q m) {s : ℝ}
    (hs : 0 ≤ s) (ht : box t) (hst : s ≤ t) :
    U (q.sub (target f m)) t - U (q.sub (target f m)) s ≤ 0.55*(o.p+p.p)*(t^2-s^2) := by
  have n := add_nonneg o.pn p.pn
  exact (startOne f h).inc n (by linarith only [n]) hs ht hst

theorem bothBound (f : Ref α) (h : Start o p q m) (ht : box t) :
    U (q.sub (target f m)) t + U (q.rev.sub (target f m)) t ≤ -1.2*(o.p+p.p)^2*t^2 :=
  (startBoth f h).negative (sq_nonneg _) le_rfl ht
end Encounter
end

/-! ## 10. Allowing the two sample times to be unequally spaced -/
noncomputable section
open Set Real
namespace Encounter

theorem asymmetry {a b h u v z P : ℝ} (ha : box a) (hb : box b) (ah : a ≤ h) (ab : a+b=2*h)
    (pn : 0 ≤ P) (u1 : u ≤ 0.55*P*a^2) (u2 : u ≤ 0.004*P)
    (both : u+v ≤ -1.2*P^2*a^2) (inc : z-v ≤ 0.55*P*(b^2-a^2))
    (near : 3*(h^2-a^2) < B a*u) :
    B a*u + B b*z ≤ -12*(h-a)^2 := by
  have a0 := ha.1
  have H : 0 ≤ h-a := by linarith
  have nn : 0 ≤ h^2-a^2 := by nlinarith
  have up : 0 < u := pos_of_mul_pos_right (by linarith only [near,nn] : 0 < B a*u) (Bp ha).le
  have e := mul_le_of_le_one_left up.le (Bb ha).2
  have z1 : 3*(h^2-a^2) < 0.55*P*a^2 := by linarith
  have d : b^2-a^2 = 4*h*(h-a) := by rw [show b=2*h-a by linarith]; ring
  have bn : 0 ≤ b^2-a^2 := by rw [d]; exact mul_nonneg (by linarith) H
  have g : b^2-a^2 ≤ 0.8*P*a^2 := by
    nlinarith only [d,z1,mul_nonneg a0 H,mul_nonneg pn (sq_nonneg a)]
  have a1 : 0 < a := by
    by_contra! az
    rw [show a=0 by linarith] at z1
    nlinarith
  have d2 : h-a ≤ 0.1*P*a := by
    apply le_of_mul_le_mul_right _ a1
    nlinarith only [z1,sq_nonneg (h-a),mul_nonneg pn (sq_nonneg a)]
  have d3 := pow_le_pow_left₀ H d2 2
  have sw : B a*u + B b*z = B b*(u+z)+2*(b^2-a^2)*u := by unfold B; ring
  rw [sw]
  have c := mul_le_mul_of_nonneg_left (add_le_add both inc) (Bp hb).le
  have y := mul_le_mul_of_nonneg_right (Bb hb).1 (mul_nonneg (sq_nonneg P) (sq_nonneg a))
  have x := mul_le_mul_of_nonneg_right (Bb hb).2 (mul_nonneg pn bn)
  have t := mul_le_mul_of_nonneg_left u2 bn
  nlinarith only [c,x,y,t,d3,mul_le_mul_of_nonneg_left g pn,mul_nonneg (sq_nonneg P) (sq_nonneg a)]

variable {α m a b h : ℝ} {o p : Arc α} {q : Jet}

theorem twoTargets (f : Ref α) (hm : Miss m) (ha : box a) (hb : box b)
    (ah : a ≤ h) (ab : a+b=2*h) :
    let F := target f m
    F.x a + F.x b ≤ 2*F.x h + 12*(h-a)^2 := by
  let F := target f m
  have bh : h ≤ b := by linarith
  have d (u v : ℝ) (un : 0 ≤ u) (vt : box v) (uv : u ≤ v) :
      F.v v - F.v u ≤ 12*(v-u) := by
    have e := slope (u:=12) (v:=0) F.dv uv (by
      intro s hs
      simpa using (fbound f hm (show box s from ⟨un.trans hs.1,hs.2.trans vt.2⟩)).2.2.2)
    linarith
  have l := slopeL (u:=F.v h-12*h) (v:=12) F.dx ah (by
    intro s hs; linarith [d s h (ha.1.trans hs.1) ⟨ha.1.trans ah,bh.trans hb.2⟩ hs.2])
  have r := slope (u:=F.v h-12*h) (v:=12) F.dx bh (by
    intro s hs; linarith [d h s (ha.1.trans ah) ⟨(ha.1.trans ah).trans hs.1,hs.2.trans hb.2⟩ hs.1])
  change F.x a + F.x b ≤ 2*F.x h + 12*(h-a)^2
  rw [show b=2*h-a by linarith] at r ⊢
  linarith only [l,r]

theorem nearResult (f : Ref α) (s : Start o p q m) (ha : box a) (hb : box b)
    (ah : a ≤ h) (ab : a+b=2*h) :
    min (q.x a) (q.x (-b)) ≤ (target f m).x h := by
  let w := q.sub (target f m)
  let z := q.rev.sub (target f m)
  have hn := ha.1.trans ah
  have ht : box h := ⟨hn,by linarith [hb.2]⟩
  by_contra! contra
  obtain ⟨ea,eb⟩ := lt_min_iff.mp contra
  have ia := oneGrowth f s (le_refl 0) ha ha.1
  rw [(startOne f s).z] at ia
  have ib := oneGrowth f s.rev ha.1 hb (by linarith)
  rw [Arc.rp,Arc.rp] at ib
  have xx : B a*U w a = q.x a - (target f m).x a := (Urel w ha).symm
  have yy : B b*U z b = q.x (-b) - (target f m).x b := (Urel z hb).symm
  have loss := asymmetry ha hb ah ab (add_nonneg o.pn p.pn)
    (show U w a ≤ 0.55*(o.p+p.p)*a^2 by simp only [sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at ia; exact ia)
    (oneBound f s ha) (bothBound f s ha) ib (by
      rw [xx]; linarith [targetGrow f s.mm ha.1 ht ah])
  change B a*U w a + B b*U z b ≤ _ at loss
  rw [xx,yy] at loss
  linarith only [loss,ea,eb,twoTargets f s.mm ha hb ah ab]
end Encounter
end

/-! ## 11. Closest approach, far radii, and boundary cases -/
noncomputable section
open Set Real
namespace Encounter

variable {α m a b h : ℝ} {o p : Arc α} {q : Jet}
theorem farRad (ho : ¬o.near) (ht : a ∈ Icc (0:ℝ) 0.04) :
    0.01 ≤ 2-2/o.r a := by
  have e := o.y.quadL (C:=-1) ht.1 (by
    intro s _
    rw [o.ode]
    have l : 1 ≤ 2/o.r s := by
      rw [le_div_iff₀ (by linarith [o.low s] : 0 < o.r s)]; linarith [o.high s]
    linarith [o.unit])
  have d := o.ang 0
  have a2 : a^2 ≤ 0.0016 := by nlinarith [ht.1,ht.2]
  unfold Arc.near at ho
  have k : 1.03 ≤ o.y.x a := by
    nlinarith only [e,d,a2,ho,sq_nonneg (o.y.v 0 + 1.5*a)]
  rw [o.sq] at k
  have z : 1.01 ≤ o.r a := by nlinarith [o.low a]
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < o.r a)]
  linarith

theorem gapSide (f : Ref α) (hq : Pair o p q) (hm : Miss m) (q0 : q.x 0=m) (q1 : q.v 0=0)
    (ha : 0 ≤ a) (ah : a ≤ h) (ab : a+b=2*h) (hb : h ≤ 0.04) :
    min (q.x a) (q.x (-b)) ≤ (target f m).x h := by
  by_cases both : o.near ∧ p.near
  · exact nearResult f ⟨q0,q1,hq,both.1,both.2,hm⟩
      ⟨ha,by linarith⟩ ⟨by linarith,by linarith⟩ ah ab
  apply le_trans (min_le_left _ _)
  have e := q.quad (C:=8*(2-α)-0.02) ha (by
    intro s hs
    have sl : s ∈ Icc (0:ℝ) 0.04 := ⟨hs.1,hs.2.trans (ah.trans hb)⟩
    have z (r : Arc α) : 0 ≤ 2-2/r.r s := by
      have h := r.low s
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < r.r s)];linarith
    by_cases h : o.near
    · have n : ¬p.near := fun x => both ⟨h,x⟩
      linarith only [hq.coarse s,farRad n sl,z o]
    · linarith only [hq.coarse s,farRad h sl,z p])
  rw [q0,q1] at e
  have l : a^2 ≤ h^2 := pow_le_pow_left₀ ha ah 2
  linarith only [e,targetLow f hm (show h ∈ Icc (0:ℝ) 0.04 from ⟨ha.trans ah,hb⟩),
    mul_le_mul_of_nonneg_left l (by linarith [f.caphi] : (0:ℝ) ≤ 4*(2-α)-0.01)]

theorem center (f : Ref α) (hq : Pair o p q) (hm : Miss m) (q0 : q.x 0=m) (q1 : q.v 0=0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=2*h) (ht : h ≤ 0.04) :
    min (q.x a) (q.x (-b)) ≤ (target f m).x h := by
  rcases le_total a h with ah|ah
  · exact gapSide f hq hm q0 q1 ha ah ab ht
  · have e := gapSide (a:=b) (b:=a) f hq.flip hm (by simpa [Jet.rev] using q0)
      (by simp [Jet.rev,q1]) hb (by linarith) (by linarith) ht
    simpa [Jet.rev,min_comm] using e

theorem meet (f : Ref α) (hq : Pair o p q) (positive : ∀ t, 0 ≤ q.x t)
    {l r : ℝ} (gap : r-l=2*h) (ht : h ∈ Icc (0:ℝ) 0.04)
    (hm : Miss m) (inside : ∃ s ∈ Icc l r, q.x s ≤ m) :
    min (q.x l) (q.x r) ≤ (target f m).x h := by
  obtain ⟨s,hs,hsm⟩ := inside
  obtain ⟨t,hts,hmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc l r).Nonempty from ⟨s,hs⟩)
    q.dx.ct.continuousOn
  have tsmall : q.x t ≤ m := (show q.x t ≤ q.x s from hmin hs).trans hsm
  have tmiss : Miss (q.x t) := ⟨positive _,tsmall.trans hm.2⟩
  have z : m ≤ (target f m).x h := by
    have e := targetGrow f hm (le_refl 0) ⟨ht.1,by linarith [ht.2]⟩ ht.1
    rw [t0] at e
    nlinarith
  rcases hts.1.eq_or_lt with e|e
  · exact (min_le_left _ _).trans (by rw [e]; exact tsmall.trans z)
  rcases hts.2.eq_or_lt with g|g
  · exact (min_le_right _ _).trans (by rw [←g]; exact tsmall.trans z)
  have hl : IsLocalMin q.x t := by
    filter_upwards [Icc_mem_nhds e g] with u hu
    exact hmin hu
  have c := center (a:=r-t) (b:=t-l) f (hq.shift t) tmiss (by simp [Jet.shift])
    (by simpa [Jet.shift] using hl.hasDerivAt_eq_zero (q.dx t))
    (by linarith) (by linarith) (by linarith) ht.2
  simp only [Jet.shift,show t+(r-t)=r by ring,show t+-(t-l)=l by ring] at c
  rw [min_comm]
  refine c.trans ?_
  simp only [target,Jet.add,squareJet]
  exact add_le_add_left (mul_le_mul_of_nonneg_right tsmall (sq_nonneg _)) _
end Encounter
end

/-! ## 12. Derivation from Cartesian Newtonian dynamics and conserved quantities -/
noncomputable section
open Set Real
namespace Encounter

-- A trajectory in arbitrary Cartesian coordinates. The radius is in units of R,
-- b = R/a, and alpha = R/a_max. The angular momentum floor is h^2 >= 2-b.
structure Orbit (α : ℝ) where
  i : Jet
  j : Jet
  k : Jet
  r : Rf
  b : ℝ
  cap : α ≤ b
  lo : ∀ t, 0 < r t
  geom : ∀ t, (i.x t)^2 + (j.x t)^2 + (k.x t)^2 = r t ^ 2
  newton : ∀ t, i.a t = -freq (r t)*i.x t ∧ j.a t = -freq (r t)*j.x t ∧ k.a t = -freq (r t)*k.x t
  energy : ∀ t, (i.v t)^2 + (j.v t)^2 + (k.v t)^2 = 2/r t-b
  momentum : ∀ t, 2-b ≤
    (i.x t*j.v t-j.x t*i.v t)^2 + (i.x t*k.v t-k.x t*i.v t)^2 +
      (j.x t*k.v t-k.x t*j.v t)^2
  elliptic : b ≤ 1

def sq3 (x y z : Jet) := ((squareJet x 1).add (squareJet y 1)).add (squareJet z 1)
variable {α : ℝ}
def distSq (u v : Orbit α) := sq3 (u.i.sub v.i) (u.j.sub v.j) (u.k.sub v.k)
theorem distNN (u v : Orbit α) (t : ℝ) : 0 ≤ (distSq u v).x t := by
  simp only [distSq,sq3,squareJet,Jet.add]; positivity

namespace Orbit
variable (u : Orbit α)
theorem radial_id (t : ℝ) :
    (u.i.x t*u.i.v t+u.j.x t*u.j.v t+u.k.x t*u.k.v t)^2 ≤
    2*u.r t-u.b*(u.r t)^2-(2-u.b) := by
  have h : ((u.i.x t)^2 + (u.j.x t)^2 + (u.k.x t)^2) *
      ((u.i.v t)^2 + (u.j.v t)^2 + (u.k.v t)^2) = 2*u.r t-u.b*(u.r t)^2 := by
    rw [u.geom,u.energy];field_simp [(u.lo t).ne']
  linarith only [h,u.momentum t]

theorem exterior (ha : 2/3 ≤ α) (t : ℝ) : 1 ≤ u.r t ∧ u.r t ≤ 2 := by
  have h := u.radial_id t
  have k : 0 ≤ (u.r t-1)*(2-u.b*(u.r t+1)) := by
    linarith only [h,sq_nonneg (u.i.x t*u.i.v t+u.j.x t*u.j.v t+u.k.x t*u.k.v t)]
  have bu := u.elliptic
  have bl := u.cap
  have rp := u.lo t
  constructor
  · by_contra! c
    have g : 0 < 2-u.b*(u.r t+1) := by nlinarith [mul_le_mul_of_nonneg_right bu rp.le]
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr c) g).not_ge k
  · by_contra! c
    have g : 2-u.b*(u.r t+1) < 0 := by nlinarith
    exact (mul_neg_of_pos_of_neg (by linarith) g).not_ge k

def arc (ha : 2/3 ≤ α) : Arc α where
  y := sq3 u.i u.j u.k
  r := u.r
  b := u.b
  cap := u.cap
  unit := u.elliptic
  low t := (u.exterior ha t).1
  high t := (u.exterior ha t).2
  sq t := by simpa [sq3,Jet.add,squareJet] using u.geom t
  ode t := by
    obtain ⟨i,j,k⟩ := u.newton t
    simp only [sq3,Jet.add,squareJet,i,j,k]
    have h : freq (u.r t)*((u.i.x t)^2+(u.j.x t)^2+(u.k.x t)^2) = 1/u.r t := by
      rw [u.geom];unfold freq;field_simp [(u.lo t).ne']
    linarith only [h,u.energy t,show 2/u.r t = 2*(1/u.r t) by ring]
  ang t := by
    have h := (u.exterior ha t).1
    have g : 0 ≤ (u.r t)^2-1 := by nlinarith
    have b := mul_le_mul_of_nonneg_right (ha.trans u.cap) g
    simp only [sq3,Jet.add,squareJet]
    linarith only [u.radial_id t,u.geom t,b,sq_nonneg (u.r t-1)]

theorem radialDist (v : Orbit α) (t : ℝ) : (u.r t-v.r t)^2 ≤ (distSq u v).x t := by
  have h : 0 < u.r t * v.r t := mul_pos (u.lo t) (v.lo t)
  apply le_of_mul_le_mul_left _ h
  have k := congrArg (fun z : ℝ => (v.r t)^2*z) (u.geom t)
  have l := congrArg (fun z : ℝ => (u.r t)^2*z) (v.geom t)
  have e := congrArg (fun z : ℝ => (u.r t*v.r t)*z) (u.geom t)
  have d := congrArg (fun z : ℝ => (u.r t*v.r t)*z) (v.geom t)
  simp only [distSq,sq3,Jet.add,Jet.sub,squareJet]
  linarith only [k,l,e,d,sq_nonneg (v.r t*u.i.x t-u.r t*v.i.x t),
    sq_nonneg (v.r t*u.j.x t-u.r t*v.j.x t),sq_nonneg (v.r t*u.k.x t-u.r t*v.k.x t)]

theorem lawProof (v : Orbit α) (ha : 2/3 ≤ α) (L t : ℝ) :
    (distSq u v).a t ≤ law (u.arc ha) (v.arc ha) (distSq u v) L t := by
  obtain ⟨ui,uj,uk⟩ := u.newton t
  obtain ⟨vi,vj,vk⟩ := v.newton t
  have e := u.energy t
  have d := v.energy t
  simp only [distSq,law,arc,sq3,Jet.add,Jet.sub,squareJet,ui,uj,uk,vi,vj,vk]
  rw [show 8/u.r t=4*(2/u.r t) by ring,show 8/v.r t=4*(2/v.r t) by ring]
  linarith only [e,d,sq_nonneg (u.i.v t+v.i.v t-L*(u.i.x t+v.i.x t)),
    sq_nonneg (u.j.v t+v.j.v t-L*(u.j.x t+v.j.x t)),
    sq_nonneg (u.k.v t+v.k.v t-L*(u.k.x t+v.k.x t))]
end Orbit

theorem forceRad {r l : ℝ} (hr : 1 ≤ r) (hl : 1 ≤ l) (hu : r ≤ 2) (hv : l ≤ 2) :
    (r^2-l^2)*(freq l-freq r)-(freq r+freq l)*(r-l)^2 ≤
      2*((2-2/r)+(2-2/l)) := by
  have rp : 0 < r := by linarith
  have lp : 0 < l := by linarith
  have e : (r-l)^2 ≤ r-1 + (l-1) := by
    rcases le_total l r with c|c <;> nlinarith
  have f : r+l ≤ 2*r*l := by nlinarith
  have g : r-1+(l-1) ≤ (r-1)*l+(l-1)*r := by nlinarith
  unfold freq
  rw [show (r^2-l^2)*(1/l^3-1/r^3)-(1/r^3+1/l^3)*(r-l)^2 =
    2*(r-l)^2*(r+l)/(r^2*l^2) by field_simp;ring]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg (r-l)),
    mul_le_mul_of_nonneg_right (e.trans g) (mul_pos rp lp).le]

theorem dynamics (u v : Orbit α) (ha : 2/3 ≤ α) : Pair (u.arc ha) (v.arc ha) (distSq u v) := by
  refine ⟨u.lawProof v ha,?_⟩
  intro t
  have g := u.lawProof v ha 0 t
  have ⟨r,R⟩ := u.exterior ha t
  have ⟨l,L⟩ := v.exterior ha t
  have d := mul_le_mul_of_nonneg_left (u.radialDist v t) (add_nonneg (freq0 r) (freq0 l))
  simp only [law,(u.arc ha).sq,(v.arc ha).sq] at g
  change (distSq u v).a t ≤ 8*(2-α) - 2*((2-2/u.r t)+(2-2/v.r t))
  simp only [Orbit.arc] at g
  rw [show 8/u.r t=4*(2/u.r t) by ring,show 8/v.r t=4*(2/v.r t) by ring] at g
  linarith only [g,forceRad r l R L,d,u.cap,v.cap]

theorem physical (f : Ref α) (u v : Orbit α) {l r h m : ℝ} (gap : r-l = 2*h)
    (ht : h ∈ Icc (0:ℝ) 0.04) (hm : Miss m)
    (inside : ∃ s ∈ Icc l r, (distSq u v).x s ≤ m) :
    min ((distSq u v).x l) ((distSq u v).x r) ≤ (target f m).x h :=
  meet f (dynamics u v f.caplo) (distNN u v) gap ht hm inside

#print axioms physical
end Encounter
end

/-! ## 13. Kepler's equation, its inverse and two derivatives -/
noncomputable section
open Set Real
namespace Encounter

structure Limits (α : ℝ) : Prop where
  low : 2/3 ≤ α
  high : α ≤ 1

def meanAn (α x : ℝ) := x - (1-α)*sin x
namespace Limits
variable {α : ℝ} (c : Limits α)
include c
theorem pos : 0 < α := by linarith [c.low]
theorem mono : StrictMono (meanAn α) := by
  intro x y xy
  have h := abs_le.mp (Real.abs_sin_sub_sin_le y x)
  rw [abs_of_pos (sub_pos.mpr xy)] at h
  have d := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr c.high)
  unfold meanAn
  nlinarith only [d,mul_pos c.pos (sub_pos.mpr xy)]

theorem surj : Function.Surjective (meanAn α) := by
  intro x
  have g (z : ℝ) : |meanAn α z-z| ≤ 1 := by
    unfold meanAn
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr c.high)]
    exact (mul_le_mul_of_nonneg_left (abs_sin_le_one z) (sub_nonneg.mpr c.high)).trans
      (by linarith [c.pos])
  obtain ⟨y,_,h⟩ := intermediate_value_Icc (show x-1 ≤ x+1 by linarith)
    (show Continuous (meanAn α) by unfold meanAn; fun_prop).continuousOn
    (show x ∈ Icc (meanAn α (x-1)) (meanAn α (x+1)) from
      ⟨by linarith [abs_le.mp (g (x-1))],by linarith [abs_le.mp (g (x+1))]⟩)
  exact ⟨y,h⟩
end Limits

variable {α : ℝ}
def iso (c : Limits α) : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (meanAn α) c.mono c.surj
def E (c : Limits α) (t : ℝ) := (iso c).symm ((√α)^3*t)
def rad (c : Limits α) (t : ℝ) := (1-(1-α)*cos (E c t))/α
def Axx (c : Limits α) (t : ℝ) := (cos (E c t)-(1-α))/α
def Ayy (c : Limits α) (t : ℝ) := √(2-α)/√α * sin (E c t)
def Axv (c : Limits α) (t : ℝ) := -sin (E c t)/(√α * rad c t)
def Ayv (c : Limits α) (t : ℝ) := √(2-α)*cos (E c t)/rad c t
variable (c : Limits α)

theorem kepler (t : ℝ) : meanAn α (E c t) = (√α)^3*t :=
  (iso c).apply_symm_apply _
theorem Ezero : E c 0 = 0 := by
  apply c.mono.injective
  rw [kepler];simp [meanAn]
theorem Eneg (t : ℝ) : E c (-t) = -E c t := by
  apply c.mono.injective
  rw [kepler]
  have h := kepler c t
  unfold meanAn at h ⊢;rw [sin_neg];linarith

theorem radlow (t : ℝ) : 1 ≤ rad c t := by
  unfold rad
  rw [le_div_iff₀ c.pos]; nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (E c t)) (sub_nonneg.mpr c.high)]
theorem rp (t : ℝ) : 0 < rad c t := by linarith [radlow c t]
theorem rz : rad c 0 = 1 := by
  unfold rad;rw [Ezero,cos_zero];field_simp [c.pos.ne'];ring

theorem eder : D (E c) (fun t => √α / rad c t) := by
  intro t
  have mp : HasDerivAt (meanAn α) (1-(1-α)*cos (E c t)) (E c t) :=
    (hasDerivAt_id' _).sub ((hasDerivAt_sin _).const_mul _)
  have inv : HasDerivAt (iso c).symm (1-(1-α)*cos (E c t))⁻¹ ((√α)^3*t) := by
    apply HasDerivAt.of_local_left_inverse (f:=meanAn α) (iso c).symm.continuous.continuousAt mp
    · have h := rp c t
      unfold rad at h
      rw [lt_div_iff₀ c.pos] at h
      exact ne_of_gt (by simpa using h)
    · exact Filter.Eventually.of_forall fun z => (iso c).apply_symm_apply z
  have h := inv.comp t ((hasDerivAt_id' t).const_mul ((√α)^3))
  convert h using 1 <;> try rfl
  have p := c.pos
  dsimp only [rad]
  rw [pow_succ,Real.sq_sqrt p.le,div_div_eq_mul_div]
  ring

theorem rder : D (rad c) (fun t => (1-α)*sin (E c t)/(√α*rad c t)) := by
  intro t
  have h := ((((eder c t).cos).const_mul (1-α)).const_sub 1).div_const α
  convert h using 1 <;> try rfl
  have k := Real.sqrt_pos.mpr c.pos
  have a := c.pos
  have r := rp c t
  field_simp
  nlinarith only [congrArg (fun z : ℝ => (1-α)*sin (E c t)*z) (sq_sqrt a.le)]

theorem xder : D (Axx c) (Axv c) := by
  intro t
  convert (((eder c t).cos).sub_const (1-α)).div_const α using 1 <;> try rfl
  have k := Real.sqrt_pos.mpr c.pos
  have a := c.pos
  have r := rp c t
  unfold Axv
  field_simp
  nlinarith only [congrArg (fun z : ℝ => sin (E c t)*z) (sq_sqrt a.le)]
theorem yder : D (Ayy c) (Ayv c) := by
  intro t
  convert ((eder c t).sin).const_mul (√(2-α)/√α) using 1 <;> try rfl
  have k := Real.sqrt_pos.mpr c.pos
  have r := rp c t
  unfold Ayv
  field_simp
theorem xder2 : D (Axv c) (fun t => -freq (rad c t)*Axx c t) := by
  intro t
  have k := Real.sqrt_pos.mpr c.pos
  have a := c.pos
  have r := rp c t
  have h := ((eder c t).sin.neg).div ((rder c t).const_mul (√α)) (mul_pos k r).ne'
  convert h using 1 <;> try rfl
  unfold freq Axx
  have id : α*rad c t = 1-(1-α)*cos (E c t) := by unfold rad;field_simp
  field_simp
  simp only [sq_sqrt a.le, Pi.neg_apply]
  nlinarith only [congrArg (fun z : ℝ => α*z*cos (E c t)) id,
    congrArg (fun z : ℝ => α*(1-α)*z) (sin_sq_add_cos_sq (E c t))]
theorem yder2 : D (Ayv c) (fun t => -freq (rad c t)*Ayy c t) := by
  intro t
  have k := Real.sqrt_pos.mpr c.pos
  have a := c.pos
  have r := rp c t
  have h := ((eder c t).cos.const_mul (√(2-α))).div (rder c t) r.ne'
  convert h using 1 <;> try rfl
  unfold freq Ayy
  have id : α*rad c t = 1-(1-α)*cos (E c t) := by unfold rad;field_simp
  field_simp
  rw [sq_sqrt a.le]
  nlinarith only [congrArg (fun z : ℝ => z*√(2-α)*sin (E c t)) id]
end Encounter
end

/-! ## 14. Constructing exact Kepler ellipses in space -/
noncomputable section
open Set Real
namespace Encounter

variable {α : ℝ} (c : Limits α)
theorem ellipse (t : ℝ) : Axx c t ^2 + Ayy c t ^2 = rad c t ^2 := by
  have a := c.pos
  have g : 0 ≤ 2-α := by linarith [c.high]
  unfold Axx Ayy rad
  rw [mul_pow, div_pow (√(2-α)),sq_sqrt g,sq_sqrt a.le,sin_sq]
  field_simp;ring

theorem vis (t : ℝ) : Axv c t ^2 + Ayv c t ^2 = 2/rad c t-α := by
  have a := c.pos
  have g : 0 ≤ 2-α := by linarith [c.high]
  have r := rp c t
  unfold Axv Ayv
  rw [div_pow,div_pow,mul_pow,mul_pow,sq_sqrt g,sq_sqrt a.le,neg_sq,sin_sq]
  field_simp
  unfold rad; field_simp;ring

theorem areal (t : ℝ) : Axx c t * Ayv c t - Ayy c t * Axv c t = √(2-α) := by
  have a := c.pos
  have k := sqrt_pos.mpr a
  have r := rp c t
  unfold Axx Ayy Axv Ayv
  field_simp
  simp only [sq_sqrt a.le,sin_sq]
  unfold rad;field_simp;ring

def refX : Jet := ⟨Axx c,Axv c,fun t => -freq (rad c t)*Axx c t,xder c,xder2 c⟩
def refY : Jet := ⟨Ayy c,Ayv c,fun t => -freq (rad c t)*Ayy c t,yder c,yder2 c⟩

def Jet.times (g : Jet) (a : ℝ) : Jet :=
  ⟨fun t => a*g.x t,fun t => a*g.v t,fun t => a*g.a t,fun t => (g.dx t).const_mul a,
    fun t => (g.dv t).const_mul a⟩
theorem scaleLaw {u v x y z : ℝ} (h : x^2+z^2=1) (k : y^2=1) :
    (x*u)^2+(y*v)^2+(z*u)^2 = u^2+v^2 := by
  linarith only [congrArg (fun r : ℝ => r*u^2) h,congrArg (fun r : ℝ => r*v^2) k]
def fly (x y z : ℝ) (h : x^2+z^2=1) (k : y^2=1) : Orbit α where
  i := (refX c).times x
  j := (refY c).times y
  k := (refX c).times z
  r := rad c
  b := α
  cap := le_rfl
  lo := rp c
  elliptic := c.high
  geom t := (scaleLaw h k).trans (ellipse c t)
  energy t := (scaleLaw h k).trans (vis c t)
  newton t := by
    simp only [refX,refY,Jet.times]
    refine ⟨?_,?_,?_⟩ <;> ring
  momentum t := by
    have m := areal c t
    have g : (√(2-α))^2 = 2-α := sq_sqrt (by linarith [c.high])
    simp only [refX,refY,Jet.times]
    have e : (x*Axx c t*(y*Ayv c t)-y*Ayy c t*(x*Axv c t))^2 +
        (x*Axx c t*(z*Axv c t)-z*Axx c t*(x*Axv c t))^2 +
        (y*Ayy c t*(z*Axv c t)-z*Axx c t*(y*Ayv c t))^2 =
        (x^2+z^2)*y^2*(Axx c t*Ayv c t-Ayy c t*Axv c t)^2 := by ring
    rw [e,h,k,m,g,one_mul,one_mul]

def canonical : Ref α where
  base := (fly c 1 1 0 (by norm_num) (by norm_num)).arc c.low
  cap := rfl
  X := refX c
  Y := refY c
  at0 := by
    have h := ((fly c 1 1 0 (by norm_num) (by norm_num)).arc c.low).sq 0
    exact h.trans (show rad c 0^2=1 by rw [rz];norm_num)
  still := by
    simp [Orbit.arc,sq3,Jet.add,squareJet,fly,Jet.times,refX,refY,Axv,Ayy,Ezero]
  X0 := by
    change Axx c 0=1
    unfold Axx;rw [Ezero,cos_zero]; field_simp [c.pos.ne'];ring
  Xv := by simp [refX,Axv,Ezero]
  Y0 := by simp [refY,Ayy,Ezero]
  Yv := by
    simp only [refY,Ayv,Ezero,cos_zero,rz,mul_one,div_one]
    nlinarith [sq_sqrt (by linarith [c.high] : 0 ≤ 2-α),sqrt_nonneg (2-α),c.high]
  Ysq := by
    simp only [refY,Ayv,Ezero,cos_zero,rz,mul_one,div_one]
    exact sq_sqrt (by linarith [c.high])
  orbX _ := rfl
  orbY _ := rfl
  pos t := by simp [Orbit.arc,sq3,Jet.add,squareJet,fly,Jet.times]
  vel := vis c
  deriv t := by
    simp only [Orbit.arc,sq3,Jet.add,squareJet,fly,Jet.times]; ring
  caplo := c.low
  caphi := c.high

theorem targetFormula (m t : ℝ) : (target (canonical c) m).x t = m*Axx c t^2+4*Ayy c t^2 := rfl
theorem evenTarget (m t : ℝ) : (target (canonical c) m).x (-t) = (target (canonical c) m).x t := by
  simp [targetFormula,Axx,Ayy,Eneg,cos_neg,sin_neg]

#print axioms canonical
end Encounter
end

/-! ## 15. The attaining configuration and the universal maximum -/
noncomputable section
open Set Real
namespace Encounter

variable {α : ℝ}
-- m denotes the miss distance here. Earlier comparison lemmas used its square.
def gateSq (c : Limits α) (h m : ℝ) := m^2*Axx c h^2 + 4*Ayy c h^2
def small (m : ℝ) := m ∈ Icc (0:ℝ) 0.01
def short (h : ℝ) := h ∈ Icc (0:ℝ) 0.04
theorem small.miss {m : ℝ} (hm : small m) : Miss (m^2) :=
  ⟨sq_nonneg _,by nlinarith [hm.1,hm.2]⟩

def candidates (α h m : ℝ) : Set ℝ :=
  {z | ∃ (u v : Orbit α) (l r : ℝ), r-l=2*h ∧
      (∃ t ∈ Icc l r, (distSq u v).x t ≤ m^2) ∧ z = min ((distSq u v).x l) ((distSq u v).x r)}

theorem gate_upper (c : Limits α) (u v : Orbit α) {l r h m : ℝ} (gap : r-l=2*h)
    (ht : short h) (hm : small m) (inside : ∃ t ∈ Icc l r, (distSq u v).x t ≤ m^2) :
    min ((distSq u v).x l) ((distSq u v).x r) ≤ gateSq c h m :=
  physical (canonical c) u v gap ht hm.miss inside

theorem attaining_pair (c : Limits α) {m : ℝ} (hm : small m) :
    ∃ u v : Orbit α, ∀ t, (distSq u v).x t = gateSq c t m := by
  let x := √(1-(m/2)^2)
  have g : x^2 = 1-(m/2)^2 := sq_sqrt (by nlinarith [hm.1,hm.2])
  refine ⟨fly c x 1 (m/2) (by linarith) (by norm_num),
    fly c x (-1) (-(m/2)) (by nlinarith) (by norm_num),?_⟩
  intro t
  simp only [distSq,sq3,Jet.add,Jet.sub,squareJet,fly,Jet.times,refX,refY,gateSq]
  ring

theorem gate_zero (c : Limits α) (m : ℝ) : gateSq c 0 m = m^2 := t0 (canonical c) _
theorem gate_neg (c : Limits α) (h m : ℝ) : gateSq c (-h) m = gateSq c h m :=
  evenTarget c _ _

theorem gate_minimum (c : Limits α) {m h : ℝ} (hm : small m) (ht : short h) :
    ∀ t ∈ Icc (-h) h, m^2 + 3*t^2 ≤ gateSq c t m := by
  have k (t : ℝ) (l : 0 ≤ t) (u : t ≤ h) : m^2+3*t^2 ≤ gateSq c t m := by
    have b := targetGrow (canonical c) hm.miss (le_refl 0) (show box t from ⟨l,by linarith [ht.2]⟩) l
    rw [t0] at b
    change _ ≤ (target (canonical c) (m^2)).x t
    linarith only [b]
  intro t z
  rcases le_total 0 t with l|l
  · exact k t l z.2
  · have e := k (-t) (by linarith) (by linarith [z.1])
    rw [gate_neg,neg_sq] at e; exact e

theorem sharp (c : Limits α) {m h : ℝ} (ht : short h) (hm : small m) :
    IsGreatest (candidates α h m) (gateSq c h m) := by
  constructor
  · obtain ⟨u,v,hv⟩ := attaining_pair c hm
    refine ⟨u,v,-h,h,by ring,⟨0,⟨by linarith [ht.1],ht.1⟩,?_⟩,?_⟩
    · rw [hv,gate_zero]
    · rw [hv,hv,gate_neg,min_self]
  · rintro z ⟨u,v,l,r,gap,hit,rfl⟩
    exact gate_upper c u v gap ht hm hit

#print axioms gate_upper
#print axioms attaining_pair
#print axioms gate_minimum
#print axioms sharp
end Encounter
end

/-! ## 16. The least upper bound with a strict axis cap -/
noncomputable section
open Set Real
namespace Encounter

open Filter Topology
variable {α β m h : ℝ}

def Orbit.relax (o : Orbit β) (h : α ≤ β) : Orbit α :=
  ⟨o.i,o.j,o.k,o.r,o.b,h.trans o.cap,o.lo,o.geom,o.newton,o.energy,o.momentum,o.elliptic⟩

def openCandidates (α h m : ℝ) : Set ℝ :=
  {z | ∃ (u v : Orbit α) (l r : ℝ), α < u.b ∧ α < v.b ∧ r-l=2*h ∧
      (∃ t ∈ Icc l r, (distSq u v).x t ≤ m^2) ∧ z = min ((distSq u v).x l) ((distSq u v).x r)}

theorem relax (ab : α < β) : candidates β h m ⊆ openCandidates α h m := by
  rintro _ ⟨u,v,l,r,gap,hit,rfl⟩
  exact ⟨u.relax ab.le,v.relax ab.le,l,r,ab.trans_le u.cap,ab.trans_le v.cap,gap,hit,rfl⟩

noncomputable def rootAt (h β : ℝ) : ℝ := by
  classical
  exact if d : Limits β then E d h else 0

theorem rootEq (d : Limits β) (h : ℝ) : rootAt h β = E d h := by
  unfold rootAt;rw [dif_pos d]

theorem rootLimit (c : Limits α) (lt : α < 1) (h : ℝ) :
    Tendsto (rootAt h) (𝓝[>] α) (𝓝 (E c h)) := by
  have lim : Tendsto (fun β : ℝ => (√β)^3*h) (𝓝[>] α) (𝓝 ((√α)^3*h)) := by
    exact (show Continuous (fun β : ℝ => (√β)^3*h) by fun_prop).continuousWithinAt
  have lin (x : ℝ) : Tendsto (fun β => meanAn β x) (𝓝[>] α) (𝓝 (meanAn α x)) := by
    exact (show Continuous (fun β => meanAn β x) by unfold meanAn;fun_prop).continuousWithinAt
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have e := c.mono hx
    rw [kepler] at e
    filter_upwards [Ioc_mem_nhdsGT lt,(lin x).eventually_lt lim e] with β hb hn
    have d : Limits β := ⟨c.low.trans hb.1.le,hb.2⟩
    rw [rootEq d]
    exact d.mono.lt_iff_lt.mp (by rw [kepler];exact hn)
  · intro x hx
    have e := c.mono hx
    rw [kepler] at e
    filter_upwards [Ioc_mem_nhdsGT lt,lim.eventually_lt (lin x) e] with β hb hn
    have d : Limits β := ⟨c.low.trans hb.1.le,hb.2⟩
    rw [rootEq d]
    exact d.mono.lt_iff_lt.mp (by rw [kepler];exact hn)

def value (h m β : ℝ) :=
  m^2*((cos (rootAt h β)-(1-β))/β)^2 + 4*(√(2-β)/√β * sin (rootAt h β))^2

theorem valueEq (c : Limits α) (h m : ℝ) : value h m α = gateSq c h m := by
  unfold value; rw [rootEq c];rfl

theorem valueLimit (c : Limits α) (lt : α < 1) (h m : ℝ) :
    Tendsto (value h m) (𝓝[>] α) (𝓝 (gateSq c h m)) := by
  let d := rootLimit c lt h
  have rc := (Real.continuous_cos.tendsto _).comp d
  have rs := (Real.continuous_sin.tendsto _).comp d
  have i : Tendsto (fun β : ℝ => β) (𝓝[>] α) (𝓝 α) := nhdsWithin_le_nhds
  have s := (rc.sub (tendsto_const_nhds (x:=(1:ℝ)) |>.sub i)).div i c.pos.ne'
  have y := (((tendsto_const_nhds (x:=(2:ℝ)) |>.sub i).sqrt).div i.sqrt
    (Real.sqrt_ne_zero'.mpr c.pos)).mul rs
  exact ((s.pow 2).const_mul (m^2)).add ((y.pow 2).const_mul (4:ℝ))

theorem strictCap (c : Limits α) (lt : α < 1) (ht : short h) (hm : small m) :
    IsLUB (openCandidates α h m) (gateSq c h m) := by
  constructor
  · rintro z ⟨u,v,l,r,_,_,gap,hit,rfl⟩
    exact gate_upper c u v gap ht hm hit
  · intro z hz
    apply le_of_tendsto (valueLimit c lt h m)
    filter_upwards [Ioc_mem_nhdsGT lt] with β hb
    have d : Limits β := ⟨c.low.trans hb.1.le,hb.2⟩
    rw [valueEq d]
    exact hz (relax hb.1 (sharp d ht hm).1)

#print axioms strictCap
end Encounter
end

/-! ## 17. Polynomial enclosures for sine and cosine -/
noncomputable section
open Set Real
namespace Encounter

-- Alternating Taylor bounds obtained by repeated differentiation on x >= 0.
theorem cos0 (x : ℝ) (_h : 0 ≤ x) : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one x)

theorem sin1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x)-sin x := by
  let q : Rf := fun x => (x)-sin x
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨1-cos t,?_,cos0 t ht.1⟩
    unfold q
    convert (hasDerivAt_id' t).sub (hasDerivAt_sin t) using 1 <;> try rfl
  simpa [q] using h

theorem cos2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cos x-(1-x^2/2) := by
  let q : Rf := fun x => cos x-(1-x^2/2)
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨(t)-sin t,?_,sin1 t ht.1⟩
    unfold q
    convert (hasDerivAt_cos t).sub ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem sin3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sin x-(x-x^3/6) := by
  let q : Rf := fun x => sin x-(x-x^3/6)
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨cos t-(1-t^2/2),?_,cos2 t ht.1⟩
    unfold q
    convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem cos4 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1-x^2/2+x^4/24)-cos x := by
  let q : Rf := fun x => (1-x^2/2+x^4/24)-cos x
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨sin t-(t-t^3/6),?_,sin3 t ht.1⟩
    unfold q
    convert (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24)).sub (hasDerivAt_cos t) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem sin5 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x-x^3/6+x^5/120)-sin x := by
  let q : Rf := fun x => (x-x^3/6+x^5/120)-sin x
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨(1-t^2/2+t^4/24)-cos t,?_,cos4 t ht.1⟩
    unfold q
    convert (((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add (((hasDerivAt_id' t).pow 5).div_const 120)).sub (hasDerivAt_sin t) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem cos6 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ cos x-(1-x^2/2+x^4/24-x^6/720) := by
  let q : Rf := fun x => cos x-(1-x^2/2+x^4/24-x^6/720)
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨(t-t^3/6+t^5/120)-sin t,?_,sin5 t ht.1⟩
    unfold q
    convert (hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24)).sub (((hasDerivAt_id' t).pow 6).div_const 720)) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem sin7 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sin x-(x-x^3/6+x^5/120-x^7/5040) := by
  let q : Rf := fun x => sin x-(x-x^3/6+x^5/120-x^7/5040)
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨cos t-(1-t^2/2+t^4/24-t^6/720),?_,cos6 t ht.1⟩
    unfold q
    convert (hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add (((hasDerivAt_id' t).pow 5).div_const 120)).sub (((hasDerivAt_id' t).pow 7).div_const 5040)) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem cos8 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (1-x^2/2+x^4/24-x^6/720+x^8/40320)-cos x := by
  let q : Rf := fun x => (1-x^2/2+x^4/24-x^6/720+x^8/40320)-cos x
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨sin t-(t-t^3/6+t^5/120-t^7/5040),?_,sin7 t ht.1⟩
    unfold q
    convert (((((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add (((hasDerivAt_id' t).pow 4).div_const 24)).sub (((hasDerivAt_id' t).pow 6).div_const 720)).add (((hasDerivAt_id' t).pow 8).div_const 40320)).sub (hasDerivAt_cos t) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h

theorem sin9 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (x-x^3/6+x^5/120-x^7/5040+x^9/362880)-sin x := by
  let q : Rf := fun x => (x-x^3/6+x^5/120-x^7/5040+x^9/362880)-sin x
  have h : q 0 ≤ q x := by
    apply grow hx
    intro t ht
    refine ⟨(1-t^2/2+t^4/24-t^6/720+t^8/40320)-cos t,?_,cos8 t ht.1⟩
    unfold q
    convert (((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 3).div_const 6)).add (((hasDerivAt_id' t).pow 5).div_const 120)).sub (((hasDerivAt_id' t).pow 7).div_const 5040)).add (((hasDerivAt_id' t).pow 9).div_const 362880)).sub (hasDerivAt_sin t) using 1 <;> try rfl
    norm_num <;> ring
  simpa [q] using h
end Encounter
end

/-! ## 18. Rational enclosures for the Earth specialization -/
noncomputable section
open Set Real
namespace Encounter

-- All constants below are exact rationals. Time is measured in sqrt(R³/μ).
namespace Earth
def R : ℝ := 6371
def mu : ℝ := 398600.4418
def α : ℝ := R/9000
def h : ℝ := 30 * √(mu/R^3)
def m : ℝ := 1.5/R
theorem lim : Limits α := by constructor <;> norm_num [α,R]
theorem lt : α < 1 := by norm_num [α,R]
theorem sm : small m := by constructor <;> norm_num [m,R]
theorem hs : h^2 = 900*mu/R^3 := by
  unfold h;rw [mul_pow,sq_sqrt (by norm_num [mu,R] : 0 ≤ mu/R^3)];ring
theorem hp : 0 < h := by unfold h mu R;positivity
theorem sh : short h := by
  refine ⟨hp.le,?_⟩
  have g := hs
  norm_num [R,mu] at g
  nlinarith

def M : ℝ := (√α)^3*h
def left : ℝ := 0.031335162943318
def right : ℝ := 0.031335162943319

theorem bracketM : 0.022183311539628 < M ∧ M < 0.0221833115396282 := by
  have id : M^2 = 900*mu/9000^3 := by
    unfold M
    rw [mul_pow,←pow_mul,mul_comm (3:ℕ) 2,pow_mul,sq_sqrt lim.pos.le,hs]
    norm_num [α,R,mu]
  have mp : 0 < M := by unfold M; have := lim.pos; have := hp; positivity
  norm_num [mu] at id
  constructor <;> nlinarith

theorem leftSin : 0.0313300352351513 < sin left ∧ sin left < 0.0313300352351514 := by
  have x : 0 ≤ left := by norm_num [left]
  have a := sin7 left x
  have b := sin9 left x
  norm_num [left] at a b ⊢
  constructor <;> linarith only [a,b]
theorem rightSin : sin right < 0.0313300352351524 := by
  have e := sin9 right (by norm_num [right])
  norm_num [right] at e ⊢
  linarith only [e]
theorem bracketE : left < E lim h ∧ E lim h < right := by
  have a := kepler lim h
  change meanAn α (E lim h) = M at a
  constructor
  · apply lim.mono.lt_iff_lt.mp
    rw [a]
    unfold meanAn α R
    linarith only [bracketM.1,leftSin.1,show left=0.031335162943318 by rfl]
  · apply lim.mono.lt_iff_lt.mp
    rw [a]
    unfold meanAn α R
    linarith only [bracketM.2,rightSin,show right=0.031335162943319 by rfl]

theorem si : 0.031330035235150 ≤ sin (E lim h) ∧ sin (E lim h) ≤ 0.031330035235153 := by
  have z := Real.abs_sin_sub_sin_le (E lim h) left
  rw [abs_of_pos (sub_pos.mpr bracketE.1)] at z
  have d : right-left = 0.000000000000001 := by norm_num [left,right]
  constructor <;> linarith only [d,abs_le.mp z,bracketE.2,leftSin]
theorem cs : 0.99950909395170 ≤ cos (E lim h) ∧ cos (E lim h) ≤ 0.99950909395172 := by
  have ep : 0 ≤ E lim h := le_trans (by norm_num [left]) bracketE.1.le
  have eu : E lim h ≤ 0.04 := le_trans bracketE.2.le (by norm_num [right])
  have cp : 0 < cos (E lim h) := by nlinarith [cos2 (E lim h) ep]
  have k := sin_sq_add_cos_sq (E lim h)
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.031330035235150) si.1 2
  have q := pow_le_pow_left₀ (by linarith [si.1] : 0 ≤ sin (E lim h)) si.2 2
  constructor <;> nlinarith only [p,q,k,cp]

def G : ℝ := √(R^2*gateSq lim h m)
theorem dimensional :
    R^2*gateSq lim h m =
    1.5^2*((cos (E lim h)-(1-α))/α)^2 + 4*R*(18000-R)*sin (E lim h)^2 := by
  unfold gateSq Axx Ayy
  rw [mul_pow (√(2-α)/√α),div_pow (√(2-α)),sq_sqrt (by linarith [lim.high] : 0 ≤ 2-α),sq_sqrt lim.pos.le]
  have k : R^2*m^2 = 1.5^2 := by norm_num [R,m]
  have f : R^2*((2-α)/α) = R*(18000-R) := by norm_num [α,R]
  linarith only [congrArg (fun z : ℝ => z*((cos (E lim h)-(1-α))/α)^2) k,
    congrArg (fun z : ℝ => z*sin (E lim h)^2) f]

theorem certified : 539.346101650 < G ∧ G < 539.346101651 := by
  have xb : 0.9993065210430 ≤ (cos (E lim h)-(1-α))/α ∧
      (cos (E lim h)-(1-α))/α ≤ 0.9993065210432 := by
    rw [le_div_iff₀ lim.pos,div_le_iff₀ lim.pos]
    constructor <;> linarith only [cs.1,cs.2,show α=6371/9000 by rfl]
  have d := dimensional
  unfold R at d
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.9993065210430) xb.1 2
  have b := pow_le_pow_left₀ (by linarith [xb.1] : 0 ≤ (cos (E lim h)-(1-α))/α) xb.2 2
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.031330035235150) si.1 2
  have f := pow_le_pow_left₀ (by linarith [si.1] : 0 ≤ sin (E lim h)) si.2 2
  unfold G R
  rw [lt_sqrt (by norm_num),sqrt_lt' (by norm_num)]
  constructor <;> linarith only [a,b,e,f,d]

#print axioms certified
end Earth
end Encounter
end

/-! ## 19. Dimensional form and the rounding counterexample -/
noncomputable section
open Set Real
namespace Encounter

open Filter Topology
namespace Earth
-- A dimensional distance in km, given squared separation in normalized units.
def km (z : ℝ) := √(R^2*z)
theorem kmMono : Monotone km := by
  intro a b h
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (sq_nonneg R))

theorem closed :
    IsGreatest (km '' candidates α h m) G := by
  have a := sharp lim sh sm
  refine ⟨⟨_,a.1,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact kmMono (a.2 hz)

theorem strict :
    IsLUB (km '' openCandidates α h m) G := by
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact kmMono ((strictCap lim lt sh sm).1 hz)
  · intro z hz
    have k : Tendsto (fun β => km (value h m β)) (𝓝[>] α) (𝓝 G) :=
      ((valueLimit lim lt h m).const_mul (R^2)).sqrt
    apply le_of_tendsto k
    filter_upwards [Ioc_mem_nhdsGT lt] with β hb
    have d : Limits β := ⟨lim.low.trans hb.1.le,hb.2⟩
    exact hz ⟨gateSq d h m,relax hb.1 (sharp d sh sm).1,by rw [valueEq d]⟩

-- Explicitly quantifies over two independent orbits and times in seconds.
def rate : ℝ := √(mu/R^3)
def distanceKm (u v : Orbit α) (s : ℝ) := km ((distSq u v).x (s*rate))
theorem encounter (u v : Orbit α) (s : ℝ)
    (pass : ∃ t ∈ Icc s (s+60), distanceKm u v t ≤ 1.5) :
    min (distanceKm u v s) (distanceKm u v (s+60)) ≤ G := by
  obtain ⟨t,ht,he⟩ := pass
  have p : 0 ≤ rate := sqrt_nonneg _
  have rr : 0 < R := by norm_num [R]
  have ss : (distSq u v).x (t*rate) ≤ m^2 := by
    unfold distanceKm km at he
    have k := (sqrt_le_iff.mp he).2
    unfold m;rw [div_pow,le_div_iff₀ (by positivity : 0 < R^2)]
    linarith only [k]
  have g := gate_upper lim u v (l:=s*rate) (r:=(s+60)*rate)
    (by change (s+60)*rate-s*rate=2*(30*rate);ring) sh sm
    ⟨t*rate,⟨mul_le_mul_of_nonneg_right ht.1 p,mul_le_mul_of_nonneg_right ht.2 p⟩,ss⟩
  have k := kmMono g
  rw [kmMono.map_min] at k
  exact k

-- A strict counterexample to rounding down to 539.346 km.
theorem rounding :
    ∃ (u v : Orbit α) (l r : ℝ), α < u.b ∧ α < v.b ∧ r-l=2*h ∧
      (∃ t ∈ Icc l r, (distSq u v).x t ≤ m^2) ∧
      539.346 < km (min ((distSq u v).x l) ((distSq u v).x r)) := by
  by_contra bad
  have k : G ≤ 539.346 := by
    apply strict.2
    rintro _ ⟨_,⟨u,v,l,r,hu,hv,gap,hit,rfl⟩,rfl⟩
    exact le_of_not_gt (fun hh => bad ⟨u,v,l,r,hu,hv,gap,hit,hh⟩)
  linarith [certified.1]

theorem encounter539 :
    539.346101650 < G ∧ G < 539.346101651 ∧
    IsGreatest (km '' candidates α h m) G ∧
    IsLUB (km '' openCandidates α h m) G ∧
    (∀ (u v : Orbit α) (s : ℝ),
      (∃ t ∈ Icc s (s+60), distanceKm u v t ≤ 1.5) →
      min (distanceKm u v s) (distanceKm u v (s+60)) ≤ G) :=
  ⟨certified.1,certified.2,closed,strict,encounter⟩

#print axioms encounter539
#print axioms rounding
end Earth
end Encounter
end

/-! ## 20. Nonattainment when the semimajor-axis cap is strict -/
noncomputable section
open Set Real
namespace Encounter
private theorem strictOffset {a b h u v z P : ℝ} (ap : 0 < a) (pp : 0 < P) (ha : box a) (hb : box b) (ah : a ≤ h) (ab : a+b=2*h)
    (pn : 0 ≤ P) (u1 : u ≤ 0.55*P*a^2) (u2 : u ≤ 0.004*P)
    (both : u+v ≤ -1.2*P^2*a^2) (inc : z-v ≤ 0.55*P*(b^2-a^2))
    (near : 3*(h^2-a^2) ≤ B a*u) :
    B a*u + B b*z < -12*(h-a)^2 := by
  have a0 := ha.1
  have H : 0 ≤ h-a := by linarith
  have nn : 0 ≤ h^2-a^2 := by nlinarith
  have up : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith only [near,nn] : 0 ≤ B a*u) (Bp ha)
  have e := mul_le_of_le_one_left up (Bb ha).2
  have z1 : 3*(h^2-a^2) ≤ 0.55*P*a^2 := by linarith
  have d : b^2-a^2 = 4*h*(h-a) := by rw [show b=2*h-a by linarith]; ring
  have bn : 0 ≤ b^2-a^2 := by rw [d]; exact mul_nonneg (by linarith) H
  have g : b^2-a^2 ≤ 0.8*P*a^2 := by
    nlinarith only [d,z1,mul_nonneg a0 H,mul_nonneg pn (sq_nonneg a)]
  have a1 := ap
  have d2 : h-a ≤ 0.1*P*a := by
    apply le_of_mul_le_mul_right _ a1
    nlinarith only [z1,sq_nonneg (h-a),mul_nonneg pn (sq_nonneg a)]
  have d3 := pow_le_pow_left₀ H d2 2
  have sw : B a*u + B b*z = B b*(u+z)+2*(b^2-a^2)*u := by unfold B; ring
  rw [sw]
  have c := mul_le_mul_of_nonneg_left (add_le_add both inc) (Bp hb).le
  have y := mul_le_mul_of_nonneg_right (Bb hb).1 (mul_nonneg (sq_nonneg P) (sq_nonneg a))
  have x := mul_le_mul_of_nonneg_right (Bb hb).2 (mul_nonneg pn bn)
  have t := mul_le_mul_of_nonneg_left u2 bn
  nlinarith only [c,x,y,t,d3,mul_le_mul_of_nonneg_left g pn,mul_pos (pow_pos pp 2) (pow_pos ap 2)]

variable {α m a b h : ℝ} {o p : Arc α} {q : Jet}
private theorem strictNear (ap : 0 < a) (bo : α < o.b) (f : Ref α) (s : Start o p q m) (ha : box a) (hb : box b)
    (ah : a ≤ h) (ab : a+b=2*h) :
    min (q.x a) (q.x (-b)) < (target f m).x h := by
  let w := q.sub (target f m)
  let z := q.rev.sub (target f m)
  have hn := ha.1.trans ah
  have ht : box h := ⟨hn,by linarith [hb.2]⟩
  by_contra! contra
  obtain ⟨ea,eb⟩ := le_min_iff.mp contra
  have ia := oneGrowth f s (le_refl 0) ha ha.1
  rw [(startOne f s).z] at ia
  have ib := oneGrowth f s.rev ha.1 hb (by linarith)
  rw [Arc.rp,Arc.rp] at ib
  have xx : B a*U w a = q.x a - (target f m).x a := (Urel w ha).symm
  have yy : B b*U z b = q.x (-b) - (target f m).x b := (Urel z hb).symm
  have pp : 0 < o.p + p.p := add_pos_of_pos_of_nonneg (sqrt_pos.mpr (by unfold Arc.d;linarith [o.rad0])) p.pn
  have loss := strictOffset ap pp ha hb ah ab (add_nonneg o.pn p.pn)
    (show U w a ≤ 0.55*(o.p+p.p)*a^2 by simp only [sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at ia; exact ia)
    (oneBound f s ha) (bothBound f s ha) ib (by
      rw [xx]; linarith [targetGrow f s.mm ha.1 ht ah])
  change B a*U w a + B b*U z b < _ at loss
  rw [xx,yy] at loss
  linarith only [loss,ea,eb,twoTargets f s.mm ha hb ah ab]
theorem farther (ho : ¬o.near) (ht : a ∈ Icc (0:ℝ) 0.04) :
    0.011 ≤ 2-2/o.r a := by
  have e := o.y.quadL (C:=-1) ht.1 (by
    intro s _
    rw [o.ode]
    have l : 1 ≤ 2/o.r s := by
      rw [le_div_iff₀ (by linarith [o.low s] : 0 < o.r s)]; linarith [o.high s]
    linarith [o.unit])
  have d := o.ang 0
  have a2 : a^2 ≤ 0.0016 := by nlinarith [ht.1,ht.2]
  unfold Arc.near at ho
  have k : 1.03 ≤ o.y.x a := by
    nlinarith only [e,d,a2,ho,sq_nonneg (o.y.v 0 + 1.5*a)]
  rw [o.sq] at k
  have z : 1.01 ≤ o.r a := by nlinarith [o.low a]
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < o.r a)]
  linarith

private theorem strictSide (bo : α < o.b) (f : Ref α) (hq : Pair o p q) (hm : Miss m) (q0 : q.x 0=m) (q1 : q.v 0=0)
    (ha : 0 < a) (ah : a ≤ h) (ab : a+b=2*h) (hb : h ≤ 0.04) :
    min (q.x a) (q.x (-b)) < (target f m).x h := by
  by_cases both : o.near ∧ p.near
  · exact strictNear ha bo f ⟨q0,q1,hq,both.1,both.2,hm⟩
      ⟨ha.le,by linarith⟩ ⟨by linarith,by linarith⟩ ah ab
  apply lt_of_le_of_lt (min_le_left _ _)
  have e := q.quad (C:=8*(2-α)-0.022) ha.le (by
    intro s hs
    have sl : s ∈ Icc (0:ℝ) 0.04 := ⟨hs.1,hs.2.trans (ah.trans hb)⟩
    have z (r : Arc α) : 0 ≤ 2-2/r.r s := by
      have h := r.low s
      rw [sub_nonneg,div_le_iff₀ (by linarith : 0 < r.r s)];linarith
    by_cases h : o.near
    · have n : ¬p.near := fun x => both ⟨h,x⟩
      linarith only [hq.coarse s,farther n sl,z o]
    · linarith only [hq.coarse s,farther h sl,z p])
  rw [q0,q1] at e
  have l : a^2 ≤ h^2 := pow_le_pow_left₀ ha.le ah 2
  linarith only [e,targetLow f hm (show h ∈ Icc (0:ℝ) 0.04 from ⟨ha.le.trans ah,hb⟩),pow_pos ha 2,
    mul_le_mul_of_nonneg_left l (by linarith [f.caphi] : (0:ℝ) ≤ 4*(2-α)-0.01)]

private theorem strictCenter (bo : α < o.b) (f : Ref α) (hq : Pair o p q) (hm : Miss m) (q0 : q.x 0=m) (q1 : q.v 0=0)
    (ha : 0 < a) (hb : 0 < b) (ab : a+b=2*h) (ht : h ≤ 0.04) :
    min (q.x a) (q.x (-b)) < (target f m).x h := by
  rcases le_total a h with ah|ah
  · exact strictSide bo f hq hm q0 q1 ha ah ab ht
  · have e := strictSide (a:=b) (b:=a) (o:=o.rev) bo f hq.flip hm (by simpa [Jet.rev] using q0)
      (by simp [Jet.rev,q1]) hb (by linarith) (by linarith) ht
    simpa [Jet.rev,min_comm] using e

theorem strictMeet (bo : α < o.b) (hh : 0 < h) (f : Ref α) (hq : Pair o p q) (positive : ∀ t, 0 ≤ q.x t)
    {l r : ℝ} (gap : r-l=2*h) (ht : h ∈ Icc (0:ℝ) 0.04)
    (hm : Miss m) (inside : ∃ s ∈ Icc l r, q.x s ≤ m) :
    min (q.x l) (q.x r) < (target f m).x h := by
  obtain ⟨s,hs,hsm⟩ := inside
  obtain ⟨t,hts,hmin⟩ := isCompact_Icc.exists_isMinOn (show (Icc l r).Nonempty from ⟨s,hs⟩)
    q.dx.ct.continuousOn
  have tsmall : q.x t ≤ m := (show q.x t ≤ q.x s from hmin hs).trans hsm
  have tmiss : Miss (q.x t) := ⟨positive _,tsmall.trans hm.2⟩
  have z : m < (target f m).x h := by
    have e := targetGrow f hm (le_refl 0) ⟨ht.1,by linarith [ht.2]⟩ ht.1
    rw [t0] at e
    nlinarith
  rcases hts.1.eq_or_lt with e|e
  · exact (min_le_left _ _).trans_lt (by rw [e]; exact tsmall.trans_lt z)
  rcases hts.2.eq_or_lt with g|g
  · exact (min_le_right _ _).trans_lt (by rw [←g]; exact tsmall.trans_lt z)
  have hl : IsLocalMin q.x t := by
    filter_upwards [Icc_mem_nhds e g] with u hu
    exact hmin hu
  have c := strictCenter (a:=r-t) (b:=t-l) (o:=o.shift t) bo f (hq.shift t) tmiss (by simp [Jet.shift])
    (by simpa [Jet.shift] using hl.hasDerivAt_eq_zero (q.dx t))
    (by linarith) (by linarith) (by linarith) ht.2
  simp only [Jet.shift,show t+(r-t)=r by ring,show t+-(t-l)=l by ring] at c
  rw [min_comm]
  refine c.trans_le ?_
  simp only [target,Jet.add,squareJet]
  exact add_le_add_left (mul_le_mul_of_nonneg_right tsmall (sq_nonneg _)) _

theorem noMaximum (c : Limits α) (ht : short h) (hh : 0 < h) (hm : small m)
    {z : ℝ} (hz : z ∈ openCandidates α h m) : z < gateSq c h m := by
  obtain ⟨u,v,l,r,hu,_,gap,hit,rfl⟩ := hz
  exact strictMeet (o:=u.arc c.low) hu hh (canonical c) (dynamics u v c.low) (distNN u v)
    gap ht hm.miss hit

theorem Earth.unattained {z : ℝ} (hz : z ∈ Earth.km '' openCandidates Earth.α Earth.h Earth.m) :
    z < Earth.G := by
  obtain ⟨a,ha,rfl⟩ := hz
  have l := noMaximum Earth.lim Earth.sh Earth.hp Earth.sm ha
  obtain ⟨u,v,x,y,_,_,_,_,rfl⟩ := ha
  have mn := le_min (distNN u v x) (distNN u v y)
  exact sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) mn)
    (mul_lt_mul_of_pos_left l (by norm_num [Earth.R]))
#print axioms Earth.unattained
end Encounter
end

/-! ## 21. Equality of the physical and normalized optimization problems -/
noncomputable section
open Set Real
namespace Encounter

-- For the smaller turning radius q the angular momentum squared is q(2-bq).
theorem periapsis_iff {q b : ℝ} (qb : b*q ≤ 1) (cap : b ≤ 1) :
    2-b ≤ q*(2-b*q) ↔ 1 ≤ q := by
  have k : q*(2-b*q)-(2-b)=(q-1)*(2-b*q-b) := by ring
  constructor
  · intro h
    by_contra! bad
    have bp : 0 < 2-b*q-b := by
      rcases cap.eq_or_lt with r|r
      · rw [r]; linarith
      · linarith
    linarith only [k,h,mul_neg_of_neg_of_pos (sub_neg.mpr bad) bp]
  · intro h
    linarith only [k,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-b*q-b by linarith)]

namespace Earth
theorem ratePos : 0 < rate := by unfold rate mu R; positivity
theorem passIff (u v : Orbit α) (s : ℝ) :
    distanceKm u v s ≤ 1.5 ↔ (distSq u v).x (s*rate) ≤ m^2 := by
  have rr : 0 < R := by norm_num [R]
  unfold distanceKm km m
  rw [sqrt_le_iff,div_pow,le_div_iff₀ (by positivity : 0 < R^2)]
  constructor
  · intro h; linarith only [h.2]
  · intro h; exact ⟨by norm_num,by linarith only [h]⟩

def readings (strictAxis : Prop) : Set ℝ :=
  {z | ∃ (u v : Orbit α) (s : ℝ),
    (strictAxis → α < u.b ∧ α < v.b) ∧
    (∃ t ∈ Icc s (s+60), distanceKm u v t ≤ 1.5) ∧
    z = min (distanceKm u v s) (distanceKm u v (s+60))}

theorem realization {u v : Orbit α} {l r : ℝ} {flag : Prop} (gap : r-l=2*h)
    (hit : ∃ t ∈ Icc l r, (distSq u v).x t ≤ m^2)
    (cap : flag → α < u.b ∧ α < v.b) :
    km (min ((distSq u v).x l) ((distSq u v).x r)) ∈ readings flag := by
  obtain ⟨t,ht,hh⟩ := hit
  have left : l/rate*rate=l := div_mul_cancel₀ _ ratePos.ne'
  have right : (l/rate+60)*rate=r := by
    rw [add_mul,left]
    change r-l=2*(30*rate) at gap
    linarith
  refine ⟨u,v,l/rate,cap,⟨t/rate,⟨div_le_div_of_nonneg_right ht.1 ratePos.le,?_⟩,?_⟩,?_⟩
  · rw [div_le_iff₀ ratePos,right];exact ht.2
  · rw [passIff,div_mul_cancel₀ _ ratePos.ne'];exact hh
  · unfold distanceKm; rw [left,right,kmMono.map_min]

theorem openReadings : readings True = km '' openCandidates α h m := by
  ext z
  constructor
  · rintro ⟨u,v,s,cap,⟨t,ht,hit⟩,rfl⟩
    refine ⟨_,⟨u,v,s*rate,(s+60)*rate,(cap trivial).1,(cap trivial).2,?_,
      ⟨t*rate,⟨mul_le_mul_of_nonneg_right ht.1 ratePos.le,mul_le_mul_of_nonneg_right ht.2 ratePos.le⟩,
        (passIff u v t).mp hit⟩,rfl⟩,?_⟩
    · change (s+60)*rate-s*rate=2*(30*rate);ring
    · rw [kmMono.map_min];rfl
  · rintro ⟨_,⟨u,v,l,r,hu,hv,gap,hit,rfl⟩,rfl⟩
    exact realization gap hit (fun _ => ⟨hu,hv⟩)

theorem closedReadings : IsGreatest (readings False) G := by
  constructor
  · obtain ⟨_,⟨u,v,l,r,gap,hit,rfl⟩,e⟩ := closed.1
    rw [←e]
    exact realization gap hit (fun h => False.elim h)
  · rintro _ ⟨u,v,s,_,hit,rfl⟩
    exact encounter u v s hit

/-- Exact 60-second theorem. All times in readings are in seconds, distances in km.
False allows equality in the 9000 km cap. True makes that cap strict. -/
theorem result :
    539.346101650 < G ∧ G < 539.346101651 ∧
    IsGreatest (readings False) G ∧ IsLUB (readings True) G ∧
    (∀ z ∈ readings True, z < G) ∧
    (∃ z ∈ readings True, 539.346 < z) := by
  rw [openReadings]
  refine ⟨certified.1,certified.2,closedReadings,strict,fun _ hz => unattained hz,?_⟩
  obtain ⟨u,v,l,r,hu,hv,gap,hit,hh⟩ := rounding
  exact ⟨_,⟨_,⟨u,v,l,r,hu,hv,gap,hit,rfl⟩,rfl⟩,hh⟩

#print axioms result
end Earth
end Encounter
end

#check Encounter.Earth.result
#print Encounter.Earth.readings
#print axioms Encounter.Earth.result
#print axioms Encounter.periapsis_iff
#check Encounter.sharp
#check Encounter.strictCap
#check Encounter.Earth.encounter539
#print axioms Encounter.Earth.encounter539
#print axioms Encounter.Earth.rounding
