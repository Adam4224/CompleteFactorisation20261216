module

public import AuxiliaryOuterReferences
public import PhysicalAllowedComparison

@[expose] public section

/-! Astra 6.2. Uniform normalization, including both coprime masks,
for complete weighted parent octaves of the original auxiliary rows. -/
noncomputable section
namespace AuxiliaryOuterBand
open Finset Filter Real IntegerInputScales ActualFieldDegree FifthOwnRationalPopulation
open OriginalUniformSignedScales AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryOuterReferences OriginalMainCalibration
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def factor (ω : ℝ) := max (exp (160*8192+1)) (3*(2*exp (160*8192+1)/ω))

theorem guard (P₀ : ℕ) : ∀ᶠ N : ℕ in atTop,∀e P h : ℕ,
    (24/25:ℝ)*H N≤levelY e → 2^e≤P → 0<h → h≤N →
    P₀≤P ∧ log (h:ℝ)≤(P:ℝ)/8 := by
  filter_upwards [geometry,scaleTop.eventually_ge_atTop 32,timeTop.eventually_ge_atTop (2*(P₀:ℝ)),
    InputDegreeScale.logTop.eventually_ge_atTop 1] with N geo ax ht logN
  intro e P h yl lo hp hn
  let Y := levelY e
  have py : exp Y≤(P:ℝ) := by
    change exp (log (((2^e:ℕ):ℝ)))≤_
    rw [exp_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<(2:ℕ))))]
    exact Nat.cast_le.mpr lo
  have yb : 8*lam N≤Y := by
    have g := mul_le_mul_of_nonneg_right ax (zero_le_one.trans geo.2.1)
    change 32*lam N≤H N at g
    linarith only [yl,g,geo.2.1]
  have paid : 8*log (N:ℝ)≤exp Y := by
    change 1≤log (N:ℝ) at logN
    apply (log_le_iff_le_exp (by linarith only [logN] : (0:ℝ)<8*log (N:ℝ))).mp
    rw [log_mul (by norm_num) (by linarith only [logN] : log (N:ℝ)≠0)]
    change log 8+lam N≤Y
    linarith only [yb,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have fact : (P₀:ℝ)≤Y := by linarith only [ht,yl,(Nat.cast_nonneg P₀ : (0:ℝ)≤_)]
  have big : (P₀:ℝ)≤P := fact.trans ((by linarith only [add_one_le_exp Y] : Y≤exp Y).trans py)
  have lh := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn)
  exact ⟨Nat.cast_le.mp big,by linarith only [lh,paid,py]⟩

theorem weightPrice {U V u v wp wt p t C ω : ℝ} (ω0 : 0<ω) (C0 : 0≤C)
    (vp : 0≤v) (up : 0≤u) (pp : 0<p) (tp : 0<t) (tc : t≤2*p)
    (wa : wp≤1) (wb : ω≤wt) (hit : u≤C*v)
    (a : U=wp*u/p) (b : V=wt*v/t) : U≤(2*C/ω)*V := by
  have fa : wp*u≤C*v := (mul_le_of_le_one_left up wa).trans hit
  have fb := mul_le_mul_of_nonneg_right wb vp
  have z := mul_le_mul_of_nonneg_left tc (mul_nonneg C0 vp)
  rw [a,b,div_mul_div_comm]
  apply (div_le_div_iff₀ pp (mul_pos ω0 tp)).mpr
  calc
    wp*u*(ω*t) ≤ (C*v)*(ω*t) := mul_le_mul_of_nonneg_right fa (mul_nonneg ω0.le tp.le)
    _ = ω*((C*v)*t) := by ring
    _ ≤ ω*((C*v)*(2*p)) := mul_le_mul_of_nonneg_left z ω0.le
    _ = (ω*v)*((2*C)*p) := by ring
    _ ≤ (wt*v)*((2*C)*p) := mul_le_mul_of_nonneg_right fb (by positivity)
    _ = _ := by ring

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (ω : ℝ) (ω0 : 0<ω) : ∀ᶠ N : ℕ in atTop,∀(q : ℕ)
      (v w : Site (height d N) (alphabet d (value R.width) N))
      (o : Mode (parentExp R N) (exponent R N) ω ω0),0<q → q≤alphabet mainD 2048 N →
      PhysicalPointTest.ref o.ask (radius N q w) w.h≤factor ω*PhysicalPointTest.ref o.ask (radius N q v) v.h := by
  obtain ⟨P₀,count⟩ := eventually_atTop.mp (PhysicalAllowedComparison.population rh grh)
  filter_upwards [AuxiliaryOuterReferences.original rh row,guard P₀,scales row] with N pair ready par
  intro q v w o qp qc
  let C := exp (160*8192+1)
  have C0 : 0≤C := (exp_pos _).le
  have parent := par.2.2.2.2.1
  have nonneg (X p : ℕ) : 0≤FixedContentBand.dens (exponent R N) X p :=
    div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  cases o with
  | ordinary =>
    have one : 1≤alphabet mainD 2048 N := Nat.pow_pos (by decide)
    exact (pair q 1 1 v w qp qc (by decide) one (by decide) one (by decide) (by decide)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg _ _))
  | octave P W lo hi weights =>
    obtain ⟨Pl,hp⟩ := ready _ P v.h par.1 lo v.pos (v.high.trans par.2.2.2.2.2.2.2)
    have pop := count P Pl v.h v.pos hp
    have inBand {h p : ℕ} (mem : p∈CompleteBandMoment.allowed P h) :
        P<p ∧ p≤2*P := mem_Ioc.mp (mem_filter.mp (mem_filter.mp mem).1).1
    have budget := PhysicalAllowedComparison.price (h:=w.h) (k:=v.h)
      (f:=fun p=>W p*FixedContentBand.dens (exponent R N) (radius N q w) p/p)
      (g:=fun p=>W p*FixedContentBand.dens (exponent R N) (radius N q v) p/p)
      (C:=2*C/ω) (by positivity) (P:=P) ?_ ?_ pop.1 pop.2
    · exact budget.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (PhysicalPointTest.refNonneg (.band P ω W lo ω0 weights) _ _))
    · intro p pm t tm
      obtain ⟨pL,pU⟩ := inBand pm
      obtain ⟨tL,tU⟩ := inBand tm
      have pr : 0<p := Nat.zero_le P |>.trans_lt pL
      have tr : 0<t := Nat.zero_le P |>.trans_lt tL
      have pq : p≤2*t := by omega
      have tq : t≤2*p := by omega
      have H := pair q t p v w qp qc tr (tU.trans (hi.trans parent)) pr (pU.trans (hi.trans parent)) tq pq
      apply weightPrice ω0 C0 (nonneg _ _) (nonneg _ _) (Nat.cast_pos.mpr pr) (Nat.cast_pos.mpr tr)
        (by exact_mod_cast tq) (weights p (mem_filter.mp pm).1).2 (weights t (mem_filter.mp tm).1).1 H rfl rfl
    · intro t tm
      exact div_nonneg (mul_nonneg (ω0.le.trans (weights t (mem_filter.mp tm).1).1) (nonneg _ _)) (Nat.cast_nonneg t)

end AuxiliaryOuterBand
#print axioms AuxiliaryOuterBand.original
