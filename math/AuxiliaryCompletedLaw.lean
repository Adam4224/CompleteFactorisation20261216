module

public import AuxiliaryPrintedNativeMoments
public import OriginalMainScalarBad
public import MainFibreConditionalTail
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

/-! Astra 6.2. Integral on the literal coefficient tape. On an unmarked
tape its extra atom represents exhaustion; a rooted law has no such mass. -/
noncomputable section
namespace AuxiliaryCompletedLaw
open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic GaussianFibres ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliarySquareExpansion (mass)
open scoped Classical BigOperators Topology
set_option maxRecDepth 10500
set_option maxHeartbeats 3500000

def missing {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  1-finite (Q:=Q) (r:=r) N f s (fun _=>1)

def expectation {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (g : Option (Fin (n+2)→ℤ)→ℝ) :=
  finite (Q:=Q) (r:=r) N f s (fun x=>g (some x))+missing (Q:=Q) (r:=r) N f s*g none

theorem missingNonneg {n q Q r N : ℕ} (j0 : 0<N.size)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (mp : 0<mass (Q:=Q) (r:=r) N f s) :
    0≤missing (Q:=Q) (r:=r) N f s :=
  sub_nonneg.mpr (AuxiliarySquareExpansion.constant j0 f s mp zero_le_one)

theorem missingRoot {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q) (q1 : q≠1)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) : missing (Q:=Q) (r:=r) N f s=0 := by
  simp only [mass,if_neg q1] at mp
  simp only [missing,finite,if_neg q1,OriginalUniformBandMix.rootMeanConst _ mp,sub_self]

theorem missingSmall {R : Row} (row : R∈table) :
    ∀ᶠ N : ℕ in atTop,∀(n q Q r : ℕ),n+2=degree d N → q≤alphabet mainD 2048 N →
    (q=1 ∨ q.Prime ∧ 2<q) →
    ∀(f : FieldIncidences.Form (n+2)) (s : ZMod q), (q=1 ∨ admissible q Q r s) →
    missing (Q:=Q) (r:=r) N f s≤exp (-OriginalMainScalarBad.rate N) := by
  filter_upwards [AuxiliaryFiniteTransfer.original row,AuxiliaryFiniteTransfer.guards row,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),IntegerInputScales.schedule 2,geometry]
    with N transfer guard precision sched geo
  intro n q Q r deg cap cond f s phase
  by_cases eq : q=1
  · subst q
    have data := (transfer n 1 Q r deg cap cond f s phase (fun _=>1) (by simp)).2.2
    have idealOne : ideal (Q:=Q) (r:=r) N f s (fun _=>1)=1 := by
      change FibreWeights.mean (CoefficientLaw.raw (noise N:ℝ)) (fun _ : Fin (n+2)→ℤ=>1)=1
      unfold FibreWeights.mean
      simp only [mul_one]
      have sp : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have total : 0<∑'c : Fin (n+2)→ℤ,CoefficientLaw.raw (noise N:ℝ) c :=
        FibreWeights.positive (CoefficientLaw.summable sp) (fun c=>(exp_pos _).le)
          (j := fun _=>0) (exp_pos _)
      exact div_self total.ne'
    rw [idealOne] at data
    have pos : 0<(1:ℕ) := by decide
    have loss := precision 1 pos (guard 1 pos cap).2.2.1 (exp (-H N)) (by rw [neg_mul,one_mul])
    have p := rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have b := sched.2.2.2.2.1
      linarith only [b] : -8*B N≤0)
    have fix : (exp (-H N))^2≤exp (-OriginalMainScalarBad.rate N) := by
      have L1 : 1≤L N := by linarith only [sched.2.1]
      have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
      have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
      rw [pow_two,←exp_add,exp_le_exp]
      dsimp only [OriginalMainScalarBad.rate]
      linarith only [P,Q]
    have v := (abs_le.mp data).1
    have cost : missing (Q:=Q) (r:=r) N f s≤16*((1:ℕ):ℝ)*exp (-(N.size:ℝ)^10) := by
      unfold missing
      linarith only [v]
    exact cost.trans (loss.trans ((mul_le_of_le_one_right (sq_nonneg _) p).trans fix))
  · have qpos : 0<q := (cond.resolve_left eq).1.pos
    have mp : 0<mass (Q:=Q) (r:=r) N f s :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qpos))).trans_le
        (transfer n q Q r deg cap cond f s phase (fun _=>0) (by simp)).1
    rw [missingRoot f s eq mp]
    exact (exp_pos _).le

theorem finiteScale {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q) (c : ℝ)
    (g : (Fin (n+2)→ℤ)→ℝ) :
    finite (Q:=Q) (r:=r) N f s (fun x=>c*g x)=c*finite (Q:=Q) (r:=r) N f s g := by
  by_cases q1 : q=1
  · simp only [finite,if_pos q1]
    exact FifthOwnFieldCount.meanScale _ _ _ _ _
  · simp only [finite,if_neg q1]
    exact OriginalUniformBandMix.rootMeanScale _ _ _ _ _

theorem mono {n q Q r N : ℕ} (j0 : 0<N.size) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) {g g' : Option (Fin (n+2)→ℤ)→ℝ} (h : ∀x,g x≤g' x) :
    expectation (Q:=Q) (r:=r) N f s g≤expectation (Q:=Q) (r:=r) N f s g' := by
  unfold expectation
  exact add_le_add (AuxiliarySquareExpansion.mono j0 f s mp.le (fun _=>h _))
    (mul_le_mul_of_nonneg_left (h none) (missingNonneg j0 f s mp))

theorem scale {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (c : ℝ)
    (g : Option (Fin (n+2)→ℤ)→ℝ) :
    expectation (Q:=Q) (r:=r) N f s (fun x=>c*g x)=c*expectation (Q:=Q) (r:=r) N f s g := by
  unfold expectation
  rw [finiteScale]
  ring

theorem add {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (g g' : Option (Fin (n+2)→ℤ)→ℝ) :
    expectation (Q:=Q) (r:=r) N f s (fun x=>g x+g' x)=
    expectation (Q:=Q) (r:=r) N f s g+expectation (Q:=Q) (r:=r) N f s g' := by
  unfold expectation
  rw [AuxiliarySquareExpansion.add]
  ring

theorem constant {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (c : ℝ) :
    expectation (Q:=Q) (r:=r) N f s (fun _=>c)=c := by
  unfold expectation missing
  have eq := finiteScale (Q:=Q) (r:=r) (N:=N) f s c (fun _=>1)
  simp only [mul_one] at eq
  rw [eq]
  ring

theorem sum {ι : Type*} {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (S : Finset ι) (g : ι→Option (Fin (n+2)→ℤ)→ℝ) :
    expectation (Q:=Q) (r:=r) N f s (fun x=>∑i∈S,g i x)=
    ∑i∈S,expectation (Q:=Q) (r:=r) N f s (g i) := by
  unfold expectation
  rw [AuxiliarySquareExpansion.sum,sum_add_distrib,mul_sum]

theorem ofZero {n q Q r : ℕ} (N : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (g : Option (Fin (n+2)→ℤ)→ℝ) (hz : g none=0) :
    expectation (Q:=Q) (r:=r) N f s g=finite (Q:=Q) (r:=r) N f s (fun x=>g (some x)) := by
  rw [expectation,hz,mul_zero,add_zero]

theorem root {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q) (q1 : q≠1)
    (mp : 0<mass (Q:=Q) (r:=r) N f s) (g : Option (Fin (n+2)→ℤ)→ℝ) :
    expectation (Q:=Q) (r:=r) N f s g=finite (Q:=Q) (r:=r) N f s (fun x=>g (some x)) := by
  rw [expectation,missingRoot f s q1 mp,zero_mul,add_zero]

def observed {d : ℕ} (z : (Fin d→ℤ)→ℝ) : Option (Fin d→ℤ)→ℝ :=
  fun x=>x.elim 0 z

theorem jensen {ι : Type*} {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (jp : 0<N.size) (mp : 0<mass (Q:=Q) (r:=r) N f s)
    (S : Finset ι) (ds : ι→ℝ) (A : ι→Option (Fin (n+2)→ℤ)→ℝ) (k : ℕ) (C : ℝ)
    (δp : ∀i∈S,0<ds i) (Sn : S.Nonempty)
    (control : ∀i∈S,expectation (Q:=Q) (r:=r) N f s (fun a => |A i a/ds i-1|^k)≤C) :
    expectation (Q:=Q) (r:=r) N f s (fun a => |(∑i∈S,A i a)/(∑i∈S,ds i)-1|^k)≤C := by
  let D := ∑i∈S,ds i
  have Dp : 0<D := sum_pos δp Sn
  let w := fun i => ds i/D
  have wz (i : ι) (im : i∈S) : 0≤w i := div_nonneg (δp i im).le Dp.le
  have one : ∑i∈S,w i=1 := by dsimp only [w];rw [←sum_div];exact div_self Dp.ne'
  have tri (a : Option (Fin (n+2)→ℤ)) : |(∑i∈S,A i a)/D-1|≤∑i∈S,w i*|A i a/ds i-1| := by
    have comp : (∑i∈S,A i a)/D-1=∑i∈S,w i*(A i a/ds i-1) := by
      rw [sum_congr rfl (show ∀i∈S,w i*(A i a/ds i-1)=A i a/D-w i from fun i im => by
        dsimp only [w];field_simp [Dp.ne',(δp i im).ne'] <;> ring),sum_sub_distrib,←sum_div,one]
    rw [comp]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    exact sum_congr rfl fun i im => by rw [abs_mul,abs_of_nonneg (wz i im)]
  have per (a : Option (Fin (n+2)→ℤ)) : |(∑i∈S,A i a)/D-1|^k≤∑i∈S,w i*|A i a/ds i-1|^k := by
    have convex := (convexOn_pow (𝕜:=ℝ) k).map_sum_le (t:=S) (p:=fun i => |A i a/ds i-1|) wz one
      (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
    simp only [smul_eq_mul] at convex
    exact (pow_le_pow_left₀ (abs_nonneg _) (tri a) k).trans convex
  have b := mono (Q:=Q) (r:=r) jp f s mp per
  apply b.trans
  rw [sum]
  calc
    _ ≤ ∑i∈S,w i*C := sum_le_sum (fun i im => by
      rw [scale]
      exact mul_le_mul_of_nonneg_left (control i im) (wz i im))
    _ = C := by rw [←sum_mul,one,one_mul]


theorem centered {n q Q r N : ℕ} (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (jp : 0<N.size) (mp : 0<mass (Q:=Q) (r:=r) N f s) (S : ℝ) (Sp : 0<S)
    (Z A F : Option (Fin (n+2)→ℤ)→ℝ) (decomp : ∀a,Z a=A a+F a) (k : ℕ) (K' : ℝ)
    (proxyOne : expectation (Q:=Q) (r:=r) N f s (fun a => |A a/S-1|)≤1/64)
    (proxyHigh : expectation (Q:=Q) (r:=r) N f s (fun a => |A a/S-1|^k)≤K') :
    let expect := expectation (Q:=Q) (r:=r) N f s
    let μ := expect Z
    expect (fun a => MainFibreConditionalTail.fail μ (Z a))≤1024*expect (fun a => (F a/S)^2)+8^k*K' := by
  intro expect μ
  let K := expect (fun a => (F a/S)^2)
  by_cases Ksmall : K≤1/1024
  swap
  · have unit (a : Option (Fin (n+2)→ℤ)) : MainFibreConditionalTail.fail μ (Z a)≤1 := by
      unfold MainFibreConditionalTail.fail
      split <;> norm_num
    have prob := mono (Q:=Q) (r:=r) jp f s mp unit
    rw [constant] at prob
    have Kp : 0≤expect (fun a=>|A a/S-1|^k) := by
      have z := mono (Q:=Q) (r:=r) jp f s mp (fun a=>pow_nonneg (abs_nonneg (A a/S-1)) k)
      rw [constant] at z
      exact z
    exact prob.trans (by
      have p := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤8) k) (Kp.trans proxyHigh)
      change _≤1024*K+_
      linarith only [le_of_not_ge Ksmall,p])
  have res2 : expect (fun a => (F a/S)^2)≤K := le_rfl
  have K0 : 0≤K := by
    have hh := mono (Q:=Q) (r:=r) jp f s mp (fun a=>sq_nonneg (F a/S))
    rw [constant] at hh
    exact hh
  let u := fun a : Option (Fin (n+2)→ℤ) => Z a/S-1
  let b := fun a : Option (Fin (n+2)→ℤ) => |F a/S|
  let c := fun a : Option (Fin (n+2)→ℤ) => |A a/S-1|
  have eq : expect u=μ/S-1 := by
    have f : u=(fun a => (1/S)*Z a+(-1)) := by funext a;dsimp only [u];ring
    dsimp only [expect]
    rw [f,add,constant,scale]
    change (1/S)*μ+(-1)=μ/S-1
    ring
  have tr (a : Option (Fin (n+2)→ℤ)) : |u a|≤b a+c a := by
    have p : u a=F a/S+(A a/S-1) := by dsimp only [u];rw [decomp];ring
    rw [p]
    exact abs_add_le _ _
  have absB : expect b≤1/64+16*K := by
    have per (a : Option (Fin (n+2)→ℤ)) : b a≤1/64+16*(F a/S)^2 := by
      have sq := sq_nonneg (4*b a-1/8)
      have e : (b a)^2=(F a/S)^2 := sq_abs _
      nlinarith only [sq,e]
    have m := mono (Q:=Q) (r:=r) jp f s mp per
    rw [add,constant,scale] at m
    exact m.trans (add_le_add_right (mul_le_mul_of_nonneg_left res2 (by norm_num)) _)
  have absU : expect (fun a => |u a|)≤1/16 := by
    have α := mono (Q:=Q) (r:=r) jp f s mp tr
    rw [add] at α
    change expect c≤1/64 at proxyOne
    linarith only [α,absB,proxyOne,Ksmall]
  have center : |μ/S-1|≤1/16 := by
    have l := mono (Q:=Q) (r:=r) jp f s mp (fun a => le_abs_self (u a))
    have r := mono (Q:=Q) (r:=r) jp f s mp (g:=fun a => (-1:ℝ)*u a) (g' :=fun a => |u a|)
      (fun a => by simpa only [neg_one_mul] using (neg_le_abs (u a)))
    rw [scale] at r
    change (-1:ℝ)*expect u≤_ at r
    rw [eq] at r
    change expect u≤_ at l
    rw [eq] at l
    exact abs_le.mpr (by constructor <;> linarith only [l,r,absU])
  have μlow : (15/16:ℝ)≤μ/S := by
    have z := (abs_le.mp center).1
    linarith only [z]
  have bad (a : Option (Fin (n+2)→ℤ)) : MainFibreConditionalTail.fail μ (Z a)≤64*(F a/S)^2+(8:ℝ)^k*|A a/S-1|^k := by
    by_cases hit : μ/2 < |Z a-μ|
    · rw [MainFibreConditionalTail.fail,if_pos hit]
      by_cases bf : (1/8:ℝ)<b a
      · have q := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) bf.le 2
        change (1/8:ℝ)^2≤|F a/S|^2 at q
        rw [sq_abs] at q
        have pos : 0≤(8:ℝ)^k*|A a/S-1|^k := by positivity
        nlinarith only [q,pos]
      · have ac : (1/8:ℝ)<c a := by
          by_contra! h
          have t : |Z a/S-μ/S|≤5/16 := by
            have p := abs_sub_le (Z a/S) 1 (μ/S)
            rw [abs_sub_comm 1 (μ/S)] at p
            have w := tr a
            change |Z a/S-1|≤b a+c a at w
            linarith only [p,w,center,h,le_of_not_gt bf]
          have z : μ/S/2 < |Z a/S-μ/S| := by
            rw [←sub_div,abs_div,abs_of_pos Sp,div_right_comm]
            exact div_lt_div_of_pos_right hit Sp
          linarith only [t,z,μlow]
        have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) ac.le k)
          (pow_nonneg (by norm_num : (0:ℝ)≤8) k)
        rw [←mul_pow,show (8:ℝ)*(1/8)=1 by norm_num,one_pow] at p
        exact p.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)))
    · rw [MainFibreConditionalTail.fail,if_neg hit]
      exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (abs_nonneg _) _))
  have e := mono (Q:=Q) (r:=r) jp f s mp bad
  rw [add,scale,scale] at e
  change _≤1024*K+_
  exact e.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) K0)
    (mul_le_mul_of_nonneg_left proxyHigh (pow_nonneg (by norm_num) _)))

end AuxiliaryCompletedLaw
#print axioms AuxiliaryCompletedLaw.centered
