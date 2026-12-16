module

public import PhysicalCoefficientGrid
public import PhysicalSignedPhase

@[expose] public section

/-! Astra 6.2. A signed physical arithmetic cell identifies with exactly
the corresponding points of the phase-indexed Gaussian lattice. -/
noncomputable section
namespace SignedCellTransport
open Finset GaussianCells GaussianMarginals
open scoped Classical BigOperators

structure Window (k : ℕ) where
  origin : Fin k→ℤ
  period : ℕ
  pp : 0<period
  start : ℕ
  len : ℕ
  wide : 2*period≤len
  sign : ℤ
  unit : sign*sign=1
  center : ℝ
  width : ℝ
  wp : 0<width

namespace Window
variable {k : ℕ} (w : Window k) (kp : 0<k)
def tag (j : ℕ) : Fin k := ⟨j%k,Nat.mod_lt _ kp⟩
def residue (t : Fin k) := ((w.sign*w.origin t:ℤ):ZMod w.period).val
def side : GaussianCells.Side :=
  ⟨w.start,w.len,w.period,(fun j => w.residue (tag kp j)),w.pp,w.wide,(w.sign:ℝ),w.center,w.width,w.wp⟩
def position (t : Fin k) (i : ℤ) := w.origin t+(w.period:ℤ)*i
def index (t : Fin k) (n : ℕ) := (w.sign*(n:ℤ)-w.origin t)/(w.period:ℤ)
def axis (t : Fin k) : Axis := ⟨w.width,w.period,w.origin t,w.center,w.wp,Nat.cast_pos.mpr w.pp⟩

theorem residueIff (t : Fin k) (n : ℕ) : n≡w.residue t [MOD w.period] ↔
    (w.period:ℤ)∣w.sign*(n:ℤ)-w.origin t := by
  letI : NeZero w.period := ⟨w.pp.ne'⟩
  have c : ((w.residue t:ℕ):ZMod w.period)=((w.sign*w.origin t:ℤ):ZMod w.period) := ZMod.natCast_zmod_val _
  rw [←ZMod.natCast_eq_natCast_iff,c]
  have e := congrArg (fun v : ℤ => (v:ZMod w.period)) w.unit
  push_cast at e
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast;rw [sub_eq_zero]
  constructor
  · intro eq;rw [eq,←mul_assoc,e,one_mul]
  · intro eq;rw [←eq,←mul_assoc,e,one_mul]

theorem recovered (j n : ℕ) (h : n∈(w.side kp).points j) :
    w.position (tag kp j) (w.index (tag kp j) n)=w.sign*(n:ℤ) := by
  have dvd := (w.residueIff (tag kp j) n).mp (mem_filter.mp h).2
  unfold position index;rw [Int.mul_ediv_cancel' dvd];ring

theorem coordinates (j n : ℕ) (h : n∈(w.side kp).points j) :
    coord (w.axis (tag kp j)) (w.index (tag kp j) n)=(w.side kp).coordinate n := by
  have recovered := congrArg (fun z : ℤ => (z:ℝ)) (w.recovered kp j n h)
  change ((w.position (tag kp j) (w.index (tag kp j) n):ℤ):ℝ)=_ at recovered
  simp only [position,Int.cast_add,Int.cast_mul,Int.cast_natCast] at recovered
  change ((w.origin (tag kp j):ℝ)+(w.period:ℝ)*(w.index (tag kp j) n:ℝ)-w.center)/w.width=_
  rw [recovered];rfl

theorem inInterval (t : Fin k) (i : ℤ) (lower : (w.start:ℤ)≤w.sign*w.position t i)
    (upper : w.sign*w.position t i<((w.start+w.len:ℕ):ℤ)) :
    ∃n : ℕ,n∈(w.side kp).points t.val ∧ w.index t n=i := by
  have nn := (Int.natCast_nonneg w.start).trans lower
  let n := (w.sign*w.position t i).toNat
  have v : (n:ℤ)=w.sign*w.position t i := Int.toNat_of_nonneg nn
  have cancel : w.sign*(n:ℤ)=w.position t i := by rw [v,←mul_assoc,w.unit,one_mul]
  have same : tag kp t.val=t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  have diff : w.sign*(n:ℤ)-w.origin t=(w.period:ℤ)*i := by rw [cancel,position];ring
  refine ⟨n,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact Int.ofNat_le.mp (v ▸ lower)
  · exact Int.ofNat_lt.mp (v ▸ upper)
  · change n≡w.residue (tag kp t.val) [MOD w.period]
    rw [same,w.residueIff];exact ⟨i,diff⟩
  · rw [index,diff,Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr w.pp.ne')]
end Window

variable {k : ℕ} (kp : 0<k) (x y : Window k)
abbrev Domain := cell (range k) (x.side kp).points (y.side kp).points
def place (z : Point) : Fin k×(ℤ×ℤ) :=
  (Window.tag kp z.1,x.index (Window.tag kp z.1) z.2.1,y.index (Window.tag kp z.1) z.2.2)
def points := (Domain kp x y).image (place kp x y)

theorem placeInjective : Set.InjOn (place kp x y) (Domain kp x y) := by
  rintro ⟨t,a,b⟩ h ⟨s,c,d⟩ h' eq
  obtain ⟨ht,hxy⟩ := mem_sigma.mp h
  obtain ⟨hs,hcd⟩ := mem_sigma.mp h'
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨ft,fp⟩ := Prod.ext_iff.mp eq
  have tEq := congrArg Fin.val ft
  change t%k=s%k at tEq
  rw [Nat.mod_eq_of_lt (mem_range.mp ht),Nat.mod_eq_of_lt (mem_range.mp hs)] at tEq
  change t=s at tEq
  subst s
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp fp
  have xx := congrArg (x.position (Window.tag kp t)) h₁
  have yy := congrArg (y.position (Window.tag kp t)) h₂
  change x.position _ (x.index _ a)=x.position _ (x.index _ c) at xx
  change y.position _ (y.index _ b)=y.position _ (y.index _ d) at yy
  rw [x.recovered kp t a hx,x.recovered kp t c hc] at xx
  rw [y.recovered kp t b hy,y.recovered kp t d hd] at yy
  have unitnz (w : Window k) : w.sign≠0 := fun v => by have hh := w.unit;rw [v,zero_mul] at hh;contradiction
  have ac : a=c := by exact_mod_cast (mul_right_inj' (unitnz x)).mp xx
  have bd : b=d := by exact_mod_cast (mul_right_inj' (unitnz y)).mp yy
  rw [ac,bd]

theorem contains (t : Fin k) (m n : ℤ)
    (xl : (x.start:ℤ)≤x.sign*x.position t m) (xu : x.sign*x.position t m<((x.start+x.len:ℕ):ℤ))
    (yl : (y.start:ℤ)≤y.sign*y.position t n) (yu : y.sign*y.position t n<((y.start+y.len:ℕ):ℤ)) :
    (t,m,n)∈points kp x y := by
  obtain ⟨a,ha,eq⟩ := x.inInterval kp t m xl xu
  obtain ⟨b,hb,eq'⟩ := y.inInterval kp t n yl yu
  have tt : Window.tag kp t.val=t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  refine mem_image.mpr ⟨⟨t.val,a,b⟩,mem_sigma.mpr ⟨mem_range.mpr t.isLt,mem_product.mpr ⟨ha,hb⟩⟩,?_⟩
  change (Window.tag kp t.val,x.index (Window.tag kp t.val) a,y.index (Window.tag kp t.val) b)=(t,m,n)
  rw [tt,eq,eq']

end SignedCellTransport
#print axioms SignedCellTransport.placeInjective
#print axioms SignedCellTransport.contains
