module

public import Batteries.Tactic.OpenPrivate
public import BitPublicLiftBounds
import all BitArchiveProductCost
import all BitPublicOrderClock

@[expose] public section

/-! Astra 6.2. Local bit price for a reached Hensel step and the
composition of all reached precision rounds. -/
namespace BitPublicLiftPrice

open LiteralPublicOrder LiteralPublicRootLift
open BitArchiveProductCost (mass)
open BitPublicOrderClock
open BitPublicLiftClock
open private initial_mass from BitArchiveProductCost
open private size_mul from BitPublicOrderClock

set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

structure WordBound (d w : ℕ) (p : Word) : Prop where
  len : p.length≤d
  bits : (mass p).size≤w

theorem WordBound.more {d v w : ℕ} {p : Word} (h : WordBound d v p) (fit : v≤w) :
    WordBound d w p := ⟨h.len,h.bits.trans fit⟩

theorem plus {d u v : ℕ} {p q : Word} (hp : WordBound d u p) (hq : WordBound d v q) :
    WordBound d (max u v+1) (add p q) := by
  exact ⟨by simpa only [add_length] using max_le hp.len hq.len,
    BitPublicLiftBounds.addition p q |>.trans (Nat.add_le_add_right (max_le_max hp.bits hq.bits) 1)⟩

theorem minus {d u v : ℕ} {p q : Word} (hp : WordBound d u p) (hq : WordBound d v q) :
    WordBound d (max u v+1) (sub p q) := by
  exact ⟨by simpa only [sub,add_length,scale,List.length_map] using max_le hp.len hq.len,
    BitPublicLiftBounds.subtraction p q |>.trans (Nat.add_le_add_right (max_le_max hp.bits hq.bits) 1)⟩

theorem times {low p q : Word} {u v : ℕ} (pos : 0<low.length)
    (hp : WordBound low.length u p) (hq : WordBound low.length v q) :
    WordBound low.length (u+v+(2*low.length*(1+mass low).size+1)) (multiply low p q) := by
  exact ⟨(multiply_length _ _ _ pos).le,(BitPublicLiftBounds.product low p q hp.len hq.len).trans
    (by have hp' := hp.bits; have hq' := hq.bits; omega)⟩

theorem twice {d w : ℕ} {p : Word} (h : WordBound d w p) : WordBound d (w+2) (scale 2 p) := by
  refine ⟨by simpa only [scale,List.length_map] using h.len,?_⟩
  exact (BitPublicLiftBounds.scaling 2 p).trans (by
    change 2+(mass p).size≤w+2
    have hb := h.bits
    omega)

theorem initial_fit (d : ℕ) : WordBound d 2 (initial d 2) := by
  exact ⟨(initial_length _ _).le, (Nat.size_le_size (initial_mass d 2)).trans_eq rfl⟩

def intermediates (low w c y b : Word) : List Word :=
  let yy := multiply low y y
  let wy := multiply low w y
  let first := sub c yy
  let defect := sub first wy
  let correction := multiply low defect b
  let u := add y correction
  let double := scale 2 u
  let derivative := add double w
  let db := multiply low derivative b
  let err := sub (initial low.length 2) db
  let v := multiply low b err
  [yy,wy,first,defect,correction,u,double,derivative,db,err,v]

def intermediateWidth (low : Word) (W : ℕ) : ℕ := 5*W+4*(2*low.length*(1+mass low).size+1)+7

theorem intermediate_fit (low w c y b : Word) (pos : 0<low.length) (W : ℕ)
    (hw : WordBound low.length W w) (hc : WordBound low.length W c)
    (hy : WordBound low.length W y) (hb : WordBound low.length W b) :
    ∀ x∈intermediates low w c y b,WordBound low.length (intermediateWidth low W) x := by
  let K := 2*low.length*(1+mass low).size+1
  let yy := multiply low y y
  let wy := multiply low w y
  let first := sub c yy
  let defect := sub first wy
  let correction := multiply low defect b
  let u := add y correction
  let double := scale 2 u
  let derivative := add double w
  let db := multiply low derivative b
  let err := sub (initial low.length 2) db
  let v := multiply low b err
  have Kpos : 1≤K := Nat.succ_le_succ (Nat.zero_le _)
  have yFit : WordBound low.length (2*W+K) yy := (times pos hy hy).more (by change W+W+K≤2*W+K; omega)
  have wFit : WordBound low.length (2*W+K) wy := (times pos hw hy).more (by change W+W+K≤2*W+K; omega)
  have fFit : WordBound low.length (2*W+K+1) first :=
    (minus hc yFit).more (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have dFit : WordBound low.length (2*W+K+2) defect :=
    (minus fFit wFit).more (by have h := max_le (le_rfl : 2*W+K+1≤_) (show 2*W+K≤2*W+K+1 by omega); omega)
  have eFit : WordBound low.length (3*W+2*K+2) correction :=
    (times pos dFit hb).more (by change 2*W+K+2+W+K≤_; omega)
  have uFit : WordBound low.length (3*W+2*K+3) u :=
    (plus hy eFit).more (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have tFit : WordBound low.length (3*W+2*K+5) double := (twice uFit).more (by omega)
  have duFit : WordBound low.length (3*W+2*K+6) derivative :=
    (plus tFit hw).more (Nat.add_le_add_right (max_le le_rfl (by omega)) _)
  have dbFit : WordBound low.length (4*W+3*K+6) db :=
    (times pos duFit hb).more (by change 3*W+2*K+6+W+K≤_; omega)
  have rFit : WordBound low.length (4*W+3*K+7) err :=
    (minus (initial_fit _) dbFit).more (Nat.add_le_add_right (max_le (by omega) le_rfl) _)
  have vFit : WordBound low.length (5*W+4*K+7) v :=
    (times pos hb rFit).more (by change W+(4*W+3*K+7)+K≤_; omega)
  intro x hx
  change x∈[yy,wy,first,defect,correction,u,double,derivative,db,err,v] at hx
  change WordBound low.length (5*W+4*K+7) x
  rcases List.mem_cons.mp hx with rfl|hx
  · exact yFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact wFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact fFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact dFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact eFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact uFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact tFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact duFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact dbFit.more (by omega)
  rcases List.mem_cons.mp hx with rfl|hx
  · exact rFit.more (by omega)
  rcases List.mem_singleton.mp hx with rfl
  exact vFit

def mapPrice (A d u v : ℕ) : ℕ := (A+1)+d*(16*(A+1)*(u+v+1)^2)

private theorem division_cost (A u v : ℕ) (a q : ℤ) (ha : width a≤u) (hq : width q≤v) :
    divideTicks A a q≤16*(A+1)*(u+v+1)^2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem maps_price (A : ℕ) (q : ℤ) (f : ℤ→ℤ) (p : Word) (d u v : ℕ)
    (hp : WordBound d u p) (hq : width q≤v) :
    (mapRun A q f p).2≤mapPrice A d (u+1) v := by
  have bound (p : Word) (cell : Fits p (u+1)) :
      (mapRun A q f p).2≤mapPrice A p.length (u+1) v := by
    induction p with
    | nil => simp only [mapRun,List.length_nil,mapPrice,zero_mul,add_zero,le_refl]
    | cons a p ih =>
      have child : Fits p (u+1) := fun x h=>cell x (List.mem_cons_of_mem _ h)
      have tick := division_cost A (u+1) v a q (cell a (List.mem_cons_self)) hq
      simp only [mapRun,List.length_cons,mapPrice,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      exact (Nat.add_le_add tick (ih child)).trans_eq (by unfold mapPrice; ring)
  exact (bound p (fit_mass p hp.bits)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp.len) _)

def linearPrice (A d P : ℕ) : ℕ := (d+1)*(16*(A+1)*P)

def addPrice (A d L : ℕ) : ℕ := linearPrice A d (2*L+3)
def scalePrice (A d L : ℕ) : ℕ := linearPrice A d (4*(L+2))
def subPrice (A d L : ℕ) : ℕ := scalePrice A d L+addPrice A d L

theorem addition_price (A d L : ℕ) (p q : Word) (hp : WordBound d L p) (hq : WordBound d L q) :
    (addRun A p q).2≤addPrice A d L := by
  exact (add_bound A p q (L+1) (L+1) (fit_mass p hp.bits) (fit_mass q hq.bits)).trans
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hp.len _)).trans_eq
      (by unfold addPrice linearPrice; ring))

theorem scaling_price (A d L : ℕ) (a : ℤ) (p : Word) (ha : width a≤3) (hp : WordBound d L p) :
    (scaleRun A a p).2≤scalePrice A d L := by
  exact (scale_bound A a p 3 (L+1) ha (fit_mass p hp.bits)).trans
    ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hp.len _)).trans_eq (by unfold scalePrice linearPrice; ring))

theorem subtraction_price (A d L : ℕ) (p q : Word) (hp : WordBound d L p) (hq : WordBound d L q) :
    (subRun A p q).2≤subPrice A d L := by
  have scaled : WordBound d L (scale (-1) q) := by
    have massSame : mass (scale (-1) q)=mass q := by
      rw [BitArchiveProductCost.scale_mass,Int.natAbs_neg,Int.natAbs_one,one_mul]
    exact ⟨by simpa only [scale,List.length_map] using hq.len,by rw [massSame]; exact hq.bits⟩
  simpa only [subRun,scale_value,subPrice] using
    Nat.add_le_add (scaling_price A d L (-1) q (by decide) hq) (addition_price A d L p _ hp scaled)

def stepPrice (A : ℕ) (low : Word) (W : ℕ) : ℕ :=
  let d := low.length
  let L := intermediateWidth low W
  let v := (mass low).size
  5*multiplyTicks A d v L L (1+mass low).size+3*subPrice A d L+2*addPrice A d L+scalePrice A d L+
    16*(A+1)*(W+2)^2+2*mapPrice A d (L+1) (2*W+1)+16*(A+1)*(d+1)

theorem step_bound (A : ℕ) (low w c y b : Word) (q : ℤ) (W : ℕ) (pos : 0<low.length)
    (qFit : q.natAbs.size≤W)
    (hw : WordBound low.length W w) (hc : WordBound low.length W c)
    (hy : WordBound low.length W y) (hb : WordBound low.length W b) :
    (liftRun A low w c (q,y,b)).2≤stepPrice A low W := by
  let d := low.length
  let L := intermediateWidth low W
  let yy := multiply low y y
  let wy := multiply low w y
  let first := sub c yy
  let defect := sub first wy
  let correction := multiply low defect b
  let u := add y correction
  let double := scale 2 u
  let derivative := add double w
  let db := multiply low derivative b
  let err := sub (initial d 2) db
  let v := multiply low b err
  have B (a : Word) (h : a∈intermediates low w c y b) : WordBound d L a :=
    intermediate_fit low w c y b pos W hw hc hy hb a h
  have WW : W≤L := by
    change W≤5*W+4*(2*d*(1+mass low).size+1)+7
    exact (show W≤5*W by omega).trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have BB (a : Word) (h : WordBound d W a) : WordBound d L a := h.more WW
  let M := multiplyTicks A d (mass low).size L L (1+mass low).size
  have prod (a x : Word) (fa : WordBound d L a) (fx : WordBound d L x) : (multiplyRun A low a x).2≤M :=
    multiply_bound A low a x pos L L (mass low).size fa.len fx.len fa.bits fx.bits le_rfl
  have yyFit := B yy (by simp [intermediates,yy])
  have wyFit := B wy (by simp [intermediates,wy])
  have firstFit := B first (by simp [intermediates,first,yy])
  have defectFit := B defect (by simp [intermediates,defect,first,yy,wy])
  have correctionFit := B correction (by simp [intermediates,correction,defect,first,yy,wy])
  have uFit := B u (by simp [intermediates,u,correction,defect,first,yy,wy])
  have doubleFit := B double (by simp [intermediates,double,u,correction,defect,first,yy,wy])
  have derivativeFit := B derivative (by simp [intermediates,derivative,double,u,correction,defect,first,yy,wy])
  have dbFit := B db (by simp [intermediates,db,derivative,double,u,correction,defect,first,yy,wy])
  have errFit := B err (by simp [intermediates,err,d,db,derivative,double,u,correction,defect,first,yy,wy])
  have vFit := B v (by simp [intermediates,v,err,d,db,derivative,double,u,correction,defect,first,yy,wy])
  have a1 := prod y y (BB y hy) (BB y hy)
  have a2 := prod w y (BB w hw) (BB y hy)
  have a3 := subtraction_price A d L c yy (BB c hc) yyFit
  have a4 := subtraction_price A d L first wy firstFit wyFit
  have a5 := prod defect b defectFit (BB b hb)
  have a6 := addition_price A d L y correction (BB y hy) correctionFit
  have a7 := scaling_price A d L 2 u (by decide) uFit
  have a8 := addition_price A d L double w doubleFit (BB w hw)
  have a9 := prod derivative b derivativeFit (BB b hb)
  have iFit : WordBound d L (initial d 2) := (initial_fit d).more (by
    change 2≤ intermediateWidth low W
    unfold intermediateWidth
    have nn : 0≤4*(2*low.length*(1+mass low).size+1) := Nat.zero_le _
    omega)
  have a10 := subtraction_price A d L (initial d 2) db iFit dbFit
  have a11 := prod b err (BB b hb) errFit
  have qProd : mulTicks A q q≤16*(A+1)*(W+2)^2 := by
    have qBits : width q+1≤W+2 := by unfold width; omega
    unfold mulTicks
    rw [pow_two]
    calc
      _ = (16*(A+1))*((width q+1)*(width q+1)) := by ring
      _ ≤ (16*(A+1))*((W+2)*(W+2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul qBits qBits)
      _ = _ := by ring
  have nextBits : width (q*q)≤2*W+1 := by
    unfold width
    rw [Int.natAbs_mul]
    have size := size_mul q.natAbs q.natAbs
    omega
  have uCent := maps_price A (q*q) (HenselCertificate.center (q*q)) u d L (2*W+1) uFit nextBits
  have vCent := maps_price A (q*q) (HenselCertificate.center (q*q)) v d L (2*W+1) vFit nextBits
  simp only [liftRun,multiply_value,sub_value,add_value,scale_value,signed_value]
  change (multiplyRun A low y y).2+(multiplyRun A low w y).2+(subRun A c yy).2+
    (subRun A first wy).2+(multiplyRun A low defect b).2+(addRun A y correction).2+
    (scaleRun A 2 u).2+(addRun A double w).2+(multiplyRun A low derivative b).2+
    (subRun A (initial d 2) db).2+(multiplyRun A low b err).2+
    mulTicks A q q+(mapRun A (q*q) (HenselCertificate.center (q*q)) u).2+
    (mapRun A (q*q) (HenselCertificate.center (q*q)) v).2+16*(A+1)*(d+1)≤_
  change _≤5*M+3*subPrice A d L+2*addPrice A d L+scalePrice A d L+
    16*(A+1)*(W+2)^2+2*mapPrice A d (L+1) (2*W+1)+16*(A+1)*(d+1)
  omega

theorem iterate_step_work (A : ℕ) (low w c : Word) (t : ℕ) (s : State) :
    (iterateRun A low w c (t+1) s).2 =
      (iterateRun A low w c t s).2+
      (liftRun A low w c (iterate low w c t s)).2+(A+1) := by
  induction t generalizing s with
  | zero => simp only [iterateRun,iterate]; omega
  | succ t ih =>
    let next := liftRun A low w c s
    change next.2+(iterateRun A low w c (t+1) next.1).2+(A+1)=
      (next.2+(iterateRun A low w c t next.1).2+(A+1))+
      (liftRun A low w c (iterate low w c t (liftStep low w c s))).2+(A+1)
    rw [ih,show next.1=liftStep low w c s from lift_value A low w c s]
    omega

private theorem state_step_bound (A : ℕ) (low w c : Word) (s : State) (W : ℕ) (pos : 0<low.length)
    (qFit : s.1.natAbs.size≤W)
    (hw : WordBound low.length W w) (hc : WordBound low.length W c)
    (hy : WordBound low.length W s.2.1) (hb : WordBound low.length W s.2.2) :
    (liftRun A low w c s).2≤stepPrice A low W := by
  rcases s with ⟨q,y,b⟩
  exact step_bound A low w c y b q W pos qFit hw hc hy hb

theorem seeded_iterate_bound (A : ℕ) (low p w c : Word) (y b W t : ℕ)
    (pos : 0<low.length) (room : BitPublicLiftBounds.stateBudget low p≤W)
    (hw : WordBound low.length W w) (hc : WordBound low.length W c)
    (reached : t≤LiteralPublicSquare.rounds low p) :
    (iterateRun A low w c t
      (2,PublicSquareSeedCounter.digits low.length y,PublicSquareSeedCounter.digits low.length b)).2≤
      (A+1)+t*(stepPrice A low W+(A+1)) := by
  let z := PublicSquareSeedCounter.digits low.length y
  let a := PublicSquareSeedCounter.digits low.length b
  let seed : State := (2,z,a)
  change (iterateRun A low w c t seed).2≤(A+1)+t*(stepPrice A low W+(A+1))
  induction t with
  | zero => simp only [iterateRun,zero_mul,add_zero,le_refl]
  | succ t ih =>
    have prev : t≤LiteralPublicSquare.rounds low p := by omega
    have width := BitPublicLiftBounds.state_width low p w c y b pos t prev
    have len := BitPublicLiftBounds.state_length low w c pos t seed
      (PublicSquareSeedCounter.digits_length _ _) (PublicSquareSeedCounter.digits_length _ _)
    let state := iterate low w c t seed
    have step := state_step_bound A low w c state W pos (width.1.trans room) hw hc
      ⟨len.1.le,width.2.1.trans room⟩ ⟨len.2.le,width.2.2.trans room⟩
    have past := ih prev
    rw [iterate_step_work,Nat.add_mul,one_mul]
    change _+(liftRun A low w c state).2+(A+1)≤_
    omega

end BitPublicLiftPrice

set_option linter.hashCommand false in
#print axioms BitPublicLiftPrice.intermediate_fit
set_option linter.hashCommand false in
#print axioms BitPublicLiftPrice.step_bound
set_option linter.hashCommand false in
#print axioms BitPublicLiftPrice.seeded_iterate_bound
