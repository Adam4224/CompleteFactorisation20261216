module

public import BitPublicOrderClock
public import LiteralLiftWidth

@[expose] public section

/-! Astra 6.2. Costed arithmetic for one reached public Hensel lift.
The same integer coefficient words and first validated seed are returned. -/
namespace BitPublicLiftClock

open LiteralPublicOrder
open BitPublicOrderClock (Run width addRun scaleRun multiplyRun signedProduct
  add_value scale_value multiply_value signed_value mulTicks)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def subRun (A : ℕ) (p q : Word) : Run Word :=
  let negative := scaleRun A (-1) q
  let out := addRun A p negative.1
  (out.1,negative.2+out.2)

theorem sub_value (A : ℕ) (p q : Word) : (subRun A p q).1=sub p q := by
  simp only [subRun,sub,add_value,scale_value]

def divideTicks (A : ℕ) (a q : ℤ) : ℕ := 16*(A+1)*(width a+width q+1)^2

def mapRun (A : ℕ) (q : ℤ) (f : ℤ→ℤ) : Word→Run Word
  | [] => ([],A+1)
  | a::as =>
    let tail := mapRun A q f as
    (f a::tail.1,divideTicks A a q+tail.2)

theorem map_value (A : ℕ) (q : ℤ) (f : ℤ→ℤ) (p : Word) :
    (mapRun A q f p).1=p.map f := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [mapRun,List.map_cons,ih]

def dividesRun (A : ℕ) (q : ℤ) : Word→Run Bool
  | [] => (true,A+1)
  | a::as =>
    if q∣a then
      let tail := dividesRun A q as
      (tail.1,divideTicks A a q+tail.2)
    else (false,divideTicks A a q)

theorem divides_value (A : ℕ) (q : ℤ) (p : Word) :
    (dividesRun A q p).1=divisible q p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : q∣a <;> simp [dividesRun,divisible,h,ih]

def quotientRun (A : ℕ) (q : ℤ) (p : Word) := mapRun A q (·/q) p
def centerRun (A : ℕ) (q : ℤ) (p : Word) := mapRun A q (HenselCertificate.center q) p

theorem quotient_value (A : ℕ) (q : ℤ) (p : Word) :
    (quotientRun A q p).1=coefficientDiv q p := by
  simp only [quotientRun,coefficientDiv,map_value]

theorem center_value (A : ℕ) (q : ℤ) (p : Word) :
    (centerRun A q p).1=coefficientMod q p := by
  simp only [centerRun,coefficientMod,map_value]

abbrev State := ℤ×Word×Word

def liftRun (A : ℕ) (low w c : Word) (state : State) : Run State :=
  let (q,y,b) := state
  let yy := multiplyRun A low y y
  let wy := multiplyRun A low w y
  let first := subRun A c yy.1
  let defect := subRun A first.1 wy.1
  let correction := multiplyRun A low defect.1 b
  let u := addRun A y correction.1
  let doubled := scaleRun A 2 u.1
  let derivative := addRun A doubled.1 w
  let db := multiplyRun A low derivative.1 b
  let error := subRun A (initial low.length 2) db.1
  let v := multiplyRun A low b error.1
  let next := signedProduct q q
  let root := centerRun A next u.1
  let inverse := centerRun A next v.1
  ((next,root.1,inverse.1),
    yy.2+wy.2+first.2+defect.2+correction.2+u.2+doubled.2+derivative.2+db.2+error.2+v.2+
      mulTicks A q q+root.2+inverse.2+16*(A+1)*(low.length+1))

theorem lift_value (A : ℕ) (low w c : Word) (state : State) :
    (liftRun A low w c state).1=LiteralPublicRootLift.liftStep low w c state := by
  rcases state with ⟨q,y,b⟩
  simp only [liftRun,LiteralPublicRootLift.liftStep,multiply_value,sub_value,add_value,
    scale_value,center_value,signed_value,pow_two]

def iterateRun (A : ℕ) (low w c : Word) : ℕ→State→Run State
  | 0,s => (s,A+1)
  | t+1,s =>
    let step := liftRun A low w c s
    let later := iterateRun A low w c t step.1
    (later.1,step.2+later.2+(A+1))

theorem iterate_value (A : ℕ) (low w c : Word) (t : ℕ) (s : State) :
    (iterateRun A low w c t s).1=LiteralPublicRootLift.iterate low w c t s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [iterateRun,LiteralPublicRootLift.iterate,ih,lift_value]

def branchRun (A : ℕ) (low target : Word) (t : ℕ) (w y b : Word) : Run Word :=
  let ww := multiplyRun A low w w
  let diff := subRun A target ww.1
  let c := quotientRun A 4 diff.1
  let lifted := iterateRun A low w c.1 t (2,y,b)
  let root := centerRun A lifted.1.1 lifted.1.2.1
  let twice := scaleRun A 2 root.1
  let out := addRun A w twice.1
  (out.1,ww.2+diff.2+c.2+lifted.2+root.2+twice.2+out.2)

theorem branch_value (A : ℕ) (low target : Word) (t : ℕ) (w y b : Word) :
    (branchRun A low target t w y b).1=LiteralPublicRootLift.branch low target t w y b := by
  simp only [branchRun,LiteralPublicRootLift.branch,iterate_value,sub_value,multiply_value,
    quotient_value,center_value,scale_value,add_value]

def checkRun (A : ℕ) (low target w y b : Word) : Run Bool :=
  let ww := multiplyRun A low w w
  let delta := subRun A target ww.1
  let c := quotientRun A 4 delta.1
  let test4 := dividesRun A 4 delta.1
  let yy := multiplyRun A low y y
  let wy := multiplyRun A low w y
  let diff := subRun A c.1 yy.1
  let f := subRun A diff.1 wy.1
  let testY := dividesRun A 2 f.1
  let wb := multiplyRun A low w b
  let g := subRun A (initial low.length 1) wb.1
  let testB := dividesRun A 2 g.1
  (test4.1 && (testY.1 && testB.1),
    ww.2+delta.2+c.2+test4.2+yy.2+wy.2+diff.2+f.2+testY.2+wb.2+g.2+testB.2+
      16*(A+1)*(low.length+1))

theorem check_value (A : ℕ) (low target w y b : Word) :
    (checkRun A low target w y b).1=LiteralPublicRootLift.checkSeed low target w y b := by
  simp only [checkRun,LiteralPublicRootLift.checkSeed,multiply_value,sub_value,quotient_value,divides_value]

def compareTicks (A : ℕ) : Word→Word→ℕ
  | a::as,b::bs => BitPublicOrderClock.addTicks A a b+compareTicks A as bs
  | _,_ => A+1

def seedRun (A : ℕ) (low target : Word) (t : ℕ) (w y b : Word) : Run (Option Word) :=
  let good := checkRun A low target w y b
  if good.1 then
    let a := branchRun A low target t w y b
    let square := multiplyRun A low a.1 a.1
    (if square.1=target then some a.1 else none,
      good.2+a.2+square.2+compareTicks A square.1 target+(A+1))
  else (none,good.2+(A+1))

theorem seed_value (A : ℕ) (low target : Word) (t : ℕ) (w y b : Word) :
    (seedRun A low target t w y b).1=LiteralPublicRootLift.seeds low target t w y b := by
  by_cases h : LiteralPublicRootLift.checkSeed low target w y b=true <;>
    simp [seedRun,LiteralPublicRootLift.seeds,check_value,branch_value,multiply_value,h]

def scanRun {X : Type} (A : ℕ) (test : ℕ→Run (Option X)) (i : ℕ) : ℕ→Run (Option X)
  | 0 => (none,A+1)
  | fuel+1 =>
    let trial := test i
    match trial.1 with
    | some x => (some x,trial.2+(A+1))
    | none =>
      let tail := scanRun A test (i+1) fuel
      (tail.1,trial.2+tail.2+(A+1))

theorem scan_value {X : Type} (A : ℕ) (test : ℕ→Run (Option X)) (i fuel : ℕ) :
    (scanRun A test i fuel).1=PublicSquareSeedCounter.scan (fun i=>(test i).1) i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ f ih =>
    cases read : (test i).1 <;>
      simp only [scanRun,PublicSquareSeedCounter.scan,read,ih]

theorem scan_bound {X : Type} (A : ℕ) (test : ℕ→Run (Option X)) (i fuel C : ℕ)
    (fit : ∀j,(test j).2≤C) :
    (scanRun A test i fuel).2≤(A+1)+fuel*(C+(A+1)) := by
  induction fuel generalizing i with
  | zero => simp only [scanRun,zero_mul,add_zero,le_refl]
  | succ n ih =>
    cases got : (test i).1 with
    | none =>
      simp only [scanRun,got,Nat.succ_mul]
      have first := fit i
      have tail := ih (i+1)
      omega
    | some x =>
      simp only [scanRun,got,Nat.succ_mul]
      have first := fit i
      exact (Nat.add_le_add_right first (A+1)).trans
        (Nat.le_add_left _ _ |>.trans (Nat.le_add_left _ _))

def triplesRun {X : Type} (A d : ℕ) (test : Word→Word→Word→Run (Option X)) : Run (Option X) :=
  let word := PublicSquareSeedCounter.digits d
  scanRun A (fun a => scanRun A (fun y => scanRun A (fun b =>
    let actual := test (word a) (word y) (word b)
    (actual.1,actual.2+16*(A+1)*(d+1)^2)) 0 (2^d)) 0 (2^d)) 0 (2^d)

theorem triples_value {X : Type} (A d : ℕ) (test : Word→Word→Word→Run (Option X)) :
    (triplesRun A d test).1=PublicSquareSeedCounter.triples d (fun a y b=>(test a y b).1) := by
  simp only [triplesRun,PublicSquareSeedCounter.triples,scan_value]

theorem triples_bound_digits {X : Type} (A d : ℕ) (test : Word→Word→Word→Run (Option X)) (C : ℕ)
    (fit : ∀a y b,(test (PublicSquareSeedCounter.digits d a)
      (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d b)).2≤C) :
    (triplesRun A d test).2≤(2^d+1)^3*(C+32*(A+1)*(d+1)^2) := by
  let h := A+1
  let P := C+32*h*(d+1)^2
  let n := 2^d
  have overhead : 16*h*(d+1)^2+2*h≤32*h*(d+1)^2 := by
    have room := Nat.le_mul_of_pos_right (16*h) (show 0<(d+1)^2 by positivity)
    rw [show 32*h*(d+1)^2=2*(16*h*(d+1)^2) by ring]
    dsimp only [h] at room ⊢
    omega
  have hP : 2*h≤P := by
    change 2*h≤C+32*h*(d+1)^2
    exact (Nat.le_add_left _ _).trans (overhead.trans (Nat.le_add_left _ _))
  have nest (f : ℕ→Run (Option X)) (Q : ℕ) (two : 2*h≤Q)
      (fits : ∀i,(f i).2+h≤Q) :
      (scanRun A f 0 n).2+h≤(n+1)*Q := by
    have cap : ∀i,(f i).2≤Q-h := by
      intro i
      have v := fits i
      omega
    have bound := scan_bound A f 0 n (Q-h) cap
    have hh : Q-h+h=Q := Nat.sub_add_cancel (by omega)
    change (scanRun A f 0 n).2≤h+n*(Q-h+h) at bound
    rw [hh] at bound
    calc
      _ ≤ h+n*Q+h := Nat.add_le_add_right bound h
      _ ≤ Q+n*Q := by omega
      _ = _ := by ring
  have nQ (Q : ℕ) : Q≤(n+1)*Q := by
    rw [Nat.add_mul,one_mul]
    exact Nat.le_add_left _ _
  let word := PublicSquareSeedCounter.digits d
  let attempt (a y b : ℕ) := let r := test (word a) (word y) (word b)
    (r.1,r.2+16*h*(d+1)^2)
  let middle (a y : ℕ) := scanRun A (attempt a y) 0 n
  let top (a : ℕ) := scanRun A (middle a) 0 n
  have initial (a y : ℕ) : (middle a y).2+h≤(n+1)*P := by
    apply nest (attempt a y) P hP
    intro b
    have paid := fit a y b
    change (test (word a) (word y) (word b)).2≤C at paid
    change (test (word a) (word y) (word b)).2+16*h*(d+1)^2+h≤C+32*h*(d+1)^2
    omega
  have layer (a : ℕ) : (top a).2+h≤(n+1)*((n+1)*P) :=
    nest (middle a) _ (hP.trans (nQ P)) (initial a)
  have all := nest top _ (hP.trans ((nQ P).trans (nQ _))) layer
  change (scanRun A top 0 n).2≤(n+1)^3*P
  exact ((Nat.le_add_right _ _).trans all).trans_eq (by ring)

theorem triples_bound {X : Type} (A d : ℕ) (test : Word→Word→Word→Run (Option X)) (C : ℕ)
    (fit : ∀a y b,(test a y b).2≤C) :
    (triplesRun A d test).2≤(2^d+1)^3*(C+32*(A+1)*(d+1)^2) :=
  triples_bound_digits A d test C (fun a y b=>fit (PublicSquareSeedCounter.digits d a)
    (PublicSquareSeedCounter.digits d y) (PublicSquareSeedCounter.digits d b))

def targetRun (A : ℕ) (low p : Word) : Run Word :=
  let d := LiteralPublicSquare.derivativeWord low
  let square := multiplyRun A low d d
  let out := multiplyRun A low square.1 p
  (out.1,square.2+out.2+
    32*(A+1)*(low.length+1)^2*((BitArchiveProductCost.mass low).size+1)*(low.length.size+1))

theorem target_value (A : ℕ) (low p : Word) :
    (targetRun A low p).1=LiteralPublicSquare.targetWord low p := by
  simp only [targetRun,LiteralPublicSquare.targetWord,multiply_value]

def recoverRun (A : ℕ) (low p : Word) : Run (Option Word) :=
  let target := targetRun A low p
  let budget := (LiteralPublicSquare.bound low p+1).natAbs.size
  let t := budget.size
  let out := triplesRun A low.length (seedRun A low target.1 t)
  (out.1,target.2+out.2+
    128*(A+1)*(low.length+1)^3*(budget+1)^2)

theorem recover_value (A : ℕ) (low p : Word) :
    (recoverRun A low p).1=LiteralPublicSquare.recoverPrepared low p := by
  simp only [recoverRun,LiteralPublicSquare.recoverPrepared,LiteralPublicSquare.rounds,triples_value,seed_value,target_value]

end BitPublicLiftClock

set_option linter.hashCommand false in
#print axioms BitPublicLiftClock.recover_value
