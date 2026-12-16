module

public import Batteries.Tactic.OpenPrivate
public import BitArchiveProductCost
import all BitArchiveProductCost

@[expose] public section

/-! Astra 6.2. Coefficient operations of the reached public product and
square lift. A multiplication is charged by the product of the actual
operand widths, using one shift-add for each bit of the shorter operand. -/
namespace BitPublicOrderClock

open LiteralPublicOrder
open BitArchiveProductCost (mass add_mass scale_mass convolve_mass step_mass reduce_mass)
open private tail_bounds convolve_len from BitArchiveProductCost

set_option maxHeartbeats 3900000
set_option maxRecDepth 18000

abbrev Run (α : Type) := α×ℕ

def naturalProduct (a : ℕ) : ℕ→ℕ :=
  Nat.binaryRec 0 (fun bit _ accumulated => accumulated+accumulated+(if bit then a else 0))

theorem natural_value (a b : ℕ) : naturalProduct a b=a*b := by
  induction' b using Nat.binaryRec with bit b ih
  · simp [naturalProduct,Nat.binaryRec_zero]
  ·
    rw [naturalProduct,Nat.binaryRec_eq]
    · change naturalProduct a b+naturalProduct a b+(if bit then a else 0)=a*Nat.bit bit b
      rw [ih]
      cases bit <;> simp [Nat.bit_val] <;> ring
    · simp

def orderedProduct (a b : ℕ) : ℕ :=
  if b.size≤a.size then naturalProduct a b else naturalProduct b a

theorem ordered_value (a b : ℕ) : orderedProduct a b=a*b := by
  unfold orderedProduct
  split <;> simp [natural_value,Nat.mul_comm]

def signedProduct : ℤ→ℤ→ℤ
  | .ofNat a,.ofNat b => (orderedProduct a b:ℤ)
  | .ofNat a,.negSucc b => -(orderedProduct a (b+1):ℤ)
  | .negSucc a,.ofNat b => -(orderedProduct (a+1) b:ℤ)
  | .negSucc a,.negSucc b => (orderedProduct (a+1) (b+1):ℤ)

theorem signed_value (a b : ℤ) : signedProduct a b=a*b := by
  cases a <;> cases b <;> push_cast at * <;>
    simp [signedProduct,ordered_value,Int.negSucc_eq] <;> ring

def width (a : ℤ) : ℕ := a.natAbs.size+1

def addTicks (A : ℕ) (x y : ℤ) : ℕ := 16*(A+1)*(width x+width y+1)
def mulTicks (A : ℕ) (x y : ℤ) : ℕ := 16*(A+1)*(width x+1)*(width y+1)

/-- Shared list tails are returned after one branch. The live cells in the
paired prefix each pay a signed addition and the corresponding accesses. -/
def addRun (A : ℕ) : Word→Word→Run Word
  | [],q => (q,A+1)
  | p,[] => (p,A+1)
  | x::p,y::q =>
    let tail := addRun A p q
    ((x+y)::tail.1, addTicks A x y+tail.2)

theorem add_value (A : ℕ) (p q : Word) : (addRun A p q).1=add p q := by
  induction p generalizing q with
  | nil => cases q <;> rfl
  | cons x p ih =>
    cases q with
    | nil => rfl
    | cons y q => simp only [addRun,add,ih]

def scaleRun (A : ℕ) (x : ℤ) : Word→Run Word
  | [] => ([],A+1)
  | y::q =>
    let tail := scaleRun A x q
    (signedProduct x y::tail.1,mulTicks A x y+tail.2)

theorem scale_value (A : ℕ) (x : ℤ) (q : Word) : (scaleRun A x q).1=scale x q := by
  induction q with
  | nil => rfl
  | cons y q ih => simp only [scaleRun,scale,List.map_cons,signed_value,ih]

def convolveRun (A : ℕ) : Word→Word→Run Word
  | [],_ => ([],A+1)
  | x::p,q =>
    let tail := convolveRun A p q
    let scaled := scaleRun A x q
    let out := addRun A scaled.1 (0::tail.1)
    (out.1,tail.2+scaled.2+out.2+(A+1))

theorem convolve_value (A : ℕ) (p q : Word) : (convolveRun A p q).1=convolve p q := by
  induction p with
  | nil => rfl
  | cons x p ih => simp only [convolveRun,convolve,add_value,scale_value,ih]

def stepRun (A : ℕ) (low p : Word) (a : ℤ) : Run Word :=
  let last := (p.getLast?).getD 0
  let scaled := scaleRun A (-last) low
  let out := addRun A (a::p.dropLast) scaled.1
  (out.1,scaled.2+out.2+4*(A+1)*(p.length+1)*(width last+1))

theorem step_value (A : ℕ) (low p : Word) (a : ℤ) :
    (stepRun A low p a).1=step low p a := by
  simp only [stepRun,step,scale_value,add_value]

def reduceRun (A : ℕ) (low : Word) : Word→Run Word
  | [] => (List.replicate low.length 0,(A+1)*(low.length+1))
  | a::p =>
    let tail := reduceRun A low p
    let out := stepRun A low tail.1 a
    (out.1,tail.2+out.2+(A+1))

theorem reduce_value (A : ℕ) (low p : Word) : (reduceRun A low p).1=reduce low p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [reduceRun,reduce,step_value,ih]

def multiplyRun (A : ℕ) (low p q : Word) : Run Word :=
  let mul := convolveRun A p q
  let rem := reduceRun A low mul.1
  (rem.1,mul.2+rem.2)

theorem multiply_value (A : ℕ) (low p q : Word) :
    (multiplyRun A low p q).1=multiply low p q := by
  simp only [multiplyRun,multiply,convolve_value,reduce_value]

def Fits (p : Word) (w : ℕ) : Prop := ∀x∈p,width x≤w

private theorem mass_member (p : Word) (x : ℤ) (h : x∈p) : x.natAbs≤mass p := by
  induction p with
  | nil => cases h
  | cons y q ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact Nat.le_add_right _ _
    · exact (ih tail).trans (Nat.le_add_left _ _)

theorem fit_mass (p : Word) {w : ℕ} (h : (mass p).size≤w) : Fits p (w+1) :=
  fun x hx=>Nat.add_le_add_right ((Nat.size_le_size (mass_member p x hx)).trans h) _

private theorem size_of_lt {x j : ℕ} (h : x<2^j) : x.size≤j :=
  Nat.le_of_not_gt (fun e=>(Nat.not_lt_of_ge (Nat.lt_size.mp e)) h)

private theorem size_mul (a b : ℕ) : (a*b).size≤a.size+b.size := by
  apply size_of_lt
  rw [pow_add]
  exact (Nat.mul_le_mul_left a (Nat.lt_size_self b).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (Nat.pow_pos (by decide)))

theorem add_bound (A : ℕ) (p q : Word) (u v : ℕ) (hp : Fits p u) (hq : Fits q v) :
    (addRun A p q).2≤(p.length+1)*(16*(A+1)*(u+v+1)) := by
  induction p generalizing q with
  | nil =>
    have fit : A+1≤16*(A+1)*(u+v+1) := by
      nlinarith only [Nat.zero_le (A*u),Nat.zero_le (A*v)]
    cases q <;> simpa only [addRun,List.length_nil,zero_add,one_mul] using fit
  | cons x p ih =>
    cases q with
    | nil =>
      change A+1≤(p.length+2)*(16*(A+1)*(u+v+1))
      have base : A+1≤16*(A+1)*(u+v+1) := by
        nlinarith only [Nat.zero_le (A*u),Nat.zero_le (A*v)]
      exact base.trans (Nat.le_mul_of_pos_left _ (by omega))
    | cons y q =>
      have head : addTicks A x y≤16*(A+1)*(u+v+1) := by
        unfold addTicks
        apply Nat.mul_le_mul_left
        have one := hp x (List.mem_cons_self)
        have two := hq y (List.mem_cons_self)
        omega
      have tail := ih q (fun z hz=>hp z (List.mem_cons_of_mem _ hz))
        (fun z hz=>hq z (List.mem_cons_of_mem _ hz))
      calc (addRun A (x::p) (y::q)).2 ≤
          16*(A+1)*(u+v+1)+(p.length+1)*(16*(A+1)*(u+v+1)) := Nat.add_le_add head tail
        _ = ((x::p).length+1)*(16*(A+1)*(u+v+1)) := by rw [List.length_cons]; ring

theorem scale_bound (A : ℕ) (x : ℤ) (q : Word) (u v : ℕ) (hx : width x≤u) (hq : Fits q v) :
    (scaleRun A x q).2≤(q.length+1)*(16*(A+1)*(u+1)*(v+1)) := by
  induction q with
  | nil =>
    change A+1≤(0+1)*(16*(A+1)*(u+1)*(v+1))
    nlinarith only [Nat.zero_le (A*u),Nat.zero_le (A*v),Nat.zero_le (u*v),Nat.zero_le (A*u*v)]
  | cons y q ih =>
    have head : mulTicks A x y≤16*(A+1)*(u+1)*(v+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx 1))
        (Nat.add_le_add_right (hq y (List.mem_cons_self)) 1)
    calc (scaleRun A x (y::q)).2 ≤
        16*(A+1)*(u+1)*(v+1)+(q.length+1)*(16*(A+1)*(u+1)*(v+1)) :=
          Nat.add_le_add head (ih (fun z hz=>hq z (List.mem_cons_of_mem _ hz)))
      _ = ((y::q).length+1)*(16*(A+1)*(u+1)*(v+1)) := by rw [List.length_cons]; ring

theorem convolve_bound (A : ℕ) (p q : Word) (u v : ℕ)
    (hp : (mass p).size≤u) (hq : (mass q).size≤v) :
    (convolveRun A p q).2≤(p.length+1)*((q.length+1)*(96*(A+1)*(u+2)*(v+2))) := by
  let D := (u+2)*(v+2)
  let K := (q.length+1)*(16*(A+1)*D)
  have unit : A+1≤K := by
    have a : A+1≤16*(A+1) := by omega
    exact (a.trans (Nat.le_mul_of_pos_right _ (by dsimp [D]; positivity))).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  induction p with
  | nil =>
    change A+1≤(0+1)*((q.length+1)*(96*(A+1)*(u+2)*(v+2)))
    calc
      _ ≤ K := unit
      _ ≤ 6*K := Nat.le_mul_of_pos_left _ (by decide)
      _ = _ := by dsimp only [K,D]; ring
  | cons x p ih =>
    have lt : (mass p).size≤u :=
      (Nat.size_le_size (show mass p≤mass (x::p) from Nat.le_add_left _ _)).trans hp
    have wx : width x≤u+1 := fit_mass _ hp _ (List.mem_cons_self)
    have ax : x.natAbs.size≤u := by unfold width at wx; omega
    have scaled : (mass (scale x q)).size≤u+v := by
      rw [scale_mass]
      exact (size_mul _ _).trans (Nat.add_le_add ax hq)
    have previous : (mass (0::convolve p q)).size≤u+v := by
      simp only [mass,Int.natAbs_zero,zero_add]
      exact (Nat.size_le_size (convolve_mass p q)).trans ((size_mul _ _).trans (Nat.add_le_add lt hq))
    have first : (scaleRun A x q).2≤K := by
      simpa only [K,D,Nat.mul_assoc] using scale_bound A x q (u+1) (v+1) wx (fit_mass _ hq)
    have sum4 : u+v+1+(u+v+1)+1≤4*D := by dsimp [D]; nlinarith only [Nat.zero_le (u*v)]
    have len : (scale x q).length=q.length := by simp [scale]
    have second : (addRun A (scale x q) (0::convolve p q)).2≤4*K := by
      have price := add_bound A (scale x q) (0::convolve p q) (u+v+1) (u+v+1)
        (fit_mass _ scaled) (fit_mass _ previous)
      rw [len] at price
      exact price.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (16*(A+1)) sum4)).trans_eq
        (by dsimp only [K]; ring))
    simp only [convolveRun,scale_value,convolve_value,List.length_cons,Nat.succ_eq_add_one]
    calc
      _ ≤ (p.length+1)*((q.length+1)*(96*(A+1)*(u+2)*(v+2)))+K+4*K+K :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ih lt) first) second) unit
      _ = _ := by dsimp only [K,D]; ring

theorem reduction_width (low p : Word) :
    (mass (reduce low p)).size≤p.length*(1+mass low).size+(mass p).size := by
  apply size_of_lt
  rw [pow_add, Nat.mul_comm p.length, pow_mul]
  exact ((reduce_mass low p).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self (mass p)) (Nat.pow_pos (by omega)))).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_size_self (1+mass low)).le _))

def hornerTicks (A d v w : ℕ) := 128*(A+1)*(d+2)*(v+2)*(w+2)

theorem step_bound (A : ℕ) (low p : Word) (a : ℤ) (d v w : ℕ)
    (hl : low.length≤d) (hp : p.length≤d) (vfit : (mass low).size≤v)
    (pfit : (mass p).size≤w) (afit : width a≤w+1) :
    (stepRun A low p a).2+(A+1)≤hornerTicks A d v w := by
  let x := (p.getLast?).getD 0
  let W := (d+2)*(16*(A+1)*(v+2)*(w+2))
  have wx : width x≤w+1 :=
    Nat.add_le_add_right ((Nat.size_le_size (tail_bounds p).2).trans pfit) _
  have wneg : width (-x)≤w+1 := by rwa [width,Int.natAbs_neg]
  have scaled : (mass (scale (-x) low)).size≤v+w := by
    rw [scale_mass,Int.natAbs_neg]
    have small : x.natAbs.size≤w := by unfold width at wx; omega
    exact (size_mul _ _).trans (by omega)
  have trim : Fits p.dropLast (w+1) := fit_mass _ ((Nat.size_le_size (tail_bounds p).1).trans pfit)
  have prefixFit : Fits (a::p.dropLast) (w+1) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact afit
    · exact trim z h
  have preLen : (a::p.dropLast).length+1≤d+2 := by
    rw [List.length_cons,List.length_dropLast]
    omega
  have first : (scaleRun A (-x) low).2≤W := by
    calc
      _ ≤ (low.length+1)*(16*(A+1)*(w+2)*(v+2)) :=
        scale_bound A (-x) low (w+1) (v+1) wneg (fit_mass _ vfit)
      _ ≤ (d+2)*(16*(A+1)*(w+2)*(v+2)) := Nat.mul_le_mul_right _ (by omega)
      _ = W := by dsimp only [W]; ring
  have second : (addRun A (a::p.dropLast) (scale (-x) low)).2≤2*W := by
    have sum : w+1+(v+w+1)+1≤2*((v+2)*(w+2)) := by nlinarith only [Nat.zero_le (v*w)]
    calc
      _ ≤ ((a::p.dropLast).length+1)*(16*(A+1)*(w+1+(v+w+1)+1)) :=
        add_bound A (a::p.dropLast) _ _ _ prefixFit (fit_mass _ scaled)
      _ ≤ (d+2)*(16*(A+1)*(2*((v+2)*(w+2)))) :=
        Nat.mul_le_mul preLen (Nat.mul_le_mul_left _ sum)
      _ = 2*W := by dsimp only [W]; ring
  have links : 4*(A+1)*(p.length+1)*(width x+1)≤W := by
    have bound : (p.length+1)*(width x+1)≤(d+2)*(w+2) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right wx 1)
    calc
      _ = 4*(A+1)*((p.length+1)*(width x+1)) := by ring
      _ ≤ 4*(A+1)*((d+2)*(w+2)) := Nat.mul_le_mul_left _ bound
      _ ≤ 16*(A+1)*((d+2)*(w+2)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (16*(A+1)*((d+2)*(w+2)))*(v+2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = W := by dsimp only [W]; ring
  have unit : A+1≤W := by
    calc
      _ ≤ 16*(A+1) := by omega
      _ ≤ (16*(A+1))*((v+2)*(w+2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ (d+2)*(16*(A+1)*((v+2)*(w+2))) := Nat.le_mul_of_pos_left _ (by omega)
      _ = W := by dsimp only [W]; ring
  simp only [stepRun,scale_value]
  change (scaleRun A (-x) low).2+(addRun A (a::p.dropLast) (scale (-x) low)).2+
    4*(A+1)*(p.length+1)*(width x+1)+(A+1)≤_
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first second) links) unit).trans
    ((show W+2*W+W+W=5*W by ring).le.trans
      ((Nat.mul_le_mul_right W (show 5≤8 by decide)).trans_eq (by dsimp only [hornerTicks,W]; ring)))

theorem reduce_bound (A : ℕ) (low p : Word) (pos : 0<low.length) (u v w : ℕ)
    (pv : (mass p).size≤u) (lv : (mass low).size≤v)
    (room : u+p.length*(1+mass low).size≤w) :
    (reduceRun A low p).2≤(p.length+1)*hornerTicks A low.length v w := by
  induction p with
  | nil =>
    change (A+1)*(low.length+1)≤(0+1)*hornerTicks A low.length v w
    simp only [zero_add,one_mul]
    exact (Nat.mul_le_mul (show A+1≤128*(A+1) by omega) (show low.length+1≤low.length+2 by omega)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0<v+2)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0<w+2)))
  | cons a p ih =>
    have psmall : (mass p).size≤u :=
      (Nat.size_le_size (show mass p≤mass (a::p) from Nat.le_add_left _ _)).trans pv
    have rest : u+p.length*(1+mass low).size≤w := by
      refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) u).trans room
      simp
    have long : (mass (reduce low p)).size≤w := (reduction_width low p).trans
      ((Nat.add_le_add_left psmall _).trans (by rwa [Nat.add_comm]))
    have uw : u≤w := (Nat.le_add_right _ _).trans room
    have small : width a≤w+1 := fit_mass _ (pv.trans uw) a (List.mem_cons_self)
    have step := step_bound A low (reduce low p) a low.length v w le_rfl
      (reduce_length low p pos).le lv long small
    simp only [reduceRun,reduce_value,List.length_cons,Nat.succ_eq_add_one]
    calc
      _ = (reduceRun A low p).2+((stepRun A low (reduce low p) a).2+(A+1)) := by ring
      _ ≤ (p.length+1)*hornerTicks A low.length v w+hornerTicks A low.length v w :=
        Nat.add_le_add (ih psmall rest) step
      _ = _ := by ring

def multiplyTicks (A d v u w L : ℕ) : ℕ :=
  (d+1)^2*(96*(A+1)*(u+2)*(w+2))+
    (2*d+1)*hornerTicks A d v (u+w+2*d*L)

/-- Both active operands of a product use their actual mass widths. In
particular a bounded fresh atom has linear cost in a long accumulator. -/
theorem multiply_bound (A : ℕ) (low p q : Word) (pos : 0<low.length) (u w v : ℕ)
    (hp : p.length≤low.length) (hq : q.length≤low.length)
    (pu : (mass p).size≤u) (qw : (mass q).size≤w) (lv : (mass low).size≤v) :
    (multiplyRun A low p q).2≤multiplyTicks A low.length v u w (1+mass low).size := by
  let d := low.length
  let L := (1+mass low).size
  let c := convolve p q
  have cLen : c.length≤2*d := (convolve_len p q).trans (by omega)
  have cw : (mass c).size≤u+w :=
    (Nat.size_le_size (convolve_mass p q)).trans ((size_mul _ _).trans (Nat.add_le_add pu qw))
  have room : u+w+c.length*L≤u+w+2*d*L :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ cLen) _
  have hconvolve := convolve_bound A p q u w pu qw
  have hreduce := reduce_bound A low c pos (u+w) v (u+w+2*d*L) cw lv room
  have hmul : (p.length+1)*(q.length+1)≤(d+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.add_le_add_right hp _) (Nat.add_le_add_right hq _)
  unfold multiplyTicks
  simp only [multiplyRun,convolve_value]
  apply Nat.add_le_add
  · calc
      _ ≤ (p.length+1)*((q.length+1)*(96*(A+1)*(u+2)*(w+2))) := hconvolve
      _ = ((p.length+1)*(q.length+1))*(96*(A+1)*(u+2)*(w+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hmul
  · exact hreduce.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right cLen 1))

def productRun (A : ℕ) (low : Word) : List Word→Word→Run Word
  | [],start => (start,A+1)
  | head::rest,start =>
    let multiplied := multiplyRun A low start head
    let tail := productRun A low rest multiplied.1
    (tail.1,multiplied.2+tail.2+(A+1))

theorem product_value (A : ℕ) (low : Word) (args : List Word) (start : Word) :
    (productRun A low args start).1=args.foldl (multiply low) start := by
  induction args generalizing start with
  | nil => rfl
  | cons a as ih => simp only [productRun,List.foldl_cons,multiply_value,ih]

/-- A single rectangular word-product bound usable for all prefixes. -/
theorem product_bound (A : ℕ) (low : Word) (pos : 0<low.length) (args : List Word)
    (start : Word) (b u B : ℕ) (startLength : start.length=low.length)
    (startMass : mass start≤2^u) (leaves : ∀w∈args,w.length≤low.length ∧ mass w≤2^b)
    (limit : u+args.length*(b+2*low.length*(1+mass low).size)≤B) :
    let T := multiplyTicks A low.length (mass low).size (B+1) (b+1) (1+mass low).size
    (productRun A low args start).2≤(args.length+1)*(T+(A+1)) := by
  intro T
  let d := low.length
  let L := (1+mass low).size
  let g := b+2*d*L
  induction args generalizing start u with
  | nil =>
    change A+1≤(0+1)*(T+(A+1))
    omega
  | cons head rest ih =>
    obtain ⟨len,small⟩ := leaves head (List.mem_cons_self)
    have ub : u≤B := (Nat.le_add_right _ _).trans limit
    have startBits : (mass start).size≤B+1 := by
      have up := Nat.size_le_size startMass
      rw [Nat.size_pow] at up
      exact up.trans (Nat.add_le_add_right ub 1)
    have atomBits : (mass head).size≤b+1 := by
      have up := Nat.size_le_size small
      rwa [Nat.size_pow] at up
    have bill : (multiplyRun A low start head).2≤T :=
      multiply_bound A low start head pos (B+1) (b+1) (mass low).size
        startLength.le len startBits atomBits le_rfl
    have mlimit : (1+mass low)^(2*d)≤2^(2*d*L) := by
      calc
        _ ≤ (2^L)^(2*d) := Nat.pow_le_pow_left (Nat.lt_size_self (1+mass low)).le _
        _ = _ := by rw [←pow_mul,Nat.mul_comm L]
    have next : mass (multiply low start head)≤2^(u+g) := by
      calc
        _ ≤ (1+mass low)^(2*d)*(mass start*mass head) :=
          BitArchiveProductCost.multiply_mass low start head startLength.le len
        _ ≤ 2^(2*d*L)*(2^u*2^b) := Nat.mul_le_mul mlimit (Nat.mul_le_mul startMass small)
        _ = 2^(u+g) := by rw [←pow_add,←pow_add]; congr 1; dsimp only [g]; omega
    have room : (u+g)+rest.length*g≤B := by
      have eq : (u+g)+rest.length*g=u+(head::rest).length*g := by
        rw [List.length_cons,Nat.succ_mul]; omega
      rw [eq]
      exact limit
    have tail := ih (multiply low start head) (u+g) (reduce_length low _ pos)
      next (fun w hw=>leaves w (List.mem_cons_of_mem _ hw)) room
    simp only [productRun,multiply_value,List.length_cons,Nat.succ_eq_add_one]
    calc
      _ ≤ T+(rest.length+1)*(T+(A+1))+(A+1) :=
        Nat.add_le_add_right (Nat.add_le_add bill tail) _
      _ = _ := by ring

end BitPublicOrderClock

set_option linter.hashCommand false in
#print axioms BitPublicOrderClock.multiply_value
set_option linter.hashCommand false in
#print axioms BitPublicOrderClock.multiply_bound
set_option linter.hashCommand false in
#print axioms BitPublicOrderClock.product_bound
