module

public import LiteralPublicOrder
public import PublicSquareSeedCounter
public import Mathlib.Data.List.OfFn

@[expose] public section

/-! Astra 6.2. Lift and test the public square on integer coefficient
words. Precision, seeds, target arithmetic and branch checks are numerical. -/
namespace LiteralPublicRootLift
open LiteralPublicOrder
open scoped Polynomial
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000

abbrev Q (low : Word) := AdjoinRoot (modulus low)
theorem add_repr (low p q : Word) : inOrder low (add p q)=inOrder low p+inOrder low q := by
  simp only [inOrder,value_add,map_add]

theorem sub_repr (low p q : Word) : inOrder low (sub p q)=inOrder low p-inOrder low q := by
  simp only [inOrder,value_sub,map_sub]

theorem scale_repr (low p : Word) (a : ℤ) : inOrder low (scale a p)=(a:Q low)*inOrder low p := by
  simp only [inOrder,value_scale,map_mul,AdjoinRoot.mk_C]
  exact congrArg (fun x => x * inOrder low p) (map_intCast (AdjoinRoot.of (modulus low)) a)

theorem initial_repr (low : Word) (pos : 0<low.length) (a : ℤ) :
    inOrder low (initial low.length a)=(a:Q low) := by
  simp only [inOrder,initial_value pos,AdjoinRoot.mk_C]
  exact map_intCast (AdjoinRoot.of (modulus low)) a

theorem map_repr (low p : Word) (plen : p.length=low.length) (f : ℤ→ℤ) :
    inOrder low (p.map f) =
    ((AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun).symm
      (fun i=>f (((AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun) (inOrder low p) i)) := by
  let c := (AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun
  apply c.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  have hi : i.val<p.length := by simpa only [plen,←modulus_degree low] using i.isLt
  have hmi : i.val<(p.map f).length := by simpa only [List.length_map] using hi
  change c (inOrder low (p.map f)) i=f (c (inOrder low p) i)
  simp only [c,coordinate _ _ (by simpa only [List.length_map] using plen : (p.map f).length=low.length),
    coordinate _ _ plen,List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hmi,List.getElem_map]

theorem center_repr (low p : Word) (plen : p.length=low.length) (q : ℤ) :
    inOrder low (coefficientMod q p)=HenselCertificate.reduceOrder (modulus_lead low).2 q (inOrder low p) :=
  map_repr low p plen _

theorem div_repr (low p : Word) (plen : p.length=low.length) :
    inOrder low (coefficientDiv 4 p)=BinaryReconstruction.divideByFour (modulus_lead low).2 (inOrder low p) :=
  map_repr low p plen _

def checkSeed (low target w y b : Word) : Bool :=
  let delta := sub target (multiply low w w)
  let c := coefficientDiv 4 delta
  divisible 4 delta &&
    (divisible 2 (sub (sub c (multiply low y y)) (multiply low w y)) &&
      divisible 2 (sub (initial low.length 1) (multiply low w b)))

def liftStep (low w c : Word) (state : ℤ × Word × Word) : ℤ × Word × Word :=
  let (q,y,b) := state
  let u := add y (multiply low (sub (sub c (multiply low y y)) (multiply low w y)) b)
  let v := multiply low b (sub (initial low.length 2) (multiply low (add (scale 2 u) w) b))
  let next := q^2
  (next,coefficientMod next u,coefficientMod next v)

def iterate (low w c : Word) : ℕ → ℤ × Word × Word → ℤ × Word × Word
  | 0,s => s
  | t+1,s => iterate low w c t (liftStep low w c s)

def branch (low target : Word) (t : ℕ) (w y b : Word) : Word :=
  let c := coefficientDiv 4 (sub target (multiply low w w))
  let s := iterate low w c t (2,y,b)
  add w (scale 2 (coefficientMod s.1 s.2.1))

def seeds (low target : Word) (t : ℕ) (w y b : Word) : Option Word :=
  if checkSeed low target w y b then
    let a := branch low target t w y b
    if multiply low a a=target then some a else none
  else none

private theorem sub_length (a b : Word) : (sub a b).length=max a.length b.length := by
  simp only [sub,add_length,scale,List.length_map]

theorem lift_width (low w c : Word) (pos : 0<low.length) (state : ℤ × Word × Word)
    (hy : state.2.1.length=low.length) :
    (liftStep low w c state).2.1.length=low.length ∧
      (liftStep low w c state).2.2.length=low.length := by
  rcases state with ⟨q,y,b⟩
  constructor <;> simp only [liftStep,coefficientMod,List.length_map,add_length,
    multiply_length _ _ _ pos,hy,max_self]

noncomputable def asOrder (low : Word) (state : ℤ × Word × Word) : ℤ × Q low × Q low :=
  (state.1,inOrder low state.2.1,inOrder low state.2.2)

theorem step_repr (low w c : Word) (pos : 0<low.length) (q : ℤ) (y b : Word)
    (hy : y.length=low.length) :
    asOrder low (liftStep low w c (q,y,b)) =
      HenselCertificate.run (inOrder low w) (inOrder low c)
        (HenselCertificate.reduceOrder (modulus_lead low).2) 1 (asOrder low (q,y,b)) := by
  let u := add y (multiply low (sub (sub c (multiply low y y)) (multiply low w y)) b)
  let v := multiply low b (sub (initial low.length 2) (multiply low (add (scale 2 u) w) b))
  have hu : u.length=low.length := by simp only [u,add_length,hy,multiply_length _ _ _ pos,max_self]
  have hv : v.length=low.length := multiply_length _ _ _ pos
  change (q^2,inOrder low (coefficientMod (q^2) u),inOrder low (coefficientMod (q^2) v))=_
  rw [center_repr _ _ hu, center_repr _ _ hv]
  simp only [u,v,multiply_order _ _ _ pos,add_repr,sub_repr,scale_repr,initial_repr low pos,
    asOrder,HenselCertificate.run,HenselCertificate.improve,HenselCertificate.improveInverse,pow_two,
    Int.cast_ofNat,add_comm]

theorem iterate_repr (low w c : Word) (pos : 0<low.length) (t : ℕ)
    (state : ℤ × Word × Word)
    (hy : state.2.1.length=low.length) (hb : state.2.2.length=low.length) :
    asOrder low (iterate low w c t state) =
      HenselCertificate.run (inOrder low w) (inOrder low c)
        (HenselCertificate.reduceOrder (modulus_lead low).2) t (asOrder low state) ∧
    (iterate low w c t state).2.1.length=low.length ∧ (iterate low w c t state).2.2.length=low.length := by
  induction t generalizing state with
  | zero => exact ⟨rfl,hy,hb⟩
  | succ t ih =>
    obtain ⟨ylen,blen⟩ := lift_width low w c pos state hy
    obtain ⟨eq,yl,bl⟩ := ih (liftStep low w c state) ylen blen
    rcases state with ⟨q,y,b⟩
    change asOrder low (iterate low w c t (liftStep low w c (q,y,b)))=_ ∧ _
    rw [eq,step_repr low w c pos q y b hy]
    exact ⟨rfl,yl,bl⟩

noncomputable def fromCode (low : Word) (c : BinaryReconstruction.Code (modulus low)) : Word :=
  List.ofFn (fun i=>(c i).val)

theorem code_length (low : Word) (c : BinaryReconstruction.Code (modulus low)) :
    (fromCode low c).length=low.length := by
  simp only [fromCode,List.length_ofFn,modulus_degree]

theorem code_binary (low : Word) (c : BinaryReconstruction.Code (modulus low)) :
    ∀ x∈fromCode low c,x=0 ∨ x=1 := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  change ((c i).val:ℤ)=0 ∨ ((c i).val:ℤ)=1
  have lt := (c i).isLt
  omega

theorem code_repr (low : Word) (c : BinaryReconstruction.Code (modulus low)) :
    inOrder low (fromCode low c)=BinaryReconstruction.rep (modulus_lead low).2 c := by
  let e := (AdjoinRoot.powerBasisAux' (modulus_lead low).2).equivFun
  apply e.injective
  funext i
  have hi : i.val<(fromCode low c).length := by simpa only [fromCode,List.length_ofFn] using i.isLt
  change e (inOrder low (fromCode low c)) i=e (e.symm (fun j=>(c j).val)) i
  rw [LinearEquiv.apply_symm_apply,show e (inOrder low (fromCode low c)) i = _ from coordinate _ _ (code_length _ _) i,
    List.getD_eq_getElem _ _ hi]
  simp [fromCode]

theorem check_valid (low target : Word) (pos : 0<low.length) (ht : target.length=low.length)
    (a y b : BinaryReconstruction.Code (modulus low)) :
    checkSeed low target (fromCode low a) (fromCode low y) (fromCode low b)=true ↔
      BinaryReconstruction.valid (modulus_lead low).2 (inOrder low target) a y b := by
  let w := fromCode low a
  let d := sub target (multiply low w w)
  let c := coefficientDiv 4 d
  have dw : d.length=low.length := by simp only [d,sub_length,ht,multiply_length _ _ _ pos,max_self]
  have cw : c.length=low.length := by simpa only [c,coefficientDiv,List.length_map] using dw
  have ywidth : (sub (sub c (multiply low (fromCode low y) (fromCode low y)))
      (multiply low w (fromCode low y))).length=low.length := by
    simp only [sub_length,cw,multiply_length _ _ _ pos,max_self]
  have bwidth : (sub (initial low.length 1) (multiply low w (fromCode low b))).length=low.length := by
    simp only [sub_length,initial_length,multiply_length _ _ _ pos,max_self]
  change (divisible 4 d &&
    (divisible 2 (sub (sub c (multiply low (fromCode low y) (fromCode low y)))
      (multiply low w (fromCode low y))) &&
    divisible 2 (sub (initial low.length 1) (multiply low w (fromCode low b)))))=true ↔ _
  simp only [Bool.and_eq_true,divisible_order _ _ dw,divisible_order _ _ ywidth,divisible_order _ _ bwidth,
    sub_repr,initial_repr low pos,multiply_order _ _ _ pos,div_repr _ _ dw,code_repr,c,d,w,
    BinaryReconstruction.valid,pow_two,Int.cast_ofNat,Int.cast_one]

theorem word_branch (low target w y b : Word) (pos : 0<low.length) (ht : target.length=low.length)
    (hw : w.length=low.length) (hy : y.length=low.length) (hb : b.length=low.length) (t : ℕ) :
    (branch low target t w y b).length=low.length ∧
    inOrder low (branch low target t w y b)=
      let c := BinaryReconstruction.divideByFour (modulus_lead low).2 (inOrder low target-(inOrder low w)^2)
      let s := HenselCertificate.run (inOrder low w) c
        (HenselCertificate.reduceOrder (modulus_lead low).2) t (2,inOrder low y,inOrder low b)
      inOrder low w+2*HenselCertificate.reduceOrder (modulus_lead low).2 s.1 s.2.1 := by
  let d := sub target (multiply low w w)
  let c := coefficientDiv 4 d
  have dw : d.length=low.length := by simp only [d,sub_length,ht,multiply_length _ _ _ pos,max_self]
  obtain ⟨repr,yl,_⟩ := iterate_repr low w c pos t (2,y,b) hy hb
  refine ⟨?_,?_⟩
  · simp only [branch,add_length,scale,coefficientMod,List.length_map,hw,show
      (iterate low w (coefficientDiv 4 (sub target (multiply low w w))) t (2,y,b)).2.1.length=low.length from yl,max_self]
  · let s := iterate low w c t (2,y,b)
    change inOrder low (add w (scale 2 (coefficientMod s.1 s.2.1)))=_
    rw [add_repr,scale_repr,center_repr _ _ yl]
    have equivC : inOrder low c = BinaryReconstruction.divideByFour (modulus_lead low).2
      (inOrder low target-(inOrder low w)^2) := by
      simp only [c,d,div_repr _ _ dw,sub_repr,multiply_order _ _ _ pos,pow_two]
    rw [show s.1=(asOrder low s).1 from rfl,show inOrder low s.2.1=(asOrder low s).2.1 from rfl,
      show asOrder low s=_ from repr,equivC]
    rfl

end LiteralPublicRootLift
set_option linter.hashCommand false in
#print axioms LiteralPublicRootLift.check_valid
set_option linter.hashCommand false in
#print axioms LiteralPublicRootLift.word_branch
