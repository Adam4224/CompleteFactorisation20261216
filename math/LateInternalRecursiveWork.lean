module

public import LateInternalReachedWork
public import LateInternalRecursiveMachine
public import AuxiliaryPrintedWork

@[expose] public section

/-! Astra 6.2. Uniform depth-first work bound on the actual late main
search. It includes failed sibling searches and carried or rejected
labels. The exponential tape type is probability padding only. -/
noncomputable section
namespace LateInternalRecursiveWork

open FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry
open MainInternalChildLoop (Outcome Tape)
open MainInternalRequestLoop (Word)
open MainInternalRecursiveExecution (Recognizers)
open LateInternalRecursiveMachine (Key FamilyTape legal run)
open LateInternalReachedWork (frameWork branches)
open LateInternalStopped (rawCount algCount candCount childrenRoom)
open AuxiliaryExecutedCounters (Calls)
open LateInternalRecursiveMachine (keyAt)
open scoped Classical
set_option maxHeartbeats 11000000
set_option maxRecDepth 26000
universe u

def work {k N n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (g : ℕ→Calls→ℕ) (edge : ℕ) (R : Recognizers N n Q r F H GR GA) (bad : ℤ) :
    (fuel j : ℕ)→Key k N→FamilyTape k N Q r GR GA fuel j→H→ℕ
  | 0,_,_,_,_ => 0
  | fuel+1,j,key,bits,h =>
    let e:=levelBits k N (j+1)
    if key.1.val≤2^e then
      if key.1.val≤2^cut k N e then edge+work g edge R bad fuel (j+1) key (bits key).1 h
      else
        let go := fun z q (t : ZMod q) u=>
          if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z
          else (z,.failed)
        let cost := fun z q (t : ZMod q) u=>
          if ok : legal k N q then work g edge R bad fuel (j+1) (keyAt ok t) u z
          else 0
        edge+frameWork (g e) k e key.1.val key.2 R bad go cost (bits key).2 h
    else edge

structure LocalBudget (k N one edge : ℕ) (g : ℕ→Calls→ℕ) : Prop where
  edgeLe : edge≤one
  frame : ∀j (u : Calls),let e:=levelBits k N (j+1)
    u.raw≤rawCount k N e → u.algebraic≤algCount k N e → u.candidates≤candCount N → edge+g e u≤one

private theorem grow (one B d : ℕ) : one+B*(one*(1+B)^d)≤one*(1+B)^(d+1) := by
  have positive : 0<1+B := by omega
  have onePow : 1≤(1+B)^d := Nat.one_le_pow _ _ positive
  have paid := Nat.mul_le_mul_left one onePow
  simp only [Nat.mul_one] at paid
  calc
    _ ≤ one*(1+B)^d+B*(one*(1+B)^d) := Nat.add_le_add_right paid _
    _ = _ := by rw [pow_succ,Nat.mul_add,Nat.mul_one]; simp only [Nat.mul_add,Nat.mul_one];ac_rfl

theorem bound {k N n Q r one edge : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (g : ℕ→Calls→ℕ) (limit : LocalBudget k N one edge g)
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) :
    ∀ fuel j (key : Key k N) (bits : FamilyTape k N Q r GR GA fuel j) h,
      work g edge R bad fuel j key bits h≤one*(1+max 1 (branches N))^fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro j _key _bits _h
    exact Nat.zero_le _
  | succ fuel ih =>
    intro j key bits h
    let e:=levelBits k N (j+1)
    let B:=max 1 (branches N)
    let old:=one*(1+B)^fuel
    have B1 : 1≤B := le_max_left _ _
    have growBudget : one+B*old≤one*(1+B)^(fuel+1) := grow one B fuel
    by_cases cap : key.1.val≤2^e
    · by_cases carried : key.1.val≤2^cut k N e
      · simp only [work,e,if_pos cap,if_pos carried]
        have old' := ih (j+1) key (bits key).1 h
        have up : old≤B*old := (Nat.one_mul old).symm.le.trans (Nat.mul_le_mul_right _ B1)
        exact (Nat.add_le_add limit.edgeLe (old'.trans up)).trans growBudget
      · let go := fun (z : H) q (t : ZMod q) (u : FamilyTape k N Q r GR GA fuel (j+1))=>
          if ok : legal k N q then run R bad fuel (j+1) (keyAt ok t) u z else (z,.failed)
        let cost := fun (z : H) q (t : ZMod q) (u : FamilyTape k N Q r GR GA fuel (j+1))=>
          if ok : legal k N q then work g edge R bad fuel (j+1) (keyAt ok t) u z else 0
        have localPrice (u : Calls) (a : u.raw≤rawCount k N e) (b : u.algebraic≤algCount k N e)
            (c : u.candidates≤candCount N) : g e u≤one-edge := by
          have p := limit.frame j u a b c
          change edge+g e u≤one at p
          omega
        have sub (z : H) q (t : ZMod q) (u : FamilyTape k N Q r GR GA fuel (j+1)) : cost z q t u≤old := by
          by_cases ok : legal k N q
          · simpa only [cost,dif_pos ok] using ih (j+1) (keyAt ok t) u z
          · simp only [cost,dif_neg ok,Nat.zero_le]
        have price := LateInternalReachedWork.frameBound (g e) k e key.1.val key.2 R bad go cost
          (one-edge) old localPrice sub (bits key).2 h
        have tree : branches N*old≤B*old := Nat.mul_le_mul_right _ (le_max_right _ _)
        have ed : edge+frameWork (g e) k e key.1.val key.2 R bad go cost (bits key).2 h≤one+B*old := calc
          _ ≤ edge+((one-edge)+branches N*old) := Nat.add_le_add_left price edge
          _ = one+branches N*old := by rw [←Nat.add_assoc,Nat.add_sub_of_le limit.edgeLe]
          _ ≤ one+B*old := Nat.add_le_add_left tree one
        have node : work g edge R bad (fuel+1) j key bits h≤one+B*old := by
          simpa only [work,e,if_pos cap,if_neg carried,go,cost] using ed
        exact node.trans growBudget
    · simp only [work,e,if_neg cap]
      exact limit.edgeLe.trans ((Nat.le_add_right _ _).trans growBudget)

theorem polynomialBranches (N : ℕ) : 1+max 1 (branches N)≤1024*(N.size+1)^2 := by
  have aux : branches N=AuxiliaryExecutionWork.branches N := rfl
  have bound : 1+branches N≤1024*(N.size+1)^2 := by
    rw [aux]
    exact AuxiliaryPrintedWork.branchesPolynomial N
  have q : 1≤(N.size+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  by_cases g : branches N≤1
  · rw [max_eq_left g]
    omega
  · rw [max_eq_right (Nat.le_of_not_ge g)]
    exact bound

theorem shaped {k N n Q r one edge : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (g : ℕ→Calls→ℕ) (limit : LocalBudget k N one edge g)
    (R : Recognizers N n Q r F H GR GA) (bad : ℤ) (j : ℕ) (key : Key k N)
    (bits : FamilyTape k N Q r GR GA N.size.size j) (h : H) :
    work g edge R bad N.size.size j key bits h≤one*(1024*(N.size+1)^2)^N.size.size :=
  (bound g limit R bad _ j key bits h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (polynomialBranches N) _))

end LateInternalRecursiveWork
set_option linter.hashCommand false in
#print axioms LateInternalRecursiveWork.shaped
