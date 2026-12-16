module

public import BitYReconstructAtom

@[expose] public section

noncomputable section
namespace BitYReconstruct
open BitXCode BitYCost
open BitYPublic (RAtom RWord RRecords)
open MainInternalRequestLoop (Atom)
open PrivateWordProduct (Records)
open LiteralPhysicalFieldData (atomWord copies)
open LiteralPublicOrder (Word initial)
open BitPublicOrderClock (Run width mulTicks scaleRun productRun)
open BitPublicBackendClock (atomsRun productsOn)
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
variable {x y z ρ u t r : T} {A B i j k l n : ℕ}

def atomsCode (M H X : T) := meterMap (.mk (.literal atomHead) (.mk M H)) (suc M) X
def atomsWork (B : ℕ) := atomWork B+loopOver B+100

theorem atoms_as_map (A : ℕ) (a : ℤ) (xs : List Atom) :
    atomsRun A a xs = (xs.map (fun v => (atomRun A a v).1),mapBill (atomRun A a) (A+1) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [atomsRun,ih,List.map_cons,mapBill,List.foldr_cons,atomRun,negativeFee]
    congr 1
    omega

theorem atoms_counted {M H X : T} {a : ℤ} {xs : List Atom}
    (m : Within M ρ (num A) i) (h : Within H ρ (integer a) j)
    (x : Within X ρ (listTree coordTree xs) k) (fit : (atomsRun A a xs).2.size≤B) :
    Within (atomsCode M H X) ρ (runTree (listTree wordTree) (atomsRun A a xs))
      (i+i+j+k+atomsWork B*(atomsRun A a xs).2) := by
  let f := atomRun A a
  rw [atoms_as_map] at fit ⊢
  have base : (A+1).size≤B := by
    apply le_trans _ fit
    rw [mapBill_sum]
    exact Nat.size_le_size (Nat.le_add_left _ _)
  have ad := (Nat.size_le_size (Nat.le_succ A)).trans base
  have good (v : Atom) (hv : v∈xs) :
      Call (.pair atomHead (.pair (num A) (integer a))) (coordTree v) (runTree wordTree (f v))
        (atomWork B*(f v).2) :=
    atom_counted A B a v ((Nat.size_le_size (mapBill_ge f (A+1) hv)).trans fit)
  have out := meter_map_counted f coordTree wordTree xs
    (Within.mk (Within.literal (y:=atomHead)) (Within.mk m h)) (suc_small m ad) x fit good
  have count := map_count_le (fun v => (f v).2) (xs:=xs) (fun v _ => by
    have h := mul_ticks_width A a (v.point.1:ℤ)
    unfold f atomRun
    dsimp only
    omega)
  have bound := Nat.mul_le_mul_right (loopOver B) count
  have e : 15*B+25≤atomsWork B*(A+1) := by
    have l := Nat.le_mul_of_pos_right (atomsWork B) (show 0<A+1 by omega)
    unfold atomsWork loopOver at l ⊢
    omega
  have sums : (xs.map (fun a => atomWork B*(f a).2)).sum+xs.length*loopOver B≤
      atomsWork B*(xs.map (fun a => (f a).2)).sum := by
    rw [list_sum_scale]
    apply (Nat.add_le_add_left bound _).trans
    rw [Nat.mul_comm ((xs.map (fun a => (f a).2)).sum),←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by unfold atomsWork; omega)
  refine out.mono ?_
  rw [mapBill_sum,Nat.mul_add]
  change _ ≤ i+i+j+k+
    (atomsWork B*(xs.map (fun a => (f a).2)).sum+atomsWork B*(A+1))
  omega

end BitYReconstruct
#print axioms BitYReconstruct.atoms_counted
