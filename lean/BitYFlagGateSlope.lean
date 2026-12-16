module

public import BitYPublicDescent

@[expose] public section

/-! The slope subroutine receives a decoded pair and a factor label.
Its polynomial depends on their bit widths only. -/
noncomputable section
namespace BitYFlagGates
open BitXCode BitYCost BitYPublic
open BitXCode (index)
open BitYSparseCode (push idx)
open BitYPublic.Transaction (Bound Request bonus_run recover)
open BitYPrivate (RFactors)
open BitPrivatePointInput (acceptTest)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report)
open BitAuxiliaryPaidDrive (Pay billedCandidate)
set_option maxRecDepth 34000
set_option maxHeartbeats 3900000
set_option autoImplicit false
variable {fee N prime y Y a b i j n L H M : ℕ} {x r s f g ρ z : T} {bits tail : List Bool}
variable {ans : ℕ × Option (Result N Unit × List Bool)}


open BitYBackend (Rate Cost)
open BitYFeasible (Small)
open BitYPublic.Children (slopeFee)
open BitYArithmetic (divCost_le)

def scale (s : (ℕ×ℕ)×ℕ) := s.1.1.size+s.1.2.size+s.2.size

theorem small : Small scale (fun s=>slopeFee s.1 s.2) := by
  have a := Small.scale (w:=scale)
  have p : Small scale (fun s=>s.2.size) := a.mono (by intro s; unfold scale; omega)
  have u : Small scale (fun s=>s.1.1.size) := a.mono (by intro s; unfold scale; omega)
  have v : Small scale (fun s=>s.1.2.size) := a.mono (by intro s; unfold scale; omega)
  let c := Small.const (w:=scale)
  have mul := (c 700).mul ((p.add (c 1)).pow 2)
  have inv := BitYPre.residueInvSmall (n:=fun s : (ℕ×ℕ)×ℕ=>s.2) p
  have div := ((c 159).mul p).add (c 192)
  have b := ((((u.mul div).add (v.mul div)).add inv).add mul).add ((c 30).mul p)
  apply (b.add (c 400)).mono
  intro s
  unfold slopeFee BitYPre.residueBasicCost
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add
      (divCost_le (le_refl _) (le_refl _)) (divCost_le (le_refl _) (le_refl _))) _) _) _) _

def slopeCost (N M : ℕ) := (M+(3*N.size+1)+2)^Classical.choose small

theorem slope_bound {v : ℕ×ℕ} {q : ℕ} (hv : v.1.size+v.2.size≤M)
    (hq : q.size≤3*N.size+1) : slopeFee v q ≤ slopeCost N M :=
  (Classical.choose_spec small (v,q)).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hv hq) 2) _)

theorem slope_rate {X : ℕ→Type} {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x=>slopeCost N (m N x)) :=
  ((h.add (((Rate.c 3).left Rate.bits).add (Rate.c 1))).add (Rate.c 2)).pow
    (Classical.choose small)

end BitYFlagGates
set_option linter.hashCommand false in
#print axioms BitYFlagGates.slope_rate
