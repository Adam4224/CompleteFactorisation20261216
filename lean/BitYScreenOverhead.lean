module

public import BitYScreenSlot

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYPre (indexed add_apply lt_apply le_apply)
open MainPrivateScreenScan (bumpVisit bumpLaunch zeroCounts)
open MainPrivateScreenReports (launchable)
open BitPrivateBandTest (ready passes)
variable {p : Plan} {c : Counts} {x y z l g r e cap : T} {P B K m n : ℕ}

open BitYBackend (Rate Cost)
variable {X : ℕ → Type}

theorem overhead_rate (k d : ℕ) (cols L : Cost X)
    (width : Rate 0 (fun N q => (cols N q).size)) :
    Rate 0 (fun N q => Plan.overhead ⟨k,N,cols N q,d,L N q⟩) := by
  have c := Rate.c (X:=X)
  have b := Rate.bits (X:=X)
  have t := (b.left (((c 159).left b).add (c 192))).add (c 48)
  have h := (((b.add b).add (c 1)).left t).add (c 400)
  have w := ((c 4).left main_time_rate).add (c 1)
  have fee := ((c 5).left (((c 40).add ((c 15).left w)).add (c 500))).add (c 30)
  have vf := (((((update_rate.add pass_rate).add (counter_apply_rate k)).add fee).add
    ((c 50).left w)).add (c 4500))
  have ff := (ready_rate.add ((c 60).left w)).add (c 1300)
  have total := (ff.add (c 900)).add ((c 5).left vf)
  have ex := (((c 38).left b).add ((c 15).left (caps_rows_width_rate k (columns:=cols) width))).add (c 500)
  exact ((total.add ex).add h).add (c 34000)

end BitYScreen
#print axioms BitYScreen.overhead_rate
