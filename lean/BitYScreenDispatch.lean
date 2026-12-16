module

public import BitYScreenLaunch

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

variable {bits : List Bool}
theorem dispatch_cost (pos : 0<a) (fit : a≤p.N) (cop : a.Coprime p.N)
    (source : BitYSource.Source p.N l p.launch) (exit : Exit p a n y B)
    (ρ t g : T) (ts : List Bool) :
    Closed p dispatch (link (.pair y (.bits bits)) dispatch (link .nil slots (slotEnv p a g l t ρ ts)))
      (B+extra p n+1000) := by
  let e := link .nil slots (slotEnv p a g l t ρ ts)
  cases exit with
  | stop reason =>
    have d := within_eval% dispatch at (link (.pair (stopT reason) (.bits bits)) dispatch e) using []
    exact ⟨_,_,0,d,Or.inl (Or.inr ⟨_,bits,rfl⟩),by omega⟩
  | @discard c v f eq =>
    have d := within_eval% dispatch at (link (.pair (dropT v) (.bits bits)) dispatch e) using []
    exact ⟨_,_,p.budget c,d,Or.inr ⟨v,c,f,le_rfl,Or.inr (Or.inl ⟨bits,rfl⟩)⟩,by omega⟩
  | @launch c v u s f eq state ok =>
    subst n
    let h := link (.pair (launchT v u) (.bits bits)) dispatch e
    let q := frameN launchBody [v,u,.nil] h
    obtain ⟨out,I,B,launch,settled,pay⟩ := launch_body (bits:=bits) s state ok f source pos fit cop
      (indexed 8 (ρ:=q) rfl) (indexed 6 rfl) (indexed 12 rfl) (indexed 2 rfl) (indexed 1 rfl) (indexed 3 rfl)
    have d := within_eval% dispatch at h using [launch]
    exact ⟨out,_,B,d,settled,by omega⟩

theorem slots_cost (pos : 0<a) (fit : a≤p.N) (cop : a.Coprime p.N)
    (gate : Gate p g) (source : BitYSource.Source p.N l p.launch) (f : Funded p c t)
    (ρ : T) (ts : List Bool) :
    Closed p slots (link .nil slots (slotEnv p a g l t ρ ts))
      (p.fee 5+p.budget c+extra p c.rows+33000) := by
  let h := link .nil slots (slotEnv p a g l t ρ ts)
  obtain ⟨z,i,B,q,res,pay⟩ := requested (bits:=ts) (pos.trans_le fit) pos fit gate f
    (indexed 8 (ρ:=h) rfl) (indexed 2 rfl) (indexed 6 rfl) (indexed 5 rfl) (indexed 3 rfl) (indexed 1 rfl)
  rcases res with ⟨rfl,rfl⟩ | ⟨y,bits,rfl,ex⟩
  · have d := within_eval% slots at h using [q]
    exact ⟨.nil,_,0,d,Or.inl (Or.inl rfl),by omega⟩
  · obtain ⟨out,I,M,d,settled,left⟩ := dispatch_cost (bits:=bits) pos fit cop source ex ρ t g ts
    have go := within_eval% slots at h using [q,d]
    exact ⟨out,_,M,go,settled,by omega⟩
end BitYScreen
#print axioms BitYScreen.slots_cost
