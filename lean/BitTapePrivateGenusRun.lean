module

public import BitTapePrivateGenusMount

@[expose] public section

/-! Exact physical node execution, including the original packet suffix.
The stage price exposes only one divided cofactor and the packet loop. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num)
open TreeIO (state tape width token)
open BitTape.Compact (bin)
open BitTape.Pair (Port setup)
open BitYPre (outcomeTree reportedTree)
open GuardedCantorRecognition (cutoff)
open SmallDivisor (out)
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000

def drained (a z d j : ℕ) (v : T) :=
  Sum.elim (state (packed a z d v) false) (Packets.ready a z 0 j (present v))

def unwrapped (a z d : ℕ) (v result : T) :=
  Sum.elim (setup (tape (packed a z d v)) [] (tape result) []) (Packets.ready a z 0 0 (present v))

def finishPrice (a z d j : ℕ) (v : T) :=
  let result := chooseResult v j
  RawPair.price endCode (packed a z d v) j (token result) 0 (40*width result+50)+
    Clear.execCost erase (unwrapped a z d v result)+4*width result+9

theorem finish_exec (a z d j : ℕ) (v : T) : finish.Exec (drained a z d j v)
    (Block.fill Packets.Port (state (chooseResult v j) false)) (finishPrice a z d j v) := by
  let result := chooseResult v j
  let m : Store Wide Cell := Sum.elim (setup [] [] (tape result) []) (fun _=>[])
  have u := cableOut.subrun (m:=drained a z d j v) (s:=unwrapped a z d v result)
    (RawPair.run (ends a z d v j)) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> first | rfl | exact TreeIO.bin_token _) (by
      rintro (i|i) e
      · cases i <;> first | rfl | cases e
      · cases i <;> first | rfl | cases e)
  have c := Clear.run erase (unwrapped a z d v result)
  have em : Clear.done erase (unwrapped a z d v result)=m := by
    funext i
    rcases i with i|i
    · cases i <;> rfl
    · cases i <;> rfl
  rw [em] at c
  have v : (Block.move (Sum.inl Port.first) (Sum.inl Port.x) (by decide)).Exec m
      (Block.fill Packets.Port (state result false)) (4*(tape result).length+7) :=
    Block.move_exec _ _ (by decide) rfl rfl rfl rfl (by
      rintro (i|i) a b
      · cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim
      · rfl)
  refine (u.seq (c.seq v)).mono ?_
  simp only [finishPrice,TreeIO.tape_len,result]
  omega

def dividerFee (a z : ℕ) := 50*(a.size+z.size)+150

def declareFee (y L h a : ℕ) (v : T) :=
  let z := cutoff y
  let d := allot y L
  TreeIO.bill bootCode (input y L h a) (params a z d) true (bootVisits y L)+1+
  Suspend.roundFee divCode sealCode (params a z d) (Divide.source a 0 (min a (z+1)))
    (reportedTree (SmallFactorPreparation.trialDivisor a z)) (packed a z d v)
    true false (dividerFee a z) (prepVisits a+20) (Divide.price a z)

theorem declare_run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L h : ℕ) (pos : 0<a) :
    let v := planned (decision rh grh pos y)
    declare.Exec (state (input y L h a) true) (state (packed a (cutoff y) (allot y L) v) false)
      [] (declareFee y L h a v) := by
  let z := cutoff y
  let c := allot y L
  have act := Suspend.go (div_call a z c) (Divide.exec a z).draw (seal_run rh grh pos z c)
  exact (TreeIO.one (boot_call y L h a)).draw.seq act

def actual (y L h a j : ℕ) (v : T) :=
  let z := cutoff y
  let d := allot y L
  declareFee y L h a v+bootPrice a z d v+Packets.quote a z d+finishPrice a z d j v+3

theorem node_exact (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (y L h a : ℕ) (pos : 0<a)
    {w t : List Bool} {o : SmallFactorDispatcher.Outcome a}
    (r : SmallFactorStreamedWalk.node rh grh a y L pos w=some (o,t)) :
    let v := planned (decision rh grh pos y)
    ∃ (u : List Bool) (d : Option (SmallFactorBranch.Divisor a)), w=u++t ∧ node.Exec (state (input y L h a) true)
      (state (outcomeTree o) false) u (actual y L h a (out d) v) := by
  let z := cutoff y
  let c := allot y L
  let v := planned (decision rh grh pos y)
  obtain ⟨d,big,raw,tgt⟩ := node_packets rh grh pos y L r
  obtain ⟨u,wu,path⟩ := Packets.all big raw
  have mid := packets.drawRun (m:=prepared a z c v (present v)) (s:=drained a z c (out d) v) path
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) h
      · rfl
      · cases i <;> cases h)
  have a₀ := (mount_exec a z c v).draw
  have b := (finish_exec a z c (out d) v).draw
  have stage := a₀.seq (mid.seq b)
  simp only [List.append_nil,List.nil_append] at stage
  have run := (declare_run rh grh a y L h pos).seq (Private.hide_exec stage)
  rw [List.nil_append,tgt] at run
  refine ⟨u,d,wu,run.mono ?_⟩
  unfold actual
  dsimp only [v,z,c]
  omega

end BitTape.Private.Genus
#print axioms BitTape.Private.Genus.node_exact
