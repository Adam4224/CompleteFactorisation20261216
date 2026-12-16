module

public import BitYProbeCountDivision
public import BitYFeasible

@[expose] public section

namespace BitYPre
open BitYFeasible

theorem denseDivModPrice_small {S : Type} {e n w : S → ℕ}
    (hn : Small e (fun s => (n s).size)) (hw : Small e w) :
    Small e (fun s => denseDivModPrice (n s) (w s)) := by
  have mod : Small e (fun s => residueBasicCost (n s).size) :=
    (Small.const 700).mul ((hn.add (.const 1)).pow 2)
  have unit : Small e (fun s => denseUnitCost (n s)) := mod.add (.const 90)
  have lead : Small e (fun s => denseLeadRound (n s) (w s)) :=
    (mod.add ((Small.const 15).mul hw)).add (.const 90)
  have prod : Small e (fun s => denseMulRound (n s) (w s)) :=
    (((Small.const 2).mul hw).mul unit).add (.const 120)
  have ins : Small e (fun s => divInspect (n s) (w s)) := (hw.mul lead).add (.const 120)
  have mono : Small e (fun s => monoPrice (n s) (w s)) :=
    ((((Small.const 3).mul ins).add ((Small.const 121).mul hw.bits)).add
      (hw.mul (((Small.const 15).mul hw.bits).add (.const 22)))).add (.const 120)
  have next : Small e (fun s => nextPrice (n s) (w s)) :=
    (((hw.mul prod).add (((hw.add hw).add hw).mul unit)).add ((hw.add hw).mul unit)).add (.const 320)
  have round : Small e (fun s => divisionRound (n s) (w s)) :=
    (((((((Small.const 3).mul ins).add ((Small.const 38).mul hw.bits)).add mono).add next).add
      (hw.mul unit)).add ((Small.const 15).mul (hw.add (.const 1)).bits)).add (.const 440)
  have q := ((hw.add (.const 1)).mul round).add (.const 12)
  exact (((q.add ((Small.const 2).mul ins)).add mod).add
    ((Small.const 15).mul hw.bits)).add (.const 120)

end BitYPre
#print axioms BitYPre.denseDivModPrice_small
