module

public import BitYPublicPrefixParser

@[expose] public section

/-! Polynomial costs of strip width and unit tariffs. -/
namespace BitYFlagLaunch
open BitXCode BitYCost BitYPublic
open BitYSparseCode (idx)
open BitYPublic.Transaction (widthFee maxCost sizeFee unitFee)
open BitPrivateBudgetedRank (Strip width)
open BitSparsePacketReadClock (word word_slots)
open BitYFeasible (Small)
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000
noncomputable section

variable {S : Type} {w f g a b : S → ℕ} {s : S → Strip}

theorem maxCost_small (x : Small w f) (y : Small w a) (z : Small w b) :
    Small w (fun t => maxCost (f t) (a t) (b t)) :=
  ((((Small.const 2).mul y).add ((Small.const 2).mul z)).add ((Small.const 38).mul x.bits)).add
    (.const 38)

theorem sizeFee_small (x : Small w (fun i => (f i).size)) :
    Small w (fun t => sizeFee (f t)) :=
  ((Small.const 38).mul x).add (.const 30)

theorem widthFee_small (lim : Small w (fun t => Floor.Strip.size (s t))) :
    Small w (fun t => widthFee (s t)) := by
  have a0 : Small w (fun t => (s t).q.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  have a1 : Small w (fun t => (s t).M.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  have a2 : Small w (fun t => (s t).V.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  have a3 : Small w (fun t => (s t).Q.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  have a4 : Small w (fun t => (s t).r.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  have a5 : Small w (fun t => (s t).slope.size) :=
    lim.mono (by intro t; unfold Floor.Strip.size; omega)
  exact (maxCost_small a0 (sizeFee_small a0)
    (maxCost_small a1 (sizeFee_small a1)
      (maxCost_small a2 (sizeFee_small a2)
        (maxCost_small a3 (sizeFee_small a3)
          (maxCost_small a4 (sizeFee_small a4) (sizeFee_small a5)))))).add (.const 2)

theorem powFee_small (x : Small w f) :
    Small w (fun t => BitYArithmetic.powCost (f t) 2) := by
  have r := (Small.const 1).max (x.pow 2).bits
  have step := ((Small.const 2).mul (r.mul (((Small.const 64).mul r).add (.const 60)))).add (.const 77)
  exact ((Small.const (2:ℕ).size).mul step).add (.const 18)

theorem width_small (lim : Small w (fun t => Floor.Strip.size (s t))) :
    Small w (fun t => width (s t)) :=
  lim.mono (by intro t; unfold width Floor.Strip.size; omega)

theorem unitFee_small (lim : Small w (fun t => Floor.Strip.size (s t))) :
    Small w (fun t => unitFee (s t)) := by
  have z := width_small lim
  have y := z.add (.const 1)
  have p := (Small.const 16).mul y
  let c := Small.const (w:=w)
  have x := (widthFee_small lim).add ((c 15).mul z.bits)
  have u := x.add ((c (16:ℕ).size).mul (((c 64).mul y.bits).add (c 60)))
  exact ((u.add (powFee_small p)).add
    ((c (64:ℕ).size).mul (((c 64).mul (p.pow 2).bits).add (c 60)))).add (c 200)


end
end BitYFlagLaunch
#print axioms BitYFlagLaunch.unitFee_small
