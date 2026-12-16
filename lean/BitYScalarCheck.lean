module

public import BitYScalarProduct
public import BitYScalarCompare

@[expose] public section

/-! Square comparison and canonical factor recovery on a reached scalar.
The gcd branch is entered only when the two modular squares agree. -/
namespace BitYScalar
open BitXCode BitYCost BitYFeasible BitYPre
open BitPublicModularClock (unitTicks)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

variable {S : Type} {e : S → T} {w n A paid : S → ℕ}

theorem eq_fast {a b : ∀s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hn : Num e w n)
    (ha : Fast e w (fun s => residue (n s) (a s))) (hb : Fast e w (fun s => residue (n s) (b s))) :
    Fast e w (fun s => .bit (decide (a s=b s))) := by
  obtain ⟨pn,_,cn,en⟩ := hn.fast
  obtain ⟨pa,_,ca,ea⟩ := ha
  obtain ⟨pb,_,cb,eb⟩ := hb
  have fee := ((Small.const (w:=w) 700).mul ((hn.width.add (.const 1)).pow 2)).add (.const 18)
  refine ⟨.app (.app (.app zmodEqCode pn) pa) pb,_,((cn.add ca).add cb).add fee,?_⟩
  intro s ρ
  exact mod_eq_counted (pos s) (en s ρ) (ea s ρ) (eb s ρ)

def addBill : T :=
  .mk (.fst (.fst .arg)) (.app (.app addCode (.snd .arg)) (.snd (.fst .arg)))

theorem add_bill {fee : S → ℕ} {x : S → T}
    (h : Fast e w (fun s => .pair (x s) (num (fee s))))
    (small : Small w (fun s => (fee s).size)) (prev : Num e w paid) :
    Fast e w (fun s => .pair (x s) (num (paid s+fee s))) := by
  obtain ⟨p,_,hp,ep⟩ := h
  obtain ⟨r,_,hr,er⟩ := prev.fast
  have step := (((Small.const 15).mul prev.width).add ((Small.const 64).mul small)).add (.const 40)
  refine ⟨.app (.lam addBill) (.mk p r),_,(hp.add hr).add step,?_⟩
  intro s ρ
  let env := T.pair (.pair (.pair (x s) (num (fee s))) (num (paid s))) (.pair addBill (.pair (e s) ρ))
  have i : Within (.snd .arg) env (num (paid s)) 3 := Within.arg.right
  have j : Within (.snd (.fst .arg)) env (num (fee s)) 4 := Within.arg.left.right
  have v : Within (.fst (.fst .arg)) env (x s) 4 := Within.arg.left.left
  have work := Within.mk v (add_apply i j)
  exact (Within.app Within.lam (Within.mk (ep s ρ) (er s ρ)) work).mono (by omega)

def checkTree {n : ℕ} [NeZero n] (A paid : ℕ) (r z : ZMod n) : T :=
  let prior := paid+3*unitTicks A n
  if r^2=z^2 then
    let c := compareTree A r z
    .pair c.left (num (prior+(BitPublicFinalClock.compareRun A r z).2))
  else .pair .nil (num prior)

theorem check_fast {r z : ∀s, ZMod (n s)}
    (pos : ∀s, 0<n s) (hn : Num e w n) (hA : Num e w A) (hp : Num e w paid)
    (hr : Fast e w (fun s => residue (n s) (r s))) (hz : Fast e w (fun s => residue (n s) (z s))) :
    Fast e w (fun s =>
      letI : NeZero (n s) := ⟨(pos s).ne'⟩
      checkTree (A s) (paid s) (r s) (z s)) := by
  have eq := eq_fast pos hn (mul_fast pos hn hr hr) (mul_fast pos hn hz hz)
  let base := hp.add ((Num.const 3).mul (unit_fee hA hn))
  have diff := sub_val pos hn hr hz
  have fee := ((BitYProbeCount.gcd_fee diff hn).add (.const 6)).mul (unit_fee hA hn)
  have cmp := compare_fast pos hA hn hr hz
  let opt (s : S) := letI : NeZero (n s) := ⟨(pos s).ne'⟩; (compareTree (A s) (r s) (z s)).left
  have cmp' : Fast e w (fun s => .pair (opt s)
      (num (((NativePrimeInstructionClock.gcdMeter (r s-z s).val (n s)).2+6)*unitTicks (A s) (n s)))) :=
    cmp.output_eq (fun s => by simp only [opt,compareTree,BitPublicFinalClock.compareRun,T.left])
  have yes := add_bill cmp' fee.width base
  have no := (Fast.const (w:=w) (e:=e) .nil).pair base.fast
  exact (BitYProbeCount.chooseBit eq yes no).output_eq (fun s => by
    simp only [checkTree,pow_two,decide_eq_true_eq,opt,compareTree,BitPublicFinalClock.compareRun,T.left])

end BitYScalar

#print axioms BitYScalar.check_fast
