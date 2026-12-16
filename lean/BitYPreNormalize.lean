module

public import BitYPreCoeff
public import BitYPreVector

@[expose] public section

/-! Guarded dense normalization. A nonunit factor leaves the computation
before any inverse is attempted. -/
namespace BitYPre

open BitXCode BitYCost BitYFeasible GuardedCantorArithmetic
open BitCantorDenseCoefficients (Dense)
open BitCantorDenseDegree (lc trim)

variable {S : Type} {e : S → T} {w n : S → ℕ}

def guardResult {n : ℕ} (a : ZMod n) : Result Bool :=
  match GenusTwoCompositeDraw.test a with
  | .zero => .ok false
  | .unit => .ok true
  | .factor d => .factor d

theorem guard_fast {a : ∀ s, ZMod (n s)} (ctx : Modulus e w n) (c : Coeff e w n a) :
    Fast e w (fun s => resultTree T.bit (guardResult (a s))) := by
  have cmp := Coeff.eq ctx c (Coeff.zero ctx)
  apply Fast.split cmp
  · apply (Fast.const (resultTree T.bit (.ok false))).output_eq
    intro s
    have hz : a s.1=0 := of_decide_eq_true s.2
    simp only [guardResult,GenusTwoCompositeDraw.test,ite_eq_left hz]
  · let src := fun s : {s // decide (a s=0)=false} => s.1
    have m := ctx.pull src
    have ar := c.pull src
    have g := (ar.val m).gcd m.num
    have cmp := g.eq_test (Num.const 1)
    apply Fast.split cmp
    · apply (Fast.const (resultTree T.bit (.ok true))).output_eq
      intro s
      have hz : a s.1.1 ≠ 0 := of_decide_eq_false s.1.2
      have hu : (a s.1.1).val.gcd (n s.1.1)=1 := of_decide_eq_true s.2
      simp only [guardResult,GenusTwoCompositeDraw.test,ite_eq_right hz,ite_eq_left hu]
    · let idx := fun s : {s : {s : S // decide (a s=0)=false} //
          decide ((a s.1).val.gcd (n s.1)=1)=false} => s.1
      have out := Fast.factor_tree (fun _ => T.bit) (g.fast.pull idx)
      exact out.output_eq (fun s => by
        have hz : a s.1.1 ≠ 0 := of_decide_eq_false s.1.2
        have hu : (a s.1.1).val.gcd (n s.1.1)≠1 := of_decide_eq_false s.2
        simp only [guardResult,GenusTwoCompositeDraw.test,ite_eq_right hz,ite_eq_right hu]
        rfl)

def normalizeTree {n : ℕ} (a : Dense (ZMod n) × ZMod n) : T :=
  .pair (denseTree a.1) (residue n a.2)

def normalized {n : ℕ} (p : Dense (ZMod n)) (u : Bool) : Result (Dense (ZMod n) × ZMod n) :=
  if u then .ok (trim (BitCantorDenseCoefficients.scale (lc p)⁻¹ p),(lc p)⁻¹)
  else .ok ([],1)

theorem normalize_via_guard {n : ℕ} (p : Dense (ZMod n)) :
    BitCantorDenseEuclid.normalize p = (guardResult (lc p)).bind (normalized p) := by
  rw [BitCantorDenseEuclid.normalize,BitScreenArithmetic.guard_value]
  unfold guardResult
  cases GenusTwoCompositeDraw.test (lc p) <;> rfl

theorem normalize_fast {a : ∀ s, Dense (ZMod (n s))} (ctx : Modulus e w n) (p : Vector e w n a) :
    Fast e w (fun s => resultTree normalizeTree (BitCantorDenseEuclid.normalize (a s))) := by
  let r := fun s => guardResult (lc (a s))
  have pre : Fast e w (fun s => resultTree T.bit (r s)) := guard_fast ctx (p.lc ctx)
  have after : Fast (fun u : ResultInput r => .pair (e u.1.1) (.bit u.1.2)) (fun u => w u.1.1)
      (fun u => resultTree normalizeTree (normalized (a u.1.1) u.1.2)) := by
    let src := fun u : ResultInput r => u.1.1
    let b := fun u : ResultInput r => u.1.2
    have original : Fast (fun u : ResultInput r => .pair (e (src u)) (.bit (b u))) (w ∘ src) (e ∘ src) :=
      Fast.input.left
    have bit : Fast (fun u : ResultInput r => .pair (e (src u)) (.bit (b u))) (w ∘ src) (fun u => .bit (b u)) :=
      Fast.input.right
    have m := ctx.rebase src original
    have av := p.rebase src original
    apply Fast.split bit
    · let ix := fun s : {u : ResultInput r // b u=true} => s.1
      have mm := m.pull ix
      have v := av.pull ix
      have inverse := Coeff.inv mm (Vector.lc mm v)
      have coeffs := Vector.trim mm (Vector.scale mm inverse v)
      have ans := Fast.ok_tree
        (a := fun s => (trim (BitCantorDenseCoefficients.scale (lc (a (src (ix s))))⁻¹ (a (src (ix s)))),
          (lc (a (src (ix s))))⁻¹)) (fun _ => normalizeTree) (coeffs.fast.pair inverse.fast)
      exact ans.output_eq (fun s => by
        have yes : s.1.1.2=true := s.2
        rw [normalized,ite_eq_left yes])
    · let ix := fun s : {u : ResultInput r // b u=false} => s.1
      have one := Coeff.one (m.pull ix)
      have ans := Fast.ok_tree (a := fun _ => ([],1)) (fun _ => normalizeTree) ((Fast.const .nil).pair one.fast)
      exact ans.output_eq (fun s => by
        have no : s.1.1.2=false := s.2
        rw [normalized,no,ite_eq_right (by decide : false ≠ true)])
  exact (Fast.result_bind (fun _ => T.bit) (fun _ => normalizeTree) pre after).output_eq
    (fun s => congrArg (resultTree normalizeTree) (normalize_via_guard (a s)).symm)

end BitYPre
