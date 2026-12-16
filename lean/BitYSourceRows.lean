module

public import BitYSourceFold
public import BitPrivateRowVerify

@[expose] public section

/-! The part of the row predicate that depends on the returned words.
Labels agree separately by the structure of the prime traversal. -/
namespace BitYSource
open BitXCode BitYCost
open BitYPublic (RPair RAtom RWord RRecords)
open BitYFeasible (Fast Small Num)
open BitYFlag (Link Sequence Block Recs Atoms Factors)
open BitYPre (Coeff Modulus)
open BitYProbeCount (packList fstFast sndFast request)
open BitYSparseCode (push)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
noncomputable section

variable {S U α : Type} {e : S→T} {w n : S→ℕ} {R : Rel α} {xs : S→List α}

open BitPrivateRowVerify
open NativeEulerJacobi (binary_power)
open BitYFlag (power mult atoms point rational factors)
variable {as : S→Word} {fs : S→SmallPart.Factors} {rs : S→Records} {q r a : S→ℕ}

theorem liftMod (ctx : Modulus e w n) :
    Modulus (Link.input (R:=R) (xs:=xs) e) (Link.width w) (fun z=>n z.src) :=
  ⟨fun z=>ctx.large z.src,Link.number ctx.num⟩

theorem residual (ctx : Modulus e w n) (h : Factors e w fs) :
    Coeff e w n (fun s=>factorResidue (n s) (fs s)) := by
  have eq (m : ℕ) (l : SmallPart.Factors) :
      factorResidue m l=(l.map fun t=>(t.1:ZMod m)^t.2).prod := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      obtain ⟨p,b⟩ := t
      rw [factorResidue,binary_power,List.map_cons,List.prod_cons,ih]
  simp only [eq]
  exact prod ctx h.seq _ (power (liftMod ctx) (Coeff.ofNat (liftMod ctx) (factors h).1)
    (factors h).2)

theorem correctors (ctx : Modulus e w n) (hq : Num e w q) (h : Atoms e w as) :
    Coeff e w n (fun s=>((as s).map (correction (n s) (q s))).prod) := by
  refine prod ctx h.seq _ ?_
  exact Coeff.mul (liftMod ctx) (Coeff.neg (liftMod ctx) (Coeff.ofNat (liftMod ctx) (Link.number hq)))
    (Coeff.inv (liftMod ctx) (residual (liftMod ctx) (rational h)))

theorem points (ctx : Modulus e w n) (hq : Num e w q) (hr : Num e w r)
    (h : Atoms e w as) :
    Coeff (Link.input (R:=RAtom) (xs:=as) e) (Link.width w) (fun z=>n z.src)
      (fun z=>atom (n z.src) (q z.src) (r z.src) z.a) := by
  have m := liftMod (R:=RAtom) (xs:=as) ctx
  have slope := Coeff.mul m (Coeff.ofNat m (Link.number hr))
    (Coeff.inv m (Coeff.ofNat m (Link.number hq)))
  have val := Coeff.add m (Coeff.ofNat m (point h).1)
    (Coeff.neg m (Coeff.mul m (Coeff.ofNat m (point h).2) slope))
  simpa only [atom,Int.cast_natCast,sub_eq_add_neg] using val

theorem value (ctx : Modulus e w n) (hq : Num e w q) (hr : Num e w r) (h : Recs e w rs) :
    Coeff e w n (fun s=>rowValue (n s) (q s) (r s) (rs s)) := by
  simp only [rowValue,binary_power]
  refine prod ctx h.seq _ (power (liftMod ctx) (Coeff.mul (liftMod ctx)
    (correctors (liftMod ctx) (Link.number hq) (atoms h)) ?_) (mult h))
  exact prod (liftMod ctx) (atoms h).seq _
    (points (liftMod ctx) (Link.number hq) (Link.number hr) (atoms h))

theorem unit {z : ∀ s,ZMod (n s)} (ctx : Modulus e w n) (v : Coeff e w n z) :
    Fast e w (fun s=>.bit (unitTest (z s))) := by
  refine (Num.eq_test ((Coeff.val ctx v).gcd ctx.num) (.const 1)).output_eq (fun s=>?_)
  simp only [unitTest,Nat.Coprime]

theorem units (ctx : Modulus e w n) (hq : Num e w q) (hr : Num e w r) (h : Recs e w rs) :
    Fast e w (fun s=>.bit (unitsTest (n s) (q s) (r s) (rs s))) :=
  every h.seq _ (every (atoms h).seq _ (unit (liftMod (liftMod ctx))
    (points (liftMod ctx) (Link.number hq) (Link.number hr) (atoms h))))

def test (N Q r a : ℕ) (rows : Records) :=
  if unitsTest N Q r rows then decide (rowValue N Q r rows=(a:ZMod N)) else false

theorem tested (ctx : Modulus e w n) (hq : Num e w q) (hr : Num e w r)
    (ha : Num e w a) (h : Recs e w rs) :
    Fast e w (fun s=>.bit (test (n s) (q s) (r s) (a s) (rs s))) := by
  have eq := Coeff.eq ctx (value ctx hq hr h) (Coeff.ofNat ctx ha)
  refine (BitYProbeCount.chooseBit (units ctx hq hr h) eq (Fast.const .nil)).output_eq ?_
  intro s
  unfold test
  split <;> rfl

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.tested
