module

public import BitYPickLoop

@[expose] public section

/-! Only the per-selector cost is needed from table construction.
Charge local selection by a linear scan of the prime-power list. -/
namespace BitYPick
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail)
open BitYDelayCost (closure)
open BitYCarried (vec room Pick Property pickBody pickEnv)
open KalaiLocalRootCRT (PrimePower moduli Tables chooseAll)
open KalaiClassLaw (disc)
open KalaiBinaryClassCursor (Limits)
open BitYBackend (Cost Rate)
open BitPrivateInitializedSlot (raw)
open BitPrivateCachedOutput (drawLimits)
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 5600000
def price (N : ℕ) (L : Limits) (K : ℕ) := cost (room N) L.blocks K (room N)+100

theorem paid (N : ℕ) (L : Limits) (K : ℕ) : Pick N L (bounded N K) (price N L K) := by
  intro fs ok cop le cs t rt sel bits ρ
  let e := pickEnv N L fs t bits ρ
  let x := vec (moduli fs)
  let r := base (disc N) L.blocks e
  have d := idx 4 (integer (disc N)) (env:=e) rfl
  have b := idx 3 (num L.blocks) (env:=e) rfl
  have a := idx 2 x (env:=e) rfl
  have u := idx 1 t (env:=e) rfl
  have w := idx 0 (.bits bits) (env:=e) rfl
  have st : Within ((step.app (index 4)).app (index 3)) e (handler r) 25 :=
    (Within.app (.app .lam d .lam) b .lam).mono (by decide)
  obtain ⟨y,⟨_,_,_,_,_,p,q,j,fit⟩,rep⟩ := loop ok rt sel e (closure tail x e) L.blocks bits
  have costLe := Nat.mul_le_mul_right (termFee (room N) L.blocks K) ok.length
  refine ⟨y,?_,rep⟩
  exact (j.run (q.run (BitYCarried.enter p a st) u) w).mono
    (by unfold price; unfold cost at fit ⊢; omega)

theorem price_rate {X : ℕ→Type} {f : Cost X} (k : ℕ) (r : Rate 0 f) :
    Rate 0 (fun N x=>price N (drawLimits N (raw k N)) (f N x)) := by
  have c := Rate.c (X:=X)
  have w := BitYCarried.span_rate (BitYPrivate.class_scale_rate (X:=X))
  have b := BitYPrivate.raw_draw_block_rate (X:=X) k
  have h := (w.left (((c 15).left w.size).add (c 50))).add (c 11)
  have v := (h.add (BitYClassLabel.root_rate w)).add ((c 300).left w)
  have u := ((v.add ((c 100).left b)).add ((c 20).left (b.left w))).add (c 3000)
  have z := ((b.left u).add ((c 15).left b)).add (c 550)
  have j := ((z.add r).add ((c 38).left w)).add (c 1700)
  exact ((w.left j).add (c 600)).add (c 100)
end
end BitYPick
#print axioms BitYPick.paid
#print axioms BitYPick.price_rate
