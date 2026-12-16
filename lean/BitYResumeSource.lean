module

public import BitYResumeData
public import BitYRowsRate

@[expose] public section

/-! The data object evaluated before probing supplies the original
coefficient closures and a priced auxiliary tape accessor. -/
namespace BitYResume
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 7400000

open BitYSetup (get RSeed Rows)
open BitYProbeCount (access)
open BitYFlag (RData AuxCalls)
open RoughFieldProbeComposition (Records)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open FifthIncoming (envSize)
open BitYBaseCalls (Coefficients)
open NativeMixedLedger (FieldSlot)

variable {k N n m : ℕ} [NeZero N] {ρ d x y r : T}
  {p : Records n m} {S : Seed N n (M N)} {U : Seed N m (fieldHeight k N)}
  {large : 64 ≤ N.size} {jp : 0 < N.size} {env : 0 < envSize (M N)}
  {pool : 0 < envSize (fieldHeight k N)}

theorem object
    (widths : ∀ i : FieldSlot N.size, NativeMixedPrepared.Family.width (N:=N) i≤LateUniformProbeFamily.width N)
    (cert : RoughSourcedProbeCursor.Certificate S U large jp env pool p)
    (a : get ρ 16 = num k) (b : get ρ 15 = num N)
    (c : get ρ 9 = num n) (e : get ρ 8 = num m)
    (f : get ρ 4 = x) (g : get ρ 3 = y) (h : get ρ 2 = r)
    (sx : RSeed N n (M N) S x) (sy : RSeed N m (fieldHeight k N) U y)
    (hx : Coefficients N n x) (hy : Coefficients N m y)
    (hp : Rows n m p r) (ev : Eval src ρ d) :
    let D := RoughSourcedProbeCursor.data S U large jp env pool widths p cert
    RData k N n m D d ∧ Coefficients N n d.left ∧ Coefficients N m d.right.left ∧
      AuxCalls D d (access N.size+500) := by
  have ak : Realizes RN k (index 16) ρ := ⟨_,(idx 16 _ a).value,rfl⟩
  have aN : Realizes RN N (index 15) ρ := ⟨_,(idx 15 _ b).value,rfl⟩
  have an : Realizes RN n (index 9) ρ := ⟨_,(idx 9 _ c).value,rfl⟩
  have am : Realizes RN m (index 8) ρ := ⟨_,(idx 8 _ e).value,rfl⟩
  have ax : Realizes (RSeed N n (M N)) S (index 4) ρ := ⟨_,(idx 4 _ f).value,sx⟩
  have ay : Realizes (RSeed N m (fieldHeight k N)) U (index 3) ρ := ⟨_,(idx 3 _ g).value,sy⟩
  have ap : Realizes (Rows n m) p (index 2) ρ := ⟨_,(idx 2 _ h).value,hp⟩
  have t := ((((YPrograms.correct.RoughSourcedProbeCursor.data ρ).app ak).app aN).app an).app am
  have l := (((t.app (erased (inferInstance : NeZero N) ρ)).app ax).app ay).app (erased large ρ)
  have q := (((l.app (erased jp ρ)).app (erased env ρ)).app (erased pool ρ)).app (erased widths ρ)
  obtain ⟨v,run,rel⟩ := (q.app ap).app (erased cert ρ)
  rw [BitYProbeCount.evaluation_unique run ev] at rel
  obtain ⟨h₁,h₂,_⟩ := retained ev
  refine ⟨rel,?_,?_,aux_access cert.size ?_ rel ev⟩
  · rwa [h₁,f]
  · rwa [h₂,g]
  · rwa [h]

end
end BitYResume
#print axioms BitYResume.object
