module

public import BitYSetupDecision

@[expose] public section

/-! Curried numerical field guard with ordinary initialized record input,
including every signed tape adjustment, polynomial content, lead check,
anchor derivative and proper factor return. -/
namespace BitYSetup
open BitXCode BitYCost BitYFamily BitYProbeCount BitYProbe
open RoughInitializedSetupPacket (Accepted)
open RoughFieldProbeComposition (Records)
open LateOpenedFamilyBudget (levels)
open NativeMixedLedger (FieldSlot)
open LateUniformProbeFamily (width)
open BitIntegerProbeCursor (recordForm)
open BitPrivateInitializedSlot (cache)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
noncomputable section
open LateOpenedProbePayoff (Data)
open LateOpenedFieldColumns (Seed)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open ReachedVerifiedFactorOutput (Factor)
open BitDenseSeededWatchdog (Runtime)
open BitProbePaidLoops (Run)
open MainInternalChildLoop (Outcome)
open FieldIncidences (Form)
open BitXCode (index)
namespace Field
open BitYFeasible
open BitYPre hiding frame
open BitYMetadata (Signed)
open MainParentChildIncidences (tapeForm)
namespace Guard


def core := BitYSeed.body fast
def exponent := BitYSeed.exp fast
def body := T.app (.lam core) (.mk (index 6) (.mk (index 5) (.mk (index 3)
  (.mk (index 2) (.mk (index 1) .arg)))))
def program := lambdas 7 body

def ctx (s : Input) (ρ : T) :=
  frame (tree s.xs) body (frame s.v (lambdas 1 body)
    (frame (num s.r) (lambdas 2 body) (frame (num s.Q) (lambdas 3 body)
      (frame .nil (lambdas 4 body) (frame (num s.n) (lambdas 5 body)
        (frame (num s.N) (lambdas 6 body) ρ))))))

theorem run (s : Input) (ρ : T) :
    Within body (ctx s ρ) (decision s) ((weight s+2)^exponent+60) := by
  have a := exact_cost (BitYTrie.frame_counted 6 (num s.N) (ρ:=ctx s ρ) rfl)
  have b := exact_cost (BitYTrie.frame_counted 5 (num s.n) (ρ:=ctx s ρ) rfl)
  have c := exact_cost (BitYTrie.frame_counted 3 (num s.Q) (ρ:=ctx s ρ) rfl)
  have d := exact_cost (BitYTrie.frame_counted 2 (num s.r) (ρ:=ctx s ρ) rfl)
  have f := exact_cost (BitYTrie.frame_counted 1 s.v (ρ:=ctx s ρ) rfl)
  refine (Within.app .lam (a.mk (b.mk (c.mk (d.mk (f.mk Within.arg)))))
    (BitYSeed.priced fast s _)).mono ?_
  unfold exponent
  omega

theorem counted {N n Q r K B : ℕ} [NeZero N] {f : Form (n+2)} {v : T}
    {xs : List (Option ℤ)} {a b c d e g h ρ : T} {i j k l m o p : ℕ}
    (hN : Within a ρ (num N) i) (hn : Within b ρ (num n) j) (hi : Within c ρ .nil k)
    (hQ : Within d ρ (num Q) l) (hr : Within e ρ (num r) m) (hf : Within g ρ v o)
    (hx : Within h ρ (tree xs) p)
    (cost : ∀ t, Call v (num t.val) (integer (f t)) K)
    (base : ∀ t, (f t).natAbs.size ≤ B) (tape : ∀ t, (read xs t).natAbs.size ≤ B) :
    Within (.app (.app (.app (.app (.app (.app (.app program a) b) c) d) e) g) h) ρ
      (out (BitNumericalFieldSetup.run (N:=N) Q r f xs))
      (i+j+k+l+m+o+p+(N.size+n+Q.size+r.size+xs.length+K+B+2)^exponent+80) := by
  let s : Input := ⟨N,n,Q,r,f,v,xs,K,B,NeZero.pos N,cost,base,tape⟩
  rw [decision_eq f xs v K B cost base tape]
  refine (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app (Within.app .lam hN .lam) hn .lam) hi .lam) hQ .lam)
    hr .lam) hf .lam) hx (run s ρ)).mono ?_
  dsimp only [weight,s]
  omega

theorem reads_small (xs : List (Option ℤ)) : ∃ B, ∀ i, (read xs i).natAbs.size ≤ B := by
  refine ⟨(Finset.range xs.length).sup (fun i => (read xs i).natAbs.size),?_⟩
  intro i
  by_cases h : i<xs.length
  · exact Finset.le_sup (f:=fun i => (read xs i).natAbs.size) (Finset.mem_range.mpr h)
  simp [read,List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem realizes (ρ : T) : Realizes RunR (@BitNumericalFieldSetup.run) program ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  rintro Q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  intro f v hf
  apply Realizes.lam
  intro xs w hw
  rw [tree_exact hw]
  obtain ⟨K,cost⟩ := BitYMetadata.oracle hf
  obtain ⟨Bt,tape⟩ := reads_small xs
  let b := fun t => (f t).natAbs.size
  let B := Bt + Finset.univ.sup b
  have bound : ∀ t, (f t).natAbs.size ≤ B := fun t =>
    (Finset.le_sup (f:=b) (Finset.mem_univ t)).trans (Nat.le_add_left _ _)
  have readSize : ∀ t, (read xs t).natAbs.size ≤ B :=
    fun t => (tape t).trans (Nat.le_add_right _ _)
  let s : Input := ⟨N,n,Q,r,f,v,xs,K,B,NeZero.pos N,cost,bound,readSize⟩
  refine ⟨out (BitNumericalFieldSetup.run (N:=N) Q r f xs),?_,out_ok _⟩
  rw [decision_eq f xs v K B cost bound readSize]
  exact (run s ρ).value

end Guard
end Field
end
end BitYSetup
#print axioms BitYSetup.Field.Guard.realizes
#print axioms BitYSetup.Field.Guard.counted
