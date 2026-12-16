module

public import BitTapePreHitMainCompare

@[expose] public section

/-! Route a direct rational factor without field work, a field factor
without comparison, and only the residue case through the two squares
and guarded gcd. The unfinished field control is an explicit argument. -/
noncomputable section
namespace BitTape.PreHit.Main.Joined
open BitYBackend (Call Final Rate)
open BitTape.Pick
open BitTape.Pick.Finish (m n)
open BitTape.Pick.Live (actual)
open BitTape.Rational
open BitTape.Law (seeds)
open SparseSolverField (width)
open LateAuxiliarySchedule (base)
open BitSparseCost (front canonical)
open Exact (first widthKey)
open KalaiExactCoin (Word value encode)
open LiteralSparsePacket (write)
open Filter
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 200000
variable {k N j : ℕ} {tail : List Bool}
open ReachedVerifiedFactorOutput (Factor)
open BitTape.Pick.Scalar (num)
open BitPublicFinalClock (compareRun)
open BitTape.Rational.Branch (choose choose_yes choose_no)



variable (P : Block Stack) (z : Final k N)

def finish := (unlessFound P).seq (unlessFound check)
def solver := program.seq (finish P).draw
def bill (field : ℕ) := steps z + 1 + (field+2+1+(limit N+2))

/-- Obligations concern only the two successful field endpoints. An
early factor need preserve neither the private residue nor any log. -/
structure Fields (field : ℕ) : Prop where
  factor : ∀ (i : Fin z.call.rows) (a : ZMod N), rational z=.row a →
    ∀ d : Factor N,route z a=.factor d.val d.property →
    ∃ s, P.Exec (returned z i) s field ∧ answer s d
  residue : ∀ (i : Fin z.call.rows) (a : ZMod N), rational z=.row a →
    ∀ r v,route z a=.row v → scalar z=some r →
    ∃ s, P.Exec (returned z i) s field ∧ pair s r v

variable {P z} {field : ℕ} {d : Factor N}

theorem stop [NeZero N] (big : 1<N) (i : Fin z.call.rows)
    (f : Fields P z field) (done : Main.Stage.Completed z d) :
    ∃ s, (finish P).Exec (returned z i) s (field+2+1+(limit N+2)) ∧ answer s d := by
  have fact := (layout z big i).2.2.2.2.2.2
  rcases dichotomy z done with early|⟨a,pass,via⟩
  · rw [early] at fact
    have out : answer (returned z i) d := fact
    exact ⟨_,((give big out P).seq (give big out check)).mono (by omega),out⟩
  rw [pass] at fact
  have no : returned z i (.inr .factor)=[] := fact
  rcases via with middle|⟨r,v,fieldHit,privateHit,sq,cmp⟩
  · obtain ⟨s,h,out⟩ := f.factor i a pass d middle
    exact ⟨_,((proceed no h).seq (give big out check)).mono (by omega),out⟩
  · obtain ⟨s,h,p⟩ := f.residue i a pass r v fieldHit privateHit
    have cmpRun := proceed p.2.2.2.1 (checked p sq cmp)
    exact ⟨_,(proceed no h).seq cmpRun,rfl⟩

theorem complete [NeZero N] (big : 1<N) (good : Build.Live.Ready z.call)
    (ord : (z.scalars.map Prod.fst).Pairwise (·<·)) (f : Fields P z field)
    (hit : Main.Stage.Paid z.call z.call.mark tail) (done : Main.Stage.Completed z d) :
    ∃ pre s, z.call.tail=pre++tail ∧
      pre.length=z.call.mark+(3*z.call.rows+z.call.chart.1)*width z.call.rows ∧
      (solver P).Exec (initial z) s pre (bill z field) ∧ answer s d := by
  obtain ⟨w,i,word,len,g⟩ := paid z big good ord hit
  obtain ⟨s,last,out⟩ := stop big i f done
  have h := g.seq last.draw
  rw [List.append_nil] at h
  exact ⟨w,s,word,len,h,out⟩

theorem ceiling (late : 15≤k) {q : BitYBackend.Cost (Final k)}
    (hq : Rate (2*base k) q) :
    Rate (2*base k) (fun N (z : Final k N)=>2*bill z (q N z)) := by
  have c := Rate.c (X:=Final k)
  have p := (c 512).left ((Rate.bits.add (c 1)).pow 3)
  have one := (c 1).widen hq.sign
  have two := (c 2).widen hq.sign
  have g := ((hq.add two).add one).add ((p.add (c 2)).widen hq.sign)
  refine (((rate late).add two).add ((c 2).left g)).mono (Eventually.of_forall ?_)
  intro N x
  unfold bill time limit
  rw [Nat.mul_add,Nat.mul_add _ _ 1,Nat.mul_one]

end BitTape.PreHit.Main.Joined
#print axioms BitTape.PreHit.Main.Joined.complete
#print axioms BitTape.PreHit.Main.Joined.ceiling
