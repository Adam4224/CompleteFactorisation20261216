module

public import BitYPublicSource

@[expose] public section

/-! Map a successful mounted source to its draw index and word.
The index is the position of this very draw, even on repeated draws. -/
namespace BitYPublic
open BitXCode BitYCost
open NativePhysicalPrepared (Returned)
open PrivateWordProduct (Records)
open MainInternalRequestLoop (Atom Word)
open MainInternalChildLoop (Outcome)
open BitAuxiliaryPaidDrive (Pay)
open SmallFactorStreamedTrials (Input)
open BitAuxiliaryNumberSchedule (Schedule Frame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open BitYSetup.Field (OutcomeR)
open BitYPre (indexed add_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitXCode (index)
open BitPublicPaidPivot (queue scan)
open PrivateFactorSearchLoop (consReturned)

namespace Fields
open BitAuxiliaryPaidMounted (source)
open LateAuxiliaryOrderedPivot (Draw)
open BitPublicPaidPivot (fields)
open ReachedAuxiliaryPivot (tag)

variable {run t v F B ρ : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {fee tick N n p K U : ℕ} {S : Schedule} {xs : List Draw}
  {forms : Fin xs.length → FieldIncidences.Form (n+2)}
  {bad : Fin xs.length → ℤ} {on : Prop}

def stamp : T := .mk (.fst .arg)
  (mapTree (.snd .arg) (.mk (.fst (.snd (index 1))) (value (.snd .arg))))

def attempt (run : T) : T :=
  .app (.lam stamp)
    (invoke run (index 13) (index 12) (index 11) (index 10) (index 9) (index 8)
      (.fst (.fst .arg)) (.fst (.snd (.fst .arg))) (index 3)
      (.app succCode (.app succCode (index 6)))
      (.app (index 5) (.fst (.snd .arg))) (.app (index 4) (.fst (.snd .arg)))
      (.snd (.snd .arg)))

def body (run : T) : T := .app (.lam (Scan.loop (attempt run)))
  (.mk (index 5) (.mk (.literal (num 0)) .arg))
def code (run : T) := lambdas 12 (body run)

def capture (run : T) (fee tick N : ℕ) (t v : T) (n : ℕ) (F B ρ : T) :=
  (frame B (lambdas 2 (body run))
    (frame F (lambdas 3 (body run))
    (frame (num n) (lambdas 4 (body run))
    (frame v (lambdas 5 (body run))
    (frame t (lambdas 6 (body run))
    (frame (num N) (lambdas 7 (body run))
    (frame (num tick) (lambdas 8 (body run))
    (frame (num fee) (lambdas 9 (body run))
    (frame .nil (lambdas 10 (body run))
    (frame .nil (lambdas 11 (body run))
    ρ))))))))))

def cap (run : T) (fee tick N : ℕ) (t v : T) (n : ℕ) (F B ρ : T)
    (p : ℕ) (bits : List Bool) :=
  frame (.bits bits) (body run)
    (frame (num p) (.lam (body run)) (capture run fee tick N t v n F B ρ))

def trial (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (fee tick N : ℕ)
    (S : Schedule) (xs : List Draw) {n : ℕ} (forms : Fin xs.length → FieldIncidences.Form (n+2))
    (bad : Fin xs.length → ℤ) (p : ℕ) (i : Fin xs.length) : Pay (Outcome N (Datum xs.length)) :=
  BitAuxiliaryPaidDrive.map
    (source rh grh fee tick N S (xs.get i).1 (xs.get i).2.1 p (forms i) (bad i))
    (mapRow (fun w => (i,w)))

theorem same : fields rh grh fee tick N S xs forms bad p =
    scan tick xs.length (trial rh grh fee tick N S xs forms bad p) := by
  unfold fields
  apply congrArg (scan tick xs.length)
  funext i
  dsimp only [trial]
  congr 1
  funext x
  cases x <;> rfl

def Calls (on : Prop) (run : T) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (fee tick N : ℕ) (S : Schedule) (t : T) (xs : List Draw) {n : ℕ}
    (forms : Fin xs.length → FieldIncidences.Form (n+2)) (F : T)
    (bad : Fin xs.length → ℤ) (B : T) (p K U : ℕ) :=
  ∀ i : Fin xs.length, ∃ a j l k, Call F (num i.val) a j ∧ Call B (num i.val) (integer (bad i)) l ∧
    SourceCost on run rh grh fee tick N S t (xs.get i).1 (xs.get i).2.1 p
      (forms i) a (bad i) k U ∧ (on → j+l+k ≤ K)

def cost (n K : ℕ) := K + 15*n.size + 15*(n+1).size + 400

theorem attempts (h : Calls on run rh grh fee tick N S t xs forms F bad B p K U)
    (bits : List Bool) (ρ : T) :
    Scan.Attempts on RDraw (RDatum xs.length) xs
      (trial rh grh fee tick N S xs forms bad p) 0 (attempt run)
      (cap run fee tick N t v n F B ρ p bits) (cost n K) U := by
  intro i x hx w q
  rw [Nat.zero_add]
  obtain ⟨a,j,l,k,hf,hb,call,bd⟩ := h i
  obtain ⟨_,_,rfl,rfl,_,b,rfl,rfl,hw⟩ := hx
  let draw := T.pair (num (xs.get i).1) (.pair (num (xs.get i).2.1) b)
  let e := frame (Scan.state draw i.val w) (attempt run)
    (frame q (Scan.loop (attempt run)) (cap run fee tick N t v n F B ρ p bits))
  have arg : Within .arg e (Scan.state draw i.val w) 2 := .arg
  have idx := arg.right.left
  have hf' := hf.run (indexed 5 (ρ:=e) rfl) idx
  have hb' := hb.run (indexed 4 (ρ:=e) rfl) idx
  have n' := BitYProbeCount.succ (BitYProbeCount.succ (indexed 6 (x:=num n) (ρ:=e) rfl))
  obtain ⟨z,r,ev,hz,hcost⟩ := call w
    (indexed 13 (ρ:=e) rfl) (indexed 12 rfl) (indexed 11 rfl) (indexed 10 rfl)
    (indexed 9 rfl) (indexed 8 rfl) arg.left.left arg.left.right.left (indexed 3 rfl)
    n' hf' hb' arg.right.right
  obtain ⟨_,o,rfl,rfl,ho⟩ := hz
  let z := source rh grh fee tick N S (xs.get i).1 (xs.get i).2.1 p (forms i) (bad i) w
  let env := frame (.pair (num z.1) o) stamp e
  have aa : Within .arg env (.pair (num z.1) o) 2 := .arg
  have u := (indexed 1 (ρ:=env) (x:=Scan.state draw i.val w) rfl).right.left
  obtain ⟨y,ey,hy⟩ := map_run (S:=RDatum xs.length) (j:=14)
    (c:=.mk (.fst (.snd (index 1))) (value (.snd .arg))) (fun a => (i,a)) ho aa.right
    (by
      intro x tree hx htree
      exact ⟨_,u.mk htree,_,_,rfl,rfl,hx⟩)
  refine ⟨_,_,Within.app .lam ev (aa.left.mk ey),⟨_,_,rfl,rfl,hy⟩,fun c => ⟨?_,(hcost c).2⟩⟩
  have c1 := (hcost c).1
  have c2 := bd c
  unfold cost
  omega

end Fields
end BitYPublic
#print axioms BitYPublic.Fields.attempts
