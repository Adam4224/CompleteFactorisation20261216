module

public import BitYSourceTrialData

@[expose] public section

/-! Bind the decoded coordinates once. A padded rank is rejected without
opening either report. -/
namespace BitYSource.Rank
open BitXCode BitYCost BitYPublic
open BitYProbeCount (frame input_eq)
open BitYFeasible (Small Fast Num)
open SmallFactorStreamedTrials (Input transform ret thenRead)
open BitPrivateBudgetedRank (Strip)
open BitPrivateRankInput (rankInput rankThen)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Floor.Strip (tree size)
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000
noncomputable section

variable {N i j k l U V W M K L : ℕ} {P Q B ρ x y z t : T} {bits : List Bool}
  {s : Strip} {on : Prop}

open BitYSource.Point (Params Task Receipt bill)
open BitYSource.Frame (Event Runs expense)
open LateInternalGatePrices (genus)
open PhysicalStripRank (decode)
open Floor.Rank (decoded rep encode chosen)
open BitYProbeCount (fstFast sndFast)
open Transaction (along)
open BitPrivateInternalInput (norm)
variable {D : ℕ} {l₀ : Bool} {fee : ReportFee}
  {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

open Request (maxJob pointCap)
variable {r : Request N} {d : T}

def dispatch (B : T) (l : Bool) :=
  let p := T.snd (.snd .outer)
  let h := tail (index 1)
  T.branch (.fst .arg) (Point.decline false h)
    (Point.invoke B l p.snd.snd.snd (.fst (.snd .arg))
      (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg))) h)

def scope (r : Request N) (k : ℕ) (bits : List Bool) (d : T) :=
  frame (yes (num k) (.bits bits)) d r.input

def termPrice (D N U W : ℕ) (l : Bool) :=
  Point.tariff D N (pointCap l U) W

theorem dispatch_run (reader : ReportSpec B fee) (ready : r.Good on U W K)
    (cost : on → Point.Model fee D)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l : Bool)
    (hk : k.size≤width r.s) (bits : List Bool) (d : T) :
    Receipt on (dispatch B l)
      (frame (Job.output l (r.job k)) (dispatch B l) (scope r k bits d))
      (r.after rh grh l k bits)
      (70+bill (termPrice D N U W l) r.params K (r.after rh grh l k bits)) := by
  let e := frame (Job.output l (r.job k)) (dispatch B l) (scope r k bits d)
  have a : Within .arg e (Job.output l (r.job k)) 2 := .arg
  have b : Within (index 1) e (yes (num k) (.bits bits)) 4 := indexed 1 rfl
  have v := a.left
  have eq : (decoded (r.job k).p).1 =
      decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope k := r.decode_eq k
  unfold Request.after
  rw [←eq]
  cases hit : (decoded (r.job k).p).1 with
  | none =>
    change Within _ _ (rep (decoded (r.job k).p)).left _ at v
    unfold rep at v
    rw [hit] at v
    obtain ⟨out,i,ev,hr,bd⟩ := Point.decline_run (N:=N) (on:=on) false (tail_run b)
    refine ⟨_,_,v.no ev,hr,fun h=>?_⟩
    have b₀ := bd h
    omega
  | some xy =>
    have hv : (r.job k).v=xy := by
      unfold Job.v chosen
      rw [hit]
      rfl
    subst xy
    let z := r.task l (r.job k).v
    have h₁ : on → Point.Width z (pointCap l U) :=
      fun paid=>r.point_width l (ready.span paid) k hk
    have h₂ : Point.Ready on z (pointCap l U) W K :=
      ⟨ready.calls,ready.bad,ready.room,fun paid=>(h₁ paid).point⟩
    have p : Within (T.snd (.snd .outer)) e r.input 5 := Within.outer.right.right
    obtain ⟨out,i,ev,hr,bd⟩ := Point.invoke_run reader h₂ h₁ cost rh grh l
      p.right.right.right a.right.left a.right.right.left a.right.right.right (tail_run b)
    change Within _ _ (rep (decoded (r.job k).p)).left _ at v
    unfold rep at v
    rw [hit] at v
    refine ⟨_,_,v.yes ev,hr,fun paid=>?_⟩
    have b₀ := bd paid
    have h : z.toParams=r.params := rfl
    rw [h] at b₀
    unfold termPrice
    change 2+1+i+1 ≤ 70+bill (Point.tariff D N (pointCap l U) W) r.params K (z.play rh grh l bits)
    omega

end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.dispatch_run
