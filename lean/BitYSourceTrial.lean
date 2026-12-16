module

public import BitYSourceDispatch

@[expose] public section

/-! An ordinary single-argument closure for a numbered trial. The
modular rank oracle receives the actual paid form closure and degree.
All overhead is added to the raw quota. -/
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

def gather :=
  let p := T.fst .outer
  let u := p.snd
  let v := u.snd
  let w := v.snd
  let x := w.snd
  let t := T.snd .outer
  T.mk (.mk p.fst (.mk u.fst (.mk v.fst (.mk w.fst
    (.mk x.fst (.mk x.snd (.fst (.fst .arg)))))))) (.mk t.fst t.snd.fst)

def handle (B : T) (l : Bool) :=
  T.branch .arg (.literal .nil) (.app (.lam (dispatch B l)) (.app (.lam (Job.core l)) gather))
def code (B : T) (l : Bool) := T.app (.mk (.literal (handle B l)) .outer)
  (draw (.fst .outer) .arg)

theorem gather_run (r : Request N) (k : ℕ) (bits : List Bool) (d : T) :
    Within gather (scope r k bits d) (r.job k).args 85 := by
  have a : Within .arg (scope r k bits d) (yes (num k) (.bits bits)) 2 := .arg
  have z : Within .outer (scope r k bits d) r.input 3 := .outer
  have p := z.left
  have u := p.right
  have v := u.right
  have w := v.right
  have x := w.right
  exact ((p.left.mk (u.left.mk (v.left.mk (w.left.mk
    (x.left.mk (x.right.mk a.left.left)))))).mk
    (z.right.left.mk z.right.right.left)).mono (by omega)

theorem draw_small : Small size drawCost := by
  have c := Small.const (w:=size)
  have w := width_small
  have word := (w.add (c 1)).mul (((c 150).mul w.bits).add (c 1500))
  exact ((((Small.scale.add (c 2)).pow exp).add word).add ((c 30).mul w)).add (c 37)

def overhead (U : ℕ) (l : Bool) :=
  (U+2)^Classical.choose draw_small+(maxJob U+2)^Job.exponent l+190
def block (D N U W : ℕ) (l : Bool) := termPrice D N U W l + overhead U l

theorem trial_run (reader : ReportSpec B fee) (ready : r.Good on U W K)
    (cost : on → Point.Model fee D)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l : Bool) (bits : List Bool) :
    Receipt on (code B l) (frame (.bits bits) (code B l) r.input)
      (r.trial rh grh l bits)
      (overhead U l + bill (termPrice D N U W l) r.params K (r.trial rh grh l bits)) := by
  let env := frame (.bits bits) (code B l) r.input
  have c : Within .outer env r.input 3 := .outer
  have ev := draw_run c.left Within.arg
  have small (paid : on) : drawCost r.s ≤ (U+2)^Classical.choose draw_small := by
    have z := (ready.span paid).1
    exact (Classical.choose_spec draw_small _).trans (Nat.pow_le_pow_left (by omega) _)
  unfold Request.trial rankThen thenRead
  rcases hit : rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope bits with _|⟨n,t⟩ <;> rw [hit] at ev
  · refine ⟨_,_,Within.app (.mk .literal c) ev (.no .arg .literal),rfl,fun paid=>?_⟩
    have b := small paid
    unfold overhead
    omega
  · have hk := drawn hit
    obtain ⟨out,i,go,rep,bd⟩ := dispatch_run reader ready cost rh grh l hk t (handle B l)
    have get := Within.app .lam (gather_run r n t (handle B l)) (Job.core_run l _ _)
    refine ⟨_,_,Within.app (.mk .literal c) ev (.yes .arg (.app .lam get go)),rep,fun paid=>?_⟩
    have b := small paid
    have z := Nat.pow_le_pow_left (Nat.add_le_add_right (r.job_bound (ready.span paid) _ hk) 2)
      (Job.exponent l)
    have a := bd paid
    dsimp only
    unfold overhead
    omega

theorem runs (reader : ReportSpec B fee) (ready : r.Good on U W K)
    (cost : on → Point.Model fee D)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (l : Bool) :
    Runs on (r.trial rh grh l) (.pair (code B l) r.input)
      (block D N U W l*genus r.params.y)
      (block D N U W l*reportScale r.params.fast r.params.base r.params.Y) (Point.child N K) := by
  intro bits
  obtain ⟨out,i,ev,rep,bd⟩ := trial_run reader ready cost rh grh l bits
  refine ⟨_,_,Call.body ev,rep,fun paid=>?_⟩
  have b := bd paid
  have w := Point.mono (u:=r.trial rh grh l bits) (C:=Point.child N K)
    (Nat.mul_le_mul_right (reportScale r.params.fast r.params.base r.params.Y)
      (Nat.le_add_right (termPrice D N U W l) (overhead U l)))
  have h := Nat.le_mul_of_pos_right (overhead U l)
    (show 0 < genus r.params.y by unfold genus; positivity)
  unfold bill at b
  unfold block
  rw [Nat.add_mul]
  omega

end
end BitYSource.Rank
set_option linter.hashCommand false in
#print axioms BitYSource.Rank.runs
