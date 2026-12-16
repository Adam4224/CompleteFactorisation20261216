module

public import BitYProbeCountPaid
public import BitYProbeCountOracle

@[expose] public section

/-! A single counted probe report from the caller's metadata, coefficient
oracle and addressed packet. All proof and width arguments in the
correctness statement are erased before the invocation. -/
namespace BitYProbeCount
open BitXCode BitYCost
open NativeInitializedField (Proposal)
open NativeProbeLiteralField (Raw)
open BitProbePaidCursor (report)
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

noncomputable def reportCore := Classical.choose Ticket.uniform
noncomputable def reportExponent := Classical.choose (Classical.choose_spec Ticket.uniform)
noncomputable def reportBody : T :=
  .app (.lam reportCore) (.mk (BitXCode.index 10) (.mk (BitXCode.index 9)
    (.mk (BitXCode.index 2) (.mk (BitXCode.index 5) (.mk (BitXCode.index 4) .arg)))))
noncomputable def reportCode := lambdas 11 reportBody

noncomputable def reportClosure (N n : ℕ) (p : T) (w A : ℕ) (f : T) (prec : ℕ) (ρ : T) :=
  let z := reportBody
  T.pair z (frame .nil (lambdas 1 z) (frame (num prec) (lambdas 2 z)
    (frame .nil (lambdas 3 z) (frame f (lambdas 4 z) (frame (num A) (lambdas 5 z)
      (frame .nil (lambdas 6 z) (frame (num w) (lambdas 7 z) (frame p (lambdas 8 z)
        (frame (num n) (lambdas 9 z) (frame (num N) (lambdas 10 z) ρ))))))))))

noncomputable def reportFee (N n prec A K B C : ℕ) :=
  (N.size+n+prec+A+K+B+C+2)^reportExponent+90

theorem body (s : Ticket) (p : T) (w : ℕ) (ρ : T) :
    Call (reportClosure s.N s.n p w s.A s.f s.prec ρ) s.u s.output
      (reportFee s.N s.n s.prec s.A s.K s.B s.C) := by
  let e := T.pair s.u (reportClosure s.N s.n p w s.A s.f s.prec ρ)
  have a := exact_cost (BitYTrie.frame_counted 10 (num s.N) (ρ:=e) rfl)
  have b := exact_cost (BitYTrie.frame_counted 9 (num s.n) (ρ:=e) rfl)
  have c := exact_cost (BitYTrie.frame_counted 2 (num s.prec) (ρ:=e) rfl)
  have d := exact_cost (BitYTrie.frame_counted 5 (num s.A) (ρ:=e) rfl)
  have f := exact_cost (BitYTrie.frame_counted 4 s.f (ρ:=e) rfl)
  have r : Within reportCore (.pair s.input (.pair reportCore e)) s.output
      ((s.scale+2)^reportExponent) := Classical.choose_spec (Classical.choose_spec Ticket.uniform) s _
  refine Call.body ((Within.app .lam (a.mk (b.mk (c.mk (d.mk (f.mk Within.arg))))) r).mono ?_)
  unfold reportFee Ticket.scale
  omega

variable {N n : ℕ} (P : Proposal N n) (w : ℕ) (correct : Correct) (A : ℕ)
    (F : FieldIncidences.Form (n+2)) (same : F=P.form)
    (prec : ℕ) (h : prec=NativeProbeParameters.precision P w) (t : Raw P w)

theorem tag_realizes (a : Option (SignedCertificates.Probe P.f))
    (ha : ∀ x, a=some x → x ∈ NativeProbeInitializedTuple.pop P w) :
    RO (RPopulation P w)
      (NativeProbeCappedDraw.tag (fun z => z ∈ NativeProbeInitializedTuple.pop P w) a ha)
      (maybe (fun z => packProbe (num z.p) (num z.r.val)) a) := by
  cases a with
  | none => rfl
  | some z =>
    refine ⟨_,rfl,rfl,rfl,?_,rfl,trivial⟩
    change num z.r.val = residue z.p z.r
    exact (BitYPre.residue_pos z.prime.pos _).symm

theorem report_counted (p f u ρ : T) {K B C : ℕ}
    (cost : ∀ i, Call f (num i.val) (integer (F i)) K)
    (bound : ∀ i, (F i).natAbs.size ≤ B) (reader : TapeCalls t u C) :
    ∃ y, Call (reportClosure N n p w A f prec ρ) u y (reportFee N n prec A K B C) ∧
      RP (RO (RPopulation P w)) RN (report P w correct A F same prec h t) y := by
  subst F prec
  let s : Ticket := ⟨N,n,NativeProbeParameters.precision P w,A,correct,P.form,f,K,B,cost,bound,
    NativeProbeLiteralField.physical_guard P w,t,u,C,reader⟩
  refine ⟨s.output,body s p w ρ,_,_,rfl,?_,rfl⟩
  unfold report
  dsimp only
  exact tag_realizes P w _ _

theorem report_realizes (ρ : T) : Realizes RReport (@report) reportCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro P p hp
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  rintro correct _ rfl
  apply Realizes.lam
  rintro A _ rfl
  apply Realizes.lam
  intro F f hf
  apply Realizes.lam
  rintro same _ rfl
  apply Realizes.lam
  rintro prec _ rfl
  apply Realizes.lam
  rintro h _ rfl
  apply Realizes.lam
  intro t u ht
  obtain ⟨K,cost⟩ := BitYMetadata.oracle hf
  obtain ⟨C,reader⟩ := tapeOracle ht
  let g := fun i => (F i).natAbs.size
  have bound : ∀ i, (F i).natAbs.size ≤ Finset.univ.sup g :=
    fun i => Finset.le_sup (f:=g) (Finset.mem_univ i)
  obtain ⟨z,run,ok⟩ := report_counted P w correct A F same prec h t p f u ρ cost bound reader
  obtain ⟨b,c,eq,r⟩ := run
  unfold reportClosure at eq
  dsimp only at eq
  cases eq
  exact ⟨z,r.value,ok⟩

end BitYProbeCount
#print axioms BitYProbeCount.report_realizes
#print axioms BitYProbeCount.report_counted
