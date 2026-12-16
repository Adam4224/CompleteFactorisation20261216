module

public import BitYSourcePrimeRate

@[expose] public section

/-! Arbitrary captures are allowed. The bounds require the actual
fixed field and the two supplied integer-schedule closures, paid only
at the launch indices admitted by the binary depth cap. -/
namespace BitYSource
open BitXCode BitYCost
open BitYBackend (Rate Cost)
open BitPrivateNumberSchedule (top schedule)
open BitYSource.Allowance (Geometry short primePrice alpha)
open BitYSetup.Field.Guard (Input tree tree_exact)
open BitReachedDescentCharge (perLaunchBudget)
open FifthIncoming (fieldPrimes offsets)
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
noncomputable section

variable {N k M Q r D n : ℕ} {s : Input} {bad : ℤ}
  {u v g t : T} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
  {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}

theorem ready (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (tabs : Tables N (top k N) (schedule k N) u v M)
    (valid : Forms.Fits N bad s M) (geom : Geometry k N s.Q s.r) :
    Start.Ready rh grh N s bad (top k N) (schedule k N) u v (Forms.room M) (short N) := by
  have m := Forms.room_ge M
  refine ⟨Forms.width_bound valid false,?_,?_,?_⟩
  · intro i
    obtain ⟨y,e,rep⟩ := tabs.table i
    exact ⟨_,e.mono m,rep⟩
  · intro i
    obtain ⟨a,b,c,d,e,f,g,h⟩ := tabs.widths.topWidth i
    exact ⟨a.trans m,b.trans m,c.trans m,d.trans m,e.trans m,f.trans m,g.trans m,h.trans m⟩
  · refine ⟨Forms.width_bound valid true,
      ⟨tabs.widths.terminal.trans m,tabs.widths.maxLabel.trans m⟩,?_,?_,?_⟩
    · intro j hj
      obtain ⟨y,e,rep⟩ := tabs.level j hj
      exact ⟨_,e.mono m,rep⟩
    · intro j hj
      obtain ⟨w,⟨a,b,c,d,e,f,g,h,i⟩⟩ := tabs.widths.level j hj
      exact ⟨w.trans m,
        ⟨a.trans m,b.trans m,c.trans m,d.trans m,e.trans m,f.trans m,g.trans m,h.trans m,i.trans m⟩,
        le_rfl⟩
    · exact Allowance.thin rh grh _ geom

theorem priced (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (tabs : Tables N (top k N) (schedule k N) u v M)
    (field : Field N Q r f xs bad g t M)
    (geom : Geometry k N Q r) (model : Point.Model BitYScreenReport.fee D)
    (within : ∀ b : Fin 5, Start.price D N (Forms.room M) (short N)
      (top k N) (schedule k N) b+1 ≤ primePrice D N (Forms.room M) (short N)) (ρ : T) :
    Priced (single rh grh N Q r (top k N) (schedule k N) f xs bad)
      (singleClosure N Q r n u v g t bad ρ) (primePrice D N (Forms.room M) (short N)) := by
  have eq := tree_exact field.rep
  subst t
  let s : Input := ⟨1,n,Q,r,f,g,xs,M,M,by decide,field.lookup,field.bound,field.coord⟩
  have valid : Forms.Fits N bad s M :=
    ⟨⟨rfl,field.degree,field.qSize,field.rSize,field.length,le_rfl,le_rfl⟩,field.badSize⟩
  have tab : RTable (top k N) u := by
    rintro i _ rfl
    obtain ⟨z,ev,ok⟩ := tabs.table i
    exact ⟨z,ev.value,ok⟩
  intro p prime le _ bits
  obtain ⟨z,j,ev,ok,bd⟩ := Start.receipt (on:=True) (p:=p) (s:=s)
    BitYScreenReport.spec rh grh rfl tab tabs.schedule (fun _=>model)
    (fun _=>ready rh grh tabs valid geom) (fun _=>⟨prime,le⟩) bits .nil .nil ρ
  refine ⟨_,_,_,_,Call.body Within.lam,Call.body ev,ok,?_⟩
  rw [Nat.add_comm]
  exact (Nat.succ_le_succ (bd trivial)).trans (within _)

theorem launch {X : ℕ→Type} {m : Cost X} (late : 15≤k) (hm : Rate 0 m) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
    ∀ (_rh : RiemannHypothesis) (_grh : CharacterAbel.GRH) {n Q r : ℕ}
      {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)} {bad : ℤ} {u v g t : T},
      0<N → Q∈fieldPrimes (FifthIncomingNormalization.M N) → r∈offsets (FifthIncomingNormalization.M N) →
      Tables N (top k N) (schedule k N) u v (m N x) → Field N Q r f xs bad g t (m N x) →
      ∀ ρ η, Source N (closure N Q r .nil (singleClosure N Q r n u v g t bad ρ) η)
        (perLaunchBudget N) := by
  obtain ⟨D,model⟩ := BitYScreenReport.price
  filter_upwards [Allowance.geometry late,Allowance.bound_prime late,
    Allowance.launch_cap D hm] with N geom cap charge
  intro x rh grh n Q r f xs bad u v g t pos hq hr tabs field ρ η
  have geo := geom pos hq hr
  have trial := priced rh grh tabs field geo (D:=D) model (cap _ _ _) ρ
  have h := (Allowance.fee_le (D:=D) (N:=N) field.qSize field.rSize).trans (charge x)
  intro a st valid lo hi cop fs ok c rows value bits
  obtain ⟨d,y,i,j,l,r,u,z,e₁,e₂,e₃,e₄,b,rp⟩ :=
    bounded pos trial (Allowance.word rh grh f xs bad geo) Q r .nil η st valid lo hi cop fs ok c rows value bits
  exact ⟨_,_,_,_,_,_,_,_,e₁,e₂,e₃,e₄,b.trans (by omega),rp⟩

end
end BitYSource
set_option linter.hashCommand false in
#print axioms BitYSource.launch
