module

public import BitYProbeCountLoad
public import BitXStruct

@[expose] public section

/-! The curried packed reader used by the probe compiler. Construction of
the trial closure takes constant time after evaluating its arguments.
Both consumption and later word accesses have a common polynomial bound. -/
namespace BitYProbeCount
open BitXCode BitYCost NativeInitializedField NativeProbeLiteralField
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

abbrev RProposal (N n : ℕ) : Rel (Proposal N n) := fun P =>
  more (RN P.Q) (more (RN P.r)
    (more (Arrow (RF (n+2+1)) (fun _ => RI) P.base) (more (RL (RO RI) P.tape)
      (more (Erased _ P.anchor) (more (Erased _ P.binary) (more (Erased _ P.binaryMonic)
        (more (Erased _ P.binaryDegree) (fun _ => True))))))))

abbrev RRaw {N n : ℕ} (P : Proposal N n) (w : ℕ) :=
  RTape (NativeProbeIdealField.window P w) (n+2) (cycles N)

noncomputable def rawCore := Classical.choose run_uniform
noncomputable def rawExponent := Classical.choose (Classical.choose_spec run_uniform)

def frame (x p z : T) := T.pair x (.pair p z)
def lambdas : ℕ → T → T
  | 0,p => p
  | n+1,p => .lam (lambdas n p)

noncomputable def rawBody : T :=
  .app (.lam rawCore) (.mk (.mk (BitXCode.index 6)
    (.mk (BitXCode.index 5) (BitXCode.index 2))) .arg)

noncomputable def rawCode : T := lambdas 7 rawBody

noncomputable def rawClosure (N n : ℕ) (p : T) (w prec : ℕ) (z : T) :=
  T.pair rawBody (frame .nil (lambdas 1 rawBody)
    (frame (num prec) (lambdas 2 rawBody) (frame (num w) (lambdas 3 rawBody)
      (frame p (lambdas 4 rawBody) (frame (num n) (lambdas 5 rawBody)
        (frame (num N) (lambdas 6 rawBody) z))))))

noncomputable def rawFee (N n prec : ℕ) := (N.size+n+prec+2)^rawExponent+39

variable {N n : ℕ} (P : Proposal N n) (w prec : ℕ)
    (h : prec = NativeProbeParameters.precision P w)

theorem spec_call (bits : List Bool) (p z : T) (pos : 0 < prec^8) :
    ∃ v, Call (rawClosure N n p w prec z) (.bits bits) v (rawFee N n prec) ∧
      Loaded (rawFee N n prec) (Spec.actual ⟨N,n,prec,pos⟩ bits) v := by
  let s : Spec := ⟨N,n,prec,pos⟩
  let env := T.pair (.bits bits) (rawClosure N n p w s.prec z)
  have a := exact_cost (BitYTrie.frame_counted 6 (num N) (ρ:=env) rfl)
  have b := exact_cost (BitYTrie.frame_counted 5 (num n) (ρ:=env) rfl)
  have c := exact_cost (BitYTrie.frame_counted 2 (num s.prec) (ρ:=env) rfl)
  have q : ∃ v, Within rawCore (.pair (.pair s.ctx (.bits bits)) (.pair rawCore env)) v
      ((s.size+2)^rawExponent) ∧ Loaded ((s.size+2)^rawExponent) (s.actual bits) v :=
    Classical.choose_spec (Classical.choose_spec run_uniform) s bits _
  obtain ⟨v,ev,hv⟩ := q
  refine ⟨v,Call.body ((Within.app .lam ((a.mk (b.mk c)).mk Within.arg) ev).mono ?_),
    hv.mono ?_⟩ <;> dsimp only [s,Spec.size,rawFee] <;> omega

theorem raw_call (bits : List Bool) (p z : T) :
    ∃ v, Call (rawClosure N n p w prec z) (.bits bits) v (rawFee N n prec) ∧
      Loaded (rawFee N n prec) (BitProbePackedReader.raw P w prec h bits) v := by
  subst prec
  exact spec_call (N:=N) (n:=n) w _ bits p z (NativeProbeArrayBits.positive P w)

theorem raw_partial {p z a b c d e f : T} {i j k l m r : ℕ}
    (hn : Within a z (num N) i) (hd : Within b z (num n) j) (hp : Within c z p k)
    (hw : Within d z (num w) l) (ht : Within e z (num prec) m)
    (he : Within f z .nil r) :
    Within (.app (.app (.app (.app (.app (.app rawCode a) b) c) d) e) f) z
      (rawClosure N n p w prec z) (i+j+k+l+m+r+13) :=
  (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app .lam hn .lam) hd .lam) hp .lam) hw .lam) ht .lam) he .lam).mono (by omega)

theorem raw (ρ : T) :
    Realizes (Arrow RN fun {N} => Arrow RN fun {n} => Arrow (RProposal N n) fun P =>
      Arrow RN fun w => Arrow RN fun prec =>
      Arrow (Erased (prec = NativeProbeParameters.precision P w)) fun _ =>
      Arrow (RL RB) fun _ => RO (RP (RRaw P w) (RL RB)))
      (@BitProbePackedReader.raw) rawCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  intro P p _
  apply Realizes.lam
  rintro w _ rfl
  apply Realizes.lam
  rintro prec _ rfl
  apply Realizes.lam
  rintro h _ rfl
  apply Realizes.lam
  intro bits v hv
  rw [input_eq hv]
  obtain ⟨u,e,q⟩ := raw_call P w prec h bits p ρ
  obtain ⟨_,_,eq,hbody⟩ := e
  simp only [rawClosure,T.pair.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨u,hbody.value,q.value⟩

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.raw
set_option linter.hashCommand false in
#print axioms BitYProbeCount.raw_call
