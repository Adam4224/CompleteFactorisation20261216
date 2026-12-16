module

public import BitYFamily
public import BitYProbeCountProgram
public import BitYUniform

@[expose] public section

/-! Give every slot exactly one lazy field invocation. The slot closures
capture the original family and do not copy any ambient comparison word. -/
namespace BitYFamily
open BitXCode BitYCost BitYProbeCount BitProbePaidCursor
open NativeInitializedField (Proposal)
open LateUniformProbeFamily (width)
open NativeMixedLedger (FieldSlot)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitIntegerProbeCursor (Exact)
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000
noncomputable section

theorem widthFast : BitYSeed.Unary width :=
  ((BitYSeed.Bounded.mul (.const 2)
    ⟨BitYSeed.natural.size,BitYSeed.natural.width⟩).power).fast

def read (i : ℕ) : T := .app (BitXCode.index i) (BitXCode.index 1)

open BitXCode (index) in
def fieldTerm (r : T) : T :=
  .app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (fieldCode r)
    (index 12)) (read 10)) (read 9)) (.app (BitYSeed.unary widthFast) (index 12)))
    (.literal .nil)) (index 3)) (read 8)) (.literal .nil)) (read 6)) (.literal .nil)) .arg

def driver (r : T) := T.app (.app (.app paidFamilyCode (BitXCode.index 9))
  (.lam (.lam (fieldTerm r)))) .arg

def code (r : T) := lambdas 11 (driver r)
def env (r ρ : T) (N m : ℕ) (d p f y : T) (A : ℕ) (bits : List Bool) : T :=
  let z := driver r
  .pair (.bits bits) (.pair z (frame (num A) (lambdas 1 z) (frame .nil (lambdas 2 z)
    (frame .nil (lambdas 3 z) (frame y (lambdas 4 z) (frame .nil (lambdas 5 z)
      (frame f (lambdas 6 z) (frame p (lambdas 7 z) (frame d (lambdas 8 z)
        (frame (num m) (lambdas 9 z) (frame (num N) (lambdas 10 z) ρ)))))))))))

def inside (r ρ : T) (N m : ℕ) (d p f y : T) (A : ℕ) (bits : List Bool)
    (i : FieldSlot m) (xs : List Bool) : T :=
  .pair (.bits xs) (.pair (fieldTerm r)
    (frame (slot i) (.lam (fieldTerm r)) (env r ρ N m d p f y A bits)))

variable {N m : ℕ} {n : FieldSlot m → ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (width N)) (ok : Correct) (A : ℕ)

theorem exactAt (i : FieldSlot m) (h : a i = numbers (P i) (width N)) :
    Exact (P i) (width N) (a i) := by
  rw [h]
  obtain ⟨_,_,_,prec,count,bound⟩ := RoughReachedSetupData.numbers_exact (P i) (width N)
  exact ⟨prec,count,bound⟩

abbrev Q (i : FieldSlot m) := Arrow (RF (NativeProbeIdealField.count (P i)))
  (fun _ => RPopulation (P i) (width N))

def draw (i : FieldSlot m) :=
  field (P i) (width N) ok A (F i) (same i) (a i) (exactAt P a i (cert i))

abbrev I (m : ℕ) := RO (RF m)
abbrev RFamily := Arrow RN fun {N} => Arrow RN fun {m} =>
  Arrow (Arrow (I m) (fun _ => RN)) fun n =>
  Arrow (Arrow (I m) (fun i => RProposal N (n i))) fun P =>
  Arrow (Arrow (I m) (fun i => Arrow (RF (n i+2+1)) (fun _ => RI))) fun F =>
  Arrow (Erased (∀ i, F i = (P i).form)) fun _ =>
  Arrow (Arrow (I m) (fun _ => RNumbers)) fun a =>
  Arrow (Erased (∀ i, a i = numbers (P i) (width N))) fun _ =>
  Arrow (Erased Correct) fun _ => Arrow RN fun _ => Arrow (RL RB) fun _ =>
  RRun (Arrow (I m) (Q P))

theorem slot_ok (i : FieldSlot m) : I m i (slot i) := by
  cases i with
  | none => rfl
  | some i => exact ⟨_,rfl,rfl⟩

theorem rule {r : T} (hr : ∀ c, Realizes RReport (@report) r c) (ρ : T) :
    Realizes RFamily (@family) (code r) ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro m _ rfl
  apply Realizes.lam
  intro n d hd
  apply Realizes.lam
  intro P p hp
  apply Realizes.lam
  intro F f hf
  apply Realizes.lam
  rintro same _ rfl
  apply Realizes.lam
  intro a y hy
  apply Realizes.lam
  rintro cert _ rfl
  apply Realizes.lam
  rintro ok _ rfl
  apply Realizes.lam
  rintro A _ rfl
  apply Realizes.lam
  intro bits b hb
  rw [input_eq hb]
  let z := env r ρ N m d p f y A bits
  have fields : Realizes (RDraw (I m) (Q P)) (draw P F same a cert ok A)
      (.lam (.lam (fieldTerm r))) z := by
    apply Realizes.lam
    intro i u hi
    have eq : u = slot i := by
      cases i with
      | none => exact hi
      | some i => obtain ⟨_,rfl,rfl⟩ := hi; rfl
    subst u
    apply Realizes.lam
    intro xs t ht
    rw [input_eq ht]
    let v := inside r ρ N m d p f y A bits i xs
    have ix : Realizes (I m) i (BitXCode.index 1) v := ⟨_,lookup_frame 1 _ rfl,hi⟩
    have hn : Realizes RN N (BitXCode.index 12) v := ⟨_,lookup_frame 12 _ rfl,rfl⟩
    have x : Realizes (Arrow (I m) (fun _ => RN)) n (BitXCode.index 10) v :=
      ⟨d,lookup_frame 10 _ rfl,hd⟩
    have b : Realizes (Arrow (I m) (fun i => RProposal N (n i))) P (BitXCode.index 9) v :=
      ⟨p,lookup_frame 9 _ rfl,hp⟩
    have l : Realizes (Arrow (I m) (fun i => Arrow (RF (n i+2+1)) (fun _ => RI))) F
        (BitXCode.index 8) v := ⟨f,lookup_frame 8 _ rfl,hf⟩
    have c : Realizes (Arrow (I m) (fun _ => RNumbers)) a (BitXCode.index 6) v :=
      ⟨y,lookup_frame 6 _ rfl,hy⟩
    have fieldRun := ((((field_realizes hr v).app hn).app (x.app ix)).app (b.app ix)).app
      ((BitYSeed.unary_rule widthFast v).app hn)
    have withA := (fieldRun.app (erased ok v)).app (a:=A) (d:=BitXCode.index 3)
      ⟨_,lookup_frame 3 _ rfl,rfl⟩
    have args := ((withA.app (l.app ix)).app (erased (same i) v)).app (c.app ix)
    exact (args.app (erased (exactAt P a i (cert i)) v)).app (a:=xs) (d:=.arg)
      ⟨_,.arg,bool_bits xs⟩
  have hm : Realizes RN m (BitXCode.index 9) z := ⟨_,lookup_frame 9 _ rfl,rfl⟩
  exact ((paid_family (Q P) hm).app fields).app (a:=bits) (d:=.arg) ⟨_,.arg,bool_bits bits⟩

end
end BitYFamily
set_option linter.hashCommand false in
#print axioms BitYFamily.rule
