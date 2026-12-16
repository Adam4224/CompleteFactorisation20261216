module

public import NativeProbeNodeRate

@[expose] public section

/-! Astra 6.2. The bounded native root enumeration stores pending factors
and roots already read from linear factors. The exact sum of pending
degrees less one counts the remaining random split nodes. -/
noncomputable section
namespace NativeProbeSplitTree

open NativeProbeSplitCore NativeProbeNodeRate NativeProbeFiniteCoupling
open PrivateVirtualUniform Polynomial Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 2200

variable {p : ℕ} [Fact p.Prime]

structure State (p : ℕ) [Fact p.Prime] where
  pending : List (R (p:=p))
  found : List (ZMod p)

def State.valid (s : State p) : Prop :=
  ∀ g ∈ s.pending, Linear g ∧ 2≤g.natDegree

def State.weight (s : State p) : ℕ :=
  (s.pending.map (fun g=>g.natDegree-1)).sum

def State.values (s : State p) : Multiset (ZMod p) :=
  (s.found : Multiset (ZMod p)) + (s.pending.map roots).sum

private theorem cons_weight (g : R (p:=p)) (s : State p) :
    (State.mk (g::s.pending) s.found).weight = g.natDegree-1+s.weight := by
  simp only [State.weight,List.map_cons,List.sum_cons]

private theorem cons_values (g : R (p:=p)) (s : State p) :
    (State.mk (g::s.pending) s.found).values =
      (s.found : Multiset (ZMod p))+(g.roots+(s.pending.map roots).sum) := by
  simp only [State.values,List.map_cons,List.sum_cons]

def empty : State p := ⟨[],[]⟩

def push (g : R (p:=p)) (s : State p) : State p :=
  if 2≤g.natDegree then ⟨g::s.pending,s.found⟩ else ⟨s.pending,leaf g ++ s.found⟩

theorem push_valid (g : R (p:=p)) (s : State p) (hg : Linear g) (hs : s.valid) :
    (push g s).valid := by
  unfold push State.valid
  split
  · intro h hh
    rcases List.mem_cons.mp hh with e|hh
    · subst h
      exact ⟨hg,by assumption⟩
    · exact hs h hh
  · exact hs

theorem push_weight (g : R (p:=p)) (s : State p) :
    (push g s).weight = g.natDegree-1+s.weight := by
  unfold push State.weight
  split
  · simp only [List.map_cons,List.sum_cons]
  · simp only
    omega

theorem push_values (g : R (p:=p)) (s : State p) (hg : Linear g) :
    (push g s).values = g.roots+s.values := by
  unfold push State.values
  split
  · simp only [List.map_cons,List.sum_cons]
    ac_rfl
  · simp only [←Multiset.coe_add,leaf_roots g hg.monic (by omega : g.natDegree≤1)]
    ac_rfl

theorem next_valid (g q r : R (p:=p)) (s : State p) (hg : Linear g)
    (h : attemptNode g d budget t=some (q,r)) (hs : s.valid) :
    (push q (push r s)).valid := by
  obtain ⟨hq,hr,_,_,_,_⟩ := node_sound g d budget hg h
  exact push_valid q _ hq (push_valid r _ hr hs)

theorem next_weight (g q r : R (p:=p)) (s : State p) (hg : Linear g)
    (h : attemptNode g d budget t=some (q,r)) :
    (push q (push r s)).weight+1 = (State.mk (g::s.pending) s.found).weight := by
  obtain ⟨_,_,_,hq,hr,deg⟩ := node_sound g d budget hg h
  rw [push_weight,push_weight,cons_weight]
  change q.natDegree-1+(r.natDegree-1+s.weight)+1 = g.natDegree-1+s.weight
  omega

theorem next_values (g q r : R (p:=p)) (s : State p) (hg : Linear g)
    (h : attemptNode g d budget t=some (q,r)) :
    (push q (push r s)).values = (State.mk (g::s.pending) s.found).values := by
  obtain ⟨hq,hr,mul,_,_,_⟩ := node_sound g d budget hg h
  rw [push_values q _ hq,push_values r _ hr,cons_values]
  have hn : q*r≠0 := mul_ne_zero hq.monic.ne_zero hr.monic.ne_zero
  have rt := roots_mul hn
  rw [mul] at rt
  change q.roots+(r.roots+s.values) = (s.found : Multiset (ZMod p)) + (g.roots+(s.pending.map roots).sum)
  rw [rt]
  unfold State.values
  ac_rfl

abbrev Tape (p d attempts fuel : ℕ) := Fin fuel→NodeTape p d attempts

def run (d attempts : ℕ) : (fuel : ℕ) → State p → Tape p d attempts fuel → Option (List (ZMod p))
  | 0, ⟨[],found⟩, _ => some found
  | 0, ⟨_::_,_⟩, _ => none
  | _+1, ⟨[],found⟩, _ => some found
  | fuel+1, ⟨g::todo,found⟩, t =>
    match attemptNode g d attempts (t 0) with
    | none => none
    | some (q,r) => run d attempts fuel (push q (push r ⟨todo,found⟩)) (fun i=>t i.succ)

private theorem valid_cons {g : R (p:=p)} {gs : List (R (p:=p))}
    {rs : List (ZMod p)} (h : (State.mk (g::gs) rs).valid) :
    (Linear g ∧ 2≤g.natDegree) ∧ (State.mk gs rs).valid :=
  ⟨h g (List.mem_cons_self),fun r hr=>h r (List.mem_cons_of_mem _ hr)⟩

theorem run_sound (d attempts fuel : ℕ) (s : State p) (valid : s.valid)
    (t : Tape p d attempts fuel) {rs : List (ZMod p)} (done : run d attempts fuel s t=some rs) :
    (rs : Multiset (ZMod p))=s.values := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨todo,roots⟩ := s
    cases todo with
    | nil =>
      simp only [run,Option.some.injEq] at done
      simp [←done,State.values]
    | cons => cases done
  | succ fuel ih =>
    obtain ⟨todo,roots⟩ := s
    cases todo with
    | nil =>
      simp only [run,Option.some.injEq] at done
      simp [←done,State.values]
    | cons g gs =>
      obtain ⟨⟨hg,_⟩,hs⟩ := valid_cons valid
      simp only [run] at done
      cases ht : attemptNode g d attempts (t 0) with
      | none => rw [ht] at done; cases done
      | some qr =>
        obtain ⟨q,r⟩ := qr
        rw [ht] at done
        exact (ih _ (next_valid g q r ⟨gs,roots⟩ hg ht hs) _ done).trans
          (next_values g q r ⟨gs,roots⟩ hg ht)

theorem run_failure (d attempts fuel : ℕ) (s : State p) (valid : s.valid)
    (fit : s.weight≤fuel) (pb : 2<p) :
    prob (fun t : Tape p d attempts fuel=>run d attempts fuel s t=none) ≤
      (s.weight:ℝ)*(7/9:ℝ)^attempts := by
  induction fuel generalizing s with
  | zero =>
    obtain ⟨todo,roots⟩ := s
    cases todo with
    | nil => simp [run,State.weight,prob_false]
    | cons g gs =>
      have hg := (valid_cons valid).1.2
      rw [cons_weight g (State.mk gs roots)] at fit
      omega
  | succ fuel ih =>
    obtain ⟨todo,roots⟩ := s
    cases todo with
    | nil => simp [run,State.weight,prob_false]
    | cons g gs =>
      let s : State p := ⟨g::gs,roots⟩
      let tail : State p := ⟨gs,roots⟩
      obtain ⟨⟨hg,degree⟩,hs⟩ := valid_cons valid
      let good : (R (p:=p) × R (p:=p))→State p := fun qr=>push qr.1 (push qr.2 tail)
      let block := NodeTape p d attempts
      letI : Fintype block := inferInstanceAs (Fintype (NodeTape p d attempts))
      letI : Nonempty block := inferInstanceAs (Nonempty (NodeTape p d attempts))
      let fail (a : block) := attemptNode g d attempts a=none
      let price : ℝ := (7/9:ℝ)^attempts
      have pr : 0≤price := by dsimp [price]; positivity
      let later (a : block) (t : Tape p d attempts fuel) :=
        (match attemptNode g d attempts a with
        | none => none
        | some qr => run d attempts fuel (good qr) t) = none
      let e := (NativeProbeFirstSuccess.splitTape (A:=block) fuel).symm
      have exchange :
          prob (fun t : Tape p d attempts (fuel+1)=>run d attempts (fuel+1) s t=none) =
            prob (fun x : block×Tape p d attempts fuel=>later x.1 x.2) := by
        rw [←prob_equiv e (fun t=>run d attempts (fuel+1) s t=none)]
        apply sameProb _ _ _ _
        intro x
        rcases x with ⟨a,t⟩
        change (run d attempts (fuel+1) s (Fin.cases a t)=none) ↔ later a t
        cases h : attemptNode g d attempts a with
        | none => simp [later,run,s,h]
        | some qr => cases qr; simp [later,run,s,good,tail,h]
      have step (a : block) : prob (later a)≤ indicator (fail a)+(s.weight-1:ℕ)*price := by
        cases ha : attemptNode g d attempts a with
        | none =>
          have prob1 : prob (later a)=1 := by
            calc
              _ = prob (fun _ : Tape p d attempts fuel=>True) := by
                apply sameProb _ _ _ _
                intro t
                simp [later,ha]
              _ = 1 := by rw [prob_const]; simp [indicator]
          rw [prob1,show indicator (fail a)=1 by simp [fail,ha,indicator]]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pr)
        | some qr =>
          obtain ⟨q,r⟩ := qr
          have hw := next_weight g q r tail hg ha
          have vr := next_valid g q r tail hg ha hs
          have hm : (good (q,r)).weight≤fuel := by change s.weight≤fuel+1 at fit; change _+1=s.weight at hw; exact by simpa [good] using (show (push q (push r tail)).weight≤fuel by omega)
          have eq : (good (q,r)).weight=s.weight-1 := by
            change _+1=s.weight at hw
            exact by simpa [good] using (show (push q (push r tail)).weight=s.weight-1 by omega)
          have same : prob (later a)=prob (fun t : Tape p d attempts fuel=>run d attempts fuel (good (q,r)) t=none) := by
            apply sameProb _ _ _ _
            intro t
            simp [later,ha]
          rw [same,show indicator (fail a)=0 by simp [fail,ha,indicator],zero_add]
          exact (ih (good (q,r)) (by simpa [good] using vr) hm).trans_eq (by rw [eq])
      change prob (fun t : Tape p d attempts (fuel+1)=>run d attempts (fuel+1) s t=none) ≤ _
      rw [exchange,prob_prod later]
      apply (avg_mono step).trans
      rw [sum_add_distrib,add_div,avg_const]
      change prob fail + (s.weight-1:ℕ)*price≤(s.weight:ℝ)*price
      have hprice := node_failure g d attempts hg degree pb
      have wpos : 0<s.weight := by
        change 0<(State.mk (g::tail.pending) tail.found).weight
        rw [cons_weight]
        omega
      have cast : ((s.weight-1:ℕ):ℝ)=(s.weight:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      rw [cast]
      change prob fail≤price at hprice
      linarith only [hprice]

def enumerate (g : R (p:=p)) (d attempts : ℕ) (t : Tape p d attempts d) : Option (List (ZMod p)) :=
  run d attempts d (push (linearStart g) empty) t

theorem enumerate_failure (g : R (p:=p)) (gm : g.Monic) (d attempts : ℕ)
    (dg : g.natDegree≤d) (pb : 2<p) :
    prob (fun t : Tape p d attempts d=>enumerate g d attempts t=none) ≤ d*(7/9:ℝ)^attempts := by
  have lin := start_linear g gm
  have w : (push (linearStart g) empty).weight≤d := by
    rw [push_weight]
    have le := (start_degree g gm).trans dg
    change (linearStart g).natDegree-1+0≤d
    omega
  have hv : (push (linearStart g) empty).valid := push_valid _ _ lin (by simp [empty,State.valid])
  exact (run_failure d attempts d _ hv w pb).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w) (by positivity))

theorem enumerate_sound (g : R (p:=p)) (gm : g.Monic) (d attempts : ℕ) (t : Tape p d attempts d)
    {rs : List (ZMod p)} (h : enumerate g d attempts t=some rs) :
    (rs : Multiset (ZMod p))=(linearStart g).roots := by
  have lin := start_linear g gm
  have hv : (push (linearStart g) empty).valid := push_valid _ _ lin (by simp [empty,State.valid])
  have sound := run_sound d attempts d _ hv t h
  rwa [push_values _ _ lin,show (empty (p:=p)).values=0 by rfl,add_zero] at sound

end NativeProbeSplitTree
