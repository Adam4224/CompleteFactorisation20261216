module

public import BitYFlagSource
public import BitYScale
public import BitYMetadataNat

@[expose] public section

/-! Compute the mark from the same metadata as the resident table.
All calls and loop bounds are independent of the probe and row tapes. -/
namespace BitYFlagMark
open BitXCode BitYCost BitYFeasible
open BitYProbeCount (request fstFast sndFast RNumbers access)
open BitYSeed (Bounded betaCost)
open BitYMetadata (Vec Signed elemBase elemInput elemI)
open BitYFamily (I Lookups)
open RoughReachedSetupData (ProbeNumbers)
open NativeMixedLedger (FieldSlot)
open BitPublicSparseReserve (markWidthWith)
open BitPrivateNumberSchedule (baseBits)
open BitPrivateInitializedSlot (columns)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
noncomputable section

def Valid {N : ℕ} (a : FieldSlot N.size→ProbeNumbers) (b : T) (K : ℕ) :=
  Lookups (fun _=>RNumbers) K a b ∧
    ∀ j, (a j).bad.natAbs.size≤K ∧ (a j).count.size≤K

structure Job where
  k : ℕ
  N : ℕ
  n : ℕ
  m : ℕ
  a : FieldSlot N.size→ProbeNumbers
  b : T
  K : ℕ
  ok : Valid a b K

def weight (r : Job) := r.k+r.N.size+r.n+r.m+r.K
def arg (r : Job) := T.pair (num r.k) (.pair (num r.N) (.pair (num r.n) (.pair (num r.m) r.b)))

theorem input : Num arg weight Job.N :=
  ⟨Small.scale.mono (by intro r; unfold weight; omega),fstFast (sndFast Fast.input)⟩

theorem level : Bounded arg weight Job.k := by
  have h : Small weight Job.k := Small.scale.mono (by intro r; unfold weight; omega)
  exact ⟨Num.of_small h (fstFast Fast.input),h⟩

theorem main : Num arg weight Job.n :=
  Num.of_small (Small.scale.mono (by intro r; unfold weight; omega))
    (fstFast (sndFast (sndFast Fast.input)))

theorem aux : Num arg weight Job.m :=
  Num.of_small (Small.scale.mono (by intro r; unfold weight; omega))
    (fstFast (sndFast (sndFast (sndFast Fast.input))))

theorem reads : Fast arg weight Job.b := sndFast (sndFast (sndFast (sndFast Fast.input)))
theorem budget : Small weight Job.K := Small.scale.mono (by intro r; unfold weight; omega)
theorem base : Num arg weight (fun r=>2^baseBits r.k r.N) := (betaCost level input).power

def single (r : Job) (i : FieldSlot r.N.size) :=
  (LateOpenedFamilyBudget.levels r.n r.m i+2)*(2^baseBits r.k r.N)+2+
    (r.a i).count+(r.a i).bad.natAbs.size

theorem item {S : Type} {e : S→T} (r : S→Job) (i : ∀ s,FieldSlot (r s).N.size)
    (p : Fast e (weight ∘ r) (arg ∘ r))
    (j : Fast e (weight ∘ r) (fun s=>BitYFamily.slot (i s)))
    (d : Num e (weight ∘ r) (fun s=>LateOpenedFamilyBudget.levels (r s).n (r s).m (i s))) :
    Num e (weight ∘ r) (fun s=>single (r s) (i s)) := by
  choose v h g using fun s=>(r s).ok.1 (i s)
  have z := request (Fast.bind r p reads) j (budget.pull r) h
  have val : Signed e (weight ∘ r) (fun s=>((r s).a (i s)).bad) :=
    ⟨(budget.pull r).mono fun s=>((r s).ok.2 (i s)).1,(fstFast z).output_eq fun s=>(g s).1⟩
  have c : Num e (weight ∘ r) (fun s=>((r s).a (i s)).count) :=
    ⟨(budget.pull r).mono fun s=>((r s).ok.2 (i s)).2,
     (fstFast (sndFast (sndFast (sndFast (sndFast z))))).output_eq fun s=>(g s).2.2.2.2.1⟩
  exact ((((d.add (.const 2)).mul (base.bind r p)).add (.const 2)).add c).add val.abs.size

def count (r : Job) := r.N.size

theorem sum (xs : ∀ r : Job,Fin (count r)→ℕ)
    (g : Num (elemInput arg count) (fun u=>weight u.1) (fun u=>xs u.1 u.2)) :
    Num arg weight (fun r=>(List.ofFn (xs r)).sum) := by
  have a := Vec.ofFn (F:=fun r i=>(xs r i:ℤ)) input.size input.width (BitYMetadata.cast g)
  apply a.sum.abs.eq
  intro r
  have eq : (List.ofFn fun i=>(xs r i:ℤ)).sum = ((List.ofFn (xs r)).sum:ℕ) := by
    simp only [Nat.cast_list_sum,List.map_ofFn,Function.comp_def]
  rw [eq,Int.natAbs_natCast]

theorem mark : Num arg weight (fun r=>markWidthWith r.k r.N r.n r.m r.a) := by
  have first := item id (fun _=>none) (Fast.input (e:=arg)) (.const .nil) main
  have p := elemBase arg count weight
  let r := fun u : Index count=>u.1
  have tail := item r (fun u=>some u.2) p
    ((elemI arg input.width).fast.pair (.const .nil)) (aux.bind r p)
  have t := sum (fun r j=>single r (some j)) tail
  have top := ((Num.const 1).add ((Num.const 2).mul base)).add (.const 2)
  exact (Num.const 2).clog ((Num.const 8).mul (top.add (first.add t)))

end
end BitYFlagMark
set_option linter.hashCommand false in
#print axioms BitYFlagMark.mark
