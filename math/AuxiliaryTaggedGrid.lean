module

public import AuxiliaryActualRootLaw

@[expose] public section

/-! Astra 6.2. Simultaneous rational energy on the normalized physical
height/denominator grid of each two-modulus auxiliary search. -/
noncomputable section
namespace AuxiliaryTaggedGrid
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences AuxiliaryTaggedEnergy
open AuxiliaryTaggedPopulation RationalSampling RationalGridEnergy
open scoped Topology Classical BigOperators
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

def upper (j p M V i : ℕ) := min (tops M V p) (((i+1)*(M*V)-1)/(j*p))
def lower (j p M V i : ℕ) := min (upper j p M V i) (max ((M*V-1)/(16*p)) ((i*(M*V)-1)/(j*p)))

theorem exactNumerators {q p y j M V i : ℕ} (jp : 0<j) (pp : 0<p) (mv : 0<M*V) :
    cell (tagNumerators q y M V p) (numeratorBin j M V p) i=
      SmoothDenominatorMarginal.numerators q y (lower j p M V i) (upper j p M V i) := by
  ext n
  simp only [cell,tagNumerators,SmoothDenominatorMarginal.numerators,mem_filter,mem_Ioc]
  have key : numeratorBin j M V p n=bin (j*p) n (M*V) := by simp [numeratorBin,bin,Nat.mul_assoc]
  rw [key]
  have jpp := Nat.mul_pos jp pp
  constructor
  · rintro ⟨⟨⟨lo,hi⟩,sm,un⟩,lab⟩
    have np := (Nat.zero_le _).trans_lt lo
    obtain ⟨a,b⟩ := (FifthChildRationalGrid.binWindow mv jpp np).mp lab
    exact ⟨⟨(min_le_right _ _).trans_lt (max_lt_iff.mpr ⟨lo,a⟩),le_min hi b⟩,sm,un⟩
  · rintro ⟨⟨lo,hi⟩,sm,un⟩
    have origLo : max ((M*V-1)/(16*p)) ((i*(M*V)-1)/(j*p))<n := by
      rcases min_lt_iff.mp lo with h|h
      · exact False.elim ((not_lt_of_ge hi) h)
      · exact h
    obtain ⟨left,right⟩ := max_lt_iff.mp origLo
    have origHi : n≤tops M V p := hi.trans (min_le_left _ _)
    have upper : n≤((i+1)*(M*V)-1)/(j*p) := hi.trans (min_le_right _ _)
    exact ⟨⟨⟨left,origHi⟩,sm,un⟩,(FifthChildRationalGrid.binWindow mv jpp ((Nat.zero_le _).trans_lt left)).mpr ⟨right,upper⟩⟩

def error (C : ℝ) (q p y j M V Q i k : ℕ) (t : ℕ×ZMod q) :=
  OriginalSmoothRationalGrid.excess C q Q p V (upper j p M V i) (V+1) t
    (cell (tagNumerators q y M V p) (numeratorBin j M V p) i)
    (cell (keptDen V q p) (denominatorBin j V) k)

theorem integrated (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q p y j M V : ℕ) [NeZero q],0<j → 0<V → 0<M → 0<p → (q=1 ∨ q.Prime) → p.Coprime q →
    max (max p q) (max y V)≤3*M/4 →
    ((3*M/4:ℕ):ℝ)*(∑i∈range j,∑k∈range j,∑Q∈fieldPrimes M,∑t∈labels q M Q,(error C q p y j M V Q i k t)^2)≤
      price q p y M V := by
  obtain ⟨C,C0,integrate⟩ := OriginalSmoothRationalGrid.integrated (I:=ℕ) (J:=ℕ) grh
  refine ⟨C,C0,?_⟩
  intro q p y j M V inst jp vp mp pp qp pc short
  let A := tagNumerators q y M V p
  let B := keptDen V q p
  obtain ⟨⟨pM,qM⟩,⟨yM,vM⟩⟩ := (max_le_iff.mp short).imp max_le_iff.mp max_le_iff.mp
  have one (Q : ℕ) (hQ : Q∈fieldPrimes M) (n : ℕ) (n0 : 0<n) (nM : n≤3*M/4) : n.Coprime Q := by
    have f := fieldPrimeData hQ
    exact Nat.Coprime.symm (f.1.coprime_iff_not_dvd.mpr (fun dv=>(not_le.mpr (nM.trans_lt f.2.1)) (Nat.le_of_dvd n0 dv)))
  have nq := NeZero.pos q
  have numer (k : ℕ) (hk : k∈A) : k∈nums y M V p := by
    obtain ⟨l,sm,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨l,sm,by simp⟩
  have denset (b : ℕ) (hb : b∈B) := eraseCoprime qp hb
  have h := integrate q p M (3*M/4) (tops M V p*V) V y (fieldPrimes M) (offsets M) A B
    (range j) (range j) (numeratorBin j M V p) (denominatorBin j V)
    (lower j p M V) (upper j p M V) (fun _=>0) (fun _=>V+1) (invP p) (fun _=>invP p q)
    (fun Q=>OriginalRational.unit q Q) (fun Q=>labels q M Q) (fun Q=>phase q p Q) mp pp
    (fun k hk=>numeratorBins jp pp k (numer k hk)) (fun b hb=>denominatorBins jp b (denset b hb).1)
    (fun _ _=>⟨min_le_left _ _,exactNumerators jp pp (Nat.mul_pos mp vp)⟩)
    (fun _ _ b hb=>mem_Ico.mpr ⟨Nat.zero_le _,by
      simpa only [zero_add,Nat.lt_succ_iff] using denominatorLe (denset b (mem_filter.mp hb).1).1⟩)
    (fun Q hQ=>⟨(fieldPrimeData hQ).1,(fieldPrimeData hQ).2.1.le,(fieldPrimeData hQ).2.2,(one Q hQ q nq qM).symm⟩)
    (fun _ hQ _ hr=>offsetLt hQ hr)
    (fun k hk b hb=>countProduct (numer k hk) (denset b hb).1)
    (fun _ hk=>(tagData pp hk).1)
    (fun b hb=>⟨(denominatorData (denset b hb).1).1,denominatorLe (denset b hb).1⟩)
    (fun _ hQ k hk=>⟨numeratorUnit pp (numer k hk) hQ yM,(tagData pp hk).2.2.2.2⟩)
    (fun Q hQ b hb=>⟨one Q hQ b (denominatorData (denset b hb).1).1.pos ((denominatorLe (denset b hb).1).trans vM),(denset b hb).2⟩)
    (fun Q hQ=>OriginalRational.unitVal (one Q hQ q nq qM).symm)
    (fun Q hQ=>inverseCast (one Q hQ p pp pM)) (fun _ _=>inverseCast pc)
    (fun _ _ _ ht=>(mem_filter.mp ht).1) (fun _ hQ _ ht=>phaseCode hQ ht)
    (fun _ _ _ ht k hk b hb=>stripFit pp (numer k hk) (denset b hb).1 (mem_product.mp (mem_filter.mp ht).1).1)
  exact h

end AuxiliaryTaggedGrid
#print axioms AuxiliaryTaggedGrid.integrated
