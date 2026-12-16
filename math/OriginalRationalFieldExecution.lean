module

public import OriginalRationalFieldDraw
public import MainInternalFreshTape

@[expose] public section

/-! Astra 6.2. The mixing law is the expectation of the literal
first-success fair-bit tapes for the denominator and the offset. -/
noncomputable section
namespace OriginalRationalFieldExecution
open Finset Real
open FifthIncoming FifthOwnRationalPopulation
open OriginalRationalFieldDraw
open FifthOwnRawSearch (rankSpace)
open MainInternalChildLoop (Tape)
open scoped Classical BigOperators
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
universe u

def uniform {X : Type u} [Fintype X] (f : X→ℝ) : ℝ :=
  (∑x,f x)/(Fintype.card X:ℝ)

private theorem uniformPair {A B : Type u} [Fintype A] [Fintype B] (f : A→B→ℝ) :
    uniform (fun ab : A×B=>f ab.1 ab.2)=uniform (fun a=>uniform (f a)) := by
  unfold uniform
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div,mul_comm]

def first {C : Type u} (decode : C→Option ℕ) : (k : ℕ)→Tape C k→Option ℕ
  | 0,_ => none
  | k+1,(coin,tail) =>
    match decode coin with
    | none => first decode k tail
    | some q => some q

private theorem exactFirstDraw {C : Type u} [Fintype C] [Nonempty C] (decode : C→Option ℕ)
    (S : Finset ℕ) (support : ∀a q,decode a=some q→q∈S)
    (one : ∀q∈S,((univ : Finset C).filter (fun a=>decode a=some q)).card=1)
    (f : Option ℕ→ℝ) :
    uniform (fun a=>f (decode a))=
      (∑ q∈S,f (some q))/(Fintype.card C:ℝ)+
        (1-(S.card:ℝ)/(Fintype.card C:ℝ))*f none := by
  let hit := fun (g : ℕ→ℝ) (a : C)=> (decode a).elim 0 g
  let miss := fun (a : C)=>if decode a=none then (1:ℝ) else 0
  have allWins (g : ℕ→ℝ) : (∑a,hit g a)=∑q∈S,g q := by
    have split (a : C) : hit g a=∑q∈S,if decode a=some q then g q else 0 := by
      cases e : decode a with
      | none => simp [hit,e]
      | some q =>
        have good := support a q e
        rw [sum_eq_single_of_mem q good]
        · simp [hit,e]
        · intro t _ ht
          simp [e,ht.symm]
    simp_rw [split]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [←sum_filter,sum_const,nsmul_eq_mul,one q hq,Nat.cast_one,one_mul]
  have addZero (a : C) : hit (fun _=>1) a+miss a=1 := by cases e : decode a <;> simp [hit,miss,e]
  have paid : (∑a,miss a)=(Fintype.card C:ℝ)-S.card := by
    have e : (∑a : C,(hit (fun _=>1) a+miss a))=∑_a : C,(1:ℝ) :=
      sum_congr rfl (fun a _=>addZero a)
    rw [sum_add_distrib, allWins (fun _=>1)] at e
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e
    linarith only [e]
  have separate (a : C) : f (decode a)=hit (fun q=>f (some q)) a+miss a*f none := by
    cases e : decode a <;> simp [hit,miss,e]
  have cp : (Fintype.card C:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold uniform
  simp_rw [separate]
  rw [sum_add_distrib,allWins,←sum_mul,paid]
  field_simp

private theorem tapeLive {C : Type u} [Nonempty C] : ∀k,Nonempty (Tape C k)
  | 0 => ⟨PUnit.unit⟩
  | k+1 => letI : Nonempty (Tape C k):=tapeLive k; inferInstanceAs (Nonempty (C×Tape C k))

private theorem repeatedLaw {C : Type u} [Fintype C] [Nonempty C] (decode : C→Option ℕ)
    (S : Finset ℕ) (support : ∀a q,decode a=some q→q∈S)
    (one : ∀q∈S,((univ : Finset C).filter (fun a=>decode a=some q)).card=1)
    (f : Option ℕ→ℝ) :
    ∀k,uniform (fun t : Tape C k=>f (first decode k t))=
      BoundedGaussian.trial ((S.card:ℝ)/Fintype.card C)
        ((∑q∈S,f (some q))/(Fintype.card C:ℝ)) (f none) k := by
  intro k
  induction k with
  | zero =>
    letI : Nonempty (Tape C 0) := tapeLive 0
    exact PrivateVirtualUniform.avg_const (A:=Tape C 0) (f none)
  | succ k ih =>
    let B := Tape C k
    haveI : Nonempty B := tapeLive k
    let miss := uniform (fun t : B=>f (first decode k t))
    let observe : Option ℕ→ℝ := fun a=>a.elim miss (fun q=>f (some q))
    have h (a : C) : uniform (fun t : B=>f (first decode (k+1) (a,t)))=observe (decode a) := by
      cases eq : decode a with
      | none => simp only [first,eq,observe,Option.elim_none,miss]
      | some q => simp only [first,eq,observe,Option.elim_some,uniform,PrivateVirtualUniform.avg_const]
    change uniform (fun x : C×B=>f (first decode (k+1) (x.1,x.2)))=_
    rw [uniformPair (fun (a : C) (t : B)=>f (first decode (k+1) (a,t)))]
    simp_rw [h]
    rw [exactFirstDraw decode S support one observe,BoundedGaussian.trial]
    change _+(1-(S.card:ℝ)/Fintype.card C)*miss=_
    rw [show miss=_ from ih]
    rfl

private theorem offsetSupported (M : ℕ) (k : OffsetRank M) (r : ℕ) (eq : proposedOffset M k=some r) :
    r∈offsets M := by
  unfold proposedOffset FifthOwnRawSearch.ranks at eq
  split at eq
  · obtain rfl := Option.some.inj eq
    exact ((offsets M).equivFin.symm ⟨k.val,by assumption⟩).property
  · cases eq

theorem primeLaw (M k : ℕ) (f : Option ℕ→ℝ) :
    uniform (fun bits : Tape (PrimeRank M) k=>f (first (proposedPrime M) k bits))=
      BoundedGaussian.trial (primeRate M)
        ((∑q∈fieldPrimes M,f (some q))/(rankSpace (primeBand M).card:ℝ)) (f none) k := by
  haveI : Nonempty (PrimeRank M) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have law := repeatedLaw (proposedPrime M) (fieldPrimes M)
    (fun bits q eq=>(primeSupport M bits q).mp eq |>.1) (fun q hq=>onePrimeRank M hq) f k
  simpa only [PrimeRank,Fintype.card_fin,primeRate] using law

theorem offsetLaw (M k : ℕ) (f : Option ℕ→ℝ) :
    uniform (fun bits : Tape (OffsetRank M) k=>f (first (proposedOffset M) k bits))=
      BoundedGaussian.trial (offsetRate M)
        ((∑r∈offsets M,f (some r))/(rankSpace (offsets M).card:ℝ)) (f none) k := by
  haveI : Nonempty (OffsetRank M) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  have law := repeatedLaw (proposedOffset M) (offsets M) (offsetSupported M)
    (fun r hr=>oneOffsetRank M hr) f k
  simpa only [OffsetRank,Fintype.card_fin,offsetRate] using law

abbrev DrawTape (M tQ tr : ℕ) := Tape (PrimeRank M) tQ × Tape (OffsetRank M) tr

def draw (M tQ tr : ℕ) (bits : DrawTape M tQ tr) : Option (ℕ×ℕ) :=
  (first (proposedPrime M) tQ bits.1).bind fun Q=>
    (first (proposedOffset M) tr bits.2).map (fun r=>(Q,r))

theorem exactOriginal (M tQ tr : ℕ) (f : Option (ℕ×ℕ)→ℝ) :
    uniform (fun bits : DrawTape M tQ tr=>f (draw M tQ tr bits))=
      finiteMean M tQ tr f := by
  unfold draw
  rw [uniformPair (fun (a : Tape (PrimeRank M) tQ) (t : Tape (OffsetRank M) tr)=>
    f ((first (proposedPrime M) tQ a).bind fun Q=>
      (first (proposedOffset M) tr t).map (fun r=>(Q,r))))]
  let g : Option ℕ→ℝ := fun q=>q.elim (f none) (fun Q=>
    BoundedGaussian.trial (offsetRate M)
      ((∑r∈offsets M,f (some (Q,r)))/(rankSpace (offsets M).card:ℝ)) (f none) tr)
  have h (bits : Tape (PrimeRank M) tQ) :
      uniform (fun tail : Tape (OffsetRank M) tr =>
        f ((first (proposedPrime M) tQ bits).bind fun Q=>
          (first (proposedOffset M) tr tail).map (fun r=>(Q,r))))=
        g (first (proposedPrime M) tQ bits) := by
    haveI : Nonempty (OffsetRank M) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
    haveI : Nonempty (Tape (OffsetRank M) tr) := tapeLive tr
    cases first (proposedPrime M) tQ bits with
    | none =>
      change uniform (fun _ : Tape (OffsetRank M) tr=>f none)=f none
      exact PrivateVirtualUniform.avg_const _
    | some q =>
      simp only [Option.bind_some,g,Option.elim_some]
      exact offsetLaw M tr (fun r=>f (r.map fun z=>(q,z)))
  simp_rw [h]
  exact primeLaw M tQ g

end OriginalRationalFieldExecution
#print axioms OriginalRationalFieldExecution.exactOriginal
