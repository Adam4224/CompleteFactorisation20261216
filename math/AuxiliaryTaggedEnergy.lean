module

public import AuxiliaryTaggedPoints

@[expose] public section

/-! Astra 6.2. The original rational energy of the two-modulus source
and of internal boxes, before deleting any sampled rational field. -/
noncomputable section
namespace AuxiliaryTaggedEnergy
open Finset Filter Real IntegerInputScales FifthIncoming FifthOwnRationalPopulation
open AuxiliaryTaggedPopulation AuxiliaryTaggedPoints RationalSampling RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

def labels (q M Q : ℕ) [NeZero q] :=
  ((offsets M) ×ˢ (univ : Finset (ZMod q))).filter (fun z=>IsUnit ((z.1:ZMod q)-(Q:ZMod q)*z.2))

def phase (q p Q : ℕ) (t : ℕ×ZMod q) : (ZMod Q)ˣ×(ZMod q)ˣ :=
  (OriginalRational.unit Q t.1*invP p Q,
    (if h : IsUnit ((t.1:ZMod q)-(Q:ZMod q)*t.2) then h.unit else 1)*invP p q)

theorem phaseCode {q p Q M : ℕ} [NeZero q] (hQ : Q∈fieldPrimes M) {t : ℕ×ZMod q} (ht : t∈labels q M Q) :
    code Q q (invP p Q) (invP p q) t=embed Q q (phase q p Q t) := by
  obtain ⟨h,ut⟩ := mem_filter.mp ht
  have rc := offsetUnit hQ (mem_product.mp h).1
  apply Prod.ext
  · exact (congrArg (fun x : ZMod Q=>x*(invP p Q:ZMod Q)) (OriginalRational.unitVal rc).symm)
  · simp only [RationalSampling.code,embed,phase,dif_pos ut,Units.val_mul,IsUnit.unit_spec]

theorem eraseCoprime {q p V b : ℕ} (qp : q=1 ∨ q.Prime) (hb : b∈keptDen V q p) :
    b∈childDenominators V ∧ b.Coprime q := by
  obtain ⟨_,h⟩ := mem_erase.mp hb
  obtain ⟨ne,den⟩ := mem_erase.mp h
  refine ⟨den,?_⟩
  rcases qp with rfl|qq
  · simp
  · exact (Nat.coprime_primes (denominatorData den).1 qq).mpr ne

def excess (C : ℝ) (q p y M V Q : ℕ) (t : ℕ×ZMod q) :=
  OriginalSmoothRationalGrid.excess C q Q p V (tops M V p) (V+1) t
    (tagNumerators q y M V p) (keptDen V q p)

def price (q p y M V : ℕ) : ℝ :=
  let T := tops M V p*V
  ((M:ℝ)^2+4*Real.pi*(T+1))*(T.size*(tagNumerators q y M V p).card*(keptDen V q p).card)

theorem integrated (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀(q p y M V : ℕ) [NeZero q],0<M → 0<p → (q=1 ∨ q.Prime) → p.Coprime q →
    max (max p q) (max y V)≤3*M/4 →
    ((3*M/4:ℕ):ℝ)*(∑Q∈fieldPrimes M,∑t∈labels q M Q,(excess C q p y M V Q t)^2)≤
      price q p y M V := by
  obtain ⟨C,C0,integrate⟩ := OriginalSmoothRationalGrid.integrated (I:=Unit) (J:=Unit) grh
  refine ⟨C,C0,?_⟩
  intro q p y M V inst mp pp qp pc short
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
  have lh : (M*V-1)/(16*p)≤tops M V p := by
    apply le_trans (Nat.div_le_div_right (Nat.sub_le (M*V) 1))
    exact Nat.div_le_div_left (Nat.mul_le_mul_right p (by decide : 8≤16)) (Nat.mul_pos (by decide) pp)
  have h := integrate q p M (3*M/4) (tops M V p*V) V y (fieldPrimes M) (offsets M) A B
    {()} {()} (fun _=>()) (fun _=>()) (fun _=>(M*V-1)/(16*p)) (fun _=>tops M V p)
    (fun _=>0) (fun _=>V+1) (invP p) (fun _=>invP p q) (fun Q=>OriginalRational.unit q Q)
    (fun Q=>labels q M Q) (fun Q=>phase q p Q) mp pp
    (fun _ _=>mem_singleton_self ()) (fun _ _=>mem_singleton_self ())
    (fun _ _=>⟨lh,by simp [cell,A,tagNumerators,tops]⟩)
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
  simpa only [A,B,cell,sum_singleton,Finset.filter_true,excess,price] using h

end AuxiliaryTaggedEnergy
#print axioms AuxiliaryTaggedEnergy.integrated
