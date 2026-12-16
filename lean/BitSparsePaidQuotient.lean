module

public import BitSparsePaidDivision

@[expose] public section

/-! Astra 6.2. A packed division including both degree scans, trimming the
divisor, and the one inversion of its leading coefficient. -/
namespace BitSparsePaidQuotient
open BitSparsePaidFold
open BitSparsePaidPoly (unit basic)
open BitSparsePaidDivision (frame fit scan)
open BitSparseCorePrice (Packed)
open BitSparseCorePrice.Recovery (Tape degree? steps natDegree)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def divide {w W : ℕ} (f : Word) (wp : 0<w) (hf : f.length≤w+1)
    (a b : Tape w) (ha : a.length≤W) (hb : b.length≤W) :
    Paid (BitSparseCorePrice.Recovery.divide f a b)
      ((steps a (natDegree b)+2)*(24*frame W w)) := by
  let bd := BitSparsePaidScan.degree b
  have hbd := bd.fits.trans (fit w hb)
  have pos := scan w (Nat.zero_le W)
  match test : bd.value with
  | none =>
    refine ⟨([],a),bd.work+2,?_,?_⟩
    · rw [BitSparseCorePrice.Recovery.divide,←bd.agrees,test]
    · nlinarith only [hbd,pos,Nat.zero_le (steps a (natDegree b)*frame W w)]
  | some d =>
    have found : degree? b=some d := bd.agrees.symm.trans test
    have nd : natDegree b=d := by simp [natDegree,found]
    have dlo := BitSparseCorePrice.Recovery.degree_small b found
    let ad := BitSparsePaidScan.degree a
    let i := match ad.value with
      | none => 0
      | some e => e+1-d
    have shifts : i=steps a d := by dsimp only [i,steps]; rw [ad.agrees]; cases degree? a <;> rfl
    have room : d+i≤W := by
      rw [shifts,steps]
      cases eq : degree? a with
      | none => change d+0≤W; omega
      | some e =>
        change d+(e+1-d)≤W
        have he := BitSparseCorePrice.Recovery.degree_small a eq
        omega
    let trim := BitSparsePaidScan.take (d+1) b
    have small : trim.value.length≤d+1 := by
      rw [trim.agrees,List.length_take]; omega
    let lead := BitSparsePaidScan.get d trim.value (BitSparseCorePrice.pack 0)
    let inv := BitSparsePaidFold.inv f wp hf lead.value
    let result := BitSparsePaidDivision.loop f hf d trim.value inv.value small i a ha room
    refine ⟨result.value,bd.work+ad.work+trim.work+lead.work+inv.work+result.work+w+12,?_,?_⟩
    · rw [result.agrees,inv.agrees,lead.agrees,trim.agrees,shifts]
      simp only [BitSparseCorePrice.Recovery.divide,found]
    · have h1 := ad.fits.trans (fit w ha)
      have h2 := trim.fits.trans (scan w hb)
      have h3 := lead.fits
      have h4 := scan w (small.trans (by omega : d+1≤W))
      have h5 := inv.fits
      have h6 := result.fits
      have hu := basic w
      have roomU : unit w≤frame W w := by simpa using (fit w (Nat.zero_le W))
      rw [nd,←shifts]
      simp only [Nat.add_mul,one_mul] at h6 ⊢
      nlinarith only [hbd,h1,h2,h3,h4,h5,h6,hu.1,hu.2.2,roomU,
        Nat.zero_le (i*frame W w),Nat.zero_le w]

end BitSparsePaidQuotient
set_option linter.hashCommand false in
#print axioms BitSparsePaidQuotient.divide
