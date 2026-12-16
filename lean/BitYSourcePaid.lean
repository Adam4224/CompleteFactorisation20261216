module

public import BitYSourceBody
public import BitYBackendRate

@[expose] public section

/-! Uniform price of an executed source launch. The word bound is used
only for the rows returned by actual completed prime descents. -/
namespace BitYSource
open BitXCode BitYCost BitYPublic
open BitYPre (indexed succ_apply)
open BitYProbeCount (frame lambdas input_eq)
open BitYSetup.Field (OutcomeR)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open SmallFactorStreamedTrials (Input)
open MainPrivateScreenScan MainPrivateScreenReports MainPrivateStoppedDriver
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
noncomputable section

variable {N Q r a m K : ℕ} {fs : SmallPart.Factors} {f : Trial N} {on : Prop}
  {g c d x y z v ρ : T} {i j : ℕ} {bits : List Bool}

open BitYSparse (volume wordBits rowBits)
open BitYBackend (Rate Cost)
open MainRoutedSchedule (Tagged)

def Priced (f : Trial N) (g : T) (K : ℕ) :=
  ∀ p : ℕ, p.Prime → p≤N → (∃ j : Fin 5, Tagged N j p) → ∀ t,
    ∃ x y i j, Call g (num p) x i ∧ Call x (.bits t) y j ∧
      RReply N RWord (f p t) y ∧ i+j≤K

def WordLimit (f : Trial N) (W : ℕ) :=
  ∀ p : ℕ, p.Prime → p ≤ N → ∀ x y w, f p x=some (.row w,y) → wordBits w≤W

def fee (N Q r K W : ℕ) :=
  Prime.price N.size K + checkFee N Q r N (rowBits N.size W) + 150

theorem activated {A B C D E p : T} {k l m : ℕ}
    (a₀ : Within A ρ (num N) i) (a₁ : Within B ρ p j) (a₂ : Within C ρ (num Q) k)
    (a₃ : Within D ρ (num r) l) (a₄ : Within E ρ g m) :
    Within (.app (.app (.app (.app (.app code A) B) C) D) E) ρ (closure N Q r p g ρ)
      (i+j+k+l+m+11) :=
  (Within.app (.app (.app (.app (.app .lam a₀ .lam) a₁ .lam) a₂ .lam) a₃ .lam) a₄ .lam).mono
    (by omega)

theorem bounded {W : ℕ} (pos : 0<N) (h : Priced f g K) (limit : WordLimit f W)
    (Q r : ℕ) (p ρ : T) : Source N (closure N Q r p g ρ) (fee N Q r K W) := by
  intro a st launched _ le _ v hv c m hc bits
  have support : BitYSparse.FactorRoom N.size st.factors :=
    ⟨st.valid,(launched.1.le.trans le).trans_lt (Nat.lt_size_self N)⟩
  have calls : Prime.Calls True f g st.factors K := by
    intro pe mem t
    have lt := (support.label mem).2.2.trans (launched.1.le.trans le)
    have tag := launched.2 pe.1 (by
      rw [State.primes,List.mem_toFinset]
      exact List.mem_map.mpr ⟨pe,mem,rfl⟩)
    obtain ⟨x,y,i,j,h₁,h₂,v,b⟩ := h pe.1 (st.valid _ mem).1 lt tag t
    exact ⟨_,_,_,_,h₁,h₂,v,fun _=>b⟩
  have width (_ : True) (rs : Records) (t : List Bool) (hit : primes f st.factors bits=some (.row rs,t)) :
      volume rs≤rowBits N.size W := by
    obtain ⟨eq,seen⟩ := BitYSparse.primes_origin f _ _ _ _ hit
    apply BitYSparse.origin_price (single:=f) _ limit
    exact ⟨by rw [eq]; exact st.valid,by rw [eq,launched.1]; exact le,seen⟩
  obtain ⟨out,j,ev,ok,bd⟩ := ran pos calls hv hc width p ρ a Q r
  refine ⟨_,_,_,_,_,_,_,_,Call.body Within.lam,Call.body Within.lam,Call.body Within.lam,
    Call.body ev,?_,ok.1⟩
  have fe := bd trivial
  have cnt := Nat.mul_le_mul_right (K+140) support.length
  have ck := Nat.pow_le_pow_left
    (show N.size+Q.size+r.size+a.size+rowBits N.size W+2≤N.size+Q.size+r.size+N.size+rowBits N.size W+2 by
      have e := Nat.size_le_size le
      omega) exponent
  unfold price verifyFee checkFee Prime.price at fe
  unfold fee checkFee Prime.price
  omega

theorem fee_rate {X : ℕ→Type} {α : ℝ} {u v c w : Cost X}
    (q : Rate 0 (fun N x=>(u N x).size)) (r : Rate 0 (fun N x=>(v N x).size))
    (h : Rate α c) (l : Rate 0 w) :
    Rate α (fun N x=>fee N (u N x) (v N x) (c N x) (w N x)) := by
  have row : Rate 0 (fun N x=>rowBits N.size (w N x)) :=
    (Rate.bits.left ((((Rate.bits.add (.c 1)).add l).add (.c 1)).add (.c 1))).add (.c 1)
  have check : Rate 0 (fun N x=>checkFee N (u N x) (v N x) N (rowBits N.size (w N x))) :=
    ((((((Rate.bits.add q).add r).add Rate.bits).add row).add (.c 2)).pow exponent).add (.c 10)
  exact (((Rate.bits.left (h.add ((Rate.c 140).widen h.sign))).add
    ((Rate.c 20).widen h.sign)).add (check.widen h.sign)).add ((Rate.c 150).widen h.sign)

end
end BitYSource
#print axioms BitYSource.bounded
#print axioms BitYSource.fee_rate
