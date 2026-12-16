module

public import BitYSourceFormData
public import BitYSourceClimb
public import BitXCodeZModOps

@[expose] public section

/-! Header creation and the slope of the top frame. At modulus zero
the total logical relation uses the signed residue implementation.
Every priced source prime reaches the positive-modulus branch. -/
namespace BitYSource.Forms
open BitXCode BitYCost
open BitYProbeCount (rowIn)
open BitYFeasible (Small Fast Num Index)
open BitYMetadata (Signed)
open BitYBackend (Rate Cost)
open BitYSetup.Field.Guard (Input input weight count read tree tree_exact)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
noncomputable section

variable {N Q r n i j k l M : ℕ} {P A B ρ x y z t : T} {bad : ℤ}
  {on : Prop} {f : FieldIncidences.Form (n+2)} {xs : List (Option ℤ)}

open BitPrivateTopInput (slope)
open BitYPublic.Children (slopeCode)
open BitYFlagGates (slopeCost slope_bound)
open BitYPre (succ_apply)
variable {p : ℕ} {s : Input}

def fallback (p Q r : T) :=
  (zmodValCode.app p).app (((zmodMulCode.app p).app ((zmodNatCastCode.app p).app r)).app
    ((zmodInvCode.app p).app ((zmodNatCastCode.app p).app Q)))
def divider (p Q r : T) :=
  T.branch p (fallback p Q r) ((slopeCode.app p).app (.mk r Q))

theorem slope_run (hp : Within P ρ (num p) i) (hq : Within A ρ (num Q) j)
    (hr : Within B ρ (num r) k) (valid : on → p.Prime ∧ p≤N ∧ Q.size≤M ∧ r.size≤M) :
    ∃ m, Within (divider P A B) ρ (num (slope p Q r).val) m ∧
      (on → m≤2*i+j+k+slopeCost N (M+M)+4) := by
  rcases Nat.eq_zero_or_pos p with eq|pos
  · subst p
    have u : Realizes RN 0 P ρ := ⟨_,hp.value,rfl⟩
    have v : Realizes RN Q A ρ := ⟨_,hq.value,rfl⟩
    have z : Realizes RN r B ρ := ⟨_,hr.value,rfl⟩
    have cast := (zmod_natCast ρ).app u
    have m := (((zmod_mul ρ).app u).app (cast.app z)).app
      (((zmod_inv ρ).app u).app (cast.app v))
    obtain ⟨_,ev,rfl⟩ := ((zmod_val ρ).app u).app m
    obtain ⟨_,a⟩ := BitXHeap.Tree.counted ev
    rw [num_zero] at hp
    exact ⟨_,hp.no (exact_cost a),fun paid=>False.elim (Nat.not_prime_zero (valid paid).1)⟩
  have w := BitYPublic.Children.slope (v:=(r,Q)) pos hp (hr.mk hq)
  rw [BitYPre.residue_pos pos] at w
  refine ⟨_,hp.positive pos w,fun paid=>?_⟩
  obtain ⟨_,le,b,c⟩ := valid paid
  have cap := slope_bound (N:=N) (v:=(r,Q)) (Nat.add_le_add c b)
    ((Nat.size_le_size le).trans (by omega))
  omega

def header (l : Bool) (N n Q r g xs bad : T) :=
  T.mk N (.mk Q (.mk r (.mk (succCode.app (succCode.app n))
    (.mk (.mk (.literal (body l)) (seed n Q r g xs)) bad))))

theorem header_run (l : Bool) (one : s.N=1)
    {a b c d e u f : T} {i₁ i₂ i₃ i₄ i₅ i₆ i₇ : ℕ}
    (hn : Within a ρ (num N) i₁) (hd : Within b ρ (num s.n) i₂)
    (hq : Within c ρ (num s.Q) i₃) (hr : Within d ρ (num s.r) i₄)
    (hg : Within e ρ s.v i₅) (ht : Within u ρ (tree s.xs) i₆)
    (hb : Within f ρ (integer bad) i₇) :
    Within (header l a b c d e u f) ρ (region N bad l s).header
      (i₁+2*i₂+2*i₃+2*i₄+i₅+i₆+i₇+30*s.n+50) := by
  have num₁ : Within (.literal (num 1)) ρ (num s.N) 1 := by rw [one]; exact .literal
  have form₁ := (Within.literal (y:=body l)).mk (num₁.mk (hd.mk (hq.mk (hr.mk (hg.mk ht)))))
  have m := BitYPre.size_self s.n
  have m' := BitYPre.size_self (s.n+1)
  apply (hn.mk (hq.mk (hr.mk ((succ_apply (succ_apply hd)).mk (form₁.mk hb))))).mono
  omega

end
end BitYSource.Forms
set_option linter.hashCommand false in
#print axioms BitYSource.Forms.slope_run
