module

public import NativeProbeLazyRoots

@[expose] public section

/-! Astra 6.2. The finite fair-word law of the bounded modular root
finder, with a uniform comparison tape for the nested scalar requests. -/
noncomputable section
namespace NativeProbeRootProbability

open NativeProbeBinaryScalar NativeProbeLazyRoots NativeProbeFiniteCoupling
open PrivateVirtualUniform Polynomial Finset
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 2200

variable {p : ℕ} [Fact p.Prime]

def finField (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun k := k.val
  invFun r := ⟨r.val,r.val_lt⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv := ZMod.natCast_zmod_val

def exactEquiv (d attempts fuel : ℕ) :
    (Address d attempts fuel→ZMod p) ≃ NativeProbeSplitTree.Tape p d attempts fuel where
  toFun := exactTable d fuel attempts
  invFun t a := unpack d (t a.1 a.2.1) a.2.2
  left_inv t := by
    funext a
    obtain ⟨i,j,k⟩ := a
    exact congrFun ((packEquiv (p:=p) d).left_inv (fun z=>t (i,j,z))) k
  right_inv t := by
    funext i j
    exact (packEquiv d).right_inv (t i j)

abbrev Aug (p w d b : ℕ) :=
  Address d b d → NativeProbeBinaryScalar.Tape w b × Fin p

def fieldFill (w b : ℕ) (hw : width p≤w) (c : NativeProbeBinaryScalar.Tape w b×Fin p) : ZMod p :=
  finField p (fill (draw p w b hw) c)

theorem fieldFill_equal (w b : ℕ) (hw : width p≤w) (r s : ZMod p) :
    prob (fun c=>fieldFill w b hw c=r)=prob (fun c=>fieldFill w b hw c=s) := by
  have m (q : ZMod p) : prob (fun c=>fieldFill w b hw c=q) =
      prob (fun c=>fill (draw p w b hw) c=(finField p).symm q) :=
    sameProb _ _ _ _ (fun c=>(finField p).apply_eq_iff_eq_symm_apply)
  rw [m,m]
  exact filled_equal (draw p w b hw) (draw_equal p w b hw) _ _

def exactRoots (g : (ZMod p)[X]) (w d b : ℕ) (hw : width p≤w) (c : Aug p w d b) :
    Option (List (ZMod p)) :=
  NativeProbeSplitTree.enumerate g d b (exactTable d d b (fun a=>fieldFill w b hw (c a)))

def anyScalarFault (p w d b : ℕ) (hw : width p≤w) (c : Aug p w d b) : Prop :=
  ∃ a,draw p w b hw (c a).1=none

theorem scalar_price (w d b : ℕ) (hw : width p≤w) (hd : 2≤d) :
    prob (anyScalarFault p w d b hw) ≤ (d:ℝ)^2*(b:ℝ)*(1/2:ℝ)^b := by
  let A := Address d b d
  let C := NativeProbeBinaryScalar.Tape w b×Fin p
  let fault (a : A) (t : A→C) := draw p w b hw (t a).1=none
  have step := prob_union fault
  letI : Nonempty (Fin p) := ⟨⟨0,(Fact.out : p.Prime).pos⟩⟩
  have marg (a : A) : prob (fault a) ≤ (1/2:ℝ)^b := by
    calc
      _ = prob (fun t : A→C=>draw p w b hw (t a).1=none) :=
        sameProb _ _ _ _ (fun _=>Iff.rfl)
      _ = prob (fun t : C=>draw p w b hw t.1=none) := by
        convert (prob_pi_at (A:=fun _ : A=>C) a (fun t=>draw p w b hw t.1=none)) using 1
        apply sameProb _ _ _ _ (fun _=>Iff.rfl)
      _ = prob (fun t : NativeProbeBinaryScalar.Tape w b=>draw p w b hw t=none) := prob_fst (B:=Fin p) (fun t=>draw p w b hw t=none)
      _ ≤ _ := draw_failure p w b (Fact.out : p.Prime).pos hw
  have card : Fintype.card A=d*b*d := by
    change Fintype.card (Fin d×Fin b×Rank d)=_
    simp only [Rank,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    rw [show d-2+2=d by omega]
    ac_rfl
  calc
    _ ≤ ∑ a : A,prob (fault a) := step
    _ ≤ ∑ _ : A,(1/2:ℝ)^b := sum_le_sum (fun a _=>marg a)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,card,Nat.cast_mul,pow_two]; ring

theorem exact_price (g : (ZMod p)[X]) (gm : g.Monic) (w d b : ℕ) (hw : width p≤w)
    (dg : g.natDegree≤d) (pb : 2<p) :
    prob (fun c : Aug p w d b=>exactRoots g w d b hw c=none) ≤ (d:ℝ)*(7/9:ℝ)^b := by
  letI : Nonempty (Fin p) := ⟨⟨0,(Fact.out : p.Prime).pos⟩⟩
  have eq := pi_uniform (I:=Address d b d) (A:=fun _=>NativeProbeBinaryScalar.Tape w b×Fin p)
    (S:=fun _=>ZMod p) (fun _=>fieldFill w b hw) (fun _=>fieldFill_equal w b hw)
    (fun v=>NativeProbeSplitTree.enumerate g d b (exactEquiv d b d v)=none)
  calc
    _ = prob (fun v : Address d b d→ZMod p=>
      NativeProbeSplitTree.enumerate g d b (exactEquiv d b d v)=none) := by
      convert eq using 1
      all_goals apply sameProb _ _ _ _ (fun _=>Iff.rfl)
    _ = prob (fun t : NativeProbeSplitTree.Tape p d b d=>NativeProbeSplitTree.enumerate g d b t=none) :=
      prob_equiv (exactEquiv d b d) (fun t : NativeProbeSplitTree.Tape p d b d=>NativeProbeSplitTree.enumerate g d b t=none)
    _ ≤ _ := NativeProbeSplitTree.enumerate_failure g gm d b dg pb

def execute (g : (ZMod p)[X]) (w d b : ℕ) (hw : width p≤w)
    (t : WordTape w d b b d) : Option (List (ZMod p)) :=
  NativeProbeLazyRoots.enumerate g d b (read w d b b d hw t)

theorem agreement (g : (ZMod p)[X]) (w d b : ℕ) (hw : width p≤w)
    (c : Aug p w d b) (h : ¬anyScalarFault p w d b hw c) :
    execute g w d b hw (fun a=>(c a).1)=exactRoots g w d b hw c := by
  apply enumerate_total g d b _ (fun a=>fieldFill w b hw (c a))
  intro i j k
  let a : Address d b d := (i,j,k)
  change (draw p w b hw (c a).1).map (fun x=>((x.val:ℕ):ZMod p)) = some (fieldFill w b hw (c a))
  cases e : draw p w b hw (c a).1 with
  | none => exact False.elim (h ⟨a,e⟩)
  | some r => rw [fieldFill,fill_on_success _ _ _ e]; rfl

theorem execution_price (g : (ZMod p)[X]) (gm : g.Monic) (w d b : ℕ) (hw : width p≤w)
    (hd : 2≤d) (dg : g.natDegree≤d) (pb : 2<p) :
    prob (fun t : WordTape w d b b d=>execute g w d b hw t=none) ≤
      (d:ℝ)*(7/9:ℝ)^b + (d:ℝ)^2*(b:ℝ)*(1/2:ℝ)^b := by
  letI : Nonempty (Fin p) := ⟨⟨0,(Fact.out : p.Prime).pos⟩⟩
  let e := splitPi (fun _ : Address d b d=>NativeProbeBinaryScalar.Tape w b) (fun _=>Fin p)
  have first := disagreement (fun c : Aug p w d b=>execute g w d b hw (fun a=>(c a).1))
    (exactRoots g w d b hw) (fun out=>out=none) (anyScalarFault p w d b hw) (agreement g w d b hw)
  have project :
      prob (fun c : Aug p w d b=>execute g w d b hw (fun a=>(c a).1)=none) =
        prob (fun t : WordTape w d b b d=>execute g w d b hw t=none) :=
    (prob_equiv e (fun ab=>execute g w d b hw ab.1=none)).trans (prob_fst (B:=Address d b d→Fin p) (fun t=>execute g w d b hw t=none))
  rw [project] at first
  exact first.trans (add_le_add (exact_price g gm w d b hw dg pb) (scalar_price w d b hw hd))

end NativeProbeRootProbability
