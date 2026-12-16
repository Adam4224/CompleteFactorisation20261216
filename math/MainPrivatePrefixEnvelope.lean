module

public import MainPrivatePrefixRoots
public import KalaiOuterAcceptance

@[expose] public section

/-! Astra 6.2. The global prefix-divisor count uses the same finite
coefficient boxes as the completed physical Kalai sampler. -/
noncomputable section
namespace MainPrivatePrefixEnvelope
open Finset KalaiDyadicProposal KalaiClassLaw KalaiRootCRT MainPrivatePrefixRoots
open scoped Classical BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

private abbrev Cells (K : ℕ) (i : labels K) :=
  Fin (2^i.1.1) × Fin (2^i.1.2) × Fin (2^(K-2*i.1.1-i.1.2)) × Fin (2^(i.1.1+1))

private abbrev Tape (K : ℕ) := Σ i : labels K, Cells K i

private theorem tape_card (K : ℕ) :
    Fintype.card (Tape K) = (labels K).card*2^(K+1) := by
  rw [Fintype.card_sigma]
  have equal (i : labels K) : Fintype.card (Cells K i) = 2^(K+1) := by
    have hi := mem_labels.mp i.2
    change 2*i.1.1+i.1.2≤K at hi
    have exp : i.1.1+(i.1.2+(K-2*i.1.1-i.1.2+(i.1.1+1)))=K+1 := by omega
    simp only [Cells,Fintype.card_prod,Fintype.card_fin,←pow_add,exp]
  simp only [equal,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  rfl

private def encode {K a : ℕ} (p : Proposal K a) : Tape K := by
  have hb := index_in_draw p
  refine ⟨⟨(p.i,p.j),mem_labels.mpr p.budget⟩,
    ⟨p.d-2^p.i,?_⟩,⟨p.u-2^p.j,?_⟩,⟨p.v-1,?_⟩,⟨p.b-1,?_⟩⟩
  · change p.d-2^p.i < 2^p.i
    have h := p.d_upper
    rw [pow_succ] at h
    omega
  · change p.u-2^p.j < 2^p.j
    have h := p.u_upper
    rw [pow_succ] at h
    omega
  · change p.v-1 < 2^(K-2*p.i-p.j)
    have h := p.v_upper
    have := p.hv
    omega
  · change p.b-1 < 2^(p.i+1)
    have := p.hb
    omega

private def values {K : ℕ} (t : Tape K) : List ℕ :=
  [t.1.1.1,t.1.1.2,t.2.1.1+2^t.1.1.1,t.2.2.1.1+2^t.1.1.2,t.2.2.2.1.1+1,t.2.2.2.2.1+1]

private theorem values_encode {K a : ℕ} (p : Proposal K a) :
    values (encode p) = [p.i,p.j,p.d,p.u,p.v,p.b] := by
  simp only [values,encode,Nat.sub_add_cancel p.d_lower,Nat.sub_add_cancel p.u_lower,
    Nat.sub_add_cancel p.hv,Nat.sub_add_cancel p.hb]

theorem coefficient_sum (X K : ℕ) (fit : X≤2^K) :
    (∑ a∈Icc 1 X,KalaiDyadicProposal.multiplicity a) ≤ (labels K).card*2^(K+1) := by
  let A := Icc 1 X
  let decode (a : A) : indexed a.1 ≃ Proposal K a.1 :=
    ((proposed_decompositions K a.1 ((mem_Icc.mp a.2).2.trans fit)).trans
      (decomposition_indices a.1)).symm
  let put (s : Σ a : A,indexed a.1) : Tape K := encode (decode s.1 s.2)
  have inj : Function.Injective put := by
    intro p q e
    obtain ⟨⟨a,ha⟩,x⟩ := p
    obtain ⟨⟨b,hb⟩,y⟩ := q
    let i := decode ⟨a,ha⟩ x
    let j := decode ⟨b,hb⟩ y
    have h := congrArg values e
    change values (encode i) = values (encode j) at h
    simp only [values_encode,List.cons.injEq,and_true] at h
    obtain ⟨hi,hj,hd,hu,hv,hm⟩ := h
    have ab : a=b := i.product.symm.trans (by rw [hd,hu,hv]; exact j.product)
    subst b
    have t : i=j := by apply Proposal.ext <;> assumption
    have eq : x=y := (decode ⟨a,ha⟩).injective t
    exact congrArg (Sigma.mk _) eq
  have h := Fintype.card_le_of_injective put inj
  rw [Fintype.card_sigma,tape_card] at h
  simp_rw [multiplicity_eq_card] at h
  rwa [Finset.sum_coe_sort A] at h

theorem root_sum (D : ℤ) (X : ℕ) :
    (∑ m∈Icc 1 X,count D m) ≤ 16*X*(Nat.clog 2 X+1)^2 := by
  by_cases hp : X=0
  · simp [hp]
  let k := Nat.clog 2 X
  have fit : X≤2^k := Nat.le_pow_clog (by decide) X
  have pow : 2^(k+1)≤4*X := by
    rw [pow_succ']
    have z := (KalaiExactCoin.block_bounds X (Nat.pos_of_ne_zero hp)).2
    change 2^k < 2*X at z
    omega
  have labelsBound : (labels k).card≤(k+1)^2 := by
    unfold labels
    apply (card_filter_le _ _).trans
    rw [card_product,card_range,pow_two]
  have c : (∑ m∈Icc 1 X, count D m) ≤ 4*(∑ m∈Icc 1 X,KalaiDyadicProposal.multiplicity m) := by
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    exact KalaiRootBound.all_coefficient_root_count D m (Nat.zero_lt_of_lt (mem_Icc.mp hm).1)
  calc
    _ ≤ 4*((labels k).card*2^(k+1)) := c.trans (Nat.mul_le_mul_left _ (coefficient_sum X k fit))
    _ ≤ 4*((k+1)^2*(4*X)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul labelsBound pow)
    _ = _ := by dsimp only [k]; ring

theorem prefix_divisor_envelope {N : ℕ} (S : Finset ℕ)
    (unit : ∀p∈S,p.Prime ∧ p≠2 ∧ ¬(p:ℤ)∣disc N) :
    let d := ∏ p∈S,p
    (divisibleForms N d).card*d≤16*2^S.card*cap N*(Nat.clog 2 (cap N)+1)^2 := by
  intro d
  let X := cap N/d
  have h := (divisor_form_count S unit).trans
    (Nat.mul_le_mul_left _ (root_sum (disc N) X))
  have dl : X*d≤cap N := Nat.div_mul_le_self _ _
  have clk : Nat.clog 2 X+1≤Nat.clog 2 (cap N)+1 := by
    exact Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.div_le_self _ _))
  calc
    _ ≤ (2^S.card*(16*X*(Nat.clog 2 X+1)^2))*d := Nat.mul_le_mul_right _ h
    _ = 16*2^S.card*(X*d)*(Nat.clog 2 X+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ dl) (Nat.pow_le_pow_left clk _)

end MainPrivatePrefixEnvelope
